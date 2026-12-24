import MoulinUnaided.Carries.Proof.Joined.PathGame
import MoulinUnaided.Carries.Statement
import MoulinUnaided.Witness.JoinedPath
/-! # The joined protocol signs, and its goal can be reached

Two honest parties hold the key at `T = 2`. The relay passes on the messages of the engine's runs and of the rounds that
follow. It reads the public part of the nonce from the replies of the batch, and it stops at a refused move or a missing sum. The
signature must be built from the sums of the four online rounds, and `Witness/JoinedSilent` shows that a silent signer makes this fail. The chances below
are shown to be positive along one path, on which the key, the matrix and the nonce are 0 and the hash is constant. They show
that each step of both halves can run in turn, and nothing on how often. No party is corrupt on these paths.
The masks, tosses and weights of the engine are zero there, so the paths do not test the carry. `sessionC`, `batchedC` and
`relaysAtC` lie in `Proof/Joined/PathGame` and `Proof/Honest/PathPlan`. -/
noncomputable section
namespace MoulinUnaided.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay table com gen request oracle sig0 mem_pure mem_then mem_mapM mem_true mem_of_eq party accepts_table)

/-- Key generation on the engine, and the rounds that open the key. -/
def openingC : OptionT Player Key := do OptionT.mk (sessionC 0 made ⟨0, Witness.key0, 0, 0⟩); later keygen
/-- Then a batch of four attempts on the engine, its load, and one attempt, which party 0 coordinates in its run 3. -/
def relayC (msg : Bytes) : Player (Session τ × Request τ) :=
  (fun key => let k := key.getD default; (⟨⟨k, com⟩, 0, 3⟩, request k msg)) <$> OptionT.run do
    let key ← openingC
    let pub ← OptionT.mk (batchedC 2 loaded ⟨1, key, 0, 0⟩)
    later (sign key pub msg); pure key
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forgerC (msg : Bytes) : Player (Forgery τ) := (·.getD ⟨⟨default, com⟩, msg, [], 0, fun _ => false⟩) <$> OptionT.run do
  let key ← openingC
  later do
    let A ← oracle (.expandA key.1)
    let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
    let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
    pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
/-- **An honest run through both halves can end in a valid signature** that the honest coordinator notes, and that is built from the
signers' own nonce and the sums of their four rounds. -/
def DeliversC : Prop := ∀ msg, 0 < ((judged built).realC (rules 4)).chance fun _ => relayC msg
/-- **The goal of the joined claims is no empty event.** -/
def ForgesC : Prop := ∀ msg, 0 < forgeryC caps (Z := pair) (C := ∅) (R := 2) 4 fun _ => forgerC msg

variable {x : Keying} {msg : Bytes} {w : Log (scheme caps)} {k notes}
theorem leads_openingC : LeadsC openingC.run start fun r t => ∃ key, r = some key ∧ Opened key t := by
  obtain ⟨e, l, w, he, h1, -, hl, u, hw, go⟩ := leads_passedC (t := made) ⟨fun _ h => by cases h; exact on_eq ▸ le_rfl, trivial⟩ (by simp [Layout.kindOf])
    (w₀ := ⟨[], [], [], []⟩) (ts := ∅) (κ := 0) ⟨nofun, nofun, nofun, le_rfl⟩ id (fun _ => two_pos) ((Nat.zero_add _).trans_le ((card_le_univ _).trans (by decide)))
  obtain ⟨f, hf, x, K⟩ := keyed ⟨0, Witness.key0, 0, 0⟩ he (h1 rfl)
  refine LeadsC.goes ((go ⟨0, Witness.key0, 0, 0⟩ _ _ [] f two_pos (by rw [task_made]; exact ⟨rfl, by erw [name0]; simp⟩) hf).1.mono
    (P' := fun r c => ∃ a, r = some a ∧ c = _) fun _ _ h => ⟨(), h⟩) ?_
  rintro _ _ rfl
  simp only [entered, task_made, show (Cfg.start ∅ caps 0).shared.1.1 = Prep.empty from rfl, name0]
  refine ((can_keygen K (one (x := x) []) rfl (N := ⟨0, 0, 0, 0, 0, 0, 0⟩) (by simp) (by simp) rfl
    ⟨⟨funext fun i => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩, rfl, rfl⟩).leadsC w _).mono ?_
  · simp [Log.Corrupt, Cfg.start, clean]
  · simp [Log.Started, Cfg.start, upto]
  · simp [Log.Noted, Cfg.start]
  rintro _ t ⟨_, rfl, ⟨rfl, B, F, A⟩, e₁, -, e₃⟩
  refine ⟨_, rfl, x, f, B, rfl, K, F, e₁ ▸ by simpa [Engine.Task.to] using u, e₁ ▸ hw.trans (by decide), e₃ ▸ by simpa [Engine.Task.to] using hl, _, ?_, rfl, fun i => ?_, fun msg =>
    ⟨⟨A.told.corrupt, fun i n c => (A.told.started i n c).trans (and_congr_right fun h => ?_), A.told.noted⟩, A.state, A.shared⟩⟩
  · simp [Prep.give, Prep.empty]
  · simp [Prep.give, Prep.empty]
  · obtain rfl : n = 0 := by unfold upto at h; split_ifs at h <;> omega
    rfl
theorem LeadsC.map {α β : Type} {p : Player α} {f : α → β} {t P} (h : LeadsC p t fun a => P (f a)) : LeadsC (f <$> p) t P := by
  rw [map_eq_pure_bind]; exact h.then fun _ _ h => ⟨_, mem_pure _, h⟩
theorem forgesC : ForgesC := fun msg => chance_posC (win := (model caps).unanswered 4) (.map (leads_openingC.goes (by
  rintro _ ⟨w, ⟨g, live⟩, coins⟩ ⟨x, f, B, rfl, -, -, -, -, -, b, -, -, -, A⟩
  have T := (A msg).told
  have new : (model caps).New g.log g.log.Answered true 4 ⟨hold x, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line T l
    refine absurd e (not_le.2 (bears fun y p => p.elim (fun ⟨y, p⟩ => ?_) (· (honest T _ _))).1)
    obtain ⟨n, -, p⟩ := party.1 p; simpa using (T.noted ..).1 p
  refine (Can.leadsC (live := live) (g := g) (P := fun a c => True ∈ (fixed table ((model caps).unanswered 4 a c)).support)
    ((can_oracle _).then (by
      rintro _ _ ⟨rfl, rfl⟩
      refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
      refine (can_oracle _).then ?_; rintro _ c ⟨rfl, rfl⟩
      exact .pure (mem_then True (mem_then True (mem_of_eq (fixed_verify _ 0)) (mem_true ⟨trivial, protects T one_pos (by simp) _⟩))
        (mem_true ⟨trivial, new⟩)))) w coins).mono fun _ _ ⟨_, e, h⟩ => e ▸ h.1)))
/-- After key generation, the batch on the engine. -/
theorem leads_loadedC {key t} (o : Opened key t) : ∃ x, key = keyOn x ∧ ∃ f G X b B live g w coins, Keyed f x ∧ Tried G X ∧ live 1 0 ∧
    b.named 1 = some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩) ∧ b.drawn 1 = some G ∧ (∀ i, (i, 1, false) ∉ b.fetched) ∧ Fresh B 16 ∧
    (∀ msg, At (cmd x msg) g (upto 1) [(1, 0, .key key), (0, 0, .key key)] (two (held f x 0) (held f x 1)) b B) ∧
    LeadsC (batchedC 2 loaded ⟨1, key, 0, 0⟩) t fun r z => ∃ a, r = some a ∧ a = (G 0).pub 0 ∧ z = (w, (g, live), coins) := by
  obtain ⟨w₀, ⟨g, live⟩, coins⟩ := t
  obtain ⟨x, f, B, rfl, K, F, u, hw, hc, b, b₁, b₂, b₃, A⟩ := o
  obtain ⟨e, l, w, he, -, h2, -, -, -, go⟩ := leads_passedC (t := loaded) ⟨nofun, on_eq ▸ Subset.rfl, le_rfl, le_rfl, by decide, by decide⟩
    (by simp [Layout.kindOf]) u nofun nofun (by rw [show w₀.runs.length = 2 from hw]; decide)
  obtain ⟨lv, G, hG, X, Tr⟩ := tried x he (h2 rfl)
  have nm : b.name caps (· ∈ (∅ : Finset ℕ)) 1 (bat x) ⟨0, 0, 0, 0, 0, 0, 0⟩ =
      { b with named := update b.named 1 (some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 1) } := by
    rw [Prep.name]; simp only [b₂]
    exact if_pos ⟨b₁, ⟨fit0, Subset.rfl, le_rfl⟩, by decide⟩
  have gb : g.shared.1.1 = b := congrArg (·.1.1) (A []).shared
  rw [show w₀.runs.length = 2 from hw] at go
  have go := (go ⟨1, keyOn x, 0, 0⟩ g live coins G (Nat.lt_succ_of_le hc) (by rw [task_loaded, gb]; exact ⟨b₁, by rw [nm]; simp⟩) hG).2 rfl
    (by rw [task_loaded]; exact mem_insert_self ..)
  simp only [entered, task_loaded, gb, nm] at go
  let b' : Prep := { b with named := update b.named 1 (some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 1), drawn := update b.drawn 1 (some G) }
  exact ⟨x, rfl, f, G, X, b', B, _, { g with shared := ((b', 0), g.shared.2) }, w, _, K, Tr, by rw [update_self]; exact lv, by simp [b'], by simp [b'], b₃, F,
    fun msg => ⟨(A msg).told, (A msg).state, congrArg (fun z => ((b', (0 : Pair)), z.2)) (A msg).shared⟩, go.mono fun _ _ h => ⟨_, h.1, rfl, h.2⟩⟩
theorem deliversC : DeliversC := fun msg => chance_posC (.map (leads_openingC.goes fun _ _ o => by
  obtain ⟨x, rfl, f, G, X, b, B, live, g, w, coins, K, Tr, lv, b₁, b₂, b₃, F, A, go⟩ := leads_loadedC o
  refine LeadsC.goes go ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine LeadsC.goes ((can_sign msg K Tr lv b₁ b₂ b₃ F (A msg) (by simp)).leadsC w _) ?_
  rintro _ ⟨_, ⟨c, _⟩, _⟩ ⟨⟨⟨k, T⟩, tied⟩, -⟩
  exact ⟨_, mem_pure _, mem_then True (noted (rest := [_, _]) T (by simp)) (mem_true ⟨trivial, T.corrupt ▸ tied⟩)⟩))
end MoulinUnaided.Joined.Path
