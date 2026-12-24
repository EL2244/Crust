import MoulinUnaided.Proof.Joined.PathGame
import MoulinUnaided.Proof.Joined.PathPast
import MoulinUnaided.Witness.Joined
/-! # The joined protocol signs, and its goal can be reached

Two honest parties hold the key at `T = 2`. The relay passes on the messages of the engine's runs and of the rounds that
follow. It reads the public part of the nonce from the replies of the batch, and it stops at a refused move or a missing sum. The
signature must be built from the sums of the four online rounds, and `Witness/JoinedSilent` shows that a silent signer makes this fail. The chances below
are shown to be positive along one path, on which the key, the matrix and the nonce are 0 and the hash is constant. They show
that each step of both halves can run in turn, and nothing on how often. No party is corrupt on these paths. -/
noncomputable section
namespace MoulinUnaided.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay table com gen request oracle sig0 mem_pure mem_then mem_mapM mem_true mem_of_eq party accepts_table)

/-- Key generation on the engine, and the rounds that open the key. -/
def opening : OptionT Player Key := do OptionT.mk (session 0 made ⟨0, Witness.key0, 0, 0⟩); later keygen
/-- Then a batch of four attempts on the engine, its load, and one attempt, which party 0 coordinates in its run 3. -/
def relay (msg : Bytes) : Player (Session τ × Request τ) :=
  (fun key => let k := key.getD default; (⟨⟨k, com⟩, 0, 3⟩, request k msg)) <$> OptionT.run do
    let key ← opening
    let pub ← OptionT.mk (batched 2 loaded ⟨1, key, 0, 0⟩)
    later (sign key pub msg); pure key
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forger (msg : Bytes) : Player (Forgery τ) := (·.getD ⟨⟨default, com⟩, msg, [], 0, fun _ => false⟩) <$> OptionT.run do
  let key ← opening
  later do
    let A ← oracle (.expandA key.1)
    let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
    let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
    pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
/-- **An honest run through both halves can end in a valid signature** that the honest coordinator notes, and that is built from the
signers' own nonce and the sums of their four rounds. -/
def Delivers : Prop := ∀ msg, 0 < ((judged built).real (rules 4)).chance fun _ => relay msg
/-- **The goal of the joined claims is no empty event.** -/
def Forges : Prop := ∀ msg, 0 < forgery caps (Z := pair) (C := ∅) (R := 2) 4 fun _ => forger msg
/-- **Each task has a consistent account in which the coordinator adds nothing**, the premise of `AddsUp`. -/
def Plain : Prop := ∀ (Z : Members) C R (t : Job Z C R), Z.Ok C → t.Ok →
  ∃ coins a u out, a.t = t ∧ Engine.Consistent layout coins a u out ∧ a.σ none = 0

variable {x : Keying} {msg : Bytes} {w : Log (scheme caps)} {k notes}
theorem fit0 : Fit (· ∈ (∅ : Finset ℕ)) com := ⟨le_rfl, by decide, by decide, by simp [com]⟩
theorem name0 : Prep.empty.name caps (· ∈ (∅ : Finset ℕ)) 0 gen ⟨0, 0, 0, 0, 0, 0, 0⟩ =
    { Prep.empty with named := update Prep.empty.named 0 (some (gen, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 0) } :=
  if_pos ⟨rfl, fit0, by decide⟩
/-- The state after the rounds that open the key. -/
def Opened (key : Key) (t : Under caps pair ∅ 2) : Prop := ∃ x f B, key = keyOn x ∧ Keyed f x ∧ Fresh B 16 ∧
    Engine.Witness.Used t.1 {made} 1 ∧ t.1.runs.length = 2 ∧ t.2.2.length ≤ 1 ∧ ∃ b : Prep, b.named 1 = none ∧ b.count = (1, 0, 0) ∧
      (∀ i, (i, 1, false) ∉ b.fetched) ∧ ∀ msg, At (cmd x msg) t.2.1.1 (upto 1) [(1, 0, .key key), (0, 0, .key key)] (two (held f x 0) (held f x 1)) b B
theorem leads_opening : Leads opening.run start fun r t => ∃ key, r = some key ∧ Opened key t := by
  obtain ⟨e, l, w, he, h1, -, hl, u, hw, go⟩ := leads_passed (t := made) ⟨fun _ h => by cases h; exact on_eq ▸ le_rfl, trivial⟩ (by simp [Layout.kindOf])
    (w₀ := ⟨[], [], [], []⟩) (ts := ∅) (κ := 0) ⟨nofun, nofun, nofun, le_rfl⟩ id (fun _ => two_pos) ((Nat.zero_add _).trans_le ((card_le_univ _).trans (by decide)))
  obtain ⟨f, hf, x, K⟩ := keyed ⟨0, Witness.key0, 0, 0⟩ he (h1 rfl)
  refine Leads.goes ((go ⟨0, Witness.key0, 0, 0⟩ _ _ [] f two_pos (by rw [task_made]; exact ⟨rfl, by erw [name0]; simp⟩) hf).1.mono
    (P' := fun r c => ∃ a, r = some a ∧ c = _) fun _ _ h => ⟨(), h⟩) ?_
  rintro _ _ rfl
  simp only [entered, task_made, show (Cfg.start ∅ caps 0).shared.1.1 = Prep.empty from rfl, name0]
  refine ((can_keygen K (one (x := x) []) rfl (N := ⟨0, 0, 0, 0, 0, 0, 0⟩) (by simp) (by simp) rfl
    ⟨⟨funext fun i => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩, rfl, rfl⟩).leads w _).mono ?_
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
theorem honest (T : Told (cmd x msg) w k notes) (h c) : (model caps).Honest w h c := ⟨party.2 trivial, fun q => (T.corrupt ▸ (party.1 q).1 : clean _)⟩
theorem stays (T : Told (cmd x msg) w k notes) {s new} : ¬ (model caps).Agreed w s (hold x) new := fun ⟨aux, a⟩ => by
  have no (c n) : ¬ w.Started c n (.reshare (hold x) new aux) := fun e => by
    have := ((T.started ..).1 e).2; rcases n with _ | _ | _ | n <;> cases this
  cases s
  · obtain ⟨c, _, p⟩ := a; exact let ⟨n, e⟩ := party.1 p; no c n e
  · refine absurd a (not_le.2 ((card_eq_zero.2 (filter_eq_empty_iff.2 fun c _ p => ?_)).trans_lt two_pos))
    exact p.elim (fun p => let ⟨n, e⟩ := party.1 p; no c n e) (· (honest T _ _))
theorem line (T : Told (cmd x msg) w k notes) {s h} (l : (model caps).Line w s (hold x) h) : h = hold x := by
  induction l with
  | first => rfl
  | next _ a _ _ ih => exact absurd (ih ▸ a) (stays T)
theorem bears {P : ℕ → Prop} {i : DecidablePred P} (h : ∀ c, ¬ P c) : (model caps).tolerates com (@filter _ P i com.parties) :=
  Witness.bears fun c p => (h c p).elim
theorem protects (T : Told (cmd x msg) w k notes) (hk : 0 < k 0) (hn : (0, 0, .key (keyOn x)) ∈ notes) (s) : (model caps).Protects w s (hold x) := by
  refine ⟨.inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (T.started ..).2 ⟨hk, rfl⟩, (T.noted ..).2 hn⟩⟩, fun h r => ?_⟩
  obtain rfl : h = hold x := by
    induction r with
    | first => rfl
    | next _ a ih => exact absurd (ih ▸ a) (stays T)
  exact bears fun c p => p (honest T _ _)
theorem fixed_verify (key : Key) (k) : fixed table ((scheme caps).verify () key msg (sig0 k)) = .pure True :=
  (Hop.fixed_eval table (p := (scheme caps).verify () key msg (sig0 k)) fun _ _ _ _ _ => trivial).trans
    (congrArg _ (eq_true ((Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ k))))
theorem Leads.map {α β : Type} {p : Player α} {f : α → β} {t P} (h : Leads p t fun a => P (f a)) : Leads (f <$> p) t P := by
  rw [map_eq_pure_bind]; exact h.then fun _ _ h => ⟨_, mem_pure _, h⟩
theorem forges : Forges := fun msg => chance_pos (win := (model caps).unanswered 4) (.map (leads_opening.goes (by
  rintro _ ⟨w, ⟨g, live⟩, coins⟩ ⟨x, f, B, rfl, -, -, -, -, -, b, -, -, -, A⟩
  have T := (A msg).told
  have new : (model caps).New g.log g.log.Answered true 4 ⟨hold x, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line T l
    refine absurd e (not_le.2 (bears fun y p => p.elim (fun ⟨y, p⟩ => ?_) (· (honest T _ _))).1)
    obtain ⟨n, -, p⟩ := party.1 p; simpa using (T.noted ..).1 p
  refine (Can.leads (live := live) (g := g) (P := fun a c => True ∈ (fixed table ((model caps).unanswered 4 a c)).support)
    ((can_oracle _).then (by
      rintro _ _ ⟨rfl, rfl⟩
      refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
      refine (can_oracle _).then ?_; rintro _ c ⟨rfl, rfl⟩
      exact .pure (mem_then True (mem_then True (mem_of_eq (fixed_verify _ 0)) (mem_true ⟨trivial, protects T one_pos (by simp) _⟩))
        (mem_true ⟨trivial, new⟩)))) w coins).mono fun _ _ ⟨_, e, h⟩ => e ▸ h.1)))
/-- After key generation, the batch on the engine. -/
theorem leads_loaded {key t} (o : Opened key t) : ∃ x, key = keyOn x ∧ ∃ f G X b B live g w coins, Keyed f x ∧ Tried G X ∧ live 1 0 ∧
    b.named 1 = some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩) ∧ b.drawn 1 = some G ∧ (∀ i, (i, 1, false) ∉ b.fetched) ∧ Fresh B 16 ∧
    (∀ msg, At (cmd x msg) g (upto 1) [(1, 0, .key key), (0, 0, .key key)] (two (held f x 0) (held f x 1)) b B) ∧
    Leads (batched 2 loaded ⟨1, key, 0, 0⟩) t fun r z => ∃ a, r = some a ∧ a = (G 0).pub 0 ∧ z = (w, (g, live), coins) := by
  obtain ⟨w₀, ⟨g, live⟩, coins⟩ := t
  obtain ⟨x, f, B, rfl, K, F, u, hw, hc, b, b₁, b₂, b₃, A⟩ := o
  obtain ⟨e, l, w, he, -, h2, -, -, -, go⟩ := leads_passed (t := loaded) ⟨nofun, on_eq ▸ Subset.rfl, le_rfl, le_rfl, by decide, by decide⟩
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
theorem noted {c : Config (scheme caps)} {j rest} (T : Told (cmd x msg) c.log (update (upto 3) 0 4)
    ((0, 3, .signature (sig0 j)) :: (rest ++ [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))]))) (h : ∀ y ∈ rest, y.2 = (2, .release [])) :
    True ∈ (fixed table ((model caps).delivered (⟨hold x, 0, 3⟩, request (keyOn x) msg) c)).support := by
  have notes (y) : y ∈ c.log.notes 0 3 ↔ y = .signature (sig0 j) := by
    have : c.log.Noted 0 3 y ↔ y = .signature (sig0 j) := (T.noted 0 3 y).trans (by simpa using fun q => nomatch h _ q)
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have cl (y : ℕ) : c.log.Clean y := ⟨party.2 trivial, fun q => (T.corrupt ▸ party.1 q : clean _)⟩
  have lv : (model caps).Live c.log true ⟨hold x, 0, 3⟩ (request (keyOn x) msg) := by
    refine ⟨T.corrupt ▸ id, (T.started ..).2 ⟨show 3 < 4 by decide, rfl⟩, ⟨Subset.rfl, le_rfl, fun y hy _ => ?_, .inl rfl⟩,
      bears fun y p => p (cl y), protects T (by decide) (by simp) _, .first⟩
    have hy : y = 0 ∨ y = 1 := by simpa [request] using hy
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨by rcases hy with rfl | rfl <;> decide, rfl⟩),
      (T.noted ..).2 (by rcases hy with rfl | rfl <;> simp [request])⟩), fun p => ?_,
      party.2 ⟨2, (T.started ..).2 ⟨by rcases hy with rfl | rfl <;> decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; cases h _ (by simpa using (T.noted ..).1 p)
  exact mem_then True (mem_then _ (mem_mapM _ fun y m => by obtain rfl := (notes y).1 m; exact mem_of_eq (fixed_verify _ j))
    (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (mem_true ⟨lv, trivial⟩)
theorem delivers : Delivers := fun msg => chance_pos (.map (leads_opening.goes fun _ _ o => by
  obtain ⟨x, rfl, f, G, X, b, B, live, g, w, coins, K, Tr, lv, b₁, b₂, b₃, F, A, go⟩ := leads_loaded o
  refine Leads.goes go ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Leads.goes ((can_sign msg K Tr lv b₁ b₂ b₃ F (A msg) (by simp)).leads w _) ?_
  rintro _ ⟨_, ⟨c, _⟩, _⟩ ⟨⟨⟨k, T⟩, tied⟩, -⟩
  exact ⟨_, mem_pure _, mem_then True (noted (rest := [_, _]) T (by simp)) (mem_true ⟨trivial, T.corrupt ▸ tied⟩)⟩))
attribute [local irreducible] layout in
theorem plain : Plain := fun Z C R t ok ht => by
  obtain ⟨a, u, out, e, h1, h2, h3, h4, h5, -, h6⟩ := Engine.Witness.past_zero Engine.Witness.reaches 0 (setup_ok ok) ht (rules_ok 0 t ht)
    (Joined.Witness.programs ht).1 (Joined.Witness.programs ht).2
  subst e
  generalize hp : a.points u = p
  refine ⟨a.t.to.toList.map (·, p, a.last.g), a, u, out, rfl, ⟨h1, h2, h3, h4, h5, fun ρ hρ => ?_⟩, h6⟩
  rw [hp]
  exact ⟨p, List.mem_map.2 ⟨ρ, Option.mem_toList.2 hρ, rfl⟩, rfl, fun _ _ => rfl⟩
end MoulinUnaided.Joined.Path
