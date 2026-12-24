import MoulinUnaided.Proof.Joined.WireSign
import MoulinUnaided.Witness.JoinedPath
import MoulinUnaided.Witness.QuantumWireWide
import MoulinUnaided.Proof.Logged
/-! # The joined protocol signs on real messages, and its goal can be reached

Two honest parties hold the key at `T = 2`. The relay passes on the messages of the engine's runs, and the padded messages,
commitments, openings and tags of the rounds that follow. It reads the public part of the nonce from the engine's replies, and it
stops when a step is refused or a message is missing. The goal asks that the signature is built from the signers' four rounds, and a
control shows that no network meets it when a signer is dead in one of these rounds. The chances are shown to be positive along one
path, on which the key, the matrix and the nonce are 0, the hash is constant and each key of the pair is the default one. They show
that each step of both halves can run in turn, and nothing on how often. No party is corrupt on these paths. -/
noncomputable section
namespace MoulinUnaided.Joined.WirePath
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Crs World Tossed)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps table com gen request sig0 mem_then mem_true mem_of_eq mem_lazy mem_unif mem_mapM accepts_table)
open _root_.MoulinUnaided.Joined.Path (pair clean str made loaded session batched Player Leads leads_passed keyed tried keyOn Keyed name0 fit0
  task_made task_loaded fixed_draws fixed_map' two upto cmd hold bat)
attribute [local irreducible] layout handed Engine.crs
variable {f : Functions} {α : Type}

/-- A move in the engine, as a call of the resource. -/
def inEngine (y : Engine.Move (rest caps pair ∅ 2).face) : Net f y.Reply :=
  (fun r => r.join.getD (match y with
    | .base _ | .start .. | .audit _ | .coin .. | .pass .. | .reply .. => none
    | .look => [])) <$> call (Move.ideal (S := Real J (suite f)) none (.inl (.engine y)))
def oracle (z : Oracle) : Net f z.Answer := call (Move.oracle (S := Real J (suite f)) z)
/-- Key generation on the engine, and the rounds that open the key. -/
def opening (f : Functions) : Stops f Key := do OptionT.mk ((session 0 made ⟨0, Witness.key0, 0, 0⟩).via inEngine); keygen
/-- Then a batch of four attempts on the engine, its load, and one attempt, which party 0 coordinates in its run 3. -/
def relay (f : Functions) (msg : Bytes) : Net f (Session τ × Request τ) :=
  (fun key => let k := key.getD Witness.key0; (⟨⟨k, com⟩, 0, 3⟩, request k msg)) <$> OptionT.run do
    let key ← opening f
    let pub ← OptionT.mk ((batched 2 loaded ⟨1, key, 0, 0⟩).via inEngine)
    sign key pub msg; pure key
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forger (f : Functions) (msg : Bytes) : Net f (Forgery τ) := do
  let key := (← (opening f).run).getD Witness.key0
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
abbrev wire (f : Functions) : Model (Real J (suite f)) := wired (board caps pair ∅ 2 4)
/-- The coordinator noted a valid signature, on the signers' own public part of the nonce and the sums of their padded messages. -/
def built : Goal (Real J (suite f)) (Session τ × Request τ) := fun x g => do
  pure ((← (wire f).delivered x g) ∧
    ∃ n, Witness.Built g.log (·, .none) (fun i => (g.state i).1.1) (fun _ _ _ => Witness.padded g.log id n x.2) 0 x.1 x.2)
/-- **An honest run on the engine and on real messages can end in a valid signature** that the honest coordinator builds from the four
rounds. -/
def Delivers : Prop := ∀ f msg, 0 < (wire f).adv (.random Oracle.law) ∅ built fun _ => relay f msg
/-- The input that starts round 1, 2, 3 or 4 of an attempt. -/
def starts : Fin 4 → Command τ ⊕ In → Prop
  | 0, .inl (.sign _) | 1, .inr (.W _) | 2, .inr (.v _) | 3, .inr (.sum _) => True
  | _, _ => False
/-- The same rules, where party `i` is dead in round `k` + 1: it takes no step there. -/
def dead (f : Functions) (i : ℕ) (k : Fin 4) : Model (Real J (suite f)) :=
  { wire f with allows w j n x := (wire f).allows w j n x ∧ ¬ (j = i ∧ starts k (x.map id (·.1))) }
/-- **Control.** If a signer is dead in one of the four rounds, no network meets the goal, whatever it hands to the coordinator. -/
def Needed : Prop := ∀ f i k A, (dead f i k).adv (.random Oracle.law) ∅ (fun x g => do pure ((← built x g) ∧ i ∈ x.2.signers)) A = 0
/-- **The goal is no empty event on the engine and on real messages.** -/
def Forges : Prop := ∀ f msg, 0 < wireForgery (Q := caps) (Z := pair) (C := ∅) (R := 2) (n := 4) f fun _ => forger f msg
/-- **A quantum adversary meets all premises and wins with a positive chance.** It is the relay, with no quantum call. -/
def Wins : Prop := ∀ f, ∃ 𝒜 : QuantumWire.Forger f caps pair ∅ 2 4, QuantumWire.Inside 𝒜 2 256 0 0 256 256 ∧ 0 < wireForgery f 𝒜.shadow

/-! ## The engine's runs -/
theorem lifted {p : Player α} (hp : p.Calls (isBase caps pair ∅ 2) 0) (g : Joined.Cfg caps) {c : Cfg f} {w z r}
    (hc : c.shared.1 = ((str, w), z)) (h : On (p.serve (real str 4) (w, (g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)) r) :
    Can (p.via inEngine) c fun a c' => a = r.1 ∧ c'.log = c.log ∧ c'.state = c.state ∧ c'.shared.2 = c.shared.2 ∧
      c'.shared.1 = ((str, r.2.1), (r.2.2.1.1.shared.1.1, r.2.2.1.2), r.2.2.2) := by
  induction p generalizing c w z with
  | ret a => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .pure ⟨rfl, rfl, rfl, rfl, hc⟩
  | draw d k ih =>
    obtain ⟨b, hb, h⟩ := On.draw.1 h
    obtain ⟨r', o, q⟩ := ih b (hp b) hc h
    exact ⟨r', On.draw.2 ⟨b, hb, o⟩, q⟩
  | ask y k ih =>
    have no : ¬ isBase caps pair ∅ 2 y = true := fun e => by have := hp.1; rw [e] at this; cases this
    obtain ⟨a, ha, h⟩ := On.split (p := real str 4 y _) h
    rw [On, (engine_real (n := 4) str (fun x e => no (by subst e; rfl)) w g z).fixed_eq, fixed_map', PMF.mem_support_map_iff] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨L, st, z₀, T⟩ := c
    obtain rfl : z₀ = _ := hc
    refine Can.then (p := inEngine y) (P := fun a c' => a = v.1.1 ∧ c' = ⟨L, st, ((str, v.1.2), v.2), T⟩)
      ⟨(v.1.1, ⟨L, st, ((str, v.1.2), v.2), T⟩), ?_, rfl, rfl⟩ ?_
    · rw [inEngine, serve_map, serve_call]
      refine On.map (a := (some (some v.1.1), _)) ?_ _
      rw [Model.answer, if_pos nofun]
      refine On.map (a := (some v.1.1, ((str, v.1.2), v.2), T)) ?_ _
      show On (_ <$> Prog.via _ (ite _ _ _)) _
      rw [if_neg no, via_self]
      exact (On.map hv _).map _
    · rintro _ _ ⟨rfl, rfl⟩
      exact ih _ (by simpa [no] using hp.2 v.1.1) rfl h
theorem session_calls {c : Engine.Move (rest caps pair ∅ 2).face → Bool} {k : ℕ} (hc : ∀ y, ¬ isBase caps pair ∅ 2 y → (c y).toNat ≤ k)
    (o) (t : Job pair ∅ 2) (v) : (session o t v).Calls c (k * 100) := by
  let T {β : Type} (p : Coin.Prog (Engine.Move (rest caps pair ∅ 2).face) Engine.Move.Reply β) (n : ℕ) := (ofCoins p).Calls c n
  have bind {β γ : Type} {p : Coin.Prog _ _ β} {g : β → Coin.Prog _ _ γ} {a b} (h : T p a) (h' : ∀ x, T (g x) b) : T (p >>= g) (a + b) := by
    show (ofCoins (p >>= g)).Calls c _
    rw [ofCoins_bind']; exact h.bind h'
  have one (y) (h : ¬ isBase caps pair ∅ 2 y) : T (Coin.call y) k := ⟨hc y h, fun _ => trivial⟩
  have each {β γ : Type} {g : β → Coin.Prog _ _ γ} (h : ∀ x, T (g x) k) (l : List β) : T (l.mapM g) (k * l.length) := by
    induction l with
    | nil => trivial
    | cons x l ih =>
      rw [List.mapM_cons]
      exact Prog.Calls.mono (bind (h x) fun _ => bind (b := 0) ih fun _ => trivial) (by simp only [List.length_cons]; nlinarith)
  have roll {β : Type} (d : β) {g} (h : ∀ x y, T (g x y) k) :
      T (Engine.Witness.roll (t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)) d g) (k * 4) := by
    refine Prog.Calls.mono (bind (b := 0) (each (fun x => h _ _) _) fun _ => trivial) (Nat.mul_le_mul_left k ?_)
    rw [List.length_zipIdx, List.length_append, length_sort, length_sort]
    exact add_le_add (card_le_univ _) (card_le_univ _)
  have fold {β : Type} {g : β → ℕ → Coin.Prog _ _ β} (h : ∀ r x, T (g r x) (k * 4)) (l : List ℕ) (r) : T (l.foldlM g r) (k * 4 * l.length) := by
    induction l generalizing r with
    | nil => trivial
    | cons x l ih =>
      rw [List.foldlM_cons]
      exact Prog.Calls.mono (bind (h r x) ih) (by simp only [List.length_cons]; nlinarith)
  refine Prog.Calls.mono (bind (a := k * 4) (b := k * 4 * 21 + k) (roll _ fun _ _ => ?_) fun first => bind ?_ fun _ => ?_) (by omega)
  · exact one _ nofun
  · refine Prog.Calls.mono (fold (fun _ _ => ?_) _ first) (by
      rw [List.length_range]; exact Nat.mul_le_mul_left _ (by cases Layout.kindOf t <;> simp [Layout.Kind.last]))
    refine roll _ fun _ _ => ?_
    exact one _ nofun
  · exact one _ nofun
theorem forger_calls (c : Move (Real J (suite f)) → Bool) (msg) : (forger f msg).Calls c 256 := by
  have th {α β : Type} {p : Stops f α} {k : α → Stops f β} {a} (h : p.run.Calls c a) (b) (h' : ∀ x, (k x).run.Calls c b) : (p >>= k).run.Calls c (a + b) :=
    h.bind fun | some x => h' x | none => trivial
  have n {α β : Type} (x : Option α) {k : α → Stops f β} {b} (h : ∀ x, (k x).run.Calls c b) : (need x >>= k).run.Calls c b :=
    zero_add b ▸ th (p := need x) (a := 0) trivial b h
  have g (i x e) : (go (f := f) i 0 x e).run.Calls c 1 := (Prog.Calls.call_one _).map
  have r (x e) : (round (f := f) 0 x e).run.Calls c 2 := th (g ..) 1 fun _ => th (g ..) 0 fun _ => n _ fun _ => n _ fun _ => trivial
  have v (x p) : (vow (f := f) 0 x p).run.Calls c 4 := th (g ..) 3 fun _ => th (g ..) 2 fun _ => n _ fun _ => n _ fun _ =>
    th (g ..) 1 fun _ => th (g ..) 0 fun _ => n _ fun _ => n _ fun _ => trivial
  have z (x e) : (close (f := f) 0 x e).run.Calls c 2 := th (g ..) 1 fun _ => th (g ..) 0 fun _ => n _ fun _ => trivial
  have k : (keygen (f := f)).run.Calls c 16 := th (r ..) 14 fun _ => th (r ..) 12 fun _ => th (v ..) 8 fun _ =>
    th (r ..) 6 fun _ => n _ fun _ => n _ fun _ => th (v ..) 2 fun _ => th (z ..) 0 fun _ => trivial
  refine Prog.Calls.bind_le (a := 100 + 16) (b := 4) (th (Prog.Calls.via (k := 1) (o := fun _ => true) (fun _ => (Prog.Calls.call_one _).map)
    (session_calls (k := 1) (fun _ _ => le_rfl) _ _ _)) 16 fun _ => k) (fun _ => (Prog.Calls.call_one _).bind (b := 3) fun _ =>
      Prog.Calls.bind (a := 2) (b := 1) (Prog.Calls.via (k := 1) (o := fun _ => true) (fun _ => Prog.Calls.call_one _)
        (Prog.Calls.digest (k := 1) (fun _ => Prog.Calls.call_one _) _ _)) fun _ => (Prog.Calls.call_one _).bind (b := 0) fun _ => trivial) (by omega)

/-! ## The win -/
theorem can_oracle (z : Oracle) (c : Cfg f) : Can (oracle z) c fun r c' => r = table z ∧ c' = c := ⟨(table z, c), .pure _, rfl, rfl⟩
theorem can_plain {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Cfg f) :
    Can (p.via oracle) c fun r c' => r = Hop.eval table p ∧ c' = c := by
  induction p with
  | ret => exact .pure ⟨rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih => exact (can_oracle z c).then fun _ _ ⟨e, e'⟩ => by subst e e'; exact ih _ (n _)
def start (f : Functions) : Cfg f := ⟨⟨(), []⟩, fun _ => ((.init, ∅), .init _), ((str, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _, fun _ => none⟩
theorem can_open : Goes (opening f) (start f) fun key c => ∃ x s w live coins l H b, key = keyOn x ∧ Keyed s x ∧ Both l H 16 ∧
    Engine.Witness.Used w {made} 1 ∧ w.runs.length = 2 ∧ List.length coins ≤ 1 ∧ b.named 1 = none ∧ b.count = (1, 0, 0) ∧ (∀ i, (i, 1, false) ∉ b.fetched) ∧
    ∀ msg, At (cmd x msg) ((str, w), live, coins) c (upto 1) [(1, 0, .key key), (0, 0, .key key)] (two (Path.held s x 0) (Path.held s x 1)) l b := by
  obtain ⟨e, l, w, he, h1, -, hl, u, hw, go⟩ := leads_passed (t := made) ⟨fun _ h => by cases h; exact Path.on_eq ▸ le_rfl, trivial⟩ (by simp [Layout.kindOf])
    (w₀ := ⟨[], [], [], []⟩) (ts := ∅) (κ := 0) ⟨nofun, nofun, nofun, le_rfl⟩ id (fun _ => two_pos) ((Nat.zero_add _).trans_le ((card_le_univ _).trans (by decide)))
  obtain ⟨g, hg, z, K⟩ := keyed ⟨0, Witness.key0, 0, 0⟩ he (h1 rfl)
  obtain ⟨r, hr, e₀, er⟩ := (go ⟨0, Witness.key0, 0, 0⟩ (Cfg.start ∅ caps 0) (fun _ _ => False) [] g two_pos
    (by rw [task_made]; exact ⟨rfl, by erw [name0]; simp⟩) hg).1
  refine Can.then (lifted (session_calls (k := 0) (fun _ h => by simp [h]) _ _ _) (Cfg.start ∅ caps 0) (c := start f) rfl hr) ?_
  rintro _ c ⟨rfl, e₁, e₂, e₃, e₄⟩
  rw [e₀]
  show Goes keygen c _
  rw [er] at e₄
  simp only [task_made, show (Cfg.start ∅ caps 0).shared.1.1 = Prep.empty from rfl, name0] at e₄
  have told : Told (cmd z []) c.log (upto 0) [] := by
    rw [e₁]
    exact ⟨funext fun i => by simp [Log.Corrupt, start, clean], fun _ _ _ => by simp [Log.Started, start, upto], fun _ _ _ => by simp [Log.Noted, start]⟩
  have tame : Tame c.shared.2 := by rw [e₃]; exact ⟨fun _ _ h => (by cases h), fun _ _ h => by cases h⟩
  refine (can_keygen (u := ((str, w), _, _)) K (Path.one []) rfl (N := ⟨0, 0, 0, 0, 0, 0, 0⟩) ?_ ?_ ?_
    ⟨told, fun i => by rw [e₂]; exact ⟨rfl, rfl, fun n h => by simp [upto] at h⟩, e₄, tame⟩).mono ?_
  · simp
  · simp
  · rfl
  rintro _ c ⟨rfl, l', H, B, A⟩
  refine ⟨z, g, w, _, _, l', H, _, rfl, K, B, by simpa [Engine.Task.to] using u, hw.trans (by decide), by simpa [Engine.Task.to] using hl, ?_, rfl, fun i => ?_,
    fun msg => ⟨⟨A.told.corrupt, fun i n t => (A.told.started i n t).trans (and_congr_right fun h => ?_), A.told.noted⟩, A.state, A.shared, A.tame⟩⟩
  · simp [Prep.give, Prep.empty]
  · simp [Prep.give, Prep.empty]
  · obtain rfl : n = 0 := by unfold upto at h; split_ifs at h <;> omega
    rfl
section
variable {x : Keying} {msg : Bytes} {w : Log (Real J (suite f))} {k notes} (T : Told (cmd x msg) w k notes)
theorem party {c : ℕ} {P : ℕ → Prop} : w.Party c P ↔ P c := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨c, rfl, p⟩⟩
theorem few {P : ℕ → Prop} {d} (h : ∀ j, ¬ P j) : ¬ 2 ≤ #(@filter _ P d com.parties) := not_le.2 (Path.bears h).1
theorem verifies (key : Key) (j) : On ((Real J (suite f)).verify () key msg (sig0 j)) True := mem_of_eq
  ((Hop.fixed_eval table (p := (Real J (suite f)).verify () key msg (sig0 j)) fun _ _ _ _ _ => trivial).trans
    (congrArg _ (eq_true ((Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg table (call <| Oracle.hash ·) (fun _ => rfl) _ j)))))
include T
theorem honest (h c) : (wired (board caps pair ∅ 2 4)).Honest w h c := ⟨party.2 trivial, fun q => (T.corrupt ▸ (party.1 q).1 : clean _)⟩
theorem stays {s new} : ¬ (wired (board caps pair ∅ 2 4)).Agreed w s (hold x) new := fun ⟨aux, a⟩ => by
  have no (c n) : ¬ w.Started c n (.reshare (hold x) new aux) := fun e => by
    have := ((T.started ..).1 e).2; rcases n with _ | _ | _ | n <;> cases this
  cases s
  · obtain ⟨c, _, p⟩ := a; exact let ⟨n, e⟩ := party.1 p; no c n e
  · exact few (fun c p => p.elim (fun p => let ⟨n, e⟩ := party.1 p; no c n e) (· (honest T _ _))) a
theorem protects (hk : 0 < k 0) (hn : (0, 0, .key (keyOn x)) ∈ notes) (s) : (wired (board caps pair ∅ 2 4)).Protects w s (hold x) := by
  refine ⟨.inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (T.started ..).2 ⟨hk, rfl⟩, (T.noted ..).2 hn⟩⟩, fun h r => ?_⟩
  obtain rfl : h = hold x := by
    induction r with
    | first => rfl
    | next _ a ih => exact absurd (ih ▸ a) (stays T)
  exact Path.bears fun c p => p (honest T _ _)
end
theorem adv_pos {win : Goal (Real J (suite f)) α} {p : Net f α} (h : Can p (start f) fun a c => On (win a c) True) :
    0 < (wired (board caps pair ∅ 2 4)).adv (.random Oracle.law) ∅ win fun _ => p := by
  obtain ⟨r, hr, w⟩ := h
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ nofun
  have s : On (Engine.draws (Engine.crs : Engine.M (Crs (pair.setup ∅ 2)))) str := by
    rw [On, fixed_draws]; exact Moulin.Proof.Wit.pathString_mem (G := box pair ∅ 2)
  refine On.bind (a := r) (On.bind (a := ((), (start f).state, (start f).shared)) ?_ ?_) w
  · show On (_ <$> Prog.via _ (_ >>= _)) _
    rw [via_self]
    exact On.map (a := ((), fun _ => (Machine.init, ∅), (start f).shared.1)) (On.bind s (On.pure _)) _
  · rw [show (∅ : Finset ℕ).toList = [] from toList_empty]
    exact hr
theorem ends {β : Type} {p : Stops f α} {j : Option α → β} {c : Cfg f} {P} (h : Goes p c fun a => P (j (some a))) : Can (j <$> p.run) c P := by
  rw [map_eq_pure_bind]; exact Can.then h fun _ _ ⟨_, e, q⟩ => .pure (e ▸ q)
theorem forges : Forges := fun f msg => adv_pos (Can.then can_open (by
  rintro _ c ⟨_, rfl, x, s, w, live, coins, l, H, b, rfl, -, -, -, -, -, -, -, -, A⟩
  have T := (A msg).told
  have new : (wired (board caps pair ∅ 2 4)).New c.log c.log.Answered true 4 ⟨hold x, msg, sig0 0⟩ := fun h l => by
    obtain rfl : h = hold x := by induction l with
      | first => rfl
      | next _ a _ _ ih => exact absurd (ih ▸ a) (stays T)
    rintro ⟨r, -, en, -⟩
    exact few (fun j p => p.elim (fun ⟨y, p⟩ => by obtain ⟨n, -, p⟩ := party.1 p; simpa using (T.noted ..).1 p) (· (honest T _ _))) en
  refine (can_oracle _ c).then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
  refine (can_oracle _ _).then ?_; rintro _ _ ⟨rfl, rfl⟩
  exact .pure (mem_then True (mem_then True (verifies _ 0) (mem_true ⟨trivial, protects T one_pos (by simp) _⟩)) (mem_true ⟨trivial, new⟩))))
theorem delivers : Delivers := fun f msg => adv_pos (ends (can_open.then (by
  rintro _ c ⟨x, s, w₀, live, coins, l₀, H, b, rfl, K, B, u, hw, hc, b₁, b₂, b₃, A⟩
  have A := A msg
  obtain ⟨e, l, w, he, -, h2, -, -, -, go⟩ := leads_passed (t := loaded) ⟨nofun, Path.on_eq ▸ Subset.rfl, le_rfl, le_rfl, by decide, by decide⟩
    (by simp [Layout.kindOf]) u nofun nofun (by rw [hw]; decide)
  obtain ⟨lv, G, hG, X, Tr⟩ := tried x he (h2 rfl)
  have nm : b.name caps (· ∈ (∅ : Finset ℕ)) 1 (bat x) ⟨0, 0, 0, 0, 0, 0, 0⟩ =
      { b with named := update b.named 1 (some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 1) } := by
    rw [Prep.name]; simp only [b₂]
    exact if_pos ⟨b₁, ⟨fit0, Subset.rfl, le_rfl⟩, by decide⟩
  rw [hw] at go
  let g₀ : Joined.Cfg caps := (Cfg.start ∅ caps 0).setSh ((b, 0), .init _)
  obtain ⟨r, hr, e₀, er⟩ := (go ⟨1, keyOn x, 0, 0⟩ g₀ live coins G (Nat.lt_succ_of_le hc)
    (by rw [task_loaded]; exact ⟨b₁, by rw [show g₀.shared.1.1 = b from rfl, nm]; simp⟩) hG).2 rfl (by rw [task_loaded]; exact mem_insert_self ..)
  refine Can.then (lifted (Prog.Calls.bind (b := 0) (session_calls (k := 0) (fun _ h => by simp [h]) _ _ _) fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
    g₀ (z := ((b, live), coins)) A.shared hr) ?_
  rintro _ c' ⟨rfl, e₁, e₂, e₃, e₄⟩
  rw [e₀]
  show Goes (sign _ _ _ >>= _) c' _
  rw [er] at e₄
  simp only [task_loaded, show g₀.shared.1.1 = b from rfl, nm] at e₄
  refine (can_sign msg K Tr (u := ((str, w), _, _)) ?_ (N := ⟨0, 0, 0, 0, 0, 0, 0⟩) ?_ ?_ ?_ B
    ⟨e₁ ▸ A.told, e₂ ▸ A.state, e₄, e₃ ▸ A.tame⟩ (by simp)).then ?_
  · show update live 1 _ 1 0
    rw [update_self]; exact lv
  · simp
  · simp
  · exact b₃
  rintro _ c ⟨⟨k, T⟩, tie⟩
  have notes (y) : y ∈ c.log.notes 0 3 ↔ y = .signature (sig0 k) := by
    have := T.noted 0 3 y
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false, show (3 = 2) = False from by decide,
      show (3 = 0) = False from by decide, false_and, and_false] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have cl (y : ℕ) : c.log.Clean y := ⟨party.2 trivial, fun q => (T.corrupt ▸ party.1 q : clean _)⟩
  have lv : (wired (board caps pair ∅ 2 4)).Live c.log true ⟨hold x, 0, 3⟩ (request (keyOn x) msg) := by
    refine ⟨T.corrupt ▸ id, (T.started ..).2 ⟨show 3 < 4 by decide, rfl⟩, ⟨Subset.rfl, le_rfl, fun y hy _ => ?_, .inl rfl⟩,
      Path.bears fun y p => p (cl y), protects T (by decide) (by simp) _, .first⟩
    have hy : y = 0 ∨ y = 1 := by simpa [request] using hy
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨by rcases hy with rfl | rfl <;> decide, rfl⟩),
      (T.noted ..).2 (by rcases hy with rfl | rfl <;> simp [request])⟩), fun p => ?_,
      party.2 ⟨2, (T.started ..).2 ⟨by rcases hy with rfl | rfl <;> decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using (T.noted ..).1 p
  exact .pure (mem_then True (mem_then True (mem_then _ (mem_mapM _ fun y m => by obtain rfl := (notes y).1 m; exact verifies _ k)
    (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩)) (mem_true ⟨lv, trivial⟩)) (mem_true ⟨trivial, _, tie⟩)))))
theorem needed : Needed := fun f i k A => by
  refine Witness.adv_zero (dead f i k) (fun | .step j _ x _ _ => ¬ (j = i ∧ starts k (x.map id (·.1))) | .corrupt _ => False)
    (fun _ _ _ _ _ _ h => h.2) (fun _ _ h => h) ∅ nofun _ (fun x g I => ?_) _ A
  refine Leaves.bind (P := fun v => v → i ∉ x.2.signers) (Leaves.bind (.of_forall (fun _ => trivial) _) fun _ _ => ?_) fun _ h q => h q.1 q.2
  rintro ⟨_, n, _, _, _, _, _, _, _, _, h⟩ hi
  obtain ⟨_, -, h⟩ := h i hi (I _)
  have no {L y} (s : Witness.padded g.log id n x.2 L y) : ¬ starts k (L.head?.elim (.inl (.sign x.2)) .inr) := fun q => by
    obtain ⟨v, -, s⟩ := s
    obtain ⟨y, _, _, m, e, -⟩ := s i hi
    exact I _ m ⟨rfl, e ▸ q⟩
  obtain ⟨_, _, _, _, r₁, -, r₂, r₃, r₄, -⟩ := h.2.2.2.2
  match k with
  | 0 => exact no r₁ trivial
  | 1 => exact no r₂ trivial
  | 2 => exact no r₃ trivial
  | 3 => exact no r₄ trivial
theorem wins : Wins := fun f => by
  obtain ⟨𝒜, e, u⟩ := QuantumWire.covers f caps pair ∅ 2 4 (fun _ => forger f []) 256 256 256 (fun _ => (forger_calls _ _).law)
    (fun _ => (forger_calls _ _).law) fun _ => forger_calls _ _
  exact ⟨𝒜, ⟨Path.pair_ok, rfl, ⟨by decide, by decide, by norm_num, by norm_num⟩, u, by norm_num⟩, e ▸ forges f []⟩
end MoulinUnaided.Joined.WirePath
