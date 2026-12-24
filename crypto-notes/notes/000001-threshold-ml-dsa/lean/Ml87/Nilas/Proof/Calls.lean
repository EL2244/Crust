import Ml87.Nilas.Proof.Plan
import Ml87.Nilas.Statement.Boxed
import Ml87.Common.Tools.Calls
import Ml87.Common.Hops.Proof.On
import Common.Hops.Proof.PassOwn
-- A copy of `Nilas.Proof.Calls` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The game as a first step, a host and a last step, and the counts of its calls -/
noncomputable section
namespace Nilas.Plan
open Common ShortLived Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {IK : Type} {b : ℕ}

/-! ## General rules -/
section General
variable {Q Q' α β σ κ ι : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}
theorem calls_mapM {l : List ι} {f : ι → Prog Q R α} {c : ℕ} (h : ∀ i ∈ l, (f i).Calls o c) :
    (l.mapM f).Calls o (l.length * c) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact Prog.Calls.bind_le (h i (by simp)) (fun _ => Prog.Calls.bind (b := 0) (ih fun j hj => h j (by simp [hj]))
      fun _ => trivial) (by simp [Nat.succ_mul]; omega)
/-- A count of what follows may read a condition that each result meets. -/
theorem calls_bind_leaves {p : Prog Q R α} {f : α → Prog Q R β} {E : α → Prop} {a c : ℕ} (hp : p.Calls o a)
    (l : Leaves E p) (hf : ∀ x, E x → (f x).Calls o c) : (p >>= f).Calls o (a + c) := by
  induction p generalizing a with
  | ret x => exact (hf x l).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (hp x) (l x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r) (l r)
    rwa [show a + c - (o x).toNat = a - (o x).toNat + c by have := hp.1; omega]
theorem leaves_imp {p : Prog Q R α} {E E' : α → Prop} (l : Leaves E p) (h : ∀ a, E a → E' a) : Leaves E' p := by
  induction p with
  | ret x => exact h x l
  | draw q k ih => exact fun x => ih x (l x)
  | ask x k ih => exact fun r => ih r (l r)
theorem leaves_via {p : Prog Q R α} {E : α → Prop} (l : Leaves E p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves E (p.via g) := by
  induction p with
  | ret x => exact l
  | draw q k ih => exact fun x => ih x (l x)
  | ask x k ih => exact Hop.leaves_bind (p := g x) (Hop.leaves_true _) fun r _ => ih r (l r)
/-- A host may carry a constant in its state. -/
theorem serve_const (h : κ → (x : Q) → σ → Prog Q' R' (R x × σ)) (c : κ) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (u : κ × σ) => (fun r => (r.1, u.1, r.2)) <$> h u.1 x u.2) (c, s) =
      (fun r => (r.1, c, r.2)) <$> p.serve (h c) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun x => ih x s)
  | ask x k ih =>
    refine (Law.map_bind ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
end General

/-! ## The game in three parts -/
variable (P I)
def first (n : ℕ) : Code I.PK P.b (((Rho × Mat) × List I.PK) × Held P I) := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  pure ((a, keys.map (·.1)), (a, keys), ⟨keys, [], fun _ => none, 0, []⟩)
variable {P I}
theorem run_play {β : Type} (n : ℕ) (𝒜 : Adversary P I) (l : (Rho × Mat) × Output I × State P I → Code I.PK P.b β) :
    run P I n 𝒜 >>= l = Hop.play (first P I n) (step P I) (fun out s => l (s.1.1, out, s.2)) 𝒜 := by
  unfold run Hop.play first
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun ks => ?_))
  have e := serve_const (fun (c : (Rho × Mat) × List (I.PK × I.SK)) x g => (host P I c.1 x g).via (signing P I c.2))
    (a, List.ofFn ks) (𝒜 (a, (List.ofFn ks).map (·.1))) ⟨List.ofFn ks, [], fun _ => none, 0, []⟩
  rw [Hop.via_serve]
  have e' : Prog.serve (step P I) (𝒜 (a, (List.ofFn ks).map (·.1))) ((a, List.ofFn ks), ⟨List.ofFn ks, [], fun _ => none, 0, []⟩) =
    _ := e
  rw [e']
  exact (Law.map_bind (fun r : Output I × State P I => (r.1, (a, List.ofFn ks), r.2)) _
    fun r : Output I × Held P I => l (r.2.1.1, r.1, r.2.2)).symm
theorem lift_via {α : Type} (keys : List (I.PK × I.SK)) (p : Code I.PK P.b α) : (lift P I p).via (signing P I keys) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)

/-! ## Counts -/
/-- The mark `o` weighs a call of `H` at most `kH`, a commitment's point at most `kC` and any other point at most `kO`. -/
structure Marks (o : Point IK b → Bool) (kH kC kO : ℕ) : Prop where
  h : ∀ x, (o (.h x)).toNat ≤ kH
  share : ∀ h i op, (o (.share h i op)).toNat ≤ kC
  nonce : ∀ h i op, (o (.nonce h i op)).toNat ≤ kC
  list : ∀ L, (o (.list L)).toNat ≤ kO
  key : ∀ h S ds salt τ, (o (.key h S ds salt τ)).toNat ≤ kO
  turn : ∀ kid, (o (.turn kid)).toNat ≤ kO
  spin : ∀ kid mu salt ds, (o (.spin kid mu salt ds)).toNat ≤ kO
theorem Marks.all (o : Point IK b → Bool) : Marks o 1 1 1 := by
  constructor <;> intros <;> exact Bool.toNat_le _
/-- The most that one step of a party weighs. -/
def cost (T kH kC kO : ℕ) : ℕ := (T + 1) * kC + 2 * kH + 2 * kO
variable {kH kC kO : ℕ}
theorem calls_G {o : Point IK b → Bool} {x : Point IK b} {k : ℕ} (h : (o x).toNat ≤ k) : (G x).Calls o k :=
  (Prog.Calls.call x).mono h
theorem Marks.hash {o : Point IK b → Bool} (m : Marks o kH kC kO) (x : Bytes) : (hashH x : Code IK b Out).Calls o kH :=
  calls_G (x := .h x) (m.h x)
theorem zip_le {α β : Type} (l : List α) {l' : List β} {T : ℕ} (h : ¬ l'.length ≠ T) (k : ℕ) : (l.zip l').length * k ≤ T * k :=
  Nat.mul_le_mul_right _ (by rw [List.length_zip]; omega)
section Steps
variable {o : Point IK P.b → Bool} (m : Marks o kH kC kO) (a : Rho × Mat)
include m
theorem calls_offer (p L i s op) : (offer (IK := IK) P a p L i s op).Calls o (cost P.T kH kC kO) :=
  Prog.Calls.bind_le (calls_G (m.list _)) (fun _ => Prog.Calls.bind (b := 0) (calls_G (m.share ..)) fun _ => trivial)
    (by unfold cost; rw [Nat.add_mul]; omega)
omit a in
theorem calls_open (S ds salt sum τ) (r : Run IK P.b) : («open» P S ds salt sum τ r).Calls o (cost P.T kH kC kO) := by
  unfold «open»
  split_ifs
  any_goals trivial
  exact Prog.Calls.bind_le (calls_G (m.key ..)) (fun _ => Prog.Calls.bind (b := 0) (calls_G (m.turn _)) fun _ => trivial)
    (by unfold cost; omega)
theorem calls_finish (ops) (r : Run IK P.b) : (finish P a ops r).Calls o (cost P.T kH kC kO) := by
  unfold finish
  split
  · split_ifs with h
    · trivial
    · refine Prog.Calls.bind_le (b := 0) (calls_mapM fun _ _ => calls_G (m.share ..)) (fun _ => Prog.Calls.ite trivial trivial) ?_
      have := zip_le (by assumption : Opened).S h kC
      unfold cost; rw [Nat.add_mul]; omega
  · trivial
theorem calls_commit (y op) (r : Run IK P.b) : (commit P a y op r).Calls o (cost P.T kH kC kO) := by
  unfold commit
  split
  · split_ifs
    · exact Prog.Calls.bind_le (b := 0) (calls_G (m.nonce ..)) (fun _ => trivial) (by unfold cost; rw [Nat.add_mul]; omega)
    · trivial
  · trivial
theorem calls_reveal (n salt ds sum ctx M) (r : Run IK P.b) :
    (reveal P a n salt ds sum ctx M r).Calls o (cost P.T kH kC kO) := by
  unfold reveal
  split
  · split_ifs
    any_goals trivial
    exact Prog.Calls.bind_le (Prog.Calls.digest m.hash _ _)
      (fun _ => Prog.Calls.bind (b := 0) (calls_G (m.spin ..)) fun _ => trivial) (by unfold cost; omega)
  · trivial
theorem calls_answer (n ops) (r : Run IK P.b) : (answer P a n ops r).Calls o (cost P.T kH kC kO) := by
  unfold answer
  split
  · split_ifs with h
    any_goals trivial
    refine Prog.Calls.bind_le (b := 2 * kH + 0) (calls_mapM fun _ _ => calls_G (m.nonce ..)) (fun _ => Prog.Calls.ite trivial
      (Prog.Calls.bind (Prog.Calls.challengeOf m.hash _ _) fun _ => Prog.Calls.ite trivial trivial)) ?_
    have := zip_le (by assumption : Opened).S h kC
    unfold cost; rw [Nat.add_mul]; omega
  · trivial
end Steps

section Host
variable {o : Point I.PK P.b → Bool} (m : Marks o kH kC kO) {qI : ℕ} (hI : Bounded I qI)
include m
theorem calls_onH {α : Type} {p : Prog Bytes (fun _ => Out) α} (h : p.Calls (fun _ => true) qI) :
    (onH P I p).Calls o (kH * qI) := Prog.Calls.via (fun x => by simpa using m.hash x) h
omit m in
theorem calls_onRun {α : Type} {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} {c : ℕ} (hf : ∀ r, (f r).Calls o c)
    (keys ℓ g) : ((onRun P I ℓ g f).via (signing P I keys)).Calls o c := by
  unfold onRun
  split
  · split_ifs
    · trivial
    · rw [Hop.via_bind, lift_via]; exact Prog.Calls.bind_le (b := 0) (hf _) (fun _ => trivial) le_rfl
  · trivial
include hI
theorem calls_signBy (keys p msg) : ((signBy P I p msg).via (signing P I keys)).Calls o (kH * qI) := by
  refine Prog.Calls.bind_le (b := 0) (p := signing P I keys (.inr (p, msg))) ?_ (fun _ => trivial) le_rfl
  unfold signing
  dsimp only
  split
  · exact calls_onH m (hI.2.1 _ _)
  · trivial
/-- A message to the game weighs at most one step of a party and one signature. -/
theorem calls_host (a keys) {x : Move P I} (hx : ¬ x.isOracle) (g : State P I) :
    ((host P I a x g).via (signing P I keys)).Calls o (cost P.T kH kC kO + kH * qI) := by
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i =>
    unfold host
    dsimp only
    split
    · split_ifs
      · rw [Hop.via_bind]
        refine Prog.Calls.sample_bind fun s => ?_
        rw [Hop.via_bind]
        refine Prog.Calls.sample_bind fun op => ?_
        rw [Hop.via_bind, lift_via]
        exact Prog.Calls.bind_le (b := 0) (calls_offer m ..) (fun _ => trivial) (by omega)
      · trivial
    · trivial
  | «open» => exact (calls_onRun (calls_open m _ _ _ _ _) ..).mono (by omega)
  | commit ℓ => exact fun y op => (calls_onRun (calls_commit m a y op) ..).mono (by omega)
  | finish ℓ ops =>
    unfold host
    rw [Hop.via_bind]
    refine Prog.Calls.bind (calls_onRun (calls_finish m a ops) ..) fun y => ?_
    split
    · rw [Hop.via_bind]; exact Prog.Calls.bind_le (b := 0) (calls_signBy m hI ..) (fun _ => trivial) le_rfl
    · trivial
  | reveal =>
    unfold host
    rw [Hop.via_bind]
    exact Prog.Calls.bind_le (b := 0) (calls_onRun (calls_reveal m a _ _ _ _ _ _) ..) (fun _ => trivial) (by omega)
  | answer => exact (calls_onRun (calls_answer m a _ _) ..).mono (by omega)
  | other p ctx M =>
    unfold host
    dsimp only
    split
    · split_ifs
      · rw [Hop.via_map]; exact (calls_signBy m hI ..).map.mono (by omega)
      · trivial
    · trivial
  | corrupt p => unfold host; dsimp only; split <;> trivial
theorem calls_step {x : Move P I} (hx : ¬ x.isOracle) (s : Held P I) :
    (step P I x s).Calls o (cost P.T kH kC kO + kH * qI) := (calls_host m hI _ _ hx _).map
theorem calls_first (n : ℕ) : (first P I n).Calls o (n * (kH * qI)) :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ => calls_onH m hI.1) (fun _ => trivial) le_rfl
omit hI in
theorem calls_certVouch (a) (out : Output I) : (certVouch P I a out).Calls o kO :=
  Prog.Calls.bind_le (b := 0) (calls_G (m.list _)) (fun _ => trivial) le_rfl
omit hI in
theorem calls_apart (a) (out : Output I) (g : State P I) (v) : (apart P I a out g v).Calls o ((g.log.length + 1) * (2 * kH)) := by
  refine Prog.Calls.bind_le (Prog.Calls.digest m.hash _ _) (fun _ => Prog.Calls.bind (b := 0)
    (calls_mapM fun _ _ => Prog.Calls.digest m.hash _ _) fun _ => trivial) ?_
  rw [List.length_map, Nat.add_mul]
  have := Nat.mul_le_mul_right (2 * kH) (List.length_filter_le
    (fun e : ℕ × Vouch × Bytes => decide (e.2.1 = v ∧ e.2.2 ≠ formatted out.ctx out.M)) g.log)
  omega
end Host

/-! ## The log grows by at most one entry for each message -/
theorem log_onRun {α : Type} (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) (ℓ) (g : State P I) :
    Leaves (fun r => r.2.log = g.log) (onRun P I ℓ g f) := by
  unfold onRun
  split
  · split_ifs
    · rfl
    · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
  · rfl
theorem log_host (a) (x : Move P I) (g : State P I) :
    Leaves (fun r => r.2.log.length ≤ g.log.length + (!x.isOracle).toNat) (host P I a x g) := by
  have same {α : Type} {p : Full P I (α × State P I)} {k : ℕ} (h : Leaves (fun r => r.2.log = g.log) p) :
      Leaves (fun r => r.2.log.length ≤ g.log.length + k) p := leaves_imp h fun r e => by rw [e]; omega
  cases x with
  | point x => exact same (Hop.leaves_map _ fun _ => rfl)
  | offer p L i =>
    refine same ?_
    unfold host
    dsimp only
    split
    · split_ifs
      · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
          Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
      · rfl
    · rfl
  | «open» => exact same (log_onRun ..)
  | commit ℓ => exact same fun _ _ => log_onRun ..
  | finish ℓ ops =>
    refine same (Hop.leaves_bind (log_onRun _ ℓ g) fun y hy => ?_)
    split
    · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => hy
    · exact hy
  | reveal ℓ =>
    refine Hop.leaves_bind (log_onRun _ ℓ g) fun y hy => ?_
    show List.length (State.log _) ≤ _
    split
    · simp [hy, Move.isOracle]
    · simp [hy]
  | answer => exact same (log_onRun ..)
  | other p ctx M =>
    refine same ?_
    unfold host
    dsimp only
    split
    · split_ifs
      · exact Hop.leaves_map _ fun _ => rfl
      · rfl
    · rfl
  | corrupt p => refine same ?_; unfold host; dsimp only; split <;> rfl
theorem log_step (x : Move P I) (s : Held P I) :
    Leaves (fun r => r.2.2.log.length ≤ s.2.log.length + (!x.isOracle).toNat) (step P I x s) :=
  Hop.leaves_bind (leaves_via (log_host s.1.1 x s.2) _) fun _ h => h
theorem log_first (n : ℕ) : Leaves (fun y => y.2.2.log = []) (first P I n) :=
  Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl

/-! ## The game as a layer over any routing of its oracles -/
section Routed
variable {J Q α J' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
/-- A layer's own calls, from a bound for each message and a bound for the last step that reads a condition on the output
and a size of the state. -/
theorem mine_of {L : Layer J R α J' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} (size : L.σ → ℕ) (E : α → Prop) {w₀ w₁ N : ℕ}
    (host : ∀ x s, ¬ o x → Law.Spends c (L.host x s) w₀ fun y _ => size y.2 ≤ size s + 1)
    (last : ∀ a s, E a → size s ≤ N → Law.Calls c (L.last a s) w₁) {p : Prog Q R α} {s : L.σ} {m : ℕ}
    (l : Leaves E p) (h : Law.Calls (!o ·) p m) (i : size s + m ≤ N) : L.Mine o c p s (w₀ * m + w₁) := by
  induction p generalizing s m with
  | ret a => exact Law.calls_mono (last a s l (by omega)) (Nat.le_add_left _ _)
  | draw q k ih => exact fun y hy => ih y (l y) (h y hy) i
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    unfold Layer.Mine
    split_ifs with hx
    · exact fun r => by simpa [hx] using ih r (l r) (h2 r) (by simpa [hx] using i)
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact Hop.Pass.spends_up (host x s hx) (by rw [Nat.mul_add]; omega) fun y j j' e e' =>
        Hop.Pass.mine_mono (ih _ (l _) (h2 _) (by simp only [Nat.add_sub_cancel]; omega))
          (by simp only [Nat.add_sub_cancel, Nat.mul_add] at e' ⊢; omega)
variable {Z : Type} {V : Z → Type} {β : Type}
variable (P I) in
/-- The game's three parts, with each point of the protocol's hashes answered by `r` from calls below and private calls. -/
def routed (ν : (z : Z) → PMF (V z)) (r : (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (n : ℕ)
    (l : Output I → Held P I → Code I.PK P.b β) : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) Unit R' β :=
  ⟨Held P I, Z, V, ν, fun _ => (first P I n).via r, fun x s => (step P I x s).via r, fun out s => (l out s).via r⟩
theorem profile_routed (ν : (z : Z) → PMF (V z)) {r : (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans} (n : ℕ)
    (l : Output I → Held P I → Code I.PK P.b β) {o' : Q' → Bool} {c : ℕ → ℕ} (hr : ∀ x k, Hop.Weigh o' k (r x) (c k)) :
    (routed P I ν r n l).Profile Move.isOracle o' c := by
  intro x s hx
  cases x with
  | point x => exact ⟨r x, rfl, hr x⟩
  | _ => cases hx
/-- If each routed call makes at most one marked call, and the last step keeps to the count of the game's last test, the
layer makes at most `own` marked calls of its own. -/
theorem own_routed (ν : (z : Z) → PMF (V z)) {r : (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans} {n qS U w qI : ℕ}
    {l : Output I → Held P I → Code I.PK P.b β} {𝒜 : Adversary P I} (giv : Given P I qS U w qI 𝒜) {c : Q' ⊕ Z → Bool}
    (hr : ∀ x, Law.Calls c (r x) 1) (hl : ∀ out s, out.sigs.length ≤ w → s.2.log.length ≤ qS →
      (l out s).Calls (fun _ => true) (2 + P.T * qI + w * 7 + (qS + 1) * 2)) :
    (routed P I ν r n l).Own Move.isOracle c 𝒜 (own P n qS w qI) := by
  have m := Marks.all (IK := I.PK) (b := P.b) fun _ => true
  have via {γ : Type} {p : Code I.PK P.b γ} {k : ℕ} (h : p.Calls (fun _ => true) k) : Law.Calls c (p.via r) k := by
    simpa using Hop.calls_via (k := 1) h.law fun x => by simpa using hr x
  intro i
  refine Hop.Pass.spends_up (Hop.spends_of (via (calls_first m giv.1 n)) (leaves_via (log_first n) r)) ?_ fun y j j' e e' =>
    Hop.Pass.mine_mono (mine_of (L := routed P I ν r n l) (fun s : Held P I => s.2.log.length) (·.sigs.length ≤ w)
      (w₀ := cost P.T 1 1 1 + 1 * qI) (N := qS) (fun x s hx => ?_) (fun out s h h' => via (hl out s h h'))
      (giv.2 y.1).2.2 (giv.2 y.1).1.law (by simp [e])) ?_
  · unfold own; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (w * qI), Nat.zero_le (qS * qI)]
  · refine Hop.spends_of (via (calls_step m giv.1 hx s)) (leaves_via (leaves_imp (log_step x s) fun y h => ?_) r)
    simpa [hx] using h
  · have : n * (1 * qI) + ((cost P.T 1 1 1 + 1 * qI) * qS + (2 + P.T * qI + w * 7 + (qS + 1) * 2)) ≤ own P n qS w qI := by
      unfold own cost; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (w * qI)]
    omega
end Routed
end Nilas.Plan
