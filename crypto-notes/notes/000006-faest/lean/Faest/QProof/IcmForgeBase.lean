import Faest.Spec.QIdealForgery
import Faest.QProof.IcmBase
import Faest.QProof.QRes
import Faest.Proof.IdealForge
/-! Simulations that pass the cipher calls on. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx
variable {S T : Sig} {κ n m d : Nat} {α β σ τ : Type}

/-- A classical program with cipher calls. -/
def upQ (p : Prog (S.cipher κ n) α) : Prog (S.qcipher κ n d) α :=
  p.lift (S := S.cipher κ n) fun
    | .inl q => ask (S := S.qcipher κ n d) (.ask q)
    | .inr c => ask (S := S.qcipher κ n d) (.call c)

def extQ (h : Handler S (T.cipher κ n) σ) : Handler (S.qcipher κ n d) (T.qcipher κ n d) σ
  | .ask q, s => upQ (h q s)
  | .call c, s => (ask (S := T.qcipher κ n d) (.call c)).bind fun a => .pure (a, s)
  | .super u, s => (ask (S := T.qcipher κ n d) (.super u)).bind fun a => .pure (a, s)

def liftQ (g : (q : S.Q) → Prog (T.cipher κ n) (S.R q)) :
    (q : (S.qcipher κ n d).Q) → Prog (T.qcipher κ n d) ((S.qcipher κ n d).R q)
  | .ask q => upQ (g q)
  | .call c => ask (S := T.qcipher κ n d) (.call c)
  | .super u => ask (S := T.qcipher κ n d) (.super u)

theorem given_upQ (p : Prog (S.cipher κ n) α) (E) :
    (QProg.ofProg (upQ p) : CP S κ n m d α).given E = .ofProg (p.given E) := by
  induction p with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext ih)
  | query q k ih => cases q with
    | inl q => exact congrArg (QProg.query q) (funext ih)
    | inr c => exact ih _
theorem given_extQ (h : Handler S (T.cipher κ n) σ) (ov) (B : CP S κ n m d α) (s E) :
    QProg.given E (B.simulate (extQ h) ov s) = (B.given E).simulate (fun q s => (h q s).given E) ov s := by
  induction B generalizing s with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext fun i => ih i s)
  | query q k ih => cases q with
    | ask q =>
      refine (given_bind (.ofProg (upQ (h q s))) _ E).trans ?_
      rw [given_upQ]; exact congrArg (QProg.bind _) (funext fun r => ih r.1 r.2)
    | call c => exact ih _ s
    | super u => exact congrArg (QProg.gate _ _) (ih () s)
  | gate U hU k ih => exact congrArg (QProg.gate U hU) (ih s)
  | measure b k ih => exact congrArg (QProg.measure b) (funext fun r => ih r s)
  | qquery x put hk k ih => exact congrArg (QProg.qquery x _ _) (ih s)
theorem given_liftQ (g : (q : S.Q) → Prog (T.cipher κ n) (S.R q)) (B : CP S κ n m d α) (E) :
    QProg.given E (B.lift (liftQ g)) = (B.given E).lift fun q => (g q).given E := by
  induction B with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext ih)
  | query q k ih => cases q with
    | ask q =>
      refine (given_bind (.ofProg (upQ (g q))) _ E).trans ?_
      rw [given_upQ]; exact congrArg (QProg.bind _) (funext ih)
    | call c => exact ih _
    | super u => exact congrArg (QProg.gate _ _) (ih ())
  | gate U hU k ih => exact congrArg (QProg.gate U hU) ih
  | measure b k ih => exact congrArg (QProg.measure b) (funext ih)
  | qquery x put hk k ih => exact congrArg (QProg.qquery x _ _) ih
theorem upQ_le {P : (S.cipher κ n).Q → Bool} {P' : (S.qcipher κ n d).Q → Bool} (e : ∀ q, P' (.ask q) = P (.inl q))
    (e' : ∀ c, P' (.call c) = P (.inr c)) {p : Prog (S.cipher κ n) α} {j} (h : p.AtMost P j) : (upQ p).AtMost P' j :=
  AtMost.lift (fun q => by
    cases q
    · rw [← e]; exact atMost_ask (S := S.qcipher κ n d) _
    · rw [← e']; exact atMost_ask (S := S.qcipher κ n d) _) h
theorem upQ_zero {P' : (S.qcipher κ n d).Q → Bool} (e : ∀ q, P' (.ask q) = false) (e' : ∀ c, P' (.call c) = false)
    (p : Prog (S.cipher κ n) α) : (upQ p).AtMost P' 0 := upQ_le (P := fun _ => false) e e' (pFalse p 0)
theorem calls_upQ {p : Prog (S.cipher κ n) α} {c} (h : p.Calls c) :
    QProg.Calls (QProg.ofProg (upQ p) : CP S κ n m d α) 0 c := ⟨QProg.atMost_ofProg (upQ_zero (fun _ => rfl) (fun _ => rfl) p),
    QProg.atMost_ofProg (upQ_le (fun _ => rfl) (fun _ => rfl) h)⟩
theorem asks_upQ {p : Prog (S.cipher κ n) α} {P j} (h : p.Asks P j) :
    QProg.Asks (QProg.ofProg (upQ p) : CP S κ n m d α) P j := QProg.atMost_ofProg (upQ_le (fun _ => rfl) (fun _ => rfl) h)
theorem calls_bind {B : CP S κ n m d α} {f : α → CP S κ n m d β} {p c p' c'} (h : B.Calls p c)
    (k : ∀ a, (f a).Calls p' c') : QProg.Calls (B.bind f) (p + p') (c + c') := ⟨h.1.bind fun a => (k a).1, h.2.bind fun a => (k a).2⟩
theorem asks_bind {B : CP S κ n m d α} {f : α → CP S κ n m d β} {P j j'} (h : B.Asks P j)
    (k : ∀ a, (f a).Asks P j') : QProg.Asks (B.bind f) P (j + j') := QProg.AtMost.bind h k
theorem calls_mono {B : CP S κ n m d α} {p c p' c'} (h : B.Calls p c) (hp : p ≤ p') (hc : c ≤ c') : B.Calls p' c' := ⟨h.1.mono hp, h.2.mono hc⟩
/-- A query in `P` costs `a` classical calls. -/
theorem calls_extQ {h : Handler S (T.cipher κ n) σ} {P : S.Q → Bool} {a j p c : Nat}
    (hh : ∀ q s, (h q s).Calls (if P q then a else 0)) {B : CP S κ n m d α} (h1 : B.Asks P j) (h2 : B.Calls p c) (ov s) :
    QProg.Calls (B.simulate (extQ h) ov s) p (c + a * j) := by
  refine ⟨(QProg.atMost_simulate (c := 0) (fun q s => ?_) h2.1 h1 s).mono (by omega), QProg.atMost_simulate (fun q s => ?_) h2.2 h1 s⟩
  · cases q with
    | ask q => exact (upQ_zero (fun _ => rfl) (fun _ => rfl) _).mono (Nat.zero_le _)
    | call c => exact (atMost_ask (S := T.qcipher κ n d) _).map _
    | super u => exact (atMost_ask (S := T.qcipher κ n d) _).map _
  · cases q with
    | ask q => exact (upQ_le (fun _ => rfl) (fun _ => rfl) (hh q s)).mono (Nat.le_add_left _ _)
    | call c => exact (atMost_ask (S := T.qcipher κ n d) _).map _
    | super u => exact (atMost_ask (S := T.qcipher κ n d) _).map _
theorem asks_extQ {h : Handler S (T.cipher κ n) σ} {P : S.Q → Bool} {P' : T.Q → Bool} {a j : Nat}
    (hh : ∀ q s, (h q s).Asks P' (if P q then a else 0)) {B : CP S κ n m d α} (h1 : B.Asks P j) (ov s) :
    QProg.Asks (B.simulate (extQ h) ov s) P' (a * j) := by
  refine (QProg.atMost_simulate (n₁ := 0) (c := a) (fun q s => ?_) (QProg.atMost_false B 0) h1 s).mono (by omega)
  cases q with
  | ask q => exact (upQ_le (fun _ => rfl) (fun _ => rfl) (hh q s)).mono (Nat.le_add_left _ _)
  | call c => exact (atMost_ask (S := T.qcipher κ n d) _).map _
  | super u => exact (atMost_ask (S := T.qcipher κ n d) _).map _
theorem liftQ_eq (g : (q : S.Q) → Prog (T.cipher κ n) (S.R q)) (B : CP S κ n m d α) : B.lift (liftQ g) =
    (B.simulate (extQ fun q s => (g q).bind fun r => .pure (r, s)) (fun _ _ => none) ()).bind fun r => .pure r.1 := by
  induction B with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext ih)
  | query q k ih => cases q with
    | ask q =>
      simp only [QProg.simulate, QProg.lift, extQ, liftQ, upQ, lift_bind, QProg.ofProg_bind, QProg.bind_assoc]
      exact congrArg (QProg.bind _) (funext ih)
    | call c => exact congrArg (QProg.query _) (funext ih)
    | super u => exact congrArg (QProg.query _) (funext ih)
  | gate U hU k ih => exact congrArg (QProg.gate U hU) ih
  | measure b k ih => exact congrArg (QProg.measure b) (funext ih)
  | qquery x put hk k ih => exact congrArg (QProg.qquery x _ _) ih
theorem calls_liftQ {g : (q : S.Q) → Prog (T.cipher κ n) (S.R q)} {P : S.Q → Bool} {a j p c : Nat}
    (hh : ∀ q, (g q).Calls (if P q then a else 0)) {B : CP S κ n m d α} (h1 : B.Asks P j) (h2 : B.Calls p c) :
    QProg.Calls (B.lift (liftQ g)) p (c + a * j) := by
  rw [liftQ_eq]
  have := calls_extQ (h := fun q s => (g q).bind fun r => .pure (r, s)) (fun q _ => AtMost.map (hh q) _) h1 h2
    (fun _ _ => none) ()
  exact ⟨this.1.map _, this.2.map _⟩
theorem asks_liftQ {g : (q : S.Q) → Prog (T.cipher κ n) (S.R q)} {P : S.Q → Bool} {P' : T.Q → Bool} {a j : Nat}
    (hh : ∀ q, (g q).Asks P' (if P q then a else 0)) {B : CP S κ n m d α} (h1 : B.Asks P j) :
    QProg.Asks (B.lift (liftQ g)) P' (a * j) := by
  rw [liftQ_eq]
  exact QProg.AtMost.map (asks_extQ (h := fun q s => (g q).bind fun r => .pure (r, s))
    (fun q _ => AtMost.map (hh q) _) h1 (fun _ _ => none) ()) _
theorem asks_false (B : CP S κ n m d α) : B.Asks (fun _ => false) 0 := by
  have e : ∀ P : CQ S.Q κ n d → Bool, (∀ q, P q = false) → B.AtMost P (fun _ => false) 0 := fun P h =>
    funext h ▸ QProg.atMost_false B 0
  exact e _ fun q => by cases q <;> rfl
theorem atMost_given {B : CP S κ n m d α} {P : S.Q → Bool} {P₀ P' j}
    (h : B.AtMost (S := S.qcipher κ n d) P₀ P' j) (e : ∀ x, P₀ (.ask x) = P x) (E) : (B.given E).AtMost P P' j := by
  induction B generalizing j with
  | pure a => trivial
  | unif i k ih => exact fun i => ih i (h i)
  | query q k ih =>
    rw [QProg.atMost_query] at h
    cases q with
    | ask q =>
      refine QProg.atMost_query.2 ?_
      rw [e] at h; exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | call c => exact (ih _ (h.2 _)).mono (by split <;> omega)
    | super u => exact QProg.AtMost.mono (a := (k ()).given E) (ih _ (h.2 _)) (by split <;> omega)
  | gate U hU k ih => exact ih h
  | measure b k ih => exact fun r => ih r (h r)
  | qquery x put hk k ih =>
    rw [QProg.atMost_qquery] at h
    exact QProg.atMost_qquery.2 ⟨h.1, ih h.2⟩
/-- Two handlers that agree up to a map of the states. -/
theorem simulate_maps {h : Handler S T σ} {h' : Handler S T τ} {φ : σ → τ} {ov ov'}
    (e : ∀ q s, Ideal.Forge.Maps (fun r => (r.1, φ r.2)) (h q s) (h' q (φ s))) (eo : ∀ s, ov' (φ s) = ov s)
    (B : QProg S m d α) (s : σ) :
    B.simulate h' ov' (φ s) = (B.simulate h ov s).bind fun r => .pure (r.1, φ r.2) := by
  induction B generalizing s with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext fun i => ih i s)
  | query q k ih =>
    simp only [QProg.simulate]
    rw [e q s, QProg.ofProg_bind, QProg.bind_assoc, QProg.bind_assoc]
    exact congrArg (QProg.bind _) (funext fun r => ih r.1 r.2)
  | gate U hU k ih => exact congrArg (QProg.gate U hU) (ih s)
  | measure b k ih => exact congrArg (QProg.measure b) (funext fun r => ih r s)
  | qquery x put hk k ih => simp only [QProg.simulate, QProg.bind, eo, ih]

variable {C : Ctx}

/-- `F E` is one program with `qs` signing queries, `p` cipher calls in superposition and `p² + work 0 qs` classical ones. -/
def FamOK (C : Ctx) (F : (E : C.Ciph) → (C.withE E).QFam d α) (p qs : Nat) : Prop := ∀ (sel : C.Key → Bool) (pk : PK C.P),
  ∃ B : C.QAdv C.WSig d α, (∀ E, B.given E = F E sel pk) ∧ B.Asks WQ.isSign qs ∧ B.Calls p (p * p + C.work 0 qs)
/-- The final test makes at most `2 W` calls. -/
def FinOK (C : Ctx) (fin : (D : Ctx) → D.Final α) : Prop := ∀ (pk : PK C.P) a (v : C.View),
  ∃ t : C.Adv C.O Bool, (∀ E, t.given E = fin (C.withE E) pk a v) ∧ t.Calls (2 * C.W)

def treeTo (E : C.Ciph) : (q : TreeQ C) → Prog (C.withE E).TreeSig (C.TreeSig.R q)
  | .ro q => ask (S := (C.withE E).TreeSig) (.ro q)
  | .tree mu δ => (ask (S := (C.withE E).TreeSig) (.tree mu δ)).bind fun o => .pure ⟨o.1, o.2, o.3, o.4, o.5⟩

theorem bounded_given {A : C.QIForger} {q qs} (h : A.Bounded q qs) (E) :
    (C.withE E).QBounded (A.given E) (qBudget q qs) qs := fun pk =>
  ⟨fun t => atMost_given ((h pk).1 t) (fun _ => rfl) E, atMost_given (h pk).2.1 (fun _ => rfl) E⟩

end Faest.QI.Forge
