import Graupel.Adaptive.Whole.Witness.Bound
import Graupel.Adaptive.Whole.Witness.Controls
import Graupel.Proof.Release.Clear
import Graupel.Proof.Top.KeyChain
/-! # Graupel under adaptive corruption: the limit is small for the thief, proved -/
noncomputable section
namespace Graupel.Adaptive.Control
open Classical Finset Function Common Common.Threshold Graupel.Falls
open Graupel.Key (leaves_run leaves_served)
section
variable {Z α : Type} {V : Z → Type}
theorem top (p : Prog Z V α) : Leaves (fun _ => True) p := .of_forall (fun _ => trivial) p
theorem fixed_false (g) {p : Prog Z V Bool} (hp : Leaves (· = false) p) : fixed g p true = 0 := by
  induction p with
  | ret a => obtain rfl : a = false := hp; simp [fixed]
  | draw p k ih => simp only [fixed, PMF.bind_apply]; simp [fun b => ih b (hp b)]
  | ask x k ih => exact ih _ (hp _)
theorem pr_false (E : Env Z V) {p : Prog Z V Prop} (hp : Leaves Not p) : E.Pr p = 0 := by
  have law (s t) : lawWith E.answer p s (True, t) = 0 := by
    induction p generalizing s with
    | ret a => exact PMF.pure_apply_of_ne _ _ fun e => hp ((Prod.mk.inj e).1 ▸ trivial)
    | draw p k ih => simp only [lawWith, PMF.bind_apply]; simp [fun b => ih b (hp b)]
    | ask x k ih => simp only [lawWith, PMF.bind_apply]; simp [fun r : V x × E.σ => ih r.1 (hp r.1) r.2]
  have none (s) : ((lawWith E.answer p s).map Prod.fst) True = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨⟨a, t⟩, m, rfl⟩
    exact m (law s t)
  simp only [Env.Pr, Env.law, PMF.bind_apply, none, mul_zero, tsum_zero, ENNReal.toReal_zero]
theorem no_advantage {Q : Type} {R : Q → Type} [∀ x, Nonempty (R x)] (Γ : Bool → Game Unit R Bool)
    (last : ∀ b a s, (Γ b).last a s = Hop.lower (pure a)) {D : Prog Q R Bool} (h : Leaves (· = false) D) : advantage Γ D = 0 := by
  have z (b) : (Γ b).chance (fun _ => D) = 0 := by
    unfold Game.chance odds
    rw [fixed_false _ (leaves_run (Γ b) (P := (· = false)) (fun _ => h) (fun a s h => by rw [last]; exact h) ())]; rfl
  simp [advantage, z]
end

/-! ## A signature with a long response gives no solver an advantage -/
def Long (s : Sig) : Prop := ¬ size (centred s.z) < 524288 - 196
def Bad (o : Option (Bytes × Sig)) : Prop := ∀ f ∈ o, Long f.2
theorem refused {Z : Type} {V : Z → Type} (hash : Bytes → Prog Z V Out) (k msg) {s : Sig} (h : Long s ∨ s.ct = []) :
    Leaves Not (verify hash k msg s) := by
  refine (top _).bind fun ⟨mu, w1, c⟩ _ => (top _).bind fun o _ e => h.elim (fun l => l e.1) fun hx => ?_
  have := congrArg List.length (hx.symm.trans e.2)
  rw [take, List.length_take, List.length_ofFn] at this
  exact absurd this (by decide)
theorem no_forgery {Q Z β γ ρ σ : Type} {R : Q → Type} {V : Z → Type} (c : Proof.Sign.Code R V β γ ρ σ) (pk) {o} (h : Bad o) (s) :
    Leaves (· = false) (c.forges pk o s) := by
  cases o with
  | none => exact (rfl : false = false)
  | some f => exact (refused _ _ _ (.inl (h f rfl))).bind fun ok n => (top _).bind fun mu _ =>
      (show decide (ok ∧ mu ∉ s.1.mus) = false from decide_eq_false fun e => n e.1)
section
variable {B : Signer.Caller} (c : ∀ i, Leaves Bad (B i))
include c
theorem fresh_bad : (∀ i, Leaves Bad (Signer.tableless B i)) ∧ ∀ i, Leaves Bad (Signer.freshBlocks B i) := by
  have t : ∀ i, Leaves Bad (Signer.tableless B i) := leaves_run (Signer.toCore caps engine) c fun a s h => (show Bad a from h)
  exact ⟨t, leaves_run (Signer.toInner caps) t fun a s h => (show Bad a from h)⟩
set_option exponentiation.threshold 600 in
theorem no_machinery (rel) : Signer.machinery rel B = 0 := by
  obtain ⟨t, f⟩ := fresh_bad c
  have a1 : Signer.advOpening rel B = 0 :=
    no_advantage openingLwe (fun _ _ _ => rfl) (leaves_run (Signer.toOpening rel) c (fun a s h => no_forgery _ _ h _) ())
  have a2 : Signer.advCircular rel B = 0 :=
    no_advantage circular (fun _ _ _ => rfl) (leaves_run (Signer.toCircular rel) c (fun a s h => no_forgery _ _ h _) ())
  have a3 : Signer.advGenerator rel B = 0 :=
    no_advantage generator (fun _ _ _ => rfl) (leaves_run (Signer.toBlocks caps engine rel) t (fun a s h => no_forgery _ _ h _) ())
  have l : ∀ i, Leaves (· = false) ((Signer.toLock caps engine rel).run (Signer.freshBlocks B) i) :=
    leaves_run (Signer.toLock caps engine rel) f fun a s h => no_forgery _ _ h _
  have a4 : Signer.advLock rel B = 0 := sum_eq_zero fun m _ => no_advantage lockLwe (fun _ _ _ => rfl)
    (leaves_run (Centre.reduction (Proof.Sign.setup caps engine) m) l (fun a s h => (show a = false from h)) ())
  simp [Signer.machinery, a1, a2, a3, a4]
theorem no_key (rel) : Signer.advForgery rel B = 0 := by
  obtain ⟨-, f⟩ := fresh_bad c
  have l : ∀ i, Leaves Bad ((Signer.late caps engine).run (Signer.freshBlocks B) i) :=
    leaves_run (Signer.late caps engine) f fun a s h => (show Bad a from h)
  have o : ∀ i, Leaves (fun x : Bytes × Sig => Long x.2 ∨ x.2.ct = [])
      ((Signer.toForger rel).run ((Signer.late caps engine).run (Signer.freshBlocks B)) i) :=
    leaves_run (Signer.toForger rel) l fun a s h => by
      cases rel <;> cases a
      exacts [.inr rfl, .inl (h _ rfl), .inr rfl, .inl (h _ rfl)]
  refine pr_false _ ((top _).bind fun k _ => (o k.1).bind fun x hx => ?_)
  obtain ⟨m, s⟩ := x
  exact Leaves.bind (P := Not) (refused _ _ _ hx) fun a h e => h e.1
end

/-! ## The thief -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type}
theorem falls_front : ∀ (l : List Party) (w : Falls.Holding F T N), #(fallen w.log) < T → Leaves
    (fun r => #(fallen r.2.log) < T ∧ fallen w.log ⊆ fallen r.2.log ∧ ∀ j, (r.1 j).isSome → j ∈ fallen r.2.log)
    ((falls F T N l).serve (fronting F T N) w)
  | [], _, h => ⟨h, Subset.rfl, nofun⟩
  | j :: l, w, h => by
    have tail (y) (w' : Falls.Holding F T N) (h' : #(fallen w'.log) < T) (sub : fallen w.log ⊆ fallen w'.log)
        (hy : Option.isSome y → j ∈ fallen w'.log) :
        Leaves (fun r => #(fallen r.2.log) < T ∧ fallen w.log ⊆ fallen r.2.log ∧ ∀ i, (r.1 i).isSome → i ∈ fallen r.2.log)
          (((falls F T N l).bind fun r => pure (update r j y)).serve (fronting F T N) w') := by
      rw [Law.serve_bind]
      refine (falls_front l w' h').bind fun r u => ⟨u.1, sub.trans u.2.1, fun i m => ?_⟩
      by_cases e : i = j
      · subst e
        have m : (update r.1 i y i).isSome := m
        rw [update_self] at m; exact u.2.1 (hy m)
      · exact u.2.2 i ((congrArg Option.isSome (update_of_ne e ..)).symm.trans m)
    have step : Leaves (fun r => (r.2 = w ∧ r.1 = none) ∨ (#(fallen w.log) + 1 < T ∧ r.2.log = w.log.add (.corrupt j)))
        (fronting F T N (.corrupt j) w) := by
      show Leaves _ (ite _ _ _)
      split_ifs with c
      exacts [(top _).bind fun _ _ => Or.inr ⟨c.1, rfl⟩, Or.inl ⟨rfl, rfl⟩]
    refine step.bind fun r u => ?_
    rcases u with ⟨e, e'⟩ | ⟨c, e⟩
    · exact tail r.1 r.2 (e ▸ h) (e ▸ Subset.rfl) (by rw [e']; nofun)
    · refine tail r.1 r.2 ?_ ?_ fun _ => ?_ <;> rw [e]
      exacts [count_fall.trans_lt c, fun i m => mem_fallen.2 (corrupt_fall.2 (.inr (mem_fallen.1 m))), mem_fallen.2 (corrupt_fall.2 (.inl rfl))]
theorem thief_front (S : Finset Party) (msg) (one : 1 ≤ T) (size : #S = T) (i) : Leaves Bad ((front F T N).run (thief F T N S msg) i) := by
  unfold Layer.run aside
  refine Leaves.bind (P := fun r => Bad r.1) (leaves_served (P := Bad) _ ?_ _) fun r h => (show Bad r.1 from h)
  refine Leaves.bind (P := fun y : Falls.Given E × Falls.Holding F T N => y.2.log.events = [])
    ((top _).bind fun _ _ => (top _).bind fun _ _ => (top _).bind fun _ _ => rfl) fun y h => ?_
  refine Leaves.bind (P := fun r : Forgery types × Falls.Holding F T N => Long r.1.sig) ?_ fun r l => ?_
  · show Leaves _ (((falls F T N S.toList).bind _).serve (fronting F T N) y.2)
    rw [Law.serve_bind]
    refine (falls_front F T N _ y.2 ?_).bind fun r u => ?_
    · rw [eq_empty_of_forall_notMem (s := fallen _) fun j m => by
        have := mem_fallen.1 m; rw [Log.Corrupt, h] at this; exact List.not_mem_nil this]
      exact one
    · rw [if_neg fun all => (size.ge.trans (card_le_card fun j m => u.2.2 j (all j m))).not_gt u.1]
      exact fun u => absurd ((le_sup (f := fun i => (centred Reuse.void.z i).natAbs) (mem_univ 0)).trans_lt u) (by decide +kernel)
  · show Bad (if Common.weight r.1.sig.h ≤ 55 then some (r.1.msg, r.1.sig) else none)
    split_ifs
    exacts [by rintro _ ⟨rfl⟩; exact l, nofun]
/-- While p is served, no party hashes anything. -/
def Mute (p : Player F T N α) : Prop :=
  ∀ g, Leaves (fun r => r.2.2 = g.2) (p.serve (fun x g => (Falls.toCollision F T N).host x g) g)
variable {F T N} in
theorem Mute.bind {p : Player F T N α} {k : α → Player F T N β} (h : Mute F T N p) (h' : ∀ a, Mute F T N (k a)) : Mute F T N (p.bind k) :=
  fun g => by rw [Law.serve_bind]; exact (h g).bind fun r e => e ▸ h' r.1 r.2
theorem mute_call (x) (h : ∀ i run y, x ≠ .step i run y) : Mute F T N (call x) := fun ⟨g, l⟩ => by
  refine Leaves.bind (P := fun r : x.Reply × Config (scheme F T N) × List (HashInput E) => r.2.2 = l)
    (Graupel.Release.via_leaves _ ?_) fun _ e => e
  cases x with
  | step => exact (h _ _ _ rfl).elim
  | _ => exact Leaves.map _ (.of_forall (fun _ => rfl) _)
theorem no_collision (S : Finset Party) (msg) : advCollision F T N (thief F T N S msg) = 0 := by
  have fall (l) : Mute F T N (falls F T N l) := by
    induction l with
    | nil => exact fun _ => rfl
    | cons j l ih => exact (mute_call F T N (.corrupt j) fun _ _ _ e => nomatch e).bind fun _ => ih.bind fun _ _ => rfl
  have ask (p : Prog Oracle Oracle.Ans Sig) : Mute F T N (lifted F T N (Graupel.Control.asks F T N p)) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw q k ih => exact fun g b => ih b g
    | ask z k ih => exact (mute_call F T N (.oracle (.inl z)) fun _ _ _ e => nomatch e).bind ih
  unfold advCollision Graupel.collision odds
  rw [fixed_false]; · rfl
  refine Leaves.bind (P := (· = none)) ?_ fun o h => by subst h; show decide _ = false; simp
  unfold Layer.run aside
  refine Leaves.bind (P := fun r => r.1 = none) (leaves_served (P := (· = none)) _ ?_ _) fun r h => (show r.1 = none from h)
  refine Leaves.bind (P := fun y : Falls.Given E × (Config (scheme F T N) × List (HashInput E)) => y.2.2 = [])
    ((top _).bind fun d _ => (show ([] : List (HashInput E)) = [] from rfl)) fun y h => ?_
  have mute : Mute F T N (thief F T N S msg y.1) := (fall _).bind fun _ => (ask _).bind fun _ _ => rfl
  refine (mute y.2).bind fun r e => ?_
  show (r.2.2 ×ˢ r.2.2).find? _ = none
  rw [e, h]; rfl
theorem small : Small := fun E F T N S msg rel ε q M one size => by
  have b : ∀ i, Leaves Bad ((Wide.imitate F T N).run ((front F T N).run (thief F T N S msg)) i) :=
    leaves_run (Wide.imitate F T N) (thief_front F T N S msg one size) fun a s h => (show Bad a from h)
  have c : ∀ i, Leaves Bad (central F T N (thief F T N S msg) i) := leaves_run (Sums.toSign E T) b fun a s h => (show Bad a from h)
  have z : Signer.machinery rel (central F T N (thief F T N S msg)) = 0 ∧ Signer.advForgery rel (central F T N (thief F T N S msg)) = 0 := by
    generalize central F T N (thief F T N S msg) = B at c ⊢
    exact ⟨no_machinery c rel, no_key c rel⟩
  rw [Sizes.reads E F T N _ rel ε q M z.1 z.2, no_collision, zero_add]
end Graupel.Adaptive.Control
