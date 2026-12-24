import Aggregate.Statement.QuantumTables
import Aggregate.Proof.Lazy
import Quantum.Lift.Proof.Layers
import Quantum.Main
import Quantum.Extract.Proof.ExactServe
/-! Code around a quantum program, and keyed functions in place of random ones. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Lazy.Proof
open _root_.Quantum.Extract (Ends)
open scoped ENNReal
variable {I J Q G G' Z α β σ τ : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {V : Z → Type} {S : Regs}

/-! ## Laws and means -/
/-- The host of closed programs. -/
def nobody : (x : Empty) → Unit → PMF (Unit × Unit) := fun x _ => x.elim
theorem wp_law (p : Closed α) (f : α → ℝ≥0∞) : wp p f = ∑' a, lawWith nobody p () a * f a.1 := by
  induction p with
  | ret a => exact (Common.avg_pure (a, ()) fun a => f a.1).symm
  | draw μ k ih => simp only [wp_draw, ih]; exact (Common.tsum_bind_mul _ _ _).symm
  | ask x k ih => exact x.elim
theorem via_eq (ρ : (x : Q) → Prog G RG (R x)) (p : Prog Q R α) :
    p.via ρ = (p.serve (fun x (u : Unit) => (ρ x).bind fun r => .ret (r, u)) ()).bind fun r => .ret r.1 := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => simp only [Prog.via, serve_ask, bind_assoc', ret_bind, ih]
namespace Same
variable {p p' p'' : Prog Q R α}
theorem refl' (p : Prog Q R α) : Same p p := fun _ _ _ => rfl
theorem symm' (u : Same p p') : Same p' p := fun _ h s => (u _ h s).symm
theorem trans' (u : Same p p') (v : Same p' p'') : Same p p'' := fun _ h s => (u _ h s).trans (v _ h s)
theorem bind' (u : Same p p') {f f' : α → Prog Q R β} (v : ∀ a, Same (f a) (f' a)) : Same (p.bind f) (p'.bind f') :=
  fun σ h s => by rw [lawWith_bind, lawWith_bind, u σ h s]; exact congrArg _ (funext fun r => v r.1 σ h r.2)
theorem serve' (u : Same p p') (h : (x : Q) → σ → Prog G RG (R x × σ)) (s : σ) : Same (p.serve h s) (p'.serve h s) :=
  fun τ g t => by rw [lawWith_serve, lawWith_serve, u]
theorem via' (u : Same p p') (ρ : (x : Q) → Prog G RG (R x)) : Same (p.via ρ) (p'.via ρ) := by
  rw [via_eq, via_eq]; exact bind' (serve' u _ _) fun _ => refl' _
theorem wp' {p p' : Closed α} (u : Same p p') (f : α → ℝ≥0∞) : wp p f = wp p' f := by rw [wp_law, wp_law, u]
end Same

/-- The side calls answered from `g`. -/
def side (g : (z : Z) → V z) : (x : Q ⊕ Z) → Prog Q R (Two R V x) | .inl x => call x | .inr z => .ret (g z)
theorem fixSide_via (g : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) α) : fixSide g p = p.via (side g) := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => cases x with
    | inl x => exact congrArg (Prog.ask x) (funext ih)
    | inr z => exact ih _

/-! ## Code around an attacker -/
theorem inside_same (A : Attacker I Q R α) (c : Code I R α J RG β) {o a j k q d h} (hA : A.Caps o j q d h)
    (pw : Law.Pointwise o a k c.host) (i : J) : Same ((A.inside c).shadow i) (c.run A.shadow i) := by
  refine Same.symm' (same_of_alike ?_)
  refine Alike.trans ?_ (Extract.alike_eq (_root_.Quantum.shadow_after (S := A.S) _ _ A.start).symm)
  exact Alike.bind_right _ fun y => shadow_serve c.last (hA.2 y.1) (fun f hf => stays_plain pw hf) _ _
theorem caps_served {t : Tree S Q R α} {o ok q d h} {a : G → Bool} {ok' k n} {P : α → Prop}
    {host : (x : Q) → σ → Prog G RG (R x × σ)} {fin : α → σ → Prog G RG β} (ht : t.Caps o ok q d h) (hE : Ends P t)
    (hh : ∀ x s, Law.Calls a (host x s) (k * (o x).toNat)) (hl : ∀ r s, P r → Law.Calls a (fin r s) n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve host s)) (s : σ) : (t.serve host fin s).Caps a ok' q d (k * h + n) := by
  induction t generalizing q d h s with
  | ret r => exact caps_after.2 (Law.spends_of_calls (hl r s hE) (by omega) fun _ _ _ => trivial)
  | draw μ f ih => exact fun b hb => ih b (ht b hb) (hE b hb) s
  | ask x f ih =>
    have e : k * h = k * (o x).toNat + k * (h - (o x).toNat) := by rw [← mul_add, Nat.add_sub_cancel' ht.1]
    exact caps_after.2 (Law.spends_of_calls (hh x s) (by omega) fun r m hm =>
      (ih r.1 (ht.2 r.1) (hE r.1) r.2).mono (fun _ u => u) le_rfl le_rfl (by omega))
  | act m op f ih => exact ⟨ht.1, fun i => ih i (ht.2 i) (hE i) s⟩
  | layer l f g ih => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 hE s⟩
theorem caps_inside (A : Attacker I Q R α) (c : Code I R α J RG β) {o ok q d h} {a : G → Bool} {ok' k n} {P : α → Prop}
    (hA : A.Meets o ok q d h) (hE : ∀ i, Ends P (A.tree i)) (hf : ∀ j, Law.Calls a (c.first j) 0)
    (hh : ∀ x s, Law.Calls a (c.host x s) (k * (o x).toNat)) (hl : ∀ r s, P r → Law.Calls a (c.last r s) n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve c.host s)) : (A.inside c).Meets a ok' q d (k * h + n) :=
  ⟨hA.1, fun j => caps_after.2 (Law.spends_of_calls (hf j) (Nat.zero_le _) fun y _ hm =>
    (caps_served (hA.2 y.1) (hE y.1) hh hl hok y.2).mono (fun _ u => u) le_rfl le_rfl hm)⟩
theorem ends_true (t : Tree S Q R α) : Ends (fun _ => True) t := by
  induction t with
  | ret r => trivial
  | draw μ f ih => exact fun b _ => ih b
  | ask x f ih => exact ih
  | act m op f ih => exact ih
  | layer l f g ih => exact ih
theorem law_calls {o : Q → Bool} {p : Prog Q R α} {n} (h : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw μ k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A routine with its side calls answered makes its other calls alone. -/
theorem plain_side {o : Q ⊕ Z → Bool} {a : Q → Bool} (ha : ∀ x, o (.inl x) → a x) (g : (z : Z) → V z)
    {f : Prog (Q ⊕ Z) (Two R V) β} {j n} (u : Law.Plain o f j) (v : Law.Calls Sum.isLeft f n) :
    Law.Plain a (fixSide g f) n := by
  induction f generalizing j n with
  | ret a => trivial
  | draw μ k ih => exact u.elim
  | ask x k ih => cases x with
    | inl x => exact ⟨ha x u.1, v.1, fun r => ih r (u.2.2 r) (v.2 r)⟩
    | inr z => exact ih _ (u.2.2 _) (v.2 _)
theorem right_eq : (Sum.isRight : Q ⊕ Z → Bool) = Sum.elim (fun _ => false) fun _ => true := funext fun x => by cases x <;> rfl
theorem calls_left {f : Prog (Q ⊕ Z) (Two R V) β} {j} (h : Law.Plain Sum.isRight f j) : Law.Calls Sum.isLeft f 0 := by
  induction f generalizing j with
  | ret a => trivial
  | draw μ k ih => exact h.elim
  | ask x k ih => cases x with
    | inl x => cases h.1
    | inr z => exact ⟨le_rfl, fun r => ih r (h.2.2 r)⟩
theorem caps_serves {B : Attacker I (Q ⊕ Z) (Two R V) α} (k : Keyed V) {c c' ok ok' q d n} (hB : B.Meets c' ok q d n)
    (hc : ∀ x, c' (.inl x) = c x) (hok : ∀ g f, ok f → ok' (fixSide g f)) : (k.serves B).Meets c ok' q d n :=
  ⟨hB.1, fun i _ _ => Lifting.caps_fixSide hc _ (hok _) (hB.2 i)⟩
theorem shadow_serves (B : Attacker I (Q ⊕ Z) (Two R V) α) (k : Keyed V) (i : I) :
    (k.serves B).shadow i = .draw k.ω fun κ => (B.shadow i).via (side (k.tab κ)) :=
  congrArg (Prog.draw k.ω) (funext fun κ => (shadow_fixSide _ _ _).trans (fixSide_via _ _))

/-! ## Keyed functions -/
variable [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
/-- The whole table is independent on all points. -/
theorem wise_whole (N : ℕ) : Wise (unif ((z : Z) → V z)) id N := by
  intro T _
  ext y
  have := unif_equiv (Equiv.piEquivPiSubtypeProd (· ∈ T) V) fun x => if y = x.1 then 1 else 0
  rw [Lazy.Proof.unif_prod] at this
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [PMF.map_apply]
  refine (tsum_congr fun a => ?_).trans (this.trans ?_)
  · split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁ h₂ | exact absurd h₂ h₁
  · rw [tsum_eq_single y fun b hb => by simp [Ne.symm hb]]
    simp only [if_true, PMF.tsum_coe, mul_one]
theorem keyed_mean {B : Attacker I (G ⊕ Z) (Two RG V) α} {a : G → Bool} {c j q d n} (k : Keyed V)
    (hB : B.Meets c (Law.Plain (Sum.elim a fun _ => true) · j) q d n) (hc : ∀ z, c (.inr z)) (hk : k.Wise (2 * j * q + n))
    (h : (x : G) → σ → Closed (RG x × σ)) (hs : ∀ x s, a x → ∃ r, h x s = .ret (r, s)) (i s) (f : α × σ → ℝ≥0∞) :
    wp (((k.serves B).shadow i).serve h s) f =
      ∑' g, unif ((z : Z) → V z) g * wp (((B.shadow i).via (side g)).serve h s) f := by
  let host (x : G) (u : σ × Unit) := (lawWith nobody (h x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
  have still : Still a host := fun x u hx => by
    obtain ⟨r, e⟩ := hs x u.1 hx
    exact ⟨r, by simp only [host, e, lawWith, PMF.pure_map]⟩
  have one {κ : Type} (ω : PMF κ) (tab) (w : Wise ω tab (2 * j * q + n)) := independent.1 G Z κ α _ RG V B.S (B.tree i)
    B.start a c j q d n ω tab host (s, ()) hB.1 (hB.2 i).unmark hc (Lifting.live_of_caps (hB.2 i) _) w still
  have e := (one k.ω k.tab hk).symm.trans (one _ id (wise_whole _))
  rw [shadow_serves, ← wp_draw, ← serve_draw, wp_law, wp_law, lawWith_serve, lawWith_serve]
  simp only [fixSide_via] at e
  exact congrArg (fun μ : PMF (α × σ × Unit) =>
    ∑' a, (μ.map fun r => ((r.1, r.2.1), r.2.2)) a * f a.1) e
theorem keyed_via {B : Attacker I (G ⊕ Z) (Two RG V) α} {c j q d n} (k : Keyed V)
    (hB : B.Meets c (Law.Plain (Sum.elim (fun _ => true) fun _ => true) · j) q d n) (hc : ∀ z, c (.inr z))
    (hk : k.Wise (2 * j * q + n)) (T : (x : G) → RG x) (i) (f : α → ℝ≥0∞) :
    wp (((k.serves B).shadow i).via fun x => .ret (T x)) f =
      ∑' g, unif ((z : Z) → V z) g * wp (((B.shadow i).via (side g)).via fun x => .ret (T x)) f := by
  simp only [via_eq (fun x => .ret (T x)), wp_bind, wp_ret]
  exact keyed_mean k hB hc hk _ (fun x s _ => ⟨T x, rfl⟩) i () _
end Aggregate.Quantum.Tables
