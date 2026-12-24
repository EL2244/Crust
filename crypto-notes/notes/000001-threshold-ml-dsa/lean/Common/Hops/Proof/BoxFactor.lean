import Common.Hops.Proof.BoxBase
/-! # The proof of Factors -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
variable {Q G α : Type} {R : Q → Type} {RG : G → Type}

/-- The layer that sends the call x to the call e x below and maps the verdict by fin. -/
def sending (e : Q → G) (fin : Bool → Bool) : Layer Unit (fun x => RG (e x)) Bool Unit RG Bool :=
  ⟨Unit, Empty, Nothing, fun z => z.elim, fun _ => .ret ((), ()), fun x u => .ask (.inl (e x)) fun r => .ret (r, u),
    fun b _ => .ret (fin b)⟩
theorem run_sending (e : Q → G) (fin : Bool → Bool) (B : Caller fun x => RG (e x)) :
    (sending e fin).run B () = ((B ()).via fun x => call (e x)).bind fun b => .ret (fin b) := by
  have all : ∀ (p : Prog Q (fun x => RG (e x)) Bool) T, Prod.fst <$> down (sending (RG := RG) e fin).ν
      ((p.serve (sending e fin).host ()).bind fun r => (sending e fin).last r.1 r.2) T =
      (p.via fun x => call (e x)).bind fun b => .ret (fin b) := by
    intro p
    induction p with
    | ret a => exact fun _ => rfl
    | draw q k ih => exact fun T => congrArg _ (funext fun b => ih b T)
    | ask x k ih => exact fun T => congrArg _ (funext fun r => ih r T)
  unfold Layer.run aside
  rw [serve_keeps]; exact all _ _
theorem fits_sending (e : Q → G) (fin : Bool → Bool) (B : Caller fun x => RG (e x)) {a c : G → Bool} (h : ∀ x, a (e x)) :
    (relayOf (sending e fin) ()).Fits (Frame.mark fun _ => true) a c (framed B) 1 0 := by
  refine fits_relayOf _ _ (fun x s _ => ⟨.ask (.inl (e x)) .ret, ⟨h x, Nat.one_pos, fun _ => trivial⟩, rfl⟩) fun _ => ?_
  show (sending (RG := RG) e fin).Mine _ _ (B ()) () 0
  induction B () with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact (if_pos rfl).mpr ih
/-- The run of a box with no state is the caller through its route. -/
theorem play_route {Z : Type} {V : Z → Type} (g : (x : Q) → Prog Z V (R x)) (B : Caller R) (d : Unit → Bool) (hd : d () = true) :
    play (pure ((), ())) (fun x u => (·, u) <$> g x) (fun b u => pure (b && d u)) B = ((B ()).via g).bind fun b => .ret (id b) := by
  show ((B ()).serve _ ()).bind _ = _
  rw [serve_via, Law.map_bind]
  simp only [hd, Bool.and_true]; rfl
theorem served_sending {Z : Type} {V : Z → Type} (e : Q → G) (fin : Bool → Bool) (B : Caller fun x => RG (e x))
    (g : (c : G) → Prog Z V (RG c)) : Prod.fst <$> ((sending e fin).run B ()).serve (fun c _ => (·, ()) <$> g c) () =
      ((B ()).via fun x => g (e x)).bind fun b => .ret (fin b) := by
  rw [serve_via g, Law.map_eq, Law.map_bind, bind_ret, run_sending]
  induction B () with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show (g (e x)).bind _ = ((g (e x)).bind _).bind _
    rw [Law.bind_assoc]; exact congrArg _ (funext ih)
theorem factors (fixes : Fixes) : Factors := by
  intro X P Y Z _ _ _ _ s B v M b pos le bounds
  have rule' := fun fin => (bounds 1 0).2 M pos X P Y Z s
    (relayOf (sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask fin) ()) le
    (fits_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask fin B fun _ => rfl)
  have rule := fun fin => run_relayOf (sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask fin) () B ▸ rule' fin
  have same (c : Bool) : (factoring Y Z s c).chance B =
      SmallRange.chance s c ((sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id).run B ()) := by
    cases c
    · exact ((fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1).trans (congrArg (fun p => (lazy _ p _ true).toReal)
        ((play_route call B _ (by simp)).trans (served_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id B
          fun c => call (R := fun x => Y × Z (s x)) c.point).symm))
    · exact ((fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1).trans (congrArg (fun p => (lazy _ p _ true).toReal)
        ((play_route (SmallRange.factored s) B _ (by simp)).trans (served_sending (RG := fun c : Probe X => Y × Z (s c.point))
          Probe.ask id B fun c => SmallRange.factored s c.point).symm))
  have one (c : Bool) : SmallRange.chance s c
      ((sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask fun _ => true).run B ()) = 1 := by
    cases c
    · refine (congrArg (fun p => (lazy _ p _ true).toReal) (served_sending (RG := fun c : Probe X => Y × Z (s c.point))
        Probe.ask (fun _ => true) B fun c => call (R := fun x => Y × Z (s x)) c.point)).trans ?_
      simp only [lazy_true]; simp
    · refine (congrArg (fun p => (lazy _ p _ true).toReal) (served_sending (RG := fun c : Probe X => Y × Z (s c.point))
        Probe.ask (fun _ => true) B fun c => SmallRange.factored s c.point)).trans ?_
      simp only [lazy_true]; simp
  have e0 : 0 ≤ v.factor 1 0 M := by
    have := (rule fun _ => true).1
    rw [one, one, Near, add_zero, Real.sqrt_one, Real.le_sqrt' one_pos] at this; linarith
  have nn (c : Bool) : 0 ≤ (factoring Y Z s c).chance B := ENNReal.toReal_nonneg
  have fin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Near a b 0 (v.factor 1 0 M)) : a ≤ b + v.factor 1 0 M := by
    rwa [Near, add_zero, Real.sqrt_le_sqrt_iff (by linarith)] at h
  cases b
  · exact fin _ _ (nn _) (nn _) (by rw [same, same]; exact (rule id).2)
  · exact fin _ _ (nn _) (nn _) (by rw [same, same]; exact (rule id).1)
end Common.Hop.Rule
