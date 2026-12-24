import Common.Hops.Proof.ToolsHold
/-! # Draws that nothing reads change no gain -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.One
open Classical Function Common
variable {I Q Q' α β σ Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- The left program is the right one with further draws whose values nothing reads. -/
inductive Pads : Prog Q R α → Prog Q R α → Prop
  | ret (a) : Pads (.ret a) (.ret a)
  | draw {β : Type} (p : PMF β) {k k'} : (∀ b, Pads (k b) (k' b)) → Pads (.draw p k) (.draw p k')
  | ask (x) {k k'} : (∀ r, Pads (k r) (k' r)) → Pads (.ask x k) (.ask x k')
  | more {β : Type} (p : PMF β) {k q} : (∀ b, Pads (k b) q) → Pads (.draw p k) q
theorem Pads.refl (p : Prog Q R α) : Pads p p := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact .draw q ih
  | ask x k ih => exact .ask x ih
theorem Pads.then (p : Prog Q R α) {f g : α → Prog Q R β} (h : ∀ a, Pads (f a) (g a)) : Pads (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact .draw q ih
  | ask x k ih => exact .ask x ih
theorem Pads.bind {p q : Prog Q R α} {f g : α → Prog Q R β} (u : Pads p q) (h : ∀ a, Pads (f a) (g a)) : Pads (p >>= f) (q >>= g) := by
  induction u with
  | ret a => exact h a
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
  | more p _ ih => exact .more p ih
theorem Pads.map {p q : Prog Q R α} (f : α → β) (u : Pads p q) : Pads (f <$> p) (f <$> q) := u.bind fun _ => .refl _
theorem Pads.serve {p q : Prog Q R α} (u : Pads p q) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : ∀ s, Pads (p.serve h s) (q.serve h s) := by
  induction u with
  | ret a => exact fun _ => .ret _
  | draw p _ ih => exact fun s => .draw p fun b => ih b s
  | ask x _ ih => exact fun s => Pads.then (h x s) fun r => ih r.1 r.2
  | more p _ ih => exact fun s => .more p fun b => ih b s
theorem Pads.lazy {p q : Prog Z V α} (u : Pads p q) (ν) : ∀ T, lazy ν p T = lazy ν q T := by
  induction u with
  | ret a => exact fun _ => rfl
  | draw p _ ih => exact fun T => congrArg p.bind (funext fun b => ih b T)
  | ask x _ ih =>
    intro T
    simp only [Common.lazy]
    split
    exacts [ih _ T, congrArg _ (funext fun v => ih v _)]
  | more p _ ih => exact fun T => (congrArg p.bind (funext fun b => ih b T)).trans (PMF.bind_const ..)
theorem Pads.calls {p q : Prog Q R α} (u : Pads p q) (c) : ∀ n, Law.Calls c p n ↔ Law.Calls c q n := by
  induction u with
  | ret a => exact fun _ => .rfl
  | draw p _ ih => exact fun n => forall₂_congr fun b _ => ih b n
  | ask x _ ih => exact fun n => and_congr_right fun _ => forall_congr' fun r => ih r _
  | more p _ ih => exact fun n => ⟨fun h => let ⟨b, m⟩ := p.support_nonempty; (ih b n).1 (h b m), fun h b _ => (ih b n).2 h⟩
theorem Pads.law {X S Y : Type} [Fintype Y] [Nonempty Y] {p q : ReprogramMany.Player X S Y α} (u : Pads p q) (new) :
    ∀ T, ReprogramMany.law new p T = ReprogramMany.law new q T := by
  induction u with
  | ret a => exact fun _ => rfl
  | draw p _ ih => exact fun T => congrArg p.bind (funext fun b => ih b T)
  | ask x _ ih =>
    intro T
    cases x with
    | ask x =>
      simp only [ReprogramMany.law]
      split
      exacts [ih _ T, congrArg _ (funext fun v => ih v _)]
    | set r => exact congrArg r.bind (funext fun b => ih b _)
  | more p _ ih => exact fun T => (congrArg p.bind (funext fun b => ih b T)).trans (PMF.bind_const ..)
theorem Pads.sets {X S Y : Type} [Fintype Y] [Nonempty Y] {p q : ReprogramMany.Player X S Y α} (u : Pads p q) (ε) :
    ∀ m, ReprogramMany.Sets ε q m → ReprogramMany.Sets ε p m := by
  induction u with
  | ret a => exact fun _ => id
  | draw p _ ih => exact fun n h b m => ih b n (h b m)
  | ask x _ ih =>
    cases x with
    | ask x => exact fun n h y => ih y n (h y)
    | set r => exact fun n h => ⟨h.1, h.2.1, fun z m => ih z _ (h.2.2 z m)⟩
  | more p _ ih => exact fun n h b _ => ih b n h
theorem Pads.run {G : Type} {RG : G → Type} {p q : Prog Q R α} (u : Pads p q) (W : Relay R RG) : Pads (W.run p) (W.run q) :=
  (((u.serve _ _).map _).serve _ _).map _
theorem Pads.fits {G : Type} {RG : G → Type} {p q : Prog Q R α} (u : Pads p q) {W : Relay R RG} {o a c k n} (h : W.Fits o a c q k n) : W.Fits o a c p k n :=
  ⟨h.1, ((u.run _).calls _ _).2 h.2⟩
theorem bounds_pads {A B : I → Prog Q R α} (u : ∀ i, Pads (A i) (B i)) {v : Gains} {o} (h : v.Bounds o A) : v.Bounds o B := fun k n => by
  have w : Pads (framed A) (framed B) := .ask _ fun i => Pads.bind ((u i).serve _ _) fun _ => .refl _
  obtain ⟨h₁, h₂⟩ := h k n
  refine ⟨fun μ m => ?_, fun M m X P Y Z _ _ _ _ s W c f => ?_⟩
  · obtain ⟨a, b, c, d⟩ := h₁ μ m
    refine ⟨fun Q' X R' Y W f Z V C out ok hid => ?_, fun W X Z Y V Γ ε H ok s f => ?_, fun W X T Y ω ν g H sp f => ?_, fun m X S Y _ _ W f s => ?_⟩
    · have e (b) : Hide.chance C b (W.run (framed B)) out = Hide.chance C b (W.run (framed A)) out :=
        congrArg (fun p : PMF Bool => (p true).toReal) ((Pads.then _ fun _ => ((w.run W).serve _ _).bind fun _ => .refl _).lazy _ _).symm
      rw [e, e]; exact a Q' X R' Y W (w.fits f) Z V C out ok hid
    · refine le_of_eq_of_le ?_ (b W X Z Y V Γ ε H ok s fun x => w.fits (f x))
      exact congrArg (fun p : PMF Bool => p true) ((Pads.then _ fun x => (((w.run (H x)).map _).serve _ _).bind fun _ => .refl _).lazy _ _).symm
    · refine le_of_eq_of_le ?_ (c W X T Y ω ν g H sp fun x => w.fits (f x))
      exact congrArg (fun p : PMF Bool => (p true).toReal) ((Pads.then _ fun x => (((w.run (H x)).map _).serve _ _).bind fun _ => .refl _).lazy _ _).symm
    · have e (b) : ReprogramMany.chance b (W.run (framed B)) = ReprogramMany.chance b (W.run (framed A)) :=
        congrArg (fun p : PMF Bool => (p true).toReal) ((w.run W).law b _).symm
      rw [e, e]; exact d m X S Y W (w.fits f) ((w.run W).sets _ _ s)
  · have e (b) : SmallRange.chance s b (W.run (framed B)) = SmallRange.chance s b (W.run (framed A)) := by
      cases b <;> exact congrArg (fun p : PMF Bool => (p true).toReal) ((((w.run W).serve _ _).map _).lazy _ _).symm
    rw [e, e]; exact h₂ M m X P Y Z s W c (w.fits f)
end MoulinMajority.Sealed.Identify.One
