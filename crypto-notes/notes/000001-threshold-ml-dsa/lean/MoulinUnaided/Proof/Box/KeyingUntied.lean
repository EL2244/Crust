import MoulinUnaided.Proof.Box.FrameRedraw
import MoulinUnaided.Proof.Box.NatRuns
import MoulinUnaided.Proof.Box.NatTakes
open Common Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
variable {G : Setup} {S ι κ α α' β : Type} [Fintype ι] [Fintype κ]

def Program.Sure (Q : α → Prop) : Program Moulin.Fp α → Prop
  | ret a => Q a
  | fresh _ _ k => ∀ v, (k v).Sure Q
  | mul _ _ x y k => (k (x * y)).Sure Q
  | tell _ _ x k => (k x).Sure Q
  | need p k => p → k.Sure Q
theorem Program.Sure.bind {Q : α → Prop} {Q' : β → Prop} {c : Program Moulin.Fp α} {f : α → Program Moulin.Fp β} (h : c.Sure Q)
    (hf : ∀ a, Q a → (f a).Sure Q') : (c >>= f).Sure Q' := by
  induction c with
  | ret a => exact hf a h
  | fresh ι i k ih => exact fun v => ih v (h v)
  | mul ι i x y k ih => exact ih _ h
  | tell ι i x k ih => exact ih _ h
  | need p k ih => exact fun hp => ih (h hp)
theorem Program.Ends.sure {Q : α → Prop} {c : Program Moulin.Fp α} (h : c.Ends Q) : c.Sure Q := by
  induction c with
  | ret a => exact h
  | fresh ι i k ih => exact fun v => ih v (h v)
  | mul ι i x y k ih => exact ih _ (h _)
  | tell ι i x k ih => exact ih _ (h _)
  | need p k ih => exact fun _ => ih h
theorem Program.Sure.out {Q : α → Prop} {c : Program Moulin.Fp α} (h : c.Sure Q) (sup view : ℕ → Moulin.Fp) :
    ∀ u w a, c.Exact .id sup view u w → c.out sup view u w = some a → Q a := by
  induction c with
  | ret a => intro _ _ _ _ e; cases e; exact h
  | fresh ι i k ih => exact fun _ _ => ih _ (h _) _ _
  | mul ι i x y k ih => exact fun u w a t => ih _ (by rw [show since ι sup u = x * y from funext t.1]; exact h) _ _ a t.2
  | tell ι i x k ih => exact fun u w a t => ih _ (by rw [show since ι view w = x from funext t.1]; exact h) _ _ a t.2
  | need p k ih => intro u w a t e; simp only [Program.out] at e; split_ifs at e with hp; exact ih (h hp) u w a t e
theorem Program.Sure.values {Q : α' → Prop} {c : Program (Sh G) α} {c' : Program Moulin.Fp α'} {ψ : α → α'} {P : Finset (Party G)}
    (h : c'.Sure Q) (hv : Image (value P) ψ c c') {x : Script G} {o : α} (ho : x.out c = some o)
    (hx : x.True P c) : Q (ψ o) :=
  h.out _ x.view 0 0 _ ((hv.exact _ _ 0 0).1 hx) ((hv.out _ _ 0 0).trans (congrArg (Option.map ψ) ho))

theorem Program.Ends.mono {Q Q' : α → Prop} {c : Program S α} (h : c.Ends Q) (hQ : ∀ a, Q a → Q' a) : c.Ends Q' := by
  induction c with
  | ret a => exact hQ a h
  | fresh ι i k ih => exact fun v => ih v (h v)
  | mul ι i x y k ih => exact fun v => ih v (h v)
  | tell ι i x k ih => exact fun v => ih v (h v)
  | need p k ih => exact ih h
theorem ends_all : ∀ {n} {c : Fin n → Program S α} {Q : Fin n → α → Prop}, (∀ i, (c i).Ends (Q i)) →
    (each n c).Ends fun v => ∀ i, Q i (v i)
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, _, _, h => (h 0).bind fun _ h0 => (ends_all fun i => h i.succ).bind fun _ hv i => by
    cases i using Fin.cases; exacts [h0, hv _]
theorem ends_rows (tie : κ → ι → Moulin.Fp) (mask : κ → ι → S) : (rows tie mask).Ends fun r => ∀ b, (r b).tie = tie b :=
  fun _ _ _ => rfl
theorem ends_untied : (untied κ ι : Program S _).Ends fun r => ∀ b, (r b).tie = 0 := fun _ => ends_rows _ _
variable [AddCommGroup S]
theorem ends_tiedBeside (v : κ → ι → S) (a : κ → Fin 3 → S) :
    (tiedBeside v a).Ends fun r => ∀ b l, (r b).tie (.inr l) = 0 := fun _ _ _ _ _ _ => rfl
def Conversion.Untied (m : Conversion S) : Prop := (∀ i a, (m.tie i).tie (.inr a) = 0) ∧ ∀ i, (m.ω i).tie = 0
theorem ends_moving (base : Vec 5 S) : (conversion base).Ends Conversion.Untied :=
  ends_bind fun _ => (ends_tiedBeside _ _).bind fun _ h => ends_untied.bind fun _ h' => ⟨h, h'⟩
variable [Module Moulin.Fp S]
theorem ends_entering : (loading : Program S _).Ends fun e => ∀ b a, (e.key b).tie (.inr a) = 0 :=
  ends_bind fun _ => ends_bind fun _ => (ends_tiedBeside _ _).bind fun _ h => h
theorem ends_covering : (covering : Program S _).Ends fun c => ∀ l : Fin 3, (c (l.castLE (by decide))).tie = 0 :=
  ends_bind fun _ => ends_bind fun _ => (ends_rows _ _).mono fun _ h l =>
    (h _).trans (Fin.append_left (0 : Fin 3 → Unit → Moulin.Fp) _ l)
def dealt (G : Setup) {t : ℕ} (k : Auth S) (β : Fin 6 → S) (co : Fin (t - 1) × Place → S) : Option (Party G) → Place → S :=
  fun o p => p.elim k β + ∑ e, node Moulin.Fp o ^ (e.val + 1) • co (e, p)
def Dealt.Sound (t : ℕ) (g : Toss) (d : Dealt G Moulin.Fp) : Prop :=
  (∃ k β co, d.point = dealt G (t := t) k β co) ∧ d.Y = said g (d.point none)
theorem sure_dealing (t : ℕ) (g : Toss) (k : Auth Moulin.Fp) : (dealing G t g k).Sure (Dealt.Sound t g) :=
  fun _ _ => ⟨⟨_, _, _, rfl⟩, rfl⟩
theorem sure_bind {Q : β → Prop} {c : Program Moulin.Fp α} {f : α → Program Moulin.Fp β} (hf : ∀ a, (f a).Sure Q) : (c >>= f).Sure Q :=
  c.ends_true.sure.bind fun a _ => hf a
theorem sure_handing (ρ : ℕ) (g : Toss) : (reshare G ρ g).Sure fun o => o.deal.Sound (G.t ρ) g :=
  sure_bind fun _ => (sure_dealing _ _ _).bind fun _ h => sure_bind fun _ => h
theorem ends_handing (ρ : ℕ) (g : Toss) : (reshare G ρ g : Program S _).Ends fun o =>
    (∀ b a, (o.entry.key b).tie (.inr a) = 0) ∧ o.move.Untied :=
  ends_entering.bind fun _ h => ends_bind fun _ => (ends_moving _).bind fun _ h' => ⟨h, h'⟩

variable [One S]
attribute [local irreducible] trits signs bits Num.less num candidate pairing tied Num.hot untied covering conversion dealing tags
  Num.atMost each mul fresh open' need loading noise block
theorem sure_making (ρ : ℕ) (g : Toss) : (keygen G ρ g).Sure fun o => o.deal.Sound (G.t ρ) g := by
  unfold keygen
  refine sure_bind fun _ => (sure_dealing _ _ _).bind fun _ h => ?_
  iterate 14 refine sure_bind fun _ => ?_
  exact h
theorem ends_making (ρ : ℕ) (g : Toss) : (keygen G ρ g : Program S _).Ends fun o => o.move.Untied := by
  unfold keygen
  refine ends_bind fun _ => ends_bind fun _ => ends_bind fun _ => (ends_moving _).bind fun _ h => ?_
  iterate 12 refine ends_bind fun _ => ?_
  exact h
def Attempt.Untied (y : Attempt S) : Prop := (∀ g, (y.digit g).tie = 0) ∧ ∀ l : Fin 3, (y.cover (l.castLE (by decide))).tie = 0
theorem ends_trying (r : Moulin.Proof.Row) (m : KeyVec S) (x : Both S) : (attempt r m x).Ends fun o => ∀ y ∈ o, y.Untied := by
  unfold attempt
  refine ends_bind fun _ => ends_bind fun a => ends_bind fun b => ?_
  rcases a.or b with _ | c
  · exact nofun
  iterate 4 refine ends_bind fun _ => ?_
  exact ends_untied.bind fun _ h => ends_covering.bind fun _ h' y hy => by cases hy; exact ⟨h, h'⟩
attribute [local irreducible] attempt
theorem ends_batching (r : Moulin.Proof.Row) (nb : ℕ) : (batch r nb : Program S _).Ends fun o =>
    (∀ b a, (o.entry.key b).tie (.inr a) = 0) ∧ ∀ i, ∀ y ∈ o.attempts i, i.1.val < nb ∧ y.Untied := by
  unfold batch
  refine ends_entering.bind fun e h => (ends_all (Q := fun b v => ∀ i, ∀ y ∈ v i, b.val < nb ∧ Attempt.Untied y)
    fun b => ?_).bind fun _ h' => ⟨h, fun i => h' i.1 i.2⟩
  split_ifs with hb
  · exact ends_bind fun _ => ends_all (Q := fun _ o => ∀ y ∈ o, b.val < nb ∧ Attempt.Untied y) fun i =>
      (ends_trying _ _ _).mono fun _ h y hy => ⟨hb, h y hy⟩
  · exact fun _ => nofun

theorem Dealt.Sound.holds {t : ℕ} {g : Toss} {P : Finset (Party G)} {d : Dealt G (Sh G)}
    (h : (d.map (value P)).Sound t g) (off : Party G → Place → Moulin.Fp) : d.Y = said g (d.holds P off none) :=
  h.2.trans (congrArg (said g) (funext fun _ => (add_zero _).symm))
theorem untiedHolds : Untied := fun _ _ =>
  ⟨fun r nb o ho => (ends_batching r nb).out _ _ 0 0 o ho,
    fun ρ g o ho => have h := (ends_making ρ g).out _ _ 0 0 o ho
      ⟨h.1, h.2, fun P off hx => ((sure_making ρ g).values (image_making (value_one P) ρ g) ho hx).holds off⟩,
    fun ρ g o ho => have h := (ends_handing ρ g).out _ _ 0 0 o ho
      ⟨h.1, h.2.1, h.2.2, fun P off hx => ((sure_handing ρ g).values (image_handing (value P) ρ g) ho hx).holds off⟩⟩
end MoulinUnaided.Box
