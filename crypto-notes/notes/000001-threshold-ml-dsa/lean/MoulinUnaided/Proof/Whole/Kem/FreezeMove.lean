import MoulinUnaided.Proof.Whole.Kem.FreezeGame
open Common Shared.Gauss
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Function
open scoped ENNReal
open Common (Two laws lazy aside avg Tab lawWith)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab nil val_bind val_aside avg_map lazy_val fixed_val)
variable {Z Y β δ : Type} {V : Z → Type} {W : Y → Type} (ν : (z : Z) → PMF (V z)) (μ : (y : Y) → PMF (W y))

theorem law_ext {p q : PMF β} (h : ∀ φ, avg p φ = avg q φ) : p = q := PMF.ext fun b => by
  have e (p : PMF β) : avg p (fun a => if a = b then 1 else 0) = p b := by
    rw [avg, tsum_eq_single b fun a ha => by rw [if_neg ha, mul_zero], if_pos rfl, mul_one]
  rw [← e, h, e]
def Joined (s : Tab Ans × Tab (CV V W)) (t : Unit × Tab (CV V W)) : Prop :=
  (∀ z, t.2 (.inl (.inl z)) = s.1 z) ∧ (∀ z, t.2 (.inl (.inr z)) = s.2 (.inl (.inr z))) ∧ ∀ y, t.2 (.inr y) = s.2 (.inr y)
theorem Joined.draw {d : DecidableEq Hash} {d' : DecidableEq (Cel Z Y)} {s : Tab Ans × Tab (CV V W)} {t} (e : Joined s t) (z : Hash)
    (v : Ans z) : Joined (@update _ _ d s.1 z (some v), s.2) (t.1, @update _ _ d' t.2 (.inl (.inl z)) (some v)) := by
  refine ⟨fun z' => ?_, fun z' => (update_of_ne (by rintro ⟨⟩) ..).trans (e.2.1 z'), fun y => (update_of_ne (by rintro ⟨⟩) ..).trans (e.2.2 y)⟩
  dsimp only
  by_cases h : z' = z
  · subst h; rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne fun k => h (Sum.inl.inj (Sum.inl.inj k))]; exact e.1 z'
theorem beside (q : Prog Hash Ans δ) (s : Tab Ans × Tab (CV V W)) (t) (e : Joined s t) {F : δ → Tab Ans → ℝ≥0∞} {F'}
    (g : ∀ a T t', Joined (T, s.2) t' → F a T = F' a t') : val (tab law) F q s.1 = val (Tool.Hyb.both nil (lawsC ν μ)) F'
      (q.via fun z => (call (Sum.inr (Sum.inl (Sum.inl z))) : Mid Nothing V W _)) t := by
  refine (congrArg (val _ _ · _) (via_call q).symm).trans
    (routes (fun (T : Tab Ans) (t : Unit × Tab (CV V W)) => Joined (T, s.2) t) (fun z T t F F' e g => ?_) g q s.1 t e)
  refine (val_call ..).trans (Eq.trans ?_ ((val_call ..).trans (avg_map ..)).symm)
  unfold tab
  rw [e.1 z]
  exact tab_eq (F' := fun v T' => F' v (t.1, T')) (fun v => g v T t e) fun v => g v _ _ (e.draw z v)
theorem Joined.renew {d : DecidableEq (Cel Z Y)} {s : Tab Ans × Tab (CV V W)} {t} (e : Joined s t) (c : Cel Z Y)
    (hc : ∀ z, Sum.inl (Sum.inl z) ≠ c) (v : CV V W c) :
    Joined (s.1, @update _ _ d s.2 c (some v)) (t.1, @update _ _ d t.2 c (some v)) := by
  have k (c' : Cel Z Y) (h : t.2 c' = s.2 c') : @update _ _ d t.2 c (some v) c' = @update _ _ d s.2 c (some v) c' := by
    by_cases a : c' = c
    · subst a; rw [update_self, update_self]
    · rw [update_of_ne a, update_of_ne a, h]
  exact ⟨fun z => (update_of_ne (hc z) ..).trans (e.1 z), fun z => k _ (e.2.1 z), fun y => k _ (e.2.2 y)⟩
theorem moved : Moved := fun Z Y D β γ V W U ν μ q d p => law_ext fun φ => by
  rw [lazy_val, fixed_val, val_aside, val_bind, val_bind]
  refine beside ν μ q (fun _ => none, fun _ => none) _ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ fun c T t e => ?_
  rw [val_route, val_aside]
  refine routes (fin := fun a _ => φ a) (fin' := fun a _ => φ a) Joined (fun x s t F F' e g => ?_) (fun _ _ _ _ => rfl) (p c) _ t e
  have own (c' : Cel Z Y) (hc : ∀ z, Sum.inl (Sum.inl z) ≠ c') (a : t.2 c' = s.2 c') {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
      (h : (x : Q) → Tab Ans → PMF (R x × Tab Ans)) (h' : (x : Q') → Unit → PMF (R' x × Unit)) (F F')
      (g : ∀ a s' t', Joined s' t' → F a s' = F' a t') :
      val (Tool.Hyb.both h (lawsC ν μ)) F (call (Sum.inr c')) s =
        val (Tool.Hyb.both h' (lawsC ν μ)) F' (call (Sum.inr c')) t := by
    refine ((val_call ..).trans (avg_map ..)).trans (Eq.trans ?_ ((val_call ..).trans (avg_map ..)).symm)
    unfold tab
    rw [a]
    exact tab_eq (F := fun v T => F v (s.1, T)) (F' := fun v T => F' v (t.1, T)) (fun v => g v s t e) fun v => g v _ _ (e.renew c' hc v)
  rcases x with (x | z) | ((z | z) | y)
  · exact ((val_call ..).trans (avg_map ..)).trans (beside ν μ (d c x) s t e (F := fun a T => F a (T, s.2)) fun a T t' k => g a _ t' k)
  · exact ((val_call ..).trans (avg_map ..)).trans (beside ν μ (call z) s t e (F := fun a T => F a (T, s.2)) fun a T t' k => g a _ t' k)
  · exact ((val_call ..).trans (avg_map ..)).trans (beside ν μ (call z) s t e (F := fun a T => F a (T, s.2)) fun a T t' k => g a _ t' k)
  · exact own _ (by rintro _ ⟨⟩) (e.2.1 z) _ nil F F' g
  · exact own _ (by rintro _ ⟨⟩) (e.2.2 y) _ nil F F' g
end MoulinUnaided.Whole.Pairwise.KemCode
