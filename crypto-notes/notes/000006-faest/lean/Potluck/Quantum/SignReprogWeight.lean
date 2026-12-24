import Potluck.Quantum.Grind
import Faest.QProof.Hybrid
/-! The weight of a block that is drawn independently of the state (`lem:q-sign`). -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
variable {m d : Nat} {α β : Type} (LT : List Query) (H0 : Fn m)

noncomputable def nrm (ψ : PState m d) : Rat := Es LT (fun H => qnorm (ψ H)) H0
noncomputable def gap (ψ φ : PState m d) : Rat := Es LT (fun H => dist2 (ψ H) (φ H)) H0

theorem nrm_nonneg (ψ : PState m d) : 0 ≤ nrm LT H0 ψ := Es_nonneg fun _ => qnorm_nonneg _
theorem gap_nonneg (ψ φ : PState m d) : 0 ≤ gap LT H0 ψ φ := Es_nonneg fun _ => qnorm_nonneg _

variable {LT}

theorem gap_project {S} (hS : ∀ x ∈ S, x ∈ LT) (ψ φ : PState m d) :
    gap LT H0 ψ (PiS S φ) ≤ gap LT H0 ψ φ + gap LT H0 ψ (PiS S ψ) := by
  unfold gap
  rw [← Es_add, ← Es_tower hS, ← Es_tower hS fun H => _ + _]
  refine Es_mono fun H => ?_
  simp only [dist2, qnorm_eq, Es_lsum, ← lsum_add, qsub, PiS]
  refine lsum_mono fun w _ => ?_
  have e : ∀ g : Fn m → Rat, Es S (fun G => (ψ G w - Es S g G) * (ψ G w - Es S g G)) H = _ := fun g =>
    (Es_congr_on fun G s => by rw [Es_inv _ s]).trans (Es_sq S (fun G => ψ G w) (Es S g H) H)
  have e3 := Es_sq S (fun G => ψ G w - φ G w) (Es S (fun G => ψ G w - φ G w) H) H
  have e4 : (0 : Rat) ≤ _ := e3 ▸ Es_nonneg fun _ => sq_pos _
  rw [Es_sub] at e4
  rw [Es_add, e, e]; clear e e3; grind

theorem weight_le {S} (hS : ∀ x ∈ S, x ∈ LT) (ψ : PState m d) : gap LT H0 ψ (PiS S ψ) ≤ nrm LT H0 ψ := by
  unfold gap nrm
  rw [← Es_tower hS, ← Es_tower hS fun H => qnorm _]
  refine Es_mono fun H => ?_
  simp only [dist2, qnorm_eq, Es_lsum, qsub, PiS]
  refine lsum_mono fun w _ => ?_
  rw [(Es_congr_on fun G s => by rw [Es_inv _ s]).trans (Es_sq S (fun G => ψ G w) (Es S (fun G => ψ G w) H) H)]
  have := sq_pos (Es S (fun G => ψ G w) H); grind

theorem weight_sum [Enum β] (hn : LT.Nodup) (B : β → Query → Bool) (hB : ∀ x a b, B a x = true → B b x = true → a = b)
    {t} {ψ : PState m d} (h : DegS LT t ψ) :
    lsum Enum.elems (fun b => gap LT H0 ψ (PiS (LT.filter (B b)) ψ)) ≤ t * nrm LT H0 ψ := by
  refine Rat.le_trans (lsum_mono fun b _ => piS_le (fun x e => (List.mem_filter.1 e).1) ψ H0) (Rat.le_trans ?_ (inf_sum hn h H0))
  simp only [lsum_filter]
  rw [lsum_comm]
  refine lsum_mono fun x _ => ?_
  generalize hz : Es LT (fun H => qnorm (qsub (ψ H) (PiS [x] ψ H))) H0 = z
  have z0 : 0 ≤ z := hz ▸ Es_nonneg fun _ => qnorm_nonneg _
  rw [lsum_congr (g := fun b => ind (B b x = true) * z) fun b _ => by
    by_cases e : B b x = true
    · rw [ite_eq_left e, ind_true e, Rat.one_mul]
    · rw [ite_eq_right e, ind_false e, Rat.zero_mul], lsum_mul_right]
  have : lsum Enum.elems (fun b => ind (B b x = true)) ≤ 1 := by
    by_cases e : ∃ a, B a x = true
    · obtain ⟨a, e⟩ := e
      exact lsum_ind_le_length (s := [a]) Enum.nodup fun b _ hb => List.mem_singleton.2 (hB x _ _ hb e)
    · rw [lsum_congr fun a _ => ind_false fun b => e ⟨a, b⟩, lsum_zero]; decide
  have := Rat.mul_le_mul_of_nonneg_right this z0
  rwa [Rat.one_mul] at this

theorem ev_split [Enum β] (H : Fn m) (P : Prog (RO m) α) (f : α → β) (F : β → Rat) :
    P.ev H (fun a => F (f a)) = lsum Enum.elems fun b => P.ev H (fun a => ind (f a = b)) * F b := by
  simp only [← ev_mul_right, ← ev_lsum, lsum_pick']

theorem amgm {p w n e : Rat} (he : 0 < e) (w0 : 0 ≤ w) (wn : w ≤ n) : p * w ≤ (p * p * (n / e) + e * w) / 2 := by
  have u := Rat.le_of_lt (Rat.inv_pos.2 he)
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg w0 u) (sq_pos (p - e))
  have h2 := Rat.mul_nonneg (sq_pos p) (Rat.mul_nonneg (show 0 ≤ n - w by grind) u)
  have h3 := Rat.mul_inv_cancel e (Rat.ne_of_gt he)
  rw [Rat.div_def n]; generalize e⁻¹ = v at *
  rw [show w * v * ((p - e) * (p - e)) = w * v * (p * p) - 2 * (p * w) + e * w by grind] at h1
  clear h3; grind

theorem weight_avg [Enum β] (hn : LT.Nodup) (B : β → Query → Bool) (hB : ∀ x a b, B a x = true → B b x = true → a = b)
    {t} {ψ : PState m d} (h : DegS LT t ψ) (H : Fn m) (P : Prog (RO m) α) (f : α → β) {e : Rat} (he : 0 < e) :
    P.ev H (fun a => gap LT H0 ψ (PiS (LT.filter (B (f a))) ψ)) ≤
      ((P.ev H fun a => P.ev H fun a' => ind (f a' = f a)) / e + e * t) / 2 * nrm LT H0 ψ := by
  rw [ev_split H P f fun b => gap LT H0 ψ (PiS (LT.filter (B b)) ψ), ev_split H P f fun b => P.ev H fun a' => ind (f a' = b)]
  refine Rat.le_trans (lsum_mono fun b _ => amgm he (gap_nonneg ..) (weight_le H0 (fun x e => (List.mem_filter.1 e).1) ψ)) ?_
  have := Rat.mul_le_mul_of_nonneg_left (weight_sum H0 hn B hB h) (Rat.le_of_lt he)
  rw [lsum_div, lsum_add, lsum_mul_right, lsum_mul_left]
  simp only [Rat.div_def _ e] at *
  generalize e⁻¹ = v at *; clear hB h; grind

theorem deg_ovr {t} {ψ : PState m d} (h : DegS LT t ψ) (ov) : DegS LT t fun H => ψ (ovr ov H) := fun w => by
  obtain ⟨l, p, e⟩ := h w
  refine ⟨l.map fun x => (x.1, fun H => x.2 (ovr ov H)), fun y hy => ?_, fun H => by rw [lsum_map]; exact e _⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨(p x hx).1, fun H H' s => (p x hx).2 _ _ fun q n => by simp only [ovr, s q n]⟩

theorem nrm_onto [Enum β] (r : Fn m → β) (ψ : PState m d) : lsum Enum.elems (fun y => nrm LT H0 (onto r y ψ)) = nrm LT H0 ψ := by
  simp only [nrm, ← Es_lsum]
  exact Es_congr fun H => (QF.split (K := fun _ => qnorm) (fun _ => by
    simpa using QF.mul (d := d) (c := 1) (by decide) (by decide)) _ _).symm

theorem gap_onto [Enum β] (r : Fn m → β) (ψ φ : PState m d) :
    lsum Enum.elems (fun y => gap LT H0 (onto r y ψ) (onto r y φ)) = gap LT H0 ψ φ := by
  refine Eq.trans (lsum_congr fun y _ => Es_congr fun H => congrArg qnorm (funext fun w => ?_)) (nrm_onto H0 r fun H => qsub (ψ H) (φ H))
  simp only [onto, qsub]; grind

end Faest.Quantum.Sign
