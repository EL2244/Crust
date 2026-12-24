import RobustTables.Proof.Luck.TagStays
import RobustTables.Proof.Luck.RarePlan

/-! # Second preimages of tags: the bound -/
noncomputable section
namespace RobustTables.Luck.Tags
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α β : Type}
open MoulinCores (bits)
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : X.Fixed)

/-- The host of a run with the flag. -/
def watch (x : Bytes ⊕ X.Move) (s : X.State × Prop) : X.Whole (Two (fun _ => Out) Firm.Move.Reply x × X.State × Prop) :=
  (fun r => (r.1, r.2, s.2 ∧ s.1.1.InTime x)) <$> Firm.host C C' Q key x s.1
theorem timed_eq (A : X.Player α) : timed C C' key Q A = A.serve (watch C C' Q key) (({}, {}, {}), True) := by
  unfold timed; congr 1; funext x s; cases x <;> rfl
theorem played_timed (A : X.Player α) : played C C' Q key A = (fun r => (r.1, r.2.1)) <$> timed C C' key Q A := by
  rw [played_eq, timed_eq]
  exact (serve_abs (abs := Prod.fst) (h := watch C C' Q key) (fun x s => by rw [watch, Functor.map_map]; exact id_map _) A
    (({}, {}, {}), True)).symm
/-- While the flag holds, all tags in the table lie on named lists. -/
def Inv (u : (X.State × Prop) × Tabs X) : Prop := Sane C key u.1.1 ∧ (u.1.2 → ∀ x, seen u.2 x ≠ none → u.1.1.1.Set x.1.list)
def pot (u : (X.State × Prop) × Tabs X) : ℝ≥0∞ := if u.1.2 then sum C' key g u.1.1.1 u.2 else 0
variable {C C' Q key g} {H : Bytes → Out} {ν : Shares → PMF Pair} {ε : ℝ}
theorem inv_step (hk : Sound.Keeps) (hf : X.Fine C C' ε) (x u) (hu : Inv C key u) :
    ∀ r ∈ (under (tagged H ν g) (watch C C' Q key) x u).support, Inv C key r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hw
  obtain ⟨hs, hl⟩ := (hk p X C C' Q ε key _ hf).2 x u.1.1 y.1.1 y.1.2 (mem_fixed_laid hy (Grown.refl _)) hu.1
  refine ⟨hs, fun h z hz => ?_⟩
  rcases new_cell C C' Q key hy z with e | ⟨i, j, k, rfl⟩ | ⟨j, n, o, ho, e⟩
  · exact set_later hl.names (hu.2 h.1 z (e ▸ hz))
  · exact set_later hl.names h.2
  · have l := (hs.called j _ (hs.seen j n o (hs.lists j n o ho)).2.1).1
    have k (b) (e : y.1.2.2.1.desk.named b ≠ none) : y.1.2.1.names b ≠ none := by
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 e; simp [hs.desk b m hm]
    rw [← e]; exact ⟨k _ l.1, fun b hb => k _ (l.2 b hb)⟩
theorem pot_step (hk : Sound.Keeps) (hf : X.Fine C C' ε) (x u) (hu : Inv C key u) :
    mean (under (tagged H ν g) (watch C C' Q key) x u) (fun r => pot C' key g r.2) ≤
      pot C' key g u + (tries x).toNat * one + (others x).toNat * (33 * one) := by
  rw [under, mean_map, watch, mean_lawWith_map]
  by_cases h : u.1.2 ∧ u.1.1.1.InTime x
  · simp only [pot, if_pos h, if_pos h.1]
    refine (mean_mono _ fun y hy => ?_).trans ((total_calls (G := live u.1.1.1) (t := trueAt C' key g u.1.1.1) H ν g
      (host_calls C C' Q key x u.1.1).law u.2).trans (le_of_eq ?_))
    · rcases names_or C C' Q key hy with e | e
      · exact (congrFun (sum_same e) _).le
      · obtain ⟨-, hl⟩ := (hk p X C C' Q ε key _ hf).2 x u.1.1 y.1.1 y.1.2 (mem_fixed_laid hy (Grown.refl _)) hu.1
        exact sum_later hl.names (e ▸ hu.2 h.1)
    · push_cast; ring
  · simp only [pot, if_neg h, mean_const, zero_le]
theorem figure (h' m : ℕ) : (h' : ℝ≥0∞) * one + m * (33 * one) ≤ .ofReal ((h' + 17 * m) * bits 127) := by
  have e : one = .ofReal (bits 128) := by
    rw [one, bits, Real.rpow_neg (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity),
      show (128 : ℝ) = (128 : ℕ) by norm_num, Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have b : bits 127 = 2 * bits 128 := by
    rw [bits, bits, show (-127 : ℝ) = 1 + -128 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have pos : 0 ≤ bits 128 := by unfold bits; positivity
  rw [e, b, ← mul_assoc, ← add_mul, show (h' + m * 33 : ℝ≥0∞) = .ofReal (h' + m * 33) by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]; simp, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h') pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) pos])

end RobustTables.Luck.Tags
namespace RobustTables.Luck
open Common Common.KeyOnly MoulinTables Classical Firm Tags

theorem rareTag_of (hk : Sound.Keeps) (ht : Sound.Timely) (hl : Logged) : Sound.RareTag := by
  intro p X C C' Z Q ε H ν key next n h h' m hf hc
  rw [chance, flat, ← mean_ind_true]
  refine lazy_le_mixed _ Plain _ ind fun g => le_trans ?_ (figure h' m)
  have run := mean_le_two (h := under (tagged H ν g) (watch C C' Q key)) (inv_step hk hf) (pot_step hk hf) (calls_tries hc) (calls_others hc)
    (s := ((({}, {}, {}), True), fun _ => none)) ⟨(hk p X C C' Q ε key g hf).1, fun _ _ e => (e rfl).elim⟩
  have start : pot (X := X) C' key g ((({}, {}, {}), True), fun _ => none) = 0 := (if_pos trivial).trans total_empty
  rw [start, zero_add] at run
  refine le_trans ?_ run
  rw [mean_lawWith_seq, played_timed, mean_lawWith_map, ← mean_lawWith_serve (tagged H ν g) (watch C C' Q key) _ _ _ fun r => pot C' key g (r.1.2, r.2),
    ← timed_eq]
  refine mean_mono _ fun r hr => ?_
  have flag : r.1.2.2 := ht p X C C' Z Q ε _ key next n hf r.1 (mem_fixed_laid hr (Grown.refl _))
  have inv : Inv C key (r.1.2, r.2) := lawWith_serve_inv (Inv := fun s T => Inv C key (s, T))
    (fun x s T hu y hy => inv_step hk hf x (s, T) hu (y.1.1, y.1.2, y.2) ((PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩)) _
    ⟨(hk p X C C' Q ε key g hf).1, fun _ _ e => (e rfl).elim⟩ r (timed_eq C C' Q key _ ▸ hr)
  have read := (hl p X C C' Z Q key next n h h' m _ Plain g hc ((r.1.1, r.1.2.1), r.2) (by
    rw [played_timed]; exact mem_lawWith_map.2 ⟨r, hr, rfl⟩)).1
  rw [pot, if_pos flag]
  refine mean_audit _ _ _ fun x hx => ?_
  have e : seen r.2 x ≠ none := (read.late _ hx).resolve_left (not_plain x)
  exact ⟨e, inv.2 flag x e⟩

end RobustTables.Luck
