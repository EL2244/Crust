import Glaze.Game.Quantum.Proof.Sessions.HopsDesks
/-! # Private cells that are read first at a seal are draws, and a new commitment seldom meets a listed one -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Desks
open Common hiding Vec box
open Common.Hop Function Classical
open scoped ENNReal
variable {Γ : Setting} {U : Finset (Party Γ.ρ)}

/-- The private cells. -/
def shut (z : Cel U) : Prop := z.open = false
/-- The states agree but for the flag, cells of unsealed sites are not drawn, and the masks are the drawn cells of pairs. -/
structure Drawn (S : Set (Site Γ)) (u : Late Γ × Tab (Cel.Ans (U := U))) (t : Late Γ) : Prop where
  sealed : u.1.sealed = t.sealed
  shown : u.1.shown = t.shown
  seen : u.1.seen = t.seen
  bad : t.bad → u.1.bad
  unsealed : ∀ a ∉ S, t.sealed a = none
  fresh : ∀ h, site h ∉ S → u.2 (.seed h) = none ∧ u.2 (.own h) = none
  masks : ∀ h x, u.2 (.veil h x) = t.masks (h.1.1, h.1.2, x.1, x.2)
/-- The chance that later seals meet what is listed now. -/
def owed (t : Late Γ) : ℝ≥0∞ := ∑' e : Site Γ × Dig, ind (e ∈ t.listed ∧ t.sealed e.1 = none) * (2 ^ 512)⁻¹
theorem owed_insert {t t' : Late Γ} (e : Site Γ × Dig) (l : t'.listed = insert e t.listed) (s : t'.sealed = t.sealed) :
    owed t' ≤ owed t + (2 ^ 512)⁻¹ := by
  have one : (∑' y : Site Γ × Dig, ind (y = e) * (2 ^ 512)⁻¹ : ℝ≥0∞) = (2 ^ 512)⁻¹ := by
    rw [tsum_eq_single e fun y hy => by rw [ind_neg hy, zero_mul], ind_pos rfl, one_mul]
  rw [← one, owed, owed, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← add_mul, l, s]
  refine mul_le_mul_left ((ind_mono ?_).trans (ind_or_le _ _)) _
  rintro ⟨rfl | m, n⟩
  exacts [.inr rfl, .inl ⟨m, n⟩]
theorem owed_looked (t : Late Γ) (z : Ora Γ) (v : z.Ans) : owed (t.looked z v) ≤ owed t + (2 ^ 512)⁻¹ := by
  cases z
  case padCommit =>
    simp only [Late.looked]; split_ifs
    exacts [le_self_add, owed_insert _ rfl rfl]
  all_goals exact le_self_add
/-- The part of the potential at one site. -/
def due (t : Late Γ) (a : Site Γ) : ℝ≥0∞ := ∑' e : Site Γ × Dig, ind (e ∈ t.listed ∧ e.1 = a) * (2 ^ 512)⁻¹
theorem owed_seal {t t' : Late Γ} {a : Site Γ} {x} (n : t.sealed a = none) (l : t'.listed = t.listed)
    (s : t'.sealed = update t.sealed a (some x)) : owed t' + due t a ≤ owed t := by
  rw [owed, owed, due, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← add_mul, l, s]
  refine mul_le_mul_left ?_ _
  by_cases e : y.1 = a
  · simp [e, n]
  · simp [e]
theorem meets_le (t : Late Γ) (a : Site Γ) : mean (Common.unif (Sown Γ)) (fun x => ind ((a, x.2.1) ∈ t.listed)) ≤ due t a := by
  simp only [mean_unif_prod, mean_const]
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun cm : Dig => (a, cm)) (fun _ _ e => (Prod.ext_iff.1 e).2) _)
  refine tsum_congr fun cm => ?_
  rw [unif_apply, card_Dig, mul_comm, ind_congr (and_iff_left rfl)]

variable {g : (z : Cel U) → z.Ans} {S : Set (Site Γ)} {s t : Late Γ} {T : Tab (Cel.Ans (U := U))}
theorem typed_half (z : Ora Γ) : lawWith (half shut Cel.law g) (typed z) T = .pure (partOf z (g (cellOf z)), T) := by
  rw [typed, sent, lawWith_map, lawWith_call, half_off (by simp [shut, open_cellOf]), PMF.pure_map]
theorem read_half (r : Drawn S (s, T) t) (z : Ora Γ) : ∃ v, lawWith (half shut Cel.law g) (readBy typed s z) T = .pure (v, T) ∧
    fixed g (readBy typed t z) = .pure v := by
  have e (a sd) : s.under a sd = t.under a sd := by
    have a := r.sealed; have b := r.shown
    simp only [Late.under] at *; rw [a, b]
  cases z
  case padCommit id i b sd =>
    simp only [readBy, e]
    cases t.under (id, b, i) sd
    exacts [⟨_, typed_half _, rfl⟩, ⟨_, rfl, rfl⟩]
  case cellPad id i b sd k =>
    simp only [readBy, e]
    cases t.under (id, b, i) sd
    exacts [⟨_, typed_half _, rfl⟩, ⟨_, rfl, rfl⟩]
  all_goals exact ⟨_, typed_half _, rfl⟩
theorem Drawn.looked (r : Drawn S (s, T) t) (z : Ora Γ) (v : z.Ans) : Drawn S (s.looked z v, T) (t.looked z v) := by
  obtain ⟨a, b, c, d, e, f, m⟩ := r
  simp only at a b c d
  cases z
  case padCommit j i n sd =>
    have u : s.under (j, n, i) sd = t.under (j, n, i) sd := by simp only [Late.under, a, b]
    simp only [Late.looked, u]; split_ifs
    exacts [⟨a, b, c, d, e, f, m⟩, ⟨a, b, c, Or.imp d (a ▸ id), e, f, m⟩]
  case content => exact ⟨a, b, congrArg (insert _) c, Or.imp d (c ▸ id), e, f, m⟩
  all_goals exact ⟨a, b, c, d, e, f, m⟩

theorem draws_step (g : (z : Cel U) → z.Ans) (S : Set (Site Γ)) (x : Desk Γ) (u : Late Γ × Tab (Cel.Ans (U := U))) (t : Late Γ)
    (al : Allowed S x) (r : Drawn S u t) : ∃ e, mean (fixed g (lateHost U typed x t)) (fun r => owed r.2) + e ≤ owed t + x.cost * (2 ^ 512)⁻¹ ∧
      ∀ F F', (∀ y, F y ≤ 1) → (∀ r s' t', Drawn (next S x) s' t' → F (r, s') ≤ F' (r, t')) →
        mean (Common.under (half shut Cel.law g) (host₄ U) x u) F ≤ mean (fixed g (lateHost U typed x t)) F' + e := by
  obtain ⟨s, T⟩ := u
  have sure (y : x.Ans) (s' t') (l : lawWith (half shut Cel.law g) (host₄ U x s) T = .pure ((y, s'), T))
      (l' : fixed g (lateHost U typed x t) = .pure (y, t')) (k : Drawn (next S x) (s', T) t') (p : owed t' ≤ owed t + x.cost * (2 ^ 512)⁻¹) :
      ∃ e, mean (fixed g (lateHost U typed x t)) (fun r => owed r.2) + e ≤ owed t + x.cost * (2 ^ 512)⁻¹ ∧
      ∀ F F', (∀ y, F y ≤ 1) → (∀ r s' t', Drawn (next S x) s' t' → F (r, s') ≤ F' (r, t')) →
        mean (Common.under (half shut Cel.law g) (host₄ U) x (s, T)) F ≤ mean (fixed g (lateHost U typed x t)) F' + e :=
    ⟨0, by simpa [l'] using p, fun F F' _ h => by simpa [Common.under, l, l'] using h _ _ _ k⟩
  cases x with
  | ask z =>
    obtain ⟨v, l, l'⟩ := read_half (g := g) r z
    exact sure v s t (by simp only [host₄, lateHost]; rw [lawWith_map, l, PMF.pure_map])
      (by simp only [lateHost]; rw [fixed_map, l', PMF.pure_map]) r le_self_add
  | look z =>
    obtain ⟨v, l, l'⟩ := read_half (g := g) r z
    exact sure v _ _ (by simp only [host₄, lateHost]; rw [lawWith_map, l, PMF.pure_map])
      (by simp only [lateHost]; rw [fixed_map, l', PMF.pure_map]) (r.looked z v) (by simpa [Desk.cost] using owed_looked t z v)
  | «open» a =>
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := r
    simp only at a₁ a₂ a₃ a₄
    exact sure ((t.sealed a).elim 0 (·.1)) { s with shown := insert a s.shown, bad := s.bad ∨ s.sealed a = none } _
      (by rw [← a₁]; rfl) rfl ⟨a₁, congrArg (insert a) a₂, a₃, Or.imp a₄ (a₁ ▸ id), a₅, a₆, a₇⟩ le_self_add
  | list a cm =>
    have a₁ : s.sealed = t.sealed := r.sealed
    refine sure () _ _ rfl rfl ?_ ?_
    · by_cases n : t.sealed a = none
      · rw [if_pos n, if_pos (a₁ ▸ n)]; exact ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7⟩
      · rw [if_neg n, if_neg (a₁ ▸ n)]; exact r
    · split_ifs
      exacts [by simp only [Desk.cost, Nat.cast_one, one_mul]; exact owed_insert (a, cm) rfl rfl, le_self_add]
  | pair i l ct n =>
    by_cases h : i ∉ U ∧ l ∉ U ∧ i ≠ l
    swap
    · exact sure 0 s t (by simp only [host₄, base, dif_neg h]; rfl) (by simp only [lateHost, if_neg h]; rfl) r le_self_add
    have m : T (.veil (hid h) (ct, n)) = t.masks (min i l, max i l, ct, n) := r.masks _ _
    cases o : t.masks (min i l, max i l, ct, n) with
    | some v =>
      refine sure v s t ?_ (by simp only [lateHost, if_pos h, cell, o]; rfl) r le_self_add
      simp only [host₄, base, dif_pos h, ask]
      rw [lawWith_map, lawWith_call, half_some (by rfl) (m.trans o), PMF.pure_map]
    | none =>
      have l' : fixed g (lateHost U typed (.pair i l ct n) t) = (Common.unif Response).map fun v =>
          (v, { t with masks := @update _ _ (fun a b => propDecidable (a = b)) t.masks (min i l, max i l, ct, n) (some v) }) := by
        simp only [lateHost, if_pos h, cell, o]; rfl
      have l : Common.under (half shut Cel.law g) (host₄ U) (.pair i l ct n) (s, T) = (Common.unif Response).map fun v =>
          (v, s, update T (.veil (hid h) (ct, n)) (some v)) := by
        simp only [Common.under, host₄, base, dif_pos h, ask]
        rw [lawWith_map, lawWith_call, half_none (by rfl) (m.trans o), PMF.map_comp, PMF.map_comp]; rfl
      rw [l, l']
      refine ⟨0, by simp [owed], fun F F' _ k => ?_⟩
      rw [add_zero]
      refine Lock.map _ (fun v => ?_) F F' k
      refine ⟨r.1, r.2, r.3, r.4, r.5, fun h' n' => ?_, fun h' x => ?_⟩
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]; exact r.fresh h' n'
      · dsimp only
        by_cases e : Cel.veil h' x = .veil (hid h) (ct, n)
        · cases e; rw [Moment.upd_self]; exact (Moment.upd_self (A := fun _ => Option Response) (T := t.masks)).symm
        · refine (Moment.upd_ne e).trans ((r.masks h' x).trans (Moment.upd_ne (A := fun _ => Option Response) (T := t.masks) fun e' => e ?_).symm)
          simp only [Prod.mk.injEq] at e'
          rw [show h' = hid h from Subtype.ext (Prod.ext e'.1 e'.2.1), show x = (ct, n) from Prod.ext e'.2.2.1 e'.2.2.2]
  | «seal» a =>
    have n : t.sealed a = none := r.unsealed a al.1
    have f : T (.seed (spot a)) = none ∧ T (.own (spot a)) = none := r.fresh (spot a) (by rw [site_spot al.2]; exact al.1)
    let t' (x : Sown Γ) : Late Γ := { t with
      sealed := update t.sealed a (some x), bad := t.bad ∨ t.sealed a ≠ none ∨ 2 ^ 16 ≤ a.2.1 ∨ (a, x.2.1) ∈ t.listed }
    let u' (x : Sown Γ) : Late Γ × Tab (Cel.Ans (U := U)) := ({ s with sealed := update s.sealed a (some x) },
      update (update T (.seed (spot a)) (some x.1)) (.own (spot a)) (some x.2))
    have l' : fixed g (lateHost U typed (.seal a) t) = (Common.unif (Sown Γ)).map fun x => (x.2, t' x) := rfl
    have l (F) : mean (Common.under (half shut Cel.law g) (host₄ U) (.seal a) (s, T)) F =
        mean (Common.unif (Sown Γ)) fun x => F (x.2, u' x) := by
      simp only [Common.under, host₄, ask]
      rw [lawWith_call_seq, half_none (by rfl) f.1, mean_unif_prod]
      simp only [mean_map, mean_bind]
      refine congrArg _ (funext fun sd => ?_)
      rw [lawWith_call_seq, half_none (by rfl) ((update_of_ne (by simp) ..).trans f.2)]
      simp only [mean_map, mean_bind, lawWith_pure, mean_pure]; rfl
    rw [l']
    refine ⟨due t a, ?_, fun F F' one k => ?_⟩
    · rw [mean_map, ← mean_add_const]
      exact mean_le _ fun x _ => le_trans (owed_seal (t' := t' x) (x := x) n rfl rfl) le_self_add
    · rw [l, mean_map]
      refine le_trans (mean_le_add_bad (Common.unif (Sown Γ)) (g' := fun x => F' (x.2, t' x)) (B := fun x => (a, x.2.1) ∈ t.listed)
        (fun _ => one _) fun x _ miss => k _ _ _ ?_) (add_le_add le_rfl (meets_le t a))
      refine ⟨congrArg (update · a (some x)) r.sealed, r.2, r.3, ?_, fun b hb => ?_, fun h hh => ?_, fun h y => ?_⟩
      · rintro (b | b | b | b)
        exacts [r.bad b, absurd n b, absurd al.2 (not_lt.2 b), absurd b miss]
      · exact (update_of_ne (fun e => hb (.inl e)) ..).trans (r.unsealed b fun m => hb (.inr m))
      · have e : h ≠ spot a := fun e => hh (.inl (by rw [e, site_spot al.2]))
        simp only [u', ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, Cel.seed.injEq, Cel.own.injEq, e]
        exact r.fresh h fun m => hh (.inr m)
      · simp only [u', ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]; exact r.masks h y

theorem draws_le (U : Finset (Party Γ.ρ)) (D : Caller (Desk.Ans (Γ := Γ))) (w : ℕ) (c : Sess.Costs Desk.cost (D ()) w)
    (o : Orderly (D ()) ∅) : desk₄ U D ≤ desk₅ U D + w / 2 ^ 512 := by
  have zero : owed ({} : Late Γ) = 0 := by simp [owed]
  have := (averages_kept' (ν := Cel.law) shut (host₄ U) (¬ ·.bad) (D ()) {}).le (d := w * (2 ^ 512)⁻¹)
    (averages_won (lateHost U (typed (U := U))) (¬ ·.bad) (D ()) {}) fun g => by
      have := paid (ok := fun u => ¬ u.1.bad) (ok' := (¬ ·.bad)) Drawn owed (2 ^ 512)⁻¹ (fun _ _ _ r => mt r.bad) (draws_step g) (D ()) ∅
        ({}, fun _ => none) {} w o c ⟨rfl, rfl, rfl, id, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
      rwa [zero, add_zero] at this
  refine (toReal_le_add won_ne_top (by finiteness) this).trans_eq ?_
  simp [desk₅, div_eq_mul_inv]
end Glaze.Game.Quantum.Sessions.Desks
