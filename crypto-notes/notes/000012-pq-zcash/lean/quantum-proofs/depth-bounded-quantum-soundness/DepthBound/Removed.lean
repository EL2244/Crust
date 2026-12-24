import DepthBound.Final
import DepthBound.Guess
/-! The run without collisions and guessed salts stays close to the real run. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last W M K : Type} {h R : ℕ} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype W]
  {F : Format Pos X Sym Dg Y h R} (C : Core W X Y) {T L n : ℕ} {p δ : ℝ}
  (fl : F.Flat p) (q : ∀ w, ∑ s ∈ range C.S, C.wid s w ≤ T)

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem Core.nth_kept (s d : ℕ) : C.Kept s (C.Nth s d) := (C.nth_log s d).kept

theorem flow_cl (P : ℕ → W × DB X Y → Prop) :
    ∀ s, On (fun b => ¬ CL F b.2) (C.flow P (fun _ b => ¬ CL F b.2) s)
  | 0 => fun b k => by
    rintro ⟨_, _, _, _, _, _, a, _⟩
    rw [C.flow_zero _ _ k] at a
    exact nomatch a
  | s + 1 => fun b k => (C.flow_succ _ _ k).choose_spec.2

include fl q in
theorem cl_step (P : ℕ → W × DB X Y → Prop) {s : ℕ} (hs : s < C.S) (E : W → Prop) :
    nm (cut (fun b => E b.1) (cut (fun b => CL F b.2) (C.bch s (C.flow P (fun _ b => ¬ CL F b.2) s)))) ^ 2
      ≤ C.fex P (fun _ b => ¬ CL F b.2) (fun _ _ _ => 0) s 0 fun w _ => if E w then 12 * T * p * C.wid s w else 0 := by
  have p0 := fl.nonneg
  rw [nm_fst, Core.fex, Fintype.sum_prod_type]
  refine sum_le_sum fun w _ => ?_
  by_cases e : E w
  swap
  · simp [nm_sq, cut, e]
  have k := blocks (P := CL F) (Q := fun Γ => ¬ CL F Γ) (T := bat (C.ask s w) (C.u s w))
    (fun Γ x => if x ∈ C.ask s w then none else Γ x)
    (fun Γ Γ' ne => funext fun x => by split_ifs with c; exacts [rfl, bat_off ne x c])
    (fun Γ => (C.ask s w).card * p * (6 * ent (C.ask s w) Γ + 12 * ((C.ask s w).card - 1 : ℕ))) (fun _ => by positivity)
    (fun Γ0 => (grow_cl (fun x _ => C.u_good s w x) fl Γ0).mono (fun _ _ _ _ z => z) fun Γ z =>
      ⟨z.1, fun x c => by rw [← z.2]; exact (if_neg c).symm⟩)
    (v := fun Γ => C.flow P (fun _ b => ¬ CL F b.2) s (w, Γ)) fun Γ k => flow_cl C P s (w, Γ) k
  refine le_trans (le_of_eq ?_) (k.trans (sum_le_sum fun Γ _ => ?_))
  · congr 2; funext Γ; exact if_pos e
  · rw [C.fΨ_zero, if_pos e]
    by_cases z : C.flow P (fun _ b => ¬ CL F b.2) s (w, Γ) = 0
    · simp [z]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← C.fΨ_zero P _ fun _ _ _ => 0] at z
    have a := C.fentries P _ _ z
    rw [show C.done (fun _ _ _ => 0) s 0 w = ∅ from filter_false_of_mem fun _ _ => lt_irrefl _, card_empty] at a
    rw [ent_off (Γ' := Γ) fun x c => (if_neg c).symm]
    have t : 6 * ent (C.ask s w) Γ + 12 * ((C.ask s w).card - 1) ≤ 12 * T := by
      have := ent_le (C.ask s w) Γ
      have := C.ask_le s w
      have := C.wid_le q hs w
      omega
    have t' : (6 * ent (C.ask s w) Γ + 12 * ((C.ask s w).card - 1 : ℕ) : ℝ) ≤ 12 * T := by exact_mod_cast t
    have k : ((C.ask s w).card : ℝ) ≤ C.wid s w := by exact_mod_cast C.ask_le s w
    calc _ ≤ C.wid s w * p * (12 * T) := by gcongr
      _ = _ := by ring

variable {mem : W → M} (Λ : Ledger mem C.stage K (Record Pos X Y Last) n δ) (σ : Salting F K)
/-- A salt drawn at stage s is already in the salt field of an entry. -/
def Hit (s : ℕ) (b : W × DB X Y) : Prop := ∃ l ρ x, Λ.salt l (mem b.1) = some (s, ρ) ∧ b.2 x ≠ none ∧ σ.fld x = ρ
/-- The run without collisions and guesses. -/
def clean : ℕ → W × DB X Y → ℂ := C.flow (fun s b => ¬ Hit C Λ σ s b) fun _ b => ¬ CL F b.2

variable (δ0 : 0 ≤ δ) (d : ∀ w, ((range C.S).filter fun s => C.wid s w ≠ 0).card ≤ L)
include fl q δ0 d in
/-- Removing collisions and guesses. -/
theorem removed : nm ((fun b : W × DB X Y => amp C.final b.1 b.2) - clean C Λ σ C.S)
    ≤ n * √(T * δ) + √(12 * L * T ^ 2 * p) := by
  have p0 := fl.nonneg
  let P : ℕ → W × DB X Y → Prop := fun s b => ¬ Hit C Λ σ s b
  let Q : ℕ → W × DB X Y → Prop := fun _ b => ¬ CL F b.2
  let hit : ℕ → Fin n → W × DB X Y → Prop := fun s l b =>
    ∃ ρ x, Λ.salt l (mem b.1) = some (s, ρ) ∧ b.2 x ≠ none ∧ σ.fld x = ρ
  let fst : ℕ → Fin n → W × DB X Y → Prop := fun s l b => hit s l b ∧ ∀ l' < l, ¬ hit s l' b
  let x : ℕ → W × DB X Y → ℂ := fun s => cut (fun b => CL F b.2) (C.bch s (C.flow P Q s))
  let z : ℕ → W × DB X Y → ℂ := fun s => cut (Hit C Λ σ (s + 1)) (C.mid P Q s)
  let E : ℕ → ℕ ⊕ Fin n → W → Prop := fun s => Sum.elim (C.Nth s) fun l => Drawn C Λ l (s + 1)
  have := drift ((range L).disjSum univ) (fun s => (onFst (C.stage (s + 1))).comp (C.bch s))
    (fun s v => (onFst_con (C.con _) _).trans (C.bch_con s v))
    (fun s => (fun b : W × DB X Y => amp (fun H => C.state H s) b.1 b.2) - C.flow P Q s)
    (fun s => Sum.elim (fun d => onFst (C.stage (s + 1)) (cut (fun b => C.Nth s d b.1) (x s)))
      fun l => cut (fst (s + 1) l) (z s))
    (fun s γ b => E s γ b.1) C.S ?_ (fun s hs => ?_) (fun s γ => ?_) (fun s γ v o => ?_) (fun s s' γ b a c => ?_)
  · refine this.trans ?_
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    rw [add_comm]
    refine add_le_add ((sum_le_card_nsmul _ _ _ fun l _ => Real.sqrt_le_sqrt (x := _) (y := T * δ) ?_).trans_eq
      (by simp)) (Real.le_sqrt_of_sq_le ((roots_le _ fun _ _ => by positivity).trans ?_))
    · refine (sum_le_sum fun s hs => (pow_le_pow_left₀ (nm_nonneg _) ?_ 2).trans
        (hit_le C Λ P Q σ.fld δ0 q l (mem_range.1 hs))).trans ?_
      · rw [← pow_le_pow_iff_left₀ (nm_nonneg _) (nm_nonneg _) two_ne_zero, cut_sq, cut_sq]
        refine sum_le_sum fun b _ => ?_
        by_cases c : fst (s + 1) l b
        · rw [if_pos c, if_pos c.1]; simp only [z, cut]; split_ifs <;> simp
        · rw [if_neg c]; positivity
      · rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) (drawn_sum C Λ P Q l _)
    · rw [card_range, show (12 : ℝ) * L * T ^ 2 * p = L * (12 * T * p * T) by ring, sum_comm]
      refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun s hs => ?_) (C.fex_budget P Q (fun _ _ _ => 0) C.S
        (f := fun s w => 12 * T * p * C.wid s w) (fun _ _ => by positivity)
        (fun s t lt w' w k => by simp only [C.keep t w' w k s lt]) (fun w => ?_) (by positivity))) (Nat.cast_nonneg _)
      · refine (sum_le_sum fun d _ => (pow_le_pow_left₀ (nm_nonneg _) (onFst_con (C.con _) _) 2).trans
          (cl_step C fl q P (mem_range.1 hs) (C.Nth s d))).trans ?_
        simp only [Core.fex]
        rw [sum_comm]
        refine sum_le_sum fun b _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (ite_sum_le _ (fun d => C.Nth s d b.1) (by positivity)
          fun _ _ a c => a.2.symm.trans c.2) (sq_nonneg _)
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast q w) (by positivity)
  · funext b
    refine sub_eq_zero.2 ?_
    by_cases k : amp (fun H => C.state H 0) b.1 b.2 = 0
    · simp [Core.flow, cut, k]
    · refine (if_pos fun ⟨_, _, y, _, c, _⟩ => c ?_).symm
      rw [amp_const (i := C.stage 0 *ᵥ C.init) k]
  · have e1 : ∑ d ∈ range L, cut (fun b => C.Nth s d b.1) (x s) = x s := by
      refine sum_cut _ (fun b k => ?_) fun _ _ _ _ _ a c => a.2.symm.trans c.2
      have ne : C.wid s b.1 ≠ 0 := fun e => by
        have a : C.ask s b.1 = ∅ := card_eq_zero.1 (Nat.le_zero.1 (e ▸ C.ask_le s b.1))
        have c := cut_on _ _ b k
        obtain ⟨Γ, u, v⟩ := onSnd_ne (U := fun w => bat (C.ask s w) (C.u s w)) (v := C.flow P Q s) (b := b)
          fun e => k (by simp only [x, cut]; exact (if_pos c).trans e)
        rw [a] at u
        exact flow_cl C P s _ v ((funext fun y => bat_off u y (notMem_empty y) : b.2 = Γ) ▸ c)
      exact ⟨_, mem_range.2 ((C.nth_lt hs ne).trans_le (d _)), ne, rfl⟩
    have e2 : ∑ l, cut (fst (s + 1) l) (z s) = z s := by
      refine sum_cut _ (fun b k => ?_) fun i _ j _ b a c => ?_
      · obtain ⟨l, k⟩ := cut_on _ _ b k
        obtain ⟨l, k, m⟩ := WellFounded.has_min wellFounded_lt {l | hit (s + 1) l b} ⟨l, k⟩
        exact ⟨l, mem_univ _, k, fun l' lt c => m l' c lt⟩
      · exact le_antisymm (not_lt.1 fun lt => a.2 j lt c.1) (not_lt.1 fun lt => c.2 i lt a.1)
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr]
    rw [← map_sum, e1, e2, C.amp_succ, AddMonoidHom.comp_apply, map_sub, map_sub]
    have a : C.bch s (C.flow P Q s) = x s + cut (Q s) (C.bch s (C.flow P Q s)) := (cut_split _ _).symm
    have c : C.mid P Q s = z s + C.flow P Q (s + 1) := (cut_split _ _).symm
    rw [a, map_add, show onFst (C.stage (s + 1)) (cut (Q s) (C.bch s (C.flow P Q s))) = C.mid P Q s from rfl, c]
    show onFst _ (C.bch s _) - _ = _
    abel
  · rcases γ with d | l
    · exact stage_on (N := C.Nth s d) (N' := C.Nth s d) (fun w' w k c => (C.nth_kept s d _ s.lt_succ_self w' w k).mpr c)
        (cut_on _ _)
    · exact fun b k => let ⟨ρ, _, a, _⟩ := (cut_on _ _ b k).1; ⟨ρ, a⟩
  · refine stage_on (N := fun w => ∃ s' < s, E s' γ w) (N' := fun w => ∃ s' < s, E s' γ w)
      (fun w' w k ⟨s', lt, c⟩ => ⟨s', lt, ?_⟩) (C.bch_on (N := fun w => ∃ s' < s, E s' γ w) o)
    rcases γ with d | l
    · exact (C.nth_kept s' d _ (lt.trans s.lt_succ_self) w' w k).mpr c
    · exact (drawn_keep C Λ k (Nat.succ_lt_succ lt)).2 c
  · rcases γ with d | l
    · exact C.nth_once a c
    · exact Nat.succ_injective (drawn_once C Λ a c)

end DepthBound
