import Sylvanite.Witness.Pop1
/-! With a stuck generator, one watched session gives away a uniform password from a dictionary. -/
open ENNReal
namespace Sylvanite.Witness.Pop1
open Final Final.Model Final.Scheme Privacy Witness.Live
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak)
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem onKey_keyed (f : S.SK → Bytes → Comp Q R Bool) :
    onKey S f = out (unif R) (keyed S f) [] true := by
  simp only [onKey, keyed, bind_assoc]
  congr 3; funext s; congr 1; funext ⟨_, o⟩; cases o <;> rfl

/-- The ordered pairs of different members. -/
def pairs (l : List Bytes) : List (Bytes × Bytes) := (l ×ˢ l).filter fun p => p.1 ≠ p.2

open Classical in
theorem requests_ge {t : Bytes} {l : List Bytes} (hn : l.Nodup) (h2 : 2 ≤ l.length)
    (hd : ∀ H pk ref xs, ∃ o, Gives H (reqOf S pk ref t xs) o) {ε : ℝ≥0∞}
    (he : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Pr (out (unif R) (differ S t (List.replicate S.nOut x)
      (List.replicate S.nOut y)) []) (· = false) ≤ ε) :
    1 - l.length ^ 2 * ε ≤ onKey S fun sk pk => (fun ps => decide (ps.map Prod.snd).Nodup) <$>
      requests S pk (S.ref sk) t l := by
  have mem : ∀ {x y}, (x, y) ∈ pairs l ↔ x ∈ l ∧ y ∈ l ∧ x ≠ y := by simp [pairs, and_assoc]
  have ne : pairs l ≠ [] := by
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    iterate 2 simp at h2
    exact List.ne_nil_of_mem (mem (x := a) (y := b) |>.2 ⟨by simp, by simp, by simp at hn; exact hn.1.1⟩)
  let d := fun p : Bytes × Bytes =>
    differ S t (List.replicate S.nOut p.1) (List.replicate S.nOut p.2)
  rw [onKey_keyed, ← rom_hon]
  refine true_ge ((Pointwise.rom.pr_le_sum (Finset.univ : Finset (Fin (pairs l).length))
    (a := fun _ => 1) (ε := 0) (d := fun i => hon (d (pairs l)[i.val])) (F := fun _ => (· = false))
    fun H _ τ e u => ?_).trans ?_)
  · simp only [at_run_hon, one_mul, add_zero]
    refine (keyed_le ne fun sk pk _ => ?_).trans_eq (Fin.sum_univ_fun_getElem (pairs l)
      fun p => Pr ((d p).eval H) (· = false)).symm
    choose v hv using hd H pk (S.ref sk)
    simp only [eval_bind, eval_map, hv, PMF.pure_bind, PMF.pure_map]
    by_cases c : ∃ p ∈ pairs l, v (List.replicate S.nOut p.1) = v (List.replicate S.nOut p.2)
    · obtain ⟨p, hp, e⟩ := c
      refine (Pr_le_one ..).trans (le_trans ?_ (List.le_sum_of_mem (List.mem_map_of_mem hp)))
      simp [e]
    rw [Pr_map]
    refine (pr_eq_zero fun ps hps => ?_).le.trans zero_le
    obtain ⟨e, h⟩ := mem_requests S l ps hps
    have : ps.map Prod.snd = l.map fun x => v (List.replicate S.nOut x) := by
      rw [← e, List.map_map]
      refine List.map_congr_left fun a ha => ?_
      have := h a ha
      erw [hv, PMF.mem_support_pure_iff] at this
      exact this
    simp only [this, decide_eq_false_iff_not, not_not]
    exact hn.map_on fun x hx y hy e => by_contra fun ne => c ⟨(x, y), mem.2 ⟨hx, hy, ne⟩, e⟩
  · simp only [rom_hon, one_mul, add_zero]
    refine (Finset.sum_le_card_nsmul _ _ ε fun i _ => ?_).trans ?_
    · obtain ⟨a, b, c⟩ := mem.1 (List.getElem_mem i.2)
      exact he _ a _ b c
    · have : (pairs l).length ≤ l.length ^ 2 :=
        (List.length_filter_le ..).trans (by rw [List.length_product, sq])
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr; exact_mod_cast this

/-- The uniform law on a list. -/
noncomputable def dict (l : List Bytes) (h : 2 ≤ l.length) : PMF Bytes :=
  PMF.uniformOfFinset l.toFinset (by rcases l with _ | ⟨a, l⟩; exacts [by simp at h, ⟨a, by simp⟩])

theorem dict_mem {l h} : Pr (dict l h) (· ∈ l) = 1 := by
  refine le_antisymm (Pr_le_one ..) ((Pr_true (dict l h)).symm.le.trans (Pr_mono _ fun a ha _ => ?_))
  simpa [dict] using ha

theorem dict_guessable {l h len} (hn : l.Nodup) (hl : ∀ x ∈ l, x.length = len) :
    Guessable (dict l h) 1 (1 / l.length) := by
  refine ⟨⟨len, fun x hx => hl x (by simpa [dict] using hx)⟩, fun s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact (pr_eq_zero (by simp)).le.trans zero_le
  refine (Pr_mono _ (F := (· = a)) fun b _ hb => Finset.card_le_one.1 hs b hb a ha).trans ?_
  rw [Pr_eq_tsum, tsum_eq_single a (by simp +contextual)]
  simp only [dict, PMF.uniformOfFinset_apply, List.toFinset_card_of_nodup hn]
  split_ifs <;> simp

/-- **No guess, and the password is found** among those of `l`, where a blind guess succeeds once in `l.length`, unless
two of them give the same request. -/
theorem stuck_dict {t : Bytes} {l : List Bytes} {len} (hn : l.Nodup) (h2 : 2 ≤ l.length)
    (hl : ∀ x ∈ l, x.length = len) (hv : ∀ H pk ref, ∃ o, Gives H (S.validate pk ref) o) {ε : ℝ≥0∞}
    (he : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Pr (out (unif R) (differ (stuckRnd S) t (List.replicate S.nOut x)
      (List.replicate S.nOut y)) []) (· = false) ≤ ε) :
    1 - l.length ^ 2 * ε ≤ (stuckRnd S).pwAdv (M := rom Q R) 0 (1 / l.length)
      (watcher (stuckRnd S) (dict l h2) t l) := by
  refine le_trans ?_ (stuckRnd_broken S (dict_guessable hn hl) hv)
  rw [dict_mem, one_mul]
  exact requests_ge (stuckRnd S) hn h2 (fun H pk ref => stuck_reqOf S hv H pk ref t) he

end Sylvanite.Witness.Pop1
