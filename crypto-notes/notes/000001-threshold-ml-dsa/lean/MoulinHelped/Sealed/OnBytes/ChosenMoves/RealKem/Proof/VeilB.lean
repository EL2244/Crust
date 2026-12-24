import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.VeilRel
/-! # From the middle host to strings: a test before a context is closed is a guess -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinHelped.Sealed.OnBytes.Veil (Known Agree Grew alike counted' rest sgn nth_zero' sgn_zero nth_at known_padOf pair_swap' pair_inj pair_eq sum_pads tr avg_padded trade
  avg_swapped leaves_congr only_mono dropped avg_pair guess swap swap_swap filter_owns calls_neither rest_eq)
variable {G : Setup} {S : Finset (Party G)} {n : ℕ × ℕ} {i j : Party G}

/-- The cells on which both tables agree. -/
def Shared : Spot G → Prop | .inl (.inl (.string ..)) | .inl (.inl (.spare ..)) => False | _ => True
structure RelB (s : Mid G) (T : Tab (Below G)) (t : Mid G) (T' : Tab (Below G)) : Prop where
  same : s = t
  agree : Agree Shared T T'
  strings : ∀ v j, s.spoke.lookup (v, j) = none → T (.inl (.inl (.string v j))) = none ∧ T' (.inl (.inl (.string v j))) = none
  spares : ∀ v j, T (.inl (.inl (.spare v j j))) ≠ none → ∃ S n own, (v, .inr (S, n, own)) ∈ s.uses ∧ s.Closed v S
variable {s s' : Mid G} {T T' U U' : Tab (Below G)}
theorem RelB.grew (r : RelB s T s T') (a : Agree Shared U U') (g : Grew Shared T U) (g' : Grew Shared T' U') (e : s'.spoke = s.spoke)
    (u : s.uses ⊆ s'.uses) : RelB s' U s' U' := by
  refine ⟨rfl, a, fun v j h => ?_, fun v j h => ?_⟩
  · rw [g _ id, g' _ id]; exact r.strings v j (e ▸ h)
  · rw [g _ id] at h
    obtain ⟨S, n, own, m, c⟩ := r.spares v j h
    exact ⟨S, n, own, u m, fun k hk => e ▸ c k hk⟩
theorem closed_cons {v v' S} {k z} (c : s.Closed v' S) (e : s'.spoke = ((v, k), z) :: s.spoke) : s'.Closed v' S := fun j m => by
  rw [e, List.lookup_cons]; split
  exacts [rfl, c j m]
theorem lookup_none {v v' k z} (e : s'.spoke = ((v, k), z) :: s.spoke) (h : s'.spoke.lookup (v', j) = none) :
    (v', j) ≠ (v, k) ∧ s.spoke.lookup (v', j) = none := by
  rw [e, List.lookup_cons] at h
  split at h
  · cases h
  · rename_i u; exact ⟨by simpa using u, h⟩
theorem plain_shared (z : Spot G) (u : Plain z) : Shared z := by rcases z with ((_ | _) | _) | _ <;> first | trivial | exact u
theorem only_pad (s : Mid G) (l rid i κ v S) : Only Shared (padOf i S (s.lane true l rid i κ v)) := by
  refine Only.map _ (OnBytes.Veil.Only.mapM fun j _ => Only.map _ ?_)
  have b : Only Shared (beside s i κ v j) := only_mono plain_shared (only_beside j)
  by_cases c : j ∈ G.corrupt
  · rw [lane_corrupt c]; exact b
  · rw [lane_honest c]
    refine Only.bind ?_ fun _ => b.map _
    cases rid <;> simp only [] <;> split_ifs <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩
theorem RelB.lay (r : RelB s T s T') (i κ v S) : RelB (s.lay i κ v S) T (s.lay i κ v S) T' :=
  r.grew r.agree (fun _ _ => rfl) (fun _ _ => rfl) rfl (List.Subset.refl _)
theorem RelB.empty (r : RelB s T s T') {v own k} (sv : s.Serves v (.inr (S, n, own))) (c : ¬ s.Closed v S) : T (.inl (.inl (.spare v k k))) = none := by
  by_contra h
  obtain ⟨S', n', own', m, c'⟩ := r.spares v k h
  cases sv _ m rfl; exact c c'

theorem padded_on {κ v own m} {W W' : Vals × Mid G → Low G Bool} {d : ℝ≥0∞} (mem : i ∈ S \ G.corrupt) (h₂ : n.2 ≤ 2 ^ 21) (sv : s.Serves v (.inr (S, n, own)))
    (r : RelB s T s T') (h : ∀ a s T t T', RelB s T t T' → lazy (RealKem.belowLaw G) (W (a, s)) T true ≤ lazy (RealKem.belowLaw G) (W' (a, t)) T' true + d) :
    lazy (RealKem.belowLaw G) (halfPadded s i κ v S n own m >>= W) T true ≤ lazy (RealKem.belowLaw G) (s.padded true true i κ v S n own m >>= W') T' true + d := by
  unfold halfPadded
  split_ifs with c
  · obtain ⟨no, cl⟩ := c
    have op : ¬ s.Closed v S := fun u => by have := u i mem; rw [no] at this; cases this
    simp only [Mid.padded, no, cl, if_true, LawfulMonad.bind_assoc, bind_map_left, pure_bind]
    refine alike (only_pad ..) r.agree fun a U U' x y y' => ?_
    have r' := r.grew x y y' rfl (List.Subset.refl _)
    let e (k : Party G) : Spot G := .inl (.inl (.spare v k k))
    have inj : Injective e := fun _ _ u => by cases u; rfl
    refine (fill_all (ν := RealKem.belowLaw G) (X := Party G → Lane) (Y := Lane) (e := e) (m := fun k z => z k) (l := (rest S i).toList) inj (fun k z => z k)
      (fun k z y => update z k y) (fun _ y => y) (fun _ _ => rfl) (fun _ => PMF.map_id _) (fun _ _ _ => update_self ..) (fun _ _ _ => by simp)
      (fun _ _ _ _ u => update_of_ne u ..) _ (Finset.nodup_toList _) fun k _ => r'.empty sv op).ge.trans ?_
    let b (j : Party G) (c : ℕ) : Fq := ((m + a + s.owed v S i) c).2 + (((s.spoke.lookup (v, j)).elim 0 (·.2)) c).2
    rw [avg_pair _ (swap_swap (S := S) (n := n) (i := i) own b)]
    refine le_trans ?_ (add_le_add (lazy_new (ν := RealKem.belowLaw G) (z := .inl (.inl (.string v i))) _ (r'.strings v i no).2).ge le_rfl)
    rw [← avg_plus]
    refine avg_le_avg fun u _ => (avg_le_avg fun z _ => ?_).trans (avg_const _ _).le
    set z' := (swap S n own i b (u, z)).2
    rw [Known.each (g := fun k => if k ∈ rest S i then z' k else 0) fun k => by
      split_ifs with w
      exacts [Known.ask (puts_at inj (Finset.mem_toList.2 w)), .pure]]
    have same : closing s v S n own i (m + a) (fun k => if k ∈ rest S i then z' k else 0) = fun c => (((m + a + s.owed v S i) c).1,
        if own ∧ ∃ j ∈ (S \ G.corrupt).erase i, Owns S n j c then (nth u c).2 else ((m + a + s.owed v S i) c).2) := by
      funext c
      refine Prod.ext rfl ?_
      simp only [closing]
      by_cases w : own ∧ ∃ j ∈ (S \ G.corrupt).erase i, Owns S n j c
      · obtain ⟨ow, j, mj, oj⟩ := id w
        have lt : c < 2 ^ 21 := oj.1.trans_le h₂
        rw [if_pos w, if_pos ow, filter_owns mj oj, sum_singleton, if_pos (show j ∈ rest S i from mj), nth, dif_pos lt, nth, dif_pos lt]
        simp only [z', OnBytes.Veil.swap]
        rw [if_pos ⟨ow, mj, oj⟩]
        simp only [b]; ring
      · rw [if_neg w]
        split_ifs with ow
        · rw [filter_false_of_mem (s := rest S i) fun j mj oj => w ⟨ow, j, mj, oj⟩, sum_empty, add_zero]
        · exact add_zero _
    rw [same]
    refine h _ _ _ _ _ ⟨rfl, fun c w => ?_, fun v' j w => ?_, fun v' j w => ?_⟩
    · rw [puts_off fun _ _ u => by subst u; exact w, put_ne _ _ fun u => by subst u; exact w]; exact x c w
    · obtain ⟨ne, w⟩ := lookup_none rfl w
      rw [puts_off (fun _ _ u => by cases u), put_ne _ _ fun u => ne (by cases u; rfl)]
      exact r'.strings v' j w
    · by_cases q : v' = v
      · subst q
        refine ⟨S, n, own, .head _, fun k mk => ?_⟩
        by_cases q : k = i
        · subst q; simp
        · exact closed_cons cl rfl k (mem_sdiff.2 ⟨mem_erase.2 ⟨q, (mem_sdiff.1 mk).1⟩, (mem_sdiff.1 mk).2⟩)
      · rw [puts_off fun _ _ u => q (by cases u; rfl)] at w
        obtain ⟨S', n', own', m', c'⟩ := r'.spares v' j w
        exact ⟨S', n', own', .tail _ m', closed_cons c' rfl⟩
  · simp only [Mid.padded, LawfulMonad.bind_assoc]
    refine alike (only_pad ..) r.agree fun a U U' x y y' => ?_
    have r' := r.grew x y y' rfl (List.Subset.refl _)
    rcases no : s.spoke.lookup (v, i) with _ | z
    · simp only [if_true, LawfulMonad.bind_assoc, bind_map_left, pure_bind]
      refine both_ask (ν := RealKem.belowLaw G) (ν' := RealKem.belowLaw G) (z := .inl (.inl (.string v i))) (z' := .inl (.inl (.string v i))) (fun u => u) (PMF.map_id _)
        (by rw [(r'.strings v i no).1, (r'.strings v i no).2]; rfl) fun u => h _ _ _ _ _ ⟨rfl, x.put _ _, fun v' j w => ?_, fun v' j w => ?_⟩
      · obtain ⟨ne, w⟩ := lookup_none rfl w
        rw [put_ne _ _ fun u => ne (by cases u; rfl), put_ne _ _ fun u => ne (by cases u; rfl)]
        exact r'.strings v' j w
      · rw [put_ne _ _ (by nofun)] at w
        obtain ⟨S', n', own', m', c'⟩ := r'.spares v' j w
        exact ⟨S', n', own', .tail _ m', closed_cons c' rfl⟩
    · exact h _ _ _ _ _ (r.grew x y y' rfl (List.subset_cons_self ..))
theorem verdict_on {κ v m y} {W W' : Bool × Mid G → Low G Bool} {d : ℝ≥0∞} (hi : i ∈ S) (h₂ : n.2 ≤ 2 ^ 21) (lo : 8 * #S ≤ n.2) (sv : s.Serves v (.inr (S, n, true)))
    (r : RelB s T s T') (h : ∀ a s T t T', RelB s T t T' → lazy (RealKem.belowLaw G) (W (a, s)) T true ≤ lazy (RealKem.belowLaw G) (W' (a, t)) T' true + d) :
    lazy (RealKem.belowLaw G) (halfVerdict s i κ v S n m y >>= W) T true ≤
      lazy (RealKem.belowLaw G) ((if true ∧ ¬ s.Closed v S then pure (false, s) else tested true s i κ v S n m y) >>= W') T' true + (d + .ofReal (1 / 2 ^ 183)) := by
  unfold halfVerdict
  by_cases c : s.Closed v S
  · rw [if_neg (not_not.2 c), if_neg fun u => u.2 c, tested, bind_map_left, bind_map_left]
    exact (alike (only_pad ..) r.agree fun a U U' x y y' => h _ _ _ _ _ (r.grew x y y' rfl (List.Subset.refl _))).trans (add_le_add le_rfl le_self_add)
  · rw [if_pos c, if_pos ⟨rfl, c⟩]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    rw [← dropped (padOf i S (s.lane true true none i κ v)) (W' (false, s))]
    refine alike (only_pad ..) r.agree fun a U U' x g g' => ?_
    have r' := r.grew x g g' rfl (List.Subset.refl _)
    have e : U (.inl (.inl (.spare v i i))) = none := r'.empty sv c
    refine (lazy_new (ν := RealKem.belowLaw G) (z := .inl (.inl (.spare v i i))) _ e).trans_le
      (le_trans ?_ (le_trans (add_le_add (h false _ _ _ _ r') le_rfl) (add_assoc ..).le))
    rw [← fill_true (W (false, s)) e]
    refine le_trans ?_ (add_le_add le_rfl (guess hi lo h₂ fun k =>
      (y k).2 + ((m + a - (s.spoke.lookup (v, i)).elim 0 (·.1) : Vals) k).2))
    refine le_of_le_of_eq (avg_le_avg fun u _ => ?_) (avg_sum (unif Lane) _ _)
    simp only [← add_assoc]
    split_ifs with w
    · exact (PMF.coe_le_one _ _).trans le_add_self
    · rw [add_zero]; exact le_of_eq (congrArg (fun b => lazy (RealKem.belowLaw G) (W (b, s)) _ true) (decide_eq_false w))
def tests (x : Svc G) : Bool := x matches .wish _ (.old _ (.verdict ..))
theorem stepped (x : Svc G) (s T t T') (W W' : x.Ans × Mid G → Low G Bool) (d : ℝ≥0∞) (nb : bad x = false) (r : RelB s T t T')
    (h : ∀ a s T t T', RelB s T t T' → lazy (RealKem.belowLaw G) (W (a, s)) T true ≤ lazy (RealKem.belowLaw G) (W' (a, t)) T' true + d) :
    lazy (RealKem.belowLaw G) (half x s >>= W) T true ≤ lazy (RealKem.belowLaw G) (mid true true true true x t >>= W') T' true +
      (d + (tests x).toNat * .ofReal (1 / 2 ^ 183)) := by
  obtain rfl := r.same
  have more {a b e : ℝ≥0∞} (u : a ≤ b + d) : a ≤ b + (d + e) := u.trans (add_le_add le_rfl le_self_add)
  by_cases o : OnPads x
  swap
  · refine more ?_
    rw [half_eq o, show mid true true true true x s = _ from frame o true true s s, bind_map_left, bind_map_left]
    exact alike (only_mono plain_shared (only_mid o ..)) r.agree fun a U U' x y y' => h _ _ _ _ _ (r.grew x y y' rfl (List.Subset.refl _))
  rcases x with z | x | x | z | p | i | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | c | ⟨u, t, j⟩ | ⟨j, h', rid, out, R⟩ | ⟨u, th⟩ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩⟩
  iterate 7 exact o.elim
  rotate_left
  iterate 6 exact o.elim
  cases x
  case deposit rid v S =>
    refine more ?_
    show lazy _ (mid true true true true _ s >>= W) T true ≤ _
    simp only [mid, Mid.wish, Mid.want]
    split_ifs
    · exact h _ _ _ _ _ r
    all_goals
      rw [bind_map_left, bind_map_left]
      exact alike (only_pad ..) r.agree fun a U U' x y y' => h _ _ _ _ _ (r.grew x y y' rfl (List.subset_cons_self ..))
  case padded v S n own m =>
    refine more ?_
    simp only [bad, decide_eq_false_iff_not, not_or, not_not, not_lt] at nb
    rw [mid_padded, half]
    split_ifs with sv
    exacts [padded_on (mem_sdiff.2 ⟨nb.2.1, nb.1⟩) nb.2.2.2 sv.1 (r.lay ..) h, h _ _ _ _ _ r]
  case verdict v S n m y =>
    simp only [bad, decide_eq_false_iff_not, not_or, not_not, not_lt] at nb
    rw [mid_verdict, half]
    by_cases g : (s.Serves v (.inr (S, n, true)) ∧ (s.spoke.lookup (v, i)).isSome) ∧ κ.new = ∅
    · rw [if_pos g, if_pos g, show (tests (.wish i (.old κ (.verdict v S n m y)))).toNat = 1 from rfl, Nat.cast_one, one_mul]
      exact verdict_on nb.2.1 nb.2.2.1 nb.2.2.2 g.1.1 (r.lay ..) h
    · rw [if_neg g, if_neg g]; exact more (h _ _ _ _ _ r)
  all_goals exact o.elim
theorem stepB : StepB := fun G B M nb c => by
  rw [between, RealKem.veiled, RealKem.staged, chance_on, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mul_one_div,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine (lazy_drawn (unif (Keys G)) _ _).trans_le (le_trans ?_ (add_le_add (lazy_drawn (unif (Keys G)) _ _).ge le_rfl))
  rw [← avg_plus]
  refine avg_le_avg fun K _ => ?_
  exact counted' (ν := RealKem.belowLaw G) (h := half) (h' := mid true true true true) (Rel := RelB) (bad := bad) (o := tests) stepped
    (l := fun b s => b && decide (true → s.Apart)) (l' := fun b s => b && decide (true → s.Apart))
    (fun _ _ _ _ _ r => by rw [r.same]) (B ()) M { keys := K, learnt := RealKem.known G } (fun _ => none) { keys := K, learnt := RealKem.known G } (fun _ => none) nb c
    ⟨rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ u => (u rfl).elim⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
