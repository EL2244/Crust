import Refine.MoulinMajorityFull.Proof.CircuitLessJoined
import Refine.MoulinMajorityFull.Proof.CircuitLessMul
open Moulin MoulinMajority
open moulin_majority_full.circuit
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem push_kept (h : Is c m) (f : m.Fine pts) (x : circuit.Comparisons) {bits pairs : program.Wires} {vb vp : Wv} {g : ℕ}
    {b p : Ys → ℕ → Fp} (k : U64) (hb : IsW c bits vb) (hp : IsW c pairs vp) (b1 : m.Has vb (2 * g) b) (b2 : ¬ m.Waits vb)
    (p1 : m.Has vp g p) (p2 : ¬ m.Waits vp) (hg : g < 32) (hk : k.val < 4 ^ g) (fit : m.Fits (2 * g)) (hx : (segsOf x).length < 2 ^ 31) :
    circuit.Comparisons.push x c bits pairs k ⦃ i x' c' => ∃ m' l, Added pts c m c' m' (2 * g) ∧ i.val = (segsOf x).length ∧
      segsOf x' = segsOf x ++ [l] ∧ l.length = g ∧ m'.SegFree l ∧ (∀ ys, m'.SegAt ys l ((⟨g, b ys, p ys⟩ : MoulinMajority.Num Fp).segments k.val)) ∧ m'.kept = m.kept ⦄ := by
  have := big
  have n : x.lists.val.length = (segsOf x).length := by simp [segsOf]
  unfold circuit.Comparisons.push
  step with Wires.len_spec hp as ⟨g', hg'⟩
  step with Wires.len_spec hb as ⟨i, hi⟩
  obtain rfl : g = g'.val := by rw [hg', p1.len]
  rw [b1.len] at hi
  step as ⟨i1, hi1⟩
  step
  step
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = 4 ^ g'.val := by
    have : 2 ^ (2 * g'.val) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hi3, hi2, Nat.shiftLeft_eq, one_mul, u64_size, Nat.mod_eq_of_lt this, pow_mul]; rfl
  step
  step with one_spec h as ⟨one, ho⟩
  step with push_loop_spec h f g' k one (alloc.vec.Vec.with_capacity _ g') rfl ho hb hp b1 b2 p1 p2 hg fit as ⟨c1, l, m1, a, ln, kp, sa⟩
  step as ⟨v, hv⟩
  step as ⟨i5, hi5⟩
  obtain ⟨s1, s2⟩ := sa.seg
  refine ⟨m1, twos l.val, a, by simp [hv] at hi5; omega, by simp [segsOf, hv], ln, s1, fun ys => ?_, kp⟩
  rw [Num.segments_eq]; exact ln ▸ s2 ys
theorem push_spec (h : Is c m) (f : m.Fine pts) (x : circuit.Comparisons) {bits pairs : program.Wires} {vb vp : Wv} {g : ℕ}
    {b p : Ys → ℕ → Fp} (k : U64) (hb : IsW c bits vb) (hp : IsW c pairs vp) (b1 : m.Has vb (2 * g) b) (b2 : ¬ m.Waits vb)
    (p1 : m.Has vp g p) (p2 : ¬ m.Waits vp) (hg : g < 32) (hk : k.val < 4 ^ g) (fit : m.Fits (2 * g)) (hx : (segsOf x).length < 2 ^ 31) :
    circuit.Comparisons.push x c bits pairs k ⦃ i x' c' => ∃ m' l, Added pts c m c' m' (2 * g) ∧ i.val = (segsOf x).length ∧
      segsOf x' = segsOf x ++ [l] ∧ l.length = g ∧ m'.SegFree l ∧ ∀ ys, m'.SegAt ys l ((⟨g, b ys, p ys⟩ : MoulinMajority.Num Fp).segments k.val) ⦄ :=
  spec_mono (push_kept h f x k hb hp b1 b2 p1 p2 hg hk fit hx) fun ⟨_, _, _⟩ ⟨m', l, a, b, c, d, e, f, _⟩ => ⟨m', l, a, b, c, d, e, f⟩
theorem free_first : ∀ {l : List (ℕ × ℕ)}, m.SegFree l → ∀ z ∈ l, z.1 < m.wires
  | _ :: _, ⟨a, _, h⟩, z, hz => (List.mem_cons.1 hz).elim (fun e => e ▸ a.1) (free_first h z)
theorem round_loop1_spec (h : Is c m) (f : m.Fine pts) (x : circuit.Comparisons) {w : program.Wires} {b : ℕ}
    (hw : wv w = Wv.run b (roundSize (segsOf x))) (made : b + roundSize (segsOf x) ≤ m.wires)
    (hl : ∀ l ∈ segsOf x, ∀ z ∈ l, z.1 < m.wires) (fit : m.Fits ((segsOf x).map (·.length / 2)).sum)
    (out : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))) (e0 : out.val = []) :
    Comparisons.level_loop1 ⟨0#usize, x.lists.len⟩ x.lists c w out 0#usize ⦃ c' o =>
      Is c' (m.joinedAll (segsOf x) b).2 ∧ Ext c c' ∧ segsOf ⟨o⟩ = (m.joinedAll (segsOf x) b).1 ⦄ := by
  have n : x.lists.val.length = (segsOf x).length := by simp [segsOf]
  have lmax : x.lists.val.length ≤ Usize.max := x.lists.property
  set L := segsOf x with hL
  unfold Comparisons.level_loop1
  refine span_loop _ (fun j (s : program.Program × alloc.vec.Vec (alloc.vec.Vec (U32 × U32)) × Usize) => ∃ m1,
    Added pts c m s.1 m1 ((L.take j).map (·.length / 2)).sum ∧
    m.joinedAll L b = (segsOf ⟨s.2.1⟩ ++ (m1.joinedAll (L.drop j) (b + s.2.2.val)).1, (m1.joinedAll (L.drop j) (b + s.2.2.val)).2) ∧
    s.2.2.val + roundSize (L.drop j) = roundSize L ∧ s.2.1.val.length = j) _ _ _ _ (by simp)
    ⟨m, .refl h f _, by simp [segsOf, e0], by simp, by simp [e0]⟩ ?_ ?_
  · rintro j it it' ⟨c1, o, next⟩ _ hj e ⟨m1, a, h1, h2, h3⟩
    dsimp only at a h1 h2 h3
    have hj : j.val < x.lists.val.length := by simpa using hj
    have hj' : j.val < L.length := n ▸ hj
    have g1 := a.adds.grows
    rw [List.drop_eq_getElem_cons hj'] at h1 h2
    have sz : roundSize (L[j.val] :: L.drop (j.val + 1)) = (facs L[j.val]).length + roundSize (L.drop (j.val + 1)) := by
      rw [roundSize, List.map_cons, List.sum_cons, facs_length, roundSize]
    have sm : ((L.take (j.val + 1)).map (·.length / 2)).sum = ((L.take j.val).map (·.length / 2)).sum + L[j.val].length / 2 := by
      rw [List.take_succ_eq_append_getElem hj', List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have le : ((L.take (j.val + 1)).map (·.length / 2)).sum ≤ (L.map (·.length / 2)).sum := by
      conv_rhs => rw [← List.take_append_drop (j.val + 1) L, List.map_append, List.sum_append]
      omega
    unfold Comparisons.level_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    have ev : twos v.deref.val = L[j.val] := by simp [deref_val, hv, hL, segsOf]
    have el : v.deref.val.length = L[j.val].length := by rw [← ev]; simp [twos]
    apply spec_bind (joined_spec a.is a.adds.fine v.deref next hw (made.trans g1.wires.1) (by rw [ev]; omega)
      (fun z hz => (hl _ (List.getElem_mem hj') z (ev ▸ hz)).trans_le g1.wires.1) (el ▸ (fit.mono (sm ▸ le)).after g1))
    rintro ⟨⟨l, after⟩, c2⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    rw [ev] at a1 a3 a4
    step as ⟨o1, ho1⟩
    refine ⟨_, rfl, _, sm ▸ a.trans ⟨a1, a2, joined_adds _ a.adds.fine _⟩, ?_, by dsimp only; omega, by simp [ho1, h3]⟩
    rw [h1, joinedAll, a4, ← add_assoc]
    simp [segsOf, ho1, a3]
  · rintro it it' ⟨c1, o, next⟩ e ⟨m1, a, h1, -, -⟩
    unfold Comparisons.level_loop1.body
    simp only [e, bind_tc_ok]
    rw [List.drop_of_length_le (by simp [n])] at h1
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1]; exact ⟨a.is, a.ext, by simp [joinedAll]⟩⟩
def roundRoom (L : List (List (ℕ × ℕ))) : ℕ := 4 * roundSize L + (L.map (·.length / 2)).sum
theorem joined_kept : ∀ (l : List (ℕ × ℕ)) (m : Prog) (b : ℕ), (m.joined l b).2.kept = m.kept
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: _ :: l, _, _ => joined_kept l _ _
theorem joinedAll_kept : ∀ (L : List (List (ℕ × ℕ))) (m : Prog) (b : ℕ), (m.joinedAll L b).2.kept = m.kept
  | [], _, _ => rfl
  | l :: L, m, b => (joinedAll_kept L _ _).trans (joined_kept l m b)
theorem round_keeps (m : Prog) (L : List (List (ℕ × ℕ))) : (m.round L).2.kept = m.kept := by
  unfold Prog.round; dsimp only; split
  · rfl
  · exact joinedAll_kept _ _ _
theorem round_kept (h : Is c m) (f : m.Fine pts) (x : circuit.Comparisons) {K : Ys → List (List (Fp × Fp))}
    (hK : ∀ ys, m.SegsAt ys (segsOf x) (K ys)) (w : m.SegsFree (segsOf x)) (t : m.PreTake false (roundSize (segsOf x)))
    (fit : m.Fits (roundRoom (segsOf x))) (hc : m.Spare (roundSize (segsOf x))) :
    Comparisons.level x c ⦃ x' c' => ∃ m', m'.kept = m.kept ∧ Went pts c m c' m' (roundRoom (segsOf x)) ∧ m.Takes m' (roundSize (segsOf x)) ∧
      (segsOf x').map (·.length) = (segsOf x).map (fun l => (l.length + 1) / 2) ∧
      ∃ K' : Ys → List (List (Fp × Fp)), ∀ ys, m'.SegsAt ys (segsOf x') (K' ys) ∧
        ∀ n, Steps pts ys m m' ((K ys).map (mergeRounds (n + 1))) ((K' ys).map (mergeRounds n)) ⦄ := by
  obtain ⟨g, f', tk, ln, st⟩ := round_calls f hK w t
  suffices Comparisons.level x c ⦃ x' c' => Is c' (m.round (segsOf x)).2 ∧ Ext c c' ∧ segsOf x' = (m.round (segsOf x)).1 ⦄ by
    refine spec_mono this ?_
    rintro ⟨x', c'⟩ ⟨a, b, e⟩
    exact ⟨_, round_keeps _ _, ⟨a, b, g, f'⟩, tk, e ▸ ln, e ▸ st⟩
  have hn := roundSize_eq (segsOf x)
  have free (y) (hy : y ∈ (segsOf x).flatMap facs) := let ⟨l, hl, hm⟩ := List.mem_flatMap.1 hy; (w l hl).facs _ hm
  have f1 := fit.1
  unfold roundRoom at fit f1
  unfold Comparisons.level Prog.round
  step with round_loop0_spec x (fun z hz => ⟨lt_missing h (free z hz).1.1, lt_missing h (free z hz).2.1⟩) (by omega) as ⟨xs, ys, hx, hy⟩
  refine spec_bind (Pₘ := fun b => b = true ↔ xs.val = []) (exists_imp_spec ⟨_, rfl, by simp⟩) fun b hb => ?_
  have z : b = true ↔ (segsOf x).flatMap facs = [] := by
    rw [hb, ← List.map_eq_nil_iff (f := (·.val)), show xs.val.map _ = _ from hx, List.map_eq_nil_iff]
  split
  · next e => exact (spec_ok _).2 (by rw [if_pos (z.1 e)]; exact ⟨h, .refl c, rfl⟩)
  · next e =>
    rw [if_neg (mt z.2 e)]
    obtain ⟨x1, c1, y1, c2, p, c3, e1, e2, e3, i3, t3, wp⟩ := multiply_spec h f xs ys hx hy free (hn ▸ t)
      (fit.mono (by omega)) (hn ▸ hc)
    obtain ⟨g3, f3, -, v⟩ := multiply_calls f (fun y hy => ⟨(free y hy).1.1, (free y hy).2.1⟩) (hn ▸ t)
    have pos : 0 < roundSize (segsOf x) := hn ▸ List.length_pos_iff.2 (mt z.2 e)
    have := ((v 0).2 (roundSize (segsOf x) - 1) (by omega)).1
    have s1 := exists_imp_spec (P := (· = (x1, c1))) ⟨_, e1, rfl⟩
    have s2 := exists_imp_spec (P := (· = (y1, c2))) ⟨_, e2, rfl⟩
    have s3 := exists_imp_spec (P := (· = (p, c3))) ⟨_, e3, rfl⟩
    refine spec_bind s1 ?_; rintro _ rfl
    refine spec_bind s2 ?_; rintro _ rfl
    refine spec_bind s3 ?_; rintro _ rfl
    rw [hn] at g3 wp
    step with round_loop1_spec i3 f3 x wp (by omega) (fun l hl y hy => (free_first (w l hl) y hy).trans_le g3.wires.1)
      (fit.after g3) (alloc.vec.Vec.with_capacity _ x.lists.len) rfl as ⟨c4, o, a, b, d⟩
    exact ⟨a, t3.trans b, d⟩
theorem round_spec (h : Is c m) (f : m.Fine pts) (x : circuit.Comparisons) {K : Ys → List (List (Fp × Fp))}
    (hK : ∀ ys, m.SegsAt ys (segsOf x) (K ys)) (w : m.SegsFree (segsOf x)) (t : m.PreTake false (roundSize (segsOf x)))
    (fit : m.Fits (roundRoom (segsOf x))) (hc : m.Spare (roundSize (segsOf x))) :
    Comparisons.level x c ⦃ x' c' => ∃ m', Went pts c m c' m' (roundRoom (segsOf x)) ∧ m.Takes m' (roundSize (segsOf x)) ∧
      (segsOf x').map (·.length) = (segsOf x).map (fun l => (l.length + 1) / 2) ∧
      ∃ K' : Ys → List (List (Fp × Fp)), ∀ ys, m'.SegsAt ys (segsOf x') (K' ys) ∧
        ∀ n, Steps pts ys m m' ((K ys).map (mergeRounds (n + 1))) ((K' ys).map (mergeRounds n)) ⦄ :=
  spec_mono (round_kept h f x hK w t fit hc) fun ⟨_, _⟩ ⟨m', _, a⟩ => ⟨m', a⟩
end Refine.MoulinMajorityFull.Circ
