import Refine.Glaze.Proof.Rotation.Pair
import Refine.Glaze.Proof.Rotation.Mirror
/-! # The entries of a reflection -/
noncomputable section
namespace Refine.Glaze.Rotation
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze Classical Finset
open Common (Bytes)
open Mldsa (Gives read)

/-- The values that a list of pairs gives, rounded. -/
def flat (ps : List (ℤ × ℤ)) : List ℤ := (ps.flatMap fun g => [g.1, g.2]).map (roundedUp · 20)
theorem flat_length (ps : List (ℤ × ℤ)) : (flat ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [flat] at ih ⊢; omega
theorem flat_snoc (ps : List (ℤ × ℤ)) (p : ℤ × ℤ) : flat (ps ++ [p]) = flat ps ++ [roundedUp p.1 20] ++ [roundedUp p.2 20] := by
  simp [flat]
/-- Each entry is below 14.5 in size. -/
def Short (x : List ℤ) : Prop := ∀ v ∈ x, |v| ≤ 29 * 2 ^ 27
theorem sq_snoc (x : List ℤ) (v : ℤ) : sq (x ++ [v]) = sq x + v * v := by simp [sq, pow_two]
theorem Short.sq_le {x : List ℤ} (h : Short x) : 0 ≤ sq x ∧ sq x ≤ x.length * (29 * 2 ^ 27) ^ 2 := by
  induction x using List.reverseRecOn with
  | nil => simp [sq]
  | append_singleton x v ih =>
    have a := ih fun w hw => h w (by simp [hw])
    have b := h v (by simp)
    have : v * v ≤ (29 * 2 ^ 27) ^ 2 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg v]
    have := mul_self_nonneg v
    rw [sq_snoc, List.length_append, List.length_singleton]
    push_cast
    constructor <;> linarith [a.1, a.2]
theorem draws_mem {α : Type} {draw : ℕ → Option (α × ℕ)} {n i p} (h : draws draw n i = some p) :
    ∀ x ∈ p.1, ∃ j k, draw j = some (x, k) := by
  induction n generalizing p with
  | zero => cases h; nofun
  | succ n ih =>
    simp only [draws, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨xs, j⟩, h1, ⟨x, k⟩, h2, rfl⟩ := h
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact ih h1 y hy
    · exact ⟨j, k, by rw [List.mem_singleton.1 hy]; exact h2⟩
theorem round_short {g : ℤ} (h : |g| ≤ 29 * 2 ^ 47) : |roundedUp g 20| ≤ 29 * 2 ^ 27 := roundedUp_abs (by norm_num) (h.trans (by norm_num))
theorem entries_le {m f i p} (h : entries m f i = some p) : p.1.length = m ∧ Short p.1 := by
  obtain ⟨⟨ps, j⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have l := draws_length e
  refine ⟨by show ((flat ps).take m).length = m; rw [List.length_take, flat_length, l]; omega, fun v hv => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hv)
  obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨a, b, e'⟩ := draws_mem e p hp
  have := pair_le e'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  exacts [round_short this.1, round_short this.2]

/-- The vector x holds the first m of the values l, and n its squared length. -/
def HoldsFirst (m : ℕ) (l : List ℤ) (x : Vec I64) (n : I128) : Prop := ints x.val = l.take m ∧ n.val = sq (l.take m) ∧ Short l
theorem take_snoc (l : List ℤ) (v : ℤ) (m : ℕ) : (l ++ [v]).take m = if (l.take m).length < m then l.take m ++ [v] else l.take m := by
  rw [List.length_take]
  split
  · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)]
  · exact List.take_append_of_le_length (by omega)
theorem two_spec (m : Usize) (hm : m.val ≤ 257) (a b : I128) (ha : |a.val| ≤ 29 * 2 ^ 47) (hb : |b.val| ≤ 29 * 2 ^ 47) {l x n}
    (h : HoldsFirst m.val l x n) : rotation.Rotation.expand_loop1_loop0_loop0_loop0 ⟨[a, b]⟩ m x n ⦃ x' n' =>
      HoldsFirst m.val (l ++ [roundedUp a.val 20] ++ [roundedUp b.val 20]) x' n' ⦄ := by
  have bits := bits_val
  have eb : rotation.ENTRY_BITS.val = 28 := by simp [rotation.ENTRY_BITS]
  unfold rotation.Rotation.expand_loop1_loop0_loop0_loop0
  refine yields_loop _ [a, b] (fun pre s => HoldsFirst m.val (l ++ pre.map fun g : I128 => roundedUp g.val 20) s.1 s.2) _ ?_ ?_
    (yields_array [a, b]) [] (x, n) rfl (by simpa using h)
  · rintro s s' ⟨x, n⟩ e hy
    simp only [rotation.Rotation.expand_loop1_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hy⟩
  · rintro pre g rest s s' ⟨x, n⟩ hp e ⟨h1, h2, h3⟩
    have hg : |g.val| ≤ 29 * 2 ^ 47 := by
      have : g ∈ [a, b] := by rw [hp]; simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> assumption
    rw [List.map_append, ← List.append_assoc, List.map_singleton]
    generalize l ++ pre.map (fun g : I128 => roundedUp g.val 20) = l' at h1 h2 h3 ⊢
    dsimp only at h1 h2 h3
    have hr := round_short hg
    have sh : Short (l' ++ [roundedUp g.val 20]) := fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact h3 v hv
      · rwa [List.mem_singleton.1 hv]
    have len : x.val.length = (l'.take m.val).length := by rw [← h1, ints_length]
    have bd := Short.sq_le (x := l'.take m.val) fun v hv => h3 v (List.mem_of_mem_take hv)
    have := abs_le.1 hg
    simp only [rotation.Rotation.expand_loop1_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e2' : i2.val = 2 ^ 19 := by rw [e2, e1, e0, bits, eb, shl128 (by norm_num)]; norm_num
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨v, ev⟩
    have ev' : v.val = roundedUp g.val 20 := by rw [ev, shr_eq, e3, e2', e4, bits, eb]; rfl
    rw [← ev'] at hr sh ⊢
    unfold HoldsFirst
    rw [take_snoc, ← len]
    split
    · rename_i c
      have c' : x.val.length < m.val := by scalar_tac
      have vv : 0 ≤ v.val * v.val ∧ v.val * v.val ≤ (29 * 2 ^ 27) ^ 2 :=
        ⟨mul_self_nonneg _, by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg v.val]⟩
      have nn : n.val ≤ 257 * (29 * 2 ^ 27) ^ 2 := by
        rw [h2]; refine bd.2.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num)); rw [← len]; omega
      have n0 : 0 ≤ n.val := h2 ▸ bd.1
      step as ⟨i6, e6⟩
      step as ⟨n1, e7⟩
      step as ⟨i7, e8⟩
      have e8' : i7.val = v.val := by
        rw [e8, IScalar.cast_val_eq]; exact bmod_small (k := 63) (hr.trans_lt (by norm_num))
      step as ⟨x1, e9⟩
      refine .inl ⟨_, rfl, ?_, ?_, sh⟩
      · rw [if_pos c', e9, ← h1, ← e8']; simp [ints]
      · rw [if_pos c', sq_snoc, e7, e6, h2]
    · rename_i c
      have c' : ¬ x.val.length < m.val := by scalar_tac
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      rw [if_neg c']
      exact ⟨h1, h2, sh⟩

theorem draws_cons {α : Type} (draw : ℕ → Option (α × ℕ)) (n i : ℕ) : draws draw (n + 1) i =
    (draw i).bind fun x => (draws draw n x.2).map fun p => (x.1 :: p.1, p.2) := by
  induction n with
  | zero => simp only [draws]; cases h : draw i <;> simp [h]
  | succ n ih =>
    rw [draws, ih]
    cases h : draw i with
    | none => rfl
    | some x =>
      simp only [Option.bind_some, draws]
      cases draws draw n x.2 with
      | none => rfl
      | some p => cases draw p.2 <;> simp_all
theorem fill_turn (d m x n) : rotation.Rotation.expand_loop1_loop0_loop0 d m x n =
    rotation.Rotation.expand_loop1_loop0_loop0.body m d x n >>= fun r => match r with
      | cont s => rotation.Rotation.expand_loop1_loop0_loop0 s.1 m s.2.1 s.2.2 | done y => ok y := by
  unfold rotation.Rotation.expand_loop1_loop0_loop0
  rw [loop_turn]
  congr 1
  funext r
  cases r <;> rfl
theorem fill_runs {f} (m : Usize) (hm : m.val ≤ 257) (k : ℕ) : ∀ (ps : List (ℤ × ℤ)) (d : draw.Draw) x n i, Gives d f i →
    ps.length + k = (m.val + 1) / 2 → HoldsFirst m.val (flat ps) x n →
    Runs (rotation.Rotation.expand_loop1_loop0_loop0 d m x n) (draws (pair f) k i) fun r p =>
      Gives r.1 f p.2 ∧ HoldsFirst m.val (flat (ps ++ p.1)) r.2.1 r.2.2 := by
  induction k with
  | zero =>
    intro ps d x n i g l h
    have len : x.val.length = m.val := by rw [← ints_length, h.1, List.length_take, flat_length]; omega
    rw [fill_turn]
    simp only [rotation.Rotation.expand_loop1_loop0_loop0.body]
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok]
    exact Runs.ok ⟨g, by simpa using h⟩
  | succ k ih =>
    intro ps d x n i g l h
    have len : x.val.length < m.val := by rw [← ints_length, h.1, List.length_take, flat_length]; omega
    rw [fill_turn, draws_cons]
    simp only [rotation.Rotation.expand_loop1_loop0_loop0.body]
    rw [if_pos (by scalar_tac), bind_assoc]
    refine Runs.bind (pair_runs d g) ?_
    rintro ⟨⟨a, b⟩, d1⟩ ⟨p, j⟩ hp ⟨rfl, g1⟩
    have bd := pair_le hp
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_tc_ok, uncurry_apply_pair, bind_assoc]
    refine Runs.step (spec_mono (two_spec m hm a b bd.1 bd.2 h) ?_)
    rintro ⟨x1, n1⟩ h1
    simp only [bind_tc_ok, uncurry_apply_pair]
    have := ih (ps ++ [(a.val, b.val)]) d1 x1 n1 j g1 (by simp; omega) (by rw [flat_snoc]; exact h1)
    cases e : draws (pair f) k j with
    | none => rw [e] at this; exact this
    | some q => rw [e] at this; exact spec_mono this fun r hr => by simpa using hr
/-- The loop that draws a vector until it is long enough. -/
theorem kept_runs {f i} (d : draw.Draw) (scale : I128) (m : Usize) (hs : scale.val = 2 ^ 28) (hm : m.val ≤ 257) (g : Gives d f i) :
    Runs (rotation.Rotation.expand_loop1_loop0 d scale m) (retry (entries m.val f) (fun x => m.val * 2 ^ 56 ≤ 4 * sq x) i)
      fun r p => Gives r.1 f p.2 ∧ ints r.2.val = p.1 := by
  unfold rotation.Rotation.expand_loop1_loop0
  refine Runs.retry _ _ _ (fun (d : draw.Draw) j => Gives d f j) _ d i g fun d j g => ?_
  unfold rotation.Rotation.expand_loop1_loop0.body entries
  refine Runs.step ?_
  step as ⟨c, hc⟩
  refine Runs.map (fill_runs m hm _ [] d _ 0#i128 j g (by simp) ⟨by simp [ints, flat], by simp [flat, sq], nofun⟩) ?_
  rintro ⟨d1, x, n⟩ ⟨ps, j'⟩ - ⟨g1, h1, h2, h3⟩
  rw [List.nil_append] at h1 h2 h3
  dsimp only at g1 h1 h2 h3 ⊢
  have bd := Short.sq_le (x := (flat ps).take m.val) fun v hv => h3 v (List.mem_of_mem_take hv)
  have nn : n.val ≤ 257 * (29 * 2 ^ 27) ^ 2 := by
    rw [h2]; refine bd.2.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num)); rw [List.length_take]; omega
  have n0 : 0 ≤ n.val := h2 ▸ bd.1
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2' : i2.val = m.val := by rw [e2, UScalar.hcast_val_eq]; exact small128 (by rw [abs_lt]; omega)
  have p3 : i2.val * scale.val = m.val * 2 ^ 28 := by rw [e2', hs]
  step as ⟨i3, e3⟩
  have p4 : i3.val * scale.val = m.val * 2 ^ 56 := by rw [e3, p3, hs]; ring
  step as ⟨i4, e4⟩
  show _ ⦃ r => ((m.val : ℤ) * 2 ^ 56 ≤ 4 * sq ((flat ps).take m.val) → _) ∧ (¬ (m.val : ℤ) * 2 ^ 56 ≤ 4 * sq ((flat ps).take m.val) → _) ⦄
  rw [← h2, ← e1, ← p4, ← e4]
  split
  · rename_i c
    exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, g1, h1⟩, fun n => (n (by scalar_tac)).elim⟩
  · rename_i c
    exact (spec_ok _).2 ⟨fun n => (c (by scalar_tac)).elim, fun _ => ⟨_, rfl, g1⟩⟩

end Refine.Glaze.Rotation
