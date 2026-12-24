import Refine.GlazeSamples.Proof.Vector.Four
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # One block of four streams of a vector -/
noncomputable section
namespace Refine.GlazeSamples.Vector.Drawn
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical
open Glaze (Flow)
open Mldsa (read)
open GlazeLasting (AtBlock Sponges.Laws)
open GlazeLasting.Many (setSlice_get setSlice_eq read_add read_length)
open MoulinUnaided.Ring (big)
open moulin_mpc.ring.int192 (I192)

theorem set_at {α} [Inhabited α] (l : List α) {i} (c) (x : α) (h : i < l.length) : (l.set i x)[c]! = if c = i then x else l[c]! := by
  by_cases q : c = i
  · simp [q, h]
  · simp [q]
theorem kept_succ (f T) : kept f (T + 1) = kept f T ++ (candidate f T).toList := by
  rw [kept, List.range_succ, List.filterMap_append]; cases h : candidate f T <;> simp [kept, h]
theorem kept_prefix (f) {T T'} (h : T ≤ T') : kept f T <+: kept f T' := by
  induction h with
  | refl => rfl
  | step _ ih => rw [kept_succ]; exact ih.trans (List.prefix_append ..)
theorem entry_kept (f) {T} (h : 256 ≤ (kept f T).length) : entry f = some ((kept f T).take 256) := by
  have ex : ∃ T, 256 ≤ (kept f T).length := ⟨T, h⟩
  obtain ⟨x, e⟩ := kept_prefix f (Nat.find_min' ex h)
  rw [entry, dif_pos ex, ← e, List.take_append_of_le_length (Nat.find_spec ex)]
theorem le_number (x : Common.Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1; exact Fin.ext (by simp [Fin.ofNat])

theorem part_read (f : Flow) (i j : ℕ) (h : j + 22 ≤ 136) : ((read f i 136).drop j).take 22 = read f (i + j) 22 := by
  rw [show 136 = j + (22 + (136 - (j + 22))) by omega, read_add, read_add, List.drop_left' (read_length ..), List.take_left' (read_length ..)]

variable [S : Sponges.Laws]
theorem block_bytes (s : glaze_lasting.lanes.Sponges 4#usize) (b : Std.Array U8 136#usize) (l : Usize) (hl : l.val < 4) {f k} (h : AtBlock s l.val f k) :
    inner.Label.vector_loop0_loop1_loop0_loop0 ⟨0#usize, 17#usize⟩ s b l ⦃ r => r.1 = s ∧ bytes r.2.val = read f (136 * k) 136 ⦄ := by
  unfold inner.Label.vector_loop0_loop1_loop0_loop0
  refine index_loop _ (fun w (x : Std.Array U8 136#usize) => (bytes x.val).take (8 * w) = read f (136 * k) (8 * w)) _ _ _ _ (by simp) (by simp [Mldsa.read]) ?_ ?_
  · intro w it it' x hw e I
    have hw : w.val < 17 := by simpa using hw
    have lx : x.val.length = 136 := x.property
    simp only [inner.Label.vector_loop0_loop1_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨u, back, e1, l1, hb⟩
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    have ev : v.val = number (read f (136 * k + 8 * w.val) 8) := by
      have := S.words h hw
      rwa [getElem!_pos s.state.val _ (by simp; omega), ← ha, getElem!_pos a.val _ (by simp; omega), ← hv] at this
    have ez : bytes z.val = read f (136 * k + 8 * w.val) 8 := by
      rw [hz, to_slice_val, u64_to_le, ev]; simpa [read_length] using le_number (read f (136 * k + 8 * w.val) 8)
    have lz : z.val.length = 8 := by rw [← bytes_length, ez, read_length]
    refine ⟨_, rfl, ?_⟩
    rw [hb, setSlice_eq _ _ _ (by omega), bytes_append, bytes_append, bytes_take, h0, I, ez, ← List.append_assoc, ← read_add, Nat.mul_succ,
      List.take_left' (read_length ..)]
  · intro it it' x e I
    simp only [inner.Label.vector_loop0_loop1_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rwa [show 8 * (17#usize).val = 136 by simp, List.take_of_length_le (by simp)] at I

/-- Lane l of the group holds what the first T l numbers of its stream give, and the places before the group are those of g₀. -/
structure Filled (rank first : ℕ) (f : ℕ → Flow) (g₀ : List I192) (T : ℕ → ℕ) (g : List I192) (done : Std.Array Usize 4#usize) (left : Usize) : Prop where
  len : g.length = 256 * rank
  count : ∀ l < 4, done.val[l]!.val = if 4 * first + l < rank then min 256 (kept (f l) (T l)).length else 256
  vals : ∀ l < 4, 4 * first + l < rank → ∀ c < 256, c < (kept (f l) (T l)).length → big g[256 * (4 * first + l) + c]! = (kept (f l) (T l))[c]!
  left : left.val + (done.val[0]!.val + done.val[1]!.val + done.val[2]!.val + done.val[3]!.val) = 1024
  rest : ∀ i < 1024 * first, g[i]! = g₀[i]!
omit S
theorem Filled.same {rank first l t f g₀ T g done left} (I : Filled rank first f g₀ (Function.update T l t) g done left) (hl : l < 4) {o : Option ℕ}
    (next : kept (f l) (t + 1) = kept (f l) t ++ o.toList) (q : o = none ∨ ¬ done.val[l]!.val < 256) :
    Filled rank first f g₀ (Function.update T l (t + 1)) g done left := by
  have c0 := I.count _ hl
  rw [Function.update_self] at c0
  refine ⟨I.len, fun m h => ?_, fun m h hm c c1 c2 => ?_, I.left, I.rest⟩ <;> by_cases c' : m = l
  · subst c'
    rw [Function.update_self, c0, next]
    rcases q with rfl | q
    · simp
    · rw [c0] at q; rw [List.length_append]; split_ifs at q ⊢ <;> omega
  · have := I.count m h; rwa [Function.update_of_ne c'] at this ⊢
  · subst c'
    rw [Function.update_self] at c2 ⊢
    have c3 : c < (kept (f m) t).length := by
      rw [next] at c2
      rcases q with rfl | q
      · simpa using c2
      · rw [c0, if_pos hm] at q; omega
    have := I.vals _ h hm c c1 (by rwa [Function.update_self])
    rw [Function.update_self] at this
    rw [this, getElem!_pos _ c c3, getElem!_pos _ c c2]; simp only [next]; rw [List.getElem_append_left c3]
  · have := I.vals m h hm c c1; rw [Function.update_of_ne c'] at this c2 ⊢; exact this c2
theorem Filled.room {rank first l f g₀ T g done left} (I : Filled rank first f g₀ T g done left) (hl : l < 4) (lt : done.val[l]!.val < 256) :
    4 * first + l < rank ∧ 1 ≤ left.val := by
  have le (m : ℕ) (h : m < 4) : done.val[m]!.val ≤ 256 := by rw [I.count m h]; split <;> omega
  have := le 0 (by omega); have := le 1 (by omega); have := le 2 (by omega); have := le 3 (by omega); have := I.left
  refine ⟨by_contra fun z => by rw [I.count l hl, if_neg z] at lt; omega, ?_⟩
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  all_goals omega
theorem Filled.put {rank first l t f g₀ T g done left} (I : Filled rank first f g₀ (Function.update T l t) g done left) (hl : l < 4) {N : ℕ}
    (next : kept (f l) (t + 1) = kept (f l) t ++ [N]) (lt : done.val[l]!.val < 256) {x : I192} (ex : big x = N) {n lf : Usize} {fl : Std.Array Usize 4#usize}
    (en : n.val = done.val[l]!.val + 1) (efl : fl.val = done.val.set l n) (elf : lf.val + 1 = left.val) :
    Filled rank first f g₀ (Function.update T l (t + 1)) (g.set (256 * (4 * first + l) + done.val[l]!.val) x) fl lf := by
  have on := (I.room hl lt).1
  have c0 := I.count _ hl
  rw [Function.update_self, if_pos on] at c0
  have := I.len; have sum := I.left
  have get m : fl.val[m]! = if m = l then n else done.val[m]! := by rw [efl, set_at _ _ _ (by simp; omega)]
  refine ⟨by simpa using I.len, fun m h => ?_, fun m h hm c c1 c2 => ?_, ?_, fun y hy => ?_⟩
  · rw [get]; split
    · next c => rw [c, Function.update_self, if_pos on, next]; simp; omega
    · next c => have := I.count m h; rwa [Function.update_of_ne c] at this ⊢
  · rw [set_at _ _ _ (by omega)]
    by_cases c' : m = l
    · subst c'
      rw [Function.update_self, next] at c2 ⊢
      split
      · rw [show c = (kept (f m) t).length by omega, ex]; simp
      · have c3 : c < (kept (f m) t).length := by simp at c2; omega
        have := I.vals _ h hm c c1 (by rwa [Function.update_self])
        rw [Function.update_self] at this
        rw [this, getElem!_pos _ c c3, getElem!_pos _ c c2, List.getElem_append_left c3]
    · have := I.vals m h hm c c1
      rw [Function.update_of_ne c'] at this c2 ⊢
      rw [if_neg (by omega), this c2]
  · simp only [get]
    obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    all_goals simp only [Nat.reduceEqDiff, ↓reduceIte]; omega
  · rw [set_at _ _ _ (by omega), if_neg (by omega), I.rest y hy]
theorem below [W : Wide.Laws] {x : I192} {y : Common.Bytes} (ly : y.length = 22) (ex : big x = number y) :
    (do let q ← wide.Q2; I192.less x q) ⦃ m => (m != 0#u64) = true ↔ number y < Q2 ⦄ := by
  have lt := number_lt y
  have q2 : Q2 < 2 ^ 176 := by norm_num [Q2, GlazeLasting.Q, Moulin.P]
  rw [ly] at lt
  refine spec_bind W.modulus fun q hq => ?_
  generalize Q2 = M at *
  generalize number y = N at *
  norm_num at lt q2
  refine spec_mono (MoulinUnaided.Ring.less_spec x q (by rw [ex, hq, abs_lt]; norm_num; constructor <;> omega)) fun m hm => ?_
  have hm := hm
  simp only [MoulinUnaided.Ring.Mask, ex, hq, Int.ofNat_lt] at hm
  simp only [bne_iff_ne, ne_eq]
  refine ⟨fun c => by_contra fun z => c (UScalar.eq_of_val_eq (by simpa using hm.2 z)), fun z y => ?_⟩
  have := hm.1 z; rw [y] at this; simp at this
theorem six [W : Wide.Laws] {rank : ℕ} {first l : Usize} (hr : rank ≤ 2 ^ 20) (hl : l.val < 4) {f g₀ k} {T : ℕ → ℕ} {g done left}
    (b : Std.Array U8 136#usize) (hb : bytes b.val = read (f l.val) (136 * k) 136) (hT : T l.val = 6 * k) (h : Filled rank first.val f g₀ T g.val done left) :
    inner.Label.vector_loop0_loop1_loop0_loop1 ⟨0#usize, 6#usize⟩ g b first done left l ⦃ y =>
      Filled rank first.val f g₀ (Function.update T l.val (6 * (k + 1))) y.1.val y.2.1 y.2.2 ⦄ := by
  have := usize_big
  have nB : wide.BYTES.val = 22 := by simp [wide.BYTES]
  have nD : params.DEGREE.val = 256 := by simp [params.DEGREE]
  have nL : glaze_lasting.lanes.LANES.val = 4 := by unfold glaze_lasting.lanes.LANES; rfl
  have lb : b.val.length = 136 := b.property
  unfold inner.Label.vector_loop0_loop1_loop0_loop1
  refine index_loop _ (fun j (s : alloc.vec.Vec I192 × Std.Array Usize 4#usize × Usize) => Filled rank first.val f g₀ (Function.update T l.val (6 * k + j)) s.1.val s.2.1 s.2.2)
    _ _ _ _ (by simp) (by simpa [← hT] using h) ?_ ?_
  · intro j it it' ⟨g, done, left⟩ hj e I
    have hj : j.val < 6 := by simpa using hj
    dsimp only at I
    simp only [inner.Label.vector_loop0_loop1_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨i, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [nB] at h0 h2
    step as ⟨s, es, ls⟩
    step with W.number s (by omega) as ⟨x, hx⟩
    obtain ⟨y, ly, ex, next⟩ : ∃ y : Common.Bytes, y.length = 22 ∧ big x = number y ∧
        kept (f l.val) (6 * k + j.val + 1) = kept (f l.val) (6 * k + j.val) ++ (if number y < Q2 then some (number y) else none).toList := by
      refine ⟨read (f l.val) (136 * ((6 * k + j.val) / 6) + 22 * ((6 * k + j.val) % 6)) 22, read_length .., ?_, by rw [kept_succ, candidate]⟩
      rw [hx, es, show (6 * k + j.val) / 6 = k by omega, show (6 * k + j.val) % 6 = j.val by omega, List.slice, bytes_take, bytes_drop, to_slice_val, hb,
        List.take_take, show min 22 (i2.val - i.val) = 22 by omega, h0, part_read _ _ _ (by omega)]
    step as ⟨a, ha⟩
    have fa : done.val[l.val]! = a := by rw [getElem!_pos done.val _ (by simp; omega), ← ha]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, I.same hl next (.inr (by rw [fa]; scalar_tac))⟩
    next lt =>
    have lt : a.val < 256 := by scalar_tac
    rw [← bind_assoc]
    refine spec_bind (below ly ex) fun m hm => ?_
    split
    swap
    · next c => exact (spec_ok _).2 ⟨_, rfl, I.same hl next (.inl (if_neg fun z => c (hm.2 z)))⟩
    next c =>
    rw [if_pos (hm.1 c)] at next
    obtain ⟨on, pos⟩ := I.room hl (fa ▸ lt)
    have := I.len
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨a', ha'⟩
    rw [← ha] at ha'; subst ha'
    step as ⟨i10, h10⟩
    have at' : i10.val = 256 * (4 * first.val + l.val) + a'.val := by rw [h10, h8, h7, h6, nD, nL]
    step as ⟨_, back, _, hback⟩
    step as ⟨a'', ha''⟩
    rw [← ha] at ha''; subst ha''
    step as ⟨n, en⟩
    step as ⟨lf, hlf⟩
    step as ⟨fl, efl⟩
    subst hback
    refine ⟨_, rfl, ?_⟩
    have := I.put hl next (fa ▸ lt) ex (n := n) (lf := lf) (fl := fl) (fa ▸ en) (by rw [efl, Array.set_val_eq]) (by omega)
    rw [fa, ← at'] at this
    simpa only [alloc.vec.Vec.set_val_eq, Nat.add_assoc] using this
  · intro it it' ⟨g, done, left⟩ e I
    simp only [inner.Label.vector_loop0_loop1_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Nat.mul_succ] using I⟩

include S in
theorem lanes [Wide.Laws] {rank : ℕ} {first : Usize} (hr : rank ≤ 2 ^ 20) {f g₀ k g done left} (s : glaze_lasting.lanes.Sponges 4#usize)
    (b : Std.Array U8 136#usize) (hs : ∀ l < 4, AtBlock s l (f l) k) (h : Filled rank first.val f g₀ (fun _ => 6 * k) g.val done left) :
    inner.Label.vector_loop0_loop1_loop0 ⟨0#usize, glaze_lasting.lanes.LANES⟩ g s b first done left ⦃ y =>
      y.2.1 = s ∧ Filled rank first.val f g₀ (fun _ => 6 * (k + 1)) y.1.val y.2.2.2.1 y.2.2.2.2 ⦄ := by
  have nL : glaze_lasting.lanes.LANES.val = 4 := by unfold glaze_lasting.lanes.LANES; rfl
  unfold inner.Label.vector_loop0_loop1_loop0
  refine index_loop _ (fun l (y : alloc.vec.Vec I192 × glaze_lasting.lanes.Sponges 4#usize × Std.Array U8 136#usize × Std.Array Usize 4#usize × Usize) =>
    y.2.1 = s ∧ Filled rank first.val f g₀ (fun m => if m < l then 6 * (k + 1) else 6 * k) y.1.val y.2.2.2.1 y.2.2.2.2) _ _ _ _ (by simp) ⟨rfl, by simpa using h⟩ ?_ ?_
  · intro l it it' ⟨g, s', b, done, left⟩ hl e ⟨es, I⟩
    dsimp only at es I; subst es
    rw [nL] at hl
    simp only [inner.Label.vector_loop0_loop1_loop0.body, e, bind_tc_ok]
    step with block_bytes s' b l hl (hs _ hl) as ⟨s1, b1, e1, e2⟩
    step with six hr hl b1 e2 (by simp) I as ⟨g', d', l', I'⟩
    refine ⟨_, rfl, e1, ?_⟩
    convert I' using 1
    funext m
    by_cases c : m = l.val
    · rw [c, Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' ⟨g, s', b, done, left⟩ e ⟨es, I⟩
    simp only [inner.Label.vector_loop0_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, es, I.len, fun l h => ?_, fun l h => ?_, I.left, I.rest⟩
    · have := I.count l h; rwa [if_pos (show l < glaze_lasting.lanes.LANES.val by omega)] at this
    · have := I.vals l h; rwa [if_pos (show l < glaze_lasting.lanes.LANES.val by omega)] at this

end Refine.GlazeSamples.Vector.Drawn
