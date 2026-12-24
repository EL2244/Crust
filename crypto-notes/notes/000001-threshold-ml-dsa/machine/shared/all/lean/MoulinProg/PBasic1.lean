import MoulinProg.PDims
import MoulinProg.LFactsA
/-! The packed batch: words, packed values and ranks. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {p : Nat} [FermatPrime p]
theorem le_splice_z {s b : Vec} {o n : Nat} (hb : b.size = n) (h : o + n ≤ s.size) : Num.le (splice s o b).toList o n = Num.le b.toList 0 n :=
  le_same fun k hk => by rw [getD_toList, getD_toList, rd_splice_add (by omega) (by omega), Nat.zero_add]
theorem but_splice_z {s b : Vec} {o n : Nat} (h : Bnd s 256) (hb : Bnd b 256) (e : b.size = n) : But (Ico o (o + n)) s (splice s o b) :=
  ⟨size_splice, h.splice hb, fun k hk => rd_splice_out (by unfold Ico at hk; omega)⟩
theorem ld3_z (s : Vec) (hs : s.size = 3) (hb : Bnd s 256) : j_ld3.Does O [] [s] fun r _ => r = Num.le s.toList 0 3 ∧ r < 2 ^ 24 := by
  vc_start; vc
  have := hb 0; have := hb 1; have := hb 2
  have e : Num.le s.toList 0 3 = rd s 0 + rd s 1 * 256 + rd s 2 * 65536 := by simp [Num.le, rd_eq]
  omega
theorem has_le_z {s : Vec} {o k m : Nat} {x : Bytes} (h : Has s o x) (hk : k + m ≤ x.length) : Num.le s.toList (o + k) m = Num.le x k m :=
  le_same fun t ht => by rw [getD_toList, Nat.add_assoc, h.get (by omega)]
theorem _root_.Threshold.JCode.j_pw.spec (s : Vec) (o n : Nat) (bs : Bnd s 256) (h : o + 8 * n + 8 ≤ s.size) (hs : s.size < 2 ^ 40) :
    j_pw.Does O [o, n] [s] fun r _ => r = Num.le s.toList (o + 8 * n) 8 ∧ r < 2 ^ 64 := by
  vc_start; vc
  rw [le_slice_zero (Nat.le_refl _)] at h_load64; omega
theorem _root_.Threshold.JCode.j_pput.spec (s : Vec) (o n x : Nat) (bs : Bnd s 256) (h : o + 8 * n + 8 ≤ s.size) (hs : s.size < 2 ^ 40) (hx : x < 2 ^ 64) :
    j_pput.Does O [o, n, x] [s] fun _ out => But (Ico (o + 8 * n) (o + 8 * n + 8)) s (out 0) ∧ Num.le (out 0).toList (o + 8 * n) 8 = x := by
  vc_start; vc
  exact ⟨but_splice_z bs h_j_st8.2.1 h_j_st8.1, (le_splice_z h_j_st8.1 (by omega)).trans h_j_st8.2.2⟩
theorem _root_.Threshold.JCode.j_pld.spec (s : Vec) (o ws : Nat) (bs : Bnd s 256) (hw : ws = 4 ∨ ws = 8) (h : o + ws ≤ s.size) (hs : s.size < 2 ^ 40) :
    j_pld.Does O [o, ws] [s] fun r _ => r = Num.le s.toList o ws ∧ r < 2 ^ 64 := by
  vc_start; vc; vc_split
  · vc; rw [le_slice_zero (Nat.le_refl _)] at h_load32; subst hc; omega
  · have e : ws = 8 := by omega
    subst e; vc; rw [le_slice_zero (Nat.le_refl _)] at h_load64; omega
theorem _root_.Threshold.JCode.j_pst.spec (s : Vec) (o x ws : Nat) (bs : Bnd s 256) (hw : ws = 4 ∧ x < 2 ^ 32 ∨ ws = 8 ∧ x < 2 ^ 64) (h : o + ws ≤ s.size)
    (hs : s.size < 2 ^ 40) : j_pst.Does O [o, x, ws] [s] fun _ out => But (Ico o (o + ws)) s (out 0) ∧ Num.le (out 0).toList o ws = x := by
  vc_start; vc_split
  · subst hc; vc
    have e : Num.le (le 4 x ++ []) 0 4 = x % 256 ^ 4 := num_le_le x [] (Nat.le_refl _)
    have z := size_of_toList h_store32
    rw [show tab 4 (fun i => x / 256 ^ i % 256) = le 4 x from rfl] at h_store32 z
    rw [length_le] at z
    refine ⟨but_splice_z bs (Pf.bnd_of_bytes h_store32 (le_bytes _ _)) z, (le_splice_z z (by omega)).trans ?_⟩
    rw [h_store32, ← List.append_nil (le 4 x), e]; omega
  · have e : ws = 8 := by omega
    subst e; vc
    exact ⟨but_splice_z bs h_j_st8.2.1 h_j_st8.1, (le_splice_z h_j_st8.1 (by omega)).trans h_j_st8.2.2⟩
theorem pget_spec (hp : Md p) {s : Vec} {o k : Nat} {l : List (Zp p)} (h : Has s o (encZ l)) (hk : k < l.length) (bs : Bnd s 256) (hs : s.size < 2 ^ 40) :
    j_pget.Does O [o, k, p] [s] fun r _ => r = (l.getD k 0).val := by
  have gv : ∀ i, (l.map (·.val)).getD i 0 = (l.getD i 0).val := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> rfl
  have ln := length_encZ l
  have h1 := h.1
  have hl : p < 2 ^ 34 := by rcases hp with rfl | rfl <;> decide
  vc_start; vc_step; vc_split
  · subst hc
    rw [lenZ, if_pos rfl] at ln
    vc_call (ld3_z O _ (size_slice (by omega)) bs.slice)
    vc
    have := val_lt (l.getD k 0)
    have e := h_j_ld3.1
    rw [le_slice_zero (Nat.le_refl _), has_le_z h (by omega), encZ, readQ _ _ (by simp; omega), gv] at e
    omega
  · have hq : p ≠ 8380417 := hc
    rw [lenZ, if_neg hq, lenP] at ln
    vc_step
    vc_call (Threshold.Code.load32.spec O _ (size_slice (by omega)) bs.slice)
    have e1 := h_load32.1
    rw [le_slice_zero (Nat.le_refl _)] at e1
    have e3 : Num.le s.toList x 5 = Num.le s.toList x 4 + Num.le s.toList (x + 4) 1 * 256 ^ 4 := le_split (n := 4) (m := 1)
    have e2 : Num.le s.toList (x + 4) 1 = rd s (x + 4) := by
      show 0 + s.toList.getD (x + 4 + 0) 0 * 256 ^ 0 = _
      rw [getD_toList, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    have b4 := bs (x + 4)
    have v0 := val_lt (l.getD (2 * (k / 2)) 0); have v1 := val_lt (l.getD (2 * (k / 2) + 1) 0)
    have c : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases c with c | c
    · have r6 := readP hq (k / 2) (l.map (·.val)) 5 (by simp; omega) (by split <;> omega)
      rw [gv, gv, ← encZ, ← has_le_z h (by omega), show o + 9 * (k / 2) = x by omega, show 2 * (k / 2) = k by omega] at r6
      rw [show 2 * (k / 2) = k by omega] at v0 v1
      vc; simp only [c] at *; omega
    · have r5 := readP hq (k / 2) (l.map (·.val)) 4 (by simp; omega) (by split <;> omega)
      have r11 := readP hq (k / 2) (l.map (·.val)) 9 (by simp; omega) (by rw [if_pos (by simp; omega)])
      rw [le_split (n := 4) (m := 5), r5, gv, gv, ← encZ, ← has_le_z h (by omega), show o + (9 * (k / 2) + 4) = x by omega,
        show 2 * (k / 2) + 1 = k by omega] at r11
      rw [show 2 * (k / 2) + 1 = k by omega] at v1
      vc; simp only [c] at *; omega
section
variable {a b : Vec} {s o n k : Nat} {f : Nat → Zp p} {q : Nat → Prop}
theorem wd_get (h : Wd s a o n f) (hk : k < n) : Num.le a.toList (o + s * k) s = (f k).val := h.2 k hk
theorem wd_but (h : Wd s a o n f) (hb : But q a b) (e : ∀ x, o ≤ x → x < o + s * n → ¬ q x) : Wd s b o n f :=
  h.keep hb.size fun k h1 h2 => hb.same k (e k h1 h2)
theorem step_z {j k : Nat} (s : Nat) (h : j < k) : s * j + s ≤ s * k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
/-- A store at word k: a new value, or one more word. -/
theorem wd_put {x : Zp p} (h : Wd s a o n f) (hk : k < n) (hb : But (Ico (o + s * k) (o + s * k + s)) a b)
    (e : Num.le b.toList (o + s * k) s = x.val) : Wd s b o n fun j => if j = k then x else f j :=
  ⟨hb.size ▸ h.1, fun j hj => by
    by_cases c : j = k
    · subst c; simp only [if_true]; exact e
    · simp only [if_neg c]; rw [← h.2 j hj]
      refine le_same fun t ht => ?_
      rw [getD_toList, getD_toList]
      refine hb.same _ fun ⟨h1, h2⟩ => ?_
      rcases Nat.lt_or_gt_of_ne c with d | d <;> have := step_z s d <;> omega⟩
theorem wd_push (h : Wd s a o n f) (hb : But (Ico (o + s * n) (o + s * n + s)) a b) (hs : o + s * n + s ≤ a.size)
    (e : Num.le b.toList (o + s * n) s = (f n).val) : Wd s b o (n + 1) f :=
  ⟨by rw [hb.size, Nat.mul_succ]; omega, fun j hj => by
    by_cases c : j = n
    · subst c; exact e
    · rw [← h.2 j (by omega)]
      refine le_same fun t ht => ?_
      rw [getD_toList, getD_toList]
      refine hb.same _ fun ⟨h1, h2⟩ => ?_
      have := step_z s (show j < n by omega); omega⟩
theorem wd_mono (h : Wd s a o n f) (hk : k ≤ n) : Wd s a o k f :=
  ⟨Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) h.1, fun j hj => h.2 j (by omega)⟩
theorem but_trans {c : Vec} {q' q'' : Nat → Prop} (h : But q a b) (h' : But q' b c) (e : ∀ x, q x ∨ q' x → q'' x) : But q'' a c :=
  ⟨h'.size.trans h.size, h'.bnd, fun x hx => (h'.same x fun c => hx (e x (.inr c))).trans (h.same x fun c => hx (e x (.inl c)))⟩
theorem but_mono {q' : Nat → Prop} (h : But q a b) (e : ∀ x, q x → q' x) : But q' a b := ⟨h.size, h.bnd, fun x hx => h.same x fun c => hx (e x c)⟩
theorem but_refl (h : Bnd a 256) : But q a a := ⟨rfl, h, fun _ _ => rfl⟩
theorem but_splice (h : Bnd a 256) (hb : Bnd b 256) (hs : o + b.size ≤ a.size) : But (Ico o (o + b.size)) a (splice a o b) := but_splice_z h hb rfl
theorem but_keeps {lo hi : Nat} (h : Keeps a b lo hi) (hb : Bnd b 256) : But (Ico lo hi) a b := ⟨h.1, hb, fun x hx => h.2 x (by unfold Ico at hx; omega)⟩
theorem has_but {x : Bytes} (h : Has a o x) (hb : But q a b) (e : ∀ y, o ≤ y → y < o + x.length → ¬ q y) : Has b o x :=
  h.keep hb.size fun k h1 h2 => hb.same k (e k h1 h2)
end
theorem rank_val {n j t : Nat} (hj : j < n) (ht : t < n) : rank n j t = if j < t then j + n - t else j - t := by
  unfold Index.rank; rw [Nat.mod_eq_of_lt ht]
  have := Index.mod_cases (m' := n) (a := j + (n - t)) (by omega)
  split <;> omega
theorem _root_.Threshold.JCode.j_rank.spec (n j t : Nat) (hn : n ≤ 128) (hj : j < n) (ht : t < n) : j_rank.Does O [n, j, t] [] fun r _ => r = rank n j t ∧ r < n := by
  rw [rank_val hj ht]
  vc_start; vc <;> split <;> omega
theorem rank_mod (n j d : Nat) : rank n j (d % n) = rank n j d := by unfold Index.rank; rw [Nat.mod_mod]
theorem _root_.Threshold.JCode.j_pcor.spec (n op me j t : Nat) (hn : n ≤ 128) (hj : j < n) (ht : t < n) (ho : op ≤ n) :
    j_pcor.Does O [n, op, me, j, t] [] fun r _ => r = bit (j ∈ Index.corrected n op t me) := by
  have e := rank_val hj ht
  rw [bit_congr (Index.mem_corrected t me j ho)]
  vc_start; vc
  iterate 3 all_goals first | (vc_split <;> vc) | skip
  all_goals refine eq_bit (fun _ => ?_) fun _ => ?_ <;> split at e <;> omega
theorem succ_mod_z {n : Nat} (hn : 0 < n) (d : Nat) : (d + 1) % n = if d % n + 1 = n then 0 else d % n + 1 := by
  have := Nat.mod_lt d hn; have e := Nat.div_add_mod d n
  split
  · rw [show d + 1 = n * (d / n + 1) by rw [Nat.mul_succ]; omega, Nat.mul_mod_right]
  · rw [show d + 1 = n * (d / n) + (d % n + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
theorem count_succ_z (g : Nat → Bool) (k : Nat) :
    ((List.range (k + 1)).filter g).length = ((List.range k).filter g).length + if g k then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append]; cases h : g k <;> simp [h]
theorem count_block_z (g : Nat → Bool) (a : Nat) (β : Bool) : ∀ k, (∀ v, a ≤ v → v < a + k → g v = β) →
    ((List.range (a + k)).filter g).length = ((List.range a).filter g).length + if β then k else 0
  | 0, _ => by simp
  | k + 1, h => by
    rw [← Nat.add_assoc, count_succ_z, count_block_z g a β k fun v h1 h2 => h v h1 (by omega), h (a + k) (by omega) (by omega)]
    cases β <;> simp; omega
theorem count_le_z (g : Nat → Bool) (k : Nat) : ((List.range k).filter g).length ≤ k :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)
theorem count_rank_z {n f me : Nat} (hf : f ≤ n) (hm : me < n) (r : Nat) : ∀ q, ((List.range (n * q + r)).filter fun v => f ≤ rank n me v).length =
    q * (n - f) + ((List.range r).filter fun v => f ≤ rank n me v).length
  | 0 => by simp
  | q + 1 => by
    have a : ∀ k, k ≤ n → ((List.range k).filter fun v => f ≤ rank n me v).length = min k (me + 1 - f) + (min k (me + n - f + 1) - (me + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [count_succ_z, ih (by omega), rank_val hm (by omega)]
        simp only [decide_eq_true_eq]
        split <;> split <;> omega
    rw [show n * (q + 1) + r = n + (n * q + r) by rw [Nat.mul_succ]; omega, List.range_add, List.filter_append, List.length_append,
      List.filter_map, List.length_map, a n (Nat.le_refl _), Nat.succ_mul]
    have : ((fun v => decide (f ≤ rank n me v)) ∘ fun x => n + x) = fun v => decide (f ≤ rank n me v) := by
      funext v; simp only [Function.comp, Index.rank, Nat.add_mod_left]; rfl
    rw [this, count_rank_z hf hm r q]; omega
theorem _root_.Threshold.JCode.j_pnsum.spec (n dg me wd nd cnt : Nat) (hn : n ≤ 128) (hw : 0 < wd) (hw' : wd ≤ 128) (hd : dg < n) (h : nd = Index.cdiv cnt wd)
    (hc : cnt < 2 ^ 30) : j_pnsum.Does O [n, dg, me, wd, nd, cnt] [] fun r _ =>
      r = ((List.range cnt).filter fun v => me < n ∧ rank n me (v / wd) < n - dg - 1).length ∧ r ≤ cnt := by
  have m1 := Index.mul_cdiv_le cnt wd
  have m2 := Index.le_mul_cdiv cnt hw
  rw [← h] at m1 m2
  vc_start; vc; vc_split
  · vc_for t = d % n ∧ c = ((List.range (min cnt (wd * d))).filter fun v => me < n ∧ rank n me (v / wd) < n - dg - 1).length
    · simp
    · have s1 := step_z wd hi_d
      have s2 := Nat.mod_lt d (show 0 < n by omega)
      have s3 := count_le_z (fun v => me < n ∧ rank n me (v / wd) < n - dg - 1) (min cnt (wd * d))
      have s4 := count_block_z (fun v => me < n ∧ rank n me (v / wd) < n - dg - 1) (wd * d) (rank n me d < n - dg - 1)
        (min cnt (wd * (d + 1)) - wd * d) fun v h1 h2 => by
          have : v / wd = d := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h1) (by rw [Nat.mul_comm, Nat.mul_succ] at *; omega)
          simp [this, hc]
      rw [show wd * d + (min cnt (wd * (d + 1)) - wd * d) = min cnt (wd * (d + 1)) by rw [Nat.mul_succ]; omega] at s4
      obtain ⟨i1, i2⟩ := inv
      rw [show min cnt (wd * d) = wd * d by omega] at i2 s3
      have s5 := rank_mod n me d
      have s6 := succ_mod_z (show 0 < n by omega) d
      rw [Nat.mul_succ] at s4
      vc; vc_split
      · vc
        rw [Nat.mul_succ, s4, if_pos (by rw [decide_eq_true_eq, ← s5, ← i1]; omega), s6, ← i1]
        refine ⟨ht, ?_⟩
        split at hc <;> omega
      · vc
        rw [Nat.mul_succ, s4, if_neg (by rw [decide_eq_true_eq, ← s5, ← i1]; omega), s6, ← i1]
        exact ⟨ht, by omega⟩
    · vc
      rw [show min cnt (wd * nd) = cnt by omega] at inv
      exact ⟨inv.2, inv.2 ▸ count_le_z _ _⟩
  · vc
    rw [List.filter_eq_nil_iff.2 fun v _ => by simp; omega]; simp
theorem _root_.Threshold.JCode.j_pnret.spec (n f me cnt : Nat) (hn : n ≤ 128) (hf : f ≤ n) (hm : me < n) (hc : cnt < 2 ^ 30) :
    j_pnret.Does O [n, f, me, cnt] [] fun r _ => r = ((List.range cnt).filter fun v => f ≤ rank n me v).length ∧ r ≤ cnt := by
  have e := count_rank_z hf hm (cnt % n) (cnt / n)
  rw [Nat.div_add_mod] at e
  have l := count_le_z (fun v => f ≤ rank n me v) cnt
  have m := Nat.mod_lt cnt (show 0 < n by omega)
  vc_start; vc
  vc_for c = cnt / n * (n - f) + ((List.range t).filter fun v => f ≤ rank n me v).length
  · simp; omega
  · have s := count_le_z (fun v => f ≤ rank n me v) t
    vc; vc_split
    · vc; rw [count_succ_z, if_pos (by rw [decide_eq_true_eq]; omega)]; omega
    · vc; rw [count_succ_z, if_neg (by rw [decide_eq_true_eq]; omega)]; omega
  · vc; omega
end Threshold.JPf.Pk
