import Refine.Pingo.Proof.Draws.Round.Four
import Refine.Pingo.Proof.Draws.Small
/-! # One turn of the line -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Rn
open Rust.Scalar Sq Dr

/-- The coefficient at place p. -/
def val {ty} (v : List (Std.Array (IScalar ty) 256#usize)) (p : ℕ) : ℤ := ((v[p / 256]!).val[p % 256]!).val
def put (o : ℕ → ℤ) (x : ℕ × Option ℤ) : ℕ → ℤ := x.2.elim o (Function.update o x.1)
theorem fold_good (B : ℕ → ℤ → Prop) (p : ℕ) (now : List (ℕ × Option ℤ)) (hB : ∀ x ∈ now, ∀ v ∈ x.2, B x.1 v) (a b : ℕ → ℤ)
    (h : (a p = b p ∧ B p (b p)) ∨ ∃ v, (p, some v) ∈ now) : now.foldl put a p = now.foldl put b p ∧ B p (now.foldl put b p) := by
  induction now generalizing a b with
  | nil => simpa using h
  | cons x l ih =>
    refine ih (fun y hy => hB y (List.mem_cons_of_mem _ hy)) _ _ ?_
    obtain ⟨q, o⟩ := x
    have hx := hB _ List.mem_cons_self
    rcases o with _ | w
    · exact h.imp id fun ⟨v, hv⟩ => ⟨v, by simpa using hv⟩
    · by_cases e : q = p
      · subst e; exact .inl ⟨by simp [put], by simpa [put] using hx w rfl⟩
      · refine h.imp (fun h => by simpa [put, Function.update_of_ne (Ne.symm e)] using h) fun ⟨v, hv⟩ => ⟨v, ?_⟩
        simpa [Ne.symm e] using hv
theorem val_set {ty} (v : List (Std.Array (IScalar ty) 256#usize)) (j i : Usize) (hj : j.val < v.length) (hi : i.val < 256) (x) (p : ℕ) :
    val (v.set j.val ((v[j.val]!).set i x)) p = Function.update (val v) (256 * j.val + i.val) x.val p := by
  unfold val
  by_cases e : p / 256 = j.val
  · rw [e, getElem!_pos (v.set _ _) _ (by simpa using hj), List.getElem_set_self, set_get _ _ _ _ hi]
    by_cases d : p % 256 = i.val
    · rw [if_pos (by omega), show p = 256 * j.val + i.val by omega, Function.update_self]
    · rw [if_neg (by omega), Function.update_of_ne (by omega), e]
  · rw [Function.update_of_ne (by omega), List.getElem!_eq_getElem?_getD (l := v.set _ _), List.getElem?_set_ne (Ne.symm e),
      ← List.getElem!_eq_getElem?_getD]
theorem vec_get {α} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, e⟩; rw [e, getElem!_pos]
theorem slice_get {α} [Inhabited α] (v : Slice α) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, e⟩; rw [e, getElem!_pos]
theorem nats_at {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = (l[i]!).val := by
  rw [getElem!_pos l i h, getElem!_pos _ _ (by simpa [nats] using h)]; simp [nats]

theorem serve_spec (hw : Words64) (n a : Usize) (out : Slice Ints) (line : alloc.vec.Vec Usize) (z kept) (r : ℕ → Option ℤ) (lo : out.length = 11)
    (hn : n.val ≤ 4) (ha : a.val + n.val ≤ line.length) (hl : line.length < 2 ^ 62) (hp : ∀ p ∈ nats line.val, p < 2816)
    (hr : ∀ l < 4, (if kept.val[l]! then some (z.val[l]!).val else none) = r l) :
    round.Rounder.impl.all_loop1_loop1 ⟨0#usize, n⟩ out line a z kept ⦃ o ln =>
      let now := (((nats line.val).drop a.val).take n.val).mapIdx fun l p => (p, r l)
      o.length = 11 ∧ nats ln.val = nats line.val ++ (now.filter (·.2.isNone)).map (·.1) ∧ val o.val = now.foldl put (val out.val) ⦄ := by
  have big := hw.max
  generalize hL : nats line.val = L at hp ⊢
  have lL : L.length = line.length := by rw [← hL]; simp [nats]
  let now (k : ℕ) := ((L.drop a.val).take k).mapIdx fun l p => (p, r l)
  unfold round.Rounder.impl.all_loop1_loop1
  refine index_loop _ (fun k (s : Slice Ints × alloc.vec.Vec Usize) => s.1.length = 11 ∧
    nats s.2.val = L ++ ((now k).filter (·.2.isNone)).map (·.1) ∧ val s.1.val = (now k).foldl put (val out.val)) _ _ _ _ (by simp)
    ⟨lo, by simpa [now] using hL, by simp [now]⟩ ?_ ?_
  · rintro i it it' ⟨o, ln⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have lf : ((now i.val).filter (·.2.isNone)).length ≤ i.val := (List.length_filter_le ..).trans (by simp [now])
    have ll : ln.val.length = L.length + ((now i.val).filter (·.2.isNone)).length := by simpa [nats] using congrArg List.length h2
    have nx : now (i.val + 1) = now i.val ++ [(L[a.val + i.val]!, r i.val)] := by
      simp only [now]
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.mapIdx_append_one, List.getElem_drop, getElem!_pos L _ (by omega)]
      rw [List.length_take, Nat.min_eq_left (by rw [List.length_drop]; omega)]
    simp only [round.Rounder.impl.all_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step with vec_get ln j (by omega) as ⟨p, ep⟩
    have vp : p.val = L[a.val + i.val]! := by
      rw [ep, ← nats_at _ _ (by omega), h2, ej, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos L _ (by omega)]
    have bp : p.val < 2816 := by rw [vp, getElem!_pos L _ (by omega)]; exact hp _ (List.getElem_mem _)
    step with get_spec kept i (by simpa using by omega) as ⟨b, eb⟩
    have hri := hr i.val (by omega)
    rw [← eb] at hri
    split
    · next c =>
      rw [if_pos c] at hri
      step with get_spec z i (by simpa using by omega) as ⟨v, ev⟩
      step as ⟨q, eq⟩
      step as ⟨m, em⟩
      step as ⟨x, back, ex, eb⟩
      step with upd_spec x m v (by simpa using by omega) as ⟨x1, e1⟩
      refine ⟨_, rfl, by simpa [eb] using h1, by rw [nx, List.filter_append, ← hri]; simpa using h2, ?_⟩
      rw [nx, List.foldl_append, ← h3, ← hri, ← vp, ← ev]
      funext t
      have := val_set o.val q m (by scalar_tac) (by omega) v t
      rw [show 256 * q.val + m.val = p.val by omega, getElem!_pos o.val _ (by scalar_tac)] at this
      simp only [eb, e1, ex, Slice.set_val_eq]
      exact this
    · next c =>
      rw [if_neg c] at hri
      step as ⟨l1, e1⟩
      refine ⟨_, rfl, h1, ?_, by rw [nx, List.foldl_append, ← hri]; exact h3⟩
      rw [nx, List.filter_append, ← hri, ← vp, e1]
      simp only [nats, List.map_append] at h2 ⊢
      rw [h2]; simp
  · rintro it it' ⟨o, ln⟩ e h
    simp only [round.Rounder.impl.all_loop1_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem read_spec (hw : Words64) (n a t : Usize) (c : Slice (Std.Array I128 256#usize)) (block) (line : alloc.vec.Vec Usize) (lc : c.length = 11)
    (hn : n.val ≤ 4) (ht : t.val < 5) (ha : a.val + n.val ≤ line.length) (hp : ∀ p ∈ nats line.val, p < 2816) :
    round.Rounder.impl.all_loop1_loop0 ⟨0#usize, n⟩ c block line a (Array.repeat 4#usize 0#i128) (Array.repeat 4#usize 0#u128) t ⦃ x k =>
      ∀ l < 4, (x.val[l]!).val = (if l < n.val then val c.val (nats line.val)[a.val + l]! else 0) ∧ (k.val[l]!).val = if l < n.val then
        ((block.val.val[15 + t.val / 4]!).val[l]!).val / 2 ^ (16 * (t.val % 4)) % 2 ^ 16 * 2 ^ 64 + ((block.val.val[3 * t.val + 2]!).val[l]!).val
        else 0 ⦄ := by
  have big := hw.max
  have := line.property
  unfold round.Rounder.impl.all_loop1_loop0
  refine index_loop _ (fun m (s : Std.Array I128 4#usize × Std.Array U128 4#usize) => ∀ l < 4,
    (s.1.val[l]!).val = (if l < m then val c.val (nats line.val)[a.val + l]! else 0) ∧ (s.2.val[l]!).val = if l < m then
        ((block.val.val[15 + t.val / 4]!).val[l]!).val / 2 ^ (16 * (t.val % 4)) % 2 ^ 16 * 2 ^ 64 + ((block.val.val[3 * t.val + 2]!).val[l]!).val
        else 0) _ _ _ _ (by simp) (fun l hl => by rw [rep_get _ _ hl, rep_get _ _ hl]; simp) ?_ ?_
  · rintro i it it' ⟨x, k⟩ hi e h
    have hi4 : i.val < 4 := by omega
    simp only [round.Rounder.impl.all_loop1_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨j, ej⟩
    step with vec_get line j (by scalar_tac) as ⟨p, ep⟩
    have vp : p.val = (nats line.val)[a.val + i.val]! := by rw [ep, ← nats_at _ _ (by scalar_tac), ej]
    have bp : p.val < 2816 := by
      rw [vp, getElem!_pos _ _ (by simp [nats]; scalar_tac)]; exact hp _ (List.getElem_mem _)
    step as ⟨q, eq⟩
    step as ⟨j', ej'⟩
    step with vec_get line j' (by scalar_tac) as ⟨p', ep'⟩
    rw [ej', ← ej, ← ep] at ep'
    step as ⟨m, em⟩
    step with slice_get c q (by scalar_tac) as ⟨y, ey⟩
    step with get_spec y m (by simpa using by omega) as ⟨v, ev⟩
    step with upd_spec x i v hi4 as ⟨x1, e1⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step with get_spec block.val i8 (by simpa using by omega) as ⟨a3, e3⟩
    step with get_spec a3 i hi4 as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    have b16 : (UScalar.cast .U16 i12).val < 2 ^ 16 := (UScalar.cast .U16 i12).hBounds
    have c16 : (UScalar.cast .U128 (UScalar.cast .U16 i12)).val = (UScalar.cast .U16 i12).val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
    step with shl64 (UScalar.cast .U128 (UScalar.cast .U16 i12)) (by omega) as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    step as ⟨i16, e16⟩
    step with get_spec block.val i16 (by simpa using by omega) as ⟨a5, e5⟩
    step with get_spec a5 i hi4 as ⟨i17, e17⟩
    step with upd_spec k i _ hi4 as ⟨k1, ek⟩
    refine ⟨_, rfl, fun l hl => ?_⟩
    dsimp only
    rw [e1, ek, set_get _ _ _ _ hi4, set_get _ _ _ _ hi4]
    by_cases d : l = i.val
    · subst d
      simp only [if_true, Nat.lt_succ_self]
      refine ⟨by rw [ev, ey, val, ← vp, eq, em, ep'], ?_⟩
      have c64 : (UScalar.cast .U64 (UScalar.cast .U16 i12)).val = (UScalar.cast .U16 i12).val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
      rw [join64 (UScalar.cast .U64 (UScalar.cast .U16 i12)) i17 i14 (by rw [e14, c16, c64]), c64, UScalar.cast_val_eq, e12, e17, e5, e9, e3,
        e16, e15, e8, e7, e11, e10, Nat.shiftRight_eq_div_pow]
      rfl
    · obtain ⟨g1, g2⟩ := h l hl
      simp only [d, Ne.symm d, if_false, g1, g2, show l < i.val + 1 ↔ l < i.val by omega, and_self]
  · rintro it it' ⟨x, k⟩ e h
    simp only [round.Rounder.impl.all_loop1_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
end Rn

end Refine.Pingo
