import Refine.Freshet.Statement.Stored
import Refine.Freshet.Proof.Holding
import Refine.Nilas.Proof.Bodies
/-! # stored.rs -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust freshet Spec Classical
open Refine.Nilas (label first)
open Refine.RangeKeys (Wide Gives sto zref znew zmut vext branch_ok branch_err residual_err)
open prepare.party (Finished)
variable {O : Oracles}

theorem storeCheck_length (x : Bytes) : (storeCheck O x).length = 32 := by simp [storeCheck, bytesG, first]
theorem loadAs_ok {T me x h} (e : loadAs T me x = .ok h) : load T x = .ok h ∧ h.me = me := by
  unfold loadAs at e
  cases c : load T x with
  | error k => rw [c] at e; cases e
  | ok z =>
    rw [c] at e
    have e : (if z.me = me then Except.ok z else .error freshet.Abort.Members) = .ok h := e
    split_ifs at e with q
    cases e; exact ⟨rfl, q⟩
theorem loadAs_of {T me x h} (e : load T x = .ok h) : loadAs T me x = if h.me = me then .ok h else .error .Members := by
  rw [loadAs, e]; rfl
theorem loadAs_error {T me x k} (e : load T x = .error k) : loadAs T me x = .error k := by
  rw [loadAs, e]; rfl
theorem guarded (O) : Guarded O := fun T me x => by
  have at32 (y c : Bytes) (h : c.length = 32) :
      loadStored O T me (y ++ c) = if c = storeCheck O y then loadAs T me y else .error .Malformed := by
    have e : (y ++ c).length - 32 = y.length := by simp [h]
    rw [loadStored, e, List.drop_left, List.take_left]
    by_cases q : c = storeCheck O y
    · rw [if_neg (not_or.2 ⟨by simp [h], not_not.2 q⟩), if_pos q]
    · rw [if_pos (.inr q), if_neg q]
  refine ⟨(at32 _ _ (storeCheck_length x)).trans (if_pos rfl), fun h => ?_, fun c h q => (at32 _ _ h).trans (if_neg q), fun y h e => ?_,
    fun h e => ?_⟩
  · unfold loadStored
    split_ifs with q
    · rfl
    · exact loadAs_error (if_pos (.inl (by rw [List.length_take]; have := (not_or.1 q).1; omega)))
  · rw [at32 _ _ (storeCheck_length x)] at e
    split_ifs at e with q
    refine ⟨?_, .inr q.symm⟩
    replace e := (loadAs_ok e).1
    unfold load at e
    split_ifs at e
    cases e; rfl
  · unfold loadStored at e
    split_ifs at e with q
    obtain ⟨l, m⟩ := loadAs_ok e
    refine ⟨m, ?_, fun other ne => by rw [loadStored, if_neg q, loadAs_of l, if_neg (m ▸ ne.symm)]⟩
    unfold load at l
    split_ifs at l with c d
    cases l
    have n : (x.take (x.length - 32)).length = T.recordAt T.terms.views := not_not.1 (not_or.1 c).1
    have p : 0 < x.length - 32 := by rw [List.length_take, Table.recordAt] at n; omega
    rw [← m]
    show _ = ((x.take (x.length - 32))[0]!).val
    rw [getElem!_pos x 0 (by omega), getElem!_pos (x.take _) 0 (by rw [List.length_take]; omega), List.getElem_take]

section
variable [X : Ext]
theorem store_check_ok (h : Hashes32) (x : Slice U8) : stored.check x ⦃ v => v.val.length = 32 ⦄ := by
  unfold stored.check stored.CHECK
  simp only [lift, bind_tc_ok]
  exact h _ _ (by decide)
theorem store_check_spec (hX : Runs X O) (x : Slice U8) : stored.check x ⦃ v => bytes v.val = storeCheck O (bytes x.val) ⦄ := by
  unfold stored.check stored.CHECK
  simp only [lift, bind_tc_ok]
  exact spec_mono (g_bytes hX _ _ _ (lab := "freshet/stored") (by decide) rfl rfl) fun _ h => h.2
theorem store_whole_spec (b s : Slice U8) (n : Usize) (v) (hn : n.val + 32 = b.val.length) (hs : s.val = b.val.take n.val)
    (hv : stored.check s = ok v) (lv : v.val.length = 32) : stored.whole b n ⦃ r => (r ↔ b.val.drop n.val = v.val) ⦄ := by
  unfold stored.whole stored.whole_loop stored.CHECK
  refine spec_bind (sto b n (by omega)) fun s' e => ?_
  rw [show s' = s from Slice.ext _ _ (e.1.trans hs.symm), hv, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (w : U8) => w.val = 0 ↔ ∀ j < k, v.val[j]! = b.val[n.val + j]!)
    (fun w : U8 => w.val = 0 ↔ ∀ j < 32, v.val[j]! = b.val[n.val + j]!) _ _ _ (by simp) (by simp) ?_ ?_) fun w hw => ?_
  · intro k it it' w hk e h
    have hk' : k.val < 32 := hk
    simp only [stored.whole_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨z, hz⟩
    step as ⟨y, hy⟩
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have ex : x = v.val[k.val]! := by rw [hx]; try rw [getElem!_pos _ k.val (by omega)]
    have ey : y = b.val[n.val + k.val]! := by rw [hy, ← hz]; try rw [getElem!_pos _ z.val (by omega)]
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, ← ex, ← ey]
    exact and_congr_right fun _ => ⟨UScalar.eq_of_val_eq, congrArg _⟩
  · intro it it' w e h
    simp only [stored.whole_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (wipe_bytes v) fun _ _ => (spec_ok _).2 ?_
  rw [decide_eq_true_eq, show w = 0#u8 ↔ w.val = 0 from ⟨congrArg _, fun q => UScalar.eq_of_val_eq q⟩, hw]
  refine ⟨fun h => List.ext_getElem (by simp; omega) fun j h1 h2 => ?_, fun h j hj => by rw [← h]; simp⟩
  have := h j (lv ▸ h2)
  rw [getElem!_pos _ j h2, getElem!_pos _ _ (by omega)] at this
  simp [this]
/-- Load tests the end against the check on the body s, and then is the inner load with the comparison of the number. -/
theorem store_load_eq (T me) (b s : Slice U8) (v) (hb : 32 ≤ b.val.length) (hs : s.val = b.val.take (b.val.length - 32)) (hv : stored.check s = ok v)
    (lv : v.val.length = 32) : stored.load T me b = if b.val.drop (b.val.length - 32) = v.val then
      holding.Holding.load T ⟨⟨s⟩⟩ >>= fun r => ok (forParty me r) else ok (.Err .Malformed) := by
  unfold stored.load stored.CHECK
  dsimp only
  rw [if_neg (by scalar_tac)]
  obtain ⟨n, en, hn⟩ := spec_imp_exists (show b.len - 32#usize ⦃ n => n.val = b.val.length - 32 ⦄ by step*)
  obtain ⟨r, er, hr⟩ := spec_imp_exists (store_whole_spec b s n v (by omega) (hn ▸ hs) hv lv)
  obtain ⟨s', es, e, -⟩ := spec_imp_exists (sto b n (by omega))
  obtain ⟨w, ew, hw⟩ := spec_imp_exists (to_vec_spec s')
  obtain rfl : w = ⟨s⟩ := alloc.vec.Vec.ext _ _ (hw.trans (e.trans (hn ▸ hs.symm)))
  simp only [en, er, es, ew, znew, bind_tc_ok, ← hn]
  by_cases q : b.val.drop n.val = v.val
  · rw [if_pos (hr.2 q), if_pos q]
    refine congrArg _ (funext ?_)
    rintro (h | e)
    · simp only [branch_ok, bind_tc_ok, holding.Holding.impl.me, forParty]
      split <;> rfl
    · simp only [branch_err, bind_tc_ok, residual_err, forParty]
  · rw [if_neg (mt hr.1 q), if_neg q]
theorem store_load_short (T me) (b : Slice U8) (hb : b.val.length < 32) : stored.load T me b = ok (.Err .Malformed) := by
  unfold stored.load stored.CHECK
  dsimp only
  rw [if_pos (by scalar_tac)]
theorem store_seal_spec (hw : Wide) (y : Finished) (v) (hy : Short y.holding.val.val) (hv : stored.check y.holding.val.deref = ok v)
    (lv : v.val.length = 32) : stored.«seal» y ⦃ r => r.val.val = y.holding.val.val ++ v.val ⦄ := by
  unfold Wide at hw; unfold Short at hy
  unfold stored.«seal» stored.sealed stored.CHECK
  simp only [zref, znew, zmut, hv, bind_tc_ok]
  have ly : y.holding.val.deref.len.val = y.holding.val.val.length := by rw [← deref_val]; simp
  refine spec_bind (Usize.add_spec (x := y.holding.val.deref.len) (y := 32#usize) (by rw [ly]; simp; omega)) fun n _ => ?_
  have e0 : (alloc.vec.Vec.with_capacity U8 n).val = [] := rfl
  refine spec_bind (vext (.with_capacity U8 n) y.holding.val.deref (by rw [e0, deref_val, List.length_nil]; omega)) fun a ha => ?_
  replace ha : a.val = y.holding.val.val := bytes_injective (by rw [ha.1, e0, deref_val]; rfl)
  refine spec_bind (vext a v.deref (by rw [ha, deref_val]; omega)) fun c hc => ?_
  exact spec_bind (wipe_bytes v) fun _ _ => (spec_ok _).2 (bytes_injective (by rw [bytes_append, ← ha, ← deref_val v]; exact hc.1))
end

theorem hashes32_of {X : Ext} (hX : Runs X O) : @Hashes32 X := fun l x e =>
  spec_mono (g_bytes hX l x _ e rfl rfl) fun _ h => h.1
theorem stores (O) : Stores O := fun hw hX => ⟨fun y hy => by
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (store_check_spec hX y.holding.val.deref)
  refine spec_mono (store_seal_spec hw y v hy ev (by rw [← bytes_length, hv, storeCheck_length])) fun r e => ?_
  rw [e, bytes_append, hv, deref_val, storeForm], fun T me b hT => by
  by_cases hb : b.val.length < 32
  · rw [store_load_short T me b hb]
    exact (spec_ok _).2 (if_pos (.inl (by rwa [bytes_length])))
  let s : Slice U8 := .from (b.val.take (b.val.length - 32)) (by have := b.property; simp; omega)
  have es : s.val = _ := Slice.from_val _ _
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (store_check_spec hX s)
  rw [store_load_eq T me b s v (by omega) es ev (by rw [← bytes_length, hv, storeCheck_length]), loadStored, bytes_length, ← bytes_take, ← bytes_drop,
    ← es, ← hv]
  split_ifs with q p p
  · exact absurd (congrArg bytes q) (p.resolve_left hb)
  · refine spec_bind (load_spec hT _) ?_
    rintro (h | e) g
    · refine (spec_ok _).2 ?_
      have l := loadAs_of (me := me.val) g.1
      rw [vec_mk_val] at l
      unfold forParty
      by_cases c : h.me = me
      · simp only [if_pos c]; exact ⟨l.trans (if_pos (congrArg UScalar.val c)), g.2⟩
      · simp only [if_neg c]; exact l.trans (if_neg fun q => c (UScalar.eq_of_val_eq q))
    · exact (spec_ok _).2 (loadAs_error g)
  · exact (spec_ok _).2 rfl
  · exact absurd (bytes_injective (not_not.1 (not_or.1 p).2)) q⟩
theorem reloads : Reloads := by
  refine ⟨fun _ _ => hashes32_of, fun K Q l x e => ?_, fun T me y hw h hy => ?_⟩
  · have n : l.val.length = 14 := by rw [← bytes_length, e]; rfl
    exact spec_mono (Refine.Nilas.g_body l x _ (List.ne_nil_of_length_pos (by omega)) (by omega)) fun v hv => by
      rw [← bytes_length, hv]; simp [first]
  have short : Short y.holding.val.val := hy.elim id fun ⟨hT, r, e⟩ => by
    have g := load_spec hT y.holding
    rw [e] at g
    obtain ⟨g, -⟩ := (spec_ok _).1 g
    have := (hT.records hT.sizes.2.1).2
    unfold load at g
    split_ifs at g with q
    rw [bytes_length] at q
    unfold Short; omega
  obtain ⟨v, ev, lv⟩ := spec_imp_exists (store_check_ok h y.holding.val.deref)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (store_seal_spec hw y v short ev lv)
  have l : z.val.deref.val.length - 32 = y.holding.val.val.length := by rw [deref_val, hz, List.length_append]; omega
  rw [ez, bind_tc_ok, store_load_eq T me _ y.holding.val.deref v (by rw [deref_val, hz, List.length_append]; omega)
    (by rw [l, deref_val, deref_val, hz, List.take_left]) ev lv, l, deref_val, hz, List.drop_left, if_pos rfl,
    show (⟨y.holding.val.deref⟩ : alloc.vec.Vec U8) = y.holding.val from alloc.vec.Vec.ext _ _ (deref_val _)]
theorem storedRefines : StoredRefines := ⟨fun O => ⟨stores O, guarded O⟩, reloads⟩

end Refine.Freshet
