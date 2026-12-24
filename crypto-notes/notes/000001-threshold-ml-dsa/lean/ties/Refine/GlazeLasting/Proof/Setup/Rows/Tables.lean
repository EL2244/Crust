import Refine.GlazeLasting.Statement.SetupCalls
import Refine.GlazeLasting.Proof.Use.Trees
import Refine.GlazeLasting.Proof.Trees.Level
import Refine.MoulinUnaided.Proof.Mac
import Refine.GlazeProof.Proof.Runs
/-! # Tables by columns: the lasting rows, the own rows and the commitment -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64 strs)
open Refine.MoulinUnaided (secret_push secret_extend Stores RowsOf)
open MoulinUnaided.Ring (big)
open Trees (slot_lt sec_deref sec_mut sec_new arr_at sl_at sl_mut vec_at vec_mut IsProver IsVerifier get_set)
open GlazeJoined (cut)

theorem big32 : 2 ^ 32 - 1 ≤ Usize.max := usize_big
theorem lanes12 : params.TIE_LANES.val = 12 := by simp [params.TIE_LANES]
theorem places_spec {s a} (hs : ShapeIs s a) : setup.shape.Shape.places s ⦃ r => r.val = 686 ⦄ := by unfold setup.shape.Shape.places; rw [hs.1]; step*
theorem transfers_spec {s a} (hs : ShapeIs s a) : setup.shape.Shape.transfers s ⦃ r => r.val = 341 ⦄ := by
  unfold setup.shape.Shape.transfers
  have := columns_val
  step as ⟨d, hd⟩
  have : d.val = 11 := by rw [hd, hs.1, late_eq]; rfl
  step*
/-- The first k columns of the table T of n rows. -/
def Columns (v : List zq.Zq) (n k : ℕ) (T : List Cols) : Prop := v.length = k * n ∧ ∀ c : Fin 31, c.val < k → ∀ r < n, IsZ v[c.val * n + r]! (T[r]! c)
theorem Columns.nil (n T) : Columns [] n 0 T := ⟨by simp, by simp⟩
theorem Columns.push {v w n k T} (h : Columns v n k T) (hk : k < 31) (lw : w.length = n) (hw : ∀ r < n, IsZ w[r]! (T[r]! ⟨k, hk⟩)) : Columns (v ++ w) n (k + 1) T := by
  refine ⟨by rw [List.length_append, h.1, lw, Nat.succ_mul], fun c hc r hr => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hc with lt | e
  · have := slot_lt (n := n) (i := r + 1) lt hr
    rw [List.getElem!_append_left _ _ _ (by rw [h.1]; omega)]; exact h.2 c lt r hr
  · obtain rfl : c = ⟨k, hk⟩ := Fin.ext e
    rw [List.getElem!_append_right _ _ _ (by rw [h.1]; simp), h.1, Nat.add_sub_cancel_left]; exact hw r hr
theorem Columns.table {v : alloc.vec.Vec zq.Zq} {n : Usize} {T} (h : Columns v.val n.val 31 T) (l : T.length = n.val) : IsTable ⟨n, v⟩ T :=
  ⟨l.symm, l ▸ h.1, fun c r hr => l ▸ h.2 c c.2 r (l ▸ hr)⟩
theorem column_part {t T} (h : IsTable t T) {c : ℕ} (hc : c < 31) {n e r : ℕ} (hn : n ≤ T.length) (he : e = c * T.length + n) (hr : r < n) :
    IsZ (t.data.val.slice (c * T.length) e)[r]! (T[r]! ⟨c, hc⟩) := by
  have := slot_lt (n := T.length) hc hn
  rw [List.getElem!_slice _ _ _ _ ⟨by rw [h.2.1]; omega, by omega⟩]; exact h.2.2 ⟨c, hc⟩ r (by omega)

variable [X : glaze_lasting.Ext]
theorem head_spec {t T} (h : IsTable t T) (n : Usize) (hn : n.val ≤ T.length) (few : T.length ≤ 1000) : setup.rows.head t n ⦃ r => IsTable r (T.take n.val) ⦄ := by
  unfold setup.rows.head setup.rows.head_loop
  have := big32; have := columns_val; have e1 := h.1; have e2 := h.2.1
  step as ⟨i, _⟩
  simp only [sec_new, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec zq.Zq) => Columns v.val n.val k (T.take n.val)) (fun v => Columns v.val n.val 31 (T.take n.val)) _ _ _ (by simp)
    (Columns.nil ..) ?_ ?_) fun v hv => (spec_ok _).2 (hv.table (by simp [hn]))
  · intro c it it' v hc e hv
    have hc : c.val < 31 := by omega
    have b := slot_lt (n := T.length) hc hn
    have b' := slot_lt (n := n.val) hc le_rfl
    have := hv.1
    simp only [setup.rows.head_loop.body, e, bind_tc_ok, uncurry_apply_pair, sec_deref]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    rw [e1] at hi h1
    step as ⟨i2, h2⟩
    step with alloc.vec.Vec.index_Range_spec t.data ⟨i, i2⟩ (by scalar_tac) (by show i2.val ≤ t.data.val.length; omega) as ⟨s, s1, s2⟩
    have s2 : s.val.length = i2.val - i.val := s2
    refine spec_bind (secret_extend _ (fun _ => rfl) v s (by omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, hv' ▸ hv.push hc (by omega) fun r hr => ?_⟩
    rw [s1, hi, List.getElem!_take_of_lt _ _ _ hr]; exact column_part h hc hn (by omega) hr
  · intro it it' v e hv
    simp only [setup.rows.head_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, columns_val ▸ hv⟩

omit X in
theorem forall₂_mid {α β : Type} {R : α → β → Prop} {f : β → β} {l : List α} {L : List β} {k} (hk : k < L.length) (hl : k < l.length)
    (h : List.Forall₂ R l ((L.take k).map f ++ L.drop k)) : R l[k] L[k] ∧ ∀ x, R x (f L[k]) → List.Forall₂ R (l.set k x) ((L.take (k + 1)).map f ++ L.drop (k + 1)) := by
  have ll : l.length = L.length := by rw [h.length_eq]; simp; omega
  have lt : ((L.take k).map f).length = k := by simp; omega
  have a := List.forall₂_take k h; have b := List.forall₂_drop k h
  rw [List.take_left' lt] at a; rw [List.drop_left' lt, List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons (show k < l.length by omega)] at b
  cases b with | cons b1 b2 =>
  refine ⟨b1, fun x hx => ?_⟩
  rw [List.set_eq_take_append_cons_drop, if_pos (by omega), List.take_succ_eq_append_getElem hk, List.map_append, List.append_assoc]
  exact List.rel_append a (.cons hx b2)
variable {s : setup.shape.Shape} {a : Ask}
theorem lasting_law {P V} (p : Slice columns.Prover) (v : Slice columns.Verifier) (hs : ShapeIs s a) (hp : List.Forall₂ IsProver p.val P)
    (hv : List.Forall₂ IsVerifier v.val V) (l : V.length = P.length) (h1 : ∀ x ∈ P, x.tags.length = 686) (h2 : ∀ x ∈ V, x.keys.length = 686) :
    setup.rows.lasting s p v ⦃ r => List.Forall₂ IsProver r.1.val (P.map fun x => { x with tags := x.tags.take 683 }) ∧
      List.Forall₂ IsVerifier r.2.val (V.map fun x => { x with keys := x.keys.take 683 }) ⦄ := by
  unfold setup.rows.lasting setup.rows.lasting_loop
  have lp := hp.length_eq
  refine index_loop _ (fun k (r : Slice columns.Prover × Slice columns.Verifier) =>
    List.Forall₂ IsProver r.1.val (((P.take k).map fun x => { x with tags := x.tags.take 683 }) ++ P.drop k) ∧
    List.Forall₂ IsVerifier r.2.val (((V.take k).map fun x => { x with keys := x.keys.take 683 }) ++ V.drop k)) _ _ _ _ (by simp) ⟨by simpa using hp, by simpa using hv⟩ ?_ ?_
  · rintro k it it' ⟨x, y⟩ hk e ⟨a1, a2⟩
    dsimp only at a1 a2
    have hk : k.val < P.length := by simpa [← lp] using hk
    have lx : x.val.length = P.length := by rw [a1.length_eq]; simp; omega
    have ly : y.val.length = P.length := by rw [a2.length_eq]; simp; omega
    obtain ⟨b1, b2⟩ := forall₂_mid hk (by omega) a1
    obtain ⟨c1, c2⟩ := forall₂_mid (l ▸ hk) (by omega) a2
    have same {α : Type} (z : Slice α) (h : k.val < z.val.length) : z.index_usize k = ok z.val[k.val] ∧ z.index_mut_usize k = ok (z.val[k.val], z.set k) ∧
        z.set k z.val[k.val] = z := by
      obtain ⟨u, e, hu⟩ := spec_imp_exists (Slice.index_usize_spec z k h)
      obtain ⟨⟨u', b⟩, e', hu', hb⟩ := spec_imp_exists (Slice.index_mut_usize_spec z k h)
      exact ⟨hu ▸ e, by rw [e', hu', hb], by apply Slice.ext; rw [Slice.set_val_eq, List.set_getElem_self]⟩
    simp only [setup.rows.lasting_loop.body, e, bind_tc_ok, uncurry_apply_pair, hs.1, same x (by omega), same y (by omega)]
    step as ⟨n, hn⟩
    step with head_spec b1.tags n (by rw [h1 _ (List.getElem_mem _)]; omega) (by rw [h1 _ (List.getElem_mem _)]; omega) as ⟨t, ht⟩
    step as ⟨n', hn'⟩
    step with head_spec c1.keys n' (by rw [h2 _ (List.getElem_mem _)]; omega) (by rw [h2 _ (List.getElem_mem _)]; omega) as ⟨t', ht'⟩
    exact ⟨_, rfl, by rw [Slice.set_val_eq]; exact b2 _ { b1 with tags := hn ▸ ht }, by rw [Slice.set_val_eq]; exact c2 _ { c1 with keys := hn' ▸ ht' }⟩
  · rintro it it' ⟨x, y⟩ e ⟨a1, a2⟩
    simp only [setup.rows.lasting_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · simpa [lp] using a1
    · simpa [lp, ← l] using a2

theorem nodes_loop (roots : alloc.vec.Vec U8) (lr : roots.val.length = 32 * 31) (v : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) (lv : v.val.val.length = 31) :
    setup.rows.Own.commit_loop ⟨0#usize, params.COLUMNS⟩ roots v ⦃ r => r.val.val.length = 31 ∧ strs r.val.val = cut 32 31 (bytes roots.val) ⦄ := by
  unfold setup.rows.Own.commit_loop
  refine index_loop _ (fun j (r : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) => r.val.val.length = 31 ∧
    ∀ c < j, bytes r.val.val[c]!.val = ((bytes roots.val).drop (32 * c)).take 32) _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨r1, r2⟩
    rw [columns_val] at hc
    have := big32
    simp only [setup.rows.Own.commit_loop.body, e, uncurry_apply_pair, bind_tc_ok, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      vec_mut _ _ (show c.val < r.val.val.length by omega), Array.to_slice_mut, sec_deref]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with alloc.vec.Vec.index_Range_spec roots ⟨i, i2⟩ (by scalar_tac) (by show i2.val ≤ roots.val.length; omega) as ⟨s, s1, s2⟩
    have s2 : s.val.length = 32 := by have : s.val.length = i2.val - i.val := s2; omega
    step as ⟨s', e'⟩
    refine ⟨_, rfl, by simpa using r1, fun c' hc' => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst c'
      rw [e', Array.from_slice, dif_pos (show s.val.length = (32#usize).val from s2), Array.from_val, s1, List.slice, bytes_take, bytes_drop, e0,
        show i2.val - 32 * c.val = 32 by omega]
    · exact r2 c' (by omega)
  · rintro it it' r e ⟨r1, r2⟩
    simp only [setup.rows.Own.commit_loop.body, e, uncurry_apply_pair, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, List.ext_getElem (by simp [strs, cut, r1]) fun i p q => ?_⟩
    have hi : i < 31 := by simpa [cut] using q
    have := r2 i (by rw [columns_val]; exact hi)
    rw [getElem!_pos r.val.val i (by omega)] at this
    simpa [strs, cut] using this

variable [Arith.Laws] [Streams.Laws] [Trees.Laws] {G O} [Trees.Expands O] [Trees.Grows G] [Transfers.Laws G]
theorem commit_law (w : Words64) {o x d key} (sid) (ends : Std.Array Usize 2#usize) (strings : Slice U8) (out : alloc.vec.Vec U8) (hs : ShapeIs s a) (ho : OwnIs o x)
    (hd : DrawsIs d key) (ls : strings.length = 64 * 341) (lo : out.length < 2 ^ 20) : o.commit s sid d ends strings out ⦃ r =>
      let y := x.commit key G O (bytes sid.val) ends.val[0]!.val ends.val[1]!.val (bytes strings.val)
      IsProver r.1 y.1 ∧ y.1.tags.length = 686 ∧ Glaze.text r.2 = Glaze.text out ++ y.2 ∧ y.2.length = 25792 + 350889 ⦄ := by
  unfold setup.rows.Own.commit
  have := big32; have := columns_val
  have lo : out.val.length < 2 ^ 20 := lo
  simp (disch := decide) only [arr_at, bind_tc_ok, hs.1, sec_new, sec_mut, Std.lift, uncurry_apply_pair, alloc.vec.Vec.deref_mut, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, setup.rows.empty]
  step with Trees.Laws.names as ⟨names, hn⟩
  step as ⟨depth, hdep⟩
  have hdep : depth.val = 11 := by rw [hdep, late_eq]; rfl
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 _ i rfl as ⟨v, _, hv⟩
  step with Streams.Laws.bytes _ v.slice hd (spells "root" (by simp)) as ⟨r, r1, r2⟩
  have lv : v.slice.length = 992 := by show v.val.length = _; have : v.val.length = i.val := hv; omega
  rw [lv] at r1 r2
  have lR : (Mldsa.read (Draws.stream key "root" ends.val[1]!.val) 0 992).length = 32 * 31 := by rw [Trees.read_length]
  dsimp only [Own.commit]
  generalize Mldsa.read (Draws.stream key "root" ends.val[1]!.val) 0 992 = Rt at r2 lR ⊢
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) _ params.COLUMNS (array_clone _) as ⟨z, _, hz⟩
  step with nodes_loop ⟨r⟩ r1 ⟨z⟩ (by simpa using hz) as ⟨nodes, n1, n2⟩
  step with transfers_spec hs as ⟨t, ht⟩
  step with Transfers.Laws.twins (O := G) strings t (by omega) as ⟨both, hb⟩
  have lb : both.val.val.length = 341 := by simpa [cut, ht] using congrArg List.length hb
  step with Trees.Grows.grow (O := G) names _ depth nodes.val.deref both.val.deref hn (by omega) (by omega) (by simp [n1]) (by simp [n1, lb, hdep]) as ⟨m, m1, m2⟩
  simp only [deref_val, Slice.length, n1, n2, hb, ht, hdep] at m1 m2
  refine spec_bind (extend_spec out _ (by rw [deref_val, m2]; omega)) fun out1 o1 => ?_
  step with Trees.Laws.setup as ⟨label, hl⟩
  step with places_spec hs as ⟨n, hn'⟩
  have pr : IsProver ⟨names, depth, ⟨r⟩, ⟨0#usize, alloc.vec.Vec.new _⟩⟩ ⟨_, 11, Rt, []⟩ :=
    ⟨hn, ⟨hdep, (by decide : 2 ≤ 11), le_rfl⟩, ⟨r2, lR⟩, rfl, by simp, fun _ _ h => absurd h (by simp)⟩
  refine spec_bind (Trees.Expands.drawn _ _ _ _ n pr hl (by omega)) fun f ⟨f1, f2, f3⟩ => ?_
  rw [hn'] at f1 f2 f3
  step with places_spec hs as ⟨n2, _⟩
  step as ⟨i4, _⟩
  refine spec_bind (Trees.Laws.putRows _ _ 0#usize _ _ _ [] f1 ho.2.2.1 (by rw [f2, ho.2.2.2]; rfl) (by simp [AreZ.empty]) (by simp [ho.2.2.2])) ?_
  rintro ⟨f', df⟩ ⟨p1, p2⟩
  have ld : df.val.length = 31 * 686 := by rw [p2.length]; simp [ho.2.2.2]
  simp only [uncurry_apply_pair]
  refine spec_bind (Arith.Laws.pack _ out1 (by rw [deref_val]; exact p2) (by simp [o1, m2, ld]; omega)) fun out2 o2 => (spec_ok _).2 ⟨{ pr with tags := p1.2 }, f3, ?_, ?_⟩
  · unfold Glaze.text; rw [o2, o1, bytes_append, deref_val, m1, List.append_assoc, ← r2]; rfl
  · have := congrArg List.length m1
    rw [bytes_length, m2] at this
    simp only [List.length_append, packZ_length, Trees.putRows_sent, ho.2.2.2]
    rw [← r2]; exact congrArg (· + _) this.symm
end Refine.GlazeLasting.Setup.Rows
