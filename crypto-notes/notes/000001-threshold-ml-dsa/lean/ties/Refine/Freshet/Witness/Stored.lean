import Refine.Freshet.Proof.Stored
import Refine.Freshet.Proof.Bridge.Records
import Refine.Freshet.Witness.Run
/-! # Stored holdings load, and a writer can form the check -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Case Run
open Refine.RangeKeys (Wide Gives)
open Code (slice)

theorem ok_of_gives {α β : Type} {x : Result (core.result.Result α freshet.Abort)} {f : α → β} {I : α → Prop} {s b}
    (h : x ⦃ r => Gives id f I r s ⦄) (e : s = .ok b) : ∃ a, x = ok (.Ok a) ∧ f a = b ∧ I a := by
  obtain ⟨a | k, ex, h⟩ := spec_imp_exists h
  · exact ⟨a, ex, Except.ok.inj (h.1.symm.trans e), h.2⟩
  · cases e.symm.trans h
/-- A string of another length is refused. -/
theorem other_length [Ext] (h : Hashes32) {T : table.Table} (hT : TableGood T) (me) (b : Slice U8)
    (n : b.val.length ≠ (tableOf T).recordAt (tableOf T).terms.views + 32) : stored.load T me b = ok (.Err .Malformed) := by
  by_cases hb : b.val.length < 32
  · exact store_load_short T me b hb
  let s : Slice U8 := .from (b.val.take (b.val.length - 32)) (by have := b.property; simp; omega)
  have es : s.val = _ := Slice.from_val _ _
  obtain ⟨v, ev, lv⟩ := spec_imp_exists (store_check_ok h s)
  rw [store_load_eq T me b s v (by omega) es ev lv]
  split_ifs
  · obtain ⟨a | k, e, g⟩ := spec_imp_exists (load_spec hT ⟨⟨s⟩⟩) <;>
      rw [load, if_pos (.inl (by rw [vec_mk_val, bytes_length, es, List.length_take]; omega))] at g
    · cases g.1
    · cases g; rw [e, bind_tc_ok]; rfl
  · rfl

set_option maxRecDepth 100000 in
theorem checks_check : ((List.range 4).all fun i =>
    Fips204.Twin.now (gLong "freshet/stored" (turned 14 9969 Hex.holdings[i]!) 9969) (le 32) == checks[i]!) = true := by decide +kernel
theorem keptLoads : KeptLoads := fun hw K Q => by
  obtain ⟨⟨_⟩, -⟩ := fieldExists
  have hO := oracles_real
  obtain ⟨-, ex, -⟩ := shares_eq hO
  obtain ⟨r, er, h⟩ := spec_imp_exists (settings.1 4#usize)
  obtain ⟨s, rfl, hs⟩ := (if_pos four_ok).mp h
  obtain ⟨eT, sT⟩ := slice_is hw (b := table) (l_table.trans_lt (by norm_num))
  obtain ⟨T, e, hT, gT⟩ := ok_of_gives ((tables oracles four).1 (X := total) s _ ⟨hw, total_runs, hs⟩ sT) (eT.symm ▸ table_eq hO ex)
  refine ⟨s, T, er, (others_same K Q).1 ▸ e, fun i hi y ey => ?_⟩
  letI := made K Q
  have eh₀ : holdings[i]! = held i := by
    rw [holdings, ← map_four _ l_four.1, getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range]; rfl
  rw [eh₀] at ey ⊢
  obtain ⟨eb, sb⟩ := slice_is hw (b := held i) ((be_length ..).trans_lt (by norm_num))
  have short : Short y.holding.val.val := by rw [ey, vec_mk_val]; exact sb
  obtain ⟨h, eh, num, good⟩ := ok_of_gives (load_spec gT y.holding) (by rw [hT, ey, vec_mk_val]; exact eb.symm ▸ Run.load_eq hi)
  have c := reloads.2.1 K Q
  obtain ⟨v, ev, lv⟩ := spec_imp_exists (store_check_ok c y.holding.val.deref)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (store_seal_spec hw y v short ev lv)
  have both (me) : stored.load T me z.val.deref = ok (if me = h.me then .Ok h else .Err .Members) := by
    have both := reloads.2.2 T me y hw c (.inl short)
    rw [ez, bind_tc_ok, eh, bind_tc_ok] at both
    rw [both, forParty]
    simp only [eq_comm]
  have form : bytes z.val.val = held i ++ checks[i]! := by
    obtain ⟨_, e', f⟩ := spec_imp_exists ((stores oracles (X := total) hw total_runs).1 y short)
    cases Result.ok_injective (ez.symm.trans e')
    have k := beq_iff_eq.1 (List.all_eq_true.1 checks_check i (List.mem_range.2 hi))
    rw [f, ey, vec_mk_val, eb, storeForm, storeCheck, bytesG_eq hO _ _ 32, gB, gLong_eq, held, turned_eq (k := 14) (by decide), be_length, k]
  refine ⟨z, h, ez, form, eh, congrArg Holding.me num, fun me => ⟨both me, fun w => ?_⟩⟩
  rintro (ew | ⟨e, le, ew, ne⟩)
  swap
  · have l : w.val.length - 32 = y.holding.val.val.length := by rw [ew, List.length_append]; omega
    rw [store_load_eq T me w y.holding.val.deref v (by rw [ew, List.length_append]; omega) (by rw [l, deref_val, ew, List.take_left]) ev lv,
      l, ew, List.drop_left, if_neg fun q => ne (by rw [ew, hz, q])]
  refine other_length c gT me w ?_
  have g := load_spec gT y.holding
  rw [eh] at g
  obtain ⟨g, -⟩ := (spec_ok _).1 g
  unfold load at g
  split_ifs at g with q
  rw [bytes_length] at q
  rw [ew, List.length_dropLast, hz, List.length_append, lv]
  omega

theorem rewrites : Rewrites := fun O T me rest hw hX hT h1 hn hl => by
  let x : Bytes := me :: bytes T.tab.val ++ rest
  have lt : (bytes T.tab.val).length = 64 := by simp
  have lx : x.length = (tableOf T).recordAt (tableOf T).terms.views := by
    show (me :: bytes T.tab.val ++ rest).length = (tableOf T).recordAt T.terms.views.val
    simp only [List.length_append, List.length_cons, lt]; omega
  have := (hT.records hT.sizes.2.1).2
  obtain ⟨eb, -⟩ := slice_is hw (b := storeForm O x) (by rw [storeForm, List.length_append, storeCheck_length]; omega)
  obtain ⟨m, hm⟩ : ∃ m : Usize, m.val = me.val := ⟨.ofNatCore me.val (by have := T.setting.n.hBounds; omega), rfl⟩
  obtain ⟨h, e, eh, -⟩ := ok_of_gives ((stores O hw hX).2 T m (slice (storeForm O x)) hT) (b := ⟨me.val, bytes T.tab.val, x, _, _⟩) (by
    rw [eb, (guarded O _ _ x).1, loadAs, load,
      if_neg (not_or.2 ⟨not_not.2 lx, not_or.2 ⟨fun e => by simp [x] at e; simp [e] at h1, by simpa [x, tableOf] using hn⟩⟩),
      if_neg (not_not.2 (show Refine.RangeKeys.Spec.cut x 1 64 = (tableOf T).tab from List.take_left' lt)), hm]
    exact if_pos rfl)
  have named : h.me.val = me.val := congrArg Holding.me eh
  exact ⟨h, UScalar.eq_of_val_eq (hm.trans named.symm) ▸ e, named, congrArg Holding.bytes eh⟩
open Refine.RangeKeys.Spec (zeros) in
theorem live_refuses [Lock] (O : Oracles) (T : Table) (x M M' v : Bytes) (h h' : Holding) (e : load T x = .ok h)
    (n : h.notarize O T M = .ok (v, h')) (p : T.placeOf M' = T.placeOf M) (z0 : Spec.digest O h.tab M ≠ zeros 64)
    (d : Spec.digest O h.tab M ≠ Spec.digest O h.tab M') : h'.notarize O T M' = .error .Voted := by
  have hb : h.first = .replicate T.terms.views (zeros 64) := by
    unfold load at e; split_ifs at e; cases e; rfl
  obtain ⟨u, h1, n⟩ := Prepare.Laying.bind_ok n
  obtain ⟨q, h2, n⟩ := Prepare.Laying.bind_ok n
  obtain ⟨rc, h3, n⟩ := Prepare.Laying.bind_ok n
  obtain ⟨z, h4, n⟩ := Prepare.Laying.bind_ok n
  cases n
  have lt : q < h.first.length := by
    by_contra c
    unfold mark at h4
    rw [if_pos] at h4
    · cases h4
    · rw [getElem!_neg h.first q c]
      constructor
      · intro c; have := congrArg List.length c; simp [zeros] at this
      · intro c; have := congrArg List.length c; simp [Spec.digest, bytesG, Refine.Nilas.first] at this
  have ez : z = h.first.set q (Spec.digest O h.tab M) := by
    unfold mark at h4; split_ifs at h4; cases h4; rfl
  have m : mark z q (Spec.digest O h.tab M') = .error .Voted := by
    unfold mark
    have : z[q]! = Spec.digest O h.tab M := by rw [ez, getElem!_pos _ _ (by simpa using lt)]; simp
    rw [this, if_pos ⟨z0, d⟩]
  unfold Holding.notarize
  have o : Holding.on { h with first := z } T = .ok u := h1
  have pa : Holding.parts { h with first := z } T q 0 3 = .ok rc := h3
  rw [o, p, h2]
  simp only [Bind.bind, Except.bind, pa, m]
open Refine.RangeKeys.Spec (zeros) in
theorem forgets : Forgets := fun O T me x M M' v h h' e n p => by
  have e' : load T x = .ok h := (loadAs_ok ((guarded O T me x).1 ▸ e)).1
  have live := live_refuses O T x M M' v h h' e' n p
  have hb : h.bytes = x ∧ h.first = .replicate T.terms.views (zeros 64) := by
    unfold load at e'; split_ifs at e'; cases e'; exact ⟨rfl, rfl⟩
  have m : ∀ q z d, mark h.first q (Spec.digest O h.tab M) = .ok z → mark h.first q d = .ok (h.first.set q d) := fun q z d hz => by
    unfold mark at hz ⊢
    by_cases lt : q < T.terms.views
    · rw [if_neg]
      rw [hb.2]
      simp [lt]
    · rw [if_pos] at hz
      · cases hz
      · rw [hb.2, getElem!_neg _ _ (by simpa using lt)]
        constructor
        · intro c; have := congrArg List.length c; simp [zeros] at this
        · intro c; have := congrArg List.length c; simp [Spec.digest, bytesG, Refine.Nilas.first] at this
  obtain ⟨u, h1, n⟩ := Prepare.Laying.bind_ok n
  obtain ⟨q, h2, n⟩ := Prepare.Laying.bind_ok n
  obtain ⟨rc, h3, n⟩ := Prepare.Laying.bind_ok n
  obtain ⟨z, h4, n⟩ := Prepare.Laying.bind_ok n
  cases n
  refine ⟨?_, ?_, live⟩
  · show loadStored O T me (storeForm O h.bytes) = _; rw [hb.1]; exact e
  · unfold Holding.notarize
    rw [h1, p, h2]
    simp only [Bind.bind, Except.bind, h3, m q z _ h4]
    exact ⟨_, rfl⟩

end Refine.Freshet
