import Refine.FrazilRobust.Proof.Case.Groups
import Refine.FrazilRobust.Proof.Rebuild.Redraws
/-! # The kind 1 -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.story (Story Bunch)
open frazil_robust.case (Parts)
variable {n h : ℕ} {g : Group} {x : Parts} {S : Summed} {aes : Cipher} {k : Keys}

/-- The sums after the first i groups. -/
def summedTo (aes : Cipher) (k : Keys) (y : Tale) (bits : List K) (v : ℕ → Fp) (z : List Sheaf) (w : Both) (i : ℕ) : Summed := let all := (weighed z w).take i
  ⟨all.flatMap (y.products aes k bits), fun L => ((all.map (y.linear aes k)).map fun a => a.2 * L a.1).sum, all.flatMap (y.gaps aes k v), (all.map (y.rest aes k v)).sum,
    countsOf (z.take i), (asked (asksK y) (z.take i)).length, (asked (asksP y) (z.take i)).length⟩
theorem isP_val {a : U64} {y : Fp} (h : a.val = y.val) : IsP a y := ⟨h ▸ ZMod.val_lt _, by rw [Large.resP, h, ZMod.natCast_zmod_val]⟩
theorem asked_drop (f) {z : List Sheaf} {i : ℕ} (hi : i < z.length) :
    (asked f z).drop (asked f (z.take i)).length = (List.range z[i].count).flatMap (f z[i]) ++ asked f (z.drop (i + 1)) := by
  rw [show asked f z = asked f (z.take i) ++ asked f (z.drop i) by rw [asked, asked, asked, ← List.flatMap_append, List.take_append_drop], List.drop_left,
    List.drop_eq_getElem_cons hi]
  rfl
theorem add_all_spec (W : Words64) {s : Story} (R : Read g (tale s) h) (hn : n = g.profile.slots.val) (z : Slice Bunch) {Z} (hz : z.val.map sheaf = Z)
    (eZ : Z = (tale s).sheaves g.profile h) (ws : story.Open) {w} (hw : IsBoth ws w) (lw : (w.k.length, w.p.length) = countsOf Z) (ks bits : Slice seed_engine.k.K)
    (ps : Slice seed_engine.large.Six) (numbers : Slice U64) {v} (e1 : elsK ks.val = (asked (asksK (tale s)) Z).map (wishK aes k s.sources.val))
    (e2 : elsSix ps.val = (asked (asksP (tale s)) Z).map (wishSix aes k s.sources.val)) (hb : bits.val.length = h) (rp : RedSix ps.val)
    (hv : ∀ i < (tale s).seats.length, i < numbers.val.length ∧ IsP numbers.val[i]! (v i)) (hx : Kept n x (summedTo aes k (tale s) (elsK bits.val) v Z w 0)) :
    Parts.add_all x (s, z) ws (ks, bits) (ps, numbers) ⦃ r => Kept n r (summedTo aes k (tale s) (elsK bits.val) v Z w Z.length) ⦄ := by
  obtain ⟨lz, l17, F⟩ := R.fine
  rw [← eZ] at lz F
  have z16 := R.released
  have l1 := congrArg List.length e1
  have l2 := congrArg List.length e2
  have big := asked_le R F
  simp only [elsK, elsSix, List.length_map] at l1 l2
  have hκ : (elsK ks.val).take 2 = [(tale s).kappa aes k 0, (tale s).kappa aes k 1] := by
    rw [e1, eZ, sheaves_eq]; simp [asked, List.range_succ, asksK, Tale.kappa, Tale.ofCoin, tale_eq]
  simp only [Parts.add_all, Parts.add_all_loop]
  refine index_loop _ (fun i r => Kept n r (summedTo aes k (tale s) (elsK bits.val) v Z w i)) _ _ _ _ (by simp) hx ?_ fun it it' y en h => by
    simpa [Parts.add_all_loop.body, en, ← hz] using h
  intro i it it' y hi en hy
  have hi : i.val < z.val.length := by simpa using hi
  have hi' : i.val < Z.length := by simpa [← hz] using hi
  have eb : Z[i.val] = sheaf z.val[i.val] := by simp [← hz]
  have sub (f) : (asked f (Z.take i.val)).length ≤ (asked f Z).length := ((List.take_sublist ..).flatMap _).length_le
  have cnt : (countsOf (Z.take (i.val + 1))).1 ≤ (countsOf Z).1 ∧ (countsOf (Z.take (i.val + 1))).2 ≤ (countsOf Z).2 :=
    ⟨(((List.take_sublist ..).filter _).map _).sum_le_sum (by simp), (((List.take_sublist ..).filter _).map _).sum_le_sum (by simp)⟩
  have lt : ((weighed Z w).take i.val).length ≤ 2 ^ 14 := by simp [weighed]; omega
  rw [List.take_succ_eq_append_getElem hi', countsOf_concat, ← lw, eb] at cnt
  simp only [Parts.add_all_loop.body, en, bind_tc_ok, uncurry_apply_pair, sat z i hi]
  refine spec_bind (add_of (aes := aes) (k := k) W R hn _ (eb ▸ F _ (List.getElem_mem hi')) hy ?_ ?_ ws hw ks bits ps numbers hκ hb rp (by omega) hv ?_
    (by rw [e1, ← List.map_drop]; exact (congrArg _ (asked_drop _ hi')).trans (by rw [List.map_append, eb]; rfl)) (l1 ▸ sub _)
    (by rw [e2, ← List.map_drop]; exact (congrArg _ (asked_drop _ hi')).trans (by rw [List.map_append, eb]; rfl)) (l2 ▸ sub _)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
  · exact (length_flatMap_le _ _ 2 fun b _ => by rw [Tale.products]; split_ifs <;> simp).trans_lt (by omega)
  · refine (length_flatMap_le _ _ 16 fun b m => ?_).trans_lt (by omega)
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 (List.mem_of_mem_take m)
    have := (F _ (List.getElem_mem hj)).2
    simp only [Tale.gaps, Tale.guarded, List.length_map]
    split <;> simp; omega
  · show if OverP (sheaf z.val[i.val]).kind then _ else _
    split_ifs at cnt ⊢
    · exact cnt.2
    · exact cnt.1
  · convert hr using 1
    rw [summedTo, List.take_succ_eq_append_getElem (show i.val < (weighed Z w).length by simpa [weighed])]
    simp only [summedTo, Summed.after, List.take_succ_eq_append_getElem hi', weighed, List.getElem_mapIdx, eb, countsOf_concat, asked, List.flatMap_append, List.map_append, List.sum_append, List.flatMap_singleton, List.map_singleton,
      List.sum_singleton, List.length_append]
    rfl
theorem sheet_tracks [Ext] (W : Words64) (hk : Seeded k) (hx : Kept k.terms.slots.val x S) (hs : ∀ a ∈ S.prods, a.1 < k.terms.slots.val) (U : U32) (j : Usize)
    (hU : U.val < 2 ^ k.terms.n.val) (hj : j.val < k.terms.n.val) (a) (b) {y} (hb : IsSix b y) (wide : Bool) :
    let L (s : ℕ) := weight (pointE (degreeOf k.terms)) (slotE k.terms s) U.val j.val; let L' := inSix (weight pointP 0 U.val j.val)
    Tracks (Parts.sheet x k (U, j) (a, b) wide) (Matches (· = ·)) (sheetOn k.terms j.val (some k)
      (bothRows (S.prods.map fun a => (a.2.1 * L a.1, a.2.2), elK a + S.lin L) (S.gaps.map fun a => (a.1 * L', a.2), y + S.rest * L') wide)) := by
  intro L L'
  have := hk.valid.2.2.1
  have copy {T : Type} (i : core.clone.Clone T) (c : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec T) : alloc.slice.Slice.to_vec i v.deref = ok v := by
    obtain ⟨u, e, h⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec i v.deref fun x _ => c x)
    rw [e, alloc.vec.Vec.ext u v (by rw [← deref_val v, h]; rfl)]
  have ls := congrArg List.length hx.slots
  have ll := congrArg List.length hx.left
  have lb := congrArg List.length hx.blinds.1
  simp only [nats_length, elsK, elsSix, List.length_map] at ls ll lb
  simp only [Parts.sheet, Parts.left_at, Parts.blinds_at, Parts.linear_at, copy seed_engine.k.K.Insts.CoreCloneClone fun _ => rfl, bind_tc_ok, lift, into_vec_val,
    copy seed_engine.large.Six.Insts.CoreCloneClone fun _ => by simp [seed_engine.large.Six.Insts.CoreCloneClone.clone], Parts.left_at_loop, Parts.linear_at_loop,
    Parts.blinds_at_loop, sheetOn, word_self]
  refine .step (Large.lagrangeP_spec U j (by omega)) fun by' hby => .step (bump_loop elK (fun _ => True) [] S.prods.length (fun c => S.prods[c]!.2.1)
    (fun c => S.prods[c]!.2.1 * L S.prods[c]!.1) _ _ (by simp [ls]) x.left ⟨hx.left.trans (map_range _ _ _ fun i hi => by simp [hi]).symm, by simp⟩ ?_ ?_) fun u ⟨hu, _⟩ => ?_
  · intro i it it' z c hi hc en lz ez _
    simp only [List.length_nil, zero_add, show (0#usize : Usize).val = 0 from rfl] at hi lz ez ⊢
    subst hi
    have es : x.slots.val[i.val].val = S.prods[i.val]!.1 := by simpa [nats, hc, ls] using congrArg (·[i.val]?) hx.slots
    simp only [Parts.left_at_loop.body, en, bind_tc_ok, uncurry_apply_pair, vix, vmx, vmut z i (by omega), vat z i (by omega), vat x.slots i (by omega)]
    refine spec_bind (weight_spec W hk.valid U j _ hU hj (by rw [es, getElem!_pos S.prods _ hc]; exact hs _ (List.getElem_mem _))) fun t ht =>
      spec_bind (SeedEngine.Proof.timesK_spec _ t) fun r hr => (spec_ok _).2 ⟨_, r, rfl, alloc.vec.Vec.set_val_eq .., ?_, trivial⟩
    rw [hr, ht, es, ← ez, getElem!_pos z.val _ (by omega)]
  · intro it it' z en
    simp [Parts.left_at_loop.body, en]
  refine .step (index_loop _ (fun i (r : seed_engine.k.K) => elK r = elK a + ∑ s ∈ range i, elK x.linear.val[s]! * L s) (fun r => elK r = elK a + S.lin L) _ _ _ (by simp)
    (by simp) ?_ ?_) fun t ht => ?_
  · intro i it it' r hi en h
    simp only [Parts.linear_at_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [vix, SeedEngine.Proof.Roots.vget' x.linear i (by rw [hx.linear.1]; exact hi), bind_tc_ok]
    exact spec_bind (weight_spec W hk.valid U j i hU hj hi) fun t ht => spec_bind (SeedEngine.Proof.timesK_spec _ t) fun p hp =>
      spec_bind (SeedEngine.Proof.plusK_spec r p) fun q hq => (spec_ok _).2 ⟨_, rfl, by rw [hq, hp, ht, h, sum_range_succ, add_assoc]⟩
  · intro it it' r en h
    simp only [Parts.linear_at_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hx.linear.2 L ▸ h⟩
  refine .step (Large.scaleSix_spec _ by' hx.rest.1 hby.1) fun p hp => .step (Large.plusSix_spec b p hb.1 hp.1) fun q hq =>
    .step (bump_loop elSix (RedP ·.val) [] S.gaps.length (fun c => S.gaps[c]!.1) (fun c => S.gaps[c]!.1 * L') _ _ (by simp [lb]) x.blinds
      ⟨hx.blinds.1.trans (map_range _ _ _ fun i hi => by simp [hi]).symm, hx.blinds.2⟩ ?_ ?_) fun v ⟨hv, rv⟩ => .ask fun sheet e => ?_
  · intro i it it' z c hi hc en lz ez rz
    simp only [List.length_nil, zero_add, show (0#usize : Usize).val = 0 from rfl] at hi lz ez rz ⊢
    subst hi
    rw [getElem!_pos z.val _ (by omega)] at ez rz
    simp only [Parts.blinds_at_loop.body, en, bind_tc_ok, uncurry_apply_pair, vix, vmx, vmut z i (by omega), vat z i (by omega)]
    exact spec_bind (Large.scaleSix_spec _ by' rz hby.1) fun r hr => (spec_ok _).2 ⟨_, r, rfl, alloc.vec.Vec.set_val_eq .., by rw [hr.2, ez, hby.2], hr.1⟩
  · intro it it' z en
    simp [Parts.blinds_at_loop.body, en]
  rw [hp.2, hb.2, hx.rest.2, hby.2] at hq
  simp only [e, bind_tc_ok, bothRows, List.map_map, Function.comp_def, dataK_of hx.right, dataSix_of hx.gaps.2 hx.gaps.1,
    dataK_of (v := u) (hu.trans (map_range _ (fun a => a.2.1 * L a.1) _ fun i hi => by simp [hi])),
    dataSix_of (v := v) rv (hv.trans (map_range _ (fun a => a.1 * L') _ fun i hi => by simp [hi]))]
  simp only [dataK, dataSix, List.map_singleton, asK_of ht, asSix_of (y := y + S.rest * L') hq]
  exact both_tracks _ _ _ _ _ _ _ wide
variable [X : Ext] {sh : Share}
theorem disputed_runs (S : Sound aes) (G : Programs) (H : Holds sh k) (b : Slice U8) (l : Slice Usize) (l32 : l.val.length ≤ 32) (hl : ∀ j ∈ nats l.val, j < k.terms.n.val) :
    Tracks (case.disputed (sh, k) b l) (Matches (·.val = ·)) (disputeSheets aes sh k (bytes b.val) (nats l.val)) := by
  have W := S.words
  have := huge W
  have hp := H.share.group.row
  have hk := H.keys.1.seeded
  have n31 := hk.valid.2.2.1
  obtain ⟨en, -, es⟩ := H.keys.2.1
  simp only [case.disputed, disputeSheets, frazil.key.Share.impl.group, bind_tc_ok]
  refine via (.plainly ((cases_holds W _ hp).1 b)) (by simp) ?_
  rintro ⟨s, q⟩ _ e rfl
  have R : Read sh.group (tale s) q.height.val := read_of hp (ok_inj e)
  obtain ⟨lz, l17, F⟩ := R.fine
  have z16 := R.released
  have hh := R.counts.2.2.2.1
  have ex := R.exact
  have sg : s.signers.val < 2 ^ k.terms.n.val := en ▸ R.signed
  have ls : (tale s).seats.length = s.positions.val.length := by simp [tale_eq]
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, show (feud q).height = q.height.val from rfl]
  refine .step (story_bunches W s (by omega) q.height _ hp) fun z hz => .step (within_spec _ l fun j m => by have := hl j m; omega) fun t ht =>
    .test (fun c => .rich fun w ew => ?_) fun c => by simp [mt ht.1 c]
  generalize eZ : (tale s).sheaves sh.group.profile q.height.val = Z at hz lz F ew
  have total : (Z.map (·.count + 1)).sum < 2 ^ 32 := (List.sum_le_card_nsmul _ 18 fun a m => by
    obtain ⟨b, m', rfl⟩ := List.mem_map.1 m
    have := (F b m').1; omega).trans_lt (by simp; omega)
  have cl := countsOf_le Z
  rw [if_pos (ht.2 c)]
  refine .step (counts_spec W z.deref (by rwa [deref_val, hz])) fun n hn => .step (items_spec s) fun ⟨a, kits⟩ ⟨ha, hk'⟩ => .step (cells_spec q.height R) fun cells ⟨hc, c128⟩ => ?_
  rw [deref_val, hz] at hn
  refine .step (Proof.weights_spec W q n _ _ w hn (by omega) ew) fun ws hw => .step (wants_spec W R z.deref (by rw [deref_val, hz, eZ])) fun wants ⟨w1, w2⟩ => ?_
  rw [deref_val, hz] at w1 w2
  have placed (u) (m : u ∈ asked (asksK (tale s)) Z ∨ u ∈ asked (asksP (tale s)) Z) : u.2.1 < 2 ^ 55 ∧ u.2.2.1 < sh.group.profile.slots.val := by
    rcases m with m | m <;> obtain ⟨b, mb, m⟩ := List.mem_flatMap.1 m <;> obtain ⟨i, mi, m⟩ := List.mem_flatMap.1 m <;>
      exact asks_placed R (F b mb) (List.mem_range.1 mi) u (by simp [m])
  obtain ⟨b1, b2⟩ := asked_le R F
  have mem {o : List (Usize × frazil.sources.Want)} {u} (m : u ∈ o) : (u.1.val, wish u.2) ∈ wishes o := List.mem_map_of_mem m
  refine .step (expand_spec S hk wants s.sources.deref ⟨by rw [← w1] at b1; simp [wishes] at b1 ⊢; omega, fun u m => ?_⟩ ⟨by rw [← w2] at b2; simp [wishes] at b2 ⊢; omega,
    fun u m => ?_⟩ fun u m => es ▸ (placed _ (.inl (w1 ▸ mem m))).2) fun ⟨ks, ps⟩ ⟨e1, rp, e2⟩ => ?_
  · obtain ⟨u, m', rfl⟩ := List.mem_map.1 m; exact (placed _ (.inl (w1 ▸ mem m'))).1
  · obtain ⟨u, m', rfl⟩ := List.mem_map.1 m; exact (placed _ (.inr (w2 ▸ mem m'))).1
  have src (x) (m : x ∈ s.sources.deref.val) : IsSource sh.group x := (R.signers.2.2 x (by rwa [deref_val] at m)).1
  have lh : s.hashes.val.length = s.positions.val.length := by rw [← ls, ex.1, ← R.hashes.1]; simp [tale_eq]
  have seat (p) (m : p ∈ s.positions.val) := R.seats.2 (seatOf p) (List.mem_map_of_mem m)
  refine .step (numbers_spec draws_holds S H _ a.deref kits.deref s.hashes.deref src (by simp [ha]; omega) (by simp [ha, hk']) (by simp [ha, lh]) fun u m => ?_)
    fun nums hnums => .step (upto_spec kits.slice q.height (by show _ ≤ kits.val.length; simp [hk']; omega)) fun kt hkt => ?_
  · simp only [deref_val, ha, hk', List.mem_append, List.mem_map] at m
    obtain ⟨p, m, rfl⟩ | ⟨p, m, rfl⟩ := m
    · obtain ⟨_, -, -, c, -⟩ := R.item (seat p m).1 (by omega); exact c
    · obtain ⟨_, -, -, c, -⟩ := R.item (seat p m).2 (by omega); exact c
  replace hkt : kt.val = kits.val.take q.height.val := hkt
  have lc : cells.val.length = q.height.val := by simpa using congrArg List.length hc
  have lk : kt.val.length = q.height.val := by simp [hkt, hk']; omega
  rw [show (List.range q.height.val).map (fun i => ((tale s).seats[i]!.kit, (tale s).cell sh.group.profile i)) = (kt.val.map pairIn).zip (nats cells.deref.val) from
    List.ext_getElem (by simp [lc, lk]) fun i h _ => by
      have h : i < q.height.val := by simpa using h
      simp [hkt, hk', hc, seat_at s (show i < _ by omega), seatOf, -List.getElem!_eq_getElem?_getD], show (tale s).sources = s.sources.deref.val by simp [tale_eq]]
  refine via (verdicts_spec W G H _ kt cells.deref src (by simp [lc, lk]) (by simpa using c128) fun u m => ?_) (by simp) ?_
  · obtain ⟨p, m', rfl⟩ := List.mem_map.1 (hk' ▸ List.mem_of_mem_take (hkt ▸ m))
    obtain ⟨y, e, -, -, c⟩ := R.item (seat p m').2 (by omega)
    exact ⟨y, by rw [deref_val]; exact e, c rfl⟩
  rintro bits _ - ⟨rfl, lb⟩
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, case.Parts.new, bind_assoc_eq, deref_val] at e1 e2 hnums ⊢
  refine .step (masks_spec S tags_holds hk q s.signers l sg l32 fun j m => c _ (List.mem_map_of_mem m)) fun ⟨mq, mp⟩ ⟨m1, m2, m3⟩ =>
    .step (Usize.add_spec (x := 2#usize) (y := s.positions.len) (by simp; scalar_tac)) fun _ _ => .step (zeros_spec _ _ rfl k.terms.slots) fun lin hlin =>
    .step Large.defaultSix_spec fun o ho => ?_
  refine .step (add_all_spec (aes := aes) (k := k) (n := k.terms.slots.val) W R (by rw [es]) z.deref (by rw [deref_val, hz]) eZ.symm ws hw ?_ ks.val.deref bits.val.deref
    ps.val.deref nums.val.deref (v := fun i => numberPart aes k s.sources.val sh (tale s).seats[i]!.attempt (tale s).seats[i]!.kit (tale s).hashes[i]!)
    (by rw [deref_val, e1, w1]) (by rw [deref_val, e2, w2]) (by simp [lb, lk]) (by simpa using rp) (fun i hi => ?_)
    ⟨by simp [summedTo, nats], by simp [summedTo, elsK], by simp [summedTo, elsK], ⟨by simp [hlin], fun L => sum_eq_zero fun u m => by
      rw [hlin, List.getElem!_replicate _ (mem_range.1 m), SeedEngine.Proof.elK_zero, zero_mul]⟩, by simp [summedTo, elsSix, RedSix], by simp [summedTo, elsSix, RedSix],
      ho, by simp [summedTo, nats, countsOf], by simp [summedTo, nats, asked]⟩) fun x hx => ?_
  · obtain ⟨u, e, rfl⟩ := Option.map_eq_some_iff.1 ew
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [Values.elementsIn_length]
  · have ln : nums.val.val.length = s.positions.val.length := by simpa [ha, hk', lh] using congrArg List.length hnums
    refine ⟨by simp; omega, isP_val ?_⟩
    rw [deref_val, ← nats_get, hnums, getElem!_pos _ _ (by simp [ha, hk', lh]; omega)]
    simp [ha, hk', seatOf, tale_eq, show i < s.hashes.val.length by omega, show i < s.positions.val.length by omega]
  obtain ⟨-, ⟨n2, e2', hn2⟩, -⟩ := pair_get hn
  simp only [summedTo, List.take_of_length_le (show (weighed Z w).length ≤ Z.length by simp [weighed]), deref_val] at hx
  have l1 : mq.val.val.length = l.val.length := by simpa [elsK] using congrArg List.length m1
  have l2 : mp.val.val.length = l.val.length := by simpa [elsSix] using congrArg List.length m3
  simp only [uncurry_apply_pair, e2', bind_tc_ok, Parts.sheets, Parts.sheets_loop, mapM_eq_foldlM, show (0 < (countsOf Z).2) = (decide (n2 > 0#usize) = true) by
    simp [← hn2]]
  refine .last (guarded _ _ _ (fun (y : alloc.vec.Vec Sheet × Option Abort) => y.2.elim (.Ok ()) .Err) id (fun i y a => y.1.val = a ∧ a.length = i) _ _ _ (by simp)
    ⟨rfl, by simp, rfl⟩ ?_ ?_ ?_) ?_
  · rintro i it it' ⟨o, _ | _⟩ _ hi en ⟨⟩ ⟨rfl, lo⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [Parts.sheets_loop.body, en, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, if_true, sat l i hi,
      sat mq.val.deref i (by simpa [l1] using hi), sat mp.val.deref i (by simpa [l2] using hi), deref_val, nats, List.getElem_map]
    have k1 : elK mq.val.val[i.val] = (masksAt aes k (feud q) s.signers.val l.val[i.val].val).1 := by simpa [elsK, nats, hi, l1] using congrArg (·[i.val]?) m1
    have k2 : elSix mp.val.val[i.val] = (masksAt aes k (feud q) s.signers.val l.val[i.val].val).2 := by simpa [elsSix, nats, hi, l2] using congrArg (·[i.val]?) m3
    refine .map (via ?_ (fun e => (spec_ok _).2 ⟨_, rfl, rfl⟩) ?_ (rel := (· = ·)))
    · refine (k1 ▸ sheet_tracks W hk hx (fun a m => ?_) s.signers _ sg (hl _ (List.mem_map_of_mem (List.getElem_mem hi))) mq.val.val[i.val] _
        ⟨m2 _ (List.getElem_mem _), k2⟩ _ :)
      obtain ⟨b, mb, m⟩ := List.mem_flatMap.1 m
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 mb
      have f := (F _ (List.getElem_mem hj)).2
      have t := hp.numbers
      by_cases c1 : Z[j].kind = 1 <;> by_cases c3 : Z[j].kind = 3 <;> simp only [Tale.products, c1, c3, if_true, if_false, OfNat.ofNat_ne_one] at m <;> try omega
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rw [es]; omega
      · obtain ⟨_, -, -, -, -, -, q⟩ := R.kit (i := Z[j].position) (by omega); rw [List.mem_singleton.1 m, es]; exact q
      · cases m
    · rintro a _ - rfl
      dsimp only at lo ⊢
      exact .pure (spec_bind (alloc.vec.Vec.push_spec o a (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho', by simp [lo]⟩)
  · rintro i it it' ⟨o, _ | _⟩ e en ⟨⟩
    simp [Parts.sheets_loop.body, en, core.option.Option.is_none]
  · rintro it it' ⟨o, f⟩ en
    simp [Parts.sheets_loop.body, en]
  · rintro _ (a | a) ⟨⟨o, _ | _⟩, rfl, h⟩ <;> first | exact h.elim | exact (spec_ok _).2 h | exact (spec_ok _).2 h.1

end Refine.FrazilRobust.Proof.Parts
