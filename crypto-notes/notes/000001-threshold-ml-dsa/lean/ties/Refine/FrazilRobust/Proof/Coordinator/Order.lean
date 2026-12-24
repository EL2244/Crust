import Refine.FrazilRobust.Proof.Coordinator.Calls
import Refine.Mldsa.Proof.Hash
/-! # The calls that start work -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem sat_sub_val (a c : Usize) : ∃ r, core.num.Usize.saturating_sub a c = r ∧ r.val = a.val - c.val := by
  refine ⟨_, rfl, ?_⟩
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  rw [usize_mk_val _ (by have := a.hBounds; scalar_tac)]; omega
omit X in
theorem max_spec (x y : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = max x.val y.val ⦄ := by
  step with core.cmp.Ord.max.trait_default_Usize.spec as ⟨r, hr⟩
  rw [hr]; simp only [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
omit X in
theorem held_spec (W : Words64) (f : Fields C O) (j : Usize) (hj : j.val < 32) :
    Coordinator.held C j ⦃ r => r.val = O.batches.countP (crew ·.1.source |>.testBit j.val) ⦄ := by
  unfold Coordinator.held Coordinator.held_loop
  have := C.batches.property
  refine over_loop O.batches _ (fun k (n : Usize) => n.val = k.countP (crew ·.1.source |>.testBit j.val)) _ _ _ (by simp [← f.batches]) rfl ?_ ?_
  · intro i it it' n hi e hn
    have hi' : i.val < C.batches.val.length := by simpa [← f.batches] using hi
    have : n.val ≤ i.val := hn ▸ List.countP_le_length.trans (List.length_take_le ..)
    simp only [Coordinator.held_loop.body, e, bind_tc_ok, items.Source.preparers, Std.lift]
    step as ⟨s, u, v, hs⟩
    have es : O.batches[i.val].1 = s := by rw [← map_at f.batches _ hi', ← hs]
    refine spec_bind (Usize.ShiftRight_spec _ _ (by rw [show System.Platform.numBits = 64 from W]; omega)) fun y hy => ?_
    have b : (y &&& 1#usize).val = ((crew s.source).testBit j.val).toNat := by
      rw [UScalar.val_and, hy.1, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow, show (UScalar.cast .Usize s.source.birth.preparers).val = crew s.source by
        unfold crew; scalar_tac]
      exact Nat.and_one_is_mod _
    have := Bool.toNat_le ((crew s.source).testBit j.val)
    step as ⟨m, hm⟩
    refine ⟨_, rfl, ?_⟩
    rw [hm, hn, b, List.countP_append, List.countP_singleton, es]
    cases (crew s.source).testBit j.val <;> rfl
  · intro it it' n e hn
    simp only [Coordinator.held_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hn⟩
omit X in
theorem room_spec (W : Words64) (f : Fields C O) (all : Slice Usize) {U} (h : nats all.val = rising U) :
    Coordinator.room C all ⦃ r => (r = true ↔ ∀ j ∈ rising U, O.batches.countP (crew ·.1.source |>.testBit j) < 64) ⦄ := by
  have : party.MOST_HELD.val = 64 := by simp [party.MOST_HELD]
  unfold Coordinator.room Coordinator.room_loop
  refine over_loop (rising U) _ (fun k (b : Bool) => b = true ↔ ∀ j ∈ k, O.batches.countP (crew ·.1.source |>.testBit j) < 64) _ _ _ (by simp [← h])
    (by simp) ?_ ?_
  · intro i it it' b hi e hb
    have hi' : i.val < all.val.length := by simpa [← h] using hi
    simp only [Coordinator.room_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have ej : j.val = (rising U)[i.val] := hj ▸ map_at h _ hi'
    step with held_spec W f j (ej ▸ (mem_rising.1 (List.getElem_mem _)).1) as ⟨n, hn⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.forall_mem_append, List.forall_mem_singleton, ← hb, ← ej, ← hn, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr_right fun _ => by scalar_tac
  · intro it it' b e hb
    simp only [Coordinator.room_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hb⟩
omit X in
theorem three_at (a b c : Usize) (h) : Array.index_usize (Array.make 3#usize [a, b, c] h) 0#usize = ok a ∧
    Array.index_usize (Array.make 3#usize [a, b, c] h) 1#usize = ok b ∧ Array.index_usize (Array.make 3#usize [a, b, c] h) 2#usize = ok c := by
  simp [Array.index_usize]
omit X in
theorem most_at : Array.index_usize frazil.items.MOST 0#usize = ok 128#usize ∧ Array.index_usize frazil.items.MOST 1#usize = ok 512#usize ∧
    Array.index_usize frazil.items.MOST 2#usize = ok 128#usize := by simp [Array.index_usize, frazil.items.MOST]
theorem order_spec (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) (n : Usize) (short : Bool) :
    Coordinator.order C n short ⦃ r => Matches (fun a y => (a.1, a.2.val) = y) r (O.order g n.val short) ⦄ := by
  have f := h.fields; have := G.sizes; have M := G.max; have sc := fit.fixed.2.2.2.2.1
  unfold Coordinator.order Office.order
  step with active_any G h fit room as ⟨i, hi⟩
  simp only [Std.lift, bind_tc_ok, most_at, three_at]
  have eU : (C.choice.preparers &&& i).val = O.choice.preparers.val &&& O.active g := by rw [UScalar.val_and, hi, f.choice]
  rw [← eU, ← f.choice, ← f.schedule] at *
  generalize C.choice.preparers &&& i = U at *
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ C.choice.audited.val < n.val ∧ n.val ≤ 128 ∧
    ∀ j ∈ rising U.val, O.batches.countP (crew ·.1.source |>.testBit j) < 64) ?_ fun sizes hz => ?_
  · split
    swap; · exact (spec_ok _).2 ⟨nofun, fun k => by scalar_tac⟩
    split
    swap; · exact (spec_ok _).2 ⟨nofun, fun k => by scalar_tac⟩
    step with members_spec as ⟨v, hv⟩
    exact spec_mono (room_spec G.words f v.deref (by rwa [deref_val])) fun b k => k.trans ⟨fun c => ⟨by scalar_tac, by scalar_tac, c⟩, fun c => c.2.2⟩
  step with busy_spec h as ⟨b, hb⟩
  have no : ∀ {c : Prop} {x : Except Abort (items.Order × ℕ)}, ¬ c → ok (core.result.Result.Err Abort.Order) ⦃ r =>
      Matches (fun (a : items.Order × U32) y => (a.1, a.2.val) = y) r (need c .Order >>= fun _ => x) ⦄ := fun k => by rw [need, if_neg k, spec_ok]; rfl
  split
  · exact no fun k => k.1 (hb.1 ‹_›)
  have idle := mt hb.2 ‹_›
  step with ones_spec as ⟨m, hm, _⟩
  rw [h.fixed.1]
  split
  · exact no fun k => by scalar_tac
  split
  swap; · exact no fun k => ‹¬ _› (hz.2 k.2.2)
  obtain ⟨z1, z2, z3⟩ := hz.1 ‹_›
  have s := free_st G h fit room idle
  rw [need, if_pos ⟨idle, by scalar_tac, z1, z2, z3⟩]
  step with ones_spec as ⟨m', hm', _⟩
  have em : (UScalar.cast .Usize m').val = card U.val := by scalar_tac
  have : g.profile.t.val ≤ card U.val := by scalar_tac
  step as ⟨i5, hi5⟩
  step as ⟨κ, hκ⟩
  step with pick_spec s as ⟨S, hS⟩
  step with usable_spec s 0#usize (by simp) as ⟨u, hu⟩
  step with usable_spec s 1#usize (by simp) as ⟨v, hv⟩
  step with usable_spec s 2#usize (by simp) as ⟨w, hw⟩
  have few : ∀ (k : ℕ) (x : alloc.vec.Vec Name), k < 3 → x.val.map ident = O.usable k S.val → x.len.val = (O.usable k S.val).length ∧ x.len.val < 2 ^ 40 :=
    fun k x hk e => by
      have := (List.sublist_flatten_of_mem (List.getElem_mem (l := O.free) (fit.stock.1 ▸ hk))).length_le
      have := List.length_filter_le (fun x => S.val &&& O.left x = S.val) O.free[k]!
      have := room.2
      rw [getElem!_pos _ k (fit.stock.1 ▸ hk)] at *
      refine ⟨by simp [← e], ?_⟩
      rw [show x.len.val = (O.usable k S.val).length by simp [← e], Office.usable, getElem!_pos _ k (fit.stock.1 ▸ hk)]; omega
  obtain ⟨a0, b0⟩ := few 0 u (by omega) hu
  obtain ⟨a1, b1⟩ := few 1 v (by omega) hv
  obtain ⟨a2, b2⟩ := few 2 w (by omega) hw
  unfold Scheduled at sc
  step as ⟨i9, h9⟩
  step as ⟨i11, h11⟩
  step as ⟨i12, h12⟩
  obtain ⟨used, e, hused⟩ := sat_sub_val i12 C.schedule.least
  simp only [e]
  have : used.val < 2 ^ 41 := by omega
  step as ⟨i13, h13⟩
  step as ⟨i14, h14⟩
  have : i13.val * i14.val ≤ 2 ^ 44 * 32 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i15, h15⟩
  step with core.num.Usize.div_ceil_spec i15 8#usize (by simp) as ⟨i16, h16⟩
  step as ⟨i17, h17⟩
  obtain ⟨kits, e, hkits⟩ := sat_sub_val i17 v.len
  simp only [e]
  step with core.num.Usize.div_ceil_spec kits κ (by omega) as ⟨i19, h19⟩
  have : i19.val * κ.val ≤ kits.val + κ.val - 1 := h19 ▸ Nat.div_mul_le_self ..
  have : kits.val < 2 ^ 51 := by omega
  have := ‹m'.val ≤ 32›
  have : κ.val ≤ 32 := by omega
  have : i19.val * κ.val ≤ Usize.max := by omega
  step as ⟨i20, h20⟩
  step as ⟨i22, h22⟩
  have : i22.val * κ.val ≤ 512 := h22 ▸ Nat.div_mul_le_self ..
  have : i22.val * κ.val ≤ Usize.max := by omega
  step as ⟨i23, h23⟩
  step with min_spec as ⟨k1, hk1⟩
  step as ⟨i24, h24⟩
  step with core.num.Usize.div_ceil_spec i24 8#usize (by simp) as ⟨i25, h25⟩
  step with max_spec as ⟨i26, h26⟩
  obtain ⟨i28, e, h28⟩ := sat_sub_val i26 w.len
  simp only [e]
  step with min_spec as ⟨coins, hcoins⟩
  refine spec_bind (((orders_holds G.words).2.2 _).2) fun y hy => ?_
  rw [if_pos (hy.2 ⟨z2, by dsimp only; omega, by simp at hcoins ⊢; omega, by dsimp only; omega⟩), spec_ok]
  refine Prod.ext ?_ rfl
  have z : salted (zeros 32) = Array.repeat 32#usize 0#u8 := Std.Array.ext _ _ (bytes_inj.1
    ((epsilon_spec (p := fun x : Array U8 32#usize => bytes x.val = zeros 32) ⟨Array.repeat 32#usize 0#u8, by simp [zeros, bytes, byte]⟩).trans
      (by simp [zeros, bytes, byte])))
  simp only [z, word_self, ceilDiv, ← hS, ← a0, ← a1, ← a2, ← em, ← hi5, ← hκ, ← h9, ← h11, ← h12, ← hused]
  congr 1
  · exact word_of (by rw [hk1, h20, h19, hkits, h17, h16, h15, h13, h14, h23, h22])
  · exact word_of (by rw [hcoins, h28, h26, h25, h24])
theorem St.sign (h : St g t B R a β C O E) (b : Bool) : St g t B R a β { C with signing := b } { O with signing := b } E :=
  h.move { h.fields with signing := rfl } { h.inv with }
theorem resume_spec (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) :
    Coordinator.resume C ⦃ r C' => Turned' g t B C (O.resume g) r C' ⦄ := by
  have f := h.fields
  unfold Coordinator.resume Office.resume
  step with busy_spec h as ⟨b, hb⟩
  split
  · rw [need, if_neg fun k => k.1 (hb.1 ‹_›)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have idle := mt hb.2 ‹_›
  have s := free_st G h fit room idle
  have go : O.task.isSome ∨ O.docket ≠ [] → (do let (u, C') ← Coordinator.next { C with signing := true }; ok (core.result.Result.Ok u, C')) ⦃ r C' =>
      Turned' g t B C ((fun _ => { O with signing := true }.next g) <$> need (¬ O.Busy ∧ (O.task.isSome ∨ O.docket ≠ [])) .Order) r C' ⦄ := fun k => by
    step with next_spec (s.sign true) (by omega) as ⟨u, C', e⟩
    rw [need, if_pos ⟨idle, k⟩]
    exact ⟨e.1, e.2.1, e.2.2.2, e.2.2.1⟩
  by_cases c : C.task.isNone = true
  swap; · simp only [c, Bool.false_eq_true, ↓reduceIte]; exact go (.inl (by rw [← f.task]; revert c; cases C.task <;> simp))
  simp only [c, ↓reduceIte]
  step as ⟨y, hy⟩
  split
  · rw [need, if_neg fun k => k.2.elim (by rw [← f.task]; revert c; cases C.task <;> simp)
      fun c => c (f.docket ▸ List.isEmpty_iff.1 (hy.symm.trans ‹_›))]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  · exact go (.inr fun c => ‹¬ y = true› (by rw [hy, f.docket, c]; rfl))
theorem read_h (M : Common.Bytes) (n : ℕ) : Mldsa.read (Fips204.Keccak.shake256 M) 0 n = Fips204.real.h M n := by
  simp only [Mldsa.read, Fips204.Xof.h, Fips204.real, Nat.zero_add]
theorem starts_spec : Starts' := fun aes hs g t B C O h fit room => by
  have G : Ground g t := ⟨⟨aes, hs⟩, fit.fixed.1, fit.fixed.2.1, fit.fixed.2.2.1⟩
  have f := h.fields
  refine ⟨fun n short => ⟨order_spec G h fit room n short, ?_⟩, resume_spec G h fit room, fun ctx M => ?_, ?_⟩
  · unfold Coordinator.prepare Office.prepare
    refine spec_bind (order_spec G h fit room n short) fun r hr => ?_
    rcases e : O.order g n.val short with x | ⟨o, U⟩ <;> rw [e] at hr
    · rw [matches_err' hr]; simp [Turned', Functor.map, Except.map]
    obtain ⟨⟨o, U⟩, rfl, ⟨⟩⟩ := matches_ok' hr
    simp only [Office.order, need] at e
    split at e
    swap; · cases e
    rename_i c
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at e
    have s := free_st G h fit room c.1
    simp only [SeedEngineFirm.Proof.branch_ok, bind_tc_ok, uncurry_apply_pair, Std.lift]
    step with owe_abandon_spec (s.sign false) (by omega) U as ⟨C1, h1⟩
    step with send_spec (w := .salts o U.val) h1 (by omega) (.Salts o U) U letter.SALT _ ⟨rfl, rfl⟩ ⟨rfl, by simp⟩
      (e.2 ▸ Nat.and_le_right.trans_lt (ldiff_lt (unnamed_lt ..) _)) (by simp [kind_SALT, Answered]) (fills_one _ (.new U8) (by simp)).2
      (by rintro _ _ ⟨⟩; rw [← e.1, word_self]; exact ⟨c.2.2.1, c.2.2.2.1⟩) as ⟨u, C2, k⟩
    rw [(fills_one 0 (.new U8) (by simp)).1, kind_SALT] at k
    exact ⟨k.1, k.2.1, k.2.2.2, k.2.2.1⟩
  · unfold Coordinator.begin frazil.key.Group.impl.tr
    rw [bind_tc_ok]
    step with Mldsa.mu_spec as ⟨o, ho, ho'⟩
    rcases o with _ | μ
    · rw [need, if_neg (by simpa using mt ho.2 nofun)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [need, if_pos (ho.1 rfl)]
    have e := ho' μ rfl
    rw [h.fixed.1] at e
    rw [show Mldsa.read (Fips204.Keccak.shake256 (bytes g.tr.val ++ (le 1 0 ++ le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val))) 0 64 = bytes μ.val
      from (read_h _ 64).trans e.symm]
    dsimp only
    step with busy_spec h as ⟨b, hb⟩
    simp only [Bind.bind, Except.bind]
    split
    · rw [Office.resume, need, if_neg fun k => k.1 (hb.1 ‹_›)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    refine spec_mono (resume_spec G (O := { O with task := some (bytes μ.val) }) (h.move { f with task := rfl } rfl h.work) { fit with
      work := ⟨fit.work.1, fit.work.2.1, fit.work.2.2.1, by simp, fit.work.2.2.2.2⟩ } room) ?_
    rintro ⟨r, C'⟩ k
    rw [Office.resume, need, if_pos ⟨mt hb.2 ‹_›, .inl rfl⟩] at k ⊢
    revert k; cases r <;> exact id
  · by_cases c : O.work = .none
    · obtain ⟨s, k⟩ := rest_st G h fit room c
      refine spec_mono (rest_spec s (by omega)) fun ⟨l, C'⟩ ⟨e, s'⟩ => ⟨e, s'.is, s'.inv.fit (k.imp id fun b => ?_), s'.roster⟩
      rw [Office.rest, if_neg (by simp [c])]
      refine List.foldlRecOn (motive := fun x : Office × _ => x.1.broken) _ _ b fun _ k _ _ => k
    · have j := mt (job_none h.work.1).1 c
      have := G.sizes; have := room.1 O.number (by simp); have := f.number
      unfold Coordinator.rest Office.rest
      step with active_any G h fit room as ⟨i, hi⟩
      step with members_spec as ⟨v, hv⟩
      refine spec_bind (Pₘ := fun x => x = (C.job, false)) (by split <;> simp_all) ?_
      rintro _ rfl
      simp only [uncurry_apply_pair, Bool.false_eq_true, if_false, bind_tc_ok, if_pos c]
      refine spec_bind (Pₘ := fun x => x = (C, .new _)) ?_ ?_
      · unfold Coordinator.rest_loop
        refine index_loop _ (fun _ x => x = (C, .new _)) _ _ _ _ le_rfl rfl (fun i _ _ _ k => by simp at k) ?_
        rintro it it' _ e rfl
        simp only [Coordinator.rest_loop.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, rfl⟩
      rintro _ rfl
      simp only [uncurry_apply_pair]
      step as ⟨z, hz⟩
      step as ⟨m, hm⟩
      obtain rfl : m = C.number := UScalar.eq_of_val_eq (by rw [hm, hz]; rfl)
      exact ⟨by simp [lettersIn, f.number], h, fit, rfl⟩

end Refine.FrazilRobust.Proof.Bureau
