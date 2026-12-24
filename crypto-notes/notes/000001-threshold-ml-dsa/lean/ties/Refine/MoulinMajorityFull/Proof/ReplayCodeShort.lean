import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundCode
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundEnd
import Refine.MoulinMajorityFull.Proof.ReplayCodeKept
open Common Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full Refine.MoulinMajorityFull.Coordinator.Cf
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {j : Party G} {F : coordinator.Round} {M : Round G}
namespace Cf
theorem four_short {g : _root_.MoulinMajority.Field G × ℕ → Bytes} (e : RoundAt c t F M)
    (h : ∀ k fl f, Stands t M.b.n M.b.summed fl f → M.b.fields[k]? = some f → (g (f, k)).length ≤ 2 ^ 42) :
    (M.b.fields.zipIdx.flatMap g).length ≤ 2 ^ 44 := by
  refine (Cf.flatMap_le (B := 2 ^ 42) fun y m => ?_).trans (by have := e.few; simp only [List.length_zipIdx]; omega)
  have u := List.mem_zipIdx_iff_getElem?.1 m
  obtain ⟨hk, ek⟩ := List.getElem?_eq_some_iff.1 u
  exact h y.2 _ y.1 (ek ▸ stands_at e.fields (e.fields.length_eq ▸ hk) hk) u
theorem zip_range {α β : Type} (l : List α) (g : α × ℕ → List β) : l.zipIdx.flatMap g = (List.range l.length).flatMap fun i => l[i]?.elim [] fun f => g (f, i) := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun i a _ => by simp [List.getElem?_eq_getElem (show i < l.length by simpa using a)]
theorem flat_filter {α β : Type} (p : α → Bool) (g : α → List β) : ∀ l : List α, (l.filter p).flatMap g = l.flatMap fun a => if p a then g a else []
  | [] => rfl
  | a :: l => by cases h : p a <;> simp [h, flat_filter p g l]
theorem own_len (h : QuorumFits c t) (z : t.slots ≠ 0) (e : RoundAt c t F M) (full : M.Full t) {fl f k} (st : Stands t M.b.n M.b.summed fl f) (hk : M.b.fields[k]? = some f) :
    (ownF M.b t M.m j (f, k)).length = sizeOf' ((f.sources t j).map fun _ => f.pieceAt t j) := by
  have v := st.is.2.2
  have fo := st.formal
  cases f
  case packed m =>
    simp only [ownF, Field.sources, if_true, List.flatMap_singleton, Board.given, List.length_flatMap, plen, List.map_singleton, size_cons, size_nil, Field.pieceAt,
      Form.size, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Function.comp_def]
  case deal => exact (z fo).elim
  case ciphertexts => exact fo.elim
  case batched => exact (z v.2.2.2.2.2.2).elim
  case echo nm a b x y =>
    have one (i) (m : i ∈ (Field.echo nm a b x y).sources t j) : ((pieceAt M.m i k).getD (((Field.echo nm a b x y).targets t i).idxOf j + 1) []).length = 32 := by
      obtain ⟨m1, m2⟩ := List.mem_filter.1 m
      have w := full_fills e full hk i ((senders_sub h st).subset m1)
      rw [form_on m1] at w
      generalize pieceAt M.m i k = q at w
      obtain ⟨u, ts, rfl, wt⟩ : ∃ u ts, q = u :: ts ∧ List.Forall₂ ByteBlame.Road.Fills _ ts := by cases w with | cons a b => exact ⟨_, _, rfl, b⟩
      obtain ⟨t1, t2, -⟩ := tags_fill wt
      have lt := List.idxOf_lt_length_of_mem (of_decide_eq_true m2)
      rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (t2 ▸ lt)]; exact t1 _ (List.getElem_mem _)
    show (List.flatMap _ _).length = _
    rw [List.length_flatMap, List.map_congr_left one]
    generalize (Field.echo nm a b x y).sources t j = L
    induction L with
    | nil => rfl
    | cons _ L ih => rw [List.map_cons, List.map_cons, List.sum_cons, size_cons, ih]; rfl
  all_goals simp [ownF, Field.sources, Field.targets]
variable [X : Rust.Ext]
theorem part_gives (h : QuorumFits c t) {fl m} (st : Stands t M.b.n M.b.summed fl (.packed m)) (tb : Tabled t M.b.covers fl (.packed m)) (two : m ≠ 2)
    (mem : .packed m ∈ M.b.fields) (sq : M.b.Squared t M.m) {hd : alloc.vec.Vec (alloc.vec.Vec U8)} (u : owned hd.val = heldPacked fl M.b t M.m m) :
    ∃ g ∈ fl.packing.val.gives, ∀ p j, At t p j → PartGives p (.Given g fl.packing.val.reveals hd) (M.b.given t M.m j m) := by
  obtain ⟨z, m2, m11⟩ := st.formal
  have ok := Out.packed_ok h z
  have n : m = M.b.n + 1 := st.is.2.2.2.1
  have tb := tb.2
  rw [if_neg two] at tb
  obtain ⟨-, ⟨g, eg, sh, hs, en⟩, r, sw, -⟩ := tb
  have gi := gives_is ok hs en
  have h3 : 3 ≤ m := by omega
  have sm := shown_small ok h3 m11
  have Z := Packed.sizes G t ok
  rw [heldPacked, if_neg two] at u
  generalize hx : chunks t.slots (slotOf M.b t M.m) 0 fl.packing.val.reveals.val = xs at u
  have xl : xs.length = fl.packing.val.reveals.val.length := hx ▸ chunks_length _ _
  have hl : hd.val.length = xs.length := by simpa [owned] using congrArg List.length u
  have xi (i) (h1 : i < fl.packing.val.reveals.val.length) (h2 : i < xs.length) : xs[i].length = t.slots * fl.packing.val.reveals.val[i].covers.val.length := by
    have := chunks_get (k := t.slots) (val := slotOf M.b t M.m) _ 0 i h1
    rw [hx, List.getElem?_eq_getElem h2, Option.some.injEq] at this
    simp [this]
  have xm (i) (h1 : i < fl.packing.val.reveals.val.length) (h2 : i < xs.length) (a : fl.packing.val.reveals.val[i].kind = .Mixed) :
      xs[i].length % (polysPerUnit t * t.slots) = 0 := by
    obtain ⟨d, e⟩ := (sw.each _ (List.getElem_mem h1)).2 a
    rw [xi i h1 h2, e, show t.slots * (polysPerUnit t * d) = polysPerUnit t * t.slots * d by ring]; exact Nat.mul_mod_right _ _
  have xs' : (xs.map List.length).sum = t.slots * openedIn t m := by rw [← List.length_flatten, ← hx, chunks_flat, lens_sum sw]; simp
  obtain ⟨⟨s, b⟩, es, si, -⟩ := spec_imp_exists (given_sides_spec gi.shape Z.sizes.2.1 Z.sizes.2.2.1 fl.packing.val.reveals.deref hd.deref xs (by simpa using xl) (by simp [hl, xl])
    (fun i a d => by simpa [owned, vec, List.getElem?_eq_getElem d, List.getElem?_eq_getElem (hl ▸ d : i < hd.val.length)] using congrArg (·[i]?) u)
    (fun i a d => by simpa using xi i (xl ▸ d) d) (fun i a d q => xm i (xl ▸ d) d (by simpa using q)) (by omega))
  rw [Plan.deref_val] at si
  refine ⟨g, eg, fun p j hp => ?_⟩
  have sg := (sides_given (x := M.m) (j := j) ok h3 m11 sw n.symm (fun e => ⟨e ▸ mem, sq⟩) (mem_olds.1 (at_mem hp))).1
  rw [hx, at_idx hp] at sg
  have l3 := sidesL_len t.slots _ xs xl _ le_rfl
  have dv := sidesL_fst_dvd t.slots _ xs xl (fun i a => xi i (xl ▸ a) a ▸ Dvd.intro _ rfl) _ le_rfl
  rw [List.take_length, ← xl, List.take_length] at l3 dv
  generalize sidesL t.slots fl.packing.val.reveals.val xs = S at si sg l3 dv
  obtain ⟨v0, v1, v2, ev⟩ := List.length_eq_three.1 s.property
  obtain ⟨s1, s2⟩ := si
  rw [ev] at s1 s2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at s1
  have e0 : s.val[0]! = v0 := by rw [ev]; rfl
  have e1 : s.val[1]! = v1 := by rw [ev]; rfl
  have n0 : v0.val.length = S.1.length := by rw [← s1.1, List.length_map]
  have n1 : v1.val.length = S.2.1.length := by rw [← s1.2.1, List.length_map]
  obtain ⟨w, ew, hw⟩ := spec_imp_exists (given_part_spec ok gi s p (by have := at_lt hp; rwa [Task.partyList, Finset.length_sort] at this)
    (e0 ▸ s2 v0 (by simp)) (e1 ▸ s2 v1 (by simp)) (by rw [e0, n0]; exact Nat.mod_eq_zero_of_dvd dv) (by rw [e0]; omega) (by rw [e1]; omega))
  refine ⟨s, b, w, es, ew, hw.trans ?_⟩
  rw [← sg, e0, e1, show v0.val.map fpLaws.val = S.1 from s1.1, show v1.val.map fpLaws.val = S.2.1 from s1.2.1]; rfl
omit X in
theorem own_idle (h : QuorumFits c t) (z : t.slots ≠ 0) (e : RoundIs c t F M) (u : j ∉ M.b.readers t) (hj : j ∈ t.partyList) : M.b.own t M.m j = [] := by
  rw [Out.readers_eq, Out.after_olds h] at u
  split_ifs at u with lk
  swap; · exact (u hj).elim
  have : M.b.fields = [.echo "locked" t.partyList (holders t true)] := by
    obtain ⟨a, b, x, y, m⟩ := lk
    rw [e.shape, if_pos z] at m ⊢
    obtain ⟨-, v⟩ := h.batch
    generalize M.b.n = n at m ⊢
    clear e u
    rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | exact (z rfl).elim | skip
    rcases lt_or_ge n 18 with lt | ge
    · interval_cases n <;> first | rfl | (simp [Task.rounds] at m)
    · rw [List.getD_eq_default _ _ (by simpa [Task.rounds] using ge)] at m; cases m
  rw [Board.own, this]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, if_true, List.append_nil, List.flatMap_eq_nil_iff]
  intro i m
  exact (u (List.mem_of_mem_erase (of_decide_eq_true (List.mem_filter.1 m).2))).elim
end Cf
variable [X : Rust.Ext]
theorem replied_of (h : QuorumFits c t) (e : RoundIs c t F M) (full : M.Full t) (word : M.b.Worded t) {n y rs} (hr : F.replies n = ok (.Ok (y, rs))) :
    Replied c t F M y rs.val := by
  have u := replies_at h e.code (full_code full) (worded_code word) n
  rw [hr, spec_ok] at u
  split_ifs at u with sq
  swap; · obtain ⟨_, u⟩ := u; cases u
  obtain ⟨_, _, ⟨⟩, a2, a3, a4, a5⟩ := u
  have l := e.code.fields.length_eq
  have fo := formal_of e.code
  have cm := a2.trans (common_code h e full)
  have at' {i} (hi : i < F.fields.val.length) : ∃ f, M.code.b.fields[i]? = some f ∧ Stands t M.code.b.n M.code.b.summed F.fields.val[i] f ∧
      Tabled t M.code.b.covers F.fields.val[i] f ∧ ∃ v ∈ y.held.val[i]?, owned v.val = heldC F.fields.val M.code.b t M.code.m (f, i) := by
    refine ⟨_, List.getElem?_eq_getElem (l ▸ hi), stands_at e.code.fields hi (l ▸ hi), (List.forall₂_iff_get.1 e.code.tabled).2 i hi (l ▸ hi), ?_⟩
    have := congrArg (·[i]?) a3
    simpa [List.getElem?_zipIdx, List.getElem?_eq_getElem (l ▸ hi : i < M.code.b.fields.length)] using this
  refine ⟨⟨cm, by rw [← cm, bytes_length]; exact a4⟩, fun k hk => ?_, fun z n2 => ⟨fun i => F.fields.val[i]?.elim .Listed routeOf,
    fun i j => M.code.b.fields[i]?.elim [] fun f => ownF M.code.b t M.code.m j (f, i), ⟨l ▸ e.code.few, ⟨by simpa using congrArg List.length a5, olds_le h⟩,
      fun i hi => by rw [Out.route, List.getElem?_eq_getElem hi]; rfl, fun i hi p j hp => ?_, fun p j hp r m => ?_, fun i hi g => ?_⟩, fun j hj => ?_⟩⟩
  · rw [← told_code h e] at hk
    obtain ⟨lt, P, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hk
    obtain ⟨f, ef, -, -, v, ev, hv⟩ := at' (l ▸ lt)
    refine ⟨v, ev, hv.trans ?_⟩
    rw [Board.cargo, held_code h e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, ef]
    rw [(List.getElem?_eq_some_iff.1 ef).2] at P
    cases f <;> first | (simp only [Option.map_some, Nat.zero_add]; rfl) | cases P
  · obtain ⟨f, ef, st, -⟩ := at' hi
    obtain ⟨v, ev, sv, -⟩ := spec_imp_exists (Out.private_in h st hp)
    have := sv.2.1 ▸ private_le h st hp
    obtain ⟨z', ez, hz⟩ := spec_imp_exists (Out.len' h.wide v.deref (by simpa using sv.1) (by rw [Plan.deref_val]; omega))
    exact ⟨v, z', ev, ez, by rw [hz, Plan.deref_val, sv.2.1, ef]; exact (own_len h z e.code (full_code full) st ef).symm⟩
  · have w := congrArg (·[p.val]?) a5
    simp only [List.getElem?_map, Option.mem_def.1 m, show t.partyList[p.val]? = some j from hp, Option.map_some, Option.some.injEq] at w
    have o : bytes r.private.val = M.code.b.own t M.code.m j := by
      split_ifs at w with q
      · exact congrArg (·.2.1) w
      · rw [own_code h e full, own_idle h z e (readers_code (M := M) ▸ q) (at_mem hp)]; exact congrArg (·.2.1) w
    have sh : (M.code.b.own t M.code.m j).length ≤ 2 ^ 44 := by
      rw [own_eq fo]
      exact four_short e.code fun k fl f st u => ownF_le e.code (full_code full) st h u fun w x q => by subst q; exact (z st.is.2.2.2.2.2.2.2.2).elim
    exact ⟨by rw [o, own_eq fo, zip_range, l]; rfl, by rw [← bytes_length, o]; exact sh⟩
  · obtain ⟨f, ef, st, tb, v, ev, hv⟩ := at' hi
    rw [List.getElem?_eq_getElem hi, Option.elim_some] at g
    have ro := (Out.route _).symm.trans (route_of st.is)
    rw [g] at ro
    obtain ⟨m, rfl, two⟩ : ∃ m, f = .packed m ∧ m ≠ 2 := by
      have := st.formal
      cases f <;> first | exact this.elim | (simp only [routeFor, Result.ok.injEq] at ro; first | cases ro | (split_ifs at ro; exact ⟨_, rfl, ‹_›⟩) | (split_ifs at ro))
    rw [heldC, List.getElem?_eq_getElem hi] at hv
    obtain ⟨x, ex, pg⟩ := part_gives (M := M.code) h st tb two (List.mem_of_getElem? ef) sq hv
    exact ⟨v, ev, x, ex, fun p j hp => by rw [ef]; simpa [ownF, Field.sources] using pg p j hp⟩
  · rw [← own_code h e full, own_eq fo, zip_range, Rc.bareOf, ← List.flatMap_def, flat_filter, l]
    refine List.flatMap_congr fun i m => ?_
    obtain ⟨f, ef, st, -⟩ := at' (l ▸ List.mem_range.1 m)
    have ro := (Out.route _).symm.trans (route_of st.is)
    rw [Result.ok.injEq] at ro
    rw [List.getElem?_eq_getElem (l ▸ List.mem_range.1 m), ef, Option.elim_some, ro]
    cases f
    case toCoordinator => cases M.code.b.summed <;> rfl
    case packed m => by_cases q : m = 2 <;> simp only [routeFor, q, if_true, if_false] <;> rfl
    all_goals rfl
end Refine.MoulinMajorityFull.Coordinator
