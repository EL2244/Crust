import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundPack
open Refine.MoulinMajorityFull.Coordinator.Out _root_.Rust MoulinMajority moulin_majority_full.coordinator
open moulin_majority_full.coordinator moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {F : coordinator.Round} {M : Round G} {b : Board G} {x : ByteBlame.Parts G}

theorem stands_at {l : List wire.Field} {fs : List (MoulinMajority.Field G)} (e : List.Forall₂ (Stands t n kept) l fs) {k} (a : k < l.length) (d : k < fs.length) :
    Stands t n kept l[k] fs[k] := (List.forall₂_iff_get.1 e).2 k a d
theorem sent_len (h : QuorumFits c t) (e : Stands t n kept fl f) {p} (hp : At t p j) {β : Type} {k : Usize → Result β} {P : β → Prop}
    (u : ∀ z : Usize, z.val = sizeOf' (sentForm (bareLink t n j) j f) → k z ⦃ P ⦄) :
    (do let v ← fl.sent_in c p; let z ← wire.len v.deref; k z) ⦃ P ⦄ := by
  step with Out.sent_in h e hp as ⟨v, sv, hv, _⟩
  have := form_long h e (at_mem hp)
  step with Out.len' h.wide v.deref (by simpa using hv.1) (by rw [Plan.deref_val, hv.2.1]; omega) as ⟨z, ez⟩
  exact u z (by simpa [hv.2.1] using ez)

theorem idle_parts (h : ¬ b.Awaits t j) : (b.parts t j []).isSome := by
  have : b.fields.flatMap (sentForm (bareLink t b.n j) j) = [] := List.flatMap_eq_nil_iff.2 fun f m => form_off fun u => h ⟨f, m, u⟩
  rw [parts_eq, this]; rfl
theorem new_piece (j : Party G) (k : ℕ) : (pieceAt (Round.new t b).m j k).flatten = [] := by
  simp [pieceAt, Round.m, Round.new]
theorem gathered_new (h : QuorumFits c t) (e : Stands t b.n b.summed fl f) (own : alloc.vec.Vec U8) (w : Added f → bytes own.val = b.word) (s : Usize)
    (hs : s.val = t.partyList.length) (k : ℕ) (q : ∀ m, f ≠ .packed m) : Gathered.new fl own s ⦃ g => GatheredIs t (.new t b) k g f ⦄ := by
  have z (s : List (Party G)) (x) : (s.map fun j => MoulinMajority.unpack x ((pieceAt (Round.new t b).m j k).headD [])).sum = 0 :=
    List.sum_eq_zero fun y m => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      have := new_piece (t := t) (b := b) j k
      generalize pieceAt _ j k = q at this ⊢
      cases q <;> simp_all [unpack_nil]
  have entries : (do let v ← alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) s
                     ok (Gathered.Entries v)) ⦃ g => ∃ v, g = .Entries v ∧ owned v.val = t.partyList.map fun j => (pieceAt (Round.new t b).m j k).flatten ⦄ := by
    step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) s (Code.vec_clone _) as ⟨v, ev, _⟩
    exact ⟨v, rfl, by simp [ev, owned, new_piece, hs]⟩
  have sums {s : List (Party G)} {x} (v : VecsAre fl.entry x) (four : Short 4 fl.entry.val) : (do
      let w ← Gathered.new_loop0 ⟨0#usize, fl.entry.len⟩ fl.entry (alloc.vec.Vec.new _); ok (Gathered.Sums w))
      ⦃ g => ∃ v, g = .Sums v ∧ SumsAre v.val x (s.map fun j => MoulinMajority.unpack x ((pieceAt (Round.new t b).m j k).headD [])).sum ⦄ := by
    step with zeros_spec v four as ⟨w, ew⟩
    exact ⟨w, rfl, z s x ▸ ew⟩
  have v := e.is.2.2
  unfold Gathered.new
  rw [route_of e.is, bind_tc_ok]
  cases f <;> simp only [GatheredIs, routeFor, show (Round.new t b).b = b from rfl] at v ⊢
  case sum => exact sums v.2.1 e.four
  case toCoordinator => cases b.summed; exacts [entries, sums v.2.1 e.four]
  case word | image =>
    simp only [Std.lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp [owned, alloc.slice.Slice.into_vec, Code.vec_mk_val, Array.make, ← w trivial]⟩
  case packed => exact (q _ rfl).elim
  all_goals exact entries
variable [X : MoulinMajority.Rust.Ext]
theorem round_new_spec {a : alloc.sync.Arc quorum.Quorum} (h : QuorumFits a.val t) (fields : alloc.vec.Vec wire.Field) (data : alloc.vec.Vec (alloc.vec.Vec U8))
    (e : List.Forall₂ (Stands t b.n b.summed) fields.val b.fields) (few : b.fields.length ≤ 4) (some' : ∃ j ∈ t.parties, b.Awaits t j)
    (word : ∀ k f, b.fields[k]? = some f → Added f → (owned data.val).getD k [] = b.word)
    (sums : ∀ k m, b.fields[k]? = some (.packed m) → m ≠ 2 → (owned data.val).getD k [] = b.sums)
    (tb : List.Forall₂ (Tabled t b.covers) fields.val b.fields) (rd : Read t fields.val b.fields)
    (once : ∀ (k k' : ℕ) m m', b.fields[k]? = some (.packed m) → b.fields[k']? = some (.packed m') → k = k') :
    coordinator.Round.new fields data a ⦃ F => (RoundAt a.val t F (.new t b) ∧ F.fields = fields) ∧ ∀ j ∈ t.parties, ¬ b.Awaits t j → (b.parts t j []).isSome ⦄ := by
  have l := e.length_eq
  have le := olds_le h
  have g : Round.new_loop0 ⟨0#usize, fields.len⟩ fields data a (alloc.vec.Vec.new _) ⦃ r => r.val.length = b.fields.length ∧
      ∀ k g f, r.val[k]? = some g → b.fields[k]? = some f → GatheredIs t (.new t b) k g f ⦄ := by
    unfold Round.new_loop0
    refine span_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec Gathered) => r.2.val.length = k ∧
      (∀ i, k ≤ i → (owned r.1.val).getD i [] = (owned data.val).getD i []) ∧
      ∀ k g f, r.2.val[k]? = some g → b.fields[k]? = some f → GatheredIs t (.new t b) k g f) _ _ _ _ (by simp) (by simp)
      (fun k it it' ⟨y, r⟩ _ hk en ⟨i1, i2, i3⟩ => ?_) fun it ⟨y, r⟩ en I => ?_
    · simp only [Round.new_loop0.body, en, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      dsimp only at i1 i2 i3
      have hk : k.val < b.fields.length := by simpa [l] using hk
      have : (if k < y.len then do
            let (v, back) ← y.index_mut_usize k
            ok (back (alloc.vec.Vec.new U8), v)
          else ok (y, alloc.vec.Vec.new U8)) ⦃ y' own => bytes own.val = (owned y.val).getD k.val [] ∧
            ∀ i, k.val + 1 ≤ i → (owned y'.val).getD i [] = (owned y.val).getD i [] ⦄ := by
        split
        · step as ⟨v, back, ev, eb⟩
          have : k.val < y.val.length := by scalar_tac
          exact ⟨by simp [ev, owned, this], fun i hi => by simp [eb, owned, List.getElem?_set, show k.val ≠ i by omega]⟩
        · have : y.val.length ≤ k.val := by scalar_tac
          exact (spec_ok _).2 ⟨by simp [owned, this], fun _ _ => rfl⟩
      step with this as ⟨y', own, e1, e2⟩
      step as ⟨fl, efl⟩
      step with quorum_len h as ⟨s, es⟩
      have gn : Gathered.new fl own s ⦃ g => GatheredIs t (.new t b) k.val g b.fields[k.val] ⦄ := by
        have st := efl ▸ stands_at e (by omega) hk
        have fk := List.getElem?_eq_getElem hk
        by_cases q : ∃ m, b.fields[k.val] = .packed m
        · obtain ⟨m, q⟩ := q
          have tk := (List.forall₂_iff_get.1 tb).2 k.val (by omega) hk
          simp only [List.get_eq_getElem, ← efl] at tk
          rw [q] at st tk fk ⊢
          exact new_packed h st tk (List.mem_of_getElem? fk) own (fun u => by rw [e1, i2 _ le_rfl]; exact sums _ _ fk u) s
        · exact gathered_new h st own (fun u => by rw [e1, i2 _ le_rfl]; exact word _ _ fk u) s es k.val (not_exists.1 q)
      step with gn as ⟨g, eg⟩
      step as ⟨r', er⟩
      refine ⟨by simp [er, i1], fun i hi => (e2 i hi).trans (i2 i (by omega)), fun i g' f a d => ?_⟩
      rw [er, List.getElem?_append] at a
      split at a
      · exact i3 i g' f a d
      · obtain rfl : i = k.val := by have := (List.getElem?_eq_some_iff.1 a).1; simp at this; omega
        rw [List.getElem?_eq_getElem hk] at d
        simp only [i1, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at a d
        exact a ▸ d ▸ eg
    · simp only [Round.new_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨by simpa [l] using I.1, I.2.2⟩
  unfold coordinator.Round.new
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with g as ⟨gs, g1, g2⟩
  step with Out.senders h fields.deref (by simpa using e) as ⟨sd, es⟩
  obtain ⟨j, -, f, m, u⟩ := id some'
  replace es := es f m (List.ne_nil_of_mem u)
  step with quorum_places_spec h.is (Out.small h) sd as ⟨r, er, _⟩
  have r0 : r.start.val = 0 := by
    have := (es j).2 ⟨f, m, u⟩
    rw [er]; cases sd <;> first | rfl | simp [sideParties, Out.news h] at this
  step with quorum_len h as ⟨s, hs⟩
  have tk : Round.new_loop1 ⟨0#usize, s⟩ r (alloc.vec.Vec.new _) ⦃ v => v.val = t.partyList.map (Round.new t b).taken ⦄ := by
    unfold Round.new_loop1
    refine span_loop _ (fun k (v : alloc.vec.Vec Bool) => v.val = (t.partyList.take k).map (Round.new t b).taken) _ _ _ _ (by simp) (by simp)
      (fun k it it' v _ hk en I => ?_) fun it v en I => ?_
    · simp only [Round.new_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
      have hk : k.val < t.partyList.length := by omega
      have : v.val.length ≤ 128 := by rw [I]; simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk, List.map_append, ← I]
      step as ⟨w, hw⟩
      simp only [hw, Round.new, Option.toList_some, List.map_cons, List.map_nil]
      congr 2
      exact decide_eq_false (by scalar_tac)
    · simp only [Round.new_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 (by simpa [hs] using I)
  step with tk as ⟨v, ev⟩
  exact ⟨⟨rfl, e, few, ev, g1, g2, nofun, some', tb, rd, once⟩, fun j _ => idle_parts⟩
omit X in
theorem round_sends_spec (h : QuorumFits c t) (e : RoundAt c t F M) {p} (hp : At t p j) : F.sends p ⦃ r => r = decide (M.b.Awaits t j) ⦄ := by
  obtain ⟨i, -, f, m, u⟩ := e.speaks
  unfold coordinator.Round.sends
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, e.group]
  refine spec_bind (Out.senders h F.fields.deref (by simpa using e.fields)) fun sd es => ?_
  refine spec_mono (quorum_has_spec h.is (Out.small h) sd p) fun r er => ?_
  rw [er, decide_eq_decide, Out.side h hp]
  exact es ⟨f, m, List.ne_nil_of_mem u⟩ j

theorem round_take_spec (h : QuorumFits c t) (e : RoundAt c t F M) {p} (hp : At t p j) (d : Slice U8) :
    F.take p d ⦃ r F' => match M.take t j (bytes d.val) with
      | none => r = .Err .NoRun ∧ F' = F
      | some none => r = .Err .BadMessage ∧ F' = F
      | some (some (_, M')) => r = .Ok () ∧ RoundAt c t F' M' ∧ F'.fields = F.fields ⦄ := by
  have l := e.fields.length_eq
  have few := e.few
  have lt := at_lt hp
  have tl : F.taken.val.length = t.partyList.length := by rw [e.taken, List.length_map]
  have big := usize_wide h.wide
  have ec := e.group
  unfold coordinator.Round.take Round.take
  rw [if_neg (by scalar_tac)]
  step as ⟨tk, etk⟩
  obtain rfl : tk = M.taken j := by simp [etk, e.taken, (List.getElem?_eq_some_iff.1 hp).2]
  split
  · simp [*]
  rename_i free
  have fm : Round.take_loop0 ⟨0#usize, F.fields.len⟩ F.fields F.quorum p (alloc.vec.Vec.new _) ⦃ v => sizeOf' (v.val.map formOf) ≤ 2 ^ 42 ∧ v.val.length ≤ 2048 ∧
      Shaped v.val (M.b.fields.flatMap (sentForm (bareLink t M.b.n j) j)) ⦄ := by
    unfold Round.take_loop0
    refine span_loop _ (fun k (v : alloc.vec.Vec wire.Vector) => sizeOf' (v.val.map formOf) ≤ k * 2 ^ 40 ∧ v.val.length ≤ 512 * k ∧
      Shaped v.val ((M.b.fields.take k).flatMap (sentForm (bareLink t M.b.n j) j))) _ _ _ _ (by simp) ⟨by simp, by simp, shaped_nil⟩
      (fun k it it' v _ hk en I => ?_) fun it v en I => ?_
    · simp only [Round.take_loop0.body, en, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ec]
      have hk : k.val < M.b.fields.length := by simpa [l] using hk
      step as ⟨fl, efl⟩
      step with Out.sent_in h (efl ▸ stands_at e.fields (by omega) hk) hp as ⟨w, sw, hw, _⟩
      have := I.2.1
      have := I.1
      have := hw.2.1 ▸ form_long h (efl ▸ stands_at e.fields (by omega) hk) (at_mem hp)
      step with Plan.extend_spec wire.Vector.Insts.CoreCloneClone Out.vector_clone v w.deref (by simp; omega) as ⟨r, er⟩
      rw [er, Plan.deref_val, List.take_add_one, List.getElem?_eq_getElem hk, List.flatMap_append]
      exact ⟨by rw [List.map_append, size_append]; omega, by simp; omega, Shaped.append I.2.2 (by simpa using hw)⟩
    · simp only [Round.take_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨I.1.trans (by simp; omega), I.2.1.trans (by simp; omega), by simpa [l] using I.2.2⟩
  step with fm as ⟨form, sf, _, hf⟩
  step with Out.fits' h.wide form.deref (by simpa using hf.1) (by rw [Plan.deref_val]; omega) d as ⟨ok', eo⟩
  rw [Plan.deref_val, hf.2.2] at eo
  cases u : M.b.parts t j (bytes d.val) with
  | none =>
    have : ok' = false := by rw [eo]; rw [parts_eq, Option.map_eq_none_iff] at u; rw [u]; rfl
    simp [this]
  | some x =>
    have : ok' = true := by rw [eo]; rw [parts_eq, Option.map_eq_some_iff] at u; obtain ⟨q, u, -⟩ := u; rw [u]; rfl
    simp only [this, if_true, Option.map_some, alloc.vec.Vec.index_mut_slice_index]
    have w := msg_of u
    let M' : Round G := { M with got := Function.update M.got j (some x), taken := Function.update M.taken j true }
    have none' : M.got j = none := by
      cases a : M.got j with
      | none => rfl
      | some y => exact (free (e.got j y a).2.1).elim
    have gets : Gets M M' j x := ⟨rfl, by simp [Round.m, none'], funext fun i => (by
      by_cases a : i = j
      · subst a; simp [Round.m, M']
      · simp [Round.m, M', a]), rfl⟩
    step as ⟨_, back, _, eb⟩
    have gl : Round.take_loop1 ⟨0#usize, F.fields.len⟩ F.fields F.quorum F.gathered p d 0#usize ⦃ r => r.val.length = M.b.fields.length ∧
        ∀ k g f, r.val[k]? = some g → M.b.fields[k]? = some f → GatheredIs t M' k g f ⦄ := by
      unfold Round.take_loop1
      refine span_loop _ (fun k (r : alloc.vec.Vec Gathered × Usize) => r.2.val = (before x k).length ∧ r.1.val.length = M.b.fields.length ∧
        ∀ i g f, r.1.val[i]? = some g → M.b.fields[i]? = some f → GatheredIs t (if i < k then M' else M) i g f) _ _ _ _ (by simp)
        ⟨rfl, e.count, by simpa using e.gathered⟩ (fun k it it' ⟨r, o⟩ _ hk en ⟨i1, i2, i3⟩ => ?_) fun it ⟨r, o⟩ en I => ?_
      · simp only [Round.take_loop1.body, en, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ec, alloc.vec.Vec.index_mut_slice_index]
        dsimp only at i1 i2 i3
        have hk : k.val < M.b.fields.length := by simpa [l] using hk
        have st := stands_at e.fields (show k.val < _ by omega) hk
        have fk := w.at (List.getElem?_eq_getElem hk)
        have other {r' : List Gathered} (a : ∀ i, i ≠ k.val → r'[i]? = r.val[i]?) (u : ∀ g, r'[k.val]? = some g → GatheredIs t M' k.val g M.b.fields[k.val]) :
            ∀ i g f, r'[i]? = some g → M.b.fields[i]? = some f → GatheredIs t (if i < k.val + 1 then M' else M) i g f := fun i g f a1 a2 => by
          by_cases ik : i = k.val
          · subst ik; rw [if_pos (by omega)]; rw [List.getElem?_eq_getElem hk] at a2; cases a2; exact u g a1
          · have := i3 i g f (a i ik ▸ a1) a2
            rwa [show (if i < k.val + 1 then M' else M) = if i < k.val then M' else M by split_ifs <;> first | rfl | omega]
        have old := i3 k.val _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hk)
        rw [if_neg (by omega)] at old
        step as ⟨fl, efl⟩
        step with Out.sends h (efl ▸ st) hp as ⟨sd, es⟩
        split
        · step as ⟨f1, ef1⟩
          refine sent_len h (ef1 ▸ st) hp fun z ez => ?_
          rw [← fills_flat fk] at ez
          obtain ⟨s1, s2⟩ := w.slice (k := k.val) (by rw [w.length]; exact hk) le_rfl
          rw [bytes_length] at s1
          step as ⟨g, bk, eg, ebk⟩
          step as ⟨f2, ef2⟩
          step as ⟨z1, ez1⟩
          step as ⟨y, ey, _⟩
          have gt : Gathered.take g f2 p y ⦃ g' => GatheredIs t M' k.val g' M.b.fields[k.val] ⦄ := by
            have hy : bytes y.val = (piece x k.val).flatten := by rw [ey, vb_slice, ez1, i1, ez, s2, List.take_length]
            replace old := eg ▸ old
            replace st := ef2 ▸ st
            by_cases q : ∃ m, M.b.fields[k.val] = .packed m
            · obtain ⟨m, q⟩ := q
              have tk := (List.forall₂_iff_get.1 e.tabled).2 k.val (by omega) hk
              have fk' := List.getElem?_eq_getElem hk
              simp only [List.get_eq_getElem, ← ef2] at tk
              rw [q] at st tk fk' old ⊢
              exact take_packed h st tk gets hp w fk' (fun k' m' a => e.once _ _ _ _ a fk') old y hy
            · exact gathered_take h st gets hp (by simp_all) fk old y hy (not_exists.1 q)
          step with gt as ⟨g', eg'⟩
          step as ⟨z2, ez2⟩
          refine ⟨by rw [ez2, before_succ (by rw [w.length]; exact hk), List.length_append, i1, ez], by simp [ebk, i2],
            other (fun i ne => by simp [ebk, List.getElem?_set_ne ne.symm]) fun g a => ?_⟩
          simp only [ebk, alloc.vec.Vec.set_val_eq, List.getElem?_set_self (show k.val < r.val.length by omega), Option.some.injEq] at a
          exact a ▸ eg'
        · have z : piece x k.val = [] := by
            rw [form_off (by simp_all)] at fk; exact List.forall₂_nil_left_iff.1 fk
          refine (spec_ok _).2 ⟨rfl, by rw [before_succ (by rw [w.length]; exact hk), z]; simpa using i1, i2, other (fun _ _ => rfl) fun g a => ?_⟩
          rw [show _ = some r.val[k.val] from List.getElem?_eq_getElem (by omega), Option.some.injEq] at a
          exact a ▸ gathered_skip gets z old fun m q => by simp_all [Field.senders, at_mem hp]
      · simp only [Round.take_loop1.body, en, bind_tc_ok, uncurry_apply_pair]
        refine (spec_ok _).2 ⟨I.2.1, fun k g f a d => ?_⟩
        have := I.2.2 k g f a d
        rwa [if_pos (by have := (List.getElem?_eq_some_iff.1 d).1; simp; omega)] at this
    step with gl as ⟨gs, g1, g2⟩
    refine ⟨ec, e.fields, few, ?_, g1, g2, fun i y m => ?_, e.speaks, e.tabled, e.reads, e.once⟩
    · rw [eb, alloc.vec.Vec.set_val_eq, e.taken]
      refine List.ext_getElem (by simp) fun a h1 h2 => ?_
      have ha : a < t.partyList.length := by simpa using h2
      have : t.partyList[a] = j ↔ p.val = a := by rw [← at_idx hp]; exact ⟨fun e => e ▸ olds_nodup.idxOf_getElem _ ha, fun e => by subst e; simp⟩
      simp only [List.getElem_set, List.getElem_map, Function.update_apply, this]
    · by_cases a : i = j
      · subst a; simp only [Function.update_self, Option.mem_def, Option.some.injEq] at m ⊢
        exact ⟨mem_olds.1 (at_mem hp), trivial, _, m ▸ u⟩
      · simpa [a] using e.got i y (by simpa [a] using m)
end Refine.MoulinMajorityFull.Coordinator.Cf
