import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundDeal
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundOut
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundTake
open Common _root_.Rust MoulinMajority MoulinMajority.ByteBlame
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {F : coordinator.Round} {M : Round G} {b : Board G} {P : Slice (alloc.vec.Vec U8)} {pv : Party G → Bytes} {k : ℕ}

def comF (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) (y : MoulinMajority.Field G × ℕ) : Bytes := match y.1 with
  | .sum s x => MoulinMajority.pack x (s.map fun j => MoulinMajority.unpack x ((pieceAt m j y.2).headD [])).sum
  | .nonces | .list _ | .echo .. => (y.1.senders t).flatMap fun j => (pieceAt m j y.2).headD []
  | .word _ | .image _ => b.word | .packed e => clearPacked b t m e | _ => []
def ownF (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) (j : Party G) (y : MoulinMajority.Field G × ℕ) : Bytes := (y.1.sources t j).flatMap fun i =>
  let k := (y.1.targets t i).idxOf j
  match y.1 with
  | .deal _ => (pieceAt m i y.2).getD k [] | .echo .. => (pieceAt m i y.2).getD (k + 1) [] | .packed e => b.given t m j e
  | .batched .. => MoulinMajority.pack (y.1.piece t).1 (codeword t.f (m i).toCoordinator (G.point j)) ++ (pieceAt m i y.2).getD (k + 1) [] | _ => []
def heldF (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) (y : MoulinMajority.Field G × ℕ) : List Bytes := match y.1 with
  | .toCoordinator s x => if b.logged ∧ b.n = 2 then [MoulinMajority.pack x (s.map fun j => MoulinMajority.unpack x ((pieceAt m j y.2).headD [])).sum]
      else t.partyList.map fun j => (pieceAt m j y.2).flatten
  | .octets _ => t.partyList.map fun j => (pieceAt m j y.2).flatten
  | .batched .. => t.partyList.map fun j => (pieceAt m j y.2).headD []
  | .sum .. => [[]] | .word _ | .image _ => [] | _ => t.partyList.map fun _ => []
def heldC (l : List wire.Field) (b : Board G) (t : MoulinMajority.Task G) (m : Party G → ByteBlame.Parts G) (y : MoulinMajority.Field G × ℕ) : List Bytes := match y.1 with
  | .packed e => l[y.2]?.elim [] (heldPacked · b t m e) | _ => heldF b t m y
theorem formal_of (e : RoundAt c t F M) : ∀ f ∈ M.b.fields, Formal t f := fun f m => by
  obtain ⟨x, -, s⟩ := forall₂_left e.fields.flip f m; exact s.formal
theorem own_eq (fo : ∀ f ∈ b.fields, Formal t f) (m keep) :
    b.own t m j keep = b.fields.zipIdx.flatMap fun y => if keep y.1 then ownF b t m j y else [] :=
  List.flatMap_congr fun ⟨f, n⟩ u => by have := fo f (List.fst_mem_of_mem_zipIdx u); cases f <;> first | rfl | exact this.elim
theorem sources_eq (q : ∀ m, f ≠ .packed m) (j) : f.sources t j = (f.senders t).filter (j ∈ f.targets t ·) :=
  if_neg (by cases f <;> first | exact (q _ rfl).elim | nofun)
theorem full_msg (e : RoundAt c t F M) (full : M.Full t) (hj : j ∈ t.partyList) : ∃ d, Msg M.b t j d (M.m j) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (full j (mem_olds.1 hj))
  obtain ⟨-, -, d, u⟩ := e.got j p hp
  exact ⟨d, by simpa [Round.m, hp] using msg_of u⟩
theorem full_fills (e : RoundAt c t F M) (full : M.Full t) (hk : M.b.fields[k]? = some f) (j) (hj : j ∈ t.partyList) :
    List.Forall₂ Fills (sentForm (bareLink t M.b.n j) j f) (pieceAt M.m j k) := (full_msg e full hj).elim fun _ w => w.at hk
theorem own_of (e : RoundAt c t F M) (full : M.Full t) (st : Stands t n kept fl f) (h : QuorumFits c t) (hk : M.b.fields[k]? = some f)
    (alone : ∀ w x, f = .batched w x → M.b.fields = [f]) (q : ∀ m, f ≠ .packed m := by nofun) :
    ownF M.b t M.m j (f, k) = (f.sources t j).flatMap fun i => ownOf t f i j (pieceAt M.m i k) := by
  refine List.flatMap_congr fun i m => ?_
  cases f <;> first | exact (q _ rfl).elim | try rfl
  rename_i w x
  obtain ⟨d, u⟩ := full_msg e full ((senders_sub h st).subset (List.mem_filter.1 m).1)
  rw [alone w x rfl] at hk
  obtain rfl : k = 0 := by have := (List.getElem?_eq_some_iff.1 hk).1; simp at this; omega
  obtain ⟨y, ey⟩ := Road.one_part (u.fields.trans (alone w x rfl))
  simp only [ownOf, pieceAt, ey]; rfl
theorem ownF_le (e : RoundAt c t F M) (full : M.Full t) (st : Stands t M.b.n kept fl f) (h : QuorumFits c t) (hk : M.b.fields[k]? = some f)
    (alone : ∀ w x, f = .batched w x → M.b.fields = [f]) : (ownF M.b t M.m j (f, k)).length ≤ 2 ^ 42 := by
  by_cases q : ∃ m, f = .packed m
  · obtain ⟨m, rfl⟩ := q
    have := given_le (b := M.b) (x := M.m) (j := j) (Out.packed_ok h st.formal.1) st.formal.2.2
    simp only [ownF, Field.sources, if_true, List.flatMap_singleton]; omega
  push Not at q
  have sub : (f.sources t j).Sublist t.partyList := sources_eq q j ▸ (List.filter_sublist (p := (j ∈ f.targets t ·))).trans (senders_sub h st)
  rw [own_of e full st h hk alone q]
  refine (flatMap_le (B := 2 ^ 35) fun i m => own_le st ?_).trans ((Nat.mul_le_mul_right _ (sub.length_le.trans (olds_le h))).trans (by norm_num))
  exact fills_flat (full_fills e full hk i (sub.subset m)) ▸ form_small h st (sub.subset m) q
variable [X : MoulinMajority.Rust.Ext] in
theorem reply_spec (h : QuorumFits c t) (e : RoundAt c t F M) (full : M.Full t) (word : M.b.Worded t) (q : ∀ m, f ≠ .packed m) (st : Stands t M.b.n M.b.summed fl f)
    (hk : M.b.fields[k]? = some f) {g} (hg : GatheredIs t M k g f) (cm : alloc.vec.Vec U8) (hc : cm.val.length < 2 ^ 49)
    (hP : owned P.val = t.partyList.map pv) (s : ∀ j, (pv j).length < 2 ^ 49) :
    Gathered.reply g fl c cm P ⦃ r cm' P' => ∃ hd, r = .Ok hd ∧ owned hd.val = heldF M.b t M.m (f, k) ∧ bytes cm'.val = bytes cm.val ++ comF M.b t M.m (f, k) ∧
      (comF M.b t M.m (f, k)).length ≤ 2 ^ 42 ∧ owned P'.val = t.partyList.map fun j => pv j ++ ownF M.b t M.m j (f, k) ⦄ := by
  have big := usize_wide h.wide
  have mem := List.mem_of_getElem? hk
  have alone : ∀ w x, f = .batched w x → M.b.fields = [f] := fun w x u => u ▸ word.2.2.1 w x (u ▸ mem)
  have w := full_fills e full hk
  have out (hf : Handed f) (E) (hE : owned E.val = t.partyList.map fun j => (pieceAt M.m j k).flatten) : (do
      let (E', cm', P') ← hand_out fl c E cm P
      ok ((core.result.Result.Ok E' : core.result.Result _ End), cm', P')) ⦃ r cm' P' => ∃ hd, r = .Ok hd ∧ owned hd.val = heldF M.b t M.m (f, k) ∧ bytes cm'.val = bytes cm.val ++ comF M.b t M.m (f, k) ∧
      (comF M.b t M.m (f, k)).length ≤ 2 ^ 42 ∧ owned P'.val = t.partyList.map fun j => pv j ++ ownF M.b t M.m j (f, k) ⦄ := by
    have cf : comF M.b t M.m (f, k) = (f.senders t).flatMap fun j => comOf f (pieceAt M.m j k) := by
      cases f <;> first | rfl | exact hf.elim | simp [comF, comOf]
    step with hand_out_spec h st hf w E hE cm hc hP s as ⟨hd, cm', P', a1, a2, a3⟩
    refine ⟨_, rfl, a1.trans (by cases f <;> first | rfl | exact hf.elim), cf ▸ a2, ?_, by simp only [own_of e full st h hk alone q]; exact a3⟩
    rw [cf]
    have sub := senders_sub h st
    refine (flatMap_le (B := 2 ^ 34) fun j m => ?_).trans ((Nat.mul_le_mul_right _ (sub.length_le.trans (olds_le h))).trans (by norm_num))
    have := headD_le (pieceAt M.m j k)
    have := fills_flat (w j (sub.subset m)) ▸ form_small h st (sub.subset m) q
    unfold comOf; split <;> first | omega | exact Nat.zero_le _
  have quiet (u : ∀ i, f.targets t i = []) : owned P.val = t.partyList.map fun j => pv j ++ ownF M.b t M.m j (f, k) := by
    simp [hP, ownF, sources_eq q, u]
  have added {E : alloc.vec.Vec (alloc.vec.Vec U8)} (hE : owned E.val = [M.b.word]) (pl : ∀ v ∈ fl.entry.val, Plain v) (four : Short 4 fl.entry.val)
      (fit : Fit (fl.entry.val.map formOf) M.b.word) (u : ∀ i, f.targets t i = []) (c1 : comF M.b t M.m (f, k) = M.b.word) (c2 : heldF M.b t M.m (f, k) = []) : (do
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) E 0#usize
      let b ← wire.fits fl.entry.deref v.deref
      massert b
      let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) E 0#usize
      let common1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cm v1.deref
      ok ((core.result.Result.Ok (alloc.vec.Vec.new (alloc.vec.Vec U8)) : core.result.Result _ End), common1, P)) ⦃ r cm' P' => ∃ hd, r = .Ok hd ∧ owned hd.val = heldF M.b t M.m (f, k) ∧
      bytes cm'.val = bytes cm.val ++ comF M.b t M.m (f, k) ∧ (comF M.b t M.m (f, k)).length ≤ 2 ^ 42 ∧
      owned P'.val = t.partyList.map fun j => pv j ++ ownF M.b t M.m j (f, k) ⦄ := by
    obtain ⟨y, ey, hy⟩ : ∃ y, E.val = [y] ∧ bytes y.val = M.b.word := by simpa [owned, List.map_eq_singleton_iff] using hE
    have sm : M.b.word.length ≤ 4 * 2 ^ 25 := by
      obtain ⟨p, a, u⟩ := fit; rw [← u, fills_flat a]; exact short_small pl four
    have : 0 < E.val.length := by simp [ey]
    step as ⟨v, ev⟩
    step with Out.fits h.wide fl.entry.deref (by simpa using pl) (by simpa using Short.mono four (by omega)) v.deref as ⟨u', eu⟩
    have : u' = true := by rw [eu]; simpa [ev, ey, hy] using cut_iff.2 fit
    simp only [this, massert, if_true, bind_tc_ok]
    step as ⟨v1, ev1⟩
    have hv : bytes v1.val = M.b.word := by simp [ev1, ey, hy]
    step with Plan.extend8 cm v1.deref (by rw [Plan.deref_val, ← bytes_length v1.val, hv]; omega) as ⟨cm', ec⟩
    exact ⟨_, rfl, by simp [c2, owned], by simp [ec, c1, hv], by rw [c1]; omega, quiet u⟩
  have v := st.is.2.2
  unfold Gathered.reply
  rw [route_of st.is, bind_tc_ok]
  cases f <;> simp only [GatheredIs, routeFor] at hg v ⊢
  case ciphertexts => exact st.formal.elim
  case packed => exact (q _ rfl).elim
  case sum s x =>
    obtain ⟨z, rfl, hz⟩ := hg
    obtain ⟨n1, n4, n2, -⟩ := vecs_at v.2.1 st.four
    have := size_le n2
    dsimp only
    step with write_sums_spec h.wide v.2.1 st.four z hz cm (by omega) as ⟨cm', ec⟩
    simp only [Std.lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp [heldF, owned, alloc.slice.Slice.into_vec, Code.vec_mk_val, Array.make], ec, by simp only [comF, plen]; omega, quiet fun _ => rfl⟩
  case toCoordinator s x =>
    cases u : M.b.summed <;> simp only [u, if_true, Bool.false_eq_true, if_false] at hg ⊢
    · obtain ⟨z, rfl, hz⟩ := hg
      exact (spec_ok _).2 ⟨_, rfl, by simp only [heldF]; rw [if_neg (by simpa [Board.summed] using u)]; exact hz, by simp [comF], by simp [comF], quiet fun _ => rfl⟩
    · obtain ⟨z, rfl, hz⟩ := hg
      dsimp only
      step with write_sums_spec h.wide v.2.1 st.four z hz (alloc.vec.Vec.new U8) (by simp) as ⟨cm', ec⟩
      simp only [Std.lift, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp only [heldF]; rw [if_pos (by simpa [Board.summed] using u)]; simpa [owned, alloc.slice.Slice.into_vec, Code.vec_mk_val, Array.make] using ec,
        by simp [comF], by simp [comF], quiet fun _ => rfl⟩
  case octets s =>
    obtain ⟨z, rfl, hz⟩ := hg
    exact (spec_ok _).2 ⟨_, rfl, hz, by simp [comF], by simp [comF], quiet fun _ => rfl⟩
  case word m =>
    obtain ⟨z, rfl, hz⟩ := hg
    obtain ⟨y, ey, oy⟩ := v.2.1
    exact added hz (by simpa [ey] using .inr ⟨m, oy⟩) st.four ⟨[M.b.word], by
      rw [ey, List.map_singleton, formOf_octets oy]; exact .cons (Road.fills_bytes (word.1 m mem)) .nil, by simp⟩ (fun _ => rfl) rfl rfl
  case image m =>
    obtain ⟨z, rfl, hz⟩ := hg
    obtain ⟨y, ey, oy⟩ : ∃ y, fl.entry.val = [y] ∧ VecIs y (true, m) := by
      have := v.2.1; unfold VecsAre at this; generalize fl.entry.val = l at this
      cases this with | cons a b => cases b; exact ⟨_, rfl, a⟩
    obtain ⟨x, ex⟩ := word.2.1 m mem
    exact added hz (by simpa [ey] using .inl ⟨_, oy⟩) st.four ⟨[M.b.word], by
      rw [ey, List.map_singleton, formOf_vec oy, ex]; exact .cons (Road.fills_pack ..) .nil, by simp⟩ (fun _ => rfl) rfl rfl
  all_goals obtain ⟨z, rfl, hz⟩ := hg; exact out trivial z hz
theorem private_le (h : QuorumFits c t) (st : Stands t n kept fl f) {p} (hp : At t p j) : sizeOf' ((f.sources t j).map fun _ => f.pieceAt t j) ≤ 2 ^ 34 := by
  obtain ⟨v, -, sv, pv⟩ := spec_imp_exists (Out.private_in h st hp)
  by_cases q : ∃ m, f = .packed m
  swap; · rw [← sv.2.1]; exact short_small sv.1 (pv (not_exists.1 q))
  obtain ⟨m, rfl⟩ := q
  have := given_le (b := ⟨[], 0, [], false, false, [], [], false⟩) (x := fun _ => []) (j := j) (Out.packed_ok h st.formal.1) st.formal.2.2
  simp only [Board.given, List.length_flatMap, plen] at this
  simp only [Field.sources, if_true, List.map_singleton, size_cons, size_nil, Field.pieceAt, Form.size, List.map_map] at this ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Function.comp_def] at this ⊢
  omega
theorem rooms_spec (h : QuorumFits c t) (e : RoundAt c t F M) (strings : Bool) : F.rooms strings ⦃ r => owned r.val = t.partyList.map fun _ => [] ⦄ := by
  have l := e.fields.length_eq
  have few := e.few
  have le := olds_le h
  have big := usize_wide h.wide
  have ec := e.group
  have inner {p j} (hp : At t p j) (s : Bool) : Round.rooms_loop0_loop0 ⟨0#usize, F.fields.len⟩ F.fields F.quorum s p 0#usize ⦃ _ => True ⦄ := by
    unfold Round.rooms_loop0_loop0
    refine span_loop _ (fun k (r : Bool × Usize) => r.2.val ≤ k * 2 ^ 34) _ _ _ _ (by simp) (by simp)
      (fun k it it' ⟨s, o⟩ _ hk en I => ?_) fun it ⟨s, o⟩ en I => ?_
    · simp only [Round.rooms_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ec]
      dsimp only at I
      have hk : k.val < M.b.fields.length := by simpa [l] using hk
      have st := stands_at e.fields (show k.val < _ by omega) hk
      have add (u : Bool) {Q : ControlFlow (Plan.Span × Bool × Usize) (Bool × Usize) → Prop}
          (hQ : ∀ z : Usize, z.val ≤ (k.val + 1) * 2 ^ 34 → Q (cont (it', u, z))) : (do
          let f1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) F.fields k
          let v1 ← wire.Field.private_in f1 c p
          let i1 ← wire.len v1.deref
          let room1 ← o + i1
          ok (cont (it', u, room1))) ⦃ Q ⦄ := by
        step as ⟨f1, e1⟩
        step with Out.private_in h (e1 ▸ st) hp as ⟨v, sv, _⟩
        have := sv.2.1 ▸ private_le h (e1 ▸ st) hp
        step with Out.len' h.wide v.deref (by simpa using sv.1) (by rw [Plan.deref_val]; omega) as ⟨z, ez⟩
        rw [Plan.deref_val] at ez
        step as ⟨r, er⟩
        exact hQ r (by omega)
      split
      · step as ⟨f1, e1⟩
        rw [Out.route, bind_tc_ok]
        cases routeOf f1 <;> simp only [bind_tc_ok, Bool.false_eq_true, if_false, if_true] <;>
          first | exact (spec_ok _).2 ⟨rfl, I.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩ | exact add _ fun _ u => ⟨rfl, u⟩
      · exact add _ fun _ u => ⟨rfl, u⟩
    · simp only [Round.rooms_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 trivial
  unfold Round.rooms Round.rooms_loop0
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, ec]
  step with Out.quorum_len h as ⟨s, hs⟩
  refine span_loop _ (fun k (r : Bool × alloc.vec.Vec (alloc.vec.Vec U8)) => owned r.2.val = .replicate k []) _ _ _ _ (by simp) (by simp [owned])
    (fun k it it' ⟨u, r⟩ _ hk en I => ?_) fun it ⟨u, r⟩ en I => ?_
  · simp only [Round.rooms_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    have : r.val.length = k.val := by simpa [owned] using congrArg List.length I
    step with inner (at_of (show k.val < _ by omega)) u as ⟨u', room⟩
    step as ⟨r', er⟩
    dsimp only at I
    simp only [owned] at I
    simp [owned, er, I, List.replicate_succ', Code.with_capacity_val]
  · simp only [Round.rooms_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 (by simpa [hs] using I)
end Refine.MoulinMajorityFull.Coordinator.Cf
