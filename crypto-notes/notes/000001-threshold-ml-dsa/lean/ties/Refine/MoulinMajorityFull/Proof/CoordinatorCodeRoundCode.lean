import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundReply
open Common _root_.Rust MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
open MoulinMajority.ByteBlame (sentForm)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {F : coordinator.Round} {M : Round G} {b : Board G} {p : ByteBlame.Parts G} {d : Bytes}

def _root_.Refine.MoulinMajorityFull.Coordinator.Board.code (b : Board G) : Board G := { b with fields := codeFields b.fields }
def bare (p : ByteBlame.Parts G) : ByteBlame.Parts G := p.filter fun x => !(x.1 matches .clear _)
theorem code_b : M.code.b = M.b.code := rfl
theorem code_got (j) : M.code.got j = (M.got j).map bare := congrArg (Option.map · _) (funext fun p => List.filter_congr fun x _ => by cases x.1 <;> rfl)
theorem code_m (j) : M.code.m j = bare (M.m j) := by rw [Round.m, Round.m, code_got]; cases M.got j <;> rfl
theorem code_cons (f : MoulinMajority.Field G) (l) : codeFields (f :: l) = if ∃ e, f = .clear e then codeFields l else f :: codeFields l := by cases f <;> simp [codeFields]
theorem mem_code {f : MoulinMajority.Field G} {l} : f ∈ codeFields l ↔ f ∈ l ∧ ∀ e, f ≠ .clear e := by cases f <;> simp [codeFields]
theorem parts_code : b.code.parts t j d = (b.parts t j d).map bare := by
  have z (e) : sentForm (bareLink t b.n j) j (.clear e) = [] := form_off (by simp [Field.senders])
  have a (l : List (MoulinMajority.Field G)) : (codeFields l).flatMap (sentForm (bareLink t b.n j) j) = l.flatMap (sentForm (bareLink t b.n j) j) := by
    induction l with
    | nil => rfl
    | cons f l ih => rw [code_cons]; split_ifs with u; exacts [by obtain ⟨e, rfl⟩ := u; rw [ih, List.flatMap_cons, z]; rfl, by rw [List.flatMap_cons, ih]; rfl]
  have s (l : List (MoulinMajority.Field G)) : ∀ q, Road.split (fun f => (sentForm (bareLink t b.n j) j f).length) (codeFields l) q =
      bare (Road.split (fun f => (sentForm (bareLink t b.n j) j f).length) l q) := by
    induction l with
    | nil => exact fun _ => rfl
    | cons f l ih =>
      intro q
      rw [code_cons]; split_ifs with u
      · obtain ⟨e, rfl⟩ := u; rw [ih, Road.split, z]; rfl
      · rw [Road.split, Road.split, ih, bare, bare, List.filter_cons_of_pos (by cases f <;> simp_all)]
  rw [parts_eq, parts_eq, Option.map_map]
  exact congrArg₂ Option.map (funext fun q => s _ q) (congrArg (cutBy · d) (a _))
theorem awaits_code : b.code.Awaits t j ↔ b.Awaits t j :=
  ⟨fun ⟨f, m, u⟩ => ⟨f, (mem_code.1 m).1, u⟩, fun ⟨f, m, u⟩ => ⟨f, mem_code.2 ⟨m, by rintro e rfl; cases u⟩, u⟩⟩
theorem new_code : (Round.new t b).code = .new t b.code := by
  rfl
theorem told_bare (p : ByteBlame.Parts G) : (bare p).toCoordinator = p.toCoordinator := by
  unfold Parts.toCoordinator Parts.values bare
  congr 1
  induction p with
  | nil => rfl
  | cons x p ih => obtain ⟨f, y⟩ := x; cases f <;> first | exact ih | rfl | (rw [List.filter_cons_of_pos rfl, List.findSome?_cons, List.findSome?_cons]; exact ih)
theorem body_bare (p : ByteBlame.Parts G) : (bare p).body t j = p.body t j := by
  have a : (bare p).find? (·.1 matches .packed _) = p.find? (·.1 matches .packed _) := by
    rw [bare, List.find?_filter]; exact congrArg (List.find? · p) (funext fun x => by cases x.1 <;> rfl)
  unfold Parts.body
  erw [a, told_bare]
  try rfl
theorem read_code : M.code.b.read t M.code.m = M.b.read t M.m := by funext j s; simp only [Board.read, code_m, body_bare]; rfl
theorem given_code (e) : M.code.b.given t M.code.m j e = M.b.given t M.m j e := by
  simp only [Board.given, Board.gives, read_code, code_m, body_bare]; rfl
theorem slot_code : slotOf M.code.b t M.code.m = slotOf M.b t M.m := by funext y; rw [slotOf, read_code]; rfl
theorem squared_code : M.code.b.Squared t M.code.m ↔ M.b.Squared t M.m := by
  rw [Board.Squared, Board.Squared, read_code]; exact imp_congr_left (mem_code.trans (by simp))
theorem readers_code : M.code.b.readers t = M.b.readers t := by
  rw [Out.readers_eq, Out.readers_eq]
  exact if_congr (by simp [Out.Committed, code_b, Board.code, mem_code]) rfl rfl
theorem worded_code (w : b.Worded t) : b.code.Worded t := ⟨fun n m => w.1 n (mem_code.1 m).1, fun n m => w.2.1 n (mem_code.1 m).1,
  fun u x m => by rw [Board.code, w.2.2.1 u x (mem_code.1 m).1]; rfl, fun n a m => w.2.2.2 n a (mem_code.1 m).1⟩
theorem untagged_bare (w : Msg b t j d p) : untagged (bare p) = untagged p := by
  have := w.fills
  clear w
  induction p with
  | nil => rfl
  | cons x p ih =>
    have u := this x (by simp)
    have ih := ih fun y m => this y (by simp [m])
    obtain ⟨f, y⟩ := x
    cases f
    case clear =>
      rw [form_off (by simp [Field.senders]), List.forall₂_nil_left_iff] at u
      subst u; exact ih
    all_goals exact congrArg (_ ++ ·) ih
theorem two_shapes (h : QuorumFits c t) (sh : b.fields = if t.slots ≠ 0 then t.rounds.getD b.n [] else codeFields b.fields) :
    (codeFields b.fields = b.fields ∧ (t.slots ≠ 0 → Field.packed 11 ∉ b.fields)) ∨
      t.slots ≠ 0 ∧ b.n = 10 ∧ b.fields = [.packed 11, .clear (t.slots * openedIn t 11), .echo "held" t.partyList (holders t true)] := by
  split_ifs at sh with z
  swap; · exact .inl ⟨sh.symm, fun u => (z u).elim⟩
  obtain ⟨-, u⟩ := h.batch
  rw [sh]
  generalize b.n = n
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | exact (z rfl).elim | skip
  rcases lt_or_ge n 18 with lt | ge
  · interval_cases n <;> first | exact .inl ⟨rfl, fun _ => by simp [Task.rounds]⟩ | exact .inr ⟨z, rfl, rfl⟩
  · rw [List.getD_eq_default _ _ (by simpa [Task.rounds] using ge)]; exact .inl ⟨rfl, by simp⟩
theorem code_self (e : RoundIs c t F M) (u : codeFields M.b.fields = M.b.fields) : M.code = M := by
  have : ∀ j, M.code.got j = M.got j := fun j => by
    rw [code_got]
    cases a : M.got j with
    | none => rfl
    | some p =>
      obtain ⟨-, -, d, w⟩ := e.got j p a
      refine congrArg some (List.filter_eq_self.2 fun x m => ?_)
      have := (mem_code.1 (u.symm ▸ (msg_of w).fields ▸ List.mem_map_of_mem m)).2
      cases q : x.1 <;> first | rfl | exact (this _ q).elim
  obtain ⟨b, g, k⟩ := M
  simp only [Round.code] at this u ⊢
  rw [u, funext this]
theorem full_code (full : M.Full t) : M.code.Full t := fun j m => by rw [code_got, Option.isSome_map]; exact full j m
theorem piece_code (e : RoundIs c t F M) (full : M.Full t) {x y z} (u : M.b.fields = [.packed x, .clear y, z]) (nz : ∀ e, z ≠ .clear e) (hi : i ∈ t.partyList) :
    pieceAt M.code.m i 1 = pieceAt M.m i 2 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (full i (mem_olds.1 hi))
  obtain ⟨-, -, d, w⟩ := e.got i p hp
  have f := (msg_of w).fields.trans u
  rw [pieceAt, pieceAt, code_m, show M.m i = p by simp [Round.m, hp]]
  rcases p with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩⟩ <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at f
  obtain ⟨rfl, rfl, rfl, -⟩ := f
  rename_i z _
  cases z <;> first | rfl | exact (nz _ rfl).elim
theorem common_code (h : QuorumFits c t) (e : RoundIs c t F M) (full : M.Full t) :
    M.code.b.fields.zipIdx.flatMap (comF M.code.b t M.code.m) = M.b.common t M.m := by
  have fo := formal_of e.code
  rcases two_shapes h e.shape with ⟨u, n⟩ | ⟨-, -, u⟩
  · rw [code_self e u] at fo ⊢
    refine List.flatMap_congr fun ⟨f, k⟩ m => ?_
    have m := List.fst_mem_of_mem_zipIdx m
    have := fo f m
    cases f <;> first | rfl | exact this.elim | exact if_neg fun z : _ = 11 => n this.1 (z ▸ m)
  · have pc := fun i hi => piece_code (i := i) e full u nofun hi
    rw [Board.common, show M.code.b.fields = [.packed 11, .echo "held" t.partyList (holders t true)] from congrArg codeFields u, u]
    show clearPacked _ _ _ 11 ++ ((t.partyList.flatMap fun j => (pieceAt M.code.m j 1).headD []) ++ []) = [] ++ (_ ++ ((t.partyList.flatMap fun j => (pieceAt M.m j 2).headD []) ++ []))
    rw [List.flatMap_congr fun i hi => congrArg (·.headD []) (pc i hi), clearPacked, if_pos rfl, slot_code]; rfl
theorem own_code (h : QuorumFits c t) (e : RoundIs c t F M) (full : M.Full t) (keep) : M.code.b.own t M.code.m j keep = M.b.own t M.m j keep := by
  rcases two_shapes h e.shape with ⟨u, -⟩ | ⟨-, -, u⟩
  · rw [code_self e u]
  · have pc := fun i hi => piece_code (i := i) e full u nofun hi
    rw [Board.own, Board.own, show M.code.b.fields = [.packed 11, .echo "held" t.partyList (holders t true)] from congrArg codeFields u, u]
    show (if keep (.packed 11) then M.code.b.given t M.code.m j 11 ++ [] else []) ++ ((if keep _ then (List.filter _ t.partyList).flatMap fun i =>
        (pieceAt M.code.m i 1).getD _ [] else []) ++ []) = (if keep (.packed 11) then M.b.given t M.m j 11 ++ [] else []) ++
      ((if keep (.clear _) then [] else []) ++ ((if keep _ then (List.filter _ t.partyList).flatMap fun i => (pieceAt M.m i 2).getD _ [] else []) ++ []))
    rw [given_code, ite_self, List.flatMap_congr fun i hi => by rw [pc i (List.mem_filter.1 hi).1]]; rfl
theorem told_code (h : QuorumFits c t) (e : RoundIs c t F M) : M.code.b.told = M.b.told := by
  rcases two_shapes h e.shape with ⟨u, -⟩ | ⟨-, -, u⟩
  · rw [code_self e u]
  · rw [Board.told, Board.told, show M.code.b.fields = [.packed 11, .echo "held" t.partyList (holders t true)] from congrArg codeFields u, u]; rfl
theorem packed_at (h : QuorumFits c t) (z : t.slots ≠ 0) {n} : (2 ≤ n → n ≤ 10 → (codeFields (t.rounds.getD n []))[if n = 6 then 1 else 0]? = some (.packed (n + 1))) ∧
    ∀ (k k' : ℕ) m m', (codeFields (t.rounds.getD n []))[k]? = some (.packed m) → (codeFields (t.rounds.getD n []))[k']? = some (.packed m') → k = k' := by
  obtain ⟨-, u⟩ := h.batch
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | exact (z rfl).elim | skip
  refine ⟨fun a b => by interval_cases n <;> rfl, ?_⟩
  suffices ((codeFields ((Task.batch S key ⟨K, k + 1, w⟩).rounds.getD n [])).filter (· matches .packed _)).length ≤ 1 by
    generalize codeFields _ = l at this
    intro a b m m' ha hb
    by_contra ne
    wlog lt : a < b generalizing a b m m'
    · exact this b a m' m hb ha (Ne.symm ne) (by omega)
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 hb
    have s : [Field.packed m, .packed m'].Sublist l := by
      have := List.Sublist.append (List.singleton_sublist.2 (List.mem_take_iff_getElem.2 ⟨a, (by omega : a < min b l.length), a2⟩))
        (List.singleton_sublist.2 (List.mem_drop_iff_getElem.2 ⟨0, (by omega : 0 + b < l.length), by simpa using b2⟩))
      rwa [List.take_append_drop] at this
    have := (s.filter (· matches .packed _)).length_le.trans this
    simp at this
  rcases lt_or_ge n 18 with lt | ge
  · interval_cases n <;> first | exact Nat.zero_le _ | exact le_rfl
  · rw [List.getD_eq_default _ _ (by simpa [Task.rounds] using ge)]; exact Nat.zero_le _
theorem held_code (h : QuorumFits c t) (e : RoundIs c t F M) : M.b.held t M.m = M.code.b.fields.zipIdx.map fun y => match y.1 with
    | .packed m => if m = 2 then [coverSums t M.code.m] else [MoulinMajority.pack [(false, t.slots * openedIn t m)] (ofP (slotOf M.code.b t M.code.m))]
    | _ => heldF M.code.b t M.code.m y := by
  have fo := formal_of e.code
  rcases two_shapes h e.shape with ⟨u, -⟩ | ⟨-, -, u⟩
  · rw [code_self e u] at fo ⊢
    rw [Board.held, List.filter_eq_self.2 fun ⟨f, n⟩ u => by have := fo f (List.fst_mem_of_mem_zipIdx u); cases f <;> first | rfl | exact this.elim]
    exact List.map_congr_left fun ⟨f, n⟩ u => by have := fo f (List.fst_mem_of_mem_zipIdx u); cases f <;> first | rfl | exact this.elim
  · rw [Board.held, show M.code.b.fields = [.packed 11, .echo "held" t.partyList (holders t true)] from congrArg codeFields u, u, slot_code]
    exact congrArg₂ List.cons (if_neg nofun |>.trans (if_neg nofun).symm) rfl
theorem cargo_code (h : QuorumFits c t) (e : RoundIs c t F M) (full : M.Full t) {y : Inbound}
    (a : bytes y.common.val.val = M.code.b.fields.zipIdx.flatMap (comF M.code.b t M.code.m))
    (u : y.held.val.map (owned ·.val) = M.code.b.fields.zipIdx.map (heldC F.fields.val M.code.b t M.code.m)) : cargoAt t M.b.n y = M.b.cargo t M.m := by
  have l := e.code.fields.length_eq
  have at' {k m : ℕ} (hk : M.code.b.fields[k]? = some (Field.packed m)) : ∃ fl, F.fields.val[k]? = some fl ∧ m = M.b.n + 1 ∧ (t.slots ≠ 0 ∧ 2 ≤ m ∧ m ≤ 11) ∧
      Tabled t M.b.covers fl (.packed m) := by
    obtain ⟨lt, ek⟩ := List.getElem?_eq_some_iff.1 hk
    have st := ek ▸ stands_at e.code.fields (l ▸ lt) lt
    have tb := (List.forall₂_iff_get.1 e.code.tabled).2 k (l ▸ lt) lt
    simp only [List.get_eq_getElem, ek] at tb
    exact ⟨_, List.getElem?_eq_getElem _, st.is.2.2.2.1, st.formal, tb⟩
  rw [Board.cargo, ← common_code h e full, ← a, held_code h e, cargoAt]
  simp only [cargoOf, u]
  by_cases mid : t.slots ≠ 0 ∧ 2 ≤ M.b.n ∧ M.b.n ≤ 10
  swap
  · rw [if_neg fun z => mid ⟨z.1, by omega, by omega⟩, if_neg mid]
    refine congrArg _ (List.map_congr_left fun ⟨f, k⟩ m => ?_)
    cases f <;> try rfl
    rename_i e
    obtain ⟨fl, a1, a2, a3, -⟩ := at' (List.mem_zipIdx_iff_getElem?.1 m)
    obtain rfl : e = 2 := by by_contra z; exact mid ⟨a3.1, by omega, by omega⟩
    simp [heldC, a1, heldPacked]
  have g : M.code.b.fields[if M.b.n = 6 then 1 else 0]? = some (.packed (M.b.n + 1)) := by
    have := (packed_at h mid.1).1 mid.2.1 mid.2.2
    rwa [← (if_pos mid.1 ▸ e.shape :)] at this
  obtain ⟨fl, a1, -, a3, -, tb⟩ := at' g
  rw [if_neg (by omega)] at tb
  obtain ⟨-, -, r, sw, -⟩ := tb
  have hg : (M.code.b.fields.zipIdx.map (heldC F.fields.val M.code.b t M.code.m))[if M.b.n = 6 then 1 else 0]? =
      some ((chunks t.slots (slotOf M.code.b t M.code.m) 0 fl.packing.val.reveals.val).map vec) := by
    rw [List.getElem?_map, List.getElem?_zipIdx, g]; simp [heldC, a1, heldPacked, show M.b.n ≠ 1 by omega]
  rw [if_neg, if_pos mid]
  · refine congrArg _ (List.ext_getElem? fun k => ?_)
    rw [List.getElem?_modify]
    by_cases q : (if M.b.n = 6 then 1 else 0) = k
    · subst q
      rw [hg, List.getElem?_map, List.getElem?_zipIdx, g]
      simp only [Option.map_eq_map, Option.map_some, if_true, joined_vec, chunks_flat, lens_sum sw, Nat.mul_zero, show M.b.n + 1 ≠ 2 by omega, if_false]
      rw [vec_map _ _ (v := ofP (slotOf M.code.b t M.code.m)) fun y hy => by simp [ofP], List.length_range']
    · simp only [q, if_false, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_map, Option.map_id', Nat.zero_add]
      cases hk : M.code.b.fields[k]? with
      | none => rfl
      | some f => cases f <;> first | rfl | exact (q (e.code.once _ _ _ _ g hk)).elim
  · rintro ⟨-, n5, bad⟩
    refine bad fun i hi => ?_
    rw [n5] at hg sw
    have six := sw.six rfl
    have ln : t.attempts / 4 ≤ fl.packing.val.reveals.val.length := by have := congrArg List.length six; simp at this; omega
    have li : fl.packing.val.reveals.val[i].covers.val.length = 44 * polysPerUnit t := by
      have := congrArg (·[i]?) six
      simpa [hi, List.getElem?_eq_getElem (show i < fl.packing.val.reveals.val.length by omega)] using this
    refine ⟨vec ((List.range' (t.slots * (0 + Packed.startOf fl.packing.val.reveals.val i)) (t.slots * (44 * polysPerUnit t))).map (slotOf M.code.b t M.code.m)), ?_, ?_⟩
    · rw [Option.mem_def, List.getD_eq_getElem?_getD, show _[0]? = _ from hg, Option.getD_some, List.getElem?_map, chunks_get _ _ _ (by omega), li]; rfl
    · rw [vec, List.length_map, List.length_range', Byte.unpack_pack, Byte.pack_cut]
end Refine.MoulinMajorityFull.Coordinator.Cf
