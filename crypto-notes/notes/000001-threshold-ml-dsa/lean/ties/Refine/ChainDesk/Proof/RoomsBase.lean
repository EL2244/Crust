import Refine.ChainDesk.Proof.Heards
/-! # Requests: the steps on the room -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard.Spec (Calls)
open Refine.ChainBoard.Proof (deref ret)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {r : desk.room.Room P} {s : desk.shelf.Shelf P} {ch : desk.Chain P}

abbrev Waiting := BTreeMap RName (RAsked × U64) Global
def toParked (x : RAsked × U64) : Asked × ℕ := (toAsked x.1, x.2.val)
def toWaiting (m : Waiting) : List (Name × Asked × ℕ) := ChainStreams.read toName toParked m
theorem r_parked (g : (toRoom r).Good) : Rises (ChainStreams.read id toWaiting r.parked) := g.maps.1
theorem r_coding (g : (toRoom r).Good) : Rises (ChainStreams.read byLane toName r.coding) := g.maps.2
theorem look_parked (p : P) : look (toRoom r).parked p = (found id r.parked p).map toWaiting :=
  look_read (f := id) (g := toWaiting) (m := r.parked) p
theorem room_of (g : (toRoom r).Good) {p : P} {m : Waiting} (h : found id r.parked p = some m) :
    Rises (ChainStreams.read toName toParked m) ∧ m.items.length ≤ 260 := by
  have := g.rooms (p, toWaiting m) (mem_of_look (by rw [look_parked, h]; rfl))
  exact ⟨this.1, by simpa [toWaiting] using this.2⟩
theorem room_mem (g : (toRoom r).Good) {x} (h : x ∈ r.parked.items) :
    Rises (ChainStreams.read toName toParked x.2) ∧ x.2.items.length ≤ 260 := by
  have := g.rooms (x.1, toWaiting x.2) (List.mem_map.2 ⟨x, h, rfl⟩)
  exact ⟨this.1, by simpa [toWaiting] using this.2⟩
theorem with_parked (m) : toRoom { r with parked := m } = { toRoom r with parked := ChainStreams.read id toWaiting m } := rfl
theorem with_coding (m) : toRoom { r with coding := m } = { toRoom r with coding := ChainStreams.read byLane toName m } := rfl

theorem room_ext {a b : Room P} (h1 : a.me = b.me) (h2 : a.parked = b.parked) (h3 : a.coding = b.coding)
    (h4 : a.turn = b.turn := by rfl) : a = b := by
  cases a; cases b; simp_all

theorem leave_spec (hP : Peers c o) (g : (toRoom r).Good) (p : P) (n : RName) : desk.room.Room.leave c o r p n ⦃ x =>
    toRoom x.2 = (toRoom r).leave p (toName n) ∧ x.1.map toParked = (toRoom r).waiting p (toName n) ⦄ := by
  unfold desk.room.Room.leave Room.leave Room.waiting
  obtain ⟨back, e, h1, -, h3⟩ := change_eq hP.peer (r_parked g) p
  simp only [e, bind_tc_ok, uncurry_apply_pair, look_parked]
  cases hf : found id r.parked p with
  | none => exact ret ⟨by simp only [h1]; rfl, rfl⟩
  | some m =>
    obtain ⟨m', e', hm⟩ := remove_eq core.core.clone.CloneGlobal nameOrd reads_name (room_of g hf).1 n
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    refine ret ⟨?_, (look_read n).symm⟩
    rw [with_parked, h3 m' (by rw [hf]; rfl), toWaiting, hm]; rfl

theorem waiting_spec (hP : Peers c o) (g : (toRoom r).Good) (p : P) (n : RName) : desk.room.Room.waiting c o r p n ⦃ x =>
    x.map toAsked = ((toRoom r).waiting p (toName n)).map (·.1) ⦄ := by
  unfold desk.room.Room.waiting Room.waiting
  rw [get_eq _ _ hP.peer (r_parked g), bind_tc_ok, look_parked]
  cases hf : found id r.parked p with
  | none => exact Rust.try_none rfl (ret rfl)
  | some m =>
    refine Rust.try_some ?_
    simp only [get_eq _ _ reads_name (room_of g hf).1, bind_tc_ok, Option.map_some, Option.bind_some, toWaiting, look_read]
    rcases found toName m n with _ | ⟨a, b⟩ <;> exact ret rfl

theorem codes_spec (r : desk.room.Room P) (n : RName) :
    desk.room.Room.codes c o r n ⦃ b => b = true ↔ (toRoom r).Codes (toName n) ⦄ := by
  unfold desk.room.Room.codes desk.room.Room.codes_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine iter_loop _ (fun l (b : Bool) => (b = true ∨ ∃ x ∈ l, toName x.2 = toName n) ↔ (toRoom r).Codes (toName n)) _ _ _
    ⟨by rintro (h | ⟨x, hx, e⟩); exacts [absurd h Bool.false_ne_true, ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, e⟩], by
      rintro ⟨_, h, e⟩; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h; exact .inr ⟨x, hx, e⟩⟩ ?_ ?_
  · rintro ⟨k, y⟩ l b h
    simp only [desk.room.Room.codes_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, name_eq]
    cases b
    · exact ret ⟨_, rfl, by simpa using h⟩
    · exact ret ⟨_, rfl, by simpa using h⟩
  · intro b h
    simp only [desk.room.Room.codes_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, by simpa using h⟩

theorem members_le (hk : Known ch) (g : (toShelf s).Good B) {n : Name} {x : ℕ × List P}
    (h : (toShelf s).committee (toChain H ch) n = some x) : x.2.length ≤ 128 := by
  unfold Spec.Shelf.committee at h
  split_ifs at h
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hk.lists.1
  · cases h
    cases e : (toShelf s).voted.find? (·.1 = n.digest) with
    | none => exact hk.lists.2
    | some y => exact g.voted.2 y (List.mem_of_find?_eq_some e)
  all_goals
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hy)
    exact (hk.named z hz).2

theorem room_code (hP : Peers c o) (hk : Known ch) (g : (toRoom r).Good) (gs : (toShelf s).Good B) (p : P) (n : RName)
    (b : Slice U8) (out : desk.room.Out P) (hl : out.jobs.val.length < Usize.max) (sends) :
    desk.room.Room.code c o r (s, ch) p n b out ⦃ x => x.2.sends = out.sends ∧
      Desk.code ⟨toRoom r, toShelf s, sends, out.jobs.val.map toCode⟩ (toChain H ch) p (toName n) (bytes b.val) =
        ⟨toRoom x.1, toShelf s, sends, x.2.jobs.val.map toCode⟩ ⦄ := by
  unfold desk.room.Room.code Desk.code
  simp only [uncurry_apply_pair]
  refine spec_bind (committee_spec (H := H) gs.voted.1 ch n) fun x hx => ?_
  rcases x with _ | ⟨e, names⟩
  · rw [← hx]; exact ret ⟨rfl, rfl⟩
  have le := members_le hk gs hx.symm
  simp only [← hx, uncurry_apply_pair, deref, bind_tc_ok, Option.map_some, Option.bind_some]
  refine spec_bind (place_spec hP _ r.me (by simpa using le)) fun j hj => ?_
  rw [show place names.val.val (toRoom r).me = j.map (·.val) from by simpa [toRoom] using hj.symm]
  cases j with
  | none => exact ret ⟨rfl, rfl⟩
  | some k =>
    simp only [hP.clone, bind_tc_ok, Option.map_some]
    refine spec_bind (lane_spec n) fun l hl' => ?_
    have ek : byLane (p, l) = toLex (p, (toName n).lane) := by rw [← hl']; rfl
    rw [contains_eq _ _ hP.toLawful.byLane (r_coding g), bind_tc_ok, ek]
    by_cases q : look (toRoom r).coding (toLex (p, (toName n).lane)) = none
    · rw [show look (ChainStreams.read byLane toName r.coding) _ = none from q]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      refine spec_bind (codes_spec r n) fun y hy => ?_
      cases y
      · have nc : ¬ (toRoom r).Codes (toName n) := fun z => Bool.false_ne_true (hy.2 z)
        obtain ⟨old, m, e', hm⟩ := insert_eq core.core.clone.CloneGlobal hP.toLawful.byLane (r_coding g) (p, l) n
        simp only [Bool.false_eq_true, if_false, e', bind_tc_ok, uncurry_apply_pair]
        refine spec_bind (alloc.vec.Vec.push_spec _ _ hl) fun v hv => ret ⟨rfl, ?_⟩
        rw [if_pos ⟨q, nc⟩]
        simp only [with_coding (r := r) m, hm, ek, hv]
        simp [toCode, toRoom]
      · rw [if_pos rfl, if_neg fun z => z.2 (hy.1 rfl)]
        exact ret ⟨rfl, rfl⟩
    · rw [if_pos (show (look (ChainStreams.read byLane toName r.coding) _).isSome = true from Option.isSome_iff_ne_none.2 q),
        if_neg fun z => q z.1]
      exact ret ⟨rfl, rfl⟩

theorem room_eq (w : Words64) : ∃ k : Usize, desk.room.ROOM = ok k ∧ k.val = 260 := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have m : varve.setup.MAX_PARTIES.val = 128 := by simp [varve.setup.MAX_PARTIES]
  refine spec_imp_exists (?_ : desk.room.ROOM ⦃ k => k.val = 260 ⦄)
  unfold desk.room.ROOM
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega

theorem park_spec (w : Words64) (hP : Peers c o) (g : (toRoom r).Good) (p : P) (n : RName) (a : RAsked) (since : U64)
    (fresh : Bool) (F : Prop) (hF : fresh = true ↔ F) : desk.room.Room.park c o r p n (some a) since fresh ⦃ x =>
      toRoom x = (toRoom r).park p (toName n) (toAsked a) since.val F ⦄ := by
  unfold desk.room.Room.park Room.park
  obtain ⟨u, e, hu⟩ := remove_eq core.core.clone.CloneGlobal o hP.peer (r_parked g) p
  obtain ⟨k, ek, hk⟩ := room_eq w
  have ru := hu ▸ (r_parked g).erase (id p)
  simp only [e, ek, bind_tc_ok, uncurry_apply_pair, hP.clone]
  have last : ∀ m : Waiting, (do let (_, bm1) ← BTreeMap.insert core.core.clone.CloneGlobal o u p m
                                 ok ({ r with parked := bm1 } : desk.room.Room P)) ⦃ x =>
      toRoom x = { toRoom r with parked := put (toRoom r).parked p (toWaiting m) } ⦄ := by
    intro m
    obtain ⟨old, m', e', hm⟩ := insert_eq core.core.clone.CloneGlobal hP.peer ru p m
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact ret (by rw [with_parked, hm, hu, put_erase]; rfl)
  have fin : ∀ m : Waiting, Rises (ChainStreams.read toName toParked m) → m.items.length ≤ 260 →
      (do let i ← BTreeMap.len core.core.clone.CloneGlobal m
          let parked1 ← if i < k then
              if fresh then do let (_, parked2) ← BTreeMap.insert core.core.clone.CloneGlobal nameOrd m n (a, since); ok parked2
              else ok m
            else do
              let b ← BTreeMap.contains_key core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket _) nameOrd nameOrd m n
              if b then
                if fresh then do let (_, parked2) ← BTreeMap.insert core.core.clone.CloneGlobal nameOrd m n (a, since); ok parked2
                else ok m
              else ok m
          let (_, bm1) ← BTreeMap.insert core.core.clone.CloneGlobal o u p parked1
          ok ({ r with parked := bm1 } : desk.room.Room P)) ⦃ x => toRoom x = { toRoom r with
        parked := put (toRoom r).parked p (if ((toWaiting m).length < 260 ∨ (look (toWaiting m) (toName n)).isSome) ∧ F then
          put (toWaiting m) (toName n) (toAsked a, since.val) else toWaiting m) } ⦄ := by
    intro m rm lm
    obtain ⟨i, ei, hi⟩ := map_len m (by omega)
    have lt : i < k ↔ (toWaiting m).length < 260 := by rw [UScalar.lt_equiv, hi, hk]; simp [toWaiting]
    have has : BTreeMap.contains_key core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket _) nameOrd nameOrd m n =
        ok (look (toWaiting m) (toName n)).isSome := contains_eq _ _ reads_name rm n
    simp only [ei, bind_tc_ok, lt, has]
    cases fresh
    · have : ¬ F := fun z => Bool.false_ne_true (hF.2 z)
      simp only [Bool.false_eq_true, if_false, ite_self, bind_tc_ok, this, and_false]
      exact last m
    · obtain ⟨old, m', e', hm⟩ := insert_eq core.core.clone.CloneGlobal reads_name rm n (a, since)
      have put' := spec_mono (last m') (fun x hx => show toRoom x = { toRoom r with
        parked := put (toRoom r).parked p (put (toWaiting m) (toName n) (toAsked a, since.val)) } by rw [hx, toWaiting, hm]; rfl)
      simp only [if_true, e', bind_tc_ok, uncurry_apply_pair, hF.1 rfl, and_true]
      by_cases q : (toWaiting m).length < 260
      · simp only [q, if_true, true_or, bind_tc_ok]; exact put'
      · by_cases q' : (look (toWaiting m) (toName n)).isSome
        · simp only [q, q', if_true, if_false, or_true, bind_tc_ok]; exact put'
        · simp only [q, q', if_false, or_self, bind_tc_ok, Bool.false_eq_true]; exact last m
  rw [look_parked]
  cases hf : found id r.parked p with
  | none =>
    simp only [BTreeMapKVGlobal.new, bind_tc_ok]
    exact fin ⟨[]⟩ List.Pairwise.nil (by simp)
  | some m =>
    rw [bind_tc_ok]
    exact fin m (room_of g hf).1 (room_of g hf).2

theorem wait_room (w : Words64) (hP : Peers c o) (hk : Known ch) (g : (toRoom r).Good) (gs : (toShelf s).Good B) (p : P)
    (n : RName) (a : RAsked) (since : U64) (fresh : Bool) (now : ℕ) (codes : Prop)
    (hF : fresh = true ↔ codes ∨ now < since.val + 256) (sends jobs) :
    desk.room.Room.wait c o r s ch (p, n) (some a, since, fresh) ⦃ x =>
      Desk.wait ⟨toRoom r, toShelf s, sends, jobs⟩ (toChain H ch) p (toName n) (toAsked a) since.val now codes =
        ⟨toRoom x, toShelf s, sends, jobs⟩ ⦄ := by
  obtain ⟨k, d⟩ := n
  unfold desk.room.Room.wait Desk.wait
  have e3 : k &&& ~~~streams.SHARD < streams.TABLE ↔ (toName (k, d)).piece.kind < 3 := by
    rw [← piece_toName, kind_toName, UScalar.lt_equiv, kinds.2.2.2.1]
  simp only [uncurry_apply_pair, lift, bind_tc_ok, e3, deref]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (if (toName (k, d)).piece.kind < 3 then p ∈ (toChain H ch).names else
    (toShelf s).Allowed (toChain H ch) p (toName (k, d)) ∧ (toShelf s).Knows (toChain H ch) (toName (k, d)).piece)) ?_ fun b hb => ?_
  · split_ifs with q
    · refine spec_bind (place_spec hP _ p (by simpa using hk.lists.1)) fun j hj => ret ?_
      rw [← place_isSome, show place (toChain H ch).names p = _ from by simpa [toChain] using hj.symm]; simp
    · refine spec_bind (allowed_spec (H := H) hP gs.maps.2.1 ch hk.lists.1 p (k, d)) fun b hb => ?_
      cases b
      · exact ret (by simp [← hb])
      · rw [if_pos rfl, ← piece_toName]
        exact spec_mono (knows_spec (H := H) gs ch _) fun y hy => by simp [hy, hb.1 rfl]
  · cases b
    · rw [if_neg Bool.false_ne_true, if_neg fun z => Bool.false_ne_true (hb.2 z)]
      exact ret rfl
    · rw [if_pos rfl, if_pos (hb.1 rfl)]
      exact spec_mono (park_spec w hP g p (k, d) a since fresh _ hF) fun x hx => by rw [hx]

theorem send_all_spec (hP : Peers c o) (out : desk.room.Out P) (p : P) (v : alloc.vec.Vec streams.Message)
    (hl : out.sends.val.length + v.val.length ≤ Usize.max) : desk.room.send_all c out p v ⦃ x =>
      x.sends.val = out.sends.val ++ v.val.map (p, ·) ∧ x.jobs = out.jobs ⦄ := by
  unfold desk.room.send_all desk.room.send_all_loop
  rw [alloc.vec.IntoIteratorVec.into_iter]
  erw [bind_tc_ok]
  refine into_loop _ (fun l (x : desk.room.Out P) => x.sends.val ++ l.map (p, ·) = out.sends.val ++ v.val.map (p, ·) ∧
    x.jobs = out.jobs) _ _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro y l it it' x e ⟨h, hj⟩
    have : x.sends.val.length < Usize.max := by have := congrArg List.length h; simp at this; omega
    simp only [desk.room.send_all_loop.body, e]
    erw [bind_tc_ok, uncurry_apply_pair]
    simp only [hP.clone, bind_tc_ok]
    exact spec_bind (alloc.vec.Vec.push_spec _ _ this) fun u hu => ret ⟨_, rfl, by simp [hu, ← h], hj⟩
  · rintro it it' x e ⟨h, hj⟩
    simp only [desk.room.send_all_loop.body, e]
    erw [bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, by simpa using h, hj⟩

theorem saysTo_append {v u : alloc.vec.Vec (P × streams.Message)} {l : List (P × Message)} (h : SaysTo v l) {p : P}
    {m : alloc.vec.Vec streams.Message} {k : List Message} (hm : Says m k) (e : u.val = v.val ++ m.val.map (p, ·)) :
    SaysTo u (l ++ k.map (p, ·)) := by
  have := congrArg (List.map (p, ·)) hm
  simp only [SaysTo, e, List.map_append, List.map_map] at this h ⊢
  rw [h]; exact congrArg _ this
theorem saysTo_push {v u : alloc.vec.Vec (P × streams.Message)} {l : List (P × Message)} (h : SaysTo v l) {p : P}
    {m : streams.Message} {k : Message} (hm : toMessage m = some k) (e : u.val = v.val ++ [(p, m)]) : SaysTo u (l ++ [(p, k)]) := by
  simp only [SaysTo, e, List.map_append] at h ⊢
  simp [h, hm]
theorem saysTo_length {v : alloc.vec.Vec (P × streams.Message)} {l : List (P × Message)} (h : SaysTo v l) :
    v.val.length = l.length := by simpa using congrArg List.length h

theorem drop_session_spec (m : Waiting) (rm : Rises (ChainStreams.read toName toParked m)) (lm : m.items.length ≤ 260) :
    desk.room.drop_session m ⦃ x => toWaiting x = (toWaiting m).filter (3 ≤ ·.1.piece.kind) ⦄ := by
  have big := Rust.usize_big
  unfold desk.room.drop_session desk.room.drop_session_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine spec_bind (iter_loop _ (fun l (v : alloc.vec.Vec RName) => v.val.length + l.length ≤ 260 ∧
      v.val.map toName ++ ((l.map fun x => (toName x.1, toParked x.2)).filter fun x => !decide (3 ≤ x.1.piece.kind)).map (·.1) =
        ((toWaiting m).filter fun x => !decide (3 ≤ x.1.piece.kind)).map (·.1))
    (fun v => v.val.map toName = ((toWaiting m).filter fun x => !decide (3 ≤ x.1.piece.kind)).map (·.1)) _ _
    ⟨by simpa using lm, rfl⟩ ?_ ?_) fun v hv => ?_
  · rintro ⟨⟨k, d⟩, y⟩ l v ⟨h1, h2⟩
    have e3 : k &&& ~~~streams.SHARD < streams.TABLE ↔ ¬ 3 ≤ (toName (k, d)).piece.kind := by
      rw [← piece_toName, kind_toName, UScalar.lt_equiv, kinds.2.2.2.1, not_le]
    simp only [desk.room.drop_session_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, lift, e3]
    simp only [List.length_cons] at h1
    by_cases q : 3 ≤ (toName (k, d)).piece.kind
    · rw [if_neg (not_not.2 q)]
      exact ret ⟨_, rfl, by omega, by rw [← h2, List.map_cons, List.filter_cons_of_neg (by simpa using q)]⟩
    · rw [if_pos q]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun u hu => ret ⟨_, rfl, by simp [hu]; omega, ?_⟩
      rw [← h2, List.map_cons, List.filter_cons_of_pos (by simpa using q), hu]; simp
  · rintro v ⟨-, h2⟩
    simp only [desk.room.drop_session_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, by simpa using h2⟩
  · refine spec_mono (remove_all_spec reads_name rm _) fun x hx => ?_
    rw [show (alloc.vec.Vec.deref v).val = v.val by simp, hv] at hx
    exact hx.trans (erase_failing rm _)

theorem close_one_spec (hP : Peers c o) (g : (toRoom r).Good) (p : P) : desk.room.Room.close_one c o r p ⦃ x =>
    toRoom x = { toRoom r with parked := (toRoom r).parked.map fun y =>
      (y.1, if y.1 = p then y.2.filter (3 ≤ ·.1.piece.kind) else y.2) } ⦄ := by
  unfold desk.room.Room.close_one
  obtain ⟨back, e, h1, -, h3⟩ := change_eq hP.peer (r_parked g) p
  have lk := look_parked (r := r) p
  have key : ∀ j, look ((toRoom r).parked.map fun y => (y.1, if y.1 = p then y.2.filter (3 ≤ ·.1.piece.kind) else y.2)) j =
      (look (toRoom r).parked j).map fun y => if j = p then y.filter (3 ≤ ·.1.piece.kind) else y :=
    look_map _ (fun j (y : List (Name × Asked × ℕ)) => if j = p then y.filter (3 ≤ ·.1.piece.kind) else y)
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  cases hf : found id r.parked p with
  | none =>
    refine ret ?_
    rw [h1]
    refine room_ext rfl (rises_ext g.maps.1 (g.maps.1.map _) fun j => ?_) rfl
    rw [key]
    by_cases q : j = p
    · subst q; rw [lk, hf]; rfl
    · simp [q]
  | some m =>
    refine spec_bind (drop_session_spec m (room_of g hf).1 (room_of g hf).2) fun m' hm => ret ?_
    rw [with_parked, h3 m' (by rw [hf]; rfl)]
    refine room_ext rfl (rises_ext (g.maps.1.put ..) (g.maps.1.map _) fun j => ?_) rfl
    rw [key, look_put]
    by_cases q : j = p
    · subst q; simp [lk, hf, hm]
    · simp [q]; rfl

theorem close_all_spec (w : Words64) (hP : Peers c o) (g : (toRoom r).Good) (hs : (toRoom r).parked.length < 2 ^ 40) :
    desk.room.Room.close_all c o r ⦃ x => toRoom x = { toRoom r with
      parked := (toRoom r).parked.map fun x => (x.1, x.2.filter (3 ≤ ·.1.piece.kind)) } ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have len : r.parked.items.length < 2 ^ 40 := by simpa [toRoom] using hs
  unfold desk.room.Room.close_all desk.room.Room.close_all_loop
  refine spec_bind (keys_spec c hP.clone r.parked (by omega)) fun v hv => ?_
  have good : ∀ l : List P, ({ toRoom r with parked := (toRoom r).parked.map fun y =>
      (y.1, if y.1 ∈ l then y.2.filter (3 ≤ ·.1.piece.kind) else y.2) } : Room P).Good := fun l =>
    ⟨⟨g.maps.1.map _, g.maps.2⟩, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := g.rooms y hy
      dsimp only
      split_ifs
      exacts [⟨this.1.filter _, (List.length_filter_le ..).trans this.2⟩, this], g.once⟩
  refine Rust.index_loop _ (fun k x => toRoom x = { toRoom r with parked := (toRoom r).parked.map fun y =>
      (y.1, if y.1 ∈ v.val.take k then y.2.filter (3 ≤ ·.1.piece.kind) else y.2) }) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa using hi
    simp only [desk.room.Room.close_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, ht⟩
    refine spec_bind (close_one_spec hP (hx ▸ good _) t) fun y hy => ret ⟨_, rfl, ?_⟩
    rw [hy, hx, List.take_add_one, List.getElem?_eq_getElem hi, ← ht]
    simp only [List.map_map, Function.comp_def, Option.toList_some, List.mem_append, List.mem_singleton]
    refine room_ext rfl (List.map_congr_left fun z _ => congrArg _ ?_) rfl
    generalize v.val.take i.val = l
    by_cases q : z.1 = t
    · subst q; by_cases q' : z.1 ∈ l <;> simp [q']
    · simp [q]
  · intro it it' x e hx
    simp only [desk.room.Room.close_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine ret ⟨_, rfl, ?_⟩
    rw [hx]
    refine room_ext rfl (List.map_congr_left fun y hy => ?_) rfl
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [if_pos (by rw [List.take_of_length_le (by simp), hv]; exact List.mem_map.2 ⟨z, hz, rfl⟩)]

theorem room_close (w : Words64) (hP : Peers c o) (g : (toRoom r).Good) (hs : (toRoom r).parked.length < 2 ^ 40)
    (hc : r.coding.items.length < 2 ^ 60) (ht : r.turn.val < 2 ^ 63) :
    desk.room.Room.close c o r ⦃ x => toRoom x = (toRoom r).close ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  unfold desk.room.Room.close
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (P × U8) => v.val.map byLane =
    ((toRoom r).coding.filter fun x => !decide (3 ≤ x.2.kind)).map (·.1)) ?_ fun v hv => ?_
  · unfold desk.room.Room.ending desk.room.Room.ending_loop
    simp only [BTreeMap.iter, bind_tc_ok]
    refine iter_loop _ (fun l (v : alloc.vec.Vec (P × U8)) => v.val.length + l.length ≤ r.coding.items.length ∧
      v.val ++ (l.filter (·.2.1.val < 3)).map (·.1) = (r.coding.items.filter (·.2.1.val < 3)).map (·.1)) _ _ _ (by simp) ?_ ?_
    · rintro ⟨⟨p, i⟩, k, d⟩ l v ⟨h1, h2⟩
      have e3 : k < streams.TABLE ↔ k.val < 3 := by rw [UScalar.lt_equiv, kinds.2.2.2.1]
      simp only [desk.room.Room.ending_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair, e3, hP.clone, List.length_cons] at h1 ⊢
      split_ifs with q
      · step as ⟨v', hv'⟩
        exact ⟨_, rfl, by simp [hv']; omega, by simp [hv', ← h2, q]⟩
      · exact ret ⟨_, rfl, by omega, by simp [← h2, q]⟩
    · rintro v ⟨-, h2⟩
      simp only [desk.room.Room.ending_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair]
      refine ret ⟨_, rfl, ?_⟩
      simp only [List.filter_nil, List.map_nil, List.append_nil] at h2
      simp only [h2, toRoom, ChainStreams.read, List.filter_map, List.map_map, Function.comp_def, kind_toName]
      congr 1
      refine List.filter_congr fun x _ => ?_
      exact (decide_eq_decide.2 Nat.not_le.symm).trans decide_not
  refine spec_bind (remove_all_spec hP.toLawful.byLane (r_coding g) _) fun m hm => ?_
  have hm : ChainStreams.read byLane toName m = (toRoom r).coding.filter (3 ≤ ·.2.kind) := by
    rw [hm, ← erase_failing g.maps.2, ← hv]; simp [toRoom]
  step as ⟨t, et⟩
  have e : toRoom { r with coding := m, turn := t } =
      { toRoom r with coding := (toRoom r).coding.filter (3 ≤ ·.2.kind), turn := (toRoom r).turn + 1 } := by
    rw [← hm]; simp [toRoom, et]
  refine spec_mono (close_all_spec w hP (e ▸ ⟨⟨g.maps.1, g.maps.2.filter _⟩, g.rooms,
    g.once.sublist (List.filter_sublist.map _)⟩) hs) fun x hx => ?_
  rw [hx, e]; rfl
end Refine.ChainDesk
