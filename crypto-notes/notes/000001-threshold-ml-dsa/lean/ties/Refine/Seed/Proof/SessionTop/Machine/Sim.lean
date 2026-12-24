import Refine.Seed.Statement.SessionTop
import Refine.Seed.Proof.Session.Params

/-! # The machine on bytes follows the game's machine -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed (through)
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing File dom members dealers missing
  nodes runOf pairs capsule streamTo sharing parts dealing checked receive said reopens share Whole column countedCtx
  echoCtx fileOf entries slices shownOf tableOf)
open Refine.Seed.Session.Proof
attribute [local irreducible] rising

variable {Pr : Type} {st : setup.Setup} {G : Given Pr} {vk : Pr ⊕ Party → Vk} {z : Z st G}

/-! ## Choices under any instance -/

theorem ite_same {α : Sort _} {p q : Prop} {i : Decidable p} {j : Decidable q} {a b c d : α} (h : p ↔ q) (h1 : q → a = c)
    (h2 : ¬ q → b = d) : @ite α p i a b = @ite α q j c d := by
  by_cases k : q
  · rw [if_pos (h.2 k), if_pos k, h1 k]
  · rw [if_neg (mt h.1 k), if_neg k, h2 k]
theorem filter_same {α : Type} {p q : α → Prop} {i : DecidablePred p} {j : DecidablePred q} {s : Finset α}
    (h : ∀ a ∈ s, p a ↔ q a) : @filter α p i s = @filter α q j s := by
  ext a
  rw [@mem_filter α p i, @mem_filter α q j]
  exact and_congr_right (h a)
theorem in_sdiff {α : Type} {i : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @SDiff.sdiff _ (@instSDiff α i) s t ↔ a ∈ s ∧ a ∉ t := @mem_sdiff α i s t a
theorem in_erase {α : Type} {i : DecidableEq α} {s : Finset α} {a b : α} : a ∈ @erase α i s b ↔ a ≠ b ∧ a ∈ s :=
  @mem_erase α i a b s

/-! ## Bytes -/

def Bytes (l : List ℕ) : Prop := ∀ x ∈ l, x < 256

theorem ofBlock_length {n : ℕ} (x : Block n) : (ofBlock x).length = n := List.length_ofFn
theorem ofBlock_bytes {n : ℕ} (x : Block n) : Bytes (ofBlock x) := fun a ha => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact (x i).isLt
theorem toBlock_ofBlock {n : ℕ} (x : Block n) : toBlock n (ofBlock x) = x := funext fun i => Fin.ext <| by
  simp only [toBlock, ofBlock, Fin.val_ofNat]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (x i).isLt
theorem ofBlock_toBlock {n : ℕ} {l : List ℕ} (hb : Bytes l) (hl : l.length = n) : ofBlock (toBlock n l) = l := by
  refine List.ext_getElem (by rw [ofBlock_length, hl]) fun i h1 h2 => ?_
  simp only [toBlock, ofBlock, List.getElem_ofFn, Fin.val_ofNat]
  rw [List.getD_eq_getElem _ _ h2]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem h2))
theorem ofBlock_inj {n : ℕ} {x y : Block n} (h : ofBlock x = ofBlock y) : x = y := by
  rw [← toBlock_ofBlock x, h, toBlock_ofBlock]
attribute [local irreducible] ofBlock toBlock List.ofFn
theorem ctOf_some (x : Block 1568) : ctOf (ofBlock x) = some x := by
  rw [ctOf, if_pos (ofBlock_length x), toBlock_ofBlock]
theorem ctBytes_ctOf {c : List ℕ} (hb : Bytes c) (hl : c.length = 1568) : ctBytes (ctOf c) = c := by
  rw [ctOf, if_pos hl]; exact ofBlock_toBlock hb hl
theorem ctOf_ctBytes {c : Ct} (h : (ctBytes c).length = 1568) : ctOf (ctBytes c) = c := by
  rcases c with _ | c
  · cases h
  · exact ctOf_some c

theorem turn_turn (M : Finset F) (i : F) (d : F → Dig) : turn z M i (turn z M i d) = d := funext fun j => by
  unfold turn
  split_ifs
  · exact Equiv.swap_apply_self ..
  · rfl

theorem dom_map {α β : Type} (x : F → Option α) (g : F → α → β) :
    dom (p := model st) () (fun j => (x j).map (g j)) = dom (p := model st) () x := by
  ext j; simp [dom]

/-- A dealing names no part outside the committee, and its response is zero outside its nodes. -/
def Canon (z : Z st G) (M : Finset F) (i : F) (d : Dealing (F := F) (τ st G)) : Prop :=
  (∀ j ∉ (model st).committee (), d.1 j = absent z) ∧ ∀ x ∉ 0 :: following st.f.val M i, d.2 x = 0
/-- The digest of a part is none of the marks. -/
def Clean (z : Z st G) (y : Part (model st) (τ st G)) : Prop :=
  z.hash (.part (some y)) ∉ [absent z, failing z True, failing z False]
def partDown (a : Part (model st) (τ st G)) : Part (model st) (types st) := (ctBytes a.1, a.2)
def partUp (a : Part (model st) (types st)) : Part (model st) (τ st G) := (ctOf a.1, a.2)
def ctxDown (M : Finset F) : Ctx (S := Unit) (τ st G) → Ctx (S := Unit) (types st)
  | .sid s => .sid s | .run r => .run (r, M) | .counted c => .counted c | .echoed c => .echoed c
def postDown (vk : Pr ⊕ Party → Vk) (z : Z st G) (M : Finset F) (i : F) (y : Post (model st) (τ st G)) :
    Post (model st) (types st) :=
  (ctxDown M y.1, bodyDown vk z M i y.2.1, fun j => (y.2.2.1 j).map partDown, y.2.2.2)
def up (vk : Pr ⊕ Party → Vk) (z : Z st G) (M : Finset F) (X : Inbox (model st) (types st)) : Inbox (model st) (τ st G) :=
  fun i => (X i).map fun y => (bodyUp vk z M i y.1, y.2.1.map partUp, y.2.2)
def outDown (vk : Pr ⊕ Party → Vk) (z : Z st G) (i : F) (o : _root_.Seed.Session.Out (model st) (τ st G)) :
    _root_.Seed.Session.Out (model st) (types st) :=
  o.map fun o => (down vk z o.1, postDown vk z (dom (p := model st) () o.1.joins) i o.2)

theorem Clean.turn {y} (h : Clean z y) (P : Prop) (d : Dig) :
    z.hash (.part (some y)) = Equiv.swap (absent z) (failing z P) d ↔ z.hash (.part (some y)) = d := by
  simp only [Clean, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have : Equiv.swap (absent z) (failing z P) (z.hash (.part (some y))) = z.hash (.part (some y)) := by
    refine Equiv.swap_apply_of_ne_of_ne h.1 ?_
    by_cases p : P
    · rw [eq_true p]; exact h.2.1
    · rw [eq_false p]; exact h.2.2
  rw [← Equiv.symm_apply_eq, Equiv.symm_swap, this]

/-- The parameters of the two machines agree on the join list J. -/
structure Sim (vk : Pr ⊕ Party → Vk) (z : Z st G) (J : Joins (F := F) (τ st G)) (qA : Plan (model st) (types st))
    (eA : Env (model st) (types st)) (qB : Plan (model st) (τ st G)) (eB : Env (model st) (τ st G)) : Prop where
  me : eA.me = eB.me
  own : eA.own = eB.own
  run : qA.run () (joinsDown vk J) = (qB.run () J, dom (p := model st) () J)
  id : ∀ r i d, Canon z (dom (p := model st) () J) i d →
    qA.id (r, dom (p := model st) () J) i (turn z (dom (p := model st) () J) i d.1, d.2) = qB.id r i d
  counted : ∀ r M x, (∀ j ∉ (model st).committee (), x j = none) → qA.counted (r, M) x = qB.counted r x
  echoed : ∀ c x, (∀ j ∉ (model st).committee (), x j = none) → qA.echoed c x = qB.echoed c x
  part : ∀ y, qB.part y = z.hash (.part y)
  encaps : ∀ ek c, G.base.kemValid (ofBlock ek) → (qB.kem.encaps ek c).1.isSome ∧
    qA.kem.encaps (ofBlock ek) c = (ctBytes (qB.kem.encaps ek c).1, (qB.kem.encaps ek c).2)
  decaps : ∀ c, c.length = 1568 → Bytes c →
    qA.kem.decaps (qA.kem.keygen eA.seed).2 c = qB.kem.decaps (qB.kem.keygen eB.seed).2 (ctOf c)
  longKey : ∀ j ∈ (model st).committee (), qA.longKey ((model st).party () j) = ofBlock (qB.longKey ((model st).party () j)) ∧
    G.base.kemValid (ofBlock (qB.longKey ((model st).party () j)))
  check : qA.check = qB.check
  streamedA : ∀ M i, qA.streamed () M i = (following st.f.val M i).toFinset
  streamed : ∀ M i, qB.streamed () M i = (following st.f.val M i).toFinset
  low : qA.low = qB.low
  decCoin : qA.decCoin () = qB.decCoin ()
  decShown : qA.decShown () = qB.decShown ()
  decCol : qA.decCol () = qB.decCol ()
  flatA : qA.flat () = flat st
  flat : qB.flat () = flat st
  unflat : qA.unflat () = qB.unflat ()
  dealCoins : ∀ r M j, eA.dealCoins (r, M) j = eB.dealCoins r j
  fileCoins : ∀ r M j, eA.fileCoins (r, M) j = eB.fileCoins r j
  coin : ∀ r M, eA.part (r, M) = eB.part r
  blind : ∀ r M, eA.blind (r, M) = eB.blind r
  key : ∀ r M v j h κ, eA.key (r, M) v j h κ = eB.key r v j h κ
  pad : ∀ r M v j h κ, eA.pad (r, M) v j h κ = eB.pad r v j h κ
  stream : ∀ r M i j κ, eA.stream (r, M) i j κ = eB.stream r i j κ
  weigh : ∀ r M i d, eA.weigh (r, M) i d = eB.weigh r i (turn z (dom (p := model st) () J) i d)

/-- The digests of parts before the coin. -/
structure PartsAre (z : Z st G) (qA : Plan (model st) (types st)) : Prop where
  none : qA.part none = absent z
  whole : ∀ c r, c.length = 1568 → qA.part (some (c, r)) = z.hash (.part (some (ctOf c, r)))
  broken : ∀ P b, (if 1568 ≤ b.length then restOf st (b.drop 1568) else Option.none) = Option.none →
    qA.part (some (partOf st P b)) = absent z

/-- A file has a ciphertext for each party of M and for no other. -/
def FileOk (M : Finset F) (x : File (model st) (τ st G)) : Prop :=
  (∀ j, (x j).isSome ↔ j ∈ M) ∧ ∀ j, ∀ y ∈ x j, y.1.isSome

/-- What the steps read of the game's member. -/
structure Facts (z : Z st G) (m : Member (model st) (τ st G)) : Prop where
  valid : ∀ j, ∀ x ∈ m.joins j, G.base.kemValid (ofBlock x.1)
  held : ∀ i, ∀ d ∈ m.held i, i ∈ (model st).committee () ∧ Canon z (dom (p := model st) () m.joins) i d.1
  counted : ∀ i, ∀ d ∈ m.counted i, ∃ y, m.held i = some (d, y)
  told : ∀ i, ∀ j ∈ (m.tally i).2, j ∈ (dom (p := model st) () m.joins).erase i
  files : ∀ h, ∀ x ∈ m.files h, h ∈ (model st).committee () ∧
    FileOk ((model st).committee () \ dom (p := model st) () m.counted) x

/-- The digests of files, for the dealers D. -/
def FilesAre (D : Finset F) (qA : Plan (model st) (types st)) (qB : Plan (model st) (τ st G)) : Prop :=
  ∀ c h x, FileOk ((model st).committee () \ D) x → qA.fileId c h (fileDown x) = qB.fileId c h x
/-- The digests of slices, for the dealers D. -/
def SlicesAre (D : Finset F) (qA : Plan (model st) (types st)) (qB : Plan (model st) (τ st G)) : Prop :=
  ∀ y : Option (Columns st → F), (∀ a ∈ y, ∀ c, width st #D ≤ c.val → a c = 0) → qA.slice y = qB.slice y

variable {qA : Plan (model st) (types st)} {eA : Env (model st) (types st)} {qB : Plan (model st) (τ st G)}
  {eB : Env (model st) (τ st G)} {m : Member (model st) (τ st G)}

theorem members_down : members eA (down vk z m) = members eB m := dom_map _ _
theorem dealers_down : dealers eA (down vk z m) = dealers eB m := dom_map _ _
theorem missing_down : missing eA (down vk z m) = missing eB m := by
  unfold missing; rw [dealers_down (eB := eB)]
theorem share_down (i : F) : share (down vk z m) i = share m i := by
  unfold share down
  dsimp only
  cases m.held i <;> rfl
theorem whole_down : Whole eA (down vk z m) ↔ Whole eB m := by
  unfold Whole
  simp only [dealers_down (eB := eB), share_down]

variable (S : Sim vk z m.joins qA eA qB eB)
include S

theorem Sim.nodes_down (i : F) : nodes qA eA (down vk z m) i = nodes qB eB m i := by
  unfold nodes
  rw [members_down (eB := eB)]
  exact congrArg _ ((S.streamedA _ _).trans (S.streamed _ _).symm)
theorem Sim.mem_nodes {i x : F} : x ∈ nodes qB eB m i ↔ x ∈ 0 :: following st.f.val (members eB m) i := by
  unfold nodes
  rw [show qB.streamed eB.s _ _ = _ from S.streamed _ _, @mem_insert F (fun a b => propDecidable (a = b)), List.mem_toFinset,
    List.mem_cons]
theorem Sim.run_down : runOf qA eA (down vk z m) = (runOf qB eB m, members eB m) := S.run
theorem Sim.pairs_down (j h : F) (κ : Key) : pairs qA eA (down vk z m) j h κ = pairs qB eB m j h κ := funext fun v => by
  unfold pairs
  rw [S.run_down, S.key, S.pad]
theorem Sim.column_down (j : F) : column qA eA (down vk z m) j = column qB eB m j := by
  unfold column
  simp only [share_down, dealers_down (eB := eB), S.low]
theorem Sim.checked_down (i j : F) (d : Dealing (F := F) (τ st G)) (κ : Key) (r) :
    checked qA eA (down vk z m) i j (turn z (members eB m) i d.1, d.2) κ r = checked qB eB m i j d κ r := by
  unfold checked
  rw [S.run_down, S.nodes_down]
  simp only [S.stream, S.weigh, S.check]
  erw [turn_turn]
  exact ite_same Iff.rfl (fun _ => rfl) fun _ => rfl

variable (valid : ∀ j, ∀ x ∈ m.joins j, G.base.kemValid (ofBlock x.1))
include valid

theorem Sim.capsule_down (j : F) :
    capsule qA eA (down vk z m) j = (capsule qB eB m j).map fun c => (ctBytes c.1, c.2) := by
  unfold capsule
  rw [S.run_down, S.dealCoins]
  show (joinsDown vk m.joins j).map _ = _
  unfold joinsDown
  rcases e : m.joins j with _ | x
  · rfl
  · exact congrArg some (S.encaps _ _ (valid j x e)).2
theorem Sim.streamTo_down (j : F) : streamTo qA eA (down vk z m) j = streamTo qB eB m j := by
  unfold streamTo
  rw [S.capsule_down valid, S.run_down, S.me]
  rcases capsule qB eB m j with _ | c
  · rfl
  · exact S.stream ..
theorem Sim.sharing_down (j : F) : sharing qA eA (down vk z m) j = sharing qB eB m j := by
  unfold sharing
  simp only [S.nodes_down, S.streamTo_down valid, S.me, S.own, S.pairs_down, S.run_down, S.coin, S.blind]
  exact congrArg (through _ · j) (funext fun _ => ite_same Iff.rfl (fun _ => rfl) fun _ => rfl)
theorem Sim.parts_down (j : F) : parts qA eA (down vk z m) j = (parts qB eB m j).map partDown := by
  unfold parts
  rw [members_down (eB := eB), S.capsule_down valid, S.me, S.nodes_down, S.sharing_down valid, S.streamTo_down valid]
  split_ifs <;> cases capsule qB eB m j <;> rfl
theorem Sim.parts_some {j : F} {y} (h : parts qB eB m j = some y) : y.1.isSome := by
  unfold parts capsule at h
  split_ifs at h <;> rcases e : m.joins j with _ | x <;> rw [e] at h <;> cases h <;> exact (S.encaps _ _ (valid j x e)).1

omit S valid in
theorem PartsAre.down (P : PartsAre z qA) {y : Option (Part (model st) (τ st G))} (h : ∀ a ∈ y, a.1.isSome) :
    qA.part (y.map partDown) = z.hash (.part y) := by
  rcases y with _ | ⟨_ | c, r⟩
  · exact P.none
  · cases h _ rfl
  · exact (P.whole _ r (ofBlock_length c)).trans (by rw [ctOf_some])

theorem Sim.dealing_down (P : PartsAre z qA) (cl : ∀ j, ∀ y ∈ parts qB eB m j, Clean z y) :
    dealing qA eA (down vk z m) = (turn z (members eB m) eB.me (dealing qB eB m).1, (dealing qB eB m).2) := by
  have e1 : (fun j => qA.part (parts qA eA (down vk z m) j)) = fun j => qB.part (parts qB eB m j) := funext fun j => by
    rw [S.parts_down valid, P.down fun a ha => S.parts_some valid ha, S.part]
  have e2 : turn z (members eB m) eB.me (fun j => qB.part (parts qB eB m j)) = fun j => qB.part (parts qB eB m j) := by
    funext j
    unfold turn
    split_ifs with hj
    · obtain ⟨h1, h2⟩ := mem_erase.1 hj
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_dom.1 h2).2
      obtain ⟨w, hw⟩ := Params.parts_some qB h2 h1 hx
      simp only [hw, S.part]
      exact (((cl j _ hw).turn _ _).2 rfl).symm
    · rfl
  unfold dealing
  simp only [e1, S.run_down, S.me, S.nodes_down, S.sharing_down valid, S.weigh, S.check]
  erw [e2]
  exact Prod.ext rfl (funext fun _ => ite_same Iff.rfl (fun _ => rfl) fun _ => rfl)

omit valid in
theorem Sim.said_down (X : Inbox (model st) (types st)) {i d} (h : Canon z (members eB m) i d) (b : Bool) :
    said qA eA (down vk z m) X i (turn z (members eB m) i d.1, d.2) b = said qB eB m (up vk z (members eB m) X) i d b := by
  unfold said
  rw [members_down (eB := eB), S.run_down]
  erw [S.id _ _ _ h]
  refine filter_same fun j _ => ?_
  unfold up
  rcases X j with _ | ⟨y, a, c⟩
  · simp
  · cases y <;> simp [bodyUp]

theorem Sim.reopens_down (P : PartsAre z qA) (X : Inbox (model st) (types st)) {i j} (hj : j ∈ (members eB m).erase i) (d)
    (cl : ∀ y a c r k, X i = some (.answer y, a, c) → y j = some r → m.joins j = some k →
      Clean z ((qB.kem.encaps k.1 r.1).1, r.2)) :
    reopens qA eA (down vk z m) X i j (turn z (members eB m) i d.1, d.2) ↔
      reopens qB eB m (up vk z (members eB m) X) i j d := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (mem_dom.1 (mem_erase.1 hj).2).2
  have hk' : (down vk z m).joins j = some (ofBlock k.1, unname st G vk k.2) := by
    show joinsDown vk m.joins j = _
    rw [joinsDown, hk]; rfl
  have key : ∀ y a c r, X i = some (.answer y, a, c) → y j = some r →
      ((qA.part (some ((qA.kem.encaps (ofBlock k.1) r.1).1, r.2)) = turn z (members eB m) i d.1 j ∧
      (checked qA eA (down vk z m) i j (turn z (members eB m) i d.1, d.2) (qA.kem.encaps (ofBlock k.1) r.1).2 r.2).isSome) ↔
      qB.part (some ((qB.kem.encaps k.1 r.1).1, r.2)) = d.1 j ∧
      (checked qB eB m i j d (qB.kem.encaps k.1 r.1).2 r.2).isSome) := fun y a c r h1 h2 => by
    obtain ⟨e1, e2⟩ := S.encaps k.1 r.1 (valid j k hk)
    have e3 : qA.part (some (ctBytes (qB.kem.encaps k.1 r.1).1, r.2)) = _ :=
      P.down (y := some ((qB.kem.encaps k.1 r.1).1, r.2)) fun a ha => by cases ha; exact e1
    rw [e2, S.checked_down, S.part]
    dsimp only
    rw [e3, turn, if_pos hj]
    exact and_congr_left fun _ => (cl y a c r k h1 h2 hk).turn _ _
  unfold reopens
  constructor
  · rintro ⟨y, a, c, r, k', h1, h2, h3, h4⟩
    obtain rfl := Option.some.inj (hk'.symm.trans h3)
    exact ⟨y, a.map partUp, c, r, k, by rw [up, h1]; rfl, h2, hk, (key y a c r h1 h2).1 h4⟩
  · rintro ⟨y, a, c, r, k', h1, h2, h3, h4⟩
    obtain rfl := Option.some.inj (hk.symm.trans h3)
    unfold up at h1
    obtain ⟨⟨b, a', c'⟩, h5, h6⟩ := Option.map_eq_some_iff.1 h1
    cases b <;> cases h6
    exact ⟨y, a', c', r, _, h5, h2, hk', (key y a' c' r h5 h2).2 h4⟩

omit valid in
theorem Sim.counted_down (h : ∀ i, ∀ d ∈ m.counted i, i ∈ (model st).committee () ∧ Canon z (members eB m) i d) :
    countedCtx qA eA (down vk z m) = countedCtx qB eB m := by
  unfold countedCtx
  rw [S.run_down, ← S.counted _ (members eB m)]
  · congr 1
    funext i
    show ((m.counted i).map _).map _ = _
    rcases e : m.counted i with _ | d
    · rfl
    · exact congrArg some (S.id _ _ _ (h i d e).2)
  · intro j hj
    rcases e : m.counted j with _ | d
    · rfl
    · exact absurd (h j d e).1 hj

omit valid in
theorem Sim.echo_down (h : ∀ i, ∀ d ∈ m.counted i, i ∈ (model st).committee () ∧ Canon z (members eB m) i d)
    (hf : ∀ h, ∀ x ∈ m.files h, h ∈ (model st).committee () ∧ ∀ c, qA.fileId c h (fileDown x) = qB.fileId c h x) :
    echoCtx qA eA (down vk z m) = echoCtx qB eB m := by
  unfold echoCtx
  rw [S.counted_down h, ← S.echoed]
  · congr 1
    funext i
    show ((m.files i).map _).map _ = _
    rcases e : m.files i with _ | d
    · rfl
    · exact congrArg some ((hf i d e).2 _)
  · intro j hj
    rcases e : m.files j with _ | d
    · rfl
    · exact absurd (hf j d e).1 hj

omit valid in
theorem Sim.fileOf_down : fileOf qA eA (down vk z m) = fileDown (fileOf qB eB m) := funext fun j => by
  unfold fileOf fileDown
  simp only [missing_down (eB := eB), whole_down (eB := eB)]
  split_ifs with h
  · obtain ⟨e1, e2⟩ := S.longKey j (in_sdiff.1 h.1).1
    have e3 := (S.encaps _ (eB.fileCoins (runOf qB eB m) j) e2).2
    rw [S.run_down, S.fileCoins, S.column_down, S.me]
    erw [e1, e3, S.pairs_down]
    rfl
  · rfl

omit valid in
theorem Sim.entries_down (g) : entries qA eA (down vk z m) g = entries qB eB m g := by
  unfold entries
  simp only [dealers_down (eB := eB), S.column_down, share_down]
  exact funext fun _ => funext fun _ => ite_same Iff.rfl (fun _ => rfl) fun _ => rfl
omit valid in
theorem Sim.slices_down (g) : slices qA eA (down vk z m) g = slices qB eB m g := funext fun j => by
  unfold slices
  rw [members_down (eB := eB), dealers_down (eB := eB), S.entries_down]
  erw [S.flatA, S.flat]
omit valid in
theorem Sim.shownOf_down (g) : shownOf qA eA (down vk z m) g = shownOf qB eB m g := by
  unfold shownOf
  simp only [missing_down (eB := eB), S.column_down]
  exact funext fun _ => ite_same Iff.rfl (fun _ => rfl) fun _ => rfl

end Refine.Seed.SessionTop.Proof.Machine
