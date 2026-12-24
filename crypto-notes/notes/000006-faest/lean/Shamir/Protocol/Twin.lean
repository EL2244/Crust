import Shamir.Protocol.Defs
/-! Two completed runs that differ by offsets keep the same public state. -/
namespace Faest.Shamir.Tw
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat} {G : Committee n} {F E : Full G} {θ : Offsets n} {r : Nat}

/-- The steps whose messages do not depend on a test of the proof. -/
def Plain : Op n → Prop
  | .certify .. | .verify .. | .opening .. | .give .. => False
  | .spread (.toss ..) => True
  | .spread _ => False
  | _ => True

def isDealing {ν : Nat} : Key ν → Bool | .deal .. | .input .. => true | _ => false

theorem readKey_map {ν : Nat} (keys : List (Key ν)) (f : Key ν → K) (key) :
    readKey keys (keys.map f) key = if key ∈ keys then f key else 0 := by
  unfold readKey
  split
  · rename_i h
    have := List.idxOf_lt_length_of_mem h
    simp [List.getD_eq_getElem?_getD, this]
  · rfl

theorem scale_zero {ν : Nat} (c : Table n ν) (i p) : c.scale 0 i p = 0 := by simp [Table.scale, times]

theorem op_eq (sh : Shifted F E θ) (r) : F.op r = E.op r := by simp only [Full.op, sh.path]
theorem H_eq (sh : Shifted F E θ) : F.H = E.H := by simp only [Full.H, sh.corrupt]
theorem got_eq (sh : Shifted F E θ) (r c i) : F.got r c i = E.got r c i := by simp only [Full.got, Full.op, sh.path, sh.sent]

theorem forces_plain (h : Plain (E.op r)) (j) : E.forces r j = false := by
  unfold Full.forces; revert h; cases E.op r <;> simp [Plain]
  rename_i o; cases o <;> simp

theorem message_plain (h : Plain (E.op r)) {j} (hj : E.Honest j) (i) : E.message r j i = (E.me r j).message (E.op r) i := by
  simp [Full.message, Full.messageOf, forces_plain h, show E.corrupt j = false from hj]

theorem state_succ (F : Full G) (r) {i} (_ : F.Honest i) : F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) := rfl

theorem secrets_eq {j} (tw : TwinAt F E θ r j) (q : Quiet F E θ r) (h : Plain (E.op r)) (i) :
    (F.me r j).secrets i (E.op r) = (E.me r j).secrets i (E.op r) := by
  unfold Quiet at q
  have one (it) (z : θ.hid E.path r it = 0) : (F.me r j).share it = (E.me r j).share it := funext fun p => by
    have := tw.share it p
    rw [z, scale_zero, K.add_zero] at this; exact this
  revert q h
  cases E.op r with
  | gamma => exact fun q _ => List.map_congr_left fun k hk => one _ (q k (List.mem_range.1 hk))
  | toss => exact fun q _ => List.map_congr_left fun k hk => one _ (q k (List.mem_range.1 hk))
  | spread o =>
    cases o with
    | toss => exact fun q _ => List.map_congr_left fun k hk => one _ (q k (List.mem_range.1 hk))
    | _ => exact fun _ h => h.elim
  | verify => exact fun _ h => h.elim
  | opening => exact fun _ h => h.elim
  | give => exact fun _ h => h.elim
  | _ => exact fun _ _ => rfl

theorem reveal_congr {a b : Me G} (e : a.i = b.i) {op : Op n} (h : op.parts = true → a.entry = b.entry) (j xs key) :
    a.reveal op j xs key = b.reveal op j xs key := by
  have k : a.packed xs = b.packed xs := by funext g q; simp only [Me.packed, e]
  cases key <;> simp only [Me.reveal, k]
  cases p : op.parts
  · simp
  · rw [h p]

theorem entry_plain {j} (tw : TwinAt F E θ r j) (h : Plain (E.op r)) (p : (E.op r).parts = true) : (F.me r j).entry = (E.me r j).entry := by
  have := tw.entry
  revert this h p
  cases E.op r <;> simp only [Op.parts, Plain, false_imp_iff, implies_true, Bool.false_eq_true]
  intro _ p t; subst p; exact t _ _ _ rfl

theorem named_mem {ps : List Product} {m p} (h : named ps m = some p) : p ∈ ps := List.mem_of_find?_eq_some h

theorem content_eq (sh : Shifted F E θ) {j} (hj : E.Honest j) (tw : TwinAt F E θ r j) (q : Quiet F E θ r) (h : Plain (E.op r)) {i key}
    (hk : key ∈ G.keys (E.op r) j i) (hd : isDealing key = false ∨ E.corrupt i = true) :
    (F.me r j).content (E.op r) i key = (E.me r j).content (E.op r) i key := by
  have deal : (F.me r j).dealing i key = (E.me r j).dealing i key := by
    rcases hd with hd | hd
    · cases key <;> simp only [isDealing, Source.dealing] at hd ⊢ <;> cases hd
    · exact sh.dealing r j i key hj hd hk
  have sec := secrets_eq tw q h i
  have rev : (F.me r j).reveal (E.op r) i ((F.me r j).secrets i (E.op r)) key = (E.me r j).reveal (E.op r) i ((E.me r j).secrets i (E.op r)) key := by
    rw [sec]; exact reveal_congr (a := F.me r j) (b := E.me r j) rfl (entry_plain tw h) ..
  unfold Quiet at q
  revert q h hk deal rev
  clear sec
  cases E.op r <;> cases key <;> intro q h hk deal rev <;> simp only [Me.content] <;>
    first | exact h.elim | with_reducible exact deal | with_reducible exact rev | skip
  · rename_i ps _ _ _ m
    cases e : named ps m with
    | none => simp only [Option.elim]
    | some p => simp only [Option.elim]; exact (by rw [q j hj p (named_mem e)])
  · simp only [Full.me, tw.heard]
  · simp only [Full.me, tw.published]
  · rename_i q' p ps s k
    simp only [Committee.keys, List.mem_map, List.mem_range, Key.sum.injEq, exists_eq_right] at hk
    refine q j hj _ ?_
    simp [List.getD_eq_getElem?_getD, hk]

/-- In a plain step, the messages to corrupt members are the same. -/
theorem message_eq (sh : Shifted F E θ) {j} (hj : E.Honest j) (tw : TwinAt F E θ r j) (q : Quiet F E θ r) (h : Plain (E.op r)) {c}
    (hc : E.corrupt c = true) : F.message r j c = E.message r j c := by
  have o := op_eq sh r
  rw [message_plain h hj, message_plain (o ▸ h) (by simpa [Full.Honest, sh.corrupt] using hj), o]
  exact List.map_congr_left fun key hk => content_eq sh hj tw q h hk (.inr hc)

theorem inbox_eq (sh : Shifted F E θ) (tw : Twin F E θ r) (q : Quiet F E θ r) (h : Plain (E.op r)) (i j) {key} (hd : isDealing key = false) :
    F.inbox r i j key = E.inbox r i j key := by
  have o := op_eq sh r
  by_cases hj : E.corrupt j = true
  · simp only [Full.inbox, Full.message, Full.messageOf, sh.corrupt, hj, o, got_eq sh, ite_true]
  · have hj : E.Honest j := by simpa using hj
    simp only [Full.inbox]
    rw [message_plain h hj, message_plain (o ▸ h) (by simpa [Full.Honest, sh.corrupt] using hj), o]
    show readKey _ (List.map _ (G.keys _ j i)) _ = readKey _ (List.map _ (G.keys _ j i)) _
    rw [readKey_map, readKey_map]
    split
    · rename_i m; exact content_eq sh hj (tw j hj) q h m (.inl hd)
    · rfl

theorem values_congr {a b : Inbox n G.ν} (h : ∀ g, a.group g = b.group g) (i op) : G.values i op a = G.values i op b := by
  simp only [Committee.values, h]

theorem accepts_congr {m m' : Me G} (e : m.i = m'.i) {a b : Inbox n G.ν} (h : ∀ j key, isDealing key = false → a j key = b j key) (op) :
    m.accepts op a = m'.accepts op b := by
  have g : ∀ g, a.group g = b.group g := fun g => funext fun j => funext fun p => h _ _ rfl
  have s : ∀ j k, a j (.sum k) = b j (.sum k) := fun j k => h _ _ rfl
  simp only [Me.accepts, e, g, s, values_congr g]

theorem values_eq (sh : Shifted F E θ) (tw : Twin F E θ r) (q : Quiet F E θ r) (h : Plain (E.op r)) (i) :
    G.values i (E.op r) (F.inbox r i) = G.values i (E.op r) (E.inbox r i) :=
  values_congr (fun _ => funext fun j => funext fun _ => inbox_eq sh tw q h i j rfl) ..

theorem length_message (sh : Shifted F E θ) (r j i) : (F.message r j i).length = (E.message r j i).length := by
  have one (X : Full G) (h : X.corrupt j = false) : (X.message r j i).length = (G.keys (X.op r) j i).length := by
    cases f : X.forces r i <;> simp [Full.message, Full.messageOf, h, f, Me.message, Full.me, Full.source]
  cases h : E.corrupt j
  · rw [one E h, one F (sh.corrupt ▸ h), op_eq sh]
  · simp only [Full.message, Full.messageOf, sh.corrupt, h, got_eq sh, ite_true]

theorem wellFormed_eq (sh : Shifted F E θ) (op r i) : G.wellFormed op i (F.message r · i) = G.wellFormed op i (E.message r · i) := by
  simp only [Committee.wellFormed, length_message sh]

/-- In a plain step, the tests have the same outcome. -/
theorem passes_eq (sh : Shifted F E θ) (tw : Twin F E θ r) (q : Quiet F E θ r) (h : Plain (E.op r)) (i) : F.passes r i = E.passes r i := by
  simp only [Full.passes, op_eq sh, wellFormed_eq sh]
  rw [accepts_congr (m := F.me r i) (m' := E.me r i) rfl (fun j _ hd => inbox_eq sh tw q h i j hd) _]

theorem total_eq (sh : Shifted F E θ) (tw : Twin F E θ r) (q : Quiet F E θ r) (h : Plain (E.op r)) (i A) {key} (hd : isDealing key = false) :
    (F.inbox r i).total A key = (E.inbox r i).total A key := by
  simp only [Inbox.total, inbox_eq sh tw q h i _ hd]

/-- No step but the first is an input, and the two rounds of a reveal follow each other. -/
inductive Fine : List (Op n) → Prop where
  | nil : Fine []
  | one {op l} : op.parts = false → (∀ o, op ≠ .spread o) → (∀ b u, op ≠ .input b u) → Fine l → Fine (op :: l)
  | two {op l} : op.parts = true → Fine l → Fine (.spread op :: op :: l)

theorem Fine.append {a b : List (Op n)} (ha : Fine a) (hb : Fine b) : Fine (a ++ b) := by
  induction ha with
  | nil => exact hb
  | one x y z _ ih => exact .one x y z ih
  | two x _ ih => exact .two x ih

theorem Fine.flatMap {α : Type} (l : List α) {f : α → List (Op n)} (h : ∀ a, Fine (f a)) : Fine (l.flatMap f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact (h a).append ih

theorem Fine.reveal (b : Bool) {op : Op n} (h : op.parts = b) (s : ∀ o, op ≠ .spread o) (i : ∀ b u, op ≠ .input b u) : Fine (reveal b op) := by
  cases b
  · exact .one h s i .nil
  · exact .two h .nil

theorem fine_certify (S : Settings n) (before m fresh extra) : Fine (S.certify before m fresh extra) :=
  .one rfl nofun nofun (.one rfl nofun nofun (.one rfl nofun nofun (.one rfl nofun nofun .nil)))

theorem fine_ops (S : Settings n) (inputs before i) : Fine (S.ops inputs before i) := by
  have c : Fine (if (freshWires inputs before).isEmpty then [] else S.certify before 0 (freshWires inputs before) []) := by
    split
    · exact .nil
    · exact fine_certify ..
  cases i with
  | coin => exact .one rfl nofun nofun .nil
  | mask => exact .one rfl nofun nofun .nil
  | layer => exact .one rfl nofun nofun (.one rfl nofun nofun .nil)
  | check =>
    refine .append (.flatMap _ fun m => .append ?_ (.one rfl nofun nofun ?_)) (.one rfl nofun nofun (.reveal _ rfl nofun nofun))
    · split
      · exact fine_certify ..
      · split
        · exact .nil
        · exact fine_certify ..
    · split
      · exact .reveal _ rfl nofun nofun
      · exact .one rfl nofun nofun .nil
  | opening => exact c.append (.reveal _ rfl nofun nofun)
  | give => exact c.append (.one rfl nofun nofun .nil)

theorem fine_from (S : Settings n) (inputs) (before rest) : Fine (S.opsFrom inputs before rest) := by
  induction rest generalizing before with
  | nil => exact .nil
  | cons i rest ih => exact (fine_ops ..).append (ih _)

theorem Fine.at {l : List (Op n)} (h : Fine l) (r) : (∀ b u, opAt l r ≠ .input b u) ∧ (∀ o, opAt l r = .spread o → o.parts = true ∧ opAt l (r + 1) = o) ∧
    ((opAt l r).parts = true → ∃ s, r = s + 1 ∧ opAt l s = .spread (opAt l r)) := by
  induction h generalizing r with
  | nil => exact ⟨nofun, nofun, nofun⟩
  | one x y z _ ih =>
    cases r with
    | zero => exact ⟨z, fun o e => absurd e (y o), fun p => absurd (x.symm.trans p) nofun⟩
    | succ r => exact ⟨(ih r).1, (ih r).2.1, fun p => let ⟨s, e, f⟩ := (ih r).2.2 p; ⟨s + 1, by omega, f⟩⟩
  | @two op l x _ ih =>
    match r with
    | 0 => exact ⟨nofun, fun o e => by cases e; exact ⟨x, rfl⟩, nofun⟩
    | 1 =>
      refine ⟨fun b u (e : op = _) => ?_, fun o (e : op = _) => ?_, fun _ => ⟨0, rfl, rfl⟩⟩ <;> rw [e] at x <;> cases x
    | r + 2 => exact ⟨(ih r).1, (ih r).2.1, fun p => let ⟨s, e, f⟩ := (ih r).2.2 p; ⟨s + 2, by omega, f⟩⟩

theorem op_succ {C P D} (g : E.Good C P D) : ∃ l, Fine l ∧ (∃ b u, E.op 0 = .input b u) ∧ ∀ r, E.op (r + 1) = opAt l r :=
  ⟨_, fine_from C.settings P.inputs [] (Three.follow C.listing E.out.opened), ⟨_, _, by rw [Full.op, g.path]; rfl⟩,
    fun r => by rw [Full.op, g.path]; rfl⟩

theorem input_zero {C P D} (g : E.Good C P D) {bits u} (e : E.op r = .input bits u) : r = 0 := by
  obtain ⟨l, f, -, h⟩ := op_succ g
  cases r with
  | zero => rfl
  | succ r => exact absurd (h r ▸ e) ((f.at r).1 _ _)

/-- The second round of a reveal follows the first. -/
theorem before_parts {C P D} (g : E.Good C P D) (p : (E.op r).parts = true) : ∃ s, r = s + 1 ∧ E.op s = .spread (E.op r) := by
  obtain ⟨l, f, ⟨_, _, z⟩, h⟩ := op_succ g
  cases r with
  | zero => rw [z] at p; cases p
  | succ r =>
    obtain ⟨s, e, x⟩ := (f.at r).2.2 (h r ▸ p)
    exact ⟨s + 1, by omega, by rw [h, h, x]⟩

theorem after_spread {C P D} (g : E.Good C P D) {o} (e : E.op r = .spread o) : o.parts = true ∧ E.op (r + 1) = o := by
  obtain ⟨l, f, ⟨_, _, z⟩, h⟩ := op_succ g
  cases r with
  | zero => rw [z] at e; cases e
  | succ r => rw [h] at e ⊢; exact (f.at r).2.1 o e

theorem found {l : Items} {it e} (h : l.zipIdx.find? (·.1.1 = it) = some e) : l[e.2]? = some e.1 := by
  have := List.mem_of_find?_eq_some h
  exact List.mk_mem_zipIdx_iff_getElem?.1 this

/-- The hidden value after the double sharings of step r. -/
def hidDrawn (θ : Offsets n) (path : List (Op n)) (r : Nat) (it : Item) : K :=
  ((opAt path r).draws.zipIdx.find? (·.1.1 = it)).elim (θ.hid path r it) fun e => Shamir.sum (θ.o r e.2)

theorem drawn_share (sh : Shifted F E θ) {i} (hi : E.Honest i) (tw : TwinAt F E θ r i) (it p) :
    ((F.me r i).drawn (E.op r) (F.inbox r i)).share it p =
      ((E.me r i).drawn (E.op r) (E.inbox r i)).share it p + (G.scheme.one E.H).scale (hidDrawn θ E.path r it) i p := by
  simp only [Me.drawn, hidDrawn]
  cases x : (opAt E.path r).draws.zipIdx.find? (·.1.1 = it) with
  | none => exact tw.share it p
  | some e => exact sh.double r i e.2 e.1 hi (found x) p

def plusDrawn (θ : Offsets n) (path : List (Op n)) (r : Nat) (it : Item) : Fin n → K :=
  ((opAt path r).draws.zipIdx.find? (·.1.1 = it)).elim (θ.hidPlus path r it) fun e => θ.o r e.2

theorem drawn_plus (sh : Shifted F E θ) {i} (hi : E.Honest i) (tw : TwinAt F E θ r i) (it) :
    ((F.me r i).drawn (E.op r) (F.inbox r i)).plus it = ((E.me r i).drawn (E.op r) (E.inbox r i)).plus it + plusDrawn θ E.path r it i := by
  simp only [Me.drawn, plusDrawn]
  cases x : (opAt E.path r).draws.zipIdx.find? (·.1.1 = it) with
  | none => exact tw.plus it
  | some e => exact sh.additive r i e.2 e.1 hi (found x)

theorem plus_succ (sh : Shifted F E θ) {i} (hi : E.Honest i) (tw : TwinAt F E θ r i) (it) :
    (F.state (r + 1) i).plus it = (E.state (r + 1) i).plus it + θ.hidPlus E.path (r + 1) it i := by
  have dp := drawn_plus sh hi tw
  rw [show F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) from rfl,
    show E.state (r + 1) i = (E.me r i).update (E.op r) (E.inbox r i) from rfl, op_eq sh]
  simp only [Offsets.hidPlus, plusDrawn, Full.op] at dp ⊢
  revert dp
  cases opAt E.path r <;> intro dp <;> exact dp _

theorem entry_spread (F : Full G) {o} (e : F.op r = .spread o) (i) :
    (F.state (r + 1) i).entry = fun g => G.scheme.unpacked ((F.inbox r i).group g) := by
  rw [show F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) from rfl, e]; rfl

theorem add_swap (a b c : K) : a + b + c = a + c + b := by grind

theorem twin_succ {C P D} (g : E.Good C P D) (sh : Shifted F E θ) (tw : Twin F E θ r) (q : Quiet F E θ r) : Twin F E θ (r + 1) := by
  intro i hi
  have t := tw i hi
  have hF : F.Honest i := by simpa [Full.Honest, sh.corrupt] using hi
  have eF := state_succ F r hF
  have eE := state_succ E r hi
  rw [op_eq sh] at eF
  have ds := drawn_share sh hi t
  have dp := plus_succ sh hi t
  have en : ∀ q' p s, E.op (r + 1) = .toss q' p s true → (F.state (r + 1) i).entry = (E.state (r + 1) i).entry := fun q' p s e => by
    obtain ⟨s', z, x⟩ := before_parts g (r := r + 1) (by rw [e]; rfl)
    cases z
    rw [e] at x
    rw [entry_spread E x, entry_spread F ((op_eq sh r).trans x)]
    exact funext fun _ => congrArg _ (funext fun j => funext fun _ => inbox_eq sh tw q (by rw [x]; trivial) i j rfl)
  have d1 : ((F.me r i).drawn (E.op r) (F.inbox r i)).pub = ((E.me r i).drawn (E.op r) (E.inbox r i)).pub := t.pub
  have d2 : ((F.me r i).drawn (E.op r) (F.inbox r i)).heard = ((E.me r i).drawn (E.op r) (E.inbox r i)).heard := t.heard
  have d3 : ((F.me r i).drawn (E.op r) (F.inbox r i)).tosses = ((E.me r i).drawn (E.op r) (E.inbox r i)).tosses := t.tosses
  have d4 : ((F.me r i).drawn (E.op r) (F.inbox r i)).gamma = ((E.me r i).drawn (E.op r) (E.inbox r i)).gamma := t.gamma
  have d5 : ((F.me r i).drawn (E.op r) (F.inbox r i)).published = ((E.me r i).drawn (E.op r) (E.inbox r i)).published := t.published
  have v := fun h => values_eq sh tw q h i
  have tot := fun h A key hd => total_eq sh tw q h i A (key := key) hd
  have ib := fun h j key hd => inbox_eq sh tw q h i j (key := key) hd
  have inp : ∀ bits u, E.op r = .input bits u → ∀ a b, (a, b) ∈ bits → ∀ p, (F.me r i).inputShare (F.inbox r i) a b p =
      (E.me r i).inputShare (E.inbox r i) a b p + (G.scheme.one E.H).scale (.ofBool (θ.x a b)) i p := fun bits u e a b m p => by
    have z := input_zero g e
    subst z
    exact sh.input bits u i a b hi e m p
  have ms := t.share
  have hh : ∀ it, θ.hid E.path (r + 1) it = match E.op r, it with
    | .take items, it => θ.hid E.path r ((items.lookup it).elim it .stock)
    | .input bits _, .wire (.input a b) => if (a, b) ∈ bits then .ofBool (θ.x a b) else 0
    | .layer ps .., .wire (.result m) =>
      if (named (Three.maskedOf ps) m).isSome then θ.hid E.path r (.wire (.mask m)) else hidDrawn θ E.path r it
    | _, _ => hidDrawn θ E.path r it := fun it => rfl
  have h0 : ∀ items, E.op r = .take items → ∀ it, hidDrawn θ E.path r it = θ.hid E.path r it := fun items e it => by
    simp only [hidDrawn, show opAt E.path r = _ from e, Op.draws]; rfl
  have mi : (F.me r i).i = i := rfl
  have mi' : (E.me r i).i = i := rfl
  have sF : (F.me r i).share = (F.state r i).share := rfl
  have sE : (E.me r i).share = (E.state r i).share := rfl
  generalize F.inbox r i = a at *
  generalize E.inbox r i = b at *
  generalize F.me r i = x at *
  generalize E.me r i = y at *
  generalize E.op r = op at *
  cases op with
  | input bits u =>
    refine ⟨fun it p => ?_, dp, ?_, ?_, ?_, ?_, ?_, en⟩ <;> rw [eF, eE] <;> try assumption
    rw [hh]
    simp only [Me.update]
    split
    · rename_i a b
      by_cases m : (a, b) ∈ bits
      · simp only [m, ite_true]; exact inp _ _ rfl a b m p
      · simp [m, scale_zero]
    · split
      · rename_i h1 _; cases h1
      · rename_i h1 h2; exact (h2 _ _ rfl).elim
      · rename_i h1 h2; cases h1
      · exact ds _ p
  | layer ps king via u =>
    have tot := tot trivial
    refine ⟨fun it p => ?_, dp, ?_, ?_, ?_, ?_, ?_, en⟩ <;> rw [eF, eE] <;> try assumption
    · rw [hh]
      simp only [Me.update]
      split
      · rename_i m
        cases e : named (Three.maskedOf ps) m with
        | none => simpa [e] using ds _ p
        | some w => simp only [e, Option.elim, Option.isSome, ite_true, sF, sE, ms, mi, mi', tot _ (.product _) rfl]; exact add_swap ..
      · split
        · rename_i h1 _; cases h1
        · rename_i h1 h2; cases h1
        · rename_i h1 h2; exact (h2 _ rfl).elim
        · exact ds _ p
    · simp only [Me.update, d1, tot _ (.product _) rfl]
    · simp only [Me.update, tot _ (.product _) rfl]
    · simp only [Me.update, d5, tot _ (.product _) rfl]
  | settle ps king via =>
    have ib := ib trivial
    refine ⟨fun it p => ?_, dp, ?_, ?_, ?_, ?_, ?_, en⟩ <;> rw [eF, eE] <;> try assumption
    rw [hh]
    simp only [Me.update]
    split
    · rename_i m
      cases e : named (ordinary ps) m with
      | none => simpa using ds _ p
      | some w => simp only [Option.elim, ds, d2, mi, mi', ib _ (.product _) rfl]; exact add_swap ..
    · exact ds _ p
  | reshare q' pl ps s =>
    have tot := tot trivial
    refine ⟨fun it p => ?_, dp, ?_, ?_, ?_, ?_, ?_, en⟩ <;> rw [eF, eE] <;> try assumption
    · rw [hh]
      simp only [Me.update]
      split
      · simp only [ds, mi, mi', tot _ (.sum _) rfl]; exact add_swap ..
      · exact ds _ p
    · simp only [Me.update, d5, tot _ (.sum _) rfl]
  | gamma q' s =>
    refine ⟨fun it p => ?_, dp, ?_, ?_, ?_, ?_, ?_, en⟩ <;> rw [eF, eE] <;> try assumption
    · rw [hh]; exact ds _ p
    · simp only [Me.update, d4, mi, mi', v trivial]
  | take items =>
    refine ⟨fun it p => ?_, dp, ?_, ?_, ?_, ?_, ?_, en⟩ <;> rw [eF, eE] <;> try assumption
    rw [hh]
    simp only [Me.update]
    rw [ds, h0 _ rfl]
  | toss q' pl s b' =>
    refine ⟨fun it p => ?_, dp, ?_, ?_, ?_, ?_, ?_, en⟩ <;> rw [eF, eE] <;> try assumption
    · rw [hh]; exact ds _ p
    · simp only [Me.update, d3, mi, mi', v trivial]
  | _ =>
    refine ⟨fun it p => ?_, dp, ?_, ?_, ?_, ?_, ?_, en⟩ <;> rw [eF, eE] <;> try assumption
    rw [hh]; exact ds _ p

end Faest.Shamir.Tw

namespace Faest.Shamir

theorem twinStep : TwinStep := by
  intro n G F E θ C P D g sh r
  induction r with
  | zero => exact fun _ i _ => ⟨fun _ _ => by simp [Full.state, Offsets.hid, Tw.scale_zero], fun _ => by simp [Full.state, Offsets.hidPlus], rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | succ r ih => exact fun q => Tw.twin_succ g sh (ih fun s h => q s (by omega)) (q r (by omega))

end Faest.Shamir
