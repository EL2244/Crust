import MoulinHelped.Sealed.OnBytes.Wire
import Refine.MoulinHelped.Proof.Wire.Back
import Refine.MoulinHelped.Proof.Wire.Tasks
import MoulinHelped.Proof.LinkShape
/-! # The formats of the game on bytes against those of a session: definitions, and how a reply is cut -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Classical Finset Function Common MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (Mac)
open Refine.Helped (Tables Here RoundOk Flies Sound isListed isTagged partyList)
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {X : Tables} {H : Here G} {f : Face G} {N : Setting G V} {t : MoulinHelped.Task G} {i j : Party G}
  {x : Cut G} {c p : Bytes} {d : ℕ} {g : MoulinHelped.Field G} {l : Link G}

/-- The run f and the state H stand at one round. -/
structure Facing (f : Face G) (H : Here G) : Prop where
  (task : f.task = H.l.task) (fields : (linkOf f H.l.party).fields = H.l.fields) (picks : (linkOf f H.l.party).picks = H.l.picks)
  (echo : f.echo = H.echo) (lists : f.lists = H.lists) (spread : f.spread = H.spread)
/-- The state H stands at the round of the batch t that follows d replies. -/
structure Rounding (t : MoulinHelped.Task G) (d : ℕ) (H : Here G) : Prop where
  (task : (roundAt t d).1 = H.l.task) (fields : (roundAt t d).2 = H.l.fields)
/-- The name of a field with tags, and the form of what a tag of party j covers. -/
def nameOf : MoulinHelped.Field G → String | .echo w .. | .batched w _ => w | _ => ""
def formAt (t : MoulinHelped.Task G) (g : MoulinHelped.Field G) (j : Party G) : MoulinHelped.Form := match g with | .batched .. => (g.piece t).1 | _ => g.entry t j
def isSpread : MoulinHelped.Field G → Bool | .batched .. => true | _ => false
/-- The round has one field with tags at most, its name and the length tell the form, and each signer is a receiver. -/
structure Knows (l : Link G) : Prop where
  one : ∀ g ∈ l.fields, ∀ g' ∈ l.fields, isTagged g → isTagged g' → g = g'
  back : ∀ g ∈ l.fields, isTagged g → ∀ j e, let y := MoulinHelped.pack (formAt l.task g j) e
    MoulinHelped.unpack (formOf (text (nameOf g) ++ l.picks) y.length) y = cut (Form.span (formAt l.task g j)) e
  short : ∀ g ∈ l.fields, (text (nameOf g) ++ l.picks).length < 2 ^ 64
  heard : ∀ g ∈ l.fields, isTagged g → ∀ i ∈ l.task.holders, ∀ j ∈ g.senders l.task, j ≠ i → i ∈ g.targets l.task j
  sent : ∀ g ∈ l.fields, isTagged g → (g.senders l.task).toFinset = l.task.parties
  plain : l.task.receivers = ∅
/-- The last step of H fits the fields of its round. -/
structure Fitted (H : Here G) : Prop where
  sources : ∀ j ∈ H.echo.erase H.l.party, ∃ g ∈ H.l.fields, isTagged g ∧ j ∈ g.sources H.l.task H.l.party
  sends : ∀ g ∈ H.l.fields, isTagged g → H.l.party ∈ g.senders H.l.task → H.l.party ∈ H.echo
  kind : ∀ g ∈ H.l.fields, isTagged g → H.spread = isSpread g
  own : ∀ g ∈ H.l.fields, isListed g → H.l.party ∈ g.senders H.l.task → g.entry H.l.task H.l.party ≠ [] → H.lists ∧ ¬ H.spread
/-- The entries of the message b have the forms that its tags cover. -/
def Canon (l : Link G) (b : Message G) : Prop := ∀ g ∈ l.fields, isTagged g → l.party ∈ g.senders l.task → ∀ j,
  b.entry j = if isSpread g then cut (Form.span (g.piece l.task).1) (b.entry j) else cut (Form.span (g.entry l.task l.party)) (b.entry l.party)
/-- A step lists its entry where the round has a place for it. -/
def Lists {O : Type} (t : MoulinHelped.Task G) (i : Party G) (F : List (MoulinHelped.Field G)) (s : Outgoing G O) : Prop :=
  ∀ g ∈ F, isListed g → i ∈ g.senders t → g.entry t i ≠ [] → s.lists ∧ ¬ s.spread

theorem linkOf_task (f : Face G) (j : Party G) : (linkOf f j).task = f.task := by unfold linkOf; dsimp only; split <;> rfl
theorem linkOf_party (f : Face G) (j : Party G) : (linkOf f j).party = j := by unfold linkOf; dsimp only; split <;> rfl
theorem linkOf_fields (f : Face G) (i j : Party G) : (linkOf f j).fields = (linkOf f i).fields := by unfold linkOf; dsimp only; split <;> rfl
theorem linkOf_picks (f : Face G) (i j : Party G) : (linkOf f j).picks = (linkOf f i).picks := by unfold linkOf; dsimp only; split <;> rfl
theorem linkAt_task (t : MoulinHelped.Task G) (d : ℕ) (i : Party G) : (linkAt t d i).task = (roundAt t d).1 := rfl
theorem linkAt_party (t : MoulinHelped.Task G) (d : ℕ) (i : Party G) : (linkAt t d i).party = i := rfl
theorem linkAt_fields (t : MoulinHelped.Task G) (d : ℕ) (i : Party G) : (linkAt t d i).fields = (roundAt t d).2 := rfl
/-- A run with no request among its replies stands at the round that the count of its replies names. -/
theorem linkOf_batch (h : ∀ r ∈ f.past, r.request.1 = []) (j : Party G) :
    (linkOf f j).fields = f.task.rounds.getD f.past.length [] ∧ (linkOf f j).picks = [] := by
  have e : f.depth = f.past.length := List.findIdx_eq_length.2 fun r hr => by simp [h r hr]
  unfold linkOf; dsimp only; rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩
theorem facing_batch (h : ∀ r ∈ f.past, r.request.1 = []) (ht : f.task = H.l.task) (hn : f.past.length = H.l.n) (hz : H.l.attempts = 0) (hp : H.l.picks = [])
    (e : f.echo = H.echo) (a : f.lists = H.lists) (b : f.spread = H.spread) : Facing f H :=
  ⟨ht, by rw [(linkOf_batch h _).1, Link.fields, if_pos hz, ht, hn], by rw [(linkOf_batch h _).2, hp], e, a, b⟩
theorem rounding_early (ht : H.l.task = t) (hn : H.l.n = d) (hz : H.l.attempts = 0) (h : t.slots = 0 ∨ d < 18) : Rounding t d H := by
  have c : ¬ (t.slots ≠ 0 ∧ 18 ≤ d) := by omega
  exact ⟨by simp only [roundAt, if_neg c, ht], by simp only [roundAt, if_neg c, Link.fields, if_pos hz, ht, hn]⟩
theorem rounding_late (ht : H.l.task = t.afterCommit) (hn : H.l.n + 1 = d) (hz : H.l.attempts = 0) (hk : t.slots ≠ 0) (h : 18 ≤ d) : Rounding t d H := by
  have c : t.slots ≠ 0 ∧ 18 ≤ d := ⟨hk, h⟩
  exact ⟨by simp only [roundAt, if_pos c, ht], by simp only [roundAt, if_pos c, Link.fields, if_pos hz, ht, show d - 1 = H.l.n by omega]⟩

theorem cut_split (l : Link G) (c p : Bytes) :
    l.cut c p = (commonCut l.task l.fields c).bind fun a => (ownCut l p).map fun b => ⟨a.cs, b.ps⟩ := by
  unfold Link.cut commonCut ownCut
  dsimp only
  generalize cutBy _ c = u; generalize cutBy _ p = v
  cases u <;> cases v <;> rfl
theorem ownCut_congr {l l' : Link G} (a : l.task = l'.task) (b : l.party = l'.party) (e : l.fields = l'.fields) (p : Bytes) : ownCut l p = ownCut l' p := by
  simp only [ownCut, a, b, e]
theorem cut_congr {l l' : Link G} (a : l.task = l'.task) (b : l.party = l'.party) (e : l.fields = l'.fields) (c p : Bytes) : l.cut c p = l'.cut c p := by
  rw [cut_split, cut_split, ownCut_congr a b e, a, e]
theorem cut_parts (hx : l.cut c p = some x) : commonCut l.task l.fields c = some ⟨x.cs, []⟩ ∧ ownCut l p = some ⟨[], x.ps⟩ := by
  rw [cut_split] at hx
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨ha.trans ?_, hb.trans ?_⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ha; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb; rfl
theorem cut_none (hx : l.cut c p = none) : commonCut l.task l.fields c = none ∨ ownCut l p = none := by
  rw [cut_split] at hx
  cases h : commonCut l.task l.fields c with
  | none => exact .inl rfl
  | some a => rw [h] at hx; exact .inr (by simpa using hx)
theorem served_iff (s : MoulinHelped.Stream) : ∀ k m n, Served s k m n ↔ Refine.Helped.Served s k m n
  | 0, _, _ => Iff.rfl
  | k + 1, _, _ => and_congr Iff.rfl (served_iff s k ..)
theorem ofFn_block {n : ℕ} {y : Bytes} (h : y.length = n) : List.ofFn (block n y 0) = y := by
  subst h; exact List.ext_getElem (by simp) fun k h1 h2 => by simp [block, List.getElem?_eq_getElem h2]

/-- The identifier that the common part carries. -/
theorem landing_sid {rid : Dig} (n0 : H.l.n ≠ 0) (sid : H.l.sid = List.ofFn rid) (x : Cut G) (c : Bytes) : (H.landingAt X x c).r.sid = rid := by
  funext n
  show (H.ridAt X x).getD n 0 = rid n
  rw [Here.ridAt, if_neg n0, sid, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
theorem common_at {rid : Dig} {u : MoulinHelped.Stream} (R : Rounding t d H) (n0 : H.l.n ≠ 0) (hx : H.l.cut c p = some x)
    (hu : u = H.auditAt X x) : N.wire.common t d rid u c = some { (H.landingAt X x c).r with
      sid := if d = 1 then block 64 x.word 0 else rid
      audited := if d = 2 ∧ ¬ Served u t.audits t.candidates 0 then ∅ else (H.landingAt X x c).r.audited } := by
  show commonAt t d rid u c = _
  unfold commonAt
  dsimp only
  rw [R.task, R.fields, (cut_parts hx).1, Option.map_some, hu]
  refine congrArg some ?_
  have e : ¬ ((H.linkAt X x c).n = 1) := show ¬ (H.l.n + 1 = 1) by omega
  simp only [Here.landingAt, Link.common, e, false_and, if_false]
  rfl
theorem common_same {rid : Dig} {u : MoulinHelped.Stream} (R : Rounding t d H) (n0 : H.l.n ≠ 0) (sid : H.l.sid = List.ofFn rid) (hx : H.l.cut c p = some x)
    (hu : u = H.auditAt X x) (d1 : d ≠ 1) (d2 : d = 2 → Served u t.audits t.candidates 0) : N.wire.common t d rid u c = some (H.landingAt X x c).r := by
  rw [common_at R n0 hx hu, if_neg d1, if_neg fun h => h.2 (d2 h.1), ← landing_sid (X := X) n0 sid x c]
theorem word_at (R : Rounding t 2 H) (hx : H.l.cut c p = some x) : N.wire.word t c = x.word := by
  have e : t = H.l.task := Eq.trans (by simp [roundAt]) R.task
  show (commonCut t (roundAt t 2).2 c).elim [] (·.word) = _
  rw [R.fields, e, (cut_parts hx).1]; rfl
theorem own_at {e : Vals} (R : Rounding t d H) (hi : H.l.party = i) (he : e = H.l.last.entry i) (hx : H.l.cut c p = some x) :
    N.wire.own t d i e p = some ((H.linkAt X x c).received x, tagIn x) := by
  show (ownCut { linkAt t d i with last := { entry := fun _ => e } } p).map _ = _
  rw [ownCut_congr (l := { linkAt t d i with last := { entry := fun _ => e } }) (l' := H.l) R.task hi.symm R.fields, (cut_parts hx).2, Option.map_some]
  refine congrArg some (Prod.ext ?_ rfl)
  funext b j
  have a : (linkAt t d i).task = H.l.task := R.task
  show Link.received _ _ b j = Link.received _ _ b j
  unfold Link.received
  simp only [a, linkAt_party, show (H.linkAt X x c).task = H.l.task from rfl, show (H.linkAt X x c).party = i from hi,
    show (H.linkAt X x c).last = H.l.last from rfl]
  split
  · rfl
  · split
    · next h => rw [h, he]
    · rfl
/-- A reply that is not cut is not read. -/
theorem read_none {rid u e} (R : Rounding t d H) (hi : H.l.party = i) (hx : H.l.cut c p = none) :
    N.wire.common t d rid u c = none ∨ N.wire.own t d i e p = none := by
  refine (cut_none hx).imp (fun h => ?_) fun h => ?_
  · show commonAt t d rid u c = _
    unfold commonAt; dsimp only; rw [R.task, R.fields, h]; rfl
  · show (ownCut { linkAt t d i with last := { entry := fun _ => e } } p).map _ = _
    rw [ownCut_congr (l := { linkAt t d i with last := { entry := fun _ => e } }) (l' := H.l) R.task hi.symm R.fields, h]; rfl
theorem landing_lst (x : Cut G) (c : Bytes) :
    (H.landingAt X x c).lst = if H.spread then (H.linkAt X x c).received x false else (H.landingAt X x c).r.list := rfl

/-- The first reply: the nonces, and no private part. -/
theorem nonces_at {R : List (Party G)} (ok : RoundOk H.l) (F : H.l.fields = [.nonces, .octets R]) (new : H.l.task.receivers = ∅) (hx : H.l.cut c p = some x) :
    N.wire.nonces H.l.task c = some (fun j => block 64 (x.bytes j) 0) ∧ p = [] ∧ c = H.l.task.partyList.flatMap x.bytes ∧
      (∀ j ∈ H.l.task.parties, List.ofFn (block 64 (x.bytes j) 0) = x.bytes j ∧ x.listed j = some (.nonces, x.bytes j)) ∧ x.ps = [] := by
  have m : MoulinHelped.Field.nonces ∈ H.l.fields := by simp [F]
  have s : (MoulinHelped.Field.nonces (G := G)).senders H.l.task = H.l.task.partyList := by simp [Field.senders, Task.receiverList, new]
  obtain ⟨P, e2, e3, h, -⟩ := Refine.Helped.pieceOf_eq ok hx
  obtain ⟨C, e1, h', h''⟩ := Refine.Helped.bytes_eq ok hx
  have src (g) (hg : g ∈ H.l.fields) : g.sources H.l.task H.l.party = [] := by
    rw [F] at hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [Field.sources, Field.targets]
  have none (g) (hg : g ∈ H.l.fields) : P g = [] := by have := h g hg; rw [src g hg] at this; exact List.forall₂_nil_left_iff.1 this
  refine ⟨?_, ?_, ?_, fun j hj => ?_, ?_⟩
  · show (commonCut H.l.task [.nonces] c).map _ = _
    have := (cut_parts hx).1
    rw [F] at this
    rw [show commonCut H.l.task [.nonces] c = commonCut H.l.task [.nonces, .octets R] c by simp [commonCut, Field.common], this]; rfl
  · rw [e3, List.flatMap_eq_nil_iff]; exact fun g hg => by rw [none g hg]; rfl
  · have o : C (.octets R) = [] := List.forall₂_nil_left_iff.1 (h' (.octets R) (by simp [F]))
    rw [e1, F]; simp only [List.flatMap_cons, List.flatMap_nil, o, (h'' _ m rfl).1, s, List.flatten_nil, List.append_nil]; rfl
  · have js : j ∈ (MoulinHelped.Field.nonces (G := G)).senders H.l.task := s ▸ Refine.Helped.mem_olds.2 hj
    exact ⟨ofFn_block (by simpa [Form.size] using (Refine.Helped.bytes_fit ok hx m rfl js).length), Refine.Helped.listed_eq ok hx m rfl js⟩
  · rw [e2, List.flatMap_eq_nil_iff]; exact fun g hg => by rw [src g hg]; rfl
theorem nonces_none {R : List (Party G)} (F : H.l.fields = [.nonces, .octets R]) (hx : H.l.cut c p = none) : N.wire.nonces H.l.task c = none ∨ p ≠ [] := by
  refine (cut_none hx).imp (fun h => ?_) fun h e => ?_
  · show (commonCut H.l.task [.nonces] c).map _ = _
    rw [F] at h
    rw [show commonCut H.l.task [.nonces] c = commonCut H.l.task [.nonces, .octets R] c by simp [commonCut, Field.common], h]; rfl
  · simp [ownCut, F, e, Field.sources, Field.targets, cutBy, pieces] at h
end Refine.MoulinHelpedSealed
