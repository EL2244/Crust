import Refine.Freshet.Proof.Raw.Streams
import Refine.Freshet.Proof.Carry.Oracles
import Refine.Freshet.Proof.Carry.Values
import Refine.Freshet.Proof.Carry.Reads
/-! # The bytes of points -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
open Oracle
variable [Lock] {Y : Setting} {κ κ' : Fin Y.U} {sid own x : Bytes} {pd : Dig} {z z' : Point Y.G} {s : String} {y : Spot} {S : Seats Y}

/-- The session of a point of a lot, its seat or that of a table, and its bytes after the name. -/
def num : Point Y.G → Option (Fin Y.U) | .commit e _ | .draw e _ => some e.1 | _ => none
def Tabled (z : Point Y.G) : Prop := ∃ y ∈ spot [] z, y.1 = label "freshet/table"
def slot (z : Point Y.G) : Option (Slot Y) := (num z).elim (if Tabled z then some (.inr z) else none) (some ∘ .inl)
def tail : Point Y.G → Tail
  | .commit e op => some (false, fix 54 (lotName (e.2.1.val + 1) e.2.2 ++ seedBytes (.ofFn op)))
  | .draw e op => some (true, fix 54 (lotName (e.2.1.val + 1) e.2.2 ++ seedBytes (.ofFn op)))
  | _ => none
def lotLabels : List String := ["freshet/commit", "freshet/draw"]
def viewLabels : List String := ["freshet/digest", "freshet/multipliers", "freshet/check", "freshet/key", "freshet/salt", "freshet/pad"]
omit [Lock] in
theorem tail_bytes (i a : ℕ) (op : Op) : List.ofFn (fix 54 (lotName i a ++ seedBytes (.ofFn op))) = lotName i a ++ seedBytes (.ofFn op) :=
  ofFn_fix _ _ (by simp [lotName, be])
/-- A byte form but those of tables and tags reads neither the spice nor the digest of the plan, and the session only as the number of a lot. -/
theorem form_split (h : form κ sid own pd z = some (s, x)) (n : s ∉ ["freshet/table", "freshet/tag"]) :
    (num z = some κ ∧ s ∈ lotLabels ∧ ∀ sid' own' pd', ∃ x', form κ sid' own' pd' z = some (s, x') ∧ (label s, x') = (tail z).at sid' ∧
      ∀ κ' y', form κ' sid' own' pd' z = some y' → y' = (s, x')) ∨
    num z = none ∧ s ∈ viewLabels ∧ ∀ κ' sid' own' pd', form κ' sid' own' pd' z = some (s, x) := by
  have h' := h
  rcases form_cases h with ⟨i, b, op, rfl, rfl, e⟩ | ⟨i, b, op, rfl, rfl, e⟩ | ⟨_, rfl, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ |
    ⟨_, _, _, _, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl⟩
  · have c : b.val < Y.G.ks := by
      simp only [form] at h'
      split_ifs at h' with c; exact c.2
    refine .inl ⟨rfl, by decide, fun _ _ _ => ⟨_, if_pos ⟨rfl, c⟩, by rw [tail, Tail.at, tail_bytes, List.append_assoc]; rfl, fun _ _ e => ?_⟩⟩
    simp only [form] at e
    split_ifs at e; exact (Option.some.inj e).symm
  · refine .inl ⟨rfl, by decide, fun _ _ _ => ⟨_, if_pos rfl, by rw [tail, Tail.at, tail_bytes, List.append_assoc]; rfl, fun _ _ e => ?_⟩⟩
    simp only [form] at e
    split_ifs at e; exact (Option.some.inj e).symm
  · exact absurd (by decide) n
  · exact .inr ⟨rfl, by decide, fun _ _ _ _ => rfl⟩
  · exact .inr ⟨rfl, by decide, fun _ _ _ _ => rfl⟩
  · exact absurd (by decide) n
  all_goals exact .inr ⟨rfl, by decide, fun _ _ _ _ => rfl⟩
theorem form_table (h : form κ sid own pd z = some ("freshet/table", x)) : num z = none ∧ tail z = none ∧ front z = pd ∧
    (∀ sid' own', form κ sid' own' pd z = some ("freshet/table", x)) ∧ ∀ κ' sid' own' pd' y', form κ' sid' own' pd' z = some y' → y' = ("freshet/table", x) := by
  have h' := h
  rcases form_cases h with ⟨_, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨tb, rfl, -, rfl⟩ | ⟨-, c⟩ | ⟨_, -, c, -⟩ |
    ⟨_, _, _, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ | ⟨_, _, -, c, -⟩ | ⟨_, _, _, -, c, -⟩ <;> try exact absurd c (by decide)
  refine ⟨rfl, rfl, funext fun i => ?_, fun _ _ => h', fun _ _ _ _ _ e => ?_⟩
  · exact (List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.2)).trans ((List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2)).trans (List.getElem_ofFn _))
  · simp only [form] at e
    split_ifs at e
    rw [← Option.some.inj e, List.drop_left' List.length_ofFn]
theorem spot_some (h : spot sid z = some y) :
    ∃ κ s, form κ sid [] (front z) z = some (s, y.2) ∧ s ≠ "freshet/tag" ∧ (s = "freshet/table" → y.2.length ≤ 2 ^ 24) ∧ y.1 = label s := by
  obtain ⟨⟨s, x⟩, a, b⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨κ, -, a⟩ := List.exists_of_findSome?_eq_some a
  split_ifs at b with c
  cases b; exact ⟨κ, s, a, fun d => c (.inl d), fun d => not_lt.1 fun e => c (.inr ⟨d, e⟩), rfl⟩
theorem spot_one (h : form κ sid [] (front z) z = some (s, x)) (one : ∀ κ' y', form κ' sid [] (front z) z = some y' → y' = (s, x))
    (n : ¬ (s = "freshet/tag" ∨ s = "freshet/table" ∧ 2 ^ 24 < x.length)) : spot sid z = some (label s, x) := by
  obtain ⟨y', e⟩ := Option.isSome_iff_exists.1 ((List.findSome?_isSome_iff (f := fun κ => form κ sid [] (front z) z)).2 ⟨κ, List.mem_finRange _, by rw [h]; rfl⟩)
  obtain ⟨κ', -, a⟩ := List.exists_of_findSome?_eq_some e
  rw [spot, e, one _ _ a, Option.bind_some, if_neg n]
theorem spot_of (h : form κ sid own pd z = some (s, x)) (n : s ∉ ["freshet/table", "freshet/tag"]) : spot sid z = some (label s, x) := by
  have n' : ¬ (s = "freshet/tag" ∨ s = "freshet/table" ∧ 2 ^ 24 < x.length) := fun c => n (c.elim (fun c => by rw [c]; decide) fun c => by rw [c.1]; decide)
  rcases form_split h n with ⟨-, -, c⟩ | ⟨-, -, c⟩
  · obtain ⟨x', c1, c2, c3⟩ := c sid [] (front z)
    obtain ⟨x'', d1, d2, -⟩ := c sid own pd
    cases h.symm.trans d1
    cases c2.trans d2.symm
    exact spot_one c1 c3 n'
  · exact spot_one (c κ ..) (fun _ _ a => Option.some.inj (a.symm.trans (c ..))) n'
theorem spot_table (h : form κ own own pd z = some ("freshet/table", x)) (l : x.length ≤ 2 ^ 24) (sid : Bytes) : spot sid z = some (label "freshet/table", x) := by
  obtain ⟨-, -, rfl, c, d⟩ := form_table h
  exact spot_one (c ..) (fun _ _ => d _ _ _ _ _) fun e => e.elim (by decide) fun e => absurd e.2 (not_lt.2 l)
theorem spot_split (h : spot sid z = some y) :
    (∃ κ s, num z = some κ ∧ s ∈ lotLabels ∧ y = (tail z).at sid ∧ y.1 = label s ∧ ∀ sid' own pd, spot sid' z = some ((tail z).at sid') ∧
      form κ sid' own pd z = some (s, ((tail z).at sid').2)) ∨ num z = none ∧ (∀ sid', spot sid' z = some y) ∧
    ((∃ s ∈ viewLabels, y.1 = label s ∧ Nonempty (Fin Y.U) ∧ ∀ κ sid' own pd, form κ sid' own pd z = some (s, y.2)) ∨
      y.1 = label "freshet/table" ∧ tail z = none ∧ y.2.length ≤ 2 ^ 24 ∧ ∃ κ, ∀ sid' own, form κ sid' own (front z) z = some ("freshet/table", y.2)) := by
  obtain ⟨κ, s, a, n1, n2, e⟩ := spot_some h
  by_cases c : s = "freshet/table"
  · subst c
    obtain ⟨c1, c2, -, c3, -⟩ := form_table a
    exact .inr ⟨c1, fun sid' => by rw [spot_table (c3 [] []) (n2 rfl), ← e], .inr ⟨e, c2, n2 rfl, κ, c3⟩⟩
  have n : s ∉ ["freshet/table", "freshet/tag"] := by simp [c, n1]
  rcases form_split a n with ⟨c1, c2, c⟩ | ⟨c1, c2, c⟩
  · refine .inl ⟨κ, s, c1, c2, ?_, e, fun sid' own pd => ⟨?_, ?_⟩⟩
    · obtain ⟨x', d1, d2, -⟩ := c sid [] (front z)
      rw [← d2, ← (Prod.mk.inj (Option.some.inj (a.symm.trans d1))).2, ← e]
    · obtain ⟨x', d1, d2, -⟩ := c sid' [] 0
      rw [spot_of d1 n, d2]
    · obtain ⟨x', d1, d2, -⟩ := c sid' own pd
      rw [d1, ← d2]
  · exact .inr ⟨c1, fun sid' => by rw [spot_of (c κ sid' [] 0) n, ← e], .inl ⟨s, c2, e, ⟨κ⟩, c⟩⟩
theorem coded_of (h : spot sid z = some y) : Coded z := by
  rcases spot_split h with ⟨_, _, -, -, -, -, c⟩ | ⟨-, c, -⟩
  · rw [Coded, (c [] [] 0).1]; rfl
  · rw [Coded, c []]; rfl
theorem place_eq (S : Seats Y) (z : Point Y.G) : place S z = (num z).elim ((spot [] z).filter fun y => y.1 = label "freshet/table" →
    ∃ x, S (.inr z) = some (.inr x) ∧ x.1 = y.2) fun κ => (S.name κ).bind fun n => spot (.ofFn n) z := by
  cases z <;> rfl
omit [Lock] in
theorem lot_label : let L (b : Bool) := label (if b then "freshet/draw" else "freshet/commit")
    (∀ b, L b ≠ label "freshet/table") ∧ (∀ b b', L b = L b' → b = b') ∧ ∀ b, ∀ s ∈ viewLabels, L b ≠ label s := by decide
omit [Lock] in
theorem at_inj {c c' : Tail} {n n' : Bytes} (l : c.isSome → c'.isSome → n.length = n'.length) (h : c.at n = c'.at n') : n = n' ∧ c = c' := by
  rcases c with _ | ⟨b, c⟩ <;> rcases c' with _ | ⟨b', c'⟩ <;> obtain ⟨e1, e2⟩ := Prod.mk.inj h
  · exact ⟨e2, rfl⟩
  · exact absurd e1 (lot_label.1 b').symm
  · exact absurd e1 (lot_label.1 b)
  obtain ⟨b1, b2⟩ := List.append_inj e2 (l rfl rfl)
  refine ⟨b1, congrArg some (Prod.ext ?_ (List.ofFn_injective b2))⟩
  exact lot_label.2.1 b b' e1
omit [Lock] in
theorem at_view {c : Tail} {n : Bytes} (hs : s ∈ viewLabels) : (c.at n).1 ≠ label s := by
  rcases c with _ | ⟨b, c⟩ <;> show label _ ≠ _
  · revert s; decide
  · exact lot_label.2.2 b s hs
omit [Lock] in
theorem view_table (hs : s ∈ lotLabels ++ viewLabels) : label s ≠ label "freshet/table" := by revert s; decide
theorem tail_inj (ok : Y.Ok) (c : Coded z) (c' : Coded z') (h : num z = some κ) (h' : num z' = some κ) (e : tail z = tail z') : z = z' := by
  obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 c; obtain ⟨y', a'⟩ := Option.isSome_iff_exists.1 c'
  rcases spot_split a with ⟨_, s, n, l, e1, e2, f⟩ | ⟨n, -⟩ <;> rw [h] at n <;> cases n
  rcases spot_split a' with ⟨_, s', n, l', e1', e2', f'⟩ | ⟨n, -⟩ <;> rw [h'] at n <;> cases n
  obtain rfl : s = s' := label_inj ((by decide : lotLabels ⊆ _) l) ((by decide : lotLabels ⊆ _) l') (by rw [← e2, ← e2', e1, e1', e])
  exact form_inj ok (f [] [] 0).2 (e ▸ (f' [] [] 0).2)
theorem slot_none (h : slot z = none) : num z = none ∧ ¬ Tabled z := by
  rw [slot] at h
  cases e : num z <;> rw [e] at h
  · exact ⟨rfl, fun c => by rw [Option.elim, if_pos c] at h; cases h⟩
  · cases h
theorem slot_some {i} (h : slot z = some i) : (∃ κ, num z = some κ ∧ i = .inl κ) ∨ num z = none ∧ Tabled z ∧ i = .inr z := by
  rw [slot] at h
  cases e : num z <;> rw [e] at h
  · rw [Option.elim] at h; split at h <;> cases h; exact .inr ⟨rfl, ‹_›, rfl⟩
  · cases h; exact .inl ⟨_, rfl, rfl⟩
theorem view_inj (ok : Y.Ok) (h : slot z = none) (h' : slot z' = none) (a : spot [] z = some y) (a' : spot [] z' = some y) : z = z' := by
  rcases spot_split a with ⟨_, _, n, -⟩ | ⟨-, -, ⟨s, l, e, ⟨κ⟩, f⟩ | ⟨e, -⟩⟩
  · rw [(slot_none h).1] at n; cases n
  swap; · exact absurd ⟨y, a, e⟩ (slot_none h).2
  rcases spot_split a' with ⟨_, _, n, -⟩ | ⟨-, -, ⟨s', l', e', -, f'⟩ | ⟨e, -⟩⟩
  · rw [(slot_none h').1] at n; cases n
  swap; · exact absurd ⟨y, a', e⟩ (slot_none h').2
  obtain rfl : s = s' := label_inj ((by decide : viewLabels ⊆ _) l) ((by decide : viewLabels ⊆ _) l') (e.symm.trans e')
  exact form_inj ok (f κ [] [] 0) (f' κ [] [] 0)
theorem slot_inj (ok : Y.Ok) {i} (c : Coded z) (c' : Coded z') (h : slot z = some i) (h' : slot z' = some i) (e : tail z = tail z') : z = z' := by
  rcases slot_some h with ⟨κ, a, rfl⟩ | ⟨-, -, rfl⟩ <;> rcases slot_some h' with ⟨κ', a', d⟩ | ⟨-, -, d⟩ <;> cases d
  · exact tail_inj ok c c' a a' e
  · rfl
omit [Lock] in
theorem key_inj {n n' : Key} {c c' : Tail} (e : n.isLeft = c.isSome) (e' : n'.isLeft = c'.isSome) (h : c.at (n.elim .ofFn (·.1)) = c'.at (n'.elim .ofFn (·.1))) :
    n = n' ∧ c = c' := by
  obtain ⟨d, rfl⟩ := at_inj (fun a b => by
    rcases n with _ | _ <;> rcases n' with _ | _
    · exact List.length_ofFn.trans List.length_ofFn.symm
    · cases e'.trans b
    all_goals cases e.trans a) h
  refine ⟨?_, rfl⟩
  rcases n with _ | _ <;> rcases n' with _ | _
  · rw [List.ofFn_injective d]
  · cases e.trans e'.symm
  · cases e.trans e'.symm
  · rw [Subtype.ext d]
theorem name_some {n : Dig} : S.name κ = some n ↔ S (.inl κ) = some (.inl n) := by
  rw [Seats.name]
  rcases S (.inl κ) with _ | _ | _ <;> simp
/-- A placed point has a seat whose key and tail give its bytes, or it is a point of the views. -/
theorem place_split (h : place S z = some y) : Coded z ∧ (∃ sid : Bytes, sid.length = 64 ∧ spot sid z = some y) ∧
    ((∃ i n, slot z = some i ∧ S i = some n ∧ (tail z).at (n.elim .ofFn (·.1)) = y ∧ n.isLeft = (tail z).isSome) ∨
      slot z = none ∧ spot [] z = some y ∧ ∃ s ∈ viewLabels, y.1 = label s) := by
  rw [place_eq] at h
  cases e : num z with
  | none =>
    rw [e] at h
    obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h
    rcases spot_split a with ⟨_, _, n, -⟩ | ⟨-, f, ⟨s, l, d, -⟩ | ⟨d, t, -⟩⟩
    · rw [e] at n; cases n
    · refine ⟨coded_of a, ⟨zeros 64, List.length_replicate, f _⟩, .inr ⟨?_, a, s, l, d⟩⟩
      rw [slot, e, Option.elim, if_neg fun ⟨y', c1, c2⟩ => view_table (List.mem_append_right _ l) (by cases a.symm.trans c1; exact d.symm.trans c2)]
    · obtain ⟨x, c1, c2⟩ := of_decide_eq_true b d
      exact ⟨coded_of a, ⟨zeros 64, List.length_replicate, f _⟩, .inl ⟨.inr z, .inr x, by rw [slot, e, Option.elim, if_pos ⟨y, a, d⟩], c1,
        by rw [t]; exact Prod.ext d.symm c2, by rw [t]; rfl⟩⟩
  | some κ =>
    rw [e] at h
    obtain ⟨n, a, b⟩ := Option.bind_eq_some_iff.1 h
    rcases spot_split b with ⟨_, _, -, -, d, -⟩ | ⟨c, -⟩
    · exact ⟨coded_of b, ⟨_, List.length_ofFn, b⟩, .inl ⟨.inl κ, .inl n, by rw [slot, e]; rfl, name_some.1 a, d.symm, by cases z <;> first | rfl | cases e⟩⟩
    · rw [e] at c; cases c
theorem named_spot (c : Coded z) (h : num z = some κ) (sid : Bytes) : spot sid z = some ((tail z).at sid) := by
  obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 c
  rcases spot_split a with ⟨_, _, -, -, -, -, f⟩ | ⟨n, -⟩
  · exact (f sid [] 0).1
  · rw [h] at n; cases n
theorem view_spot (c : Coded z) (h : num z = none) (sid : Bytes) : spot sid z = spot [] z := by
  obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 c
  rcases spot_split a with ⟨_, _, n, -⟩ | ⟨-, f, -⟩
  · rw [h] at n; cases n
  · rw [f sid, a]
theorem view_place (h : spot [] z = some y) (n : num z = none) (c : y.1 ≠ label "freshet/table") : place S z = some y := by
  rw [place_eq, n, Option.elim, h]; exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true fun d => absurd d c⟩

/-! ## What the crate reads at a point -/

/-- The bytes and the values that the crate reads. -/
def hd : Point Y.G → ℕ
  | .draw e _ => Y.reads e.2.2 + 48 | .g (.table ..) | .g (.digest _) => 64 | .g (.check ..) => 32 | .g (.key ..) => 24 | .g (.salt ..) => 48 | _ => 0
def cnt : Point Y.G → ℕ | .draw .. => 17 | .g (.mult _) => 18 | .g (.pad ..) => Y.s.width | _ => 0
def Commit (z : Point Y.G) : Prop := ∃ e op, z = .commit e op
/-- The points with bytes, but commitments. -/
def Simple : Point Y.G → Prop
  | .draw .. | .g (.table ..) | .g (.digest _) | .g (.mult _) | .g (.check ..) | .g (.key ..) | .g (.salt ..) | .g (.pad ..) => True | _ => False
theorem reads_le (a : ℕ) : Y.reads a ≤ 200704 := by unfold Setting.reads; split <;> omega
omit [Lock] in
theorem width_le (s : Spec.Setting) : s.width ≤ 768 := by unfold Setting.width Setting.groups Setting.slots; split_ifs <;> omega
theorem sizes (z : Point Y.G) : hd z + 3 * 2048 ≤ 2 ^ 18 ∧ cnt z ≤ 768 := by
  have := width_le Y.s
  constructor
  · unfold hd; split <;> first | omega | (have := reads_le (Y := Y) ‹Dealing.Label Y.G›.2.2; omega)
  · unfold cnt; split <;> omega
/-- The spot of a point names its reading. -/
theorem spot_reads (ok : Y.Ok) (l : sid.length = 64) (h : spot sid z = some y) : (Commit z ∧ y.1 = label "freshet/commit") ∨
    Simple z ∧ y.1 ≠ label "freshet/commit" ∧ (head Y y = some (hd z) ∨ head Y y = none ∧ cnt z = 0) := by
  obtain ⟨κ, s, a, n, -, e⟩ := spot_some h
  obtain ⟨l', x⟩ := y
  obtain rfl : l' = _ := e
  generalize front z = pd at a
  rcases form_cases a with ⟨i, b, op, rfl, rfl, e⟩ | ⟨i, b, op, rfl, rfl, e⟩ | ⟨_, rfl, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, e⟩ |
    ⟨_, _, _, _, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, e⟩ | ⟨_, _, rfl, rfl, e⟩ | ⟨_, _, _, rfl, rfl, e⟩
  · exact .inl ⟨⟨_, _, rfl⟩, rfl⟩
  · refine .inr ⟨trivial, by dsimp only; decide, .inl ?_⟩
    have := lots_le ok κ; have : b.val < Y.lots := b.2
    obtain rfl : x = _ := e
    rw [head]; dsimp only
    rw [headAt, if_neg (by decide), if_pos rfl, lotName, ← List.append_assoc, List.append_assoc _ (be 2 _),
      numberAt_be _ _ (by simp [l, Rust.le]) (by omega), hd, Setting.reads]
    split <;> rfl
  · exact .inr ⟨trivial, by dsimp only; decide, .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩⟩
  · exact .inr ⟨trivial, by dsimp only; decide, .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩⟩
  · exact .inr ⟨trivial, by dsimp only; decide, .inl (Reads.fromStart (by dsimp only; decide) _)⟩
  · exact absurd rfl n
  · exact .inr ⟨trivial, by dsimp only; decide, .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩⟩
  · exact .inr ⟨trivial, by dsimp only; decide, .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩⟩
  · exact .inr ⟨trivial, by dsimp only; decide, .inr ⟨Reads.plain (by dsimp only; decide) _, rfl⟩⟩
  · exact .inr ⟨trivial, by dsimp only; decide, .inl (Reads.fromStart (by dsimp only; decide) _)⟩
theorem shown_draw (e σ v) : shown (Y := Y) (.draw e σ) v = (.ofFn v.1, .ofFn v.2) := rfl
theorem got_draw (e σ v F) : got (Y := Y) (.draw e σ) v F =
    (fun i : Fin 270336 => if i.val < Y.reads e.2.2 + 48 then F i else v.1 i, fun j : Fin 17 => kept F (Y.reads e.2.2 + 48) j) := rfl
theorem got_commit (e op v F) : got (Y := Y) (.commit e op) v F = ((padOfStream F).1, (padOfStream F).2, v.2.2) := rfl
theorem hd_draw (e σ) : hd (Y := Y) (.draw e σ) = Y.reads e.2.2 + 48 := rfl
theorem fits_commit {f : Block} (n : y.1 = label "freshet/commit") : Fits Y y f ↔ Nilas.Raw.Full (flow f) := by rw [Fits, if_pos n]
theorem fits_else {f : Block} (n : y.1 ≠ label "freshet/commit") : Fits Y y f ↔ ∀ h ∈ head Y y, 768 ≤ before (flow f) h 2048 := by rw [Fits, if_neg n]
omit [Lock] in
theorem put_nil (h : ℕ) (F : Flow) : put h [] F = F := funext fun _ => if_neg fun c => absurd c.2.2 (Nat.not_lt_zero _)
theorem shown_len (h : Simple z) (v : z.Ans) : hd z ≤ (shown z v).1.length ∧ (shown z v).2.length = cnt z := by
  rcases z with _ | z | _ | ⟨e, σ⟩ | _ | _ | _ | _ | _ | _ | _ <;> try exact h.elim
  · cases z <;> try exact h.elim
    all_goals first | exact ⟨List.length_ofFn.ge, rfl⟩ | exact ⟨le_rfl, Rows.flat_length _⟩ | exact ⟨le_rfl, List.length_ofFn.trans width_eq⟩
  · exact ⟨by have := reads_le (Y := Y) e.2.2; simp only [hd, shown, List.length_ofFn]; omega, List.length_ofFn⟩
theorem mend_eq (h : Simple z) (v : z.Ans) (F : Flow) : mend z v F = inside (hd z) ((shown z v).1.take (hd z)) (shown z v).2 F := by
  rcases z with _ | z | _ | ⟨e, σ⟩ | _ | _ | _ | _ | _ | _ | _ <;> try exact h.elim
  · cases z <;> try exact h.elim
    case mult | pad => rfl
    all_goals exact funext fun p => (congrArg (List.getD · p _) (List.take_of_length_le List.length_ofFn.le).symm).trans (by rw [inside, show (shown _ v).2 = [] from rfl, put_nil, put_nil]; rfl)
  · rw [shown_draw, hd_draw]; dsimp only
    have (b : Bytes) (h w) : (fun p => b.getD p (put h w F p)) = inside h b w F := rfl
    exact this ..
theorem shown_got (ok : Y.Ok) (h : Simple z) (v : z.Ans) (F : Flow) :
    (shown z (got z v F)).1.take (hd z) = first F (hd z) ∧ (shown z (got z v F)).2 = (List.range (cnt z)).map (kept F (hd z)) := by
  rcases z with _ | z | _ | ⟨e, σ⟩ | _ | _ | _ | _ | _ | _ | _ <;> try exact h.elim
  · cases z <;> try exact h.elim
    case mult d =>
      refine ⟨rfl, ?_⟩
      show flat (fun k : Fin 2 => Y.coords (ofVals ((List.range 18).map (kept F 0)) (9 * k))) = (List.range 18).map (kept F 0)
      simp only [show ∀ k : Fin 2, Y.coords (ofVals ((List.range 18).map (kept F 0)) (9 * k)) =
        fun c : Fin 9 => ((List.range 18).map (kept F 0))[9 * k.val + c.val]! from fun k => funext (coords_ofVals ok _ _)]
      rfl
    case pad d i y =>
      refine ⟨rfl, ?_⟩
      show List.ofFn (fun j : Fin (Y.G.views.Gp * 256) => kept F 0 j) = (List.range Y.s.width).map (kept F 0)
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range]; exact width_eq) fun j _ _ => ?_
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    all_goals exact ⟨List.take_of_length_le List.length_ofFn.le, rfl⟩
  · have := reads_le (Y := Y) e.2.2
    rw [shown_draw, got_draw, hd_draw]
    refine ⟨List.ext_getElem (by simp only [List.length_take, List.length_ofFn, first]; omega) fun j a _ => ?_, rfl⟩
    simp only [List.length_take] at a
    simp only [first, List.getElem_take, List.getElem_ofFn]
    exact if_pos (by omega)
theorem got_back (ok : Y.Ok) (h : Simple z) (v : z.Ans) (F G : Flow) (a : ∀ p < hd z, G p = (shown z v).1[p]!)
    (b : ∀ k < cnt z, kept G (hd z) k = (shown z v).2[k]!) : got z (got z v F) G = v := by
  have bytes {n : ℕ} (v : Fin n → Fin 256) (a : ∀ p < n, G p = (List.ofFn v)[p]!) : (fun i : Fin n => G i) = v :=
    funext fun i => (a i i.2).trans (Refine.RangeKeys.Bridge.ofFn_get v i)
  rcases z with _ | z | _ | ⟨e, σ⟩ | _ | _ | _ | _ | _ | _ | _ <;> try exact h.elim
  · cases z <;> try exact h.elim
    case mult d =>
      funext k
      have l : ∀ c : Fin 2, (List.ofFn (Y.coords (v c))).length = 9 := fun _ => List.length_ofFn
      show ofVals ((List.range 18).map (kept G 0)) (9 * k) = v k
      rw [← ok.coords (v k)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj; have := k.2
      rw [Nat.zero_add, ← Refine.RangeKeys.Bridge.flatten_get _ l k (Finset.mem_range.1 hj), getElem!_pos (List.map _ _) _ (by simp; omega),
        List.getElem_map, List.getElem_range]
      exact congrArg (fun x : Fq => (x.val : Lock.F) * _) (b _ (show _ < 18 by omega))
    case pad d i y => exact funext fun j => (b j (j.2.trans_eq width_eq)).trans (Refine.RangeKeys.Bridge.ofFn_get v j)
    all_goals exact bytes v a
  · rw [shown_draw, hd_draw] at a b
    rw [got_draw, got_draw]
    refine Prod.ext (funext fun i => ?_) (funext fun j => (b j j.2).trans (Refine.RangeKeys.Bridge.ofFn_get v.2 j))
    dsimp only
    split
    · dsimp only at a
      rw [a i ‹_›, Refine.RangeKeys.Bridge.ofFn_get v.1 i]
    · rfl
theorem room (ok : Y.Ok) (l : sid.length = 64) (h : spot sid z = some y) (c : Simple z) {f : Block} (fit : Fits Y y f) : cnt z ≤ before (flow f) (hd z) 2048 := by
  rcases spot_reads ok l h with ⟨⟨_, _, rfl⟩, -⟩ | ⟨-, n, e | ⟨-, e⟩⟩
  · exact c.elim
  · exact (sizes z).2.trans ((fits_else n).1 fit _ e)
  · omega
/-- **A value goes into a block and comes out again**, and the block takes back its own value. -/
theorem swap_back (ok : Y.Ok) (l : sid.length = 64) (h : spot sid z = some y) (v : z.Ans) {f : Block} (fit : Fits Y y f) :
    let f' : Block := fun p => mend z v (flow f) p
    Fits Y y f' ∧ got z (got z v (flow f)) (flow f') = v ∧ mend z (got z v (flow f)) (flow f') = flow f := by
  intro f'
  rcases spot_reads ok l h with ⟨⟨e, op, rfl⟩, n⟩ | ⟨c, n, e⟩
  · have full : Nilas.Raw.Full (flow f) := (fits_commit n).1 fit
    have e : flow f' = around v.1 v.2.1 (flow f) := flow_cut fun p hp => around_far (by omega)
    refine ⟨(fits_commit n).2 (e ▸ full_around full), ?_, e ▸ around_back⟩
    rw [got_commit, got_commit, e, pad_around full]
  obtain ⟨l1, l2⟩ := shown_len c v
  have r := room ok l h c fit
  have t : ((shown z v).1.take (hd z)).length = hd z := by rw [List.length_take]; omega
  have e' : flow f' = inside (hd z) ((shown z v).1.take (hd z)) (shown z v).2 (flow f) := by
    rw [← mend_eq c]
    exact flow_cut fun p hp => by rw [mend_eq c]; exact inside_far t.le (l2 ▸ r) ((sizes z).1.trans hp)
  refine ⟨?_, got_back ok c v _ _ (fun p hp => ?_) fun k hk => ?_, ?_⟩
  · rw [fits_else n] at fit ⊢
    rw [e']
    intro h' hh
    rcases e with e | ⟨e, -⟩ <;> rw [e] at hh <;> cases hh
    rw [before_inside t.le]; exact fit _ e
  · rw [e', inside_lt (t.symm ▸ hp), getElem!_pos _ _ (t.symm ▸ hp), getElem!_pos _ _ (by omega), List.getElem_take]
  · rw [e', kept_inside t.le (l2 ▸ r) (l2 ▸ hk)]
  · rw [mend_eq c, (shown_got ok c v _).1, (shown_got ok c v _).2, e', ← l2]; exact inside_back t

end Refine.Freshet.Whole.Raw
