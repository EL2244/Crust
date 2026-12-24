import MoulinMajority.Sealed.Adaptive.Moves.Proof.Plan
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsTop
/-! # Tags under names of keys: the cells that they read, and why their values last -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β A : Type} {W : Gear G}

export MoulinMajority.Linking.Guess (put put_self put_ne)
abbrev Spots (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
/-- The private cell of the tag from a to b under the name o, with the labels n. -/
abbrev tagCell (o : Option (Handle G)) (l : Label) (a b : Party G) (n : Labels G) (v : Dig) : Spots G := .inl (.inr (.mark o l a b n v))
/-- The cell that the tag from a to b reads under the name o among the new parties R. -/
abbrev ownCell (o : Option (Handle G)) (R : Finset (Party G)) (l : Label) (a b : Party G) (v : Dig) : Spots G := tagCell o l a b (nums o R a b) v
/-- The cells that hold no tag, no stream of a seal and no hash of a tag. -/
def Plain : Spots G → Prop
  | .inl (.inr (.mark ..)) | .inl (.inl (.cover ..)) | .inl (.inl (.markHash ..)) | .inl (.inl (.base (.cover ..)))
  | .inl (.inl (.base (.markHash ..))) => False
  | _ => True
/-- The oracle as calls meet it with real seals. -/
def seen (c : Chest G) : (x : Spot G) → Low G x.Ans := c.ask look peek true fun x => look (.base x)
/-- The sender and the receiver of a tag between i and j. -/
def ends (i j : Party G) (out : Bool) : Party G × Party G := if out then (i, j) else (j, i)
def tagOf (W : Gear G) (c : Chest G) (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Low G Mark :=
  c.under W look peek true (seen c) i j (κ j) κ.new (.mark l (ends i j out).1 (ends i j out).2 v)
theorem mark_eq (s : Mid G) (i κ l j out v) : s.mark W i κ l j out v = tagOf W s.toChest i κ l j out v := rfl
/-- Names between standing parties are hidden, and a key is shown only at the fall of an end. -/
structure Tidy (c : Chest G) : Prop where
  named : ∀ z ∈ c.named, z.i ∉ c.vault.fallen → z.j ∉ c.vault.fallen → z.hidden
  opened : ∀ z ∈ c.opened, Opened c.vault.fallen z.1.1
/-- A later chest: more falls and more names. -/
structure Grows (c c' : Chest G) : Prop where
  fallen : c.vault.fallen ⊆ c'.vault.fallen
  named : ∃ l, c'.named = c.named ++ l
/-- Party i has used the name o toward j. -/
def Entered (c : Chest G) (i j : Party G) (o : Option (Handle G)) : Prop := ∀ h ∈ o, ∃ z ∈ c.named, (z.i, z.j, z.h) = (i, j, h)
variable {c c' : Chest G} {i j : Party G} {o : Option (Handle G)} {κ : Ring G} {l : Label} {out : Bool} {v : Dig}
theorem Grows.same (f : c'.vault.fallen = c.vault.fallen) (n : c'.named = c.named) : Grows c c' := ⟨f ▸ List.Subset.refl _, [], by rw [n, List.append_nil]⟩
theorem Tidy.same (t : Tidy c) (f : c'.vault.fallen = c.vault.fallen) (n : c'.named = c.named) (p : c'.opened = c.opened) : Tidy c' :=
  ⟨by rw [f, n]; exact t.named, by rw [f, p]; exact t.opened⟩
theorem Entered.grows (e : Entered c i j o) (g : Grows c c') : Entered c' i j o := fun h m =>
  let ⟨z, a, b⟩ := e h m; let ⟨_, u⟩ := g.named; ⟨z, u ▸ List.mem_append_left _ a, b⟩
theorem opened_pair {F : List (Party G)} {a b : Party G} : Opened F (pairOf a b) ↔ a ∈ F ∨ b ∈ F := by
  rcases le_total a b with e | e <;> simp [Opened, pairOf, e, or_comm]
theorem enter_eq (e : Entered c i j o) : c.enter W i j o = c := by
  cases o with
  | none => rfl
  | some h => exact if_pos (e h rfl)
theorem enter_spec (c : Chest G) (i j o) : Entered (c.enter W i j o) i j o ∧ (c.enter W i j o).vault = c.vault ∧ (c.enter W i j o).opened = c.opened ∧
    ∃ l, (c.enter W i j o).named = c.named ++ l ∧ ∀ z ∈ l, z.i ∉ c.vault.fallen → z.j ∉ c.vault.fallen → z.hidden := by
  cases o with
  | none => exact ⟨nofun, rfl, rfl, [], (List.append_nil _).symm, nofun⟩
  | some h =>
    by_cases e : ∃ z ∈ c.named, (z.i, z.j, z.h) = (i, j, h)
    · rw [enter_eq fun _ m => by cases m; exact e]; exact ⟨fun _ m => by cases m; exact e, rfl, rfl, [], (List.append_nil _).symm, nofun⟩
    · unfold Chest.enter; dsimp only; rw [if_neg e]
      refine ⟨fun _ m => by cases m; exact ⟨_, List.mem_append_right _ (.head _), rfl⟩, rfl, rfl, _, rfl, fun z m a b => ?_⟩
      cases List.mem_singleton.1 m; exact decide_eq_true ⟨a, b⟩
theorem Tidy.enter (t : Tidy c) (i j o) : Grows c (c.enter W i j o) ∧ Tidy (c.enter W i j o) := by
  obtain ⟨-, a, b, u, d, e⟩ := enter_spec (W := W) c i j o
  refine ⟨⟨by rewrite [a]; exact List.Subset.refl _, u, d⟩, fun z m => ?_, by rw [a, b]; exact t.opened⟩
  rw [a]; rw [d] at m
  exact (List.mem_append.1 m).elim (t.named z) (e z)
theorem route_same (a : c'.vault = c.vault) (b : c'.opened = c.opened) : c'.route = c.route := by unfold Chest.route; rw [a, b]
/-- A key leads to a name only if an end of its pair has fallen. -/
theorem Tidy.route (t : Tidy c) {y z} (e : c.route y = some z) : Opened c.vault.fallen z.2 := by
  unfold Chest.route at e
  rcases f : c.vault.spare y with _ | p <;> rw [f] at e
  · obtain ⟨w, a, rfl⟩ := Option.map_eq_some_iff.1 e
    exact t.opened w (List.mem_of_find?_eq_some a)
  · cases e
    obtain ⟨a, m, u⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some f)
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 u
    exact opened_pair.2 (.inl m)

/-! ## One call -/
/-- The program makes at most one call, at a cell that meets P. -/
def One (P : Spots G → Prop) : Low G α → Prop
  | .ret _ => True | .draw .. => False | .ask z k => P z ∧ ∀ y, ∃ a, k y = .ret a
theorem One.only {P} {p : Low G α} (h : One P p) : Only P p ∧ NoDraw p := by
  cases p with
  | ret => exact ⟨trivial, trivial⟩
  | draw => exact h.elim
  | ask z k => exact ⟨⟨h.1, fun y => by obtain ⟨a, e⟩ := h.2 y; rw [e]; trivial⟩, fun y => by obtain ⟨a, e⟩ := h.2 y; rw [e]; trivial⟩
theorem One.mono {P P'} {p : Low G α} (h : One P p) (u : ∀ z, P z → P' z) : One P' p := by
  cases p with
  | ret => trivial
  | draw => exact h
  | ask z k => exact ⟨u z h.1, h.2⟩
theorem one_look {P} {x : Cell G} (h : P (.inl (.inl x))) : One P (look x) := ⟨h, fun _ => ⟨_, rfl⟩⟩
theorem one_peek {P} {x : Extra G} (h : P (.inl (.inr x))) : One P (peek x) := ⟨h, fun _ => ⟨_, rfl⟩⟩
/-- A tag with a fallen end. -/
def Lost (c : Chest G) (z : Spots G) : Prop := ∃ o l a b n v, z = tagCell o l a b n v ∧ (Tidy c → a ∈ c.vault.fallen ∨ b ∈ c.vault.fallen)
theorem one_keyed (c : Chest G) (y) (u : Keying G) : One (fun z => Plain z ∨ (u matches .mark ..) ∧ Lost c z) (seen c (.keyed y u)) := by
  simp only [seen, Chest.ask, Vault.ask]
  rcases e : c.route y with _ | z
  · exact one_look (x := .base (.keyed y u)) (.inl trivial)
  cases u with
  | run => simp only [Option.elim_some, Chest.ownAt]; split_ifs; exacts [one_look (.inl trivial), one_peek (.inl trivial)]
  | echo => exact one_peek (.inl trivial)
  | mark l n v =>
    refine one_peek (.inr ⟨rfl, _, _, _, _, _, _, rfl, fun t => ?_⟩)
    unfold facing; split_ifs
    exacts [(t.route e).symm, t.route e]
/-- The points of seals. -/
def sealed : Spot G → Bool | .cover .. | .markHash .. => true | _ => false
/-- A plain cell, or a tag with a fallen end. -/
def Shown (c : Chest G) (z : Spots G) : Prop := Plain z ∨ Lost c z
theorem one_seen (c : Chest G) {x : Spot G} (h : sealed x = false) : One (Shown c) (seen c x) := by
  cases x with
  | keyed y u => exact (one_keyed c y u).mono fun z => Or.imp_right (·.2)
  | cover | markHash => cases h
  | draw => simp only [seen, Chest.ask, Vault.ask]; cases c.vault.fallen.find? _ <;> exact one_look (.inl trivial)
  | nonce | secret | seeds =>
    simp only [seen, Chest.ask, Vault.ask]; cases c.vault.draws.find? _
    · exact one_look (.inl trivial)
    · simp only [Option.elim_some]; split_ifs <;> exact one_look (.inl trivial)
  | streams => simp only [seen, Chest.ask, Vault.ask]; cases c.flows.lookup _; exacts [one_look (.inl trivial), trivial]
  | _ => exact one_look (.inl trivial)
theorem one_seen' (c : Chest G) (x : Spot G) : One (fun _ => True) (seen c x) := by
  by_cases h : sealed x
  · cases x <;> first | exact one_look trivial | cases h
  · exact (one_seen c (eq_false_of_ne_true h)).mono fun _ _ => trivial
theorem one_read (x : Adaptive.OnBytes.PairPoint) : One Plain (Chest.read (G := G) peek x) := by
  obtain ⟨_ | _, _⟩ := x <;> exact one_peek trivial
theorem one_late (c : Chest G) (o rid x n) : One Plain (c.late peek o rid x n) := by
  unfold Chest.late; cases c.lates.lookup _; exacts [one_peek trivial, trivial]
theorem one_more (c : Chest G) (x : More G) : One Plain (c.more peek x) := by
  cases x with
  | half => exact one_read _
  | coins =>
    simp only [Chest.more]; cases c.vault.draws.find? _
    · exact one_peek trivial
    · simp only [Option.elim_some]; split_ifs <;> exact one_peek trivial
  | pad => simp only [Chest.more]; cases c.route _; exacts [one_peek trivial, one_late ..]
  | source => simp only [Chest.more]; cases c.wides.lookup _; exacts [one_peek trivial, trivial]
  | wide => simp only [Chest.more]; cases c.wides.find? _; exacts [one_peek trivial, trivial]
  | context => exact one_peek trivial
/-- The rest is called at the point itself alone. -/
theorem ask_congr (c : Chest G) {r r' : (x : Spot G) → Low G x.Ans} {x : Spot G} (h : r x = r' x) : c.ask look peek true r x = c.ask look peek true r' x := by
  cases x <;> simp only [Chest.ask, Vault.ask, h]

/-! ## A table that fixes the value of a program -/
section
variable {γ Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
/-- The program reads cells of T alone and gives a. -/
def Gives (T : Tab V) (a : α) : Prog Z V α → Prop
  | .ret b => b = a
  | .draw .. => False
  | .ask z k => ∃ v, T z = some v ∧ Gives T a (k v)
/-- The same on some draws. -/
def Walks (T : Tab V) (a : α) : Prog Z V α → Prop
  | .ret b => b = a
  | .draw _ k => ∃ b, Walks T a (k b)
  | .ask z k => ∃ v, T z = some v ∧ Walks T a (k v)
variable {T U : Tab V} {a b : α} {p : Prog Z V α}
theorem Gives.ext (h : Gives T a p) (e : Common.Ext T U) : Gives U a p := by
  induction p with
  | ret b => exact h
  | draw => exact h
  | ask z k ih => exact let ⟨v, x, y⟩ := h; ⟨v, e _ _ x, ih v y⟩
theorem Gives.unique (h : Gives T a p) (h' : Gives T b p) : a = b := by
  induction p with
  | ret c => exact h.symm.trans h'
  | draw => exact h.elim
  | ask z k ih =>
    obtain ⟨v, x, y⟩ := h; obtain ⟨v', x', y'⟩ := h'
    cases x.symm.trans x'; exact ih v y y'
theorem Gives.left {T' : Tab V'} (h : Gives T a p) {f : α → Prog Z V β} {q : Prog Z' V' γ} {P}
    (u : Sim ν ν' (f a) T q T' P) : Sim ν ν' (p >>= f) T q T' P := by
  induction p with
  | ret b => cases h; exact u
  | draw => exact h.elim
  | ask z k ih => exact let ⟨v, x, y⟩ := h; Sim.knownL x (ih v y)
theorem Gives.right {T' : Tab V'} {p : Prog Z' V' α} (h : Gives T' a p) {f : α → Prog Z' V' β} {q : Prog Z V γ} {P}
    (u : Sim ν ν' q T (f a) T' P) : Sim ν ν' q T (p >>= f) T' P := by
  induction p with
  | ret b => cases h; exact u
  | draw => exact h.elim
  | ask z k ih => exact let ⟨v, x, y⟩ := h; Sim.knownR x (ih v y)
theorem gives_bind {f : α → Prog Z V β} {b : β} : Gives T b (p >>= f) ↔ ∃ a, Gives T a p ∧ Gives T b (f a) := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | draw => exact ⟨False.elim, fun ⟨_, e, _⟩ => e⟩
  | ask z k ih => exact ⟨fun ⟨v, x, h⟩ => let ⟨a, u, w⟩ := (ih v).1 h; ⟨a, ⟨v, x, u⟩, w⟩, fun ⟨a, ⟨v, x, u⟩, w⟩ => ⟨v, x, (ih v).2 ⟨a, u, w⟩⟩⟩
theorem Walks.bind {f : α → Prog Z V β} {b : β} (h : Walks T b (p >>= f)) : ∃ a, Walks T a p ∧ Walks T b (f a) := by
  induction p with
  | ret a => exact ⟨a, rfl, h⟩
  | draw q k ih => exact let ⟨c, h⟩ := h; let ⟨a, u, w⟩ := ih c h; ⟨a, ⟨c, u⟩, w⟩
  | ask z k ih => exact let ⟨v, x, h⟩ := h; let ⟨a, u, w⟩ := ih v h; ⟨a, ⟨v, x, u⟩, w⟩
theorem Walks.gives (h : Walks T a p) (n : NoDraw p) : Gives T a p := by
  induction p with
  | ret b => exact h
  | draw => exact n
  | ask z k ih => exact let ⟨v, x, y⟩ := h; ⟨v, x, ih v y (n v)⟩
theorem Walks.obeys {P : Z → Prop} {L : α → Prop} (h : Walks T a p) (u : Obeys P L p) : L a := by
  induction p with
  | ret b => cases h; exact u
  | draw q k ih => exact let ⟨c, h⟩ := h; ih c h (u c)
  | ask z k ih => exact let ⟨v, _, y⟩ := h; ih v y (u.2 v)
theorem Walks.mapM {f : A → Prog Z V α} {q : List A} : ∀ {u}, Walks T u (q.mapM f) → ∀ x ∈ q, ∃ y ∈ u, Walks T y (f x) := by
  induction q with
  | nil => exact fun _ => nofun
  | cons x q ih =>
    intro u h z m
    rw [List.mapM_cons] at h
    obtain ⟨y, a, h⟩ := h.bind
    obtain ⟨r, b, h⟩ := h.bind
    cases h
    exact (List.mem_cons.1 m).elim (fun e => ⟨y, .head _, e ▸ a⟩) fun m => let ⟨w, c, d⟩ := ih b z m; ⟨w, .tail _ c, d⟩
end

/-! ## Values under keys -/
theorem plain_value (z : Named G) : Only Plain (Chest.value peek z) ∧ NoDraw (Chest.value peek z) :=
  ⟨(one_read _).only.1.bind fun _ => (one_read _).only.1.bind fun _ => trivial,
    noDraw_bind (one_read _).only.2 fun _ => noDraw_bind (one_read _).only.2 fun _ => trivial⟩
theorem plain_padded (c : Chest G) (i j o R rid x) : Only Plain (c.padded W peek i j o R rid x) := by
  unfold Chest.padded; dsimp only; split
  · split_ifs
    exacts [(one_late ..).only.1, (plain_value _).1.bind fun _ => (one_more ..).only.1]
  · exact (one_late ..).only.1
/-- The cells under the use u of a key with the name o. -/
def Under (c : Chest G) (o : Option (Handle G)) (R : Finset (Party G)) (u : Keyed G) (z : Spots G) : Prop :=
  Plain z ∨ ∃ l a b v, u = .mark l a b v ∧ (z = ownCell o R l a b v ∨ Lost c z)
theorem under_only (c : Chest G) (i j o R) (u : Keyed G) : Only (Under c o R u) (c.under W look peek true (seen c) i j o R u) ∧
    NoDraw (c.under W look peek true (seen c) i j o R u) := by
  have own : One (Under c o R u) (c.own look peek true o R u) := by
    cases u with
    | run => simp only [Chest.own]; split_ifs; exacts [one_look (.inl trivial), one_peek (.inl trivial)]
    | echo => exact one_peek (.inl trivial)
    | mark => exact one_peek (.inr ⟨_, _, _, _, rfl, .inl rfl⟩)
  have pub (y) : One (Under c o R u) (locked (seen c) y o R u) := by
    cases u with
    | run | echo => exact (one_keyed c y _).mono fun _ => .imp_right fun w => nomatch w.1
    | mark => exact (one_keyed c y _).mono fun _ => .imp_right fun w => ⟨_, _, _, _, rfl, .inr w.2⟩
  unfold Chest.under; split
  · split_ifs
    · exact own.only
    · exact ⟨(only_mono (plain_value _).1 fun _ => .inl).bind fun y => (pub y).only.1, noDraw_bind (plain_value _).2 fun y => (pub y).only.2⟩
  · exact own.only
theorem quiet_tag : NoDraw (tagOf W c i κ l j out v) := (under_only ..).2
/-- Between standing parties a tag is a private cell. -/
theorem tag_good (t : Tidy c) (hi : i ∉ c.vault.fallen) (hj : j ∉ c.vault.fallen) :
    tagOf W c i κ l j out v = .ask (ownCell (κ j) κ.new l (ends i j out).1 (ends i j out).2 v) .ret := by
  unfold tagOf Chest.under; split
  · rename_i z e
    obtain ⟨h, -, e⟩ := Option.bind_eq_some_iff.1 e
    have a := List.find?_some e
    replace a := of_decide_eq_true a
    obtain ⟨-, b, -⟩ := enter_spec (W := W) c i j (κ j)
    rw [if_pos ((t.enter (W := W) i j (κ j)).2.named z (List.mem_of_find?_eq_some e) (by rw [b, (Prod.mk.inj a).1]; exact hi)
      (by rw [b, (Prod.mk.inj (Prod.mk.inj a).2).1]; exact hj))]
    rfl
  · rfl
theorem gives_good {y} {T : Tab (Below G)} (k : Tidy c) (hi : i ∉ c.vault.fallen) (hj : j ∉ c.vault.fallen)
    (h : T (ownCell (κ j) κ.new l j i v) = some y) : Gives T y (tagOf W c i κ l j false v) := by
  rw [tag_good k hi hj]; exact ⟨_, h, rfl⟩
/-- A tag reads plain cells, tags with a fallen end, and between standing parties its own cell. -/
theorem tag_reads {P : Spots G → Prop} (t : Tidy c) (h : ∀ z, Plain z → P z)
    (bad : ∀ o l a b n v, a ∈ c.vault.fallen ∨ b ∈ c.vault.fallen → P (tagCell o l a b n v))
    (good : i ∉ c.vault.fallen → j ∉ c.vault.fallen → P (ownCell (κ j) κ.new l (ends i j out).1 (ends i j out).2 v)) : Only P (tagOf W c i κ l j out v) := by
  refine only_mono (under_only ..).1 ?_
  rintro z (u | ⟨_, _, _, _, e, rfl | ⟨_, _, _, _, _, _, rfl, u⟩⟩)
  · exact h z u
  · cases e
    by_cases u : i ∈ c.vault.fallen ∨ j ∈ c.vault.fallen
    · refine bad _ _ _ _ _ _ ?_
      cases out
      exacts [u.symm, u]
    · exact good (fun x => u (.inl x)) fun x => u (.inr x)
  · exact bad _ _ _ _ _ _ (u t)
/-- The keys in the open, as the table T gives them, lead in c' where they led in c. -/
def Steady (T : Tab (Below G)) (c c' : Chest G) : Prop := ∀ z ∈ c.named, ¬ z.hidden → ∀ y, Gives T y (Chest.value peek z) → c'.route y = c.route y
/-- The tag under a name in use keeps its value. -/
theorem tag_lasts {T a} (g : Grows c c') (u : Steady T c c') (e : Entered c i j (κ j)) (h : Gives T a (tagOf W c i κ l j out v)) :
    Gives T a (tagOf W c' i κ l j out v) := by
  unfold tagOf Chest.under at h ⊢
  rw [enter_eq e] at h; rw [enter_eq (e.grows g)]
  generalize κ j = o at h e ⊢
  rcases o with _ | k
  · exact h
  obtain ⟨z₀, m, a⟩ := e k rfl
  obtain ⟨r, n⟩ := g.named
  rcases f : c.named.find? (fun z => (z.i, z.j, z.h) = (i, j, k)) with _ | z
  · exact absurd (decide_eq_true a) (List.find?_eq_none.1 f z₀ m)
  simp only [Option.bind_some, n, List.find?_append, f, Option.some_or] at h ⊢
  split_ifs at h ⊢ with w
  · exact h
  obtain ⟨y, p, h⟩ := gives_bind.1 h
  refine gives_bind.2 ⟨y, p, ?_⟩
  simp only [locked, seen, Chest.ask, Vault.ask, u z (List.mem_of_find?_eq_some f) w y p] at h ⊢
  exact h

/-! ## A fall -/
theorem obeys_mapM {Z : Type} {V : Z → Type} {P : Z → Prop} {Q : α → Prop} {f : A → Prog Z V α} {q : List A} (h : ∀ a ∈ q, Obeys P Q (f a)) :
    Obeys P (fun u => ∀ y ∈ u, Q y) (q.mapM f) := by
  induction q with
  | nil => exact nofun
  | cons a q ih =>
    rw [List.mapM_cons]
    exact (h a (.head _)).bind fun y u => (ih fun a m => h a (.tail _ m)).bind fun r w x m => (List.mem_cons.1 m).elim (fun e => e ▸ u) (w x)
theorem fell_obeys (c : Chest G) (j : Party G) {ref wide} (h : ∀ a b, Only Plain (ref a b)) (h' : ∀ a b, Only Plain (wide a b)) :
    Obeys Plain (fun c' => Tidy c → Grows c c' ∧ Tidy c') (c.fell look peek true j ref wide) := by
  have any {γ} {p : Low G γ} (u : Only Plain p) : Obeys Plain (fun _ => True) p := .any u fun _ => trivial
  unfold Chest.fell
  refine (obeys_mapM (Q := fun y => y.1.1.1 = j ∨ y.1.1.2 = j) fun z m => .map (.any (plain_value z).1 fun _ => ?_)).bind
    fun keys hk => (any (only_mapM fun x _ => ?_)).bind fun flows _ => ?_
  · have := (of_decide_eq_true (List.mem_filter.1 m).2).2
    unfold Chest.mate at this
    split_ifs at this with a b d
    exacts [absurd this nofun, .inl b, .inr d, absurd this nofun]
  · obtain ⟨rid, k, o, sure⟩ := x
    refine ⟨trivial, fun _ => (h ..).bind fun _ => ?_⟩
    cases sure
    exacts [⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩, ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩]
  refine Obeys.bind (L := fun _ => True) ?_ fun wides _ => ?_
  · exact any (only_mapM fun x _ => ⟨trivial, fun _ => ⟨trivial, fun _ => (h' ..).bind fun _ => trivial⟩⟩)
  refine Obeys.bind (L := fun k => k.fallen = c.vault.fallen ++ [j]) ?_ fun k b t => ?_
  · refine Obeys.bind (L := fun _ => True) ?_ fun _ _ => rfl
    exact any (only_mapM fun x _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩)
  refine ⟨⟨b ▸ List.subset_append_left .., [], (List.append_nil _).symm⟩, fun z m u w => ?_, fun z m => ?_⟩
  · exact t.named z m (fun x => u (b ▸ List.mem_append_left _ x)) fun x => w (b ▸ List.mem_append_left _ x)
  · show Opened k.fallen _
    rw [b]
    exact (List.mem_append.1 m).elim (fun m => (t.opened z m).imp (List.mem_append_left _) (List.mem_append_left _)) fun m =>
      (hk z m).imp (fun e => List.mem_append_right _ (List.mem_singleton.2 e)) fun e => List.mem_append_right _ (List.mem_singleton.2 e)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
