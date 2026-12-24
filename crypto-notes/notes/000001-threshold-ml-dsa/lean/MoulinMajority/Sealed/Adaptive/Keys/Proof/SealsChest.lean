import MoulinMajority.Sealed.Adaptive.Keys.Proof.Plan
import MoulinMajority.Sealed.Adaptive.Proof.SealsTop
/-! # Tags under names of keys: the cells that they read, and why their values last -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β A : Type} {W : Gear G}

export MoulinMajority.Linking.Guess (put put_self put_ne)
abbrev Spots (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
/-- The private cell of the tag from a to b under the name o. -/
abbrev tagCell (o : Option (Handle G)) (l : Label) (a b : Party G) (v : Dig) : Spots G := .inl (.inr (.mark o l a b v))
/-- The cells that hold no tag, no stream of a seal and no hash of a tag. -/
def Plain : Spots G → Prop
  | .inl (.inr (.mark ..)) | .inl (.inl (.cover ..)) | .inl (.inl (.markHash ..)) | .inl (.inl (.base (.cover ..)))
  | .inl (.inl (.base (.markHash ..))) => False
  | _ => True
/-- The oracle as calls meet it with real seals. -/
def seen (c : Chest G) : (x : Point G) → Low G x.Ans := c.ask look peek true fun x => look (.base x)
/-- The sender and the receiver of a tag between i and j. -/
def ends (i j : Party G) (out : Bool) : Party G × Party G := if out then (i, j) else (j, i)
def tagOf (W : Gear G) (c : Chest G) (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Low G Mark :=
  c.under W look peek true (seen c) i j (κ j) (.mark l (ends i j out).1 (ends i j out).2 v)
theorem mark_eq (s : Mid G) (i κ l j out v) : s.mark W i κ l j out v = tagOf W s.toChest i κ l j out v := rfl
/-- Names between standing parties are hidden, and a key is shown only at the fall of an end. -/
structure Tidy (c : Chest G) : Prop where
  named : ∀ z ∈ c.named, z.i ∉ c.vault.fallen → z.j ∉ c.vault.fallen → z.hidden
  opened : ∀ z ∈ c.opened, Opened c.vault.fallen z.1.1
/-- A later chest: more falls, more names, and more shown keys of pairs that stood. -/
structure Grows (c c' : Chest G) : Prop where
  keys : c'.vault.keys = c.vault.keys
  fallen : c.vault.fallen ⊆ c'.vault.fallen
  named : ∃ l, c'.named = c.named ++ l
  opened : ∃ l, c'.opened = c.opened ++ l ∧ ∀ z ∈ l, ¬ Opened c.vault.fallen z.1.1
/-- Party i has used the name o toward j. -/
def Entered (c : Chest G) (i j : Party G) (o : Option (Handle G)) : Prop := ∀ h ∈ o, ∃ z ∈ c.named, (z.i, z.j, z.h) = (i, j, h)
variable {c c' : Chest G} {i j : Party G} {o : Option (Handle G)} {κ : Ring G} {l : Label} {out : Bool} {v : Dig}
theorem Grows.same (k : c'.vault.keys = c.vault.keys) (f : c'.vault.fallen = c.vault.fallen) (n : c'.named = c.named) (p : c'.opened = c.opened) : Grows c c' :=
  ⟨k, f ▸ List.Subset.refl _, ⟨[], by rw [n, List.append_nil]⟩, [], by rw [p, List.append_nil], nofun⟩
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
  refine ⟨⟨by rw [a], by rewrite [a]; exact List.Subset.refl _, ⟨u, d⟩, [], by rw [b, List.append_nil], nofun⟩, fun z m => ?_, by rw [a, b]; exact t.opened⟩
  rw [a]; rw [d] at m
  exact (List.mem_append.1 m).elim (t.named z) (e z)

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
/-- The cells under the use u of a key. -/
def Under (u : Keyed G) (Q : Prop) (z : Spots G) : Prop := Plain z ∨ ∃ o l a b v, u = .mark l a b v ∧ z = tagCell o l a b v ∧ Q
theorem one_own (c : Chest G) (o) (u : Keyed G) {Q : Prop} (q : Q) : One (Under u Q) (c.own look peek true o u) := by
  cases u with
  | run => simp only [Chest.own]; split_ifs; exacts [one_look (.inl trivial), one_peek (.inl trivial)]
  | echo => exact one_peek (.inl trivial)
  | mark => exact one_peek (.inr ⟨_, _, _, _, _, rfl, rfl, q⟩)
theorem one_keyed (c : Chest G) (y) (u : Keyed G) : One (Under u (Tidy c → Opened c.vault.fallen u.pair)) (seen c (.keyed y u)) := by
  simp only [seen, Chest.ask, Vault.ask]
  split_ifs with e
  · cases u with
    | run rid p => exact one_own c none (.run rid p) fun _ => e.2.1
    | echo a b v w => exact one_own c none (.echo a b v w) fun _ => e.2.1
    | mark l a b v => exact one_own c none (.mark l a b v) fun _ => e.2.1
  · generalize f : List.find? _ c.opened = r
    rcases r with _ | z
    · exact one_look (x := .base (.keyed y u)) (.inl trivial)
    · have a := List.find?_some f
      exact one_own c (some z.1.2) u fun t => (of_decide_eq_true a).1 ▸ t.opened z (List.mem_of_find?_eq_some f)
/-- The points of seals. -/
def sealed : Point G → Bool | .cover .. | .markHash .. => true | _ => false
/-- A plain cell, or a tag with a fallen end. -/
def Shown (c : Chest G) (z : Spots G) : Prop := Plain z ∨ ∃ o l a b v, z = tagCell o l a b v ∧ (Tidy c → a ∈ c.vault.fallen ∨ b ∈ c.vault.fallen)
theorem one_seen (c : Chest G) {x : Point G} (h : sealed x = false) : One (Shown c) (seen c x) := by
  cases x with
  | keyed y u => exact (one_keyed c y u).mono fun z => Or.imp_right fun ⟨o, l, a, b, v, e, f, q⟩ => ⟨o, l, a, b, v, f, fun t => opened_pair.1 (by subst e; exact q t)⟩
  | cover | markHash => cases h
  | draw => simp only [seen, Chest.ask, Vault.ask]; cases c.vault.fallen.find? _ <;> exact one_look (.inl trivial)
  | nonce | secret | seeds =>
    simp only [seen, Chest.ask, Vault.ask]; cases c.vault.draws.find? _
    · exact one_look (.inl trivial)
    · simp only [Option.elim_some]; split_ifs <;> exact one_look (.inl trivial)
  | streams => simp only [seen, Chest.ask, Vault.ask]; cases c.flows.lookup _; exacts [one_look (.inl trivial), trivial]
  | _ => exact one_look (.inl trivial)
theorem one_seen' (c : Chest G) (x : Point G) : One (fun _ => True) (seen c x) := by
  by_cases h : sealed x
  · cases x <;> first | exact one_look trivial | cases h
  · exact (one_seen c (eq_false_of_ne_true h)).mono fun _ _ => trivial
theorem one_read (x : OnBytes.PairPoint) : One Plain (Chest.read (G := G) peek x) := by
  obtain ⟨_ | _, _⟩ := x <;> exact one_peek trivial
theorem one_more (c : Chest G) (x : More G) : One Plain (c.more peek x) := by
  cases x with
  | half => exact one_read _
  | coins =>
    simp only [Chest.more]; cases c.vault.draws.find? _
    · exact one_peek trivial
    · simp only [Option.elim_some]; split_ifs <;> exact one_peek trivial
  | wide => simp only [Chest.more]; cases c.wides.lookup _; exacts [one_peek trivial, trivial]
  | cts => exact one_peek trivial
/-- The rest is called at the point itself alone. -/
theorem ask_congr (c : Chest G) {r r' : (x : Point G) → Low G x.Ans} {x : Point G} (h : r x = r' x) : c.ask look peek true r x = c.ask look peek true r' x := by
  cases x <;> simp only [Chest.ask, Vault.ask, h]

/-! ## Values under keys -/
theorem plain_value (z : Named G) : Only Plain (Chest.value peek z) ∧ NoDraw (Chest.value peek z) :=
  ⟨(one_read _).only.1.bind fun _ => (one_read _).only.1.bind fun _ => trivial,
    noDraw_bind (one_read _).only.2 fun _ => noDraw_bind (one_read _).only.2 fun _ => trivial⟩
theorem under_only (c : Chest G) (i j o) (u : Keyed G) : Only (Under u True) (c.under W look peek true (seen c) i j o u) ∧
    NoDraw (c.under W look peek true (seen c) i j o u) := by
  unfold Chest.under; split
  · split_ifs
    · exact (one_own c o u trivial).only
    · exact ⟨(only_mono (plain_value _).1 fun _ => .inl).bind fun y => only_mono (one_keyed c y u).only.1 fun _ => .imp_right
        fun ⟨o, l, a, b, v, e, f, _⟩ => ⟨o, l, a, b, v, e, f, trivial⟩, noDraw_bind (plain_value _).2 fun y => (one_keyed c y u).only.2⟩
  · exact (one_own c o u trivial).only
theorem quiet_tag : NoDraw (tagOf W c i κ l j out v) := (under_only ..).2
/-- Between standing parties a tag is a private cell. -/
theorem tag_good (t : Tidy c) (hi : i ∉ c.vault.fallen) (hj : j ∉ c.vault.fallen) :
    tagOf W c i κ l j out v = .ask (tagCell (κ j) l (ends i j out).1 (ends i j out).2 v) .ret := by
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
theorem tag_only {P : Spots G → Prop} (h : ∀ z, Plain z → P z) (h' : ∀ o, P (tagCell o l (ends i j out).1 (ends i j out).2 v)) :
    Only P (tagOf W c i κ l j out v) :=
  only_mono (under_only ..).1 fun z u => u.elim (h z) fun ⟨o, _, _, _, _, e, f, _⟩ => by cases e; exact f ▸ h' o
theorem tag_reads {P : Spots G → Prop} (t : Tidy c) (h : ∀ z, Plain z → P z)
    (bad : ∀ o, i ∈ c.vault.fallen ∨ j ∈ c.vault.fallen → P (tagCell o l (ends i j out).1 (ends i j out).2 v))
    (good : i ∉ c.vault.fallen → j ∉ c.vault.fallen → P (tagCell (κ j) l (ends i j out).1 (ends i j out).2 v)) : Only P (tagOf W c i κ l j out v) := by
  by_cases u : i ∈ c.vault.fallen ∨ j ∈ c.vault.fallen
  · exact tag_only h fun o => bad o u
  · rw [tag_good t (fun x => u (.inl x)) fun x => u (.inr x)]; exact ⟨good (fun x => u (.inl x)) fun x => u (.inr x), fun _ => trivial⟩
theorem seen_lasts (g : Grows c c') {a b : Party G} (h : Opened c.vault.fallen (pairOf a b)) (y) :
    seen c' (.keyed y (.mark l a b v)) = seen c (.keyed y (.mark l a b v)) := by
  obtain ⟨u, e, n⟩ := g.opened
  have h' : Opened c'.vault.fallen (pairOf a b) := h.imp (g.fallen ·) (g.fallen ·)
  simp only [seen, Chest.ask, Vault.ask, Keyed.pair, g.keys, h, h', e, List.find?_append]
  generalize f : List.find? _ u = r
  rw [← f, List.find?_eq_none.2 fun z m w => n z m (by rw [(of_decide_eq_true w).1]; exact h), Option.or_none]
  rfl
/-- The tag under a name in use is the same program at all later times. -/
theorem tag_lasts (t : Tidy c) (g : Grows c c') (e : Entered c i j (κ j)) : tagOf W c' i κ l j out v = tagOf W c i κ l j out v := by
  unfold tagOf Chest.under
  rw [enter_eq e, enter_eq (e.grows g)]
  rcases k : κ j with _ | h
  · rfl
  obtain ⟨z₀, m, a⟩ := e h k
  obtain ⟨u, n⟩ := g.named
  rcases f : c.named.find? (fun z => (z.i, z.j, z.h) = (i, j, h)) with _ | z
  · exact absurd (decide_eq_true a) (List.find?_eq_none.1 f z₀ m)
  simp only [Option.bind_some, n, List.find?_append, f, Option.some_or]
  split_ifs with w
  · rfl
  refine congrArg _ (funext fun y => seen_lasts g (opened_pair.2 ?_) y)
  have a := List.find?_some f
  replace a := of_decide_eq_true a
  have : i ∈ c.vault.fallen ∨ j ∈ c.vault.fallen := by_contra fun x => w (t.named z (List.mem_of_find?_eq_some f)
    (by rw [(Prod.mk.inj a).1]; exact fun y => x (.inl y)) (by rw [(Prod.mk.inj (Prod.mk.inj a).2).1]; exact fun y => x (.inr y)))
  cases out
  exacts [this.symm, this]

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
  refine (obeys_mapM (Q := fun y => ¬ Opened c.vault.fallen y.1.1 ∧ (y.1.1.1 = j ∨ y.1.1.2 = j)) fun z m => .map (.any (plain_value z).1 fun _ => ?_)).bind
    fun keys hk => (any (only_mapM fun x _ => ?_)).bind fun flows _ => ?_
  · have := (of_decide_eq_true (List.mem_filter.1 m).2).2
    unfold Chest.mate at this
    split_ifs at this with a b d
    exacts [absurd this nofun, ⟨a, .inl b⟩, ⟨a, .inr d⟩, absurd this nofun]
  · obtain ⟨rid, k, o, sure⟩ := x
    refine ⟨trivial, fun _ => (h ..).bind fun _ => ?_⟩
    cases sure
    exacts [⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, trivial]
  refine Obeys.bind (L := fun _ => True) ?_ fun wides _ => ?_
  · exact any (only_mapM fun x _ => ⟨trivial, fun _ => (h' ..).bind fun _ => trivial⟩)
  refine Obeys.bind (L := fun k => k.keys = c.vault.keys ∧ k.fallen = c.vault.fallen ++ [j]) ?_ fun k ⟨a, b⟩ t => ?_
  · refine Obeys.bind (L := fun _ => True) ?_ fun _ _ => ⟨rfl, rfl⟩
    exact any (only_mapM fun x _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩)
  refine ⟨⟨a, b ▸ List.subset_append_left .., ⟨[], (List.append_nil _).symm⟩, keys, rfl, fun z m => (hk z m).1⟩, fun z m u w => ?_, fun z m => ?_⟩
  · exact t.named z m (fun x => u (b ▸ List.mem_append_left _ x)) fun x => w (b ▸ List.mem_append_left _ x)
  · show Opened k.fallen _
    rw [b]
    exact (List.mem_append.1 m).elim (fun m => (t.opened z m).imp (List.mem_append_left _) (List.mem_append_left _)) fun m =>
      (hk z m).2.imp (fun e => List.mem_append_right _ (List.mem_singleton.2 e)) fun e => List.mem_append_right _ (List.mem_singleton.2 e)
end MoulinMajority.Adaptive.Sealed.Keys.Seal
