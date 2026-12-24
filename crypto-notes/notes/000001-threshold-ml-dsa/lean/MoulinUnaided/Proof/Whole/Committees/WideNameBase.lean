import MoulinUnaided.Proof.Whole.Channels.LateRowNameBase
import MoulinUnaided.Whole.Pairwise.Hosts
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
open _root_.Common (ofCoins Leaves)
open _root_.Common (Layer Nothing)
open Moulin.Proof.Late (Tracks)
open MoulinUnaided.Whole.Pairwise.Pads (Makes)
variable {G : Setup} {T : Kinds} {α β γ I Q₀ Q : Type} {R₀ : Q₀ → Type} {N : Hosts G} {B : Net G T I R₀} {K : Kem}
  {Λ : Layer I R₀ α (Public N) Nothing Bool}

abbrev Owned (N : Hosts G) := (ℕ → Party G → Option (Use N ⊕ Bytes × Block)) × (Host N → ℕ)
def Notes.owned (u : Notes N T) : Owned N := (u.own, u.used)
structure Fresh (o : Owned N) (spent : Finset (Slot N)) (began : ℕ → Prop) : Prop where
  old : ∀ s ∈ spent, s.2.val < o.2 s.1
  own : ∀ c i s, o.1 c i = some (.inl s) → s.slot.2.val < o.2 s.slot.1 ∧ (¬ began c → s.slot ∉ spent)
  one : ∀ c i c' i' s s', o.1 c i = some (.inl s) → o.1 c' i' = some (.inl s') → s.slot = s'.slot → c = c' ∧ i = i'
def Grows (o o' : Owned N) : Prop := o' = o ∨ ∃ c own, o'.1 = Function.update o.1 c own ∧ (∀ a, o.2 a ≤ o'.2 a) ∧
  (∀ i s, own i = some (.inl s) → o.2 s.slot.1 ≤ s.slot.2.val ∧ s.slot.2.val < o'.2 s.slot.1) ∧
  ∀ i i' s s', own i = some (.inl s) → own i' = some (.inl s') → s.slot = s'.slot → i = i'
theorem Fresh.grow {o o' : Owned N} {spent b b'} (h : Fresh o spent b) (g : Grows o o') (m : ∀ c, b c → b' c) : Fresh o' spent b' := by
  rcases g with rfl | ⟨c, own, e, l, new, one⟩
  · exact ⟨h.old, fun c i s e => ⟨(h.own c i s e).1, fun n => (h.own c i s e).2 fun x => n (m c x)⟩, h.one⟩
  refine ⟨fun s hs => (h.old s hs).trans_le (l ..), fun d i s x => ?_, fun d i d' i' s s' x y z => ?_⟩ <;> rw [e] at *
  · by_cases k : d = c
    · subst k; rw [Function.update_self] at x
      obtain ⟨a, b⟩ := new i s x
      exact ⟨b, fun _ hs => by have := h.old _ hs; omega⟩
    · rw [Function.update_of_ne k] at x
      exact ⟨(h.own d i s x).1.trans_le (l ..), fun n => (h.own d i s x).2 fun z => n (m d z)⟩
  · by_cases k : d = c <;> by_cases k' : d' = c
    · subst k k'; rw [Function.update_self] at x y
      exact ⟨rfl, one _ _ _ _ x y z⟩
    · subst k; rw [Function.update_self] at x; rw [Function.update_of_ne k'] at y
      have := (new i s x).1; have := (h.own _ _ _ y).1; rw [z] at *; omega
    · subst k'; rw [Function.update_self] at y; rw [Function.update_of_ne k] at x
      have := (new i' s' y).1; have := (h.own _ _ _ x).1; rw [z] at *; omega
    · rw [Function.update_of_ne k] at x; rw [Function.update_of_ne k'] at y; exact h.one _ _ _ _ _ _ x y z
def mine (o : Owned N) (c : ℕ) : Finset (Slot N) := {t | ∃ i s, o.1 c i = some (.inl s) ∧ s.slot = t}
theorem Fresh.spend {o : Owned N} {spent} {b b' : ℕ → Prop} (h : Fresh o spent b) {c} (n : ¬ b c) (y : b' c) (m : ∀ c, b c → b' c) :
    Fresh o (spent ∪ mine o c) b' ∧ #(spent ∪ mine o c) = #spent + #(mine o c) := by
  refine ⟨⟨fun s hs => (mem_union.1 hs).elim (h.old s) fun x => ?_, fun d i s x => ⟨(h.own d i s x).1, fun z hs =>
    (mem_union.1 hs).elim ((h.own d i s x).2 fun w => z (m d w)) fun w => ?_⟩, h.one⟩,
    card_union_of_disjoint (disjoint_right.2 fun _ x => ?_)⟩
  · obtain ⟨i, t, e, rfl⟩ := (mem_filter.1 x).2
    exact (h.own _ _ _ e).1
  · obtain ⟨i', t, e, e'⟩ := (mem_filter.1 w).2
    exact z ((h.one _ _ _ _ _ _ x e e'.symm).1 ▸ y)
  · obtain ⟨i, t, e, rfl⟩ := (mem_filter.1 x).2
    exact (h.own _ _ _ e).2 n

def pairing : Low B N → ℕ | .svc (.pair ..) => 1 | _ => 0
theorem wt_makes {p : Lay B N β} (h : Makes (pairing · = 0) p) : Wt pairing p 0 := by
  simpa using wt_quiet (wt_zero p) h
variable {tab : Slot N → Bytes}
theorem adds_makes (x a e u r done) : Makes (pairing (B := B) · = 0) (adds K true tab x a e u r done) := by
  unfold adds
  repeat' first
    | with_reducible refine Makes.family fun _ => ?_
    | (show Makes _ (pairs ..); unfold pairs) | with_reducible refine Makes.map _ ?_
    | with_reducible refine Makes.bind ?_ fun _ => ?_ | with_reducible refine Makes.ite ?_ ?_ | exact True.intro
    | exact Makes.call rfl | split
theorem slot_some {u : Notes N T} {t j i s} (h : u.slot t j i = some s) : u.host i = some s.slot.1 ∧ i ∉ G.C ∧
    s.slot.2.val = u.used s.slot.1 + #{i' ∈ peers t j | i' < i ∧ u.host i' = some s.slot.1} := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split_ifs at h with c
  cases h
  exact ⟨ha, c.1.2.1, rfl⟩
theorem adds_ends (x a e u r done) : Ends (fun y => Grows u.owned y.2.owned) (adds (B := B) K true tab x a e u r done) := by
  unfold adds
  dsimp only
  split
  · have key {i s} (h : (if ¬ Keyed a.task a.seat i then none else if i ∈ G.C then some (.inr (K.enc (e.pk i) (e.seed i))) else
        (u.slot a.task a.seat i).map .inl : Option (Use N ⊕ Bytes × Block)) = some (.inl s)) :
        i ∈ peers a.task a.seat ∧ u.host i = some s.slot.1 ∧
          s.slot.2.val = u.used s.slot.1 + #{i' ∈ peers a.task a.seat | i' < i ∧ u.host i' = some s.slot.1} := by
      split_ifs at h with k c
      · cases h
      · obtain ⟨s', h, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        exact ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨k.2.1, c⟩, k⟩, (slot_some h).1, (slot_some h).2.2⟩
    have less {i i'} {b : Host N} (hi : i ∈ peers a.task a.seat) (hb : u.host i = some b) (l : i < i') :
        #{j ∈ peers a.task a.seat | j < i ∧ u.host j = some b} < #{j ∈ peers a.task a.seat | j < i' ∧ u.host j = some b} :=
      card_lt_card ⟨fun j hj => mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.1.trans l, (mem_filter.1 hj).2.2⟩,
        fun k => lt_irrefl i (mem_filter.1 (k (mem_filter.2 ⟨hi, l, hb⟩))).2.1⟩
    refine .inr ⟨_, _, rfl, fun _ => Nat.le_add_right .., fun i s h => ?_, fun i i' s s' h h' z => ?_⟩
    · obtain ⟨hi, hb, e⟩ := key h
      refine ⟨e ▸ Nat.le_add_right .., e ▸ Nat.add_lt_add_left (card_lt_card ⟨fun j hj =>
        mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.2⟩, fun k => lt_irrefl i (mem_filter.1 (k (mem_filter.2 ⟨hi, hb⟩))).2.1⟩) _⟩
    · obtain ⟨hi, hb, e⟩ := key h
      obtain ⟨hi', hb', e'⟩ := key h'
      rw [z] at hb e
      rcases lt_trichotomy i i' with l | l | l
      · have := less hi hb l; omega
      · exact l
      · have := less hi' hb' l; omega
  all_goals repeat' first
    | exact .inl rfl | with_reducible refine Ends.ite ?_ ?_ | refine Ends.bind _ fun _ => ?_
theorem adds_from (x a e u r done) {o} (h : u.owned = o) : Ends (fun y => Grows o y.2.owned) (adds (B := B) K true tab x a e u r done) :=
  h ▸ adds_ends ..

def Vault.named (v : Vault N T) : Finset (Known G T) := (v.keys.filterMap (·.2.getRight?)).toFinset
theorem key_named {v : Vault N T} {h k} (e : v.key h = .inr k) : k ∈ v.named := by
  unfold Vault.key at e
  rw [List.getD_eq_getElem?_getD] at e
  cases x : v.keys[h]? <;> rw [x] at e
  · cases e
  · exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? x, congrArg Sum.getRight? e⟩)
theorem named_add (v : Vault N T) (b k) : (v.add b k).2.named = v.named ∪ k.getRight?.toFinset := by
  cases k <;> simp [Vault.named, Vault.add, List.filterMap_append, List.filterMap_cons]
abbrev Paired (N : Hosts G) (T : Kinds) := fun y : Known G T × Public N × Input G T => y.2.2.Val
theorem tracks_inside {p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} {P : β → Prop} (h : Leaves P p) (s) :
    Tracks (inside Λ p : Above Λ T (Paired N T) β) s fun b s' => P b ∧ s' = s := by
  induction p with
  | ret b => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask y k ih => rcases y with e | z; exacts [e.elim, fun r => ih r (h r)]
end MoulinUnaided.Whole.Pairwise.OnHosts
