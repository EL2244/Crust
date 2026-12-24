import Pingo.Game.Inner.Ledger.Legal

/-! # Pingo: what a legal ledger holds

A lookup has a value exactly if the call was made. `Backed` is the part of a rule that stays true after the call. -/
noncomputable section
namespace Pingo.Ledger
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {l l' : Ledger Γ}
  {x y : Inner Γ} {a : x.Ans}

section Iff
variable (h : Legal C l)
include h
theorem Legal.layout_iff {pid L} : l.layout pid = some L ↔ l.Has (.pool pid L) :=
  ⟨layout_mem, fun ⟨_, m⟩ => let ⟨_, _, _, s, _⟩ := h.of_mem m; h.layout_later s (by simp)⟩
theorem Legal.listed_iff {lst p} : l.listed lst = some p ↔ l.Has (.list lst p) :=
  ⟨listed_mem, fun ⟨_, m⟩ => let ⟨_, _, _, s, _⟩ := h.of_mem m; h.listed_later s (by simp)⟩
theorem Legal.scene_iff {vw s} : l.scene vw = some s ↔ l.Has (.view vw s) :=
  ⟨scene_mem, fun ⟨_, m⟩ => let ⟨_, _, _, s, _⟩ := h.of_mem m; h.scene_later s (by simp)⟩
theorem Legal.twist_iff {pid b k j w} : l.twist pid b k j = some w ↔ l.Has (.cells pid b k j w) :=
  ⟨twist_mem, fun ⟨_, m⟩ => let ⟨_, _, _, s, _⟩ := h.of_mem m; h.twist_later s (by simp)⟩
theorem Legal.scored_iff {pid b k j c o} : l.scored pid b k j = some (c, o) ↔ ⟨.score pid b k j c, o⟩ ∈ l :=
  ⟨scored_mem, fun m => let ⟨_, _, _, s, _⟩ := h.of_mem m; h.scored_later s (by simp)⟩
theorem Legal.tossed_iff {pid b k v ω} : l.tossed pid b k = some (v, ω) ↔ ⟨.toss pid b k v, ω⟩ ∈ l :=
  ⟨tossed_mem, fun m => let ⟨_, _, _, s, _⟩ := h.of_mem m; h.tossed_later s (by simp)⟩
theorem Legal.weighed_iff {ct j w u} : l.weighed ct j = some (w, u) ↔ ⟨.weights ct j w, u⟩ ∈ l :=
  ⟨weighed_mem, fun m => let ⟨_, _, _, s, _⟩ := h.of_mem m; h.weighed_later s (by simp)⟩
theorem Legal.proved_iff {ct j k v} : l.proved ct j = some (k, v) ↔ ⟨.prove ct k j, some v⟩ ∈ l :=
  ⟨proved_mem, fun m => let ⟨_, _, _, s, _⟩ := h.of_mem m; h.proved_later s (by simp)⟩
theorem Legal.replied_of_mem {ct j u v} (m : ⟨.reply ct j u, v⟩ ∈ l) : l.replied ct j = some (v - u) :=
  let ⟨_, _, _, s, _⟩ := h.of_mem m; h.replied_later s (by simp)
theorem Legal.place_iff {ct pid b L} : l.place ct = some (pid, b, L) ↔ l.Has (.content ct pid b) ∧ l.layout pid = some L := by
  refine ⟨fun e => ⟨place_mem e, place_layout e⟩, fun ⟨⟨_, m⟩, e⟩ => ?_⟩
  obtain ⟨l₀, _, _, s, -, -, L', u, -⟩ := h.of_mem m
  have v := h.layout_later ((List.suffix_cons ..).trans s) u
  cases v.symm.trans e
  exact h.place_later s (by simp [Option.mem_def.1 u])
end Iff

/-! ## Properties that stay -/
section Stay
variable (h : Legal C l') (s : l <:+ l')
include h s
theorem Legal.opened_later {pid b j} : l.Opened pid b j → l'.Opened pid b j :=
  fun ⟨ct, L, z, e, m⟩ => ⟨ct, L, z, h.place_later s e, m.mono s⟩
theorem Legal.openable_later {pid b j} : l.Openable C pid b j → l'.Openable C pid b j :=
  fun ⟨ct, L, e, ⟨z, m⟩, u⟩ => ⟨ct, L, h.place_later s e, ⟨z, m.mono s⟩, fun k p c d => (u k p c d).mono s⟩
theorem Legal.tossedList_later {lst} : l.Tossed C lst → l'.Tossed C lst :=
  fun ⟨p, L, j, e, e', u, m⟩ => ⟨p, L, j, h.listed_later s e, h.layout_later s e', u, m.mono s⟩
theorem Legal.folded_later {ct j} (e : 9 ≤ (l.folded ct j).length) : l'.folded ct j = l.folded ct j :=
  h.later (P := fun l₁ => l₁.folded ct j = l.folded ct j) s rfl fun _ _ u v => (u.folded (v ▸ e)).trans v
theorem Legal.own_later {pid b ct k j z} : l.Own pid b ct k j z → l'.Own pid b ct k j z :=
  fun ⟨⟨w, o, e₁, e₂, e₃⟩, e₄, e₅, e₆, e₇⟩ => ⟨⟨w, o, h.twist_later s e₁, h.scored_later s e₂, e₃⟩, h.got_later s (by exact trivial) e₄,
    h.proved_later s e₅, h.weighed_later s e₆, (h.folded_later s (by simp [e₇])).trans e₇⟩
theorem Legal.acts_later {pid b j} {P P' : Layout Γ → Prop} (i : ∀ L, P L → P' L) : l.Acts C pid b j P → l'.Acts C pid b j P' :=
  fun ⟨L, e, u, v, w, p⟩ => ⟨L, h.layout_later s e, u, v, w, i L p⟩
omit h in
theorem Closes.mono {L vw j p} (c : l.Closes C L vw j p) : l'.Closes C L vw j p := fun q u v => (c q u v).mono s
end Stay
theorem ne_none_of {β : Type} {o o' : Option β} (i : ∀ v, o = some v → o' = some v) (h : o ≠ none) : o' ≠ none := by
  cases o with
  | none => exact (h rfl).elim
  | some v => simp [i v rfl]

/-! ## The rules after the call -/
variable (C l) in
/-- What the rule of a call leaves true on all later ledgers. -/
def Backed : Inner Γ → Prop
  | .read G _ => ¬ Disjoint G C
  | .pool pid L => l.layout pid = some L
  | .coins pid => l.layout pid ≠ none
  | .kappa pid n j => ∃ L ∈ l.layout pid, L.S j ∉ C ∧ L.Uses n ∧ Γ.Active n j
  | .leaf pid b k j => l.Acts C pid b j (k < ·.size)
  | .list lst pid => l.listed lst = some pid ∧ l.layout pid ≠ none
  | .point lst j => ∃ pid ∈ l.listed lst, ∃ L ∈ l.layout pid, L.S j ∉ C
  | .toss pid b k _ => ∃ L ∈ l.layout pid, b < L.blocks ∧ k < L.size
  | .commit pid b j => l.Acts C pid b j fun L => ∀ k < L.size, l.Has (.leaf pid b k j)
  | .cells pid b k j w => l.twist pid b k j = some w ∧ l.Has (.commit pid b j) ∧ l.Acts C pid b j (k < ·.size)
  | .content ct pid b => ∃ L, l.place ct = some (pid, b, L) ∧ b < L.blocks
  | .bind ct j => ∃ y ∈ l.place ct, y.2.2.S j ∉ C
  | .gate ct j i => l.Has (.bind ct j) ∧ ∃ y ∈ l.place ct, ¬ Γ.Active y.2.1 j ∧ i ∈ Γ.keepers y.2.1 ∧ y.2.2.S i ∉ C
  | .reply ct j _ => l.Has (.bind ct j) ∧ ∃ y ∈ l.place ct, Γ.Active y.2.1 j ∧ (∀ k < y.2.2.size, l.twist y.1 y.2.1 k j ≠ none) ∧
      l.Has (.commit y.1 y.2.1 j)
  | .opens ct j last => (∃ x, l.Has (.reply ct j x)) ∧ ∃ y ∈ l.place ct, l.Openable C y.1 y.2.1 j ∧
      (last.isSome → (∀ k < y.2.2.size, l.tossed y.1 y.2.1 k ≠ none) ∧ ∀ p, y.2.2.S p ∉ C →
        l.Has (.bind ct p) ∧ (Γ.Active y.2.1 p → l.Opened y.1 y.2.1 p))
  | .score pid b k j c => l.Has (.coins pid) ∧ l.Opened pid b j ∧ JointTest.Fit c ∧ ∃ w ∈ l.twist pid b k j, ¬ Γ.tw.void w
  | .prove ct k j => l.Has (.bind ct j) ∧
      ∃ y ∈ l.place ct, l.scored y.1 y.2.1 k j ≠ none ∧ l.Has (.kappa y.1 (turnOf j y.2.1) j)
  | .weights ct j _ => l.proved ct j ≠ none
  | .coin ct j s => l.weighed ct j ≠ none ∧ s ≠ 0 ∧ s ≠ 1
  | .view vw s => l.scene vw = some s ∧ ∃ y ∈ l.place s.ct, s.k < y.2.2.size ∧ ∀ p, let x := s.item p
      x.p = Γ.seat x.p y.2.1 p ∧ ∃ c, x.name = ⟨y.1, y.2.1, y.2.2.S x.p, s.ct, s.k, c⟩
  | .respond vw j => ∃ s ∈ l.scene vw, ∃ y ∈ l.place s.ct, ∃ p, (s.item p).p = j ∧ l.Own y.1 y.2.1 s.ct s.k j (s.item p)
  | .part vw j p => Keeps p ∧ ∃ s ∈ l.scene vw, l.Has (.bind s.ct j) ∧
      ∃ y ∈ l.place s.ct, Γ.Active y.2.1 j → l.Has (.respond vw j)
  | .tryLeaf .. | .tryTurn .. | .trySd .. | .tryGate .. | .tryKey .. => True
theorem Legal.backed (h : Legal C l) (m : l.Has x) : l.Backed C x := by
  obtain ⟨a, m⟩ := m
  obtain ⟨l₀, T, pick, s', -, u⟩ := h.of_mem m
  have s : l₀ <:+ l := (List.suffix_cons ..).trans s'
  cases x <;> simp only [Backed, Allows] at u ⊢
  case read => exact u
  case pool => exact h.layout_iff.2 ⟨_, m⟩
  case coins => exact ne_none_of (fun _ => h.layout_later s) u
  case kappa => obtain ⟨-, L, e, v⟩ := u; exact ⟨L, h.layout_later s e, v⟩
  case leaf => exact h.acts_later s (fun _ => id) u.2
  case list => exact ⟨h.listed_iff.2 ⟨_, m⟩, ne_none_of (fun _ => h.layout_later s) u.2⟩
  case point => obtain ⟨p, e, ⟨L, e', v⟩, -⟩ := u; exact ⟨p, h.listed_later s e, L, h.layout_later s e', v⟩
  case toss => obtain ⟨-, ⟨L, e, v⟩, -⟩ := u; exact ⟨L, h.layout_later s e, v⟩
  case commit => exact h.acts_later s (fun _ v k hk => (v k hk).mono s) u.2
  case cells => exact ⟨h.twist_iff.2 ⟨_, m⟩, u.2.1.mono s, h.acts_later s (fun _ => id) u.2.2⟩
  case content => obtain ⟨-, L, e, v⟩ := u; exact ⟨L, h.place_iff.2 ⟨⟨_, m⟩, h.layout_later s e⟩, v⟩
  case bind => obtain ⟨y, e, v, -⟩ := u; exact ⟨y, h.place_later s e, v⟩
  case gate => obtain ⟨-, b, y, e, v⟩ := u; exact ⟨b.mono s, y, h.place_later s e, v⟩
  case reply =>
    obtain ⟨-, b, y, e, v, w, c⟩ := u
    exact ⟨b.mono s, y, h.place_later s e, v, fun k hk => ne_none_of (fun _ => h.twist_later s) (w k hk), c.mono s⟩
  case opens ct j last =>
    obtain ⟨⟨z, r⟩, y, e, -, v, w⟩ := u
    refine ⟨⟨z, r.mono s⟩, y, h.place_later s e, h.openable_later s ⟨_, _, e, ⟨z, r⟩, v⟩, fun q =>
      ⟨fun k hk => ne_none_of (fun _ => h.tossed_later s) ((w q).1 k hk), fun p hp => ⟨((w q).2 p hp).1.mono s, fun ac => ?_⟩⟩⟩
    by_cases pj : p = j
    · exact pj ▸ ⟨ct, _, last, h.place_later s e, _, m⟩
    · exact h.opened_later s (((w q).2 p hp).2 ac pj)
  case score => obtain ⟨-, c, o, f, w, e, v⟩ := u; exact ⟨c.mono s, h.opened_later s o, f, w, h.twist_later s e, v⟩
  case prove =>
    obtain ⟨-, b, y, e, v, w⟩ := u
    exact ⟨b.mono s, y, h.place_later s e, ne_none_of (fun _ => h.scored_later s) v, w.mono s⟩
  case weights => exact ne_none_of (fun _ => h.proved_later s) u.1
  case coin => exact ⟨ne_none_of (fun _ => h.weighed_later s) u.1, u.2.2⟩
  case view => obtain ⟨-, y, e, v⟩ := u; exact ⟨h.scene_iff.2 ⟨_, m⟩, y, h.place_later s e, v⟩
  case respond => obtain ⟨z, e, -, y, e', p, v, w⟩ := u; exact ⟨z, h.scene_later s e, y, h.place_later s e', p, v, h.own_later s w⟩
  case part =>
    obtain ⟨-, k, z, e, b, y, e', v, -⟩ := u
    exact ⟨k, z, h.scene_later s e, b.mono s, y, h.place_later s e', fun q => (v q).mono s⟩
end Pingo.Ledger
