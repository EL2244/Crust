import Refine.Yedoma.Proof.Layout.Words
import Refine.Yedoma.Proof.Layout.Costs
/-! # Step 1 returns: the lines of all slots -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program Deal Classical
open _root_.seed_engine.program (Wire Public Picks Ring Family)
open profile (Kind)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {p : Profile} {o : Order} {U : U32} {turns : List ℕ} {D D' : Dealing}
  {carried : List New}

/-- The lines of a rounding and their entries. -/
def Lined (p : Profile) (U : U32) (turns : List ℕ) (D : Dealing) (first count : ℕ) (r : Rounding) : Prop :=
  let f := p.leaders
  Covers D r.lines ∧ r.lines.long ∧ count * 1536 ≤ r.lines.count ∧
  if 0 < f then r.runs.map (fun x => (x.1, x.2.1)) = stretches ⟨.Low, first, count, none, [], 0, none⟩ turns ∧
      ∀ x ∈ r.runs, x.2.2.length = f + 1 ∧ ∀ w ≤ f, let e := D.entries[x.2.2[w]!]!
        let leaders := inTurn U turns[x.1]! f
        x.2.2[w]! < D.entries.length ∧ e.count = x.2.1 * 1536 ∧ e.long ∧ e.late ∧ e.source = none ∧
          if w < f then ∃ b a, e.owner = .dealer leaders[w]! b a else e.owner = .outside (setOf leaders)
    else r.runs = [] ∧ ∀ y ∈ r.lines.words[0]!,
      D.entries[y.1]!.late ∧ D.entries[y.1]!.source ≠ none ∧ y.2.2 = D.entries[y.1]!.count
/-- Entry i lies under the rounding r. -/
def Under (p : Profile) (r : Rounding) (i : ℕ) : Prop := if 0 < p.leaders then ∃ x ∈ r.runs, i ∈ x.2.2 else ∃ y ∈ r.lines.words[0]!, y.1 = i
/-- What step 1 leaves in slot s, and all later steps keep. -/
structure Sourced (p : Profile) (o : Order) (U : U32) (turns : List ℕ) (D : Dealing) (s : ℕ) (l : Slot) : Prop where
  lots : l.lots.map Lot.bare = (lotsIn p o s).1
  covers : Covers D l.nonces ∧ Covers D l.digits ∧ Covers D l.masks
  long : l.nonces.long = true ∧ l.digits.long = false ∧ l.masks.long = false
  early : Early D l.nonces ∧ Early D l.digits ∧ Early D l.masks
  pools : l.pools = (noncePools p o (lotsIn p o s).1).2 ∧ l.nonces.Sized ∧ l.pools.length = l.nonces.pools.length ∧
    (0 < l.nonces.groups ↔ ∃ x ∈ (lotsIn p o s).1, x.kind ≠ .Low) ∧ l.digits.Sized ∧ l.digits.pools.length = p.slots
  masks : Spans p o (lotsIn p o s).1 l.masks ∧ l.maskOf = maskOf p o (lotsIn p o s).1 (lotsIn p o s).2 l.masks
  apart : l.nonces.Apart ∧ l.digits.Apart
  rounding : (l.rounding = none → ∀ x ∈ (lotsIn p o s).1, x.kind ≠ .Low) ∧
    ∀ r ∈ l.rounding, ∃ x ∈ (lotsIn p o s).1.getLast?, x.kind = .Low ∧ Lined p U turns D x.first x.count r
  sizes : l.nonces.count ≤ 1872 * perSlot p ∧ l.digits.count ≤ 126 * perSlot p + 398 ∧ l.masks.count ≤ 58 * perSlot p + 216 ∧
    ∀ r ∈ l.rounding, r.lines.count ≤ 1560 * perSlot p + 24
theorem Deal.Extends.at (h : Extends D D') {i} (hi : i < D.entries.length) : let (e, e') := (D.entries[i]!, D'.entries[i]!)
    e'.owner = e.owner ∧ e'.count = e.count ∧ e'.long = e.long ∧ e'.late = e.late ∧ e'.source = e.source := by
  simp only; rw [h.2.2.2 i hi]; simp
theorem covered {L : Lines} (c : Covers D L) {w : ℕ} {x} (m : x ∈ L.words[w]!) : x.1 < D.entries.length ∧ D.entries[x.1]!.long = L.long := by
  by_cases hw : w < L.words.length
  · have := (c.2.2.2 _ (by simp [hw] : L.words[w]! ∈ L.words)).2.2 x m; exact ⟨this.1, this.2.1⟩
  · simp [hw, default] at m
theorem Deal.Early.extend {L} (h : Early D L) (c : Covers D L) (e : Extends D D') : Early D' L := fun w m x m' => by
  rw [(e.at ((c.2.2.2 w m).2.2 x m').1).2.2.2.1]; exact h w m x m'
theorem Lined.extend {first count r} (h : Lined p U turns D first count r) (e : Extends D D') : Lined p U turns D' first count r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨Proof.dealLasts.2.1 _ _ _ e h1, h2, h3, ?_⟩
  split
  · rw [if_pos ‹_›] at h4
    refine ⟨h4.1, fun x m => ⟨(h4.2 x m).1, fun w hw => ?_⟩⟩
    obtain ⟨g1, g2⟩ := (h4.2 x m).2 w hw
    obtain ⟨e1, e2, e3, e4, e5⟩ := e.at g1
    exact ⟨g1.trans_le e.2.2.1, by rwa [e1, e2, e3, e4, e5]⟩
  · rw [if_neg ‹_›] at h4
    refine ⟨h4.1, fun y m => ?_⟩
    obtain ⟨-, e2, -, e4, e5⟩ := e.at (covered h1 m).1
    rw [e2, e4, e5]; exact h4.2 y m
theorem Sourced.extend {s l} (h : Sourced p o U turns D s l) (e : Extends D D') : Sourced p o U turns D' s l :=
  ⟨h.lots, ⟨Proof.dealLasts.2.1 _ _ _ e h.covers.1, Proof.dealLasts.2.1 _ _ _ e h.covers.2.1, Proof.dealLasts.2.1 _ _ _ e h.covers.2.2⟩, h.long,
    ⟨h.early.1.extend h.covers.1 e, h.early.2.1.extend h.covers.2.1 e, h.early.2.2.extend h.covers.2.2 e⟩, h.pools, h.masks, h.apart,
    ⟨h.rounding.1, fun r m => by obtain ⟨x, g1, g2, g3⟩ := h.rounding.2 r m; exact ⟨x, g1, g2, g3.extend e⟩⟩, h.sizes⟩
theorem apart_of {l : Lines} {pools : List Pool} {f : Pool → ℕ}
    (h : l.pools = (List.range pools.length).map fun k => (((pools.take k).map f).sum, f pools[k]!)) : l.Apart := by
  intro i hi j hj
  have hi' : i < pools.length := by simpa [h] using hi
  have e (k) (hk : k < pools.length) : l.pools[k]! = (((pools.take k).map f).sum, f pools[k]!) := by simp [h, hk]
  rw [e i hi', e j (by omega), getElem!_pos pools j (by omega)]
  have := List.sum_take_succ (pools.map f) j (by simp; omega)
  have h2 := List.Sublist.sum_le_sum ((List.take_sublist_take_left (l := pools.map f) (Nat.succ_le_of_lt hj))) (by simp)
  simp only [List.map_take, List.getElem_map, Nat.succ_eq_add_one] at *
  omega
/-- The state of a dealing in step 1, with room for pools that cost k. -/
structure Open (p : Profile) (U : U32) (n : Net) (D : Dealing) (k : ℕ) : Prop where
  dealt : Dealt D n
  shut : Shut D false ∧ Shut D true
  code : D.code = p.codeOf ∧ D.preparers = U
  slots : n.terms.slots.val = p.slots
  size : 580 * D.entries.length + 7 * D.load + 4 * k ≤ 50480000
/-- No new entry is late. -/
def Calm (D D' : Dealing) : Prop := ∀ i < D'.entries.length, D.entries.length ≤ i → D'.entries[i]!.late = false

theorem Below.lines (H : Below E) {k s long pools late} (h : Open p U u.net D (cost pools + k)) (hs : s < p.slots)
    (hp : ∀ P ∈ pools, P.slot < p.slots ∧ ∀ t ∈ P.turn, t < lanes) :
    (loose E V).Gives (cost pools) u (D.lines s long pools late) fun a u' => Open p U u'.net a.2 k ∧ Extends D a.2 ∧ Covers a.2 a.1 ∧
      Listed D a.2 a.1 long pools late ∧ (late = .No → Early a.2 a.1 ∧ Calm D a.2) := by
  have := cost_ge pools
  have := h.size
  refine ((loosen (((H.deal E V H.B u).2 D h.dealt).1 s long pools late h.shut.1 h.shut.2 (h.slots ▸ hs) (h.slots ▸ hp)
    (by simp only [lanes]; omega))).more (by omega)).imp fun a u' l ⟨h1, h2, h3, _, h5, h6, h7⟩ => ⟨⟨h1, ⟨h2, h3⟩, ⟨h5.1.trans h.code.1, h5.2.1.trans h.code.2⟩,
      by rw [l.grows.within.terms, h.slots], by have := h7.size; omega⟩, h5, h6, h7, ?_⟩
  rintro rfl
  have key : ∀ w < D.code.words, ∀ x ∈ a.1.words[w]!, a.2.entries[x.1]!.late = false := fun w hw x m => by
    simpa using (h7.whole w hw x m).2.2.1
  refine ⟨fun w m x m' => ?_, fun i hi hi' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact key i (by rw [← h5.1, ← h6.2.1]; exact hi) x (by simpa [hi] using m')
  · obtain ⟨w, hw, x, m, rfl⟩ := h7.all i hi hi'
    exact key w hw x m
theorem Below.rounding (H : Below E) (hp : p.Valid) {k s} {x : Lot} (hx : x.count ≤ 64) (h0 : 0 < x.count) (ht : ∀ a : ℕ, turns[a]! < lanes) (hs : s < p.slots) :
    let pools : List Pool := if 0 < p.leaders then (stretches x turns).map (fun y => ⟨y.2 * 1536, 0, some turns[y.1]!⟩) else [⟨x.count * 1536, s, none⟩]
    Open p U u.net D (cost pools + k) → (loose E V).Gives (cost pools) u (roundingLines p D s x turns) fun a u' =>
      Open p U u'.net a.2 k ∧ Extends D a.2 ∧ Lined p U turns a.2 x.first x.count a.1 ∧ a.1.opened = [] ∧
        a.1.lines.count ≤ (pools.map (·.lines)).sum + 24 * pools.length ∧
        ∀ i < a.2.entries.length, D.entries.length ≤ i → a.2.entries[i]!.late → Under p a.1 i := by
  intro pools h
  have C := H.C (V := V)
  have known := hp.known
  have few := (h.code.1 ▸ known : D.code.Known).lines_pos.2.2.2
  unfold roundingLines
  by_cases hl : 0 < p.leaders
  · simp only [pools, hl, if_true] at h ⊢
    have code := h.code.1.trans (leaders_code hl)
    refine C.bind (H.lines h hs (fun P m => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact ⟨by show 0 < _; omega, fun _ e => by cases e; exact ht _⟩)) le_rfl ?_
    rintro ⟨l, D'⟩ u₁ a₁ ⟨h1, h2, h3, h4, -⟩
    obtain ⟨c1, c2, c3⟩ := stretches_cover (low := x) (turns := turns)
    have led := h4.led _ code (fun P m => by
      obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; exact ⟨by have := (c3 _ m').1; show 0 < y.2 * 1536; omega, nofun⟩)
    have words : l.words.length = p.leaders + 1 := by rw [h3.2.1, h2.1, code]; rfl
    have len : ∀ w ∈ l.words, w.length = (stretches x turns).length := fun w m => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      simpa [hi] using (led i (by omega)).1
    have cnt : l.count = x.count * 1536 := by
      have one : D.code.lines = 1 := by rw [code]; rfl
      rw [(sized_of (one ▸ one_pos) (h3.1.trans (by rw [h2.1])) h3.2.2.1 h4.spans.2.1 h4.spans.2.2).2.2.2.1 one, ← c1, List.map_map, ← List.sum_map_mul_right]
      rfl
    refine need_bind (fun w m => ⟨(len w m).ge, (h3.2.2.2 w m).1, fun y m' => ?_⟩) (C.pure ⟨h1, h2, ⟨?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩)
    · have := ((h3.2.2.2 w m).2.2 y m').2.2
      have : D'.entries[y.1]!.count ≤ D'.load := List.single_le_sum (by simp) _
        (List.mem_map_of_mem (by simp [((h3.2.2.2 w m).2.2 y m').1]))
      have := h1.dealt.small.2.2.1
      dsimp only at *
      omega
    · dsimp only; split
      · obtain ⟨b1, b2, b3⟩ := byTop_covers (count := x.count) hp
        refine Proof.dealLasts.2.2.2 _ _ _ h3 (cnt ▸ b2) (cnt ▸ b3) fun w m => ?_
        have := (perSlot_le hp).1
        have := Nat.mul_le_mul (Nat.mul_le_mul this hx) (c2.trans hx)
        rw [b1, len w m]; simp only [lanes]; omega
      · exact h3
    · dsimp only; split <;> exact h4.spans.1
    · dsimp only; split <;> exact cnt.ge
    · simp only [hl, if_true, List.map_map, List.mem_map]
      refine ⟨by rw [show stretches _ turns = stretches x turns from rfl]; exact List.zipIdx_map_fst 0 _, ?_⟩
      rintro _ ⟨⟨y, k⟩, m, rfl⟩
      obtain ⟨hk, ey⟩ := List.mem_zipIdx' m
      refine ⟨by simp [words], fun w hw => ?_⟩
      obtain ⟨g1, g2⟩ := led w hw
      have g2 := g2 k (by simpa using hk)
      have mem : (l.words[w]!)[k]! ∈ l.words[w]! := by rw [getElem!_pos _ k (by rw [g1]; simpa using hk)]; exact List.getElem_mem _
      have g3 := h4.whole w (by rw [code]; exact Nat.lt_succ_of_le hw) _ mem
      have e : (l.words.map (·[k]!.1))[w]! = (l.words[w]!)[k]!.1 := by simp [show w < l.words.length by omega]
      simp only [e]
      refine ⟨(covered h3 mem).1, by rw [ey]; simpa [hk] using g2.1, by rw [(covered h3 mem).2, h4.spans.1], by simpa using g3.2.2.1,
        by simpa using g3.2.2.2, by rw [ey]; simpa [hk, h.code.2] using g2.2⟩
    · dsimp only; split <;> exact lines_le (l := l) few (h3.1.trans (by rw [h2.1])) h4.spans.2.1
    · intro i hi hi' _
      obtain ⟨w, hw, y, m, rfl⟩ := h4.all i hi hi'
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
      have hw : w < l.words.length := by rw [h3.2.1, h2.1]; exact hw
      have hk' : k < (stretches x turns).length := by rw [← len l.words[w] (List.getElem_mem _)]; simpa [hw] using hk
      simp only [Under, hl, if_true, List.mem_map]
      exact ⟨_, ⟨(_, k), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk'), rfl⟩, List.mem_map.2 ⟨l.words[w], List.getElem_mem _, by
        simp [hw] at hk ⊢; simp [hk]⟩⟩
  · simp only [pools, hl, if_false] at h ⊢
    refine C.bind (H.lines h hs (by simpa using hs)) le_rfl ?_
    rintro ⟨l, D'⟩ u₁ a₁ ⟨h1, h2, h3, h4, -⟩
    have z : D.code.leadersOf = 0 := by rw [h.code.1]; exact Nat.eq_zero_of_not_pos hl
    have pos := (h.code.1 ▸ known : D.code.Known).lines_pos
    refine C.pure ⟨h1, h2, ⟨h3, h4.spans.1, ?_, ?_⟩, rfl, lines_le few (h3.1.trans (by rw [h2.1])) h4.spans.2.1, fun i hi hi' late => ?_⟩
    · simpa using (sized_of pos.1 (h3.1.trans (by rw [h2.1])) h3.2.2.1 h4.spans.2.1 h4.spans.2.2).2.2.1
    · simp only [hl, if_false, true_and]
      intro y m
      obtain ⟨-, g1, g2, g3⟩ := h4.whole 0 pos.2.1 y m
      exact ⟨by simpa [z] using g2, by simpa using g3, by rw [g1]⟩
    · obtain ⟨w, hw, y, m, rfl⟩ := h4.all i hi hi'
      have := (h4.whole w hw y m).2.2.1.1 late
      simp only [Under, hl, if_false]
      obtain rfl : w = 0 := by simpa [z] using this
      exact ⟨y, m, rfl⟩
theorem Below.sources (H : Below E) (hp : p.Valid) (ho : o.Formed) (hf : o.Fits p carried) (ht : ∀ a : ℕ, turns[a]! < lanes) {k s}
    (hs : s < p.slots) (h : Open p U u.net D (slotCost p + k)) : (loose E V).Gives (slotCost p) u (sources p o D s turns) fun a u' =>
      Open p U u'.net a.2 k ∧ Extends D a.2 ∧ Sourced p o U turns a.2 s a.1 ∧ a.1.lots = (lotsIn p o s).1 ∧ a.1.top = [] ∧
        (∀ r ∈ a.1.rounding, r.opened = []) ∧
        ∀ i < a.2.entries.length, D.entries.length ≤ i → a.2.entries[i]!.late → ∃ r ∈ a.1.rounding, Under p r i := by
  have C := H.C (V := V)
  obtain ⟨n1, n2, n3, n4, n5⟩ := noncePools_spec (s := s) hp ho hf
  have bare : (lotsIn p o s).1.map Lot.bare = (lotsIn p o s).1 := (List.map_congr_left (g := id)
    fun x m => by obtain ⟨-, e1, e2, e3, -⟩ := lotsIn_mem m; cases x; simp only at e1 e2 e3; simp [Lot.bare, e1, e2, e3]).trans (List.map_id _)
  unfold Program.sources
  generalize hl : (lotsIn p o s).1 = lots at *
  let round : List Pool := if lots.getLast?.any (·.kind = .Low) then (if 0 < p.leaders then
    (stretches lots[lots.length - 1]! turns).map (fun y => ⟨y.2 * 1536, 0, some turns[y.1]!⟩) else [⟨lots[lots.length - 1]!.count * 1536, s, none⟩]) else []
  have last : lots.getLast?.any (·.kind = .Low) → lots[lots.length - 1]! ∈ lots.getLast? ∧ lots[lots.length - 1]!.kind = .Low := by
    rw [List.getLast?_eq_getElem?, List.getElem!_eq_getElem?_getD]; cases lots[lots.length - 1]? <;> simp
  have few := slot_pools (s := s) hp ho turns round (by
    rw [hl]; simp only [round]; split
    · exact .inr ⟨_, List.mem_of_getLast? (last ‹_›).1, by split <;> simp⟩
    · exact .inl rfl)
  rw [hl] at few
  dsimp only at few
  obtain ⟨⟨f1, f2⟩, ⟨f3, f4⟩, ⟨f5, f6⟩, f7, f8⟩ := few
  have costs : cost (noncePools p o lots).1 + cost round + cost ((List.range p.slots).map fun r => ⟨shortLines (2 * (needs p o lots r).length), r, none⟩) +
      cost ((List.range p.slots).map fun r => ⟨(needs p o lots r).length, r, none⟩) ≤ slotCost p := by
    have := cost_le (noncePools p o lots).1
    have := cost_le round
    have := cost_le ((List.range p.slots).map fun r => ⟨shortLines (2 * (needs p o lots r).length), r, none⟩)
    have := cost_le ((List.range p.slots).map fun r => ⟨(needs p o lots r).length, r, none⟩)
    unfold slotCost; omega
  have weak : ∀ {n D a b}, Open p U n D a → b ≤ a → Open p U n D b := fun h e => ⟨h.1, h.2, h.3, h.4, by have := h.5; omega⟩
  obtain ⟨pos, -, -, top⟩ := hp.known.lines_pos
  dsimp only
  rw [hl]
  refine C.bind (H.lines (k := slotCost p + k - cost (noncePools p o lots).1) (weak h (by omega)) hs fun P m => (n4 P m).2) (by omega) ?_
  rintro ⟨nonces, D₁⟩ u₁ a₁ ⟨h1, e1, c1, l1, y1⟩
  obtain ⟨y1, z1⟩ := y1 rfl
  refine gives_join (C.bind (k₁ := cost round) (p := fun (a : Option Rounding × Dealing) u' => Open p U u'.net a.2 (slotCost p + k - cost (noncePools p o lots).1 - cost round) ∧
      Extends D₁ a.2 ∧ (a.1 = none → ∀ x ∈ lots, x.kind ≠ .Low) ∧ (∀ r ∈ a.1, (r.opened = [] ∧ r.lines.count ≤ 1560 * perSlot p + 24) ∧
        ∃ x ∈ lots.getLast?, x.kind = .Low ∧ Lined p U turns a.2 x.first x.count r) ∧ ∀ i < a.2.entries.length, D₁.entries.length ≤ i → a.2.entries[i]!.late → ∃ r ∈ a.1, Under p r i)
    ?_ (by omega) ?_)
  · split
    · rename_i c
      have er' : round = if 0 < p.leaders then (stretches lots[lots.length - 1]! turns).map (fun y => ⟨y.2 * 1536, 0, some turns[y.1]!⟩)
          else [⟨lots[lots.length - 1]!.count * 1536, s, none⟩] := if_pos c
      have er := congrArg cost er'
      have m : lots[lots.length - 1]! ∈ (lotsIn p o s).1 := by rw [hl]; exact List.mem_of_getLast? (last c).1
      refine C.map (((H.rounding (k := slotCost p + k - cost (noncePools p o lots).1 - cost round) hp (by have := (lotsIn_small ho).2 _ m; omega) (lotsIn_mem m).1 ht hs
        (weak h1 (by omega))).more (by omega)).imp ?_)
      rintro ⟨r, D₂⟩ u₂ - ⟨g1, g2, g3, g4, g6, g5⟩
      rw [← er'] at g6
      exact ⟨weak g1 le_rfl, g2, nofun, fun _ e => by cases e; exact ⟨⟨g4, g6.trans (by omega)⟩, _, (last c).1, (last c).2, g3⟩,
        fun i a b c => ⟨r, rfl, g5 i a b c⟩⟩
    · rename_i c
      refine C.pure ⟨weak h1 (by omega), ⟨rfl, rfl, le_rfl, fun _ _ => rfl⟩, fun _ x m e => c ?_, nofun, fun i a b => absurd a (not_lt.2 b)⟩
      have := lots_split (hl ▸ bare : lots.map Lot.bare = (lotsIn p o s).1)
      rw [this] at m
      rcases List.mem_append.1 m with m | m
      · simp [e] at m
      · simp at m; simp [m.1, e]
  rintro ⟨rounding, D₂⟩ u₂ a₂ ⟨h2, e2, r1, r2, r3⟩
  refine C.bind (H.lines (k := k + cost ((List.range p.slots).map fun r => ⟨(needs p o lots r).length, r, none⟩)) (weak h2 (by omega)) hs
    (by simp)) (by omega) ?_
  rintro ⟨digits, D₃⟩ u₃ a₃ ⟨h3, e3, c3, l3, y3⟩
  obtain ⟨y3, z3⟩ := y3 rfl
  refine C.bind (H.lines (k := k) (weak h3 (by omega)) hs (by simp)) (by omega) ?_
  rintro ⟨masks, D₄⟩ u₄ a₄ ⟨h4, e4, c4, l4, y4⟩
  obtain ⟨y4, z4⟩ := y4 rfl
  have T := Proof.dealLasts.2.2.1
  have s1 := sized_of (h.code.1 ▸ pos) (c1.1.trans (by rw [e1.1])) c1.2.2.1 l1.spans.2.1 l1.spans.2.2
  have s3 := sized_of (h2.code.1 ▸ pos) (c3.1.trans (by rw [e3.1])) c3.2.2.1 l3.spans.2.1 l3.spans.2.2
  have s4 := sized_of (h3.code.1 ▸ pos) (c4.1.trans (by rw [e4.1])) c4.2.2.1 l4.spans.2.1 l4.spans.2.2
  have e24 := T _ _ _ e3 e4
  have e14 := T _ _ _ e2 e24
  refine need_bind ⟨s4.1, by simpa using s4.2.1, fun r hr => by simpa [hr] using s4.2.2.2.2.2 r (by simpa using hr)⟩ (C.pure
    ⟨h4, T _ _ _ e1 e14, ⟨hl ▸ bare, ⟨Proof.dealLasts.2.1 _ _ _ e14 c1, Proof.dealLasts.2.1 _ _ _ e4 c3, c4⟩, ⟨l1.spans.1, l3.spans.1, l4.spans.1⟩,
      ⟨y1.extend c1 e14, y3.extend c3 e4, y4⟩, ⟨by rw [hl], s1.1, by rw [s1.2.1, n1], ?_, s3.1, by simpa using s3.2.1⟩,
      ⟨by rw [hl]; exact spans_of (h3.code.1 ▸ pos) (c4.1.trans (by rw [e4.1])) l4.spans.2.1 l4.spans.2.2, by rw [hl]⟩,
      ⟨apart_of l1.spans.2.2, apart_of l3.spans.2.2⟩, ⟨hl ▸ r1, fun r m => ?_⟩,
      (lines_le (h.code.1 ▸ top) (c1.1.trans (by rw [e1.1])) l1.spans.2.1).trans (by omega),
      (lines_le (h2.code.1 ▸ top) (c3.1.trans (by rw [e3.1])) l3.spans.2.1).trans (by omega),
      (lines_le (h3.code.1 ▸ top) (c4.1.trans (by rw [e4.1])) l4.spans.2.1).trans (by omega), fun r m => (r2 r m).1.2⟩,
      rfl, rfl, fun r m => (r2 r m).1.1, fun i hi hi' late => ?_⟩)
  · rw [hl, ← n3, s1.2.2.2.2.1]
    exact ⟨fun ⟨_, m, _⟩ => List.ne_nil_of_mem m, fun e => by obtain ⟨P, m⟩ := List.exists_mem_of_ne_nil _ e; exact ⟨P, m, (n4 P m).1⟩⟩
  · obtain ⟨x, g1, g2, g3⟩ := (r2 r m).2
    exact ⟨x, hl ▸ g1, g2, g3.extend e24⟩
  · by_cases c1 : i < D₁.entries.length
    · rw [(e14.at c1).2.2.2.1, z1 i c1 hi'] at late; cases late
    by_cases c2 : i < D₂.entries.length
    · exact r3 i c2 (not_lt.1 c1) ((e24.at c2).2.2.2.1 ▸ late)
    by_cases c3 : i < D₃.entries.length
    · rw [(e4.at c3).2.2.2.1, z3 i c3 (not_lt.1 c2)] at late; cases late
    · rw [z4 i hi (not_lt.1 c3)] at late; cases late
/-- The slots under i that hold a lot. -/
def filled (p : Profile) (o : Order) (i : ℕ) : List ℕ := (List.range i).filter fun s => (lotsIn p o s).1 ≠ []
theorem Below.allSources (H : Below E) (hp : p.Valid) (ho : o.Formed) (hf : o.Fits p carried) (ht : ∀ a : ℕ, turns[a]! < lanes)
    (h : Open p U u.net D (p.slots * slotCost p)) (h0 : D.entries = []) :
    (loose E V).Gives (p.slots * slotCost p) u (allSources p o D turns) fun a u' => Open p U u'.net a.2 0 ∧
      a.1.map (·.1) = filled p o p.slots ∧ (∀ l ∈ a.1, Sourced p o U turns a.2 l.1 l.2 ∧ l.2.lots = (lotsIn p o l.1).1 ∧ l.2.top = [] ∧
        ∀ r ∈ l.2.rounding, r.opened = []) ∧ ∀ i < a.2.entries.length, a.2.entries[i]!.late → ∃ l ∈ a.1, ∃ r ∈ l.2.rounding, Under p r i := by
  have C := H.C (V := V)
  have := C.foldlM (k := slotCost p) (u := u) (l := List.range p.slots) (f := fun x s => do
      let (l, d) ← Program.sources p o x.2 s turns
      pure (if l.lots = [] then x.1 else x.1 ++ [(s, l)], d))
    (fun i (a : List (ℕ × Slot) × Dealing) u' => Open p U u'.net a.2 ((p.slots - i) * slotCost p) ∧
      a.1.map (·.1) = filled p o i ∧ (∀ l ∈ a.1, Sourced p o U turns a.2 l.1 l.2 ∧ l.2.lots = (lotsIn p o l.1).1 ∧ l.2.top = [] ∧
        ∀ r ∈ l.2.rounding, r.opened = []) ∧ ∀ i < a.2.entries.length, a.2.entries[i]!.late → ∃ l ∈ a.1, ∃ r ∈ l.2.rounding, Under p r i)
    (a := ([], D)) ⟨h, rfl, nofun, by simp [h0]⟩ ?_
  · simp only [List.length_range, Nat.sub_self, zero_mul] at this
    exact this
  rintro i hi ⟨all, D₁⟩ u₁ - ⟨h1, h2, h3, h4⟩
  simp only [List.length_range] at hi
  simp only [List.getElem_range]
  refine C.bind (H.sources (k := (p.slots - (i + 1)) * slotCost p) hp ho hf ht hi (by
    rwa [show p.slots - i = p.slots - (i + 1) + 1 by omega, Nat.succ_mul, add_comm] at h1)) le_rfl ?_
  rintro ⟨l, D₂⟩ u₂ - ⟨g1, g2, g3, g4, g5, g6, g7⟩
  have old : ∀ y ∈ all, Sourced p o U turns D₂ y.1 y.2 ∧ y.2.lots = (lotsIn p o y.1).1 ∧ y.2.top = [] ∧ ∀ r ∈ y.2.rounding, r.opened = [] :=
    fun y m => ⟨(h3 y m).1.extend g2, (h3 y m).2⟩
  have late : ∀ j < D₁.entries.length, D₂.entries[j]!.late → ∃ l ∈ all, ∃ r ∈ l.2.rounding, Under p r j :=
    fun j c e => h4 j c ((g2.at c).2.2.2.1 ▸ e)
  dsimp only at g4 ⊢
  refine C.pure ⟨g1, ?_⟩
  simp only [filled, List.range_succ, List.filter_append, g4] at h2 ⊢
  split
  · refine ⟨by simp [*], old, fun j c e => ?_⟩
    by_cases c' : j < D₁.entries.length
    · exact late j c' e
    · obtain ⟨r, m, -⟩ := g7 j c (not_lt.1 c') e
      obtain ⟨x, m, -⟩ := g3.rounding.2 r m
      simp [*] at m
  · refine ⟨by simp [*], fun y m => ?_, fun j c e => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · exact old y m
      · cases List.mem_singleton.1 m; exact ⟨g3, g4, g5, g6⟩
    · by_cases c' : j < D₁.entries.length
      · obtain ⟨y, m, h⟩ := late j c' e; exact ⟨y, by simp [m], h⟩
      · exact ⟨(i, l), by simp, g7 j c (not_lt.1 c') e⟩

end Refine.Yedoma
