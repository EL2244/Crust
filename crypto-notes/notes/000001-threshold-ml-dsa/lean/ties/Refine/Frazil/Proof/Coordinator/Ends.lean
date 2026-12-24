import Refine.Frazil.Proof.Coordinator.Fields
/-! # Spending, and the end of a list -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]


omit X in
theorem entry_len (kind : ℕ) (x : Ident) (rest : Bytes) : (entry kind x rest).length ≤ 11 + rest.length := by
  simp only [entry, nameBytes, List.length_append, le_length, List.length_take]; omega
omit X in
theorem room_of {n : ℕ} {b : Board} (h1 : ∀ x ∈ [b.counts.lists, b.counts.masked, b.counts.bodies, b.counts.tested, b.counts.passed] ++ b.counts.spent, x < 2 ^ 63 + n)
    (h2 : ∀ l ∈ [b.attempts, b.kits, b.coins], l.length < n) (h3 : b.batches.length < n) (h4 : ∀ o ∈ b.owed, o.length < n) : Room n b :=
  ⟨h1, h2, h3, h4⟩
/-- The board after a spend is counted, with new batches. -/
def counted (b : Board) (kind : ℕ) (batches : List Stored) : Board :=
  { b with counts := { b.counts with spent := b.counts.spent.modify kind (· + 1) }, batches }
omit X in
theorem spend_eq (b : Board) (kind : ℕ) (x : Ident) : b.spend kind x = match b.batches[b.batches.findIdx (·.digest = x.1)]? with
    | none => b
    | some s => if s.left = 1 then (counted b kind (b.batches.eraseIdx (b.batches.findIdx (·.digest = x.1)))).oweAll (entry 4 x [3])
      else counted b kind (b.batches.set (b.batches.findIdx (·.digest = x.1))
        ⟨s.digest, if kind = 0 then s.attempts.set x.2 none else s.attempts, s.left - 1⟩) := by
  unfold Board.spend
  dsimp only
  cases b.batches[b.batches.findIdx (·.digest = x.1)]? <;> rfl
omit X in
theorem room_oweAll {n b} (h : Room n b) (e : Bytes) : Room (n + e.length) (b.oweAll e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine room_of (fun x hx => by have := h1 x hx; omega) (fun x hx => Nat.lt_add_right _ (h2 x hx)) (Nat.lt_add_right _ (by simpa [Board.oweAll] using h3)) ?_
  intro o ho
  simp only [Board.oweAll, List.mem_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  have := h4 o' ho'; simp; omega
omit X in
theorem spent_modify {n : ℕ} {b : Board} (h1 : ∀ x ∈ [b.counts.lists, b.counts.masked, b.counts.bodies, b.counts.tested, b.counts.passed] ++
    b.counts.spent, x < n) (kind : ℕ) : ∀ y ∈ [b.counts.lists, b.counts.masked, b.counts.bodies, b.counts.tested, b.counts.passed] ++
      b.counts.spent.modify kind (· + 1), y < n + 1 := by
  intro y hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with hy | hy
  · have := h1 y (by simp only [List.mem_append, List.mem_cons]; tauto); omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_modify]
    have := h1 (b.counts.spent[i]'(by simpa using hi)) (by simp [List.getElem_mem])
    split_ifs <;> omega
omit X in
theorem room_counted {n b} (h : Room n b) (kind : ℕ) {l : List Stored} (hl : l.length ≤ b.batches.length) : Room (n + 1) (counted b kind l) :=
  room_of (spent_modify h.1 kind) (fun y hy => Nat.lt_add_right _ (h.2.1 y hy)) (by simp only [counted]; have := h.2.2.1; omega)
    (fun y hy => Nat.lt_add_right _ (h.2.2.2 y hy))
omit X in
theorem room_spend {n b} (h : Room n b) (kind : ℕ) (x : Ident) : Room (n + 13) (b.spend kind x) := by
  rw [spend_eq]
  split
  · exact h.mono (by omega)
  · have l := entry_len 4 x [3]
    simp only [List.length_cons, List.length_nil] at l
    split_ifs <;> first
      | exact (room_oweAll (room_counted h kind (List.length_eraseIdx_le _ _)) _).mono (by omega)
      | exact (room_counted h kind (by simp)).mono (by omega)
omit X in
theorem spend_keeps (b : Board) (kind : ℕ) (x : Ident) : (b.spend kind x).task = b.task ∧ (b.spend kind x).run = b.run ∧
    (b.spend kind x).attempts = b.attempts ∧ (b.spend kind x).kits = b.kits ∧ (b.spend kind x).coins = b.coins ∧
    (b.spend kind x).owed.length = b.owed.length := by
  rw [spend_eq]; split <;> [simp; (split_ifs <;> simp [Board.oweAll, counted])]
omit X in
theorem room_foldl {α : Type} (step : Board → α → Board) (d : ℕ) (hs : ∀ m b x, Room m b → Room (m + d) (step b x)) :
    ∀ (l : List α) (m : ℕ) (b : Board), Room m b → Room (m + d * l.length) (l.foldl step b)
  | [], m, b, h => by simpa using h
  | x :: l, m, b, h => by
    have := room_foldl step d hs l _ _ (hs m b x h)
    simp only [List.foldl_cons, List.length_cons]
    exact this.mono (by ring_nf; omega)
omit X in
theorem room_free {n : ℕ} {b : Board} (h : Room n b) (A K : List Ident) (hA : A.length ≤ 16) (hK : K.length ≤ 16) :
    Room (n + 16) { b with attempts := A ++ b.attempts, kits := K ++ b.kits } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine room_of (fun x hx => by have := h1 x hx; omega) ?_ (Nat.lt_add_right _ h3) (fun x hx => Nat.lt_add_right _ (h4 x hx))
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · have := h2 b.attempts (by simp); simp; omega
  · have := h2 b.kits (by simp); simp; omega
  · have := h2 b.coins (by simp); simp; omega
omit X in
theorem room_ends {n b} (g : Group) (h : Room n b) (f : Live) (k : ℕ) (hf : f.positions.length ≤ 16) :
    Room (n + 16 + 26 * 16 + 13) (b.ends g f k) := by
  unfold Board.ends
  dsimp only
  have r0 := room_free h ((f.positions.drop k).map Prod.fst)
    (if Three g.profile then (f.positions.drop (max k (f.named + f.asked))).map Prod.snd else [])
    (by simp; omega) (by split_ifs <;> simp; omega)
  have r1 := room_foldl (fun b (x : (Ident × Ident) × ℕ) =>
      if Three g.profile ∧ x.2 < max k (f.named + f.asked) then (if x.2 < k then b.spend 0 x.1.1 else b).spend 1 x.1.2
      else if x.2 < k then b.spend 0 x.1.1 else b) 26 (fun m b x hb => by
        have a1 : Room (m + 13) (if x.2 < k then b.spend 0 x.1.1 else b) := by
          by_cases c1 : x.2 < k
          · rw [if_pos c1]; exact room_spend hb _ _
          · rw [if_neg c1]; exact Room.mono hb (by omega : m ≤ m + 13)
        by_cases c2 : Three g.profile ∧ x.2 < max k (f.named + f.asked)
        · rw [if_pos c2]; exact Room.mono (room_spend a1 _ _) (by omega : m + 13 + 13 ≤ m + 26)
        · rw [if_neg c2]; exact Room.mono a1 (by omega : m + 13 ≤ m + 26)) f.positions.zipIdx.reverse _ _ r0
  have r2 := room_spend r1 2 f.coin
  simp only [List.length_reverse, List.length_zipIdx] at r2
  exact Room.mono r2 (by omega)
omit X in
theorem room_oweSigners {n : ℕ} {b : Board} (h : Room n b) (e : ℕ → Bytes) (L : ℕ) (he : ∀ i, (e i).length ≤ L) :
    Room (n + 32 * L) (b.oweSigners e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine room_of (fun x hx => by have := h1 x hx; omega) (fun x hx => Nat.lt_add_right _ (h2 x hx)) (Nat.lt_add_right _ h3) ?_
  simp only [Board.oweSigners]
  have key : ∀ (l : List (ℕ × ℕ)) (o : List Bytes) (m : ℕ), (∀ y ∈ o, y.length < m) → ∀ y ∈ l.foldl (fun o x => o.modify x.1 (· ++ e x.2)) o,
      y.length < m + L * l.length := by
    intro l
    induction l with
    | nil => intro o m hm y hy; simpa using hm y hy
    | cons x l ih =>
      intro o m hm y hy
      simp only [List.foldl_cons, List.length_cons] at hy ⊢
      have := ih _ (m + L) (fun z hz => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        rw [List.getElem_modify]
        have := hm (o[i]'(by simpa using hi)) (List.getElem_mem _)
        split_ifs <;> simp <;> have := he x.2 <;> omega) y hy
      ring_nf at this ⊢; omega
  intro y hy
  have := key _ _ n h4 y hy
  have hl : (b.task.elim [] (rising ·.1)).zipIdx.length ≤ 32 := by
    simp only [List.length_zipIdx]
    rcases ht : b.task with _ | t
    · simp [Option.elim]
    · simpa [Option.elim] using rising_le t.1
  have : L * (b.task.elim [] (rising ·.1)).zipIdx.length ≤ 32 * L := by nlinarith
  omega
omit X in
theorem room_show {n b} (g : Group) (h : Room n b) {f : Live} (hf : f.positions.length ≤ 16) {keys : List Bytes} (hk : ∀ k ∈ keys, k.length ≤ 64) :
    Room (n + 3000) (b.show g f keys) := by
  unfold Board.show
  have := room_ends g (room_oweSigners h (fun i => entry 2 f.coin (le 1 (f.opened - 1) ++ keys[i]!)) 76 (fun i => by
    have := entry_len 2 f.coin (le 1 (f.opened - 1) ++ keys[i]!)
    have : keys[i]!.length ≤ 64 := by
      by_cases hi : i < keys.length
      · rw [getElem!_pos keys i hi]; exact hk _ (List.getElem_mem _)
      · rw [getElem!_neg keys i hi]; exact Nat.zero_le _
    simp at *; omega)) f f.opened hf
  exact this.mono (by omega)
omit X in
theorem room_close {n b} (g : Group) (h : Room n b) {f : Live} (hf : f.positions.length ≤ 16) (hk : ∀ k ∈ f.due, k.length ≤ 64) :
    Room (n + 3000) (b.close g f) := by
  unfold Board.close
  split
  swap
  · exact room_show g h hf hk
  have := room_ends g (room_oweSigners h (fun _ => entry 3 f.coin []) 11 (fun _ => by simpa using entry_len 3 f.coin [])) f
    f.positions.length hf
  exact this.mono (by omega)
omit X in
theorem stored_at {c b} (h : At c b) {i : ℕ} (hi : i < c.batches.val.length) :
    ∃ hb : i < b.batches.length, IsStored c.batches.val[i] (b.batches[i]'hb) :=
  ⟨h.batches.length_eq ▸ hi, h.batches.get hi _⟩
/-- What a batch needs in the board. -/
def StoredFits (p : Profile) (s : Stored) : Prop := 0 < s.left ∧ ∀ y, some y ∈ s.attempts →
  if Three p then y.tables = none else ∃ L ∈ y.tables, FitTables p L
omit X in
theorem at_counted {c b} (h : At c b) (kind : Usize) (a : Array U64 3#usize) (ha : nats a.val = b.counts.spent.modify kind.val (· + 1))
    (v : alloc.vec.Vec coordinator.Stored) (l : List Stored) (hv : List.Forall₂ IsStored v.val l) (hf : ∀ s ∈ l, StoredFits c.group.profile s) :
    At { c with counts := { c.counts with spent := a }, batches := v } (counted b kind.val l) := by
  obtain ⟨fx, ⟨p1, p2, p3, p4, p5, p6, p7⟩, fm, -, pr, fit⟩ := h
  refine ⟨fx, ⟨p1, ?_, p3, p4, p5, p6, p7⟩, fm, hv, pr, { fit with batches := hf }⟩
  simp only [counted, p2, tally, ha]
omit X in
theorem forall2_set {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (i : ℕ) {a b}, R a b →
    List.Forall₂ R (l₁.set i a) (l₂.set i b)
  | [], [], .nil, _, _, _, _ => .nil
  | _ :: _, _ :: _, .cons r t, 0, _, _, hab => .cons hab t
  | _ :: _, _ :: _, .cons r t, i + 1, _, _, hab => .cons r (forall2_set t i hab)
omit X in
theorem forall2_eraseIdx {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ i : ℕ,
    List.Forall₂ R (l₁.eraseIdx i) (l₂.eraseIdx i)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons _ t, 0 => t
  | _ :: _, _ :: _, .cons r t, i + 1 => .cons r (forall2_eraseIdx t i)
omit X in
theorem fits_set {p : Profile} {l : List Stored} (h : ∀ s ∈ l, StoredFits p s) (i : ℕ) {y : Stored} (hy : StoredFits p y) :
    ∀ s ∈ l.set i y, StoredFits p s := fun s hs => by
  rcases List.mem_or_eq_of_mem_set hs with hs | rfl
  · exact h s hs
  · exact hy
omit X in
theorem fits_erase {p : Profile} {l : List Stored} (h : ∀ s ∈ l, StoredFits p s) (i : ℕ) : ∀ s ∈ l.eraseIdx i, StoredFits p s :=
  fun s hs => h s (List.mem_of_mem_eraseIdx hs)
/-- The batch after a spend of an item of this kind. -/
def spentIn (s : Stored) (kind index : ℕ) : Stored := ⟨s.digest, if kind = 0 then s.attempts.set index none else s.attempts, s.left - 1⟩
omit X in
theorem stored_spent {s : coordinator.Stored} {y : Stored} (h : IsStored s y) (kind : ℕ) (index : Usize) (o : Usize) (ho : o.val = y.left - 1) :
    IsStored ⟨s.digest, if kind = 0 ∧ index.val < s.attempts.val.length then s.attempts.set index none else s.attempts, o⟩
      (spentIn y kind index.val) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ho⟩
  simp only [spentIn]
  by_cases hk : kind = 0
  · by_cases hi : index.val < s.attempts.val.length
    · rw [if_pos ⟨hk, hi⟩, if_pos hk, alloc.vec.Vec.set_val_eq]; exact forall2_set h2 _ (by simp [Option.Rel])
    · rw [if_neg (by tauto), if_pos hk, List.set_eq_of_length_le (by have := h2.length_eq; omega)]; exact h2
  · rw [if_neg (by tauto), if_neg hk]; exact h2
omit X in
theorem fits_spent {p : Profile} {y : Stored} (h : StoredFits p y) (hl : y.left ≠ 1) (kind index : ℕ) : StoredFits p (spentIn y kind index) := by
  refine ⟨by simp only [spentIn]; have := h.1; omega, fun z hz => h.2 z ?_⟩
  simp only [spentIn] at hz
  split_ifs at hz
  · rcases List.mem_or_eq_of_mem_set hz with hz | hz
    · exact hz
    · cases hz
  · exact hz
omit X in
theorem at_spent {c b} (h : At c b) (kind : Usize) (x : view.Name) (idx : Usize) (hlt' : idx.val < b.batches.length)
    (hc : idx.val < c.batches.val.length) (a : Array U64 3#usize) (ha : nats a.val = b.counts.spent.modify kind.val (· + 1))
    (v : alloc.vec.Vec coordinator.Stored) (s' : coordinator.Stored) (hv : v.val = c.batches.val.set idx.val s')
    (hs : IsStored s' (spentIn b.batches[idx.val] kind.val (ident x).2)) (hl : b.batches[idx.val].left ≠ 1) :
    Moved c { c with counts := { c.counts with spent := a }, batches := v }
      (counted b kind.val (b.batches.set idx.val (spentIn b.batches[idx.val] kind.val (ident x).2))) := by
  have hf : ∀ y ∈ b.batches, StoredFits c.group.profile y := h.fit.batches
  refine ⟨at_counted h kind a ha v _ (hv ▸ forall2_set h.batches _ hs) (fits_set hf _ (fits_spent (hf _ (List.getElem_mem hlt')) hl _ _)),
    rfl, rfl, rfl, rfl, rfl⟩
theorem spend_drop (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n < 2 ^ 50) (kind : Usize) (x : view.Name) (idx : Usize)
    (hc : idx.val < c.batches.val.length)
    (a : Array U64 3#usize) (ha : nats a.val = b.counts.spent.modify kind.val (· + 1))
    (v : alloc.vec.Vec coordinator.Stored) (s' : coordinator.Stored) (hv : v.val = c.batches.val.set idx.val s') :
    (do let (_, v1) ← alloc.vec.Vec.remove Global v idx
        { c with counts := { c.counts with spent := a }, batches := v1 }.owe_drop x) ⦃ c' =>
      Moved c c' ((counted b kind.val (b.batches.eraseIdx idx.val)).oweAll (entry 4 (ident x) [3])) ⦄ := by
  have hf : ∀ y ∈ b.batches, StoredFits c.group.profile y := h.fit.batches
  have hvl : idx.val < v.val.length := by rw [hv, List.length_set]; exact hc
  have er : alloc.vec.Vec.remove Global v idx = ok (v.val[idx.val], .from (c.batches.val.eraseIdx idx.val)
      ((List.length_eraseIdx_le _ _).trans c.batches.property)) := by
    unfold alloc.vec.Vec.remove
    rw [List.getElem?_eq_getElem hvl]
    simp only [ok.injEq, Prod.mk.injEq, true_and]
    congr 1; rw [hv, List.eraseIdx_set_eq]
  rw [er]
  simp only [bind_tc_ok]
  have hv2 : (alloc.vec.Vec.from (c.batches.val.eraseIdx idx.val) ((List.length_eraseIdx_le _ _).trans c.batches.property)).val =
      c.batches.val.eraseIdx idx.val := by simp [alloc.vec.Vec.from]
  have hm := at_counted h kind a ha (.from (c.batches.val.eraseIdx idx.val) ((List.length_eraseIdx_le _ _).trans c.batches.property)) _
    (hv2 ▸ forall2_eraseIdx h.batches idx.val) (fits_erase hf _)
  have hr : Room (n + 1) (counted b kind.val (b.batches.eraseIdx idx.val)) := room_counted hn _ (List.length_eraseIdx_le _ _)
  exact spec_mono (owe_drop_spec W hm hr (by omega) x) fun c' hc' => ⟨hc'.1, hc'.2⟩
theorem spend_tail (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n < 2 ^ 50) (kind : Usize) (x : view.Name) (idx : Usize)
    (hlt' : idx.val < b.batches.length) (hc : idx.val < c.batches.val.length)
    (a : Array U64 3#usize) (ha : nats a.val = b.counts.spent.modify kind.val (· + 1))
    (v : alloc.vec.Vec coordinator.Stored) (s' : coordinator.Stored) (hv : v.val = c.batches.val.set idx.val s')
    (hs : IsStored s' (spentIn b.batches[idx.val] kind.val (ident x).2)) (hl : 0 < b.batches[idx.val].left) :
    (do let s1 ← alloc.vec.Vec.index_usize v idx
        if s1.open = 0#usize then do
          let (_, v1) ← alloc.vec.Vec.remove Global v idx
          { c with counts := { c.counts with spent := a }, batches := v1 }.owe_drop x
        else ok { c with counts := { c.counts with spent := a }, batches := v }) ⦃ c' =>
      Moved c c' (if b.batches[idx.val].left = 1 then (counted b kind.val (b.batches.eraseIdx idx.val)).oweAll (entry 4 (ident x) [3])
        else counted b kind.val (b.batches.set idx.val (spentIn b.batches[idx.val] kind.val (ident x).2))) ⦄ := by
  have hvl : idx.val < v.val.length := by rw [hv, List.length_set]; exact hc
  have e1 : alloc.vec.Vec.index_usize v idx = ok s' := by
    unfold alloc.vec.Vec.index_usize
    simp [hv, hc]
  rw [e1]
  simp only [bind_tc_ok]
  have ho : s'.open.val = b.batches[idx.val].left - 1 := hs.2.2
  by_cases hz : b.batches[idx.val].left = 1
  · rw [if_pos (by scalar_tac), if_pos hz]
    exact spend_drop W h hn e kind x idx hc a ha v s' hv
  · rw [if_neg (by scalar_tac), if_neg hz, spec_ok]
    exact at_spent h kind x idx hlt' hc a ha v s' hv hs hz
theorem spend_spec (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n < 2 ^ 50) (kind : Usize) (hk : kind.val < 3) (x : view.Name) :
    Coordinator.spend c kind x ⦃ c' => Moved c c' (b.spend kind.val (ident x)) ⦄ := by
  unfold Coordinator.spend
  step with find_spec h x.batch as ⟨idx, hidx⟩
  have hlen := h.batches.length_eq
  split
  · rename_i hlt
    obtain ⟨hlt', hst⟩ := stored_at h hlt
    have hfit := (h.fit.batches _ (List.getElem_mem hlt'))
    have hopen : 0 < (c.batches.val[idx.val]).open.val := hst.2.2 ▸ hfit.1
    have hidx' : idx.val = b.batches.findIdx (·.digest = (ident x).1) := hidx
    have hsome : b.batches[b.batches.findIdx (·.digest = (ident x).1)]? = some b.batches[idx.val] := by
      rw [← hidx', List.getElem?_eq_getElem hlt']
    have hspent : ((c.counts.spent.val)[kind.val]'(by simp [hk])).val < 2 ^ 63 + n := by
      have e1 := congrArg Tally.spent h.plain.2.1
      simp only [tally] at e1
      have := hn.1 (b.counts.spent[kind.val]'(by rw [e1]; simp [hk])) (by simp [List.getElem_mem])
      simpa [e1, nats] using this
    have hsval : (c.batches.val[idx.val]).open.val = b.batches[idx.val].left := hst.2.2
    have hsp : b.counts.spent = nats c.counts.spent.val := by have e1 := congrArg Tally.spent h.plain.2.1; simpa [tally] using e1
    have ha : ∀ i2 : U64, i2.val = (c.counts.spent.val[kind.val]'(by simp [hk])).val + 1 →
        nats (c.counts.spent.set kind i2).val = b.counts.spent.modify kind.val (· + 1) := by
      intro i2 hi2
      rw [hsp, Std.Array.set_val_eq]
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [nats, List.getElem_map, List.getElem_set, List.getElem_modify]
      split_ifs <;> simp_all
    rw [spend_eq, hsome, ← hidx']
    dsimp only
    step as ⟨i1, hi1⟩
    have := hi1 ▸ hspent
    step as ⟨i2, hi2⟩
    step as ⟨u0, back, hu0, hback⟩
    step as ⟨s0, back1, hs0, hback1⟩
    step as ⟨i3, hi3, hi3'⟩
    subst hback hback1 hs0
    have hS := stored_spent hst kind.val x.index i3 (by rw [hi3]; omega)
    apply spec_bind (Pₘ := fun v : alloc.vec.Vec coordinator.Stored => v.val = c.batches.val.set idx.val
      ⟨(c.batches.val[idx.val]).digest, if kind.val = 0 ∧ x.index.val < (c.batches.val[idx.val]).attempts.val.length
        then (c.batches.val[idx.val]).attempts.set x.index none else (c.batches.val[idx.val]).attempts, i3⟩)
    · split
      · rename_i hk0
        have hk0' : kind.val = 0 := by rw [hk0]; rfl
        step as ⟨s1, hs1⟩
        have hs1' : s1 = ⟨(c.batches.val[idx.val]).digest, (c.batches.val[idx.val]).attempts, i3⟩ := by
          rw [hs1]; simp only [alloc.vec.Vec.set_val_eq, List.getElem_set_self]; try exact rfl
        subst hs1'
        split
        · rename_i hin
          step as ⟨s2, back2, hs2, hback2⟩
          have hin' : x.index.val < (c.batches.val[idx.val]).attempts.val.length := hin
          step as ⟨u3, back3, hu3, hback3⟩
          have hs2' := hs2.trans hs1.symm
          subst hs2' hback2 hback3
          simp only [if_pos (And.intro hk0' hin'), alloc.vec.Vec.set_val_eq, List.set_set]
        · rename_i hin
          have hin' : ¬ x.index.val < (c.batches.val[idx.val]).attempts.val.length := hin
          rw [spec_ok, alloc.vec.Vec.set_val_eq, if_neg (fun k => hin' k.2)]
          try exact rfl
      · rename_i hk0
        have hk0' : kind.val ≠ 0 := fun e => hk0 (by scalar_tac)
        rw [spec_ok, alloc.vec.Vec.set_val_eq, if_neg (fun k => hk0' k.1)]
        try exact rfl
    · intro v hv
      exact spend_tail W h hn e kind x idx hlt' hlt (c.counts.spent.set kind i2) (ha i2 (by rw [hi2, hi1])) v _ hv hS hfit.1
  · rename_i hge
    have : b.batches[b.batches.findIdx (·.digest = (ident x).1)]? = none := by
      have hidx' : idx.val = b.batches.findIdx (·.digest = (ident x).1) := hidx
      rw [List.getElem?_eq_none_iff, ← hidx', ← hlen]; scalar_tac
    rw [spend_eq, this, spec_ok]
    exact Moved.refl h
omit X in
theorem rising_bound {S n : ℕ} (hS : S < 2 ^ n) : ∀ j ∈ rising S, j < n := fun _ hj => rising_lt hS hj
omit X in
theorem mem_rising_iff {S j : ℕ} (hS : S < 2 ^ 32) : j ∈ rising S ↔ S.testBit j := by
  rw [mem_rising]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra c
    have := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right two_pos (by omega : 32 ≤ j)))
    rw [this] at h; exact absurd h (by simp)
omit X in
theorem not_mem_take {l : List ℕ} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) : l[i] ∉ l.take i := by
  intro hm
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at e
  have := (List.Nodup.getElem_inj_iff hl).1 e
  simp at hk; omega
omit X in
theorem moved_owed {c b} (h : At c b) (o : alloc.vec.Vec (alloc.vec.Vec U8)) (l : List Bytes) (ho : owned o.val = l)
    (hl : l.length = b.owed.length) : Moved c { c with owed := o } { b with owed := l } := by
  obtain ⟨fx, ⟨p1, p2, p3, p4, p5, p6, p7⟩, fm, pb, pr, fit⟩ := h
  exact ⟨⟨fx, ⟨p1, p2, p3, ho.symm, p5, p6, p7⟩, fm, pb, pr, { fit with owed := hl.trans fit.owed }⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem umax (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]
omit X in
/-- All signers have been paid. -/
theorem Paid.signers {c b c'} {S : U32} (h : At c b) (k : Paid c b (rising S.val) c') :
    Moved c c' { b with owed := afterPaying c.group.profile S.val b.owed } :=
  k.moved h (by simp only [afterPaying, mem_rising_iff (S := S.val) (by have := S.hBounds; simpa using this)])
omit X in
theorem paid_le (p : Profile) (o : Bytes) : (paid p o).length ≤ o.length := List.length_take_le' ..
theorem send_spec (W : Words64) {c b n} (h : At c b) (hn : Room n b) (e : n ≤ 2 ^ 50) (S : U32) (hS : S.val < 2 ^ c.group.profile.n.val)
    (x : Slice U8) (hx : x.val.length ≤ 2 ^ 50) : Coordinator.send c S x ⦃ r c' => owned r.val = (b.send c.group S.val (bytes x.val)).1 ∧
      Moved c c' (b.send c.group S.val (bytes x.val)).2 ⦄ := by
  unfold Coordinator.send Coordinator.send_loop
  step with members_spec S as ⟨all, hall⟩
  have hlt : ∀ j ∈ nats all.val, j < b.owed.length := by rw [hall, h.fit.owed]; exact rising_bound hS
  have hnd : (nats all.val).Nodup := by rw [hall]; exact rising_nodup _
  refine index_loop _ (fun i (st : Coordinator × alloc.vec.Vec (alloc.vec.Vec U8)) => Paid c b ((nats all.val).take i) st.1 ∧
      owned st.2.val = ((nats all.val).take i).map (paid c.group.profile b.owed[·]! ++ bytes x.val)) _ _ _ _ (by simp)
    ⟨Paid.start h, by simp [owned]⟩ ?_ ?_
  · rintro i it it' ⟨c', out⟩ hi en ⟨h1, h3⟩
    simp only at h1 h3
    unfold Coordinator.send_loop.body
    simp only [en, bind_tc_ok]
    have hi' : i.val < all.val.length := by scalar_tac
    have hi2 : i.val < (nats all.val).length := by simp [nats]; exact hi'
    step as ⟨j, hj'⟩
    have hjv : j.val = (nats all.val)[i.val] := by rw [hj']; simp [nats]
    have hjb : j.val < b.owed.length := hjv ▸ hlt _ (List.getElem_mem _)
    refine spec_bind (pay_next h1 j hjb (hjv ▸ not_mem_take hnd _)) ?_
    rintro ⟨v, c''⟩ ⟨hv, k⟩
    simp only [uncurry_apply_pair]
    have hvlen : v.val.length < n := by
      have := hn.2.2.2 _ (List.getElem_mem hjb)
      have l1 := paid_le c.group.profile b.owed[j.val]!
      rw [← hv, getElem!_pos b.owed j.val hjb] at l1
      simp [bytes] at l1; omega
    have hol : out.val.length ≤ i.val := by have := congrArg List.length h3; simp [owned] at this; omega
    have hlen : v.val.length + x.val.length ≤ Usize.max := by rw [umax W]; omega
    step as ⟨nx, hnx⟩
    step as ⟨out1, hout1⟩
    refine ⟨_, rfl, by rwa [List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some, ← hjv], ?_⟩
    simp only [hout1, owned, List.map_append, List.map_cons, List.map_nil]
    rw [show out.val.map (fun s => bytes s.val) = _ from h3, List.take_add_one, List.getElem?_eq_getElem hi2]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hnx]
    rw [show bytes (v.val ++ x.val) = bytes v.val ++ bytes x.val from List.map_append .., hv, hjv]
  · rintro it it' ⟨c', out⟩ e ⟨h1, h3⟩
    simp only at h1 h3
    unfold Coordinator.send_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp [nats]), hall] at h1 h3
    exact ⟨_, rfl, h3, h1.signers h⟩

end Refine.Frazil.Desk.Proof
