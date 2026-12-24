import Refine.SeedEngine.Proof.Full.Fine
/-! # Levels, last masks and blinds keep Firm, and what they leave alone -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes bare told word_val need)
variable [M : Mode] {c : Program} {n m : ℕ}

theorem mapM_nil' {α β : Type} (f : α → Makes β) (c : Program) : ([] : List α).mapM (m := Makes) f c = ([], c) := rfl
theorem mapM_cons' {α β : Type} (f : α → Makes β) (x : α) (l : List α) (c : Program) :
    (x :: l).mapM (m := Makes) f c = ((f x c).1 :: (l.mapM (m := Makes) f (f x c).2).1, (l.mapM (m := Makes) f (f x c).2).2) := by
  rw [List.mapM_cons]; rfl
theorem mapM_snoc {α β : Type} (f : α → Makes β) (l : List α) (x : α) (c : Program) : (l ++ [x]).mapM (m := Makes) f c =
    ((l.mapM (m := Makes) f c).1 ++ [(f x (l.mapM (m := Makes) f c).2).1], (f x (l.mapM (m := Makes) f c).2).2) := by
  induction l generalizing c with
  | nil => rw [List.nil_append, mapM_cons']; rfl
  | cons y l ih => rw [List.cons_append, mapM_cons', ih, mapM_cons']; rfl
theorem mapM_length {α β : Type} (f : α → Makes β) (l : List α) (c : Program) : (l.mapM (m := Makes) f c).1.length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons y l ih => rw [mapM_cons', List.length_cons, ih, List.length_cons]
/-- A relation between the program before and after each step holds over the list. -/
theorem mapM_keeps {α β : Type} (f : α → Makes β) (I : ℕ → Program → Prop) (l : List α) (c : Program) (h0 : I 0 c)
    (hs : ∀ k (h : k < l.length) d, I k d → I (k + 1) (f l[k] d).2) : I l.length (l.mapM (m := Makes) f c).2 := by
  induction l using List.reverseRecOn with
  | nil => exact h0
  | append_singleton l x ih =>
    rw [mapM_snoc, List.length_append]
    have := hs l.length (by simp) _ (ih fun k h d e => by have := hs k (by simp; omega) d e; rwa [List.getElem_append_left h] at this)
    simpa using this

/-- d has the fields of c that the places of a check leave alone, and the old wires and regions. -/
structure Beside (c d : Program) : Prop where
  same : d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.lines = c.plan.lines ∧ d.plan.checks = c.plan.checks ∧
    d.«name» = c.«name» ∧ d.slot = c.slot
  nodes : c.plan.nodes.val <+: d.plan.nodes.val
  regions : c.plan.regions.val.length ≤ d.plan.regions.val.length
theorem Beside.rfl' (c : Program) : Beside c c := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.prefix_rfl, le_rfl⟩
theorem Beside.trans {c d e : Program} (a : Beside c d) (b : Beside d e) : Beside c e := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ := a
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7, b8⟩ := b
  exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩, a7.trans b7, a8.trans b8⟩
theorem Beside.node {c d : Program} (a : Beside c d) {w : ℕ} (hw : w < c.plan.nodes.val.length) : node d.plan w = node c.plan w :=
  Build.getElem!_prefix a.nodes hw
theorem listed_zero : listed (0#u32).val = [] := by simp [listed]
theorem slotsOf_zero (c : Program) (ring : Ring) : slotsOf c ring 0#u32 = [slotOf c ring] := by rw [slotsOf, listed_zero]; rfl
theorem beside_drawn (h : Firm c n) (u : Use) (y : Family) (ring : Ring) (count : Usize) (b : Bool) :
    Beside c (drawnIn u y ring count 0#u32 b c).2 := by
  have := h.small; have := h.lengths.1; have := h.regions_le
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · show _ <+: (vec _).val
    rw [Build.vec_val (by simp [slotsOf_zero]; omega)]; exact List.prefix_append ..
  · show _ ≤ (vec _).val.length
    rw [Build.vec_val (by simp only [List.length_mapIdx, slotsOf_zero]; split <;> simp <;> omega)]
    simp only [List.length_mapIdx]; split <;> simp
theorem beside_apart (h : Firm c n) (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) :
    Beside c (apart u ring count slot copy c).2 := by
  have := h.small; have := h.lengths.1; have := h.regions_le
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · show _ <+: (snoc _ _).val
    rw [Build.snoc_val _ (by show c.plan.nodes.val.length + 1 < _; omega)]; exact List.prefix_append ..
  · show _ ≤ (snoc _ _).val.length
    rw [Build.snoc_val _ (by omega)]; simp
theorem beside_told (c : Program) (s : Step) : Beside c (told s c).2 := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.prefix_rfl, le_rfl⟩
theorem room_le26 {ring : Ring} (hr : Served ring) {k : ℕ} : room ring k ≤ 26 * k := room_most hr k
theorem served_whole {R : Ring × Ring × ℕ} (hR : R ∈ rings) : Served R.2.1 := by
  simp only [rings, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl <;> simp [Served, PlainRing]

theorem beside_masked (h : Firm c n) (s : Step) (y : Family) (known : U32) : Beside c (maskedIn s y known 0#u32 c).2 := by
  have b := beside_drawn h .Mask y s.ring s.count false
  have l : (drawnIn .Mask y s.ring s.count 0#u32 false c).2.plan.nodes.val.length ≤ n + 1 := by
    have := h.small; have := h.lengths.1
    show (vec _).val.length ≤ _
    rw [Build.vec_val (by simp [slotsOf_zero]; omega)]; simp [slotsOf_zero]; omega
  unfold maskedIn
  generalize drawnIn .Mask y s.ring s.count 0#u32 false c = a at *
  refine b.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, le_rfl⟩
  have := h.small
  show _ <+: (vec (a.2.plan.nodes.val ++ _)).val
  rw [Build.vec_val (by simp [slotsOf_zero]; omega)]
  exact List.prefix_append ..
theorem Firm.level (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {ring : Ring} (hr : WireRing ring) (U : U32) {b round : ℕ} (hb : b ≤ 8)
    (hm : n + room ring 14 + 36 ≤ m) (h1 : round ≤ m) : Firm (level ring U b round c).2 m ∧ Beside c (level ring U b round c).2 := by
  have e : (word (2 * b - 2)).val = 2 * b - 2 := word_val (by omega)
  have e' : (word round).val = round := word_val (by omega)
  have r := room_mono ring (show 2 * b - 2 ≤ 14 by omega)
  have x : (Full.level ring U b round c).2 = (Full.maskedIn (bare (word round) .Kept ring (word (2 * b - 2)) U) .All 0#u32 0#u32 c).2 := rfl
  rw [x]
  refine ⟨h.maskedIn hs .All 0#u32 0#u32 hr ?_ ⟨e'.symm ▸ h1, by simp [bare], nofun⟩, beside_masked h ..⟩
  show n + ((listed (0#u32).val).length + 1) * (room ring (word (2 * b - 2)).val + 2) + (word (2 * b - 2)).val + 2 ≤ m
  rw [listed_zero, e]; simp; omega
theorem Firm.levelsIn (h : Firm c n) {ring : Ring} (hr : WireRing ring) (U : U32) {l : List ℕ} {weighed a : ℕ} (ha : room ring 14 + 36 ≤ a)
    (hb : ∀ b ∈ l, b ≤ 8) (hs : n + a * l.length < 2 ^ 32 - 2 ^ 22) (h1 : weighed + l.length ≤ n) :
    Firm (levels ring U l weighed c).2 (n + a * l.length) ∧ Beside c (levels ring U l weighed c).2 := by
  have := mapM_keeps (fun b : ℕ × ℕ => Full.level ring U b.1 (weighed + 1 + b.2)) (fun k d => Firm d (n + a * k) ∧ Beside c d) l.zipIdx c
    ⟨h, .rfl' c⟩ fun k hk d e => by
      rw [List.length_zipIdx] at hk
      have := Nat.mul_le_mul_left a (show k + 1 ≤ l.length from hk)
      have := e.1.level (m := n + a * (k + 1)) (by omega) hr U (b := l[k]) (round := weighed + 1 + k) (hb _ (List.getElem_mem hk))
        (by rw [Nat.mul_succ]; omega) (by omega)
      simp only [List.getElem_zipIdx, Nat.zero_add]
      exact ⟨this.1, e.2.trans this.2⟩
  rwa [List.length_zipIdx] at this
theorem Firm.levels (h : Firm c n) {ring : Ring} (hr : Served ring) (U : U32) {l : List ℕ} {weighed : ℕ}
    (hb : ∀ b ∈ l, b ≤ 8) (hs : n + 400 * l.length < 2 ^ 32 - 2 ^ 22) (h1 : weighed + l.length ≤ n) :
    Firm (levels ring U l weighed c).2 (n + 400 * l.length) ∧ Beside c (levels ring U l weighed c).2 :=
  h.levelsIn hr U (by have := room_le26 hr (k := 14); omega) hb hs h1
theorem Firm.lastMask (h : Firm c n) (hs : n + 40 < 2 ^ 32 - 2 ^ 22) {ring : Ring} (hr : Served ring) (U : U32) (l : List ℕ) {round : ℕ}
    (h1 : round ≤ n) : Firm (lastMask ring U l round c).2 (n + 40) ∧ Beside c (lastMask ring U l round c).2 := by
  unfold Full.lastMask; split
  · exact ⟨h.mono (by omega) hs, .rfl' c⟩
  have r := room_le26 hr (k := 1)
  have k := h.drawnIn (m := n + 30) (by omega) .Mask .All (ring := ring) hr (count := 1#usize) 0#u32 false (by rw [listed_zero]; simp; omega) (by simp)
  exact ⟨k.told hs (by simp [bare]) ⟨by simp only [bare]; rw [word_val (by omega)]; omega, by simp [bare], nofun, rfl⟩,
    (beside_drawn h ..).trans (beside_told ..)⟩
/-- Copies of blinds in some of the slots 1 to k. -/
theorem Firm.copies (h : Firm c n) {ring : Ring} (hr : Served ring) {count first : Usize} (a : Wire) (p : ℕ → Prop) {k : ℕ} (hk : k ≤ 31)
    (hc : count.val ≤ 62) (hf : first.val < c.plan.regions.val.length) (hs : n + 1700 * k < 2 ^ 32 - 2 ^ 22) :
    let b := (List.range' 1 k).mapM (m := Makes) (fun s => if p s then Full.apart .Blind ring count (word s) (some first) else pure a) c
    Firm b.2 (n + 1700 * k) ∧ Beside c b.2 := by
  have := mapM_keeps (fun s => if p s then Full.apart .Blind ring count (word s) (some first) else pure a)
    (fun i d => Firm d (n + 1700 * i) ∧ Beside c d) (List.range' 1 k) c ⟨h, .rfl' c⟩ fun i hi d e => by
      rw [List.length_range'] at hi
      have r := room_le26 hr (k := count.val)
      simp only [List.getElem_range']
      split
      · refine ⟨e.1.apart (by omega) .Blind (ring := ring) hr (by omega) (by omega) (by rw [word_val (by omega)]; omega) ?_, e.2.trans (beside_apart e.1 ..)⟩
        rintro _ ⟨⟩; exact hf.trans_le e.2.regions
      · exact ⟨e.1.mono (by omega) (by omega), e.2⟩
  rwa [List.length_range'] at this

end Refine.SeedEngine.Batch.Full
