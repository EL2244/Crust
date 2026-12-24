import Refine.SeedEngineFirm.Statement.Vectors
import Refine.SeedEngine.Proof.Plan.Calls
/-! # The shape of the vectors of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Batch.Check (upto)
variable {P : Plan} {r : ℕ} {l : Load}

/-- The rules on sizes that the vectors of a round need. -/
structure Spaced (P : Plan) : Prop where
  terms : Valid P.terms ∧ 0 < span P
  sizes : P.steps.val.length < cap ∧ (P.steps.val.map (·.count.val)).sum < cap
  steps : ∀ s ∈ P.steps.val, RingOk s.ring ∧ (∀ k ∈ s.packed, k.val < P.terms.slots.val) ∧ ∀ k, s.kind ≠ .Cut k
  rounds : ∀ r, 1 ≤ r → r ≤ rounds P → (places P r).Nodup ∧ ∀ p ∈ places P r, p < P.steps.val.length
theorem spaced (h : Laid P) : Spaced P := by
  refine ⟨⟨h.terms, h.span.1⟩, ⟨h.lengths.2.1, h.lengths.2.2.2.2.2.2⟩, fun s hs => ?_, fun r h1 h2 =>
    ⟨(h.toFramed.places_sorted h1 h2).imp Nat.ne_of_lt, fun p hp => ((h.toFramed.mem_places h1 h2).1 hp).1⟩⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  refine ⟨step_eq hp ▸ (h.toFramed.sized hp).ring, fun k e => (h.toFramed.packed hp (step_eq hp ▸ e)).2.1, h.span.2 _ hs⟩
/-- The lanes of the places in slot a among these. -/
def lanesOf (P : Plan) (s : List (ℕ × ℕ × ℕ)) (a : ℕ) : ℕ := ((s.filter (·.2.1 = a)).map fun e => (step P e.1).count.val).sum
/-- A bundle with the places s, whose fullest slot has most lanes. -/
structure IsBundle (P : Plan) (l : Load) (s : List (ℕ × ℕ × ℕ)) (most : ℕ) : Prop where
  carry : l.carry = .packed s
  ring : LaneRing l.ring ∨ ∃ n, l.ring = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41
  senders : l.senders = preparers P
  slots : l.slots.1 + l.slots.2 ≤ P.terms.slots.val
  full : 0 < most ∧ most < cap
  count : l.count = wordCount (deg P) l.ring most
  bytes : l.bytes = ringBytes l.ring (if l.ring = .Bit ∨ ∃ n, l.ring = .Z n then deg P * l.count else most)
  length : s.length < cap
  places : ∀ e ∈ s, e.1 < P.steps.val.length ∧ (step P e.1).ring = l.ring ∧ (step P e.1).packed.map (·.val) = some e.2.1 ∧
    l.slots.1 ≤ e.2.1 ∧ e.2.1 < l.slots.1 + l.slots.2 ∧ e.2.2 + (step P e.1).count.val ≤ most
  lanes : ∀ k (h : k < s.length), s[k].2.2 = lanesOf P (s.take k) s[k].2.1
/-- A vector of one place p that is not packed. -/
structure IsSingle (P : Plan) (l : Load) (p : ℕ) : Prop where
  place : p < P.steps.val.length ∧ (step P p).packed = none ∧ ∃ w, l = single P p w
  ring : l.ring = (step P p).ring
  senders : l.senders = (step P p).senders.val
  slots : l.slots = (0, 1)
  places : l.places P = [(p, (step P p).slot.val, 0)]

theorem mem_fold (L : List ℕ) (init : List Load) (h : l ∈ L.foldl (init := init) fun out p =>
    out ++ [single P p (out.filter (·.word.isSome)).length]) : l ∈ init ∨ ∃ p ∈ L, ∃ w, l = single P p w := by
  induction L generalizing init with
  | nil => exact .inl h
  | cons a L ih =>
    rcases ih _ h with c | ⟨p, hp, c⟩
    · rcases List.mem_append.1 c with c | c
      · exact .inl c
      · exact .inr ⟨a, by simp, _, List.mem_singleton.1 c⟩
    · exact .inr ⟨p, by simp [hp], c⟩
theorem sum_nodup {L : List ℕ} {n : ℕ} (f : ℕ → ℕ) (h : L.Nodup) (b : ∀ p ∈ L, p < n) : (L.map f).sum ≤ ((List.range n).map f).sum := by
  obtain ⟨L', e, s⟩ := h.subperm (l₂ := List.range n) fun p hp => List.mem_range.2 (b p hp)
  rw [← (e.map f).sum_eq]
  exact (s.map f).sum_le_sum fun _ _ => Nat.zero_le _
theorem counts_lt (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {L : List ℕ} (s : L.Sublist (places P r)) :
    (L.map fun p => (step P p).count.val).sum < cap ∧ L.length < cap := by
  obtain ⟨a, b⟩ := h.rounds r h1 h2
  have b : ∀ p ∈ L, p < P.steps.val.length := fun p hp => b p (s.subset hp)
  refine ⟨(sum_nodup _ (s.nodup a) b).trans_lt (Eq.trans_lt (congrArg List.sum ?_) h.sizes.2), ?_⟩
  · refine List.ext_getElem (by simp) fun i a b => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [step_eq]
  · have := sum_nodup (fun _ => 1) (s.nodup a) b
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, List.length_range] at this
    exact this.trans_lt h.sizes.1

theorem firsts_sublist (L : List ℕ) (f : ℕ → Option (ℕ × ℕ)) (h : ∀ p q, f p = some q → q.1 = p) : ((L.filterMap f).map (·.1)).Sublist L := by
  induction L with
  | nil => exact .slnil
  | cons a L ih =>
    cases e : f a with
    | none => rw [List.filterMap_cons_none e]; exact ih.cons _
    | some q => rw [List.filterMap_cons_some e, List.map_cons, h a q e]; exact ih.cons_cons _
theorem bundleOn_is (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {ring first len} (hr : LaneRing ring ∨ ∃ n, ring = .Z n)
    (hs : first + len ≤ P.terms.slots.val) (e : bundleOn P r ring first len = some l) (w) :
    ∃ s most, IsBundle P { l with word := w } s most := by
  unfold bundleOn at e
  extract_lets all lanes most count at e
  have mem : ∀ a ∈ all, a.1 ∈ places P r ∧ (step P a.1).ring = ring ∧ (step P a.1).packed.map (·.val) = some a.2 ∧ first ≤ a.2 ∧
      a.2 < first + len := fun a ha => by
    obtain ⟨p, hp, c⟩ := List.mem_filterMap.1 ha
    obtain ⟨k, c', rfl⟩ := Option.map_eq_some_iff.1 c
    obtain ⟨c', d⟩ := Option.filter_eq_some_iff.1 c'
    have d := of_decide_eq_true d
    exact ⟨hp, d.1, by simp [c'], d.2⟩
  have sub : (all.map (·.1)).Sublist (places P r) := by
    refine firsts_sublist _ _ fun p q c => ?_
    obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 c
    rfl
  have top : ∀ s, lanes all.length s < cap := fun s => by
    have := (counts_lt h h1 h2 (((List.filter_sublist (p := (·.2 = s)) (l := all)).map (·.1)).trans sub)).1
    rwa [List.map_map, ← List.take_length (l := all)] at this
  split at e
  · cases e
  rename_i z
  obtain rfl := Option.some.inj e
  obtain ⟨a, ha⟩ : ∃ a, a ∈ all := List.exists_mem_of_ne_nil _ fun c => z ((Finset.sup_eq_bot_iff _ _).2 fun s _ => by simp [lanes, c])
  have ok := (h.steps _ (step_eq ((h.rounds r h1 h2).2 _ (mem a ha).1) ▸ List.getElem_mem _)).1
  rw [(mem a ha).2.1] at ok
  have back : (all.mapIdx fun k a => (a.1, a.2, lanes k a.2)).map (fun e => (e.1, e.2.1)) = all :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  refine ⟨_, most, rfl, hr.imp_right ?_, rfl, hs, ⟨Nat.pos_of_ne_zero z, (Finset.sup_lt_iff (by rw [cap_eq]; decide)).2
    fun s _ => top s⟩, rfl, rfl, by simpa using (counts_lt h h1 h2 sub).2, fun e he => ?_, fun k hk => ?_⟩
  · rintro ⟨n, rfl⟩
    simpa [RingOk, PlainRing, WideRing, ShortRing] using ok
  · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 he
    obtain ⟨m1, m2, m3, m4, m5⟩ := mem _ (List.getElem_mem hk)
    refine ⟨(h.rounds r h1 h2).2 _ m1, m2, m3, m4, m5, le_trans ?_ (Finset.le_sup (f := lanes all.length) (Finset.mem_range.2 m5))⟩
    have : lanes (k + 1) all[k].2 = lanes k all[k].2 + (step P all[k].1).count.val := by
      simp only [lanes]
      rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.map_append, List.sum_append]
      simp
    rw [← this]
    exact ((((List.take_sublist_take_left (l := all) (show k + 1 ≤ all.length from hk)).filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _)
  · have e : ∀ (S : List (ℕ × ℕ × ℕ)) a, S.map (fun e => (e.1, e.2.1)) = all → lanes k a = lanesOf P (S.take k) a := fun S a e => by
      simp only [lanes, lanesOf, ← e, ← List.map_take, List.filter_map, List.map_map]
      rfl
    rw [← e _ _ back, List.getElem_mapIdx]

theorem single_is {p w : ℕ} (hp : p < P.steps.val.length) (hn : (step P p).packed = none) : IsSingle P (single P p w) p := by
  refine ⟨⟨hp, hn, w, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> unfold single <;> dsimp only <;> split_ifs <;> rfl
/-- Each vector is a bundle or holds one place. -/
theorem load_cases (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) :
    (∃ s most, IsBundle P l s most) ∨ ∃ p, IsSingle P l p := by
  rcases mem_fold _ _ hl with c | ⟨p, hp, w, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 c
    obtain ⟨k, hk, c⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
    obtain ⟨ring, hr, c⟩ := List.mem_filterMap.1 c
    refine .inl (bundleOn_is h h1 h2 ?_ ?_ c _)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
      exact hr.imp id fun ⟨n, _, e⟩ => ⟨_, e.symm⟩
    · have := (Nat.le_div_iff_mul_le h.terms.2).1 (show k + 1 ≤ _ from List.mem_range.1 hk)
      rw [Nat.add_mul, Nat.mul_comm k] at this
      omega
  · obtain ⟨a, b⟩ := List.mem_filter.1 hp
    exact .inr ⟨p, single_is ((h.rounds r h1 h2).2 p a) (of_decide_eq_true b)⟩
theorem IsSingle.unpacked {p} (h : IsSingle P l p) : ¬ l.Packed := by
  obtain ⟨-, -, w, rfl⟩ := h.place
  rintro ⟨s, e⟩
  unfold single at e
  dsimp only at e
  split_ifs at e
theorem packed_is (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (hp : l.Packed) : ∃ s most, IsBundle P l s most :=
  (load_cases h h1 h2 hl).resolve_right fun ⟨_, c⟩ => c.unpacked hp
/-- A place on bits of a run sends whole points. -/
theorem plain_is (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) (hp : l.Plain) (run : P.run = true) (hb : l.ring = .Bit) :
    ∃ p, IsSingle P l p ∧ l.carry = .plain p ∧ l.count = upto (step P p).count.val (deg P) ∧ l.bytes = (l.count * deg P + 7) / 8 ∧
      (step P p).count.val < cap ∧ ∀ j, (step P p).kind ≠ .Input j ∧ (step P p).kind ≠ .Note j := by
  obtain ⟨q, hq⟩ := hp
  obtain ⟨s, _, c⟩ | ⟨p, c⟩ := load_cases h h1 h2 hl
  · rw [c.carry] at hq; cases hq
  obtain ⟨lt, -, w, rfl⟩ := c.place
  have hb := c.ring ▸ hb
  have small : (step P p).count.val < cap :=
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun s : Step => s.count.val) (step_eq lt ▸ List.getElem_mem lt))).trans_lt h.sizes.2
  refine ⟨p, c, ?_⟩
  unfold single at hq ⊢
  dsimp only at hq ⊢
  split_ifs at hq ⊢ with a b
  exact ⟨rfl, by rw [hb]; rfl, rfl, small, fun j => ⟨fun e => a ⟨j, .inl e⟩, fun e => a ⟨j, .inr e⟩⟩⟩
/-- A bare place sends its points. -/
theorem bare_is (h : Carried P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hl : l ∈ loads P r) {p} (hp : l.carry = .bare p) :
    IsSingle P l p ∧ l.ring = .Residue ∧ l.count = (step P p).count.val ∧ l.bytes = ringBytes .Residue l.count ∧ l.count < cap := by
  obtain ⟨s, _, c⟩ | ⟨q, c⟩ := load_cases (spaced h.laid) h1 h2 hl
  · rw [c.carry] at hp; cases hp
  obtain ⟨lt, -, w, rfl⟩ := c.place
  have cut := h.laid.span.2 (step P q) (step_eq lt ▸ List.getElem_mem lt)
  have small := (h.framed.sized lt).count
  have e := c.ring
  unfold single at hp e c ⊢
  dsimp only at hp e c ⊢
  split_ifs at hp e c ⊢ with a b
  all_goals cases hp
  have hr := (h.bare _ lt b).1
  refine ⟨c, hr, by rw [hr]; rfl, ?_, by rw [hr]; exact small⟩
  rw [size, hr]
  split
  · exact (cut _ ‹_›).elim
  · rfl

end Refine.SeedEngineFirm.Proof.Vectors
