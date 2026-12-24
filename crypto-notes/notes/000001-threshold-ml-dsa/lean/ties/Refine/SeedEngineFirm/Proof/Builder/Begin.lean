import Refine.SeedEngineFirm.Proof.Builder.Sound
import Refine.SeedEngineFirm.Proof.Builder.Starts
/-! # The three starts are sound -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word set vec card told bare one Within Makes word_val vec_val)
open Full (Firm Ruled Turns Turning Even Marks Adds served_bit)
variable {t : keys.Terms} {m : ℕ} {c d : Program}

/-- The set of the first k members of U. -/
theorem listed_first (U k : ℕ) : listed (set (((listed U).take k).map (2 ^ ·)).sum).val = (listed U).take k := by
  have s := (Batch.Proof.listed_sorted U).sublist (List.take_sublist k _)
  have b := Local.bits_sum s
  have lt {j} (hj : j ∈ (listed U).take k) := (Batch.Proof.mem_listed.1 (List.mem_of_mem_take hj)).1
  rw [Build.set_val (Nat.lt_pow_two_of_testBit _ fun i hi => Bool.eq_false_iff.2 fun e => by have := lt ((b i).1 e); omega)]
  exact (Batch.Proof.listed_sorted _).eq_of_mem_iff s fun j => by rw [Batch.Proof.mem_listed, b]; exact and_iff_right_of_imp lt
theorem within_of {U V : U32} (h : listed U.val ⊆ listed V.val) : Within U V := Nat.eq_of_testBit_eq fun j => by
  rw [Nat.testBit_and]
  cases e : U.val.testBit j
  · rfl
  · refine (Batch.Proof.mem_listed.1 (h (Batch.Proof.mem_listed.2 ⟨by_contra fun q => ?_, e⟩))).2
    rw [Nat.testBit_lt_two_pow ((show U.val < 2 ^ 32 from U.hBounds).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at e
    cases e
/-- An empty program with this kind and these locks. -/
def start (t : keys.Terms) (U : U32) (r a : Bool) (l : alloc.vec.Vec Place) : Program := onFirm ({ · with audit := a, locks := l }) (among t U r)
variable (ht : Valid t) (U : U32) (r a : Bool) (l : alloc.vec.Vec Place)
theorem start_ok (ok : (start t U r a l).refused = false) :
    t.n.val = 3 * t.f.val + 1 ∧ t.slots.val = t.f.val + 1 ∧ U.val < 2 ^ t.n.val ∧ 2 * t.f.val < card U := by
  simpa [start, onFirm, among] using ok
theorem span_start : span (start t U r a l).plan = max (card U - 2 * t.f.val) 1 := word_val (by have := Build.card_le U; omega)
theorem turns_start : Turns (start t U r a l) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [start, onFirm, among, Build.new, Full.Wired, Full.Placed]
theorem even_start : Even none (start t U r a l) := (Full.even_new t (among t U r).plan.parties).same
include ht
theorem firm_start (hm : m < 2 ^ 31) : Firm (start t U r a l) m :=
  firm_onSame (firm_among ht U r hm) _ (fun _ => rfl) fun F e => { (firm_among ht U r hm).extra F e with }
theorem ruled_start : Ruled (start t U r a l) := fun ok => by
  obtain ⟨-, -, k1, k2⟩ := start_ok U r a l ok
  have z : 0 < t.slots.val := ht.2.2.2.2.1
  have w : Within U U := Nat.and_self _
  have n : let N := (start t U r a l).plan.parties.narrow; Within N U ∧ t.f.val < card N := by
    cases r
    · have e := listed_first U.val (t.f.val + 1)
      refine ⟨within_of (e ▸ List.take_subset ..), ?_⟩
      rw [card, ← Batch.Proof.listed_length] at k2 ⊢
      exact lt_of_lt_of_eq (by rw [List.length_take]; omega) (congrArg List.length e).symm
    · exact ⟨w, show t.f.val < card U by omega⟩
  refine ⟨⟨⟨(Nat.or_zero _).trans_lt k1, Nat.and_zero _, w, n.1, k2, n.2, .inr (.inr rfl)⟩, z, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +contextual [start, onFirm, among, Build.new, Batch.tallies]
omit ht in
/-- A program that has only added places to an empty one. -/
theorem sound_of (f : Firm d m) (hm : m < 2 ^ 31) (h : Firm (start t U r a l) 0) (g : Ruled (start t U r a l)) (T : Turn 0 (start t U r a l) d)
    (q : Quiet (start t U r a l) d) (ha : a = true → r = true) (hl : if r then nats l.val = [] else
      List.Forall₂ (fun p j => IsPlace d.plan p (.Note (word j)) .Bit 512 ∧ (step d.plan p).round.val = 1) (nats l.val) (listed U.val)) :
    Sound d m := by
  obtain ⟨_, x⟩ := T.marks
  have W := x.wider
  obtain ⟨e1, e2, e3⟩ := fixed_parts W.firm
  have e4 : d.growth.regions.val = 0 := congrArg (·.val) x.fixed.2.1
  have e5 := q.firm
  have e6 : bareTallies d.plan = [] := T.calm.firm.1.trans (congrArg (List.map _) Build.vec_nil)
  have sp := span_start (t := t) U r a l
  refine ⟨f, hm, T.ruled g, Turning.marks (fun _ => turns_start U r a l) h x, T.even (even_start U r a l), ⟨by omega, fun y => ?_⟩, by simp [e4],
    fun _ => T.calm.firm.2, fun ok => ⟨⟨?_, fun y => ?_, ?_⟩, by simp [e4], by rw [T.calm.growth.1]; nofun, ?_, ?_, ?_,
      fun _ => e6, by simp [e6], by simp [e6], by simp [e6], by simp [allUnder, e6], fun i => ?_⟩⟩
  · obtain ⟨_, ⟨⟩, y⟩ := e2.1 y
    exact W.run.trans (ha y)
  · obtain ⟨k1, k2, -, k3⟩ := start_ok U r a l (x.refused ok)
    rw [W.terms, W.parties, e1, sp]
    exact ⟨k1, k2, rfl, rfl, show _ + 2 * t.f.val = card U by omega, decide_eq_true_iff⟩
  · obtain rfl : r = false := W.run.symm.trans y
    rw [W.terms, W.parties, W.preparers]
    exact listed_first ..
  · rw [W.run, e3, W.preparers]; exact hl
  iterate 3 simp [IsBare, summed, e5, start, onFirm, among, nats]
  · simp [T.calm.growth.2, allUnder, e6, start, onFirm, among, Build.new]
theorem sound_online (hm : m < 2 ^ 31) : Sound (start t U true a (vec [])) m :=
  have h := firm_start ht U true a (vec []) (m := 0) (by norm_num)
  sound_of U true a _ (firm_start ht U true a _ hm) hm h (ruled_start ht U true a _) (turn_edit h rfl rfl ⟨rfl, rfl⟩ id) rfl (fun _ => rfl)
    (by simp [nats])
theorem sound_run (hm : m < 2 ^ 31) : Sound (run t U) m := sound_online ht U false hm
theorem sound_audit (hm : m < 2 ^ 31) : Sound (audit t U) m := sound_online ht U true hm

/-! ## The locks -/
omit ht
/-- The note of the lock of j. -/
def lock (j : ℕ) : Makes (Place × Public) := told (bare 1#usize (.Note (word j)) .Bit 512#usize (one (word j)))
theorem locks_onFirm (f) : ∀ (l : List ℕ) (c : Program), (l.mapM (m := Makes) lock (onFirm f c)).2 = onFirm f (l.mapM (m := Makes) lock c).2
  | [], _ => rfl
  | j :: l, c => by rw [Full.mapM_cons', Full.mapM_cons']; exact locks_onFirm f l (lock j c).2
theorem locks_made : ∀ (l : List ℕ) (c : Program) (k : ℕ), Firm c (514 * k) → c.plan.steps.val.length = k → k + l.length ≤ 32 →
    (∀ j ∈ l, j < 32) → let x := l.mapM (m := Makes) lock c
    x.1.map (·.1) = (List.range' k l.length).map word ∧ Quiet c x.2 ∧ ((∀ p, k ≤ p → p < k + l.length → p ∈ locks c.plan) → Turn 0 c x.2 ∧
      List.Forall₂ (fun p j => IsPlace x.2.plan p (.Note (word j)) .Bit 512 ∧ (step x.2.plan p).round.val = 1) (List.range' k l.length) l)
  | [], _, _, h, _, _, _ => ⟨rfl, rfl, fun _ => ⟨turn_edit h rfl rfl ⟨rfl, rfl⟩ id, .nil⟩⟩
  | j :: l, c, k, h, e, hk, hl => by
    rw [List.length_cons] at hk ⊢
    have f : Firm (lock j c).2 (514 * (k + 1)) := h.told (by omega) (by simp [bare]; omega) ⟨by simp [bare]; omega, by simp [bare], nofun, rfl⟩
    obtain ⟨y, -, -⟩ := Full.told_appends h (bare 1#usize (.Note (word j)) .Bit 512#usize (one (word j)))
    have e' : (lock j c).2.plan.steps.val.length = k + 1 := e ▸ y.lengths.2.2.1
    obtain ⟨a1, a2, a3⟩ := locks_made l _ (k + 1) f e' (by omega) fun i hi => hl i (.tail _ hi)
    have q : Quiet c (lock j c).2 := (Quiet.refl c).told _
    rw [Full.mapM_cons']
    refine ⟨by rw [List.range'_succ, List.map_cons, List.map_cons, a1, ← e]; rfl, a2.trans q, fun z => ?_⟩
    obtain ⟨b1, b2⟩ := a3 fun p h1 h2 => z p (by omega) (by omega)
    obtain ⟨F, eF⟩ := firm_some h
    refine ⟨(turn_of ((Adds.refl h.under).told _ (by omega)) ((Marks.refl h.under).told _ ⟨rfl, Build.vec_nil⟩ (by omega))
      (fun ok g r _ => Full.keeps_told h g r (Full.plainly_bare g _ _ served_bit (by simp [ShortRing]) (by simp [cap])) ok rfl
        (.inl ⟨_, rfl, (Full.word_le j).trans_lt (hl j List.mem_cons_self), rfl, rfl, .inr (.inr ⟨rfl, _, congrArg (Option.map _) eF, ?_⟩)⟩))
      q.calm fun v => v.told rfl).trans b1, .cons ?_ b2⟩
    · simpa [locks, eF, e] using z k le_rfl (by omega)
    · rw [IsPlace, b1.wider.step (by omega), ← e, show step (lock j c).2.plan c.plan.steps.val.length = _ from y.step_new 0]
      exact ⟨⟨lt_of_lt_of_le (by omega) b1.wider.steps.length_le, rfl, rfl, rfl⟩, rfl⟩
theorem sound_batch (ht : Valid t) (U : U32) (h1 : 2 ^ 15 ≤ m) (hm : m < 2 ^ 31) : Sound (batch t U) m := by
  have le := Batch.Proof.listed_le U.val
  have lt : ∀ j ∈ listed U.val, j < 32 := fun _ h => (Batch.Proof.mem_listed.1 h).1
  have a := (locks_made _ _ 0 (firm_among ht U false (by norm_num)) (congrArg List.length Build.vec_nil) (by omega) lt).1
  generalize hl : vec ((List.range' 0 (listed U.val).length).map word) = l
  have v : nats l.val = List.range' 0 (listed U.val).length :=
    hl ▸ Full.nats_words (fun x hx => by have := (List.mem_range'_1.1 hx).2; omega) (by simp; omega)
  have h := firm_start ht U false false l (m := 0) (by norm_num)
  obtain ⟨-, q, b⟩ := locks_made _ _ 0 h (congrArg List.length Build.vec_nil) (by omega) lt
  obtain ⟨T, b⟩ := b fun p _ hp => show p ∈ nats l.val from v ▸ List.mem_range'_1.2 ⟨Nat.zero_le _, hp⟩
  have e : batch t U = ((listed U.val).mapM (m := Makes) lock (start t U false false l)).2 := by
    rw [show start t U false false l = onFirm ({ · with locks := l }) (among t U false) from rfl, locks_onFirm, ← hl, ← a]; rfl
  have f := firm_batch ht U h1 hm
  rw [e] at f ⊢
  exact sound_of U false false l f hm h (ruled_start ht U false false l) T q nofun (v ▸ b)

end Refine.SeedEngineFirm.Builder
