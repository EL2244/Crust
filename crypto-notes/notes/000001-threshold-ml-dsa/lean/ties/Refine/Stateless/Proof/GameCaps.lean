import Refine.Stateless.Proof.Spec
import Refine.Stateless.Proof.Readings
/-! # Sizes of readings, and steps that read the tag keys through their test alone -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function

/-! ## Requests -/

theorem Code.started_some {att : Bool} {rq : Slice U8} {s l} (h : Code.started att rq = some (s, l)) :
    readAsked (bytes rq.val) = some (.start s l) ∧ s.attempts = att := by
  unfold Code.started at h
  split at h
  · split at h
    · rename_i e e'; cases h; exact ⟨e, e'⟩
    · cases h
  · cases h

/-! ## Readings -/

theorem entry_length (i : Item) (ps : List Poly) (t : Test) (x : Bytes) {rest : Bytes → Reading} {n : ℕ}
    (h : ∀ y, (rest y).1.length ≤ n) : (entry i ps t x rest).1.length ≤ n + 1 := by
  unfold entry; split
  · simp [stop]
  · simpa using h _
theorem read6_length : ∀ (l : List Item) (x : Bytes), (read6 l x).1.length ≤ l.length
  | [], x => by simp [read6, close]
  | i :: l, x => entry_length _ _ _ _ (read6_length l)
theorem read7_length : ∀ (l : List Item) (o : List Index) (x : Bytes), (read7 l o x).1.length ≤ 2 * l.length
  | [], o, x => by simp [read7, close]
  | i :: l, o, x => by
    have ih := read7_length l
    rw [read7.eq_def, List.length_cons]
    dsimp only
    split
    · exact (ih _ _).trans (by omega)
    split
    · split
      · exact (entry_length _ _ _ _ (ih _)).trans (by omega)
      · simp [stop]
    · exact (entry_length _ _ _ _ (ih _)).trans (by omega)
    · exact entry_length _ _ _ _ fun y => entry_length _ _ _ _ (ih _)
    · simp [stop]
theorem read8_length (passes : Index → Option Index) (last : Index → Prop) :
    ∀ (l : List Index) (free : Bool) (x : Bytes), (read8 passes last l free x).1.length ≤ l.length
  | [], _, x => by simp [read8, close]
  | _ :: _, _, [] => by simp [read8, stop]
  | ν :: l, free, kind :: x => by
    have ih := read8_length passes last l
    rw [read8, List.length_cons]
    repeat' split
    all_goals first
      | exact (ih _ _).trans (Nat.le_succ _) | exact entry_length _ _ _ _ fun _ => ih _ _
      | exact (entry_length (n := 0) _ _ _ _ fun _ => by simp [stop]).trans (by omega) | simp [stop]
theorem failed_length (i : Item) : (failed i).length ≤ 2 := by unfold failed; split <;> simp
theorem flatMap_failed (es : List Entry) : (es.flatMap fun e => failed e.i).length ≤ 2 * es.length := by
  induction es with
  | nil => simp
  | cons e l ih => have := failed_length e.i; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
/-- A fact that carries no rounding. -/
def Told.Plain : Told → Prop | .rounding .. => False | _ => True
theorem failed_plain (i : Item) : ∀ f ∈ failed i, f.Plain := by
  unfold failed; split <;> simp [Told.Plain]
namespace Setting
set_option maxRecDepth 20000
variable (L : Setting)
theorem answer7_step (e : Entry) (l : List Entry) (opened : List Item) : L.answer7 (e :: l) opened =
    if e.i.1 ∈ opened.map (·.1) then L.answer7 l opened else
    let v := L.seen e.i e.claim
    if PassesLow L.t (L.c e.i) (L.w1 e.i) v.low then
      let r := L.answer7 l (e.i :: opened); (2 :: (L.shows e.i lows ++ L.shows e.i highs) ++ r.1, r.2)
    else
      let r := L.answer7 l opened
      ((match firstOut InLowWindow fun p => v (.inr p) with
        | some p => 0 :: p.castLE (by norm_num) :: L.shows e.i [.inr p]
        | none => 1 :: L.shows e.i lows) ++ r.1, failed e.i ++ r.2.1, r.2.2) := by rfl
theorem answer8_step (es : List Entry) (ν : Index) (l : List Index) (free : Bool) : L.answer8 es (ν :: l) free =
    let facts := (es.filter fun e => e.i.1 = ν ∧ (e.test matches .window | .low)).flatMap fun e => failed e.i
    match es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys with
    | none => let r := L.answer8 es l (free && decide ((ν, 1023) ∈ L.items)); (0 :: r.1, facts ++ r.2)
    | some e => match firstOut InResponseWindow fun p => L.seen e.i e.claim (.inl p) with
      | some p => let r := L.answer8 es l free
        (1 :: (le 4 e.i.2 ++ p.castLE (by norm_num) :: L.shows e.i [.inl p]) ++ r.1, facts ++ .high ν :: r.2)
      | none => let r := L.answer8 es l false
        ((if free then 2 :: (le 4 e.i.2 ++ L.shows e.i highs ++
          bitPack 3 (fun k => (Nunatak.dither (L.X ν L.other) k).val) ++
          bitPack 8 fun k => ((L.P e.i L.other).1 k).val) else [0]) ++ r.1, facts ++ r.2) := by rfl
theorem answer7_plain : ∀ (es : List Entry) (o : List Item), ∀ f ∈ (L.answer7 es o).2.1, f.Plain
  | [], o => fun _ h => by cases h
  | e :: l, o => by
    have ih := answer7_plain l
    rw [answer7_step]
    split
    · exact ih _
    dsimp only; split
    · exact ih _
    · exact fun f h => (List.mem_append.1 h).elim (failed_plain _ f) (ih o f)
theorem answer8_plain (es : List Entry) : ∀ (l : List Index) (free : Bool), ∀ f ∈ (L.answer8 es l free).2, f.Plain
  | [], _ => fun _ h => by cases h
  | ν :: l, free => by
    have ih := answer8_plain es l
    have h (es' : List Entry) : ∀ f ∈ es'.flatMap fun e => failed e.i, f.Plain := fun f h => by
      obtain ⟨e, -, h⟩ := List.mem_flatMap.1 h; exact failed_plain _ f h
    rw [answer8_step]
    dsimp only; split
    · exact fun f k => (List.mem_append.1 k).elim (h _ f) (ih _ f)
    · split
      · exact fun f k => (List.mem_append.1 k).elim (h _ f) fun k => (List.mem_cons.1 k).elim (· ▸ trivial) (ih _ f)
      · exact fun f k => (List.mem_append.1 k).elim (h _ f) (ih _ f)
theorem step7_plain {x z} (h : L.step7 x = .ok z) : ∀ f ∈ z.2.1, f.Plain := by
  simp only [step7] at h
  cases e : L.refusal (read6 L.items x) <;> rw [e] at h <;> cases h
  exact L.answer7_plain _ _
theorem step8_plain {x z} (h : L.step8 x = .ok z) : ∀ f ∈ z.2, f.Plain := by
  simp only [step8] at h
  cases e : L.refusal (read7 L.items [] x) <;> rw [e] at h <;> cases h
  exact L.answer8_plain _ _ _
theorem step9_plain {o x z} (h : L.step9 o x = .ok z) : ∀ f ∈ z.1, f.Plain := by
  simp only [step9] at h
  cases e : L.refusal (read9 L.items o x) <;> rw [e] at h <;> cases h
  intro f hf; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hf; trivial
theorem answer7_length : ∀ (es : List Entry) (o : List Item), (L.answer7 es o).2.1.length ≤ 2 * es.length
  | [], o => Nat.le_refl 0
  | e :: l, o => by
    have ih := answer7_length l
    have := failed_length e.i
    rw [answer7_step, List.length_cons]
    split
    · exact (ih _).trans (by omega)
    dsimp only; split
    · exact (ih _).trans (by omega)
    · have := ih o; simp only [List.length_append]; omega
theorem answer8_length (es : List Entry) : ∀ (l : List Index) (free : Bool),
    (L.answer8 es l free).2.length ≤ (2 * es.length + 1) * l.length
  | [], _ => Nat.zero_le _
  | ν :: l, free => by
    have ih := answer8_length es l
    have h := (flatMap_failed (es.filter fun e => e.i.1 = ν ∧ (e.test matches .window | .low))).trans
      (Nat.mul_le_mul_left 2 (List.length_filter_le _ _))
    rw [List.length_cons, Nat.mul_succ, answer8_step]
    dsimp only
    split
    · have := ih (free && decide ((ν, 1023) ∈ L.items)); simp only [List.length_append]; omega
    · split
      · have := ih free; simp only [List.length_append, List.length_cons]; omega
      · have := ih false; simp only [List.length_append]; omega
theorem nonces_length : L.nonces.length ≤ L.items.length := by
  simpa [nonces] using (List.dedup_sublist (L.items.map (·.1))).length_le
theorem step7_length {x z} (h : L.step7 x = .ok z) : z.2.1.length ≤ 2 * L.items.length := by
  simp only [step7] at h
  cases e : L.refusal (read6 L.items x) <;> rw [e] at h <;> cases h
  exact (L.answer7_length _ _).trans (Nat.mul_le_mul_left 2 (read6_length _ _))
theorem step8_length {x z} (h : L.step8 x = .ok z) : z.2.length ≤ (4 * L.items.length + 1) * L.items.length := by
  simp only [step8] at h
  cases e : L.refusal (read7 L.items [] x) <;> rw [e] at h <;> cases h
  have := read7_length L.items [] x
  exact (L.answer8_length _ _ _).trans (Nat.mul_le_mul (by omega) L.nonces_length)
theorem step9_length {o x z} (h : L.step9 o x = .ok z) : z.1.length ≤ L.items.length := by
  simp only [step9] at h
  cases e : L.refusal (read9 L.items o x) <;> rw [e] at h <;> cases h
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans ((read8_length _ _ _ _ _).trans L.nonces_length)

/-! ## The tag keys -/

variable {L} {κ : TagKey} (h : ∀ e, ({ L with κ := κ } : Setting).Holds e ↔ L.Holds e)
theorem answer7_keys : ∀ (es : List Entry) (o : List Item), ({ L with κ := κ } : Setting).answer7 es o = L.answer7 es o
  | [], o => rfl
  | e :: l, o => by
    simp only [answer7_step, answer7_keys l]; rfl
theorem answer8_keys (es : List Entry) : ∀ (l : List Index) (free : Bool),
    ({ L with κ := κ } : Setting).answer8 es l free = L.answer8 es l free
  | [], _ => rfl
  | ν :: l, free => by
    simp only [answer8_step, answer8_keys es l]; rfl
include h
theorem refusal_keys (r : Reading) : ({ L with κ := κ } : Setting).refusal r = L.refusal r := by
  simp only [refusal, h]; rfl
theorem step7_keys (x : Bytes) : ({ L with κ := κ } : Setting).step7 x = L.step7 x := by
  simp only [step7, refusal_keys h, answer7_keys]
theorem step8_keys (x : Bytes) : ({ L with κ := κ } : Setting).step8 x = L.step8 x := by
  simp only [step8, refusal_keys h, answer8_keys]; rfl
theorem step9_keys (o : List Item) (x : Bytes) : ({ L with κ := κ } : Setting).step9 o x = L.step9 o x := by
  simp only [step9, refusal_keys h]; rfl
end Setting

end Refine.Stateless
