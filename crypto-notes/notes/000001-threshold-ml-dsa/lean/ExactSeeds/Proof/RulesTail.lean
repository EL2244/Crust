import ExactSeeds.Statement.Schedule
/-! # The steps after the last Mark, view by view

The replies after the last Mark fall into blocks, one for each attempt that closed at the count, and a last stretch on the
attempt that is being served. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
set_option linter.unusedSimpArgs false

/-- The replies that an attempt takes before Low. -/
def pre (short : Bool) : List Reply := if short then [.pass] else [.tick, .pass]
/-- The stretch of replies on attempt `a` with gate `g`, and the step that follows it. -/
inductive Head (B : ℤ) (short : Bool) (w : Tops) (e : Vec 6 ℤ) (a g : ℕ) : List Reply → Step → Prop
  | levels : short = false → Head B short w e a g [] (.levels a g)
  | first : short = false → Head B short w e a g [.tick] (.verdict .first a g)
  | early : short = true → Head B short w e a g [] (.verdict .early a g)
  | low : Head B short w e a g (pre short) (.low a g)
  | second (V) : ¬ Shut B w e (lift V) → Head B short w e a g (pre short ++ [.low V]) (.verdict .second a g)
  | decided (V) : ¬ Shut B w e (lift V) → Decided B w e (lift V) →
      Head B short w e a g (pre short ++ [.low V, .pass]) (.release a)
  | band (V) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) →
      Head B short w e a g (pre short ++ [.low V, .pass]) (.band a g (doubt B w e (lift V)))
  | third (V m) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) → BandPasses B w e (lift V) (lift m) →
      Head B short w e a g (pre short ++ [.low V, .pass, .band m]) (.verdict .third a g)
  | banded (V m) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) → BandPasses B w e (lift V) (lift m) →
      Head B short w e a g (pre short ++ [.low V, .pass, .band m, .pass]) (.release a)
/-- The replies on an attempt that closes at the count. -/
inductive Closed (B : ℤ) (short : Bool) (w : Tops) (e : Vec 6 ℤ) : List Reply → Prop
  | shut (V) : Shut B w e (lift V) → Closed B short w e (pre short ++ [.low V])
  | band (V m) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) → ¬ BandPasses B w e (lift V) (lift m) →
      Closed B short w e (pre short ++ [.low V, .pass, .band m])
/-- The replies on the first `k` attempts of a list, each of which closed at the count. -/
inductive Blocks (B : ℤ) (short : Bool) (w1 : ℕ → Tops) (e : ℕ → Vec 6 ℤ) : List ℕ → List Reply → ℕ → Prop
  | nil (as) : Blocks B short w1 e as [] 0
  | cons {a more blk bs k} : Closed B short (w1 a) (e a) blk → Blocks B short w1 e more bs k →
      Blocks B short w1 e (a :: more) (blk ++ bs) (k + 1)

variable {Γ : Profile} {gates : ℕ} {short : Bool} {w1 : ℕ → Tops} {e : ℕ → Vec 6 ℤ} {a g : ℕ} {more as : List ℕ}

section Body
variable (B : ℤ) (w : Tops) (e : Vec 6 ℤ) (a g : ℕ) (next : List Reply → Step)
/-- The steps after a reply to Band that passes. -/
def afterBand : List Reply → Step
  | [] => .verdict .third a g
  | [.pass] => .release a
  | _ => .stop
/-- The steps after the second check, if the count is in doubt. `next` serves the next attempt. -/
def inDoubt (V : Vec 6 Fq) : List Reply → Step
  | [] => .band a g (doubt B w e (lift V))
  | .band m :: v => if BandPasses B w e (lift V) (lift m) then afterBand a g v else next v
  | _ => .stop
/-- The steps after a reply to Low that passes the count. -/
def afterCount (V : Vec 6 Fq) : List Reply → Step
  | [] => .verdict .second a g
  | .pass :: v => if Decided B w e (lift V) then (if v = [] then .release a else .stop) else inDoubt B w e a g next V v
  | _ => .stop
/-- The steps on one attempt in the short schedule. -/
def bodyShort : List Reply → Step
  | [] => .verdict .early a g
  | [.pass] => .low a g
  | .pass :: .low V :: v => if Shut B w e (lift V) then next v else afterCount B w e a g next V v
  | _ => .stop
/-- The steps on one attempt in the long schedule. -/
def bodyLong : List Reply → Step
  | [] => .levels a g
  | [.tick] => .verdict .first a g
  | [.tick, .pass] => .low a g
  | .tick :: .pass :: .low V :: v => if Shut B w e (lift V) then next v else afterCount B w e a g next V v
  | _ => .stop
end Body
theorem tail_nil (v : List Reply) : tail Γ gates short w1 e [] g v = .stop := rfl
theorem tail_eq (v : List Reply) : tail Γ gates short w1 e (a :: more) g v = if gates ≤ g then .stop else if short then
    bodyShort Γ.setting.B (w1 a) (e a) a g (tail Γ gates short w1 e more (g + 1)) v
    else bodyLong Γ.setting.B (w1 a) (e a) a g (tail Γ gates short w1 e more (g + 1)) v := rfl
theorem tail_head {h s} (hg : g < gates) (H : Head Γ.setting.B short (w1 a) (e a) a g h s) :
    tail Γ gates short w1 e (a :: more) g h = s := by
  have hg' : ¬ gates ≤ g := by omega
  cases H <;> cases short <;> simp_all [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, pre]
theorem tail_closed {blk} (w : List Reply) (hg : g < gates) (H : Closed Γ.setting.B short (w1 a) (e a) blk) :
    tail Γ gates short w1 e (a :: more) g (blk ++ w) = tail Γ gates short w1 e more (g + 1) w := by
  have hg' : ¬ gates ≤ g := by omega
  cases H <;> cases short <;> simp_all [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, pre]
/-- After the reply to Low, a view stops, stays on the attempt, or hands over to the next. -/
theorem after_low (V : Vec 6 Fq) (v : List Reply) (hg : g < gates) :
    tail Γ gates short w1 e (a :: more) g (pre short ++ .low V :: v) = .stop ∨
      (∃ s, Head Γ.setting.B short (w1 a) (e a) a g (pre short ++ .low V :: v) s) ∨
      ∃ blk w, Closed Γ.setting.B short (w1 a) (e a) blk ∧ pre short ++ .low V :: v = blk ++ w := by
  have hg' : ¬ gates ≤ g := by omega
  by_cases h1 : Shut Γ.setting.B (w1 a) (e a) (lift V)
  · exact .inr (.inr ⟨_, v, .shut V h1, by simp⟩)
  match v with
  | [] => exact .inr (.inl ⟨_, .second V h1⟩)
  | .pass :: v =>
    by_cases h2 : Decided Γ.setting.B (w1 a) (e a) (lift V)
    · match v with
      | [] => exact .inr (.inl ⟨_, .decided V h1 h2⟩)
      | _ :: _ => left; cases short <;> simp [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, pre, hg', h1, h2]
    match v with
    | [] => exact .inr (.inl ⟨_, .band V h1 h2⟩)
    | .band m :: v =>
      by_cases h3 : BandPasses Γ.setting.B (w1 a) (e a) (lift V) (lift m)
      · match v with
        | [] => exact .inr (.inl ⟨_, .third V m h1 h2 h3⟩)
        | [.pass] => exact .inr (.inl ⟨_, .banded V m h1 h2 h3⟩)
        | .pass :: _ :: _ | .tops _ :: _ | .shifts _ :: _ | .marks _ :: _ | .tick :: _ | .low _ :: _ | .band _ :: _ =>
          left; cases short <;> simp [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, pre, hg', h1, h2, h3]
      · exact .inr (.inr ⟨_, v, .band V m h1 h2 h3, by simp⟩)
    | .pass :: _ | .tops _ :: _ | .shifts _ :: _ | .marks _ :: _ | .tick :: _ | .low _ :: _ =>
      left; cases short <;> simp [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, pre, hg', h1, h2]
  | .tops _ :: _ | .shifts _ :: _ | .marks _ :: _ | .tick :: _ | .low _ :: _ | .band _ :: _ =>
    left; cases short <;> simp [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, pre, hg', h1]
theorem tail_cons (v : List Reply) : tail Γ gates short w1 e (a :: more) g v = .stop ∨ (g < gates ∧
    ((∃ s, Head Γ.setting.B short (w1 a) (e a) a g v s) ∨
      ∃ blk w, Closed Γ.setting.B short (w1 a) (e a) blk ∧ v = blk ++ w)) := by
  by_cases hg' : gates ≤ g
  · left; simp [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, hg']
  have hg : g < gates := by omega
  have key (V v) := after_low (Γ := Γ) (short := short) (w1 := w1) (e := e) (a := a) (more := more) V v hg
  simp only [hg, true_and]
  cases short
  · match v with
    | [] => exact .inr (.inl ⟨_, .levels rfl⟩)
    | [.tick] => exact .inr (.inl ⟨_, .first rfl⟩)
    | [.tick, .pass] => exact .inr (.inl ⟨_, .low⟩)
    | .tick :: .pass :: .low V :: v => exact key V v
    | .tick :: .pass :: .tops _ :: _ | .tick :: .pass :: .shifts _ :: _ | .tick :: .pass :: .marks _ :: _
    | .tick :: .pass :: .tick :: _ | .tick :: .pass :: .pass :: _ | .tick :: .pass :: .band _ :: _
    | .tick :: .tops _ :: _ | .tick :: .shifts _ :: _ | .tick :: .marks _ :: _ | .tick :: .tick :: _
    | .tick :: .low _ :: _ | .tick :: .band _ :: _
    | .tops _ :: _ | .shifts _ :: _ | .marks _ :: _ | .pass :: _ | .low _ :: _ | .band _ :: _ => left; simp [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, hg']
  · match v with
    | [] => exact .inr (.inl ⟨_, .early rfl⟩)
    | [.pass] => exact .inr (.inl ⟨_, .low⟩)
    | .pass :: .low V :: v => exact key V v
    | .pass :: .tops _ :: _ | .pass :: .shifts _ :: _ | .pass :: .marks _ :: _ | .pass :: .tick :: _
    | .pass :: .pass :: _ | .pass :: .band _ :: _
    | .tops _ :: _ | .shifts _ :: _ | .marks _ :: _ | .tick :: _ | .low _ :: _ | .band _ :: _ => left; simp [tail_eq, bodyShort, bodyLong, afterCount, inDoubt, afterBand, hg']
/-- A view that does not stop is made of closed blocks and a last stretch. -/
theorem tail_split {v : List Reply} (hs : tail Γ gates short w1 e as g v ≠ .stop) :
    ∃ bs h a k, v = bs ++ h ∧ Blocks Γ.setting.B short w1 e as bs k ∧ as[k]? = some a ∧ g + k < gates ∧
      Head Γ.setting.B short (w1 a) (e a) a (g + k) h (tail Γ gates short w1 e as g v) := by
  induction as generalizing g v with
  | nil => exact absurd (tail_nil v) hs
  | cons a more ih =>
    obtain h | ⟨hg, ⟨s, H⟩ | ⟨blk, w, H, rfl⟩⟩ :=
      tail_cons (Γ := Γ) (gates := gates) (short := short) (w1 := w1) (e := e) (a := a) (more := more) (g := g) v
    · exact absurd h hs
    · exact ⟨[], v, a, 0, rfl, .nil _, rfl, hg, by rw [tail_head hg H]; exact H⟩
    · rw [tail_closed w hg H] at hs ⊢
      obtain ⟨bs, h, a', k, rfl, hb, hk, hl, hh⟩ := ih hs
      exact ⟨blk ++ bs, h, a', k + 1, by simp, .cons H hb, by simpa using hk, by omega, by
        rw [show g + (k + 1) = g + 1 + k by omega]; exact hh⟩
theorem blocks_tail {bs h s k} (hb : Blocks Γ.setting.B short w1 e as bs k) (hk : as[k]? = some a) (hl : g + k < gates)
    (H : Head Γ.setting.B short (w1 a) (e a) a (g + k) h s) : tail Γ gates short w1 e as g (bs ++ h) = s := by
  induction hb generalizing g with
  | nil as =>
    match as, hk with
    | _ :: _, hk => obtain rfl : _ = a := by simpa using hk
                    exact tail_head (by simpa using hl) (by simpa using H)
  | @cons a' more blk bs k hc _ ih =>
    rw [List.append_assoc, tail_closed _ (by omega) hc]
    exact ih (by simpa using hk) (by omega) (by rw [show g + 1 + k = g + (k + 1) by omega]; exact H)
theorem closed_unique {B : ℤ} {w : Tops} {e : Vec 6 ℤ} {b b' x x' u : List Reply} (h : Closed B short w e b)
    (h' : Closed B short w e b') (p : b ++ x <+: u) (p' : b' ++ x' <+: u) : b = b' := by
  obtain ⟨y, rfl⟩ := p
  obtain ⟨y', p'⟩ := p'
  cases h <;> cases h' <;> simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.cons.injEq,
    Reply.low.injEq, Reply.band.injEq, List.nil_append] at p' <;> simp_all
/-- Two lists of `k` closed blocks at the start of one view are equal. -/
theorem blocks_unique {B : ℤ} {b b' u : List Reply} {k : ℕ} (h : Blocks B short w1 e as b k) (h' : Blocks B short w1 e as b' k)
    (p : b <+: u) (p' : b' <+: u) : b = b' := by
  induction h generalizing b' u with
  | nil => cases h'; rfl
  | cons hc _ ih =>
    cases h' with
    | cons hc' hb' =>
      obtain rfl := closed_unique hc hc' p p'
      obtain ⟨y, rfl⟩ := p
      rw [ih hb' (List.prefix_append _ y) (by simpa [List.append_assoc] using p')]
theorem blocks_zero {B : ℤ} {b : List Reply} (h : Blocks B short w1 e as b 0) : b = [] := by cases h; rfl
end ExactSeeds.Proof
