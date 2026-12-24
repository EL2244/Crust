import ExactSeeds.Robust.Statement.Schedule
/-! # The steps after the last Mark, view by view

The replies after the last Mark fall into blocks, one for each attempt that closed at the count or at Band, and a last stretch on the
attempt that is being served. Each block takes one gate from the list of free gates. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Common
set_option linter.unusedSimpArgs false

/-- The replies that an attempt takes before Low. -/
def pre (short : Bool) : List Reply := if short then [.pass] else [.tick, .tick, .pass]
/-- The stretch of replies on attempt `a` with gate `g`, and the step that follows it. -/
inductive Head (B : ℤ) (short : Bool) (w : Tops) (e : Vec 6 ℤ) (a g : ℕ) : List Reply → Step → Prop
  | levels : short = false → Head B short w e a g [] (.levels a g)
  | commit : short = false → Head B short w e a g [.tick] (.commit .first a g)
  | first : short = false → Head B short w e a g [.tick, .tick] (.reveal .first a g)
  | early : short = true → Head B short w e a g [] (.reveal .early a g)
  | low : Head B short w e a g (pre short) (.low a g)
  | count (V) : ¬ Shut B w e (lift V) → Head B short w e a g (pre short ++ [.low V]) (.commit .second a g)
  | second (V) : ¬ Shut B w e (lift V) → Head B short w e a g (pre short ++ [.low V, .tick]) (.reveal .second a g)
  | decided (V) : ¬ Shut B w e (lift V) → Decided B w e (lift V) →
      Head B short w e a g (pre short ++ [.low V, .tick, .pass]) (.release a)
  | band (V) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) →
      Head B short w e a g (pre short ++ [.low V, .tick, .pass]) (.band a g (doubt B w e (lift V)))
  | passes (V m) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) → BandPasses B w e (lift V) (lift m) →
      Head B short w e a g (pre short ++ [.low V, .tick, .pass, .band m]) (.commit .third a g)
  | third (V m) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) → BandPasses B w e (lift V) (lift m) →
      Head B short w e a g (pre short ++ [.low V, .tick, .pass, .band m, .tick]) (.reveal .third a g)
  | banded (V m) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) → BandPasses B w e (lift V) (lift m) →
      Head B short w e a g (pre short ++ [.low V, .tick, .pass, .band m, .tick, .pass]) (.release a)
/-- The replies on an attempt that closes at the count or at Band. -/
inductive Closed (B : ℤ) (short : Bool) (w : Tops) (e : Vec 6 ℤ) : List Reply → Prop
  | shut (V) : Shut B w e (lift V) → Closed B short w e (pre short ++ [.low V])
  | band (V m) : ¬ Shut B w e (lift V) → ¬ Decided B w e (lift V) → ¬ BandPasses B w e (lift V) (lift m) →
      Closed B short w e (pre short ++ [.low V, .tick, .pass, .band m])

variable {Γ : Profile}
/-- The gate that check 1 on attempt `a` takes: the first of the list `free` that lies in the slot of the attempt. -/
def pick (r : Request Γ) (free : List ℕ) (a : ℕ) : Option ℕ := free.find? fun g => r.gateSlot g = r.slot a
/-- The replies on the first `k` attempts of a list, each of which took a gate and closed. The second list holds the free gates before
these attempts, and the last list those after them. -/
inductive Blocks (r : Request Γ) (w1 : ℕ → Tops) (e : ℕ → Vec 6 ℤ) : List ℕ → List ℕ → List Reply → ℕ → List ℕ → Prop
  | nil (as free) : Blocks r w1 e as free [] 0 free
  | cons {a g more free blk bs k rest} : pick r free a = some g → Closed Γ.setting.B r.short (w1 a) (e a) blk →
      Blocks r w1 e more (free.erase g) bs k rest → Blocks r w1 e (a :: more) free (blk ++ bs) (k + 1) rest

variable {r : Request Γ} {short : Bool} {w1 : ℕ → Tops} {e : ℕ → Vec 6 ℤ} {a g : ℕ} {more as free rest rest' : List ℕ}

section Body
variable (B : ℤ) (w : Tops) (e : Vec 6 ℤ) (a g : ℕ) (next : List Reply → Step)
/-- The steps after a reply to Band that passes. -/
def afterBand : List Reply → Step
  | [] => .commit .third a g
  | [.tick] => .reveal .third a g
  | [.tick, .pass] => .release a
  | _ => .stop
/-- The steps after the second check, if the count is in doubt. `next` serves the next attempt. -/
def inDoubt (V : Vec 6 Fq) : List Reply → Step
  | [] => .band a g (doubt B w e (lift V))
  | .band m :: v => if BandPasses B w e (lift V) (lift m) then afterBand a g v else next v
  | _ => .stop
/-- The steps after a reply to Low that passes the count. -/
def afterCount (V : Vec 6 Fq) : List Reply → Step
  | [] => .commit .second a g
  | [.tick] => .reveal .second a g
  | .tick :: .pass :: v => if Decided B w e (lift V) then (if v = [] then .release a else .stop) else inDoubt B w e a g next V v
  | _ => .stop
/-- The steps on one attempt in Table 2. -/
def bodyShort : List Reply → Step
  | [] => .reveal .early a g
  | [.pass] => .low a g
  | .pass :: .low V :: v => if Shut B w e (lift V) then next v else afterCount B w e a g next V v
  | _ => .stop
/-- The steps on one attempt in the long schedule. -/
def bodyLong : List Reply → Step
  | [] => .levels a g
  | [.tick] => .commit .first a g
  | [.tick, .tick] => .reveal .first a g
  | [.tick, .tick, .pass] => .low a g
  | .tick :: .tick :: .pass :: .low V :: v => if Shut B w e (lift V) then next v else afterCount B w e a g next V v
  | _ => .stop
theorem afterBand_cases (v) : afterBand a g v = .stop ∨ v = [] ∨ v = [.tick] ∨ v = [.tick, .pass] := by
  unfold afterBand; split <;> simp
theorem inDoubt_cases (V v) : inDoubt B w e a g next V v = .stop ∨ v = [] ∨ ∃ m u, v = .band m :: u := by
  unfold inDoubt; split <;> simp
theorem afterCount_cases (V v) : afterCount B w e a g next V v = .stop ∨ v = [] ∨ v = [.tick] ∨ ∃ u, v = .tick :: .pass :: u := by
  unfold afterCount; split <;> simp
theorem bodyShort_cases (v) : bodyShort B w e a g next v = .stop ∨ v = [] ∨ v = [.pass] ∨ ∃ V u, v = .pass :: .low V :: u := by
  unfold bodyShort; split <;> simp
theorem bodyLong_cases (v) : bodyLong B w e a g next v = .stop ∨ v = [] ∨ v = [.tick] ∨ v = [.tick, .tick] ∨
    v = [.tick, .tick, .pass] ∨ ∃ V u, v = .tick :: .tick :: .pass :: .low V :: u := by
  unfold bodyLong; split <;> simp
end Body
theorem pick_mem (h : pick r free a = some g) : g ∈ free := List.mem_of_find?_eq_some h
theorem pick_slot (h : pick r free a = some g) : r.gateSlot g = r.slot a := by simpa using List.find?_some h
theorem tail_nil (v : List Reply) : r.tail w1 e [] free v = .stop := rfl
theorem tail_eq (v : List Reply) : r.tail w1 e (a :: more) free v = match pick r free a with
    | none => .stop
    | some g => if r.short then bodyShort Γ.setting.B (w1 a) (e a) a g (r.tail w1 e more (free.erase g)) v
      else bodyLong Γ.setting.B (w1 a) (e a) a g (r.tail w1 e more (free.erase g)) v := rfl
theorem tail_none (h : pick r free a = none) (v : List Reply) : r.tail w1 e (a :: more) free v = .stop := by rw [tail_eq, h]
theorem tail_some (h : pick r free a = some g) (v : List Reply) : r.tail w1 e (a :: more) free v =
    if r.short then bodyShort Γ.setting.B (w1 a) (e a) a g (r.tail w1 e more (free.erase g)) v
    else bodyLong Γ.setting.B (w1 a) (e a) a g (r.tail w1 e more (free.erase g)) v := by rw [tail_eq, h]
theorem tail_head {h s} (hg : pick r free a = some g) (H : Head Γ.setting.B r.short (w1 a) (e a) a g h s) :
    r.tail w1 e (a :: more) free h = s := by
  rw [tail_some hg]
  generalize r.short = short at H ⊢
  cases H <;> cases short <;> simp_all [bodyShort, bodyLong, afterCount, inDoubt, afterBand, pre]
theorem tail_closed {blk} (w : List Reply) (hg : pick r free a = some g) (H : Closed Γ.setting.B r.short (w1 a) (e a) blk) :
    r.tail w1 e (a :: more) free (blk ++ w) = r.tail w1 e more (free.erase g) w := by
  rw [tail_some hg]
  generalize r.short = short at H ⊢
  cases H <;> cases short <;> simp_all [bodyShort, bodyLong, afterCount, inDoubt, afterBand, pre]
/-- After the reply to Low, a view stops, stays on the attempt, or hands over to the next. -/
theorem after_low {B w e next} (V : Vec 6 Fq) (v : List Reply) :
    (if Shut B w e (lift V) then next v else afterCount B w e a g next V v) = .stop ∨
      (∃ s, Head B short w e a g (pre short ++ .low V :: v) s) ∨
      ∃ blk u, Closed B short w e blk ∧ pre short ++ .low V :: v = blk ++ u := by
  by_cases h1 : Shut B w e (lift V)
  · exact .inr (.inr ⟨_, v, .shut V h1, by simp⟩)
  rw [if_neg h1]
  obtain h | rfl | rfl | ⟨v, rfl⟩ := afterCount_cases B w e a g next V v
  · exact .inl h
  · exact .inr (.inl ⟨_, .count V h1⟩)
  · exact .inr (.inl ⟨_, .second V h1⟩)
  by_cases h2 : Decided B w e (lift V)
  · match v with
    | [] => exact .inr (.inl ⟨_, .decided V h1 h2⟩)
    | _ :: _ => left; simp [afterCount, h2]
  obtain h | rfl | ⟨m, v, rfl⟩ := inDoubt_cases B w e a g next V v
  · left; simp [afterCount, h2, h]
  · exact .inr (.inl ⟨_, .band V h1 h2⟩)
  by_cases h3 : BandPasses B w e (lift V) (lift m)
  swap
  · exact .inr (.inr ⟨_, v, .band V m h1 h2 h3, by simp⟩)
  obtain h | rfl | rfl | rfl := afterBand_cases a g v
  · left; simp [afterCount, inDoubt, h2, h3, h]
  · exact .inr (.inl ⟨_, .passes V m h1 h2 h3⟩)
  · exact .inr (.inl ⟨_, .third V m h1 h2 h3⟩)
  · exact .inr (.inl ⟨_, .banded V m h1 h2 h3⟩)
theorem tail_cons (v : List Reply) : r.tail w1 e (a :: more) free v = .stop ∨ ∃ g, pick r free a = some g ∧
    ((∃ s, Head Γ.setting.B r.short (w1 a) (e a) a g v s) ∨
      ∃ blk w, Closed Γ.setting.B r.short (w1 a) (e a) blk ∧ v = blk ++ w) := by
  rcases hg : pick r free a with _ | g
  · exact .inl (tail_none hg v)
  rw [tail_some hg]
  refine Or.imp_right (fun h => ⟨g, rfl, h⟩) ?_
  generalize r.tail w1 e more (free.erase g) = next
  generalize r.short = short
  cases short
  · obtain h | rfl | rfl | rfl | rfl | ⟨V, v, rfl⟩ := bodyLong_cases Γ.setting.B (w1 a) (e a) a g next v
    · exact .inl h
    · exact .inr (.inl ⟨_, .levels rfl⟩)
    · exact .inr (.inl ⟨_, .commit rfl⟩)
    · exact .inr (.inl ⟨_, .first rfl⟩)
    · exact .inr (.inl ⟨_, .low⟩)
    · exact after_low (short := false) V v
  · obtain h | rfl | rfl | ⟨V, v, rfl⟩ := bodyShort_cases Γ.setting.B (w1 a) (e a) a g next v
    · exact .inl h
    · exact .inr (.inl ⟨_, .early rfl⟩)
    · exact .inr (.inl ⟨_, .low⟩)
    · exact after_low (short := true) V v
/-- A view that does not stop is made of closed blocks and a last stretch. -/
theorem tail_split {v : List Reply} (hs : r.tail w1 e as free v ≠ .stop) :
    ∃ bs h a g k rest, v = bs ++ h ∧ Blocks r w1 e as free bs k rest ∧ as[k]? = some a ∧ pick r rest a = some g ∧
      Head Γ.setting.B r.short (w1 a) (e a) a g h (r.tail w1 e as free v) := by
  induction as generalizing free v with
  | nil => exact absurd (tail_nil v) hs
  | cons a more ih =>
    obtain h | ⟨g, hg, ⟨s, H⟩ | ⟨blk, w, H, rfl⟩⟩ := tail_cons (r := r) (w1 := w1) (e := e) (a := a) (more := more) (free := free) v
    · exact absurd h hs
    · exact ⟨[], v, a, g, 0, free, rfl, .nil _ _, rfl, hg, by rw [tail_head hg H]; exact H⟩
    · rw [tail_closed w hg H] at hs ⊢
      obtain ⟨bs, h, a', g', k, rest, rfl, hb, hk, hl, hh⟩ := ih hs
      exact ⟨blk ++ bs, h, a', g', k + 1, rest, by simp, .cons hg H hb, by simpa using hk, hl, hh⟩
/-- After closed blocks the steps are those on the attempts that are left, with the gates that are left. -/
theorem Blocks.drop {bs k} (hb : Blocks r w1 e as free bs k rest) (v : List Reply) :
    r.tail w1 e as free (bs ++ v) = r.tail w1 e (as.drop k) rest v := by
  induction hb with
  | nil => rfl
  | cons hg hc _ ih => rw [List.append_assoc, tail_closed _ hg hc, ih, List.drop_succ_cons]
theorem blocks_tail {bs h s k} (hb : Blocks r w1 e as free bs k rest) (hk : as[k]? = some a) (hg : pick r rest a = some g)
    (H : Head Γ.setting.B r.short (w1 a) (e a) a g h s) : r.tail w1 e as free (bs ++ h) = s := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  rw [hb.drop, List.drop_eq_getElem_cons l, tail_head hg H]
/-- One more closed block. -/
theorem Blocks.snoc {bs blk k} (hb : Blocks r w1 e as free bs k rest) (hk : as[k]? = some a) (hg : pick r rest a = some g)
    (H : Closed Γ.setting.B r.short (w1 a) (e a) blk) : Blocks r w1 e as free (bs ++ blk) (k + 1) (rest.erase g) := by
  induction hb with
  | nil as free =>
    match as, hk with
    | _ :: _, hk =>
      obtain rfl : _ = a := by simpa using hk
      simpa using Blocks.cons hg H (.nil _ _)
  | cons hg' hc _ ih => rw [List.append_assoc]; exact .cons hg' hc (ih (by simpa using hk) hg)
/-- The first step on an attempt, or a stop. -/
theorem tail_start : r.tail w1 e as free [] = .stop ∨ ∃ a g, r.tail w1 e as free [] = .levels a g ∨
    r.tail w1 e as free [] = .reveal .early a g := by
  rcases as with _ | ⟨a, more⟩
  · exact .inl rfl
  rcases hg : pick r free a with _ | g
  · exact .inl (tail_none hg _)
  rw [tail_some hg]
  split
  exacts [.inr ⟨a, g, .inr rfl⟩, .inr ⟨a, g, .inl rfl⟩]
theorem Blocks.sublist {bs k} (hb : Blocks r w1 e as free bs k rest) : rest.Sublist free := by
  induction hb with
  | nil => exact .refl _
  | cons _ _ _ ih => exact ih.trans List.erase_sublist
theorem closed_unique {B : ℤ} {w : Tops} {e : Vec 6 ℤ} {b b' x x' u : List Reply} (h : Closed B short w e b)
    (h' : Closed B short w e b') (p : b ++ x <+: u) (p' : b' ++ x' <+: u) : b = b' := by
  obtain ⟨y, rfl⟩ := p
  obtain ⟨y', p'⟩ := p'
  cases h <;> cases h' <;> simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.cons.injEq,
    Reply.low.injEq, Reply.band.injEq, List.nil_append] at p' <;> simp_all
/-- A stretch that is followed by a step on its attempt holds no closed block. -/
theorem Head.not_closed {B : ℤ} {w : Tops} {e : Vec 6 ℤ} {h b s} (H : Head B short w e a g h s) (c : Closed B short w e b) :
    ¬ b <+: h := by
  rintro ⟨y, p⟩
  cases H <;> cases c <;> cases short <;> simp_all [pre]
/-- Two lists of `k` closed blocks at the start of one view are equal, and leave the same gates. -/
theorem blocks_unique {b b' u : List Reply} {k : ℕ} (h : Blocks r w1 e as free b k rest) (h' : Blocks r w1 e as free b' k rest')
    (p : b <+: u) (p' : b' <+: u) : b = b' ∧ rest = rest' := by
  induction h generalizing b' u with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | cons hg hc _ ih =>
    cases h' with
    | cons hg' hc' hb' =>
      obtain rfl := closed_unique hc hc' p p'
      obtain rfl := Option.some.inj (hg.symm.trans hg')
      obtain ⟨y, rfl⟩ := p
      obtain ⟨rfl, rfl⟩ := ih hb' (List.prefix_append _ y) (by simpa [List.append_assoc] using p')
      exact ⟨rfl, rfl⟩
/-- A gate that an attempt has taken is not free for a later attempt, and the earlier attempt has closed. -/
theorem blocks_later {b b' u : List Reply} {k k' : ℕ} (h : Blocks r w1 e as free b k rest) (h' : Blocks r w1 e as free b' k' rest')
    (p : b <+: u) (p' : b' <+: u) (nd : free.Nodup) (lt : k < k') (hk : as[k]? = some a) (hg : pick r rest a = some g) :
    g ∉ rest' ∧ ∃ blk, Closed Γ.setting.B r.short (w1 a) (e a) blk ∧ b ++ blk <+: b' := by
  induction h generalizing b' u k' with
  | nil =>
    cases h' with
    | nil => omega
    | cons hg' hc' hb' =>
      obtain rfl : _ = a := by simpa using hk
      obtain rfl := Option.some.inj (hg.symm.trans hg')
      exact ⟨fun m => nd.not_mem_erase (hb'.sublist.subset m), _, hc', by simp⟩
  | cons hg₀ hc _ ih =>
    cases h' with
    | nil => omega
    | cons hg' hc' hb' =>
      obtain rfl := closed_unique hc hc' p p'
      obtain rfl := Option.some.inj (hg₀.symm.trans hg')
      obtain ⟨y, rfl⟩ := p
      obtain ⟨n, blk, c, q⟩ := ih hb' (List.prefix_append _ y) (by simpa [List.append_assoc] using p') (nd.erase _) (by omega)
        (by simpa using hk) hg
      exact ⟨n, blk, c, by simpa [List.append_assoc] using q⟩
theorem blocks_zero {b : List Reply} (h : Blocks r w1 e as free b 0 rest) : b = [] ∧ rest = free := by cases h; exact ⟨rfl, rfl⟩
end ExactSeeds.Robust.Proof
