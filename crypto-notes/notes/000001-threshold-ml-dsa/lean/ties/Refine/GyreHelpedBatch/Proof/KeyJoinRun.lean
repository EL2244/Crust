import Refine.GyreHelpedBatch.Statement.KeyJoin
import Refine.GyreHelpedBatch.Proof.IsPlan
import Refine.GyreHelpedBatch.Proof.SoundRun
import Refine.GyreHelpedBatch.Proof.EngineRead
/-! # The cases of a helper's round in key generation, and what later rounds keep -/
noncomputable section
namespace Refine.GyreHelpedBatch.KeyJoin
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open gyre_helped.wire (Abort)

variable {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} {w : Member} {j : Fin w.c.M} {y y' : Party w.c} {b r : Bytes}

/-- The state after a sealed list. -/
def sealedAs (O : Oracles) (w : Member) (y : Party w.c) (n : ℕ) (L : Fin w.c.M → List Fq) : Party w.c :=
  let ps := polysOf w.c.M n L
  let y' := (y.absorb O w ((ofFn L).flatMap three)).after w [.sealed ps]
  if y.seals w = 0 then { y' with rho := Key.rhoOf (Key.atZero 32 ps) } else { y' with t := Key.atZero (6 * 256) ps }
theorem hears (h : y.hear O w j b = .ok y') :
    (∃ v k L, y.node O w j = .list v k ∧ readLists w.c.M v.length b = some L ∧ L j = v.map (·.1) ∧ Party.Fit w v L ∧
      y' = (y.absorb O w b).after w [.listed (polysOf w.c.M v.length L)]) ∨
    (∃ k d, y.node O w j = .echo k ∧ y' = Party.after w { y with dg := d } [.echoed]) ∨
    ∃ v k L τ, y.node O w j = .sealed v k ∧ readDelivery (fun _ => v.length) b = some (L, τ) ∧ L j = v.map (·.1) ∧ Party.Fit w v L ∧
      y' = sealedAs O w y v.length L := by
  unfold Party.hear at h
  split at h
  · rename_i v k e
    split at h
    · rename_i L eL
      split_ifs at h with h1 h2
      cases h
      exact .inl ⟨v, k, L, e, eL, not_not.1 h1, h2, rfl⟩
    · cases h
  · rename_i k e
    cases e1 : y.unsealed O w j 4 [] b with
    | error _ => rw [e1] at h; cases h
    | ok x =>
      rw [e1] at h
      obtain ⟨d, ed⟩ := unsealed_ok e1
      cases h
      exact .inr (.inl ⟨k, d, e, congrArg (Party.after w · [.echoed]) ed⟩)
  · rename_i v k e
    unfold Party.unsealed at h
    rw [List.length_map] at h
    split at h
    · rename_i L τ eL
      by_cases h1 : L j = v.map (·.1) ∧ ∀ a, a ≠ j → τ a = y.mac O w a w.me (y.seals w) y.dg (three (L a))
      · rw [if_pos h1] at h
        by_cases h2 : Party.Fit w v L
        · exact .inr (.inr ⟨v, k, L, τ, e, eL, h1.1, h2, (Except.ok.inj ((if_pos h2).symm.trans h)).symm⟩)
        · cases (if_neg h2).symm.trans h
      · rw [if_neg h1] at h
        cases h
    · cases h
  · cases h
theorem tosses (y : Party w.c) : (∃ t k c, y.node O w j = .coin t k ∧ y.toss O w j = y.after w [.coin c]) ∨ y.toss O w j = y := by
  unfold Party.toss
  split
  · exact .inl ⟨_, _, _, ‹_›, rfl⟩
  · exact .inr rfl
theorem speaks (h : y.speak O w j = .ok (r, y')) :
    (∃ v k, y.node O w j = .list v k ∧ r = 19 :: wire (v.map (·.1)) ∧ y' = y) ∨
    (∃ k, y.node O w j = .echo k ∧ r = 20 :: wire [] ++ y.macs O w 4 y.dg (three []) ∧ y' = y) ∨
    (∃ v k, y.node O w j = .sealed v k ∧ (y.seals w = 1 → expand y.rho ≠ none) ∧
      r = 20 :: wire (v.map (·.1)) ++ y.macs O w (y.seals w) y.dg (three (v.map (·.1))) ∧ y' = y) ∨
    ∃ a c k, y.node O w j = .deal a c k ∧
      y' = { y with phase := .products, two := ((Helper.new _).round O (y.second O w j) (y.second O w j).task).2 } := by
  unfold Party.speak at h
  dsimp only at h
  split at h
  · cases h; exact .inl ⟨_, _, ‹_›, rfl, rfl⟩
  · cases h; exact .inr (.inl ⟨_, ‹_›, rfl, rfl⟩)
  · split_ifs at h with c
    cases h
    exact .inr (.inr (.inl ⟨_, _, ‹_›, fun a e => c ⟨a, e⟩, rfl, rfl⟩))
  · obtain ⟨r, _, e⟩ := relay_ok h
    cases e
    exact .inr (.inr (.inr ⟨_, _, _, ‹_›, rfl⟩))
  · cases h

/-- The ways in which a helper's round ends. -/
inductive Turn (O : Oracles) (w : Member) (j : Fin w.c.M) (y : Party w.c) (b : Bytes) : Except Abort Bytes × Party w.c → Prop
  | same (e : Abort) : y.phase = .done ∨ y.phase = .failed → Turn O w j y b (.error e, y)
  | fails (e : Abort) : Turn O w j y b (.error e, { y with phase := .failed })
  | early (r : Bytes) (ph : Phase) (lk : Linking) (la rk : ℕ → Bytes) : y.phase = .start ∨ y.phase = .keys ∨ y.phase = .ciphers → ph = .keys ∨ ph = .ciphers ∨ ph = .deals →
      Turn O w j y b (.ok r, { y with phase := ph, link := lk, lasting := la, runKey := rk })
  | deals (r : Bytes) (g : ℕ → List Fq) : y.phase = .deals →
      Turn O w j y b (.ok r, { y with phase := .circuit, got := g, one := ((Helper.new _).round O (y.first O w j) (y.first O w j).task).2 })
  | one (r : Bytes) : y.phase = .circuit → Turn O w j y b (.ok r, { y with one := (y.one.round O (y.first O w j) b).2 })
  | drawn (r r₁ : Bytes) (y' : Party w.c) : y.phase = .circuit → (y.one.round O (y.first O w j) b).1 = .ok r₁ → (y.one.round O (y.first O w j) b).2.stage = .passed →
      Party.speak O w (Party.absorb O w { y with phase := .middle, one := (y.one.round O (y.first O w j) b).2 }
        (y.one.round O (y.first O w j) b).2.dg) j = .ok (r, y') → Turn O w j y b (.ok r, y')
  | middle (r : Bytes) (y₁ y' : Party w.c) : y.phase = .middle → y.hear O w j b = .ok y₁ → (y₁.toss O w j).speak O w j = .ok (r, y') → Turn O w j y b (.ok r, y')
  | two (r : Bytes) : y.phase = .products → Turn O w j y b (.ok r, { y with two := (y.two.round O (y.second O w j) b).2 })
  | finish : y.phase = .products → (y.two.round O (y.second O w j) b).2.stage = .passed →
      Turn O w j y b (.ok (Party.finish O w { y with two := (y.two.round O (y.second O w j) b).2 } j).1,
        (Party.finish O w { y with two := (y.two.round O (y.second O w j) b).2 } j).2)
  | ends : y.phase = .final → Turn O w j y b (.ok [], { y with phase := .done })
theorem helps_turn {z} (hp : y.phase = .deals ∨ y.phase = .circuit ∨ y.phase = .middle ∨ y.phase = .products ∨ y.phase = .final)
    (h : y.helps O w j b = .ok z) : Turn O w j y b (.ok z.1, z.2) := by
  unfold Party.helps at h
  rcases hp with hp | hp | hp | hp | hp <;> rw [hp] at h <;> dsimp only at h
  · split at h
    · obtain ⟨r, _, e⟩ := relay_ok h
      cases e
      exact .deals _ _ hp
    · cases h
  · obtain ⟨r, e1, e⟩ := relay_ok h
    split_ifs at e with c
    · exact .drawn _ _ _ hp e1 c e
    · cases e
      have := Turn.one (O := O) (j := j) (b := b) r hp
      rwa [hp] at this
  · cases e : y.hear O w j b with
    | error _ => rw [e] at h; cases h
    | ok y₁ => rw [e] at h; exact .middle _ _ _ hp e h
  · obtain ⟨r, e1, e⟩ := relay_ok h
    split_ifs at e with c <;> cases e
    · have := Turn.finish (O := O) (j := j) (b := b) hp c
      rwa [hp] at this
    · have := Turn.two (O := O) (j := j) (b := b) r hp
      rwa [hp] at this
  · split_ifs at h
    cases h
    exact .ends hp
theorem turn (hj : j.val = w.me) (K : Kem) (y : Party w.c) (b : Bytes) : Turn O w j y b (y.round O K w b) := by
  have hm : w.me < w.c.M := hj ▸ j.2
  obtain rfl : j = ⟨w.me, hm⟩ := Fin.ext hj
  have help (hp : y.phase = .deals ∨ y.phase = .circuit ∨ y.phase = .middle ∨ y.phase = .products ∨ y.phase = .final) :
      Turn O w ⟨w.me, hm⟩ y b (match y.helps O w ⟨w.me, hm⟩ b with
      | .ok x => (Except.ok x.1, x.2)
      | .error e => ((.error e : Except Abort Bytes), { y with phase := .failed })) := by
    split
    · rename_i e; exact helps_turn hp e
    · exact .fails _
  unfold Party.round
  cases hp : y.phase <;> simp only [dif_pos hm, if_pos hm]
  case done => exact .same _ (.inl hp)
  case failed => exact .same _ (.inr hp)
  case deals => exact help (.inl hp)
  case circuit => exact help (.inr (.inl hp))
  case middle => exact help (.inr (.inr (.inl hp)))
  case products => exact help (.inr (.inr (.inr (.inl hp))))
  case final => exact help (.inr (.inr (.inr (.inr hp))))
  · split_ifs
    · cases y.link.first O K
      · exact .fails _
      · exact .early _ _ _ _ _ (.inl hp) (.inl rfl)
    · exact .fails _
  · cases y.link.second O K b
    · exact .fails _
    · exact .early _ _ _ _ _ (.inr (.inl hp)) (.inr (.inl rfl))
  · cases y.link.third O K b
    · exact .fails _
    · exact .early _ _ _ _ _ (.inr (.inr hp)) (.inr (.inr rfl))

/-- What the steps between the batches leave alone. -/
structure Still (y y' : Party w.c) : Prop where
  (phase : y'.phase = y.phase) (one : y'.one = y.one) (two : y'.two = y.two) (runKey : y'.runKey = y.runKey) (got : y'.got = y.got)
  (kid : y'.kid = y.kid)
theorem hear_still (h : y.hear O w j b = .ok y') : Still y y' := by
  rcases hears h with ⟨_, _, _, -, -, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold sealedAs; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem toss_still (y : Party w.c) : Still y (y.toss O w j) ∧ (y.toss O w j).rho = y.rho ∧ (y.toss O w j).t = y.t ∧
    (y.toss O w j).seals w = y.seals w := by
  rcases tosses (O := O) (j := j) y with ⟨_, _, _, -, e⟩ | e <;> rw [e]
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by rw [seals_after]; rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
theorem spoken (h : y.speak O w j = .ok (r, y')) : y' = y ∨
    y' = { y with phase := .products, two := ((Helper.new _).round O (y.second O w j) (y.second O w j).task).2 } := by
  rcases speaks h with ⟨_, _, -, -, e⟩ | ⟨_, -, -, e⟩ | ⟨_, _, -, -, -, e⟩ | ⟨_, _, _, -, e⟩
  exacts [.inl e, .inl e, .inl e, .inr e]
theorem after_snoc' (l : List Bytes) : w.after O K raw (l ++ [b]) = ((w.after O K raw l).round O K w b).2 := by simp [Member.after]
theorem first_eq (h : y'.runKey = y.runKey) : y'.first O w j = y.first O w j := by unfold Party.first Party.batch; rw [h]
theorem drawn_eq (h : y'.runKey = y.runKey) (h' : y'.one = y.one) : y'.drawn O w j = y.drawn O w j := by
  unfold Party.drawn; rw [first_eq h, h']

/-! ## The batches -/
def Early (y : Party w.c) : Prop := y.phase = .start ∨ y.phase = .keys ∨ y.phase = .ciphers ∨ y.phase = .deals
structure Fed (O : Oracles) (w : Member) (j : Fin w.c.M) (l : List Bytes) (y : Party w.c) : Prop where
  new1 : Early y → y.one = .new _
  new2 : Early y ∨ y.phase = .circuit ∨ y.phase = .middle → y.two = .new _
  one : ∃ l₁, l₁.Sublist ((y.first O w j).task :: l) ∧ y.one = (y.first O w j).after O l₁
  two : ∃ l₂, l₂.Sublist ((y.second O w j).task :: l) ∧ y.two = (y.second O w j).after O l₂
  pass1 : y.phase = .middle ∨ y.phase = .products ∨ y.phase = .final ∨ y.phase = .done → y.one.stage = .passed
  pass2 : y.phase = .final ∨ y.phase = .done → y.two.stage = .passed
theorem grow {t : Bytes} {m l : List Bytes} (h : m.Sublist (t :: l)) : m.Sublist (t :: (l ++ [b])) :=
  h.trans (List.sublist_append_left (t :: l) [b])
theorem Fed.spoken {l} (hs : y.speak O w j = .ok (r, y')) (hp : y.phase = .middle) (h : Fed O w j l y) : Fed O w j l y' := by
  rcases KeyJoin.spoken hs with rfl | rfl
  · exact h
  · exact ⟨by simp [Early], by simp [Early], h.one, ⟨[_], by simp [Party.second, Party.batch], rfl⟩, fun _ => h.pass1 (.inl hp), by simp⟩
theorem Fed.still {l} (h : Fed O w j l y) (hp : y.phase = .middle) (s : Still y y') : Fed O w j (l ++ [b]) y' := by
  have e := h.new2 (.inr (.inr hp))
  obtain ⟨l₁, a, c⟩ := h.one
  exact ⟨by simp [Early, s.phase, hp], fun _ => s.two.trans e, ⟨l₁, by rw [first_eq s.runKey]; exact grow a, by rw [first_eq s.runKey, s.one, c]⟩,
    ⟨[], List.nil_sublist _, s.two.trans e⟩, fun _ => s.one ▸ h.pass1 (.inl hp), by simp [s.phase, hp]⟩
theorem Fed.turn {l z} (h : Fed O w j l y) (t : Turn O w j y b z) : Fed O w j (l ++ [b]) z.2 := by
  obtain ⟨l₁, a₁, c₁⟩ := h.one
  obtain ⟨l₂, a₂, c₂⟩ := h.two
  have more1 : ∃ m, m.Sublist ((y.first O w j).task :: (l ++ [b])) ∧ (y.one.round O (y.first O w j) b).2 = (y.first O w j).after O m :=
    ⟨l₁ ++ [b], a₁.append (.refl _), by rw [after_snoc, ← c₁]⟩
  have more2 : ∃ m, m.Sublist ((y.second O w j).task :: (l ++ [b])) ∧ (y.two.round O (y.second O w j) b).2 = (y.second O w j).after O m :=
    ⟨l₂ ++ [b], a₂.append (.refl _), by rw [after_snoc, ← c₂]⟩
  cases t with
  | same e hp => exact ⟨h.new1, h.new2, ⟨l₁, grow a₁, c₁⟩, ⟨l₂, grow a₂, c₂⟩, h.pass1, h.pass2⟩
  | fails e => exact ⟨by simp [Early], by simp [Early], ⟨l₁, grow a₁, c₁⟩, ⟨l₂, grow a₂, c₂⟩, by simp, by simp⟩
  | early r ph lk la rk hp hq =>
    have e : Early y := by unfold Early; tauto
    exact ⟨fun _ => h.new1 e, fun _ => h.new2 (.inl e), ⟨[], List.nil_sublist _, h.new1 e⟩, ⟨[], List.nil_sublist _, h.new2 (.inl e)⟩,
      by rcases hq with rfl | rfl | rfl <;> simp, by rcases hq with rfl | rfl | rfl <;> simp⟩
  | deals r g hp =>
    have e : Early y := by unfold Early; tauto
    exact ⟨by simp [Early], fun _ => h.new2 (.inl e), ⟨[_], by simp [Party.first, Party.batch], rfl⟩, ⟨[], List.nil_sublist _, h.new2 (.inl e)⟩,
      by simp, by simp⟩
  | one r hp =>
    have e := h.new2 (.inr (.inl hp))
    exact ⟨by simp [Early, hp], fun _ => e, more1, ⟨[], List.nil_sublist _, e⟩, by simp [hp], by simp [hp]⟩
  | drawn r r₁ y' hp _ c s =>
    have e := h.new2 (.inr (.inl hp))
    refine Fed.spoken s rfl ?_
    exact ⟨by simp [Early, Party.absorb], fun _ => e, more1, ⟨[], List.nil_sublist _, e⟩, fun _ => c, by simp [Party.absorb]⟩
  | middle r y₁ y' hp e s =>
    have s1 := hear_still e
    have s2 := (toss_still (O := O) (j := j) y₁).1
    exact Fed.spoken s (s2.1.trans (s1.1.trans hp))
      (h.still hp ⟨s2.1.trans s1.1, s2.2.trans s1.2, s2.3.trans s1.3, s2.4.trans s1.4, s2.5.trans s1.5, s2.6.trans s1.6⟩)
  | two r hp => exact ⟨by simp [Early, hp], by simp [Early, hp], ⟨l₁, grow a₁, c₁⟩, more2, fun _ => h.pass1 (by simp [hp]), by simp [hp]⟩
  | finish hp c => exact ⟨by simp [Early, Party.finish], by simp [Early, Party.finish], ⟨l₁, grow a₁, c₁⟩, more2,
      fun _ => h.pass1 (by simp [hp]), fun _ => c⟩
  | ends hp => exact ⟨by simp [Early], by simp [Early], ⟨l₁, grow a₁, c₁⟩, ⟨l₂, grow a₂, c₂⟩, fun _ => h.pass1 (by simp [hp]),
      fun _ => h.pass2 (.inl hp)⟩
theorem fed (hj : j.val = w.me) (l : List Bytes) : Fed O w j l (w.after O K raw l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, ⟨[], List.nil_sublist _, rfl⟩, ⟨[], List.nil_sublist _, rfl⟩,
      by simp [Member.after, Member.start], by simp [Member.after, Member.start]⟩
  | append_singleton l b ih => rw [after_snoc']; exact ih.turn (turn hj K _ b)
theorem batches_hold : Batches := fun _ _ _ _ l _ hj =>
  have h := fed hj l
  ⟨h.one, h.two, fun p => ⟨h.pass1 (.inr (.inr p)), h.pass2 p⟩⟩

/-! ## What later rounds keep -/
def Past3 (y : Party w.c) : Prop := y.phase = .final ∨ y.phase = .done ∨ y.phase = .failed
def Past2 (y : Party w.c) : Prop := y.phase = .products ∨ Past3 y
def Past1 (y : Party w.c) : Prop := y.phase = .middle ∨ Past2 y
structure Later (y y' : Party w.c) : Prop where
  one : Past1 y → Past1 y' ∧ y'.one = y.one ∧ y'.runKey = y.runKey
  key : Past2 y → Past2 y' ∧ y'.rho = y.rho ∧ y'.t = y.t
  kid : Past3 y → Past3 y' ∧ y'.kid = y.kid
theorem Turn.later {z} (t : Turn O w j y b z) : Later y z.2 := by
  cases t with
  | same e hp => exact ⟨fun h => ⟨h, rfl, rfl⟩, fun h => ⟨h, rfl, rfl⟩, fun h => ⟨h, rfl⟩⟩
  | fails e => exact ⟨by simp [Past1, Past2, Past3], by simp [Past2, Past3], by simp [Past3]⟩
  | early r ph lk la rk hp hq => rcases hp with hp | hp | hp <;> exact ⟨by simp [Past1, Past2, Past3, hp], by simp [Past2, Past3, hp], by simp [Past3, hp]⟩
  | middle r y₁ y' hp e s =>
    have s1 := hear_still e
    have s2 := (toss_still (O := O) (j := j) y₁).1
    refine ⟨fun _ => ?_, by simp [Past2, Past3, hp], by simp [Past3, hp]⟩
    rcases spoken s with rfl | rfl
    · exact ⟨.inl (s2.1.trans (s1.1.trans hp)), s2.2.trans s1.2, s2.4.trans s1.4⟩
    · exact ⟨.inr (.inl rfl), s2.2.trans s1.2, s2.4.trans s1.4⟩
  | finish hp c => exact ⟨fun _ => ⟨.inr (.inr (.inl rfl)), rfl, rfl⟩, fun _ => ⟨.inr (.inl rfl), rfl, rfl⟩, by simp [Past3, hp]⟩
  | deals r g hp | one r hp | drawn r r₁ y' hp | two r hp | ends hp =>
    exact ⟨by simp [Past1, Past2, Past3, hp], by simp [Past2, Past3, hp], by simp [Past3, hp]⟩
theorem later (hj : j.val = w.me) {m l : List Bytes} (h : m <+: l) : Later (w.after O K raw m) (w.after O K raw l) := by
  obtain ⟨Z, rfl⟩ := h
  induction Z using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact ⟨fun h => ⟨h, rfl, rfl⟩, fun h => ⟨h, rfl, rfl⟩, fun h => ⟨h, rfl⟩⟩
  | append_singleton Z b ih =>
    rw [← List.append_assoc, after_snoc']
    have t := (turn (O := O) hj K (w.after O K raw (m ++ Z)) b).later
    exact ⟨fun h => let ⟨a, b, c⟩ := ih.one h; let ⟨a', b', c'⟩ := t.one a; ⟨a', b'.trans b, c'.trans c⟩,
      fun h => let ⟨a, b, c⟩ := ih.key h; let ⟨a', b', c'⟩ := t.key a; ⟨a', b'.trans b, c'.trans c⟩,
      fun h => let ⟨a, b⟩ := ih.kid h; let ⟨a', b'⟩ := t.kid a; ⟨a', b'.trans b⟩⟩
end Refine.GyreHelpedBatch.KeyJoin
