import SeedEngine.Specified.Proof.ClockBase
import SeedEngine.Specified.Proof.ClockDecode
import SeedEngine.Keyed.Proof.Values
/-! The run of the honest parties with the reads under veiled keys as calls for a value and for what time shows. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming Keyed Keyed.Proof
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

variable (S) in
/-- Answers of the hash, and a value with what time shows. -/
abbrev ClockPairs : G.Hash ⊕ G.Program × G.Use → Type := Two (Hash.Ans G) fun y => Use.Ans G y.2 × S.Shown
variable (S) in
/-- Programs that make these calls. -/
abbrev ClockValued := Prog (G.Hash ⊕ G.Program × G.Use) (ClockPairs S)

section Defs
variable (X : G.Profile) (C : Finset G.Sets) (g : S.long.Streams)

/-- The value under a label and what time shows of its stream. -/
def clockPair (o : Option S.long.Named) (P : G.Program) (u : G.Use) : ClockValued S (Use.Ans G u × S.Shown) :=
  if u.key ∈ hiddenKeys {G.plus} ∧ o.isSome then call (R := ClockPairs S) (.inr (P, u))
  else pure (S.read P u (lowRaws C g o u), S.shown P u (lowRaws C g o u))

/-- The calls of a party. -/
def clockRoute (o : Option S.long.Named) : (c : G.Ask) → ClockValued S (Ask.Ans G c)
  | .inl z => call (R := ClockPairs S) (.inl z)
  | .inr (_, P, u) => Prod.fst <$> clockPair C g o P u

/-- The call for time. -/
def clockLook (o : Option S.long.Named) (t : Option (Stage G)) (i : G.H) (u : G.Use) : ClockValued S (Option S.Shown) :=
  match t with
  | some t => if t.Due i u then (fun a => some a.2) <$> clockPair C g o t.prog u else pure none
  | none => pure none

/-- The honest parties. -/
def clockOpened : (c : ClockCall S) → G.Real × Option S.long.Named → ClockValued S (ClockAns S c × G.Real × Option S.long.Named)
  | .inl (.run (.fix _)), s => pure ((), s)
  | .inl (.run c), s => (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (clockRoute C g s.2)
  | .inl (.fix k), s => pure ((), realMark s.1, some (s.2.getD k))
  | .inl (.read a x), s => pure (if a ∈ hiddenKeys C then some (g (.inr (a, x))) else none, s)
  | .inr (i, n, u), s => (·, s) <$> clockLook C g s.2 (realStage s.1 i n) i u

/-- The whole run. -/
def clockVeiled (B : ClockHolder S α) : ClockValued S α := Prod.fst <$> B.serve (clockOpened X C g) (.first (Classical.arbitrary _), none)
end Defs

variable {X : G.Profile} {C : Finset G.Sets} (g : S.long.Streams)

theorem clockOpened_run {c : G.Call} (hc : ¬ IsFix c) (s : G.Real × Option S.long.Named) :
    clockOpened X C g (.inl (.run c)) s = (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (clockRoute C g s.2) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

theorem clockOpened_keeps (c : ClockCall S) (s : G.Real × Option S.long.Named) (hs : Inv X s.1 ∧ s.2.isSome = s.1.known.isSome) :
    Common.Leaves (fun r => Inv X r.2.1 ∧ r.2.2.isSome = r.2.1.known.isSome) (clockOpened X C g c s) := by
  rcases c with (c | k | ⟨a, x⟩) | ⟨i, n, u⟩
  · by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc; exact hs
    · rw [clockOpened_run g hc]
      exact Ends.map' (Ends.via (Ends.and (inv_asks hs.1 c) (known_asks s.1 hc)) _) fun a ha => ⟨ha.1, hs.2.trans ha.2.symm⟩
  · exact ⟨hs.1.dressed s.1.hid (k := some fun _ => s.1.hid) fun _ => rfl, rfl⟩
  · exact hs
  · exact Ends.map _ fun _ => hs

/-! ## Counts -/

theorem clockPair_reads (o : Option S.long.Named) (P : G.Program) (u : G.Use) :
    (clockPair C g o P u).Calls Sum.isRight (decide (u.key ∈ hiddenKeys {G.plus})).toNat := by
  unfold clockPair
  split_ifs with e
  · exact (Prog.Calls.call_one _).mono (by simp [e.1])
  · trivial

theorem clockPair_hashes (o : Option S.long.Named) (P : G.Program) (u : G.Use) : (clockPair C g o P u).Calls Sum.isLeft 0 :=
  .ite (.call_zero rfl _) trivial

theorem clockLook_calls {c : G.Hash ⊕ G.Program × G.Use → Bool} {n : ℕ} {o : Option S.long.Named} {u : G.Use}
    (h : ∀ P, (clockPair C g o P u).Calls c n) (t : Option (Stage G)) (i : G.H) : (clockLook C g o t i u).Calls c n := by
  cases t with
  | none => trivial
  | some t => exact .ite (.map (h _)) trivial

theorem one_le_perStep : 1 ≤ G.perStep :=
  single_le_sum (f := perKey) (fun _ _ => Nat.zero_le _) (a := (.inl G.plus : G.KeyName)) (by simp [hiddenKeys])

theorem clockVeiled_reads {B : ClockHolder S α} {m : ℕ} (hm : B.Calls clockReads m) :
    (clockVeiled X C g B).Calls Sum.isRight (G.perStep * m) := by
  refine (Prog.Calls.serve (fun c s => ?_) hm _).map
  rcases c with (c | k | ⟨a, x⟩) | ⟨i, n, u⟩
  · by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [clockOpened_run g hc]
    have all := calls_union (fun a => Sum.elim (fun _ => false) fun y : G.H × G.Program × G.Use => y.2.2.key = a) _
      (hiddenKeys {G.plus}) fun a _ => stepReads G X c s.1 a
    refine (calls_via_one (fun x => ?_) all).map.mono ?_
    · rcases x with z | ⟨j, P, u⟩
      · exact .call_zero rfl _
      · exact .map ((clockPair_reads g ..).mono (by simp))
    · simp only [clockReads, Sum.elim_inl, KCall.mark, perStep]
      cases c.reads
      · simp
      · simp only [if_true, Bool.toNat_true, mul_one, le_refl]
  · trivial
  · trivial
  · exact .map (clockLook_calls g (fun P => (clockPair_reads g ..).mono
      ((Bool.toNat_le _).trans (one_le_perStep.trans (mul_one _).ge))) ..)

theorem clockVeiled_hashes (hX : X.Shaped) {B : ClockHolder S α} {N : Counts} {m : ℕ} (hN : ClockKeeps B N m) :
    (clockVeiled X C g B).Calls Sum.isLeft (N.calls G) := by
  refine (calls_serve_two (I := fun s => Inv X s.1 ∧ s.2.isSome = s.1.known.isSome) (fun c s hs => ?_) (clockOpened_keeps g)
    hN.hashes hN.steps ⟨Inv.first _, rfl⟩).map
  rcases c with (c | k | ⟨a, x⟩) | ⟨i, n, u⟩
  · by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; trivial
    rw [clockOpened_run g hc]
    refine (calls_via_one (fun x => ?_) (asks_hashes' hX hs.1 c)).map
    rcases x with z | ⟨j, P, u⟩
    exacts [.call_one _, .map (clockPair_hashes g ..)]
  · trivial
  · trivial
  · exact .map (clockLook_calls g (fun P => (clockPair_hashes g ..).mono (Nat.zero_le _)) ..)

/-! ## Each call names a label whose digest comes from a request with the program of the reader -/

theorem clockPair_wp {T : G.oracle.σ} (o : Option S.long.Named) {P : G.Program} {u : G.Use} (h : Owns X T P u) :
    Wp G.oracle.answer (fun T (y : G.Program × G.Use) => Owns X T y.1 y.2) (clockPair C g o P u) T fun _ T' => T' = T := by
  unfold clockPair
  split
  · exact ⟨h, fun _ => rfl⟩
  · rfl

theorem Rooted.due {T : G.oracle.σ} {s : G.Real} (h : Rooted X T s) {i : G.H} {n : ℕ} {t : Stage G} (e : realStage s i n = some t)
    {u : G.Use} (d : t.Due i u) : Owns X T t.prog u := by
  obtain ⟨L, hL, rfl⟩ := realStage_some e
  obtain ⟨x, p, o₀, o₁⟩ := h.runs i n L hL
  have k := d.2
  cases u <;> dsimp only at k <;> subst k
  exacts [⟨x, _, 0, p, rfl, o₀⟩, ⟨x, _, 0, p, rfl, o₀⟩, ⟨x, _, _, p, rfl, o₁⟩, ⟨x, _, _, p, rfl, o₁⟩, ⟨x, _, _, p, rfl, o₁⟩]

theorem clockVeiled_owned (B : ClockHolder S α) :
    Owned (Y := fun u => Use.Ans G u × S.Shown) G.oracle.answer (Owns X) (clockVeiled X C g B) fun _ => none := by
  refine Wp.owned (P := fun _ _ => True) (Wp.map (Wp.serve (I := fun T s => Rooted X T s.1) (fun c T s h => ?_) B ?_)
    fun _ _ _ => trivial)
  · rcases c with (c | k | ⟨a, x⟩) | ⟨i, n, u⟩
    · by_cases hc : IsFix c
      · obtain ⟨k, rfl⟩ := hc; exact h
      rw [clockOpened_run g hc]
      exact Wp.map (Wp.via (g := clockRoute C g s.2) (fun _ => rfl)
        (fun y T o => Wp.map (clockPair_wp g s.2 o) fun _ _ e => e) (wp_asks h c)) fun _ _ e => e
    · exact h.same rfl rfl
    · exact h
    · refine Wp.map (P := fun _ T' => T' = T) ?_ fun _ _ e => e ▸ h
      cases e : realStage s.1 i n with
      | none => rfl
      | some t =>
        simp only [clockLook]
        split
        · next d => exact Wp.map (clockPair_wp g s.2 (Rooted.due h e d)) fun _ _ e => e
        · rfl
  · exact ⟨fun _ _ _ e => by simp [Real.first] at e, fun _ _ _ e => by simp [Real.first] at e⟩

end SeedEngine.Specified.Proof
