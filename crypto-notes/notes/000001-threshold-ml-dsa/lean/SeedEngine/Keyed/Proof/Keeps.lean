import SeedEngine.Keyed.Proof.KeepsStep
import SeedEngine.Proof.HonestStraight
/-! The invariant of the honest parties, and the counts of one step in query form. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile}

theorem Inv.step {s : G.Real} (hs : Inv X s) {c : G.Call} {β : Type} {r : β × G.Real} (h : Stepped X c s r) : Inv X r.2 := by
  obtain ⟨ρ, h⟩ := h
  refine ⟨fun i e => ?_, fun i n L e => ?_, fun i n y e => ?_⟩
  · rcases h.salt i e with k | k
    exacts [⟨(hs.salt i k).1, h.known (hs.salt i k).2⟩, ⟨k.1, h.known k.2⟩]
  · rcases h.runs i n L e with ⟨L₀, k, e₁, -⟩ | ⟨x, priv, -, hx, k, -⟩
    · obtain ⟨a, b, d⟩ := hs.runs i n L₀ k
      exact ⟨a, h.known b, e₁ ▸ d⟩
    · exact ⟨(hs.salt i k).1, h.known (hs.salt i k).2, x, hx⟩
  · rcases h.joined i n y e with k | ⟨L, k, rfl⟩
    · obtain ⟨a, b, d⟩ := hs.joined i n y k
      exact ⟨a, h.known b, d⟩
    · obtain ⟨a, b, x, hx⟩ := hs.runs i n L k
      exact ⟨a, h.known b, x, L.req, hx, rfl⟩

theorem inv_engine {s : G.Real} (hs : Inv X s) (c : G.Call) : Common.Leaves (fun r => Inv X r.2) (engine X c s) :=
  Ends.mono (stepped_engine c s) fun _ => hs.step

theorem inv_asks {s : G.Real} (hs : Inv X s) (c : G.Call) : Common.Leaves (fun r => Inv X r.2) (asks X c s) :=
  Ends.mono (stepped_asks c s) fun _ => hs.step

/-- Only the call that names streams changes the mark. -/
theorem known_asks (s : G.Real) {c : G.Call} (hc : ¬ IsFix c) :
    Common.Leaves (fun r => r.2.known.isSome = s.known.isSome) (asks X c s) :=
  Ends.mono (stepped_asks c s) fun _ ⟨_, h⟩ => h.still hc

/-- A reader is honest, comes after the known streams are named, and runs a program of the profile. -/
theorem Wanted.good {s : G.Real} (hs : Inv X s) {c i P p} (h : Wanted X s c i P p) :
    i ∉ G.corrupt ∧ s.known.isSome ∧ Parsed X P := by
  cases h with
  | start rid hy k => exact ⟨(hs.salt _ k).1, (hs.salt _ k).2, _, _, hy, rfl⟩
  | join k => obtain ⟨a, b, x, hx⟩ := hs.runs _ _ _ (.inl k); exact ⟨a, b, x, _, hx, rfl⟩
  | reply v k _ => obtain ⟨a, b, x, hx⟩ := hs.runs _ _ _ (.inr k); exact ⟨a, b, x, _, hx, rfl⟩
  | verdict k => obtain ⟨a, b, x, hx⟩ := hs.runs _ _ _ (.inr k); exact ⟨a, b, x, _, hx, rfl⟩
  | peek k => exact hs.joined _ _ _ k

/-- On a state of the invariant each read of a step comes from an honest holder of the key with a program of the profile. -/
theorem asks_own {s : G.Real} (hs : Inv X s) (c : G.Call) : (asks X c s).Calls (Sum.elim (fun _ => false) fun y =>
    y.1 ∈ G.corrupt ∨ ¬ Has y.1 y.2.2.key ∨ ¬ ∃ x r, X.parse x = some r ∧ r.prog = y.2.1) 0 :=
  asks_reads (fun _ => rfl) fun i P p h => reading_zero fun u hu _ => by
    obtain ⟨a, -, b⟩ := h.good hs
    simp only [Sum.elim_inr, decide_eq_false_iff_not, not_or, not_not]
    exact ⟨a, hu, b⟩

theorem ownKeys : OwnKeys := fun _ _ _ t₀ _ A =>
  calls_serve_zero (I := Inv _) (fun c _ hs => asks_own hs c) (fun c _ hs => inv_asks hs c) A (Inv.first t₀)

theorem Wanted.reads {s : G.Real} {c i P p} (h : Wanted X s c i P p) : c.reads = true := by cases h <;> rfl

/-- The place of a label among those of one pair key. -/
def slotOf (i : G.H) : G.Use → Option G.H
  | .verdict _ v _ => some v
  | .pad .. => some i
  | _ => none

/-- Labels with one name, one side of Join, and one round and digest. -/
structure Narrow (i : G.H) (p : G.Use → Prop) : Prop where
  seed : ∀ n U n' U', p (.seed n U) → p (.seed n' U') → n = n'
  join : ∀ n j v n' j' v', p (.join n j v) → p (.join n' j' v') → n = n' ∧ (j = j' ∨ v = v')
  pad : ∀ r g a r' g' a', p (.pad r g a) → p (.pad r' g' a') → r = r' ∧ g = g'
  verdict : ∀ g v a g' v' a', p (.verdict g v a) → p (.verdict g' v' a') → g = g'
  apart : ∀ r g a g' v' a', p (.pad r g a) → ¬ p (.verdict g' v' a')
  cover : ∀ r g a r' g' a', p (.cover r g a) → p (.cover r' g' a') → r = r' ∧ g = g'

theorem narrow_wants (i : G.H) (L : G.Live) : Narrow i L.Wants :=
  ⟨fun _ _ _ _ a b => a.trans b.symm, fun _ _ _ _ _ _ a => a.elim,
    fun _ _ _ _ _ _ a b => ⟨a.2.1.trans b.2.1.symm, a.2.2.trans b.2.2.symm⟩, fun _ _ _ _ _ _ a b => a.2.trans b.2.symm,
    fun _ _ _ _ _ _ a b => absurd a.1 (not_lt.2 b.1),
    fun _ _ _ _ _ _ a b => ⟨a.2.1.trans b.2.1.symm, a.2.2.trans b.2.2.symm⟩⟩

theorem Wanted.narrow {s : G.Real} {c i P p} (h : Wanted X s c i P p) : Narrow i p := by
  cases h with
  | start rid hy k =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +contextual
  | @join i n y entry L k =>
    have w := narrow_wants i L
    refine ⟨fun n U n' U' a b => w.seed n U n' U' (by simpa using a) (by simpa using b), fun n j v n' j' v' a b => ?_,
      fun r g x r' g' x' a b => w.pad r g x r' g' x' (by simpa using a) (by simpa using b),
      fun g v x g' v' x' a b => w.verdict g v x g' v' x' (by simpa using a) (by simpa using b),
      fun r g x g' v' x' a b => w.apart r g x g' v' x' (by simpa using a) (by simpa using b),
      fun r g x r' g' x' a b => w.cover r g x r' g' x' (by simpa using a) (by simpa using b)⟩
    rcases a with a | ⟨_, a⟩
    · exact a.elim
    rcases b with b | ⟨_, b⟩
    · exact b.elim
    cases a; cases b; exact ⟨rfl, .inr rfl⟩
  | reply v k _ => exact narrow_wants _ _
  | verdict k => exact narrow_wants _ _
  | peek k =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp +contextual

theorem Narrow.card {i : G.H} {p : G.Use → Prop} (h : Narrow i p) (a : G.KeyName) {B : Finset G.Use}
    (hB : ∀ u ∈ B, p u ∧ u.key = a) : #B ≤ perKey a := by
  rcases a with U | b | b
  · refine card_le_one.2 fun u hu u' hu' => ?_
    obtain ⟨p₁, k₁⟩ := hB u hu
    obtain ⟨p₂, k₂⟩ := hB u' hu'
    cases u <;> cases k₁
    cases u' <;> cases k₂
    rw [h.seed _ _ _ _ p₁ p₂]
  · rw [perKey, ← Fintype.card_option, ← card_univ]
    refine card_le_card_of_injOn (slotOf i) (fun _ _ => mem_univ _) fun u hu u' hu' e => ?_
    obtain ⟨p₁, k₁⟩ := hB u hu
    obtain ⟨p₂, k₂⟩ := hB u' hu'
    have k := k₁.trans k₂.symm
    cases u <;> cases u' <;> simp only [slotOf, Use.key, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Option.some.injEq] at e k k₁ k₂
    · obtain ⟨rfl, rfl | rfl⟩ := h.join _ _ _ _ _ _ p₁ p₂
      · rw [Sym2.congr_right.1 k]
      · rw [Sym2.congr_left.1 k]
    · obtain ⟨rfl, rfl⟩ := h.pad _ _ _ _ _ _ p₁ p₂
      rw [k]
    · exact absurd p₂ (h.apart _ _ _ _ _ _ p₁)
    · exact absurd p₁ (h.apart _ _ _ _ _ _ p₂)
    · rw [h.verdict _ _ _ _ _ _ p₁ p₂, e, k]
  · refine card_le_one.2 fun u hu u' hu' => ?_
    obtain ⟨p₁, k₁⟩ := hB u hu
    obtain ⟨p₂, k₂⟩ := hB u' hu'
    cases u <;> cases k₁
    cases u' <;> cases k₂
    obtain ⟨rfl, rfl⟩ := h.cover _ _ _ _ _ _ p₁ p₂
    rfl

theorem stepReads : StepReads := fun G _ X c s a =>
  asks_reads (fun _ => rfl) fun i P p h => (reading_calls _ i P p).mono (by
    rw [if_pos h.reads]
    exact h.narrow.card a fun u hu => by
      obtain ⟨-, k, k'⟩ := mem_filter.1 hu
      exact ⟨k.2, by simpa using k'⟩)

theorem calls_of_counted {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {P : α → ℕ → Prop} {m : ℕ}
    (inh : ∀ x, Nonempty (R x)) (h : Counted o p P) (b : ∀ a n, P a n → n ≤ m) : p.Calls o m := by
  have low {p : Prog Q R α} {P : α → ℕ → Prop} (h : Counted o p P) : ∃ a n, P a n := by
    induction p generalizing P with
    | ret a => exact ⟨a, 0, h⟩
    | draw l k ih => obtain ⟨y, -⟩ := l.support_nonempty; exact ih y (h y)
    | ask x k ih => obtain ⟨r⟩ := inh x; obtain ⟨a, n, e⟩ := ih r (h r); exact ⟨a, _, e⟩
  induction p generalizing P m with
  | ret a => trivial
  | draw l k ih => exact fun y => ih y (h y) b
  | ask x k ih =>
    obtain ⟨r⟩ := inh x
    obtain ⟨a, n, e⟩ := low (h r)
    exact ⟨le_add_self.trans (b a _ e), fun r => ih r (h r) fun a n e => Nat.le_sub_of_add_le (b a _ e)⟩

theorem hash_inh (z : G.Hash) : Nonempty (Hash.Ans G z) := (Hash.law G z).support_nonempty.to_type

theorem hashOnly_left {β : Type} {p : Prog G.Hash (Hash.Ans G) β} {m : ℕ} (h : p.Calls (fun _ => true) m) :
    (hashOnly p).Calls Sum.isLeft m := by
  simpa [hashOnly] using Prog.Calls.via (o := fun _ => true) (o' := Sum.isLeft) (k := 1)
    (g := fun z => call (R := Ask.Ans G) (.inl z)) (fun z => .call_one _) h

theorem reading_left (j : G.H) (P : G.Program) (p : G.Use → Prop) : (reading j P p).Calls Sum.isLeft 0 :=
  reading_zero fun _ _ _ => rfl

/-- The calls of the hash in one step of the engine. -/
theorem engine_hashes (hX : X.Shaped) {s : G.Real} (hs : Inv X s) (c : G.Call) :
    (engine X c s).Calls (fun _ => true) ((match c with | .hash _ => 1 | _ => 0) +
      (2 + (Fintype.card G.H + 1) * parts G.deep) * (match c with | .start .. | .join .. | .reply .. => 1 | _ => 0)) := by
  refine calls_of_counted hash_inh (SeedEngine.Proof.engineCalls G X c s) fun r n e => e ▸ ?_
  have fit := SeedEngine.Proof.costFits G X (fun i k => (s.runs i k).mirror) c r.1 fun i k L h j hj => by
    have : ∃ L', Going (s.runs i k) L' ∧ L'.req = L.req := by
      cases e : s.runs i k <;> simp only [e, Run.mirror, reduceCtorEq, or_self, or_false, false_or] at h
      · cases h; exact ⟨_, .inl rfl, rfl⟩
      · cases h; exact ⟨_, .inr rfl, rfl⟩
    obtain ⟨L', k', e'⟩ := this
    obtain ⟨-, -, x, hx⟩ := hs.runs i k L' k'
    exact ((hX x _ (e' ▸ hx)).dealers j hj).2.2.1
  cases c <;> first | simpa using fit | simp [cost]

/-- The calls of the hash in one step. -/
theorem asks_hashes (hX : X.Shaped) {s : G.Real} (hs : Inv X s) (c : G.Call) :
    (asks X c s).Calls Sum.isLeft ((match c with | .hash _ => 1 | _ => 0) +
      (2 + (Fintype.card G.H + 1) * parts G.deep) * (match c with | .start .. | .join .. | .reply .. => 1 | _ => 0)) := by
  have onto (t : G.Table) := hashOnly_left (engine_hashes hX (s := s.on t) (hs.dressed t fun h => by simpa using h) c)
  have here := hashOnly_left (engine_hashes hX hs c)
  cases c with
  | start i x priv =>
    simp only [asks]
    refine Prog.Calls.bind (b := 0) here fun o => ?_
    split
    · exact Prog.Calls.bind (a := 0) (b := 0) (reading_left ..) fun _ => trivial
    · trivial
  | join i n y entry =>
    simp only [asks]
    split
    · exact ((reading_left ..).bind onto).mono (by simp)
    · trivial
  | reply i n e entry =>
    simp only [asks]
    split
    · next L hL =>
      split_ifs with lt
      · obtain ⟨-, -, x, hx⟩ := hs.runs i n L (.inr hL)
        have deep : ∀ j ∈ L.req.prog.dealers, L.req.prog.layers j ≤ G.deep := fun j hj => ((hX x _ hx).dealers j hj).2.2.1
        have fit (a : G.Sent) := SeedEngine.Proof.costFits G X (fun _ _ => (Run.live L).mirror) (.reply i n e entry) a
          fun _ _ L' h => by rcases h with h | h <;> cases h; exact deep
        have f₁ := fit (.round 0)
        simp only [cost, Run.mirror, if_pos lt, reduceCtorEq, if_false] at f₁
        have adv := SeedEngine.Proof.counted_advance (o := fun _ => true) (fun _ => SeedEngine.Proof.counted_call rfl) X L.req.prog i
          L.view L.sent e
        have len : Common.Leaves (fun o => ∀ v', o = some v' → v'.len = L.view.len + 1)
            (advance call X L.req.prog i L.view L.sent e) := by
          generalize advance call X L.req.prog i L.view L.sent e = p at adv
          have key {P : Option G.View → ℕ → Prop} {Z : Option G.View → Prop} (h : Counted (fun _ => true) p P)
              (i : ∀ a n, P a n → Z a) : Common.Leaves Z p := by
            clear adv
            induction p generalizing P with
            | ret a => exact i a 0 h
            | draw l k ih => exact fun b => ih b (h b) i
            | ask x k ih => exact fun r => ih r (h r) fun a n => i a _
          exact key adv fun _ _ h => h.2
        refine (Ends.calls (b := spends L.req.prog i (L.view.len + 1)) (Ends.via len _)
          (hashOnly_left (calls_of_counted hash_inh adv fun _ _ h => h.1.le)) fun o ho => ?_).mono (by simpa using f₁)
        cases o with
        | none => trivial
        | some v =>
          refine Prog.Calls.bind_le (a := 0) (b := spends L.req.prog i (L.view.len + 1)) (reading_left ..) (fun t => ?_) (by simp)
          exact Prog.Calls.bind (a := spends L.req.prog i (L.view.len + 1)) (b := 0) (hashOnly_left (calls_of_counted hash_inh
            (SeedEngine.Proof.send_counted X { L with view := v } t i entry) fun _ _ h => by simp [h.1, ho v rfl])) fun _ => trivial
      · trivial
    · trivial
  | verdict i n y =>
    simp only [asks]
    split
    · exact ((reading_left ..).bind onto).mono (by simp)
    · trivial
  | peek i n late =>
    simp only [asks]
    split
    · exact ((reading_left ..).bind onto).mono (by simp)
    · trivial
  | _ => simp only [asks]; exact here

end SeedEngine.Keyed.Proof
