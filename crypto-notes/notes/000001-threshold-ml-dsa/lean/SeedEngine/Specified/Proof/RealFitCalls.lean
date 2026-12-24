import SeedEngine.Specified.Proof.RealBase
import SeedEngine.Keyed.Proof.KeepsCount
/-! The calls of one step of an honest party: calls of the hash other than links, and reads of seeds. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming Keyed.Proof
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {α β : Type}

section Steps
variable {o : G.Hash → Bool} (hl : ∀ g j i h b, o (.link g j i h b) = false)
include hl

theorem realGrow_zero (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → Prog G.Hash (Hash.Ans G) (G.K.Λ × G.K.Λ)}
    (hp : ∀ i z, (part i z).Calls o 0) : ∀ n, (grow call g j part n).Calls o 0
  | 0 => trivial
  | n + 1 => .bind (a := 0) (b := 0) (realGrow_zero g j hp n) fun _ => .bind (a := 0) (b := 0) (hp _ _) fun _ =>
      .bind (a := 0) (b := 0) (.call_zero (hl ..) _) fun _ => trivial

theorem realTrees_zero (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ l, (trees call P g m l).Calls o 0
  | [] => trivial
  | _ :: l => .bind (a := 0) (b := 0) (realGrow_zero hl _ _ (fun _ _ => .pure _ _) _) fun _ =>
      .bind (a := 0) (b := 0) (realTrees_zero P g m l) fun _ => trivial

theorem realAdvance_two (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance call X P j v sent e).Calls o 2 := by
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (.bind (a := 1) (b := 1) (.call_one _) fun a => ?_)
  have t {β : Type} (f : (G.H → ℕ → G.K.Λ) → β) (g m l) : (trees call P g m l >>= fun z => pure (f z)).Calls o 0 :=
    .bind (a := 0) (b := 0) (realTrees_zero hl ..) fun _ => trivial
  exact .ite (.bind (a := 1) (b := 0) (.map (.call_one _)) fun _ => .ite (t ..) trivial)
    (.ite (.bind (a := 1) (b := 0) (.map (.call_one _)) fun _ => .ite (t ..) trivial) (.ite ((t ..).mono zero_le_one) trivial))

theorem realSend_zero (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) : (L.send X t j y).Calls o 0 := by
  unfold Live.send
  dsimp only
  exact .ite (.ite (.bind (a := 0) (b := 0) (.map (realGrow_zero hl _ _ (fun _ _ => .pure _ _) _)) fun _ => trivial) trivial) trivial

omit hl in
/-- A bound on the marked calls in a step, where a call for a name counts a. -/
def realStepCalls (a : ℕ) : G.Call → ℕ
  | .hash _ => 1
  | .start .. => a
  | .reply .. => 2
  | _ => 0

variable {a : ℕ} (hn : ∀ x, (o (.name x)).toNat ≤ a)
include hn

theorem realEngine_calls (c : G.Call) (s : G.Real) : (engine X c s).Calls o (realStepCalls a c) := by
  cases c with
  | hash z => exact .map (.call_one _)
  | draw i => exact .ite (.map (.sample _ _)) trivial
  | start i x priv =>
    simp only [engine]
    split
    exacts [trivial, .ite (.bind (b := 0) ((Prog.Calls.call _).mono (hn x)) fun _ => trivial) trivial]
  | join i k y entry =>
    simp only [engine]
    split
    exacts [.ite (.bind (a := 0) (b := 0) (realSend_zero hl ..) fun _ => trivial) trivial, trivial]
  | reply i k e entry =>
    simp only [engine]
    split
    · refine .ite (.bind (b := 0) (realAdvance_two hl ..) fun a => ?_) trivial
      cases a
      exacts [trivial, .bind (b := 0) (realSend_zero hl ..) fun _ => trivial]
    · trivial
  | aside i k p y => simp only [engine]; split <;> trivial
  | verdict i k y =>
    simp only [engine]
    split
    exacts [.ite trivial trivial, trivial]
  | _ => trivial

omit hl hn in
theorem realHashOnly_calls {p : Prog G.Hash (Hash.Ans G) β} {m : ℕ} (h : p.Calls o m) :
    (hashOnly p).Calls (Sum.elim o fun _ => false) m := calls_via_one (fun z => .call (Sum.inl z)) h

theorem realAsks_calls (c : G.Call) (s : G.Real) : (asks X c s).Calls (Sum.elim o fun _ => false) (realStepCalls a c) := by
  have onto (t : G.Table) := realHashOnly_calls (realEngine_calls (X := X) hl hn c (s.on t))
  have here := realHashOnly_calls (realEngine_calls (X := X) hl hn c s)
  have rd (j : G.H) (P : G.Program) (p : G.Use → Prop) : (reading j P p).Calls (Sum.elim o fun _ => false) 0 :=
    reading_zero fun _ _ _ => rfl
  cases c with
  | start i x priv =>
    simp only [asks]
    refine Prog.Calls.bind (b := 0) here fun o => ?_
    split
    · exact Prog.Calls.bind (a := 0) (b := 0) (rd ..) fun _ => trivial
    · trivial
  | join i n y entry =>
    simp only [asks]
    split
    · exact (rd ..).bind onto
    · trivial
  | reply i n e entry =>
    simp only [asks]
    split
    · refine .ite (.bind (b := 0) (realHashOnly_calls (realAdvance_two hl ..)) fun r => ?_) trivial
      cases r
      exacts [trivial, .bind (a := 0) (b := 0) (rd ..) fun _ =>
        .bind (a := 0) (b := 0) (realHashOnly_calls (realSend_zero hl ..)) fun _ => trivial]
    · trivial
  | verdict i n y =>
    simp only [asks]
    split
    · exact (rd ..).bind onto
    · trivial
  | peek i n late =>
    simp only [asks]
    split
    · exact (rd ..).bind onto
    · trivial
  | _ => simp only [asks]; exact here
end Steps

/-- A call of a party becomes one call of the same kind. -/
theorem realRoute_calls {o : G.Ask → Bool} {o' : HopsQuery G → Bool} (h₁ : ∀ z, o' (.inl z) → o (.inl z))
    (h₂ : ∀ j P u, o' (.inr u) → o (.inr (j, P, u))) {p : G.Asking α} {m : ℕ} (h : p.Calls o m) :
    (p.via (realRoute S)).Calls o' m := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  refine calls_via_one (fun x => ?_) h
  rcases x with z | ⟨j, P, u⟩
  · exact (Prog.Calls.call _).mono (le (h₁ z))
  · exact ((Prog.Calls.call _).mono (le (h₂ j P u))).map

theorem realCode_tails (c : G.Call) (s : G.Real) : (realCode S X c s).Calls hopsTails (2 * c.active.toNat) := by
  refine (realRoute_calls (fun _ h => h) (fun _ _ _ h => h) (realAsks_calls (o := fun z => hopsTails (.inl z)) (a := 1)
    (fun _ _ _ _ _ => rfl) (fun _ => le_rfl) c s)).mono ?_
  cases c <;> simp [realStepCalls, Call.active]

/-- A step reads at most one seed for each set. -/
theorem realAsks_seeds (c : G.Call) (s : G.Real) :
    (asks X c s).Calls (Sum.elim (fun _ => false) fun y => hopsSeeds (.inr y.2.2)) (Fintype.card G.Sets * c.reads.toNat) :=
  asks_reads (fun _ => rfl) fun i P p h => (reading_calls _ i P p).mono (by
    rw [h.reads, Bool.toNat_true, mul_one, ← card_univ]
    refine card_le_card_of_injOn (fun | .seed _ U => U | _ => G.plus) (fun _ _ => mem_univ _) fun u hu u' hu' e => ?_
    obtain ⟨-, ⟨-, a⟩, b⟩ := mem_filter.1 hu
    obtain ⟨-, ⟨-, a'⟩, b'⟩ := mem_filter.1 hu'
    cases u <;> try cases b
    cases u' <;> try cases b'
    cases e
    rw [h.narrow.seed _ _ _ _ a a'])

theorem realCode_seeds (c : G.Call) (s : G.Real) :
    (realCode S X c s).Calls hopsSeeds (3 * Fintype.card G.Sets * c.reads.toNat) :=
  (realRoute_calls (fun z h => by cases h) (fun _ _ _ h => h) (realAsks_seeds c s)).mono
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num)))

end SeedEngine.Specified.Proof
