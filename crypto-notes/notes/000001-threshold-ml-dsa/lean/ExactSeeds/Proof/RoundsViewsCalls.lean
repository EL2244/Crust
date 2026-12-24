import ExactSeeds.Statement.RoundsViews
import ExactSeeds.Proof.BatchLate
import ExactSeeds.Proof.RulesHashes
import ExactSeeds.Proof.RulesApprovals
/-! # Facts on all paths of a run with batches in rounds: approvals, and counts of calls -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function Common ExactSeeds.Protocol ExactSeeds.Batch
open Keys (KeyAsk KeyAnswer KeyRec)
open Approvals (Budget long longUnder)
open ManyKeys (calls_seq)
open Votes (Kept kept_host kept_start calls_paid costs_up)

section Steps
variable {N : ℕ} {G : Program N} {Δ : Dealing G} {Q₀ Q σ α β : Type} {R₀ : Q₀ → Type} {R : Q → Type} {o : Q → Bool}
theorem costs_seq {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : ManyKeys.Costs o a P p)
    (h' : ∀ x, P x → ManyKeys.Costs o b P' (f x)) : ManyKeys.Costs o (a + b) P' (p >>= f) :=
  ⟨calls_seq h.1 h.2 fun x e => (h' x e).1, leaves_seq h.2 fun x e => (h' x e).2⟩
/-- A move makes at most two asks below, and keeps each property of states that these keep. -/
theorem costs_steps {A : Mat} {back : Back Δ R₀ R σ} {I : σ → Prop} {ok : Ask N Δ.rule → Prop} {c : ℕ}
    (base : ∀ y s, ok y → I s → ManyKeys.Costs o c (fun r => I r.2) (back.base (.inr y) s))
    (start : ∀ b r s, I s → ManyKeys.Costs o 0 I (back.start b r s)) (go : ∀ b z n, ok (.go b z n)) (spoil : ∀ b, ok (.spoil b))
    (m : Batch.Move Δ) (hm : ∀ x, m = .outer x → ok x) (d : Desk Δ) (s : σ) (i : I s) :
    ManyKeys.Costs o (2 * c) (fun r => I r.2.2) (steps A back (.inr m) (d, s)) := by
  have pass (d s x) (h : ok x) (i : I s) : ManyKeys.Costs o c (fun r => I r.2.2) (passing back d s x) := .map (base x s h i)
  have going' (z sp) : ManyKeys.Costs o (2 * c) (fun r => I r.2.2) (going back d s z sp) :=
    two_mul c ▸ costs_seq (base _ s (go ..) i) fun a e => .ite (.ite (pass _ _ _ (spoil _) e) (.pure e)) (.pure e)
  have live (b) {k : Note Δ → Prog Q R (Shown Δ × Desk Δ × σ)} (h : ∀ z, ManyKeys.Costs o (2 * c) (fun r => I r.2.2) (k z)) :
      ManyKeys.Costs o (2 * c) (fun r => I r.2.2) (living d s b k) := .ite (.pure i) (by cases d.note b; exacts [.pure i, h _])
  rw [steps_inr]
  rcases m with x | ⟨b, p⟩ | ⟨b, F, y, given⟩ | ⟨b, given⟩
  · cases x
    case go => exact .pure i
    case spoil b => exact .ite (costs_up (pass _ _ _ (spoil _) i) (by omega)) (live b fun z => going' z true)
    all_goals exact costs_up (pass _ _ _ (hm _ rfl) i) (by omega)
  · simp only [moving]
    cases d.reqs[b]? with
    | none => exact .pure i
    | some r => exact .ite (costs_up (costs_seq (b := 0) (start b r s i) fun s e => .pure e) (by omega)) (.pure i)
  · exact live b fun z => .ite (.pure i) (.ite (.pure i) (going' z true))
  · exact live b fun z => .ite (going' z true) (.ite (going' z false) (.pure i))
end Steps

variable {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ}

/-! ## Approvals -/

theorem kept_values {τ : Type} {st : State Γ.N τ} (i : Kept C st) (v : τ) : Kept C { st with values := v } :=
  ⟨⟨i.1.1, i.1.2⟩, fun j => let h := i.2.1 j; ⟨h.1, fun e => let ⟨r, a, b⟩ := h.2 e; ⟨r, a, { b with }⟩, h.3, h.4, h.5, h.6⟩,
    fun j => let h := i.2.2.1 j; ⟨fun e => { h.1 e with }, h.2, h.3, h.4, h.5, h.6, h.7⟩, ⟨i.2.2.2.1, i.2.2.2.2, i.2.2.2.3, i.2.2.2.4⟩⟩
theorem kept_steps {H e} (V : Γ.Valid) (A pk s x) (u : Desk Δ × State Γ.N (Store Δ)) (i : Kept C u.2) :
    Leaves (fun r => Kept C r.2.2) (steps A (circuits (.plain H e) Γ Δ C cap pk s) x u) := by
  rcases x with y | m
  · exact y.elim
  · exact (costs_steps (back := circuits (.plain H e) Γ Δ C cap pk s) (I := Kept C) (o := fun _ => false) (c := 0)
      (ok := fun _ => True) (fun y s _ i => ⟨.none _ _, kept_host (up := fun y => call y) V _ s i⟩)
      (fun b r s i => ⟨.none _ _, fun _ _ => kept_values i _⟩) (fun _ _ _ => trivial) (fun _ => trivial) m (fun _ _ => trivial)
      u.1 u.2 i).2
theorem kept_holders {H e} (V : Γ.Valid) (x) (ks : List (KeyRun Γ Δ)) (i : ∀ y ∈ ks, Kept C y.now.2) :
    Leaves (fun r => ∀ y ∈ r.2, Kept C y.now.2) (holders (.plain H e) Γ Δ C cap x ks) := by
  have set {k a s f u} (h : Kept C u.2) : ∀ y ∈ ks.set k ⟨a, s, f, u⟩, Kept C y.now.2 :=
    fun y hy => (List.mem_or_eq_of_mem_set hy).elim (i y) fun e => e ▸ h
  rcases x with y | (_ | k | k | ⟨k, x⟩)
  · exact y.elim
  · exact fun _ _ y hy => (List.mem_append.1 hy).elim (i y) fun e => List.mem_singleton.1 e ▸ kept_start V _
  all_goals unfold holders; dsimp only; split
  · exact set (i _ (List.mem_of_getElem? ‹_›))
  · exact i
  · exact set (i _ (List.mem_of_getElem? ‹_›))
  · exact i
  · exact leaves_seq (kept_steps V _ _ _ _ _ (i _ (List.mem_of_getElem? ‹_›))) fun y hy => set hy
  · exact i
theorem backed {τ : Type} {st : State Γ.N τ} (V : Γ.Valid) (hC : #C ≤ Γ.f) (i : Kept C st) : Backed C st := fun _ hm =>
  let ⟨S, c, k⟩ := i.2.2.2.signed hm
  ⟨S, c, k, exists_honest hC (by have := V.approvers; omega)⟩

/-! ## Calls -/

variable {W : World}
/-- The simulator makes one call for an ask, on an ask of the same kind, and none as a batch begins. -/
theorem costs_simulator {o : W.Q ⊕ Ask Γ.N Δ.rule → Bool} {ok : Ask Γ.N Δ.rule → Prop} {c : ℕ}
    (h : ∀ y, ok y → (o (.inr y)).toNat ≤ c) (go : ∀ b z n, ok (.go b z n)) (spoil : ∀ b, ok (.spoil b)) (A : Mat) (m : Batch.Move Δ)
    (hm : ∀ x, m = .outer x → ok x) (u) : ManyKeys.Costs o (2 * c) (fun _ => True) (steps A (simulator W Γ Δ) (.inr m) u) := by
  refine costs_steps (back := simulator W Γ Δ) (I := fun _ => True) (fun y s e _ => ⟨?_, leaves_true _⟩)
    (fun b r s _ => ⟨fun _ => trivial, leaves_true _⟩) go spoil m hm u.1 u.2 trivial
  cases y
  case go => exact ((Prog.Calls.call _).mono (h _ (go ..))).map
  all_goals exact ((Prog.Calls.call _).mono (h _ e)).map
/-- The three counts of a budget, from the cost of each answer. -/
theorem budget_of {X Y σ α : Type} {R : W.Q ⊕ X → Type} {R' : W.Q ⊕ Y → Type} {bar : X → Bool} {bar' : Y → Bool}
    {h : (x : W.Q ⊕ X) → σ → Prog (W.Q ⊕ Y) R' (R x × σ)}
    (hl : ∀ y s o, (h (.inl y) s).Calls o (o (.inl y)).toNat)
    (hr : ∀ x s o c, bar x = false → (∀ y, bar' y = false → (o (.inr y)).toNat ≤ c) → (h (.inr x) s).Calls o (2 * c))
    {p : Prog (W.Q ⊕ X) R α} {m n : ℕ} (hp : Budget bar p m n) (s : σ) : Budget bar' (Prod.fst <$> p.serve h s) m (2 * n) := by
  refine ⟨.map ?_, .map ?_, .map ?_⟩
  · simpa using calls_paid (a := 1) (b := 2 * 0) (I := fun _ => True) (fun y s _ => ⟨hl y s _, leaves_true _⟩)
      (fun x s e _ => ⟨hr x s Sum.isLeft 0 e fun _ _ => le_rfl, leaves_true _⟩) hp trivial
  · simpa using calls_paid (a := 0) (b := 2 * 1) (I := fun _ => True) (fun y s _ => ⟨hl y s _, leaves_true _⟩)
      (fun x s e _ => ⟨hr x s Sum.isRight 1 e fun _ _ => le_rfl, leaves_true _⟩) hp trivial
  · simpa using calls_paid (a := 0) (b := 2 * 0) (I := fun _ => True) (fun y s _ => ⟨hl y s _, leaves_true _⟩)
      (fun x s e _ => ⟨hr x s (Sum.elim (fun _ => false) bar') 0 e fun _ e => by simp [e], leaves_true _⟩) hp trivial
/-- The calls of the simulator for many keys at a move. -/
theorem calls_keySimulator {o : W.Q ⊕ KeyAsk Γ Δ.rule → Bool} {ok : Ask Γ.N Δ.rule → Prop} {c : ℕ} (x : KeyMove Γ Δ) (l)
    (go : ∀ b z n, ok (.go b z n)) (spoil : ∀ b, ok (.spoil b)) (hm : ∀ k y, x = .under k (.outer y) → ok y)
    (h : ∀ k y, ok y → (o (.inr (.under k y))).toNat ≤ c) {n : ℕ} (h' : 2 * c ≤ n)
    (gen : x = .generate → (o (.inr .generate)).toNat ≤ n) (rest : ∀ k, (o (.inr (.spoil k))).toNat ≤ n ∧ (o (.inr (.store k))).toNat ≤ n) :
    (keySimulator W Γ Δ (.inr x) l).Calls o n := by
  rcases x with _ | k | k | ⟨k, m⟩
  · exact ((Prog.Calls.call _).mono (gen rfl)).map
  · exact ((Prog.Calls.call _).mono (rest k).1).map
  · exact ((Prog.Calls.call _).mono (rest k).2).map
  · unfold keySimulator; dsimp only; split
    · refine ((Prog.Calls.via (k := 1) (o := Sum.elim (fun y => o (.inl y)) fun y => o (.inr (.under k y))) ?_
        (costs_simulator (h k) go spoil _ m (fun y e => hm k y (e ▸ rfl)) _).1).mono (by omega)).map
      rintro (y | y)
      exacts [(Prog.Calls.call _).mono (Nat.one_mul _).ge, ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map]
    · trivial
theorem generates_keysToIdeal {B : KeyForger W Γ Δ} {n : ℕ} (h : Generates W Γ Δ B n) :
    Keys.Generates W Γ Δ.rule (keysToIdeal W Γ Δ B) n := by
  refine ((Prog.Calls.serve (k := 1) (fun x l => ?_) h []).mono (Nat.one_mul _).le).map
  rcases x with y | x
  · exact (Prog.Calls.call_zero rfl _).map
  · exact calls_keySimulator (ok := fun _ => True) (c := 0) x l (fun _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (Nat.zero_le _) (fun e => e ▸ le_rfl) fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch Approvals
theorem roundsApproved : Batch.Approved := fun _ _ _ _ _ C _ _ V hC =>
  ⟨fun _ _ B => leaves_map (leaves_serve (I := fun u => Votes.Kept C u.2) (kept_steps V _ _ _) B (Votes.kept_start V _))
      fun r i => show Backed C r.2.2 from backed V hC i,
    fun B => leaves_map (leaves_serve (I := fun ks => ∀ y ∈ ks, Votes.Kept C y.now.2) (kept_holders V) B nofun) fun _ i y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact show Backed C x.now.2 from backed V hC (i x hx)⟩
theorem simulatorCalls : SimulatorCalls := fun W Γ G Δ h n k =>
  ⟨fun B pk hB => budget_of (fun y s o => (Prog.Calls.call (o := o) (.inl y)).map.map)
      (fun m u o c e le => (costs_simulator (ok := (long k · = false)) le (fun _ _ _ => rfl) (fun _ => rfl) _ m
        (fun x a => by subst a; exact e) u).1) hB _,
    fun B hB => budget_of (fun y s o => (Prog.Calls.call (o := o) (.inl y)).map)
      (fun x l o c e le => calls_keySimulator (ok := (long k · = false)) x l (fun _ _ _ => rfl) (fun _ => rfl)
        (fun _ _ a => by subst a; exact e) (fun _ _ a => le _ a) le_rfl (fun _ => (le _ rfl).trans (by omega))
        fun _ => ⟨(le _ rfl).trans (by omega), (le _ rfl).trans (by omega)⟩) hB _⟩
theorem roundsHashes_of (H : Approvals.Hashes) : Batch.Hashes := fun W Γ G Δ C Q runs L h n k B pk hh hm hB =>
  (H W Γ Δ.rule C Q runs L h (2 * n) k _ pk hh hm ((simulatorCalls W Γ G Δ h n k).2 B hB)).mono (by rw [← Nat.mul_assoc])
end ExactSeeds.Proof
