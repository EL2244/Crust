import MoulinHelped.Threshold.Converse
import MoulinHelped.Witness.Correct.Top
import MoulinHelped.Witness.Runs.LiarsHost2
/-! # Paths whose replies name no message -/
open Common Moulin.Proof Moulin.Engine MoulinMajority MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Witness.More.Bare
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (eval)
open MoulinHelped.Threshold (Plays Unnamed)
variable {G : Setup} (g : Oracles)

/-- Moves with replies that name no message lead from z to z'. -/
def Carries (z z' : Play G) : Prop := Plays g (z.1, z.2.1) → Plays g (z'.1, z'.2.1)
theorem carries {z z' : Play G} {xs} (h : Path Task.plan g z xs z') (u : ∀ x ∈ xs, Unnamed x) : Carries g z z' := by
  induction h with
  | nil => exact id
  | cons x z r y xs z' m _ ih =>
    refine fun p => ih (fun x' h' => u x' (List.mem_cons_of_mem _ h')) (.step (y := r) p (u x List.mem_cons_self) ?_)
    obtain ⟨r₁, m₁, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    rw [← answer_φ] at m₁
    obtain ⟨r₀, m₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m₁
    cases e
    unfold Threshold.core host; rw [Hop.fixed_map]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨r₀, m₀, rfl⟩
/-- A path that opens no signing session and names no message. -/
def PathN (z : Play G) (xs : List (Move G)) (z' : Play G) : Prop := Path Task.plan g z xs z' ∧ (∀ x ∈ xs, NoWave x) ∧ Carries g z z'
theorem PathN.of {z z' : Play G} {xs} (h : Witness.PathN g z xs z') (u : ∀ x ∈ xs, Unnamed x) : PathN g z xs z' := ⟨h.1, h.2, carries g h.1 u⟩
theorem PathN.nil (z : Play G) : PathN g z [] z := ⟨.nil z, nofun, id⟩
theorem PathN.append {z z' z'' : Play G} {xs ys} (h : PathN g z xs z') (h' : PathN g z' ys z'') : PathN g z (xs ++ ys) z'' :=
  ⟨Path.append g h.1 h'.1, fun x hx => (List.mem_append.1 hx).elim (h.2.1 x) (h'.2.1 x), h'.2.2 ∘ h.2.2⟩
theorem PathN.single {x : Move G} {z : Play G} {r : x.Reply} {y : Play G} (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support)
    (u : Unnamed x) (hx : NoWave x := by intro c ts m; refine ⟨fun h => ?_, fun v h => ?_⟩ <;> cases h) : PathN g z [x] y :=
  .of g (Witness.PathN.single g h hx) fun _ m => List.mem_singleton.1 m ▸ u
theorem PathN.met {xs} {z z' : Play G} (h : PathN g z xs z') : z'.2.1.attemptsSpent = z.2.1.attemptsSpent := Witness.PathN.met g ⟨h.1, h.2.1⟩

/-- Rounds in which each party of S moves once. -/
theorem rounds {Q : ℕ → Finset (Party G) → State G → Prop} {S : Finset (Party G)} {N : ℕ} (w : World G) (b : Bool)
    (one : ∀ n < N, ∀ D s j, j ∈ S → j ∉ D → Q n D s → ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ Q n (insert j D) s')
    (next : ∀ n s, Q n S s → Q (n + 1) ∅ s) :
    ∀ (k n : ℕ) (s : State G), n + k ≤ N → Q n ∅ s → ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ Q (n + k) ∅ s'
  | 0, n, s, _, h => ⟨[], s, .nil g _, h⟩
  | k + 1, n, s, hk, h => by
    obtain ⟨xs, s₁, p₁, h₁⟩ : ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ Q n S s' := by
      suffices ∀ D ⊆ S, ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ Q n D s' from this S Subset.rfl
      intro D
      induction D using Finset.induction_on with
      | empty => exact fun _ => ⟨[], s, .nil g _, h⟩
      | insert j D hj ih =>
        intro sub
        obtain ⟨xs, s₁, p₁, h₁⟩ := ih ((subset_insert j D).trans sub)
        obtain ⟨ys, s₂, p₂, h₂⟩ := one n (by omega) D s₁ j (sub (mem_insert_self j D)) hj h₁
        exact ⟨_, s₂, p₁.append g p₂, h₂⟩
    obtain ⟨ys, s₂, p₂, h₂⟩ := rounds w b one next k (n + 1) s₁ (by omega) (next n s₁ h₁)
    exact ⟨_, s₂, p₁.append g p₂, by rwa [show n + (k + 1) = n + 1 + k by omega]⟩

section Late
variable (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch)) (hC : G.corrupt = ∅) (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ}
include hC hdi
theorem late_roundsF (hcalm : LCalm g t S own q₀ N) (w : World G) (b : Bool) (k n : ℕ) (s : State G) (hk : n + k ≤ N)
    (hs : LHalf g t S own no D₀ q₀ d n ∅ s) (hf : FromStores g t S own q₀ s) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧ FromStores g t S own q₀ s' :=
  rounds g (Q := fun n D s => LHalf g t S own no D₀ q₀ d n D s ∧ FromStores g t S own q₀ s) w b (fun n hn D s j hj hD h =>
    let ⟨_, s₁, e, h₁⟩ := late_half g t S own no D₀ q₀ hC d hdi hn hcalm h.1 hj hD
    ⟨_, s₁, .single g (after_mem g w s b _ _ s₁ e) rfl, h₁, late_half_from g t S own no D₀ q₀ hC d hn hcalm h.1 hj hD e h.2⟩)
    (fun _ _ h => ⟨LHalf.next g t S own no D₀ q₀ h.1, h.2⟩) k n s hk ⟨hs, hf⟩
theorem late_roundsN (hcalm : LCalm g t S own q₀ N) (w : World G) (b : Bool) (k n : ℕ) (s : State G) (hk : n + k ≤ N)
    (hs : LHalf g t S own no D₀ q₀ d n ∅ s) : ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' :=
  rounds g (Q := LHalf g t S own no D₀ q₀ d) w b (fun n hn D s j hj hD h =>
    let ⟨_, s₁, e, h₁⟩ := late_half g t S own no D₀ q₀ hC d hdi hn hcalm h hj hD
    ⟨_, s₁, .single g (after_mem g w s b _ _ s₁ e) rfl, h₁⟩) (fun _ _ => LHalf.next g t S own no D₀ q₀) k n s hk hs
theorem late_roundsN' (hcalm : LCalmW g t S own q₀ N) (w : World G) (b : Bool) (k n : ℕ) (s : State G) (hk : n + k ≤ N)
    (hs : LHalfW g t S own no D₀ q₀ d n ∅ s) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalfW g t S own no D₀ q₀ d (n + k) ∅ s' ∧ KeepsW s s' :=
  rounds g (Q := fun n D s' => LHalfW g t S own no D₀ q₀ d n D s' ∧ KeepsW s s') w b (fun n hn D s j hj hD h =>
    let ⟨_, s₁, e, h₁, k⟩ := late_halfW g t S own no D₀ q₀ hC d hdi hn hcalm h.1 hj hD
    ⟨_, s₁, .single g (after_mem g w s b _ _ s₁ e) rfl, h₁, h.2.trans k⟩)
    (fun _ _ h => ⟨LHalfW.next g t S own no D₀ q₀ h.1, h.2⟩) k n s hk ⟨hs, .refl s⟩
end Late
end MoulinHelped.Witness.More.Bare
