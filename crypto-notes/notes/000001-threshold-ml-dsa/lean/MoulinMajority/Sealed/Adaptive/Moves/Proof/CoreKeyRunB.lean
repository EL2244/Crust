import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreKeyRunA
import MoulinMajority.Adaptive.Static.Proof.Simulation.TruthAlg
import MoulinMajority.Adaptive.Static.Proof.Findings.Deal
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Passes' echoIn madeBy scriptOf lockAt sendP eval_send eval_hear took_clear took_stop clears_late clears_early sent_tags next_party)

/-! ## Two parties follow the same steps after the commit point -/
variable {t : Task G} {i j : Party G}
/-- Two replies that list the same entries for honest parties, and pass, lead to the same steps. -/
def Fixed (t : Task G) (k : Broadcast G → (Party G → Vals) → PostCommit G α) : Prop :=
  ∀ r l r' l', (∀ j ∈ everyone t \ G.corrupt, l j = l' j) → k r l = .fail ∨ k r' l' = .fail ∨ k r l = k r' l'
/-- On equal common parts the steps q go as the steps p, unless one fails, and after the last message before the write they are equal. -/
def Twin (t : Task G) (hG : Prop) : ℕ → PostCommit G α → PostCommit G α → Prop
  | _, .done _, _ => True
  | _, .fail, _ => True
  | n, .send m k, q => q = .fail ∨ ∃ m' k', q = .send m' k' ∧ m'.spread = m.spread ∧
      (n + 1 = writeK t → k' = k ∧ (hG → Fixed t k) ∧ ∀ o a b, (m.body o).entry a = (m.body o).entry b) ∧
      (n + 1 < writeK t → ∀ r l l', (m.spread = false → l = l') → Twin t hG (n + 1) (k r l) (k' r l'))
  | n, .ask x k, q => q = .fail ∨ (∀ key share, x ≠ .store key share) ∧ ∃ k', q = .ask x k' ∧ ∀ y, Twin t hG n (k y) (k' y)
theorem twin_fail {hG n} (p : PostCommit G α) : Twin t hG n p .fail := by cases p <;> first | trivial | exact .inl rfl
theorem Twin.stow {hG n} {p q : PostCommit G α} (h : Twin t hG n p q) (ω own own') : Twin t hG n (stow ω own p).1 (stow ω own' q).1 := by
  induction p generalizing q with
  | done => trivial
  | fail => trivial
  | send m k => rcases h with rfl | ⟨m', k', rfl, u⟩; exacts [.inl rfl, .inr ⟨m', k', rfl, u⟩]
  | ask x k ih =>
    rcases h with rfl | ⟨n, k', rfl, u⟩
    · exact twin_fail _
    · rw [stow_ask _ n, stow_ask _ n]; exact ih _ (u _)
theorem twin_fitted {hG n s f l} {k k' : (ℕ → Vals) → PostCommit G α} (h : ∀ c, Twin t hG n (k c) (k' c)) : Twin t hG n (fitted s f l >>= k) (fitted s f l >>= k') := by
  unfold fitted; cases fit G.point s f l
  exacts [trivial, h _]
theorem twin_fitted' {hG n s f l l'} {k k' : (ℕ → Vals) → PostCommit G α} (h : ∀ c c', Twin t hG n (k c) (k' c')) :
    Twin t hG n (fitted s f l >>= k) (fitted s f l' >>= k') := by
  unfold fitted; cases fit G.point s f l
  · trivial
  cases fit G.point s f l'
  exacts [twin_fail _, h _ _]
theorem fit_fixed (hG : G.Ok) (ok : t.Ok) {l l' : Party G → Vals} (u : ∀ j ∈ t.parties \ G.corrupt, l j = l' j) {c c'}
    (hc : fit G.point t.parties t.f l = some c) (hc' : fit G.point t.parties t.f l' = some c') : fit G.point t.parties t.f l = fit G.point t.parties t.f l' := by
  have many := honest_more hG ok
  have inj := old_injOn hG ok
  have nodes : Find.Nodes (t.parties \ G.corrupt) := ⟨inj.mono (by exact_mod_cast sdiff_subset), fun j _ => hG.1 j⟩
  have same (n) : curve t.f c n = curve t.f c' n := by
    rw [← Find.through_curve nodes many c, ← Find.through_curve nodes many c']
    exact sum_congr rfl fun j m => by
      beta_reduce; rw [← fit_spec hc j (mem_sdiff.1 m).1, ← fit_spec hc' j (mem_sdiff.1 m).1, u j m]
  have e : ∀ j ∈ t.parties, l j = l' j := fun j m => by rw [fit_spec hc j m, fit_spec hc' j m, same]
  have p : (fun c => ∀ j ∈ t.parties, l j = curve t.f c (G.point j)) = fun c => ∀ j ∈ t.parties, l' j = curve t.f c (G.point j) :=
    funext fun c => propext (forall₂_congr fun j m => by rw [e j m])
  exact congrArg (fun p : (ℕ → Vals) → Prop => if h : ∃ c, p c then some h.choose else none) p
theorem fitted_fixed (hG : G.Ok) (ok : t.Ok) {l l' : Party G → Vals} (u : ∀ j ∈ everyone t \ G.corrupt, l j = l' j) :
    (fitted t.parties t.f l : PostCommit G _) = .fail ∨ (fitted t.parties t.f l' : PostCommit G _) = .fail ∨ (fitted t.parties t.f l : PostCommit G _) = fitted t.parties t.f l' := by
  unfold fitted
  rcases e : fit G.point t.parties t.f l with _ | c
  · exact .inl rfl
  rcases e' : fit G.point t.parties t.f l' with _ | c'
  · exact .inr (.inl rfl)
  rw [← e, ← e', fit_fixed hG ok (fun j m => u j (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 m).1, (mem_sdiff.1 m).2⟩)) e e']
  exact .inr (.inr rfl)
theorem fitted_cases (s : Finset (Party G)) (f l) : (fitted s f l : PostCommit G _) = .fail ∨ ∃ c, (fitted s f l : PostCommit G _) = .done c := by
  unfold fitted; cases fit G.point s f l
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem require_cases (p : Prop) : (require p : PostCommit G _) = .fail ∨ (require p : PostCommit G _) = .done () := by
  unfold require; split
  exacts [.inr rfl, .inl rfl]
theorem twin_keygen {ρ} (ok : (Task.keygen ρ : Task G).Ok) (rid) : Twin (.keygen ρ) G.Ok 23 (finish i (.keygen ρ) rid) (finish j (.keygen ρ) rid) := by
  simp only [finish, keygenFinish, openChecked, openBatched, listing, exchange, ask, Functor.map, bind, pure, PartySteps.bind, comp]
  refine .inr ⟨_, _, rfl, rfl, nofun, fun _ r l l' _ => ?_⟩
  refine .inr ⟨_, _, rfl, rfl, nofun, fun _ r₁ l l' e => ?_⟩
  cases e rfl
  rcases fitted_cases (Task.keygen ρ : Task G).parties (Task.keygen ρ : Task G).f l with e | ⟨c, e⟩ <;> simp only [e, PartySteps.bind]
  · trivial
  refine .inr ⟨nofun, _, rfl, fun A => .inr ⟨nofun, _, rfl, fun g => .inr ⟨_, _, rfl, rfl, nofun, fun _ r₂ l l' _ => ?_⟩⟩⟩
  rcases fitted_cases (Task.keygen ρ : Task G).parties (Task.keygen ρ : Task G).f l with e | ⟨c, e⟩ <;> simp only [e, PartySteps.bind]
  · trivial
  rcases fitted_cases (Task.keygen ρ : Task G).parties (Task.keygen ρ : Task G).f l' with e | ⟨c, e⟩ <;> simp only [e, PartySteps.bind]
  · exact .inl rfl
  refine .inr ⟨_, _, rfl, rfl, fun _ => ⟨rfl, fun hG _ l _ l' u => ?_, fun _ _ _ => rfl⟩, fun u => absurd u (lt_irrefl _)⟩
  rcases fitted_fixed hG ok u with e | e | e <;> simp only [e, PartySteps.bind, true_or, or_true]
theorem twin_reshare {S key ρ} (hi : i ∈ G.members ρ ↔ j ∈ G.members ρ) (rid) :
    Twin (.reshare S key ρ) G.Ok 3 (finish i (.reshare S key ρ) rid) (finish j (.reshare S key ρ) rid) := by
  simp only [finish, resharing, listing, exchange, Functor.map, bind, pure, PartySteps.bind, comp]
  refine .inr ⟨_, _, rfl, rfl, nofun, fun _ r l l' _ => ?_⟩
  refine .inr ⟨_, _, rfl, rfl, nofun, fun _ r₁ l l' e => ?_⟩
  cases e rfl
  rcases fitted_cases (Task.reshare S key ρ : Task G).parties (Task.reshare S key ρ : Task G).f l with e | ⟨c, e⟩ <;> simp only [e, PartySteps.bind]
  · trivial
  refine .inr ⟨_, _, rfl, rfl, fun _ => ⟨?_, fun _ r₂ l r₃ l' _ => ?_, fun _ _ _ => rfl⟩, fun u => absurd u (lt_irrefl _)⟩
  · rw [show (j ∈ (Task.reshare S key ρ : Task G).receivers) = (i ∈ (Task.reshare S key ρ : Task G).receivers) from propext hi.symm]
  have one (l : Party G → Vals) {P : Prop} {Q : (ℕ → Vals) → (ℕ → Vals) → Prop} {s f s' f'} {z : PostCommit G Unit} {e : Unit → PostCommit G (Option ReadyBatch)} :
      let p := ((require P).bind fun _ => (fitted s f l).bind fun x => (fitted s' f' l).bind fun y => (require (Q x y)).bind fun _ => z).bind e
      p = .fail ∨ p = z.bind e := by
    rcases require_cases (G := G) P with e | e <;> simp only [e, PartySteps.bind, true_or]
    rcases fitted_cases s f l with e | ⟨x, e⟩ <;> simp only [e, PartySteps.bind, true_or]
    rcases fitted_cases s' f' l with e | ⟨y, e⟩ <;> simp only [e, PartySteps.bind, true_or]
    rcases require_cases (G := G) (Q x y) with e | e <;> simp only [e, PartySteps.bind, true_or, or_true]
  exact (one l).elim .inl fun e => (one l').elim (fun e' => .inr (.inl e')) fun e' => .inr (.inr (e.trans e'.symm))
theorem twin_finish (b : ¬ isBatch t) (ok : t.Ok) (hi : i ∈ storers t ↔ j ∈ storers t) (rid) : Twin t G.Ok (lockK t + 1) (finish i t rid) (finish j t rid) := by
  cases t with
  | batch => exact (b rfl).elim
  | keygen => exact twin_keygen ok rid
  | reshare => exact twin_reshare hi rid
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
