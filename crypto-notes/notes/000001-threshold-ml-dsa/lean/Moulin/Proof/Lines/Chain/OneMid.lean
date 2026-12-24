import Shared.Games.Lists.Base
import Moulin.Proof.Lines.Chain.OneHold
import Moulin.Proof.Lines.Chain.OneLate
open Common Common.Hop
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.OneKey
open Classical Function Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal
variable {Q Q' Z τ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (C : Caps)

theorem use_via (h : Bytes → Prog Q R Out) (r : Row) (s : Pair) (pk : PK) (u : Use) (t : Attempts) :
    (use C (call : Bytes → Common.P Out) r s pk u t).via h = use C h r s pk u t := by
  cases u with
  | draw no => simp only [use]; split_ifs <;> rfl
  | block no a =>
    simp only [use]; split
    · split_ifs <;> rfl
    · rfl
  | commit no i m aw sh =>
    simp only [use]
    split
    · split_ifs
      · simp only [pickOffset, Hop.via_bind, Hop.via_map, Hop.via_pure, Listed.via_digest, via_each, via_call]
      · rfl
    · rfl
  | _ => rfl
theorem forges_via (h : Bytes → Prog Q R Out) (pk : PK) (mus : List Bytes) (m : Bytes) (σ : Sig) :
    (forges (call : Bytes → Common.P Out) pk mus m σ).via h = forges h pk mus m σ := by
  simp only [forges, Hop.via_bind, Hop.via_pure, Listed.via_digest, Listed.via_verify]
theorem moves_serve (h : (x : Q) → τ → Prog Q' R' (R x × τ)) (t : τ) (ω₀ : Option Omega) (x : Step) (k : KeyState) :
    (moves C ω₀ x k : Prog Q R _).serve h t = (·, t) <$> moves C ω₀ x k := by
  cases x with
  | mask j rid => simp only [moves]; split_ifs <;> rfl
  | seed j =>
    simp only [moves]
    rcases List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · rfl
    · cases (if j = 0 then ω₀ else none) <;> rfl
    · rfl
  | sums j => simp only [moves]; rcases List.lookup j k.runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
  | _ => rfl
theorem fixed_moves (g : (z : Z) → V z) (g' : (x : Q) → R x) (ω₀ : Option Omega) (x : Step) (k : KeyState) :
    fixed g (moves C ω₀ x k) = fixed g' (moves C ω₀ x k) := by
  cases x with
  | mask j rid => simp only [moves]; split_ifs <;> rfl
  | seed j =>
    simp only [moves]
    rcases List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · rfl
    · cases (if j = 0 then ω₀ else none) <;> rfl
    · rfl
  | sums j => simp only [moves]; rcases List.lookup j k.runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
  | _ => rfl

abbrev Cells : Ora ⊕ Bytes → Type := Two Ora.Ans fun _ => Out
abbrev Upper := Mat × Omega × Option KeyState
def coreHost : (x : Call) → Upper → Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (x.Reply × Upper) := (toCore C).host
def realHost (x : Ask) (σ : Pair × State) : Common.P (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> reply (code C .real σ.1) x σ.2
def realLast (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (false → Good n.1 σ.2.A))) <$> ending o σ.2
def claim (o : Output) : Claim :=
  (o.forgery.bind fun f => if f.1 = 0 then some f.2 else none, (o.guesses.filter (·.1 = 0)).map (·.2))
def joined : (x : Call) → Upper × Pair × State → Prog (Ora ⊕ Bytes) Cells (x.Reply × Upper × Pair × State) :=
  Law.nest (coreHost C) (under Ora.Ans (realHost C))
variable (G : (z : Ora ⊕ Bytes) → Cells z) (s : Pair) (ω : Omega) (A : Mat)
def laid : (z : Ora) → z.Ans
  | .h y => G (.inr y)
  | .a rho => if rho = rhoOf ω then A else G (.inl (.a rho))
  | .tie rid w => G (.inl (.tie rid w))
def Fits (l : List KeyState) (t : Upper × Pair × State) : Prop :=
  (l = [] ∧ t = ((A, ω, none), s, State.start A (image A s))) ∨
  ∃ k, l = [k] ∧ k.s = s ∧ (∀ ω' ∈ omega0 k, ω' = ω) ∧
    k.live = k.shown.map (fun _ => (⟨rhoOf ω, A, high (image A s)⟩, image A s)) ∧
    t = ((A, ω, some { k with s := 0, tries := ⟨[], [], []⟩ }), s,
      ⟨A, image A s, k.shown.map fun _ => (k.cls, rhoOf ω), k.tries, fun _ => none⟩)
abbrev hashX : Bytes → X Out := fun y => call (Ora.h y)
theorem fixed_hash (p : Common.P β) : fixed (laid G ω A) (p.via hashX) = fixed (fun y => G (.inr y)) p :=
  fixed_via' (laid G ω A) (fun y => G (.inr y)) (r := hashX) (fun _ => rfl) p
theorem joined_a (rho : Key) (k : Option KeyState) (t : Pair × State) :
    fixed G (joined C (.ora (.a rho)) ((A, ω, k), t)) = .pure (laid G ω A (.a rho), (A, ω, k), t) := by
  have e : coreHost C (.ora (.a rho)) (A, ω, k) = if rho = rhoOf ω then .ret (A, A, ω, k) else
    .ask (.inr (.a rho)) fun o => .ret (o, A, ω, k) := rfl
  rw [joined, Law.nest, e, laid]
  split_ifs <;> rfl
theorem joined_move {x : Step} (h : x ≠ .publish) (h' : ∀ u, x ≠ .use u) (k : KeyState) (t : Pair × State) :
    fixed G (joined C (.under 0 x) ((A, ω, some k), t)) = (fixed (laid G ω A) (moves C (some ω) x k)).map
      fun | some r => (some r.1, (A, ω, some r.2), t) | none => (none, (A, ω, some k), t) := by
  have e : coreHost C (.under 0 x) (A, ω, some k) =
      (fun | some r => (some r.1, A, ω, some r.2) | none => (none, A, ω, some k)) <$> moves C (some ω) x k := by
    cases x with
    | publish => exact (h rfl).elim
    | use u => exact (h' u rfl).elim
    | _ => rfl
  rw [joined, Law.nest, e, serve_map, moves_serve, fixed_map, fixed_map, fixed_map, fixed_moves C G (laid G ω A),
    PMF.map_comp, PMF.map_comp]
  congr 1; funext r; cases r <;> rfl
theorem mid_step (x : Call) (l : List KeyState) (t : Upper × Pair × State) (F : x.Reply × List KeyState → ℝ≥0∞)
    (F' : x.Reply × Upper × Pair × State → ℝ≥0∞) (h : Fits s ω A l t) (hF : ∀ r l t, Fits s ω A l t → F (r, l) ≤ F' (r, t)) :
    avg (fixed (laid G ω A) (mid C (some s) (some ω) x l)) F ≤ avg (fixed G (joined C x t)) F' := by
  have same (v : x.Reply) : avg (PMF.pure (v, l)) F ≤ avg (PMF.pure (v, t)) F' := by
    rw [avg_pure, avg_pure]; exact hF _ _ _ h
  rcases h with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl, hω, hl, rfl⟩
  · rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | j, y⟩
    · exact same _
    · rw [joined_a]; exact same _
    · exact same _
    · exact le_of_eq_of_le (avg_pure ..) (le_of_le_of_eq (hF _ _ _ (.inr ⟨_, rfl, rfl, nofun, rfl, rfl⟩)) (avg_pure ..).symm)
    all_goals cases y <;> exact same none
  rcases x with (y | rho | ⟨rid, w⟩) | cls | ⟨_ | j, y⟩
  · exact same _
  · rw [joined_a]; exact same _
  · exact same _
  · exact same _
  swap; · cases y <;> exact same none
  by_cases h0 : y ≠ .publish ∧ ∀ u, y ≠ .use u
  · have e : midStep C (some ω) y k = moves C (some ω) y k := by
      cases y with
      | publish => exact (h0.1 rfl).elim
      | use u => exact (h0.2 u rfl).elim
      | _ => rfl
    rw [joined_move C G ω A h0.1 h0.2, moves_like C (some ω) y k { k with s := 0, tries := ⟨[], [], []⟩ } rfl rfl]
    simp only [mid, answer, List.getElem?_cons_zero, e]
    nth_rw 1 [moves_like C (some ω) y k k rfl rfl]
    simp only [fixed_map, PMF.map_comp]
    refine avg_le_maps _ _ hF ?_
    rintro (_ | a) ha
    · exact ⟨rfl, .inr ⟨_, rfl, rfl, hω, hl, rfl⟩⟩
    refine ⟨rfl, .inr ⟨_, rfl, rfl, fun ω' h' => ?_, hl, rfl⟩⟩
    have := moves_kept C _ _ y k _ ha a rfl
    by_cases c : y = .seed 0
    · obtain ⟨-, w, e1, e2⟩ := this.2 c
      exact (Option.some.inj (h'.symm.trans e1)).trans (e2 ω rfl).symm
    · exact hω ω' ((this.1 c).symm.trans h')
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  dsimp only at hl
  subst hl
  by_cases h1 : y = .publish
  · subst h1
    have e (k : KeyState) : coreHost C (.under 0 .publish) (A, ω, some k) = match k.runs.lookup 0, k.shown with
      | some { ω := some _, .. }, none => .ask (.inl (.opens k.cls (rhoOf ω))) fun
        | some T => .draw (unif Quotient) fun U => .ret (some ((true, true), raised T U), A, ω,
            some { k with shown := some (U, raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) })
        | none => .ret (none, A, ω, some k)
      | _, _ => pure (none, A, ω, some k) := rfl
    simp only [mid, answer, List.getElem?_cons_zero, midStep, ideal, joined, Law.nest, e]
    rcases e' : List.lookup 0 runs with _ | ⟨rid, D, _ | ω', Xi⟩
    · exact same none
    · exact same none
    obtain rfl : ω' = ω := hω ω' (by simp [omega0, e'])
    rcases shown with _ | shown
    swap; · exact same none
    have a : laid G ω' A (.a (rhoOf ω')) = A := if_pos rfl
    simp only [Prog.serve, under, realHost, reply, Option.map_none, if_true]
    refine le_of_eq_of_le (avg_bind' ..) (le_of_le_of_eq (avg_mono' _ fun U => ?_) (avg_bind' ..).symm)
    refine le_of_eq_of_le (avg_pure ..) (le_of_le_of_eq ?_ (avg_pure ..).symm)
    rw [a]
    exact hF _ _ _ (.inr ⟨_, rfl, rfl, hω, rfl, rfl⟩)
  · obtain ⟨u, rfl⟩ : ∃ u, y = .use u := by simpa [h1] using h0
    rcases shown with _ | shown
    · exact same none
    have e (t) : coreHost C (.under 0 (.use u)) t = .ask (.inl (.use u)) fun v => .ret (v, t) := rfl
    rw [joined, Law.nest, e, fixed_map, fixed_below_ask]
    simp only [mid, answer, List.getElem?_cons_zero, midStep, step, realHost, reply, code, Option.map_some, fixed_map,
      PMF.map_comp]
    rw [← use_via C hashX, fixed_hash]
    refine avg_le_maps _ _ hF ?_
    rintro (_ | a) -
    exacts [⟨rfl, .inr ⟨_, rfl, rfl, hω, rfl, rfl⟩⟩, ⟨rfl, .inr ⟨_, rfl, rfl, hω, rfl, rfl⟩⟩]
theorem mid_last (o : Output) (l : List KeyState) (t : Upper × Pair × State) (h : Fits s ω A l t) :
    fixed (laid G ω A) (verdict o (passing l)) true ≤ fixed G (second (realLast (claim o) t.2)) true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨⟨cls, s, runs, shown, live, tries⟩, rfl, rfl, -, hl, rfl⟩
  · rw [passing, List.map_nil, verdict_nil]; exact zero_le
  dsimp only at hl
  subst hl
  simp only [passing, List.map_cons, List.map_nil]
  split_ifs with hp
  swap; · rw [verdict_dead _ _ rfl]; exact zero_le
  rcases shown with _ | shown
  · rw [verdict_dead _ _ rfl]; exact zero_le
  rw [fixed_second', realLast, fixed_map, decide_eq_true (by simpa using hp), show (· && true) = id from funext Bool.and_true,
    PMF.map_id, fixed_verdict]
  simp only [ending, Option.map_some, Option.elim_some]
  rw [fixed_or]
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨⟨_ | j, g⟩, hg, k, hk, x, hx, hf⟩ := h1
    · obtain ⟨⟩ := hk
      obtain ⟨⟩ := hx
      exact (h2 ⟨g, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hg, rfl⟩, rfl⟩, hf⟩).elim
    · simp at hk
  · exact PMF.coe_le_one ..
  · obtain ⟨_ | ⟨_ | j, m, σ⟩, gs⟩ := o
    · exact le_rfl
    · refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
      exact (congrArg (fixed (laid G ω A)) (forges_via hashX ..).symm).trans (fixed_hash ..)
    · exact le_rfl
end Moulin.Proof.Lines.OneKey
