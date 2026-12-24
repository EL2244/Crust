import Common.OracleGames.Proof.ReprogramWhole
import Rime.Mldsa87.Proof.BoxFrontAsk
import Rime.Mldsa87.Proof.BoxFrontLost
import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.BoxGuard
open Common.Hop Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (Head Shown drawn)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {H : Mat → PMF (Head ρ)} {serves : Mldsa87.Bound 13 → Prop}
theorem accepted_via {Q' : Type} {R' : Q' → Type} (hash : Bytes → Prog Q' R' Out) (k : PK) (mu : Dig) (y : Bytes) :
    accepted hash k mu y = (accepted (fun y => (call y : Prog Bytes (fun _ => Out) Out)) k mu y).via hash := by
  unfold accepted
  cases Strong.sigDecode y <;> simp only [Option.elim, Hop.via_bind, Hop.via_pure, via_call]
theorem ending_false {κ : Type} {Q' : Type} {R' : Q' → Type} (hash : Bytes → Prog Q' R' Out) (s : Front ρ W κ) (h : s.lost = true) (o) :
    Leaves (· = false) (s.ending hash o) := by
  unfold Front.ending
  cases s.img with
  | none => rfl
  | some img => exact leaves_map _ fun _ => by simp [h]
theorem zero_of_leaves {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V Bool} (l : Leaves (· = false) p) :
    fixed g p true = 0 := (PMF.apply_eq_zero_iff _ _).2 fun hr => by cases fixed_leaves l true hr
theorem last_right (g : (z : Deep ρ W) → z.Ans) (o : Dig × Bytes) (s : Above ρ W) (t : Shown ρ W.qC) :
    fixed g ((fun r => r.1 && decide (Lat.Good ρ.V r.2.A ∧ ∀ θ, ∀ h ∈ r.2.heads θ, ∀ k, serves (h.d k))) <$>
      ((toTokens C').last o s).serve (tok H) t) =
    (fixed g (s.ending (fun y => deep (.f y)) o)).map fun b => b && decide (Served serves t) := by
  show fixed g (_ <$> (s.ending (fun y => low' (.f y)) o).serve (tok H) t) = _
  unfold Front.ending
  cases s.img with
  | none =>
    rw [fixed_map]
    show (PMF.pure (false, t)).map _ = (PMF.pure false).map _
    rw [PMF.pure_map, PMF.pure_map]; rfl
  | some img =>
    dsimp only [Option.elim]
    rw [accepted_via, accepted_via (fun y => deep (.f y)), ← bind_pure_comp (f := fun r => _) (x := Prog.via _ _),
      ← bind_pure_comp (x := Prog.via (fun y => deep (.f y)) _), serve_via_low, fixed_map, fixed_bind, fixed_bind,
      PMF.map_bind, PMF.map_bind]
    congr 1; funext a
    show (PMF.pure _).map _ = (PMF.pure _).map _
    rw [PMF.pure_map, PMF.pure_map]
    congr 2
    exact decide_eq_decide.mpr Iff.rfl
theorem dead_of {s : Front ρ W (Kept ρ W)} (h : s.lost = true) : Dead s := h
theorem map_and (μ : PMF Bool) (c : Bool) : (μ.map fun b => b && c) true = if c then μ true else 0 := by
  rw [PMF.map_apply, tsum_bool]; cases c <;> simp
theorem fronts (G : Given) : Fronts := fun ρ W C' _ _ _ _ B _ _ _ _ H serves => by
  rw [drawn_eq C' H serves G.tools B]
  refine on_eq Deep.law (Rel serves) Dead (Dead' serves) (fun g x s d r hr => fixed_leaves (holding_lost true x s d) r hr)
    (fun g a s d => zero_of_leaves (ending_false _ s d a)) (fun g x p d => right_dead (C' := C') g x p d) ?_ ?_ ?_ ?_ B
  · intro g o p d
    rw [last_right, map_and]
    split_ifs with c
    · rcases d with d | d
      · exact zero_of_leaves (ending_false _ p.1 d o)
      · exact (d (of_decide_eq_true c)).elim
    · rfl
  · intro g F F' N
    show avg ((unif (Key × Mat)).bind fun i => (count (Gs ρ W)).bind fun r => ρ.dist.exact.bind fun sp =>
        PMF.pure (i, (⟨⟨i.1, i.2, r, sp⟩, false, none, fun _ => none, decide (¬ Lat.Good ρ.V i.2), .empty,
          ⟨fun _ => ⟨0, 0, 0⟩, fun _ => ⟨0, 0, fun _ => pure none⟩, 0⟩⟩ : Front ρ W (Kept ρ W)))) F =
      avg ((unif Mat).bind fun A => (unif Key).bind fun rho => (count (Gs ρ W)).bind fun r => ρ.dist.exact.bind fun sp =>
        PMF.pure ((rho, A), ((⟨⟨rho, A, r, sp⟩, false, none, fun _ => none, false, .empty, (fun _ => ⟨0, 0, 0⟩, 0)⟩ : Above ρ W),
          (⟨A, fun _ => none, ∅⟩ : Shown ρ W.qC)))) F'
    rw [Reprogram.unif_prod, PMF.bind_comm (unif Key) (unif Mat)]
    refine eqv_bind (fun A _ => eqv_bind fun rho _ => eqv_bind fun r _ => eqv_bind fun sp _ => eqv_pure ?_) F F' N
    by_cases hA : Lat.Good ρ.V A
    · refine .inl ⟨fun e => by simp [hA] at e, fun _ => ⟨by simp [down, hA], ⟨rfl, ⟨hA, (fun θ h e => nomatch e)⟩,
        (fun θ h e => nomatch e), (fun θ i S e => nomatch e), fun _ _ => rfl, fun θ e => absurd e (notMem_empty _), Book.ok_empty⟩⟩⟩
    · exact .inl ⟨fun _ => .inr fun h => hA h.1, fun e => by simp [hA] at e⟩
  · intro g x s p F F' hR N
    by_cases hl : s.lost = true
    · refine (le_antisymm (avg_zero (fun r hr => (N.left r.1 r.2 (dead_of (fixed_leaves (holding_lost true x s hl) r hr))).le) _) zero_le).trans
        (le_antisymm (avg_zero (fun r hr => (N.right r.1 r.2 (right_dead (C' := C') g x p (hR.1 hl) r hr)).le) _) zero_le).symm
    · have hl' : s.lost = false := by simpa using hl
      obtain ⟨s', t⟩ := p
      obtain ⟨rfl, ok⟩ := hR.2 hl'
      cases x with
      | commit i S => exact cpl_commit i S s t ok g F F' N
      | ask n tk mu => exact cpl_ask n tk mu s t ok g F F' N
      | askOff n ct c => exact cpl_askOff n ct c s t ok g F F' N
      | tries => exact cpl_keys _ s t ok (.inl rfl) g F F' N
      | deal img => exact cpl_keys _ s t ok (.inr (.inl ⟨img, rfl⟩)) g F F' N
      | load i E => exact cpl_keys _ s t ok (.inr (.inr (.inl ⟨i, E, rfl⟩))) g F F' N
      | activate tk total lists => exact cpl_keys _ s t ok (.inr (.inr (.inr ⟨tk, total, lists, rfl⟩))) g F F' N
      | _ => exact eqv_oracle g _ s t ok (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) F F' N
  · intro g o s p hR
    rw [last_right, map_and]
    by_cases hl : s.lost = true
    · rw [zero_of_leaves (ending_false _ s hl o)]
      split_ifs with c
      · rcases hR.1 hl with d | d
        · exact (zero_of_leaves (ending_false _ p.1 d o)).symm
        · exact (d (of_decide_eq_true c)).elim
      · rfl
    · obtain ⟨hp, ok⟩ := hR.2 (by simpa using hl)
      obtain ⟨s', t⟩ := p
      cases hp
      rw [if_pos (decide_eq_true ok.served)]
      rfl
end Rime.Mldsa87.Box
