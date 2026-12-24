import MoulinHelped.Probed.Statement
import MoulinHelped.Probed.Proof.EndsCalls
import MoulinHelped.Proof.Forms
/-! # The forger is an algorithm, and the move tests the verdict -/
open Common Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.KeyOnly
open Classical Finset Real Shared.Games Moulin.Proof Common
open Shared.Gauss (Key)
open Common.Hop (tools lasts)
open Moulin.Proof.Chain (Written)
variable {G : Setup}
theorem leadsProbed (all : Bool) :
    ShapedAbove (trimmedProbed G all) Move.isOra MoulinMajority.IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  obtain ⟨⟨ans, r⟩, Inv, a, b⟩ := profilesP G
  exact ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun o => a.last _⟩, ⟨b.first, b.host, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
theorem run_trimmedProbed (all : Bool) (A : Adversary G Win) : (trimmedProbed G all).run A = (simulatorProbed G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, trimmedProbed, e, bind_map_left]
  rfl
theorem passesProbed (all : Bool) : Forwards (trimmedProbed G all) Move.isOra MoulinMajority.IdealSigner.Call.isOra := fun x s h => by
  rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem forgerAll (G : Setup) (all : Bool) (κ : ℕ) : ∃ ans, Hop.Reduction (forgingProbed G all κ) Move.isOra (fun _ => true)
    (fun A => forger G.caps (innerProbed G all κ A)) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written G.caps ·.2.2.2) ans kinds 1 4522 1 := by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  obtain ⟨sm, -⟩ := shapes G κ
  refine Hop.Shaped.reduction (joined κ (leadsProbed all) (leads_for _)
      (made_solver (I' := (Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl) (fun A => ?_) rfl
    (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
    (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out) (.inr (.inr ⟨?_, le_rfl⟩))
  · simp only [forgingProbed, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedProbed]
    exact funext fun i => (forger_eq ..).symm
  · exact Forwards.comp (L := trimmedProbed G all) (passesProbed all)
      (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))
theorem finderAll (G : Setup) (all : Bool) (κ : ℕ) : ∃ ans, Hop.Reduction (Probed.finding G all κ) Move.isOra (fun _ => true)
    (fun A => finder G.caps (innerProbed G all κ A)) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written G.caps ·.2.2.2) ans kinds 1 4522 1 := by
  have : Nonempty Pair := ⟨0⟩
  obtain ⟨sm, -⟩ := shapes G κ
  refine Hop.Shaped.reduction (joined κ (leadsProbed all) (leads_low _)
      (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl) (fun A => ?_) rfl
    (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
    (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out) (.inr (.inr ⟨?_, le_rfl⟩))
  · simp only [Probed.finding, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedProbed]; rfl
  · exact Forwards.comp (L := trimmedProbed G all) (passesProbed all)
      (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))
theorem algorithmProbed : Probed.ForgerIsAlgorithm := fun G κ => forgerAll G false κ
theorem solversProbed : Probed.SolversAreAlgorithms := fun G all κ => ⟨forgerAll G all κ, finderAll G all κ⟩
end MoulinHelped.KeyOnly
namespace MoulinHelped.Probed
open Classical Finset
theorem testIsVerdict : TestIsVerdict := fun G => by
  refine ⟨fun s c r x a k f k' ha hk h => ⟨?_, fun no => ?_, fun yes => ?_⟩, fun t i p ts m => ⟨fun mu => ?_, fun hi mu r l pick => ?_⟩⟩
  · simp only [State.answerProbed, ha, hk, h, State.peekProbed]; rfl
  · have lt : c < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    simp only [State.answer, ha, hk, h, State.fastSettle, List.getElem?_set_self lt, Option.elim, realHooks, State.padded]
    rw [if_neg (by simpa [State.last] using no)]
    exact ⟨rfl, rfl⟩
  · have lt : c < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    simp only [State.answer, ha, hk, h, State.fastSettle, List.getElem?_set_self lt, Option.elim, realHooks, State.padded]
    rw [if_pos (by simpa [State.last] using yes)]
    split
    · exact rfl
    · exact fun _ => rfl
  · refine ⟨Bool.false_ne_true, fun r l pick => ?_⟩
    show NoCommit (PartySteps.bind (require _) _)
    unfold require; split_ifs
    · exact ⟨Bool.false_ne_true, fun _ _ => ⟨Bool.false_ne_true, fun _ _ => ⟨Bool.false_ne_true, fun _ _ => trivial⟩⟩⟩
    · trivial
  show After _ (PartySteps.bind (require _) _) 1
  unfold require; split_ifs with live
  swap; · trivial
  intro r₂ l₂ v
  refine ⟨⟨{ sum := -v }, _, _, rfl, fun k _ => by simp⟩, ⟨{ sum := fun k => (0, 1 - (v k).2) }, _, _, rfl, fun h => ?_⟩⟩
  have lt : (t.signers.sort (· ≤ ·)).idxOf i < #t.signers := by
    rw [← length_sort (· ≤ ·)]; exact List.idxOf_lt_length_iff.2 ((mem_sort _).2 hi)
  have pos := List.length_pos_iff.2 live
  have := h ((t.signers.sort (· ≤ ·)).idxOf i) ⟨by nlinarith, Nat.mod_eq_of_lt lt⟩
  simp at this
theorem serve_same {G : Setup} {α Q' σ : Type} {R' : Q' → Type} (h h' : (x : Move G) → σ → Prog Q' R' (x.Reply × σ))
    (e : ∀ x s, Move.isPeek x = false → h x s = h' x s) (p : Prog (Move G) Move.Reply α) : NoPeek p → ∀ s, p.serve h s = p.serve h' s := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun n s => congrArg _ (funext fun b => ih b (n b) s)
  | ask x k ih =>
    intro n s
    show (h x s).bind _ = (h' x s).bind _
    rw [e x s n.1]
    exact congrArg _ (funext fun r => ih r.1 (n.2 _) r.2)
theorem sameChance : SameChance := fun G α last A n => by
  have e (s) : (A ()).serve (gameProbed last).host s = (A ()).serve (game last).host s :=
    serve_same _ _ (fun x s hx => congrArg lower (hostProbed_other _ _ (fun c r u => by subst u; cases hx) s)) _ n s
  unfold Game.chance Layer.run
  refine congrArg Common.odds (congrArg (aside (game last).ν) ?_)
  exact bind_congr (x := (game last).first ()) fun y => congrArg (fun p => p >>= fun (r : α × (game last).σ) => (game last).last r.1 r.2) (e y.2)
end MoulinHelped.Probed
