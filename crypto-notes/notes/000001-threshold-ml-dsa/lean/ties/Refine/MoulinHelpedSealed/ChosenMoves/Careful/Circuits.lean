import Refine.MoulinHelpedSealed.ChosenMoves.Careful.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.Algorithm.Proof
/-! # The layer that drops other starts keeps the shape of the reduction and of the solvers -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Careful.Shape
open Classical Finset Function Common Common.Threshold Common.Hop MoulinHelped MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Shape
open MoulinHelped.Sealed.OnBytes.Shape (nma_tables sign_tables fun_kind)
open RealKem (reduction solver kit pay_solver solver_first solver_last)
open Refine.MoulinHelpedSealed.ChosenMoves.Shape (lift_reads small')
variable {G : Setup} {α : Type} {T : Site} {K : MoulinHelped.Kem}

theorem guard_reads : (guard G α).Reads Call.isOra Call.isOra (fun _ => ()) (fun _ x => Prod.fst <$> (guard G α).host x []) id := by
  refine ⟨fun s x u => ?_, fun t x k u => ?_⟩
  · cases x <;> first | rfl | cases u
  · cases x with
    | step => cases u
    | key => cases u
    | _ => exact And.intro rfl ⟨le_rfl, fun _ => trivial⟩
theorem guard_steps :
    Hop.Paced (guard G α) Call.isOra (Sum.elim Call.isOra fun _ => true) (fun _ _ => True) 0 0 (fun _ => 0) ∧
    Hop.Paced (guard G α) Call.isOra (onBelow (!Call.isOra ·)) (fun _ _ => True) 0 1 fun _ => 0 := by
  refine ⟨⟨fun _ => trivial, fun x (s : List (Bytes × KeyInfo)) _ u _ => Law.spends_of_calls (n := 0) ?_ le_rfl fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ v => v⟩,
    ⟨fun _ => trivial, fun x (s : List (Bytes × KeyInfo)) _ u _ => Law.spends_of_calls (n := 1) ?_ le_rfl fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ v => v⟩⟩ <;>
  cases x with
  | step i run x =>
    rcases c : checked s x with _ | x' <;> simp only [guard, c, Option.elim]
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  | key j => exact ⟨le_rfl, fun _ => trivial⟩
  | _ => exact (u rfl).elim
theorem around (pick : Pick G α) (ok : G.Ok) {I' Q' β S : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → S} {fits} (h : KeyOnly.Shape L o' F data fits) (sm' : Small o' R') :
    ∃ ans, Growing ((guard G α).comp ((lift K G α).comp ((relay T K G α).comp ((reduction K (wire K G) fun a d => lastBy pick a d).comp L)))) Call.isOra o'
      (fun A => F ((reduction K (wire K G) fun a d => lastBy pick a d).run ((relay T K G α).run ((lift K G α).run ((guard G α).run A)))))
      (fun s => ((), (), s.2.2.1.1, (s.2.2.2.1.1, s.2.2.2.1.2.1.1.who, s.2.2.2.1.2.1.1.pads, s.2.2.2.1.2.1.1.left, s.2.2.2.1.2.2), data s.2.2.2.2)) (fun _ d => fits d.2.2.2.2) ans kinds 4 (Making.calls G) 8 := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, -⟩ := h
  have low : Hop.Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced (K := K) (W := (wire K G)) pick ok).1 (paced pick ok).2 low
  have rm := Made.reads_comp (RealKem.reads (K := K) (W := (wire K G)) fun a d => lastBy pick a d) r
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := α) (T := T) (K := K)).1 relay_paced.2 mid
  have ra := Made.reads_comp (relay_reads (α := α) (T := T) (K := K)) rm
  have top := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ra).1 (ChosenMoves.Shape.lift_paced (α := α) (K := K)).1 ChosenMoves.Shape.lift_paced.2 all
  have rl := Made.reads_comp (lift_reads (α := α) (K := K)) ra
  have out := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rl).1 (guard_steps (G := G) (α := α)).1 guard_steps.2 top
  have e : (fun A => F ((reduction K (wire K G) fun a d => lastBy pick a d).run ((relay T K G α).run ((lift K G α).run ((guard G α).run A))))) =
      ((guard G α).comp ((lift K G α).comp ((relay T K G α).comp ((reduction K (wire K G) fun a d => lastBy pick a d).comp L)))).run :=
    funext fun A => ((((run _).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm
  rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2.2.2.2) _ kinds _ _ 8 (Made.reads_comp guard_reads rl)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Making.calls G) fun N => ?_).1 _ _ _ out fun _ s v => ft _ v.2.2.2.2)
    ⟨fun | .inl z => z.elim | .inr (.inl z) => z.elim | .inr (.inr (.inl z)) => flat_side (α := α) (T := T) (K := K) z | .inr (.inr (.inr (.inl (.inl z)))) => flat_cell z
          | .inr (.inr (.inr (.inl (.inr z)))) => flat_extra z | .inr (.inr (.inr (.inr z))) => u.1 z,
      fun | .inl z => z.elim | .inr (.inl z) => z.elim | .inr (.inr (.inl z)) => side_kind (α := α) (T := T) (K := K) z | .inr (.inr (.inr (.inl (.inl z)))) => up (cell_kind z)
          | .inr (.inr (.inr (.inl (.inr z)))) => extra_kind z | .inr (.inr (.inr (.inr z))) => up (List.mem_append_left _ (u.2 z))⟩
    small' sm' (.inl le_rfl)⟩
  simp only [Making.calls, stride, Nat.zero_add, max_self, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_comm 1927, Nat.mul_comm G.n]; omega
theorem solver_around (ok : G.Ok) (named) (win : Goal (layered (wire K G)) α) (m) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) :
    ∃ ans, Growing ((guard G α).comp ((lift K G α).comp (attacking T K named win m))) Call.isOra (fun _ => false)
      (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named (wire K G) win).run ((relay T K G α).run ((lift K G α).run ((guard G α).run A)))))
      (fun s => ((), (), s.2.2.1.1, (), ())) (fun _ _ => True) ans kinds 4 (solverCalls G) 8 := by
  have r : (solver K named (wire K G) win).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have r' : (ManyKeys.toMany (kit K G m)).Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ x => Prod.fst <$> (ManyKeys.toMany (kit K G m)).host x (0, []))
    fun _ => 1 := ⟨fun _ _ u => (nomatch u), fun _ _ _ u => nomatch u⟩
  have own : Hop.Paced (solver K named (wire K G) win) Threshold.Move.isOracle (Sum.elim (fun _ => false) fun _ => true) (fun _ => RealKem.Fit) 0 (16 * G.n + 5224) fun _ => 5 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 1) (d := 0) (e := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price MoulinHelped.Sealed.OnBytes.rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => MoulinHelped.Sealed.OnBytes.Pay.calls (P := fun _ => True) (.map _
        (((MoulinHelped.Sealed.OnBytes.Pay.ofCalls (k := 1) (w := fun _ => 1) (few a _) fun _ => le_rfl).up (Nat.mul_one _).le).via fun z => .ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => trivial)),
      fun _ _ v => v⟩
  have sent : Hop.Paced (solver K named (wire K G) win) Threshold.Move.isOracle (onBelow (!(fun _ => false) ·)) (fun _ => RealKem.Fit) 0 (16 * G.n + 8192) fun _ => 0 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 0) (d := 1) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price MoulinHelped.Sealed.OnBytes.rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => (solver_last _ a s).calls, fun _ _ v => v⟩
  have st := ManyKeys.many_steps (kit K G m)
  have low : Hop.Paced (ManyKeys.toMany (kit K G m)) (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ _ => True) 0 0 fun _ => 0 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (ManyKeys.many_profile _) own sent low
  have rm := Made.reads_comp r r'
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := α) (T := T) (K := K)).1 relay_paced.2 mid
  have ra := Made.reads_comp (relay_reads (α := α) (T := T) (K := K)) rm
  have top := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ra).1 (ChosenMoves.Shape.lift_paced (α := α) (K := K)).1 ChosenMoves.Shape.lift_paced.2 all
  have rl := Made.reads_comp (lift_reads (α := α) (K := K)) ra
  have out := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rl).1 (guard_steps (G := G) (α := α)).1 guard_steps.2 top
  rw [show (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named (wire K G) win).run ((relay T K G α).run ((lift K G α).run ((guard G α).run A))))) =
      ((guard G α).comp ((lift K G α).comp (attacking T K named win m))).run from funext fun A => (((Hop.composes ..).symm.trans (Hop.composes ..).symm).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds _ _ 8 (Made.reads_comp guard_reads rl)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (solverCalls G) fun N => ?_).1 _ _ _ out fun _ _ _ => trivial)
    ⟨fun z => ?_, fun z => ?_⟩ small' ⟨0, fun _ h => nomatch h⟩ (.inl le_rfl)⟩
  · simp only [solverCalls, max_self, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_comm G.n, Nat.add_mul]; omega
  · rcases z with z | z | z | (((z | z) | z) | z) | z
    exacts [z.elim, z.elim, flat_side (α := α) (T := T) (K := K) z, KeyOnly.flat_ora.1 z, flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with z | z | z | (((z | z) | z) | z) | z
    exacts [z.elim, z.elim, side_kind (α := α) (T := T) (K := K) z, up (List.mem_append_left _ (KeyOnly.ans_kind z)), up (point_kind z), more_kind z, own_kind z, z.elim]
theorem solved {named} {win : Goal (layered (wire K G)) α} {m} {A : Quantum.Attacker (Party G → Option (Dig × Dig)) (ChosenMoves.Call G) ChosenMoves.Call.Reply α} {q d h N} (ok : G.Ok)
    (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) (s : Common.Sends ChosenMoves.Call.isOra A.shadow N) (c : A.Caps ChosenMoves.Call.isOra 1 q d h) :
    Careful.Solved T K named win m A q d (solverCalls G N + 4 * h) (RealKem.advantage K (wire K G) named win m ((relay T K G α).run ((lift K G α).run ((guard G α).run A.shadow)))) := by
  obtain ⟨ans, r⟩ := solver_around (T := T) (K := K) ok named win m few
  obtain ⟨V, f, g, code, side, e⟩ := ((r.2.2.2.2.2.2 A q d h N s).1 c).2
  refine ⟨⟨V, f, g, code, side, fun b => ⟨e b, ?_⟩⟩, fun V _ _ code side inj b => ⟨Further.each_code r s c V code side inj b, ?_⟩⟩
  · have t := fun i σ hh t => (e b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
    unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
    exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
  · have t := fun i σ hh t => (Further.each_code r s c V code side inj b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
    unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
    exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
theorem unforgeableBy (u : Careful.UnforgeableQuantum) : Careful.UnforgeableByCircuits := fun G T K r n d h M S A su cd fi c p => by
  intro m N v c' B n'
  have ok := fi.1.1
  refine ⟨_, fun named => RealKem.advantage K (wire K G) named forged (2 ^ 8 * S) ((relay T K G _).run ((lift K G _).run ((guard G _).run A.shadow))), fun κ => ?_,
    fun _ => solved ok (Making.Shape.solvers G T K ok).2.1 p.1 c, u G T K r n d h M S A su cd fi c p⟩
  have a := around (T := T) (K := K) (passedOn G) ok (KeyOnly.shapesL G κ false).1 (Hop.small_const Common.Out)
  have b := around (T := T) (K := K) (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2 (Hop.small_const Common.Out)
  exact ⟨circuit_of a p.1 c fun _ => nma_tables, circuit_of b p.1 c fun _ e => (LightSimulator.sameAdvantage G κ false _ [] ok).1.symm.trans (nma_tables e)⟩
theorem secretBy (u : Careful.SecretQuantum) : Careful.SecretByCircuits := fun G T K r n d h M S pre A su cd fi c p => by
  intro m N v c' B n'
  have ok := fi.1.1
  refine ⟨_, fun named => RealKem.advantage K (wire K G) named (RealKem.exposed (wire K G)) (2 ^ 8 * S) ((relay T K G _).run ((lift K G _).run ((guard G _).run A.shadow))), fun κ => ?_,
    fun _ => solved ok (Making.Shape.solvers G T K ok).2.2 p.1 c, u G T K r n d h M S pre A su cd fi c p⟩
  have same (B) : ∀ k, Quantum.SameOnTables (fun _ => true) ((LightSimulator.findingLate G true κ).run B k) (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) k) :=
    fun k σ h s _ => ((LightSimulator.servesLate G ok).2 κ true).2.1 B k σ h s
  have a := around (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2 (Hop.small_const _)
  have b := around (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2 (Hop.small_const _)
  exact ⟨circuit_of a p.1 c fun _ e => ⟨congrArg (· + _) (sign_tables e), MoulinHelped.Sealed.OnBytes.recover_tables e⟩, circuit_of b p.1 c fun _ e =>
    ⟨congrArg (· + _) ((sign_tables (same _)).symm.trans (sign_tables e)), (MoulinHelped.Sealed.OnBytes.recover_tables (same _)).symm.trans (MoulinHelped.Sealed.OnBytes.recover_tables e)⟩⟩
end Refine.MoulinHelpedSealed.ChosenMoves.Careful.Shape
