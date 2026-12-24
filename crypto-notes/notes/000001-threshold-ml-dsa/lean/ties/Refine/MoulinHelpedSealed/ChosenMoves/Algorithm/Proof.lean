import Refine.MoulinHelpedSealed.ChosenMoves.Algorithm.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Bounds
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Algorithm.MoreProof
/-! # The layer that passes calls on keeps the shape of the reduction and of the solvers -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Shape
open Classical Finset Function Common Common.Threshold Common.Hop MoulinHelped MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Shape
open MoulinHelped.Sealed.OnBytes.Shape (nma_tables sign_tables fun_kind)
open MoulinHelped.Sealed.OnBytes (recover_tables)
open RealKem (reduction solver kit pay_solver solver_first solver_last)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinHelped.Kem}

theorem lift_reads : (lift K G α).Reads Call.isOra Threshold.Move.isOracle (fun _ => ()) (fun _ x => Prod.fst <$> (lift K G α).host x ()) id := by
  refine ⟨fun s x u => ?_, fun t x k u => ?_⟩
  · cases x <;> first | rfl | cases u
  · cases x with
    | step => cases u
    | key => cases u
    | _ => exact And.intro rfl ⟨le_rfl, fun _ => trivial⟩
theorem lift_paced :
    Hop.Paced (lift K G α) Call.isOra (Sum.elim Threshold.Move.isOracle fun _ => true) (fun _ _ => True) 0 0 (fun _ => 0) ∧
    Hop.Paced (lift K G α) Call.isOra (onBelow (!Threshold.Move.isOracle ·)) (fun _ _ => True) 0 1 fun _ => 0 := by
  refine ⟨⟨fun _ => trivial, fun x s _ u _ => Law.spends_of_calls (n := 0) ?_ le_rfl fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ v => v⟩,
    ⟨fun _ => trivial, fun x s _ u _ => Law.spends_of_calls (n := 1) ?_ le_rfl fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ v => v⟩⟩ <;>
  cases x with
  | step i run x =>
    by_cases c : ChosenMoves.Short x
    · simp only [lift, if_pos c]; exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [lift, if_neg c]; trivial
  | key j => exact ⟨le_rfl, fun _ => trivial⟩
  | _ => exact (u rfl).elim
theorem small' : Small (ChosenMoves.Call.isOra (G := G)) ChosenMoves.Call.Reply :=
  Hop.small_of_kinds kinds (fun β m => (List.mem_append.1 m).elim (fun m => (List.mem_append.1 m).elim ((KeyOnly.shapes G 0).1.1 β) fun m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance) fun m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> infer_instance) fun x h => by
    rcases x with z | f | _ | _ <;> try cases h
    exacts [up (List.mem_append_left _ (KeyOnly.ans_kind z)), up (fun_kind f)]
theorem around (pick : Pick G α) (ok : G.Ok) {I' Q' β S : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → S} {fits} (h : KeyOnly.Shape L o' F data fits) (sm' : Small o' R') :
    ∃ ans, Growing ((lift K G α).comp ((relay T K G α).comp ((reduction K (wire K G) fun a d => lastBy pick a d).comp L))) Call.isOra o'
      (fun A => F ((reduction K (wire K G) fun a d => lastBy pick a d).run ((relay T K G α).run ((lift K G α).run A))))
      (fun s => ((), s.2.1.1, (s.2.2.1.1, s.2.2.1.2.1.1.who, s.2.2.1.2.1.1.pads, s.2.2.1.2.1.1.left, s.2.2.1.2.2), data s.2.2.2)) (fun _ d => fits d.2.2.2) ans kinds 4 (Making.calls G) 8 := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, -⟩ := h
  have low : Hop.Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced (K := K) (W := (wire K G)) pick ok).1 (paced pick ok).2 low
  have rm := Made.reads_comp (RealKem.reads (K := K) (W := (wire K G)) fun a d => lastBy pick a d) r
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := α) (T := T) (K := K)).1 relay_paced.2 mid
  have ra := Made.reads_comp (relay_reads (α := α) (T := T) (K := K)) rm
  have top := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ra).1 (lift_paced (α := α) (K := K)).1 lift_paced.2 all
  have e : (fun A => F ((reduction K (wire K G) fun a d => lastBy pick a d).run ((relay T K G α).run ((lift K G α).run A)))) =
      ((lift K G α).comp ((relay T K G α).comp ((reduction K (wire K G) fun a d => lastBy pick a d).comp L))).run :=
    funext fun A => (((run _).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm
  rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2.2.2) _ kinds _ _ 8 (Made.reads_comp lift_reads ra)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Making.calls G) fun N => ?_).1 _ _ _ top fun _ s v => ft _ v.2.2.2)
    ⟨fun | .inl z => z.elim | .inr (.inl z) => flat_side (α := α) (T := T) (K := K) z | .inr (.inr (.inl (.inl z))) => flat_cell z | .inr (.inr (.inl (.inr z))) => flat_extra z
          | .inr (.inr (.inr z)) => u.1 z,
      fun | .inl z => z.elim | .inr (.inl z) => side_kind (α := α) (T := T) (K := K) z | .inr (.inr (.inl (.inl z))) => up (cell_kind z) | .inr (.inr (.inl (.inr z))) => extra_kind z
          | .inr (.inr (.inr z)) => up (List.mem_append_left _ (u.2 z))⟩
    small' sm' (.inl le_rfl)⟩
  simp only [Making.calls, stride, Nat.zero_add, max_self, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_comm 1927, Nat.mul_comm G.n]; omega
theorem forgerIn : ChosenMoves.ForgerInBound := fun G T K κ _ _ _ _ _ ok s c => by
  have a := around (T := T) (K := K) (passedOn G) ok (KeyOnly.shapesL G κ false).1 (Hop.small_const Common.Out)
  have b := around (T := T) (K := K) (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2 (Hop.small_const Common.Out)
  exact ⟨circuit_of a s c fun _ => nma_tables, circuit_of b s c fun _ e => (LightSimulator.sameAdvantage G κ false _ [] ok).1.symm.trans (nma_tables e)⟩
theorem finderIn : ChosenMoves.FinderInBound := fun G T K κ _ _ _ _ _ _ ok s c => by
  have same (B) : ∀ k, Quantum.SameOnTables (fun _ => true) ((LightSimulator.findingLate G true κ).run B k) (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) k) :=
    fun k σ h s _ => ((LightSimulator.servesLate G ok).2 κ true).2.1 B k σ h s
  have a := around (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2 (Hop.small_const _)
  have b := around (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2 (Hop.small_const _)
  exact ⟨circuit_of a s c fun _ e => ⟨congrArg (· + _) (sign_tables e), recover_tables e⟩, circuit_of b s c fun _ e =>
    ⟨congrArg (· + _) ((sign_tables (same _)).symm.trans (sign_tables e)), (recover_tables (same _)).symm.trans (recover_tables e)⟩⟩
theorem solver_around (ok : G.Ok) (named) (win : Goal (layered (wire K G)) α) (m) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) :
    ∃ ans, Growing ((lift K G α).comp (attacking T K named win m)) Call.isOra (fun _ => false)
      (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named (wire K G) win).run ((relay T K G α).run ((lift K G α).run A))))
      (fun s => ((), s.2.1.1, (), ())) (fun _ _ => True) ans kinds 4 (solverCalls G) 8 := by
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
  have top := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ra).1 (lift_paced (α := α) (K := K)).1 lift_paced.2 all
  rw [show (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named (wire K G) win).run ((relay T K G α).run ((lift K G α).run A)))) =
      ((lift K G α).comp (attacking T K named win m)).run from funext fun A => ((Hop.composes ..).symm.trans (Hop.composes ..).symm).trans (Hop.composes ..).symm]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds _ _ 8 (Made.reads_comp lift_reads ra)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (solverCalls G) fun N => ?_).1 _ _ _ top fun _ _ _ => trivial)
    ⟨fun z => ?_, fun z => ?_⟩ small' ⟨0, fun _ h => nomatch h⟩ (.inl le_rfl)⟩
  · simp only [solverCalls, max_self, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_comm G.n, Nat.add_mul]; omega
  · rcases z with z | z | (((z | z) | z) | z) | z
    exacts [z.elim, flat_side (α := α) (T := T) (K := K) z, KeyOnly.flat_ora.1 z, flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with z | z | (((z | z) | z) | z) | z
    exacts [z.elim, side_kind (α := α) (T := T) (K := K) z, up (List.mem_append_left _ (KeyOnly.ans_kind z)), up (point_kind z), more_kind z, own_kind z, z.elim]
theorem solversIn : ChosenMoves.SolversInBound := fun G T K α named win m A q d h N ok few s c => by
  obtain ⟨ans, r⟩ := solver_around (T := T) (K := K) ok named win m few
  obtain ⟨V, f, g, code, side, e⟩ := ((r.2.2.2.2.2.2 A q d h N s).1 c).2
  refine ⟨V, f, g, code, side, fun b => ⟨e b, ?_⟩⟩
  have t := fun i σ hh t => (e b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
  unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
  exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
theorem solversEvery : ChosenMoves.SolversUnderEachCode := fun G T K α named win m A q d h N ok few s c => by
  intro L n B V _ _ code side inj b
  obtain ⟨ans, r⟩ := solver_around (T := T) (K := K) ok named win m few
  have e := Further.each_code r s c V code side inj b
  refine ⟨e, ?_⟩
  have t := fun i σ hh t => e.2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
  unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
  exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
theorem sending : ChosenMoves.SolversSend := fun G T K α named win m ok => by
  have a : Hop.Sending (lift K G α) Call.isOra Threshold.Move.isOracle fun N => N :=
    (paced_counts _ _ _ _ _ _ Unit _ _ _ _ _ _ _ _ _ (fun N => N) fun N => by omega).2 _ (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lift_reads).1 (lift_paced (α := α) (K := K)).2
  exact fun A N h => Hop.sendingCompose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a (Further.sending G T K α named win m ok) A N h
theorem algorithms : ChosenMoves.AreAlgorithms := fun G T K ok => by
  refine ⟨fun κ => ?_, fun _ named win m few => solver_around ok named win m few⟩
  have a := around (T := T) (K := K) (passedOn G) ok (KeyOnly.shapesL G κ false).1 (Hop.small_const Common.Out)
  have b := around (T := T) (K := K) (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2 (Hop.small_const Common.Out)
  have c := around (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2 (Hop.small_const _)
  have d := around (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2 (Hop.small_const _)
  exact ⟨a, b, c, d⟩
theorem solved {named} {win : Goal (layered (wire K G)) α} {m} {A : Quantum.Attacker (Party G → Option (Dig × Dig)) (ChosenMoves.Call G) ChosenMoves.Call.Reply α} {q d h N} (ok : G.Ok) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5)
    (s : Common.Sends ChosenMoves.Call.isOra A.shadow N) (c : A.Caps ChosenMoves.Call.isOra 1 q d h) :
    Solved T K named win m A q d (solverCalls G N + 4 * h) (RealKem.advantage K (wire K G) named win m ((relay T K G α).run ((lift K G α).run A.shadow))) :=
  ⟨solversIn G T K α named win m A q d h N ok few s c, solversEvery G T K α named win m A q d h N ok few s c⟩
theorem byFinder (t : Transfer) (b : SecretByFinder) : ChosenMoves.SecretQuantumByFinder := fun G T K r n d h M S A u c f a m =>
  near_down (b G T K n d h M S _ u.kem u.even c f ((lift_gains m.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a))
    ((lift_gains m.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a)) (ChosenMoves.lift_paced m)) ((t G K r u).2 _)
theorem unforgeableBy (u : ChosenMoves.UnforgeableQuantum) : UnforgeableByCircuits := fun G T K r n d h M S A su cd fi c p => by
  intro m N v c' B n'
  exact ⟨_, fun named => RealKem.advantage K (wire K G) named forged (2 ^ 8 * S) ((relay T K G _).run ((lift K G _).run A.shadow)), fun κ => forgerIn G T K κ A n d h M fi.1.1 p.1 c,
    fun _ => solved fi.1.1 (Making.Shape.solvers G T K fi.1.1).2.1 p.1 c, u G T K r n d h M S A su cd fi c p⟩
theorem secretBy (u : ChosenMoves.SecretQuantum) : SecretByCircuits := fun G T K r n d h M S pre A su cd fi c p => by
  intro m N v c' B n'
  exact ⟨_, fun named => RealKem.advantage K (wire K G) named (RealKem.exposed (wire K G)) (2 ^ 8 * S) ((relay T K G _).run ((lift K G _).run A.shadow)), fun κ => finderIn G T K κ pre A n d h M fi.1.1 p.1 c,
    fun _ => solved fi.1.1 (Making.Shape.solvers G T K fi.1.1).2.2 p.1 c, u G T K r n d h M S pre A su cd fi c p⟩
end Refine.MoulinHelpedSealed.ChosenMoves.Shape
