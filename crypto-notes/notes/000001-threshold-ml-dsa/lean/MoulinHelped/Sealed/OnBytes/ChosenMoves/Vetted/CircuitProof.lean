import MoulinHelped.Sealed.OnBytes.ChosenMoves.Vetted.CircuitStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Algorithm.Proof
/-! # The shape of the solvers behind the layer -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Vetted
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sealed.OnBytes.Shape (nma_tables sign_tables)
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Shape (circuit_of paced relay_reads relay_paced flat_side side_kind flat_cell flat_extra cell_kind extra_kind small forward flat_own own_kind point_kind more_kind)
open RealKem (reduction solver kit pay_solver solver_first solver_last)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinHelped.Kem}

theorem vet_reads : (vet K G α).Reads Threshold.Move.isOracle Threshold.Move.isOracle (fun _ => ()) (fun _ x => .ask (.inl x) .ret) id :=
  ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => ⟨u, le_rfl, fun _ => trivial⟩⟩
theorem vet_paced : Hop.Paced (vet K G α) Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) (fun _ _ => True) 0 0 (fun _ => 0) ∧
    Hop.Paced (vet K G α) Threshold.Move.isOracle (onBelow (!Threshold.Move.isOracle ·)) (fun _ _ => True) 0 1 fun _ => 0 := by
  refine ⟨⟨fun _ => trivial, fun x s _ u _ => ?_, fun _ _ _ _ => trivial, fun _ _ v => v⟩, ⟨fun _ => trivial, fun x s _ u _ => ?_, fun _ _ _ _ => trivial, fun _ _ v => v⟩⟩
  all_goals
    cases x with
    | oracle => exact (u rfl).elim
    | step i run x =>
      have e := vetMove.eq_1 K s i run x
      show Law.Spends _ (Prog.via _ (vetMove K (.step i run x) s)) _ _
      erw [e]; split_ifs
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | _ => exact ⟨le_rfl, fun _ => trivial⟩
theorem behind (pick : Pick G α) (ok : G.Ok) {I' Q' β S : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → S} {fits} (h : KeyOnly.Shape L o' F data fits) (sm' : Small o' R') :
    ∃ ans, Growing ((vet K G α).comp ((relay T K G α).comp ((reduction K (wire K G) fun a d => lastBy pick a d).comp L))) Threshold.Move.isOracle o'
      (fun A => F ((reduction K (wire K G) fun a d => lastBy pick a d).run ((relay T K G α).run ((vet K G α).run A))))
      (fun s => ((), s.2.1.1, (s.2.2.1.1, s.2.2.1.2.1.1.who, s.2.2.1.2.1.1.pads, s.2.2.1.2.1.1.left, s.2.2.1.2.2), data s.2.2.2)) (fun _ d => fits d.2.2.2) ans kinds 4 (calls G) 8 := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, -⟩ := h
  have low : Hop.Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced (K := K) (W := (wire K G)) pick ok).1 (paced pick ok).2 low
  have rm := Made.reads_comp (RealKem.reads (K := K) (W := (wire K G)) fun a d => lastBy pick a d) r
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := α) (T := T) (K := K)).1 relay_paced.2 mid
  have rr := Made.reads_comp (relay_reads (α := α) (T := T) (K := K)) rm
  have top := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rr).1 (vet_paced (α := α) (K := K)).1 vet_paced.2 all
  have e : (fun A => F ((reduction K (wire K G) fun a d => lastBy pick a d).run ((relay T K G α).run ((vet K G α).run A)))) =
      ((vet K G α).comp ((relay T K G α).comp ((reduction K (wire K G) fun a d => lastBy pick a d).comp L))).run :=
    funext fun A => (((run _).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm
  rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2.2.2) _ kinds _ _ 8 (Made.reads_comp vet_reads rr)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (calls G) fun N => ?_).1 _ _ _ top fun _ s v => ft _ v.2.2.2)
    ⟨fun z => ?_, fun z => ?_⟩ small sm' (.inl le_rfl)⟩
  · refine le_of_eq ?_
    simp only [calls, stride, max_self]; ring
  · rcases z with z | z | (z | z) | z
    exacts [z.elim, flat_side (α := α) (T := T) (K := K) z, flat_cell z, flat_extra z, u.1 z]
  · rcases z with z | z | (z | z) | z
    exacts [z.elim, side_kind (α := α) (T := T) (K := K) z, Shape.up (cell_kind z), extra_kind z, Shape.up (List.mem_append_left _ (u.2 z))]
theorem solver_grows (ok : G.Ok) (named) (win : Goal (layered (wire K G)) α) (m) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) :
    ∃ ans, Growing ((vet K G α).comp (attacking T K named win m)) Threshold.Move.isOracle (fun _ => false)
      (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named (wire K G) win).run ((relay T K G α).run ((vet K G α).run A))))
      (fun s => ((), s.2.1.1, (), ())) (fun _ _ => True) ans kinds 4 (solverCalls G) 8 := by
  have r : (solver K named (wire K G) win).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have r' : (ManyKeys.toMany (kit K G m)).Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ x => Prod.fst <$> (ManyKeys.toMany (kit K G m)).host x (0, []))
    fun _ => 1 := ⟨fun _ _ u => (nomatch u), fun _ _ _ u => nomatch u⟩
  have own : Hop.Paced (solver K named (wire K G) win) Threshold.Move.isOracle (Sum.elim (fun _ => false) fun _ => true) (fun _ => RealKem.Fit) 0 (16 * G.n + 5224) fun _ => 5 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 1) (d := 0) (e := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => Pay.calls (P := fun _ => True) (.map _
        (((Pay.ofCalls (k := 1) (w := fun _ => 1) (few a _) fun _ => le_rfl).up (Nat.mul_one _).le).via fun z => .ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => trivial)),
      fun _ _ v => v⟩
  have sent : Hop.Paced (solver K named (wire K G) win) Threshold.Move.isOracle (onBelow (!(fun _ => false) ·)) (fun _ => RealKem.Fit) 0 (16 * G.n + 8192) fun _ => 0 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 0) (d := 1) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => (solver_last _ a s).calls, fun _ _ v => v⟩
  have st := ManyKeys.many_steps (kit K G m)
  have low : Hop.Paced (ManyKeys.toMany (kit K G m)) (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ _ => True) 0 0 fun _ => 0 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (ManyKeys.many_profile _) own sent low
  have rm := Made.reads_comp r r'
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := α) (T := T) (K := K)).1 relay_paced.2 mid
  have rr := Made.reads_comp (relay_reads (α := α) (T := T) (K := K)) rm
  have top := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rr).1 (vet_paced (α := α) (K := K)).1 vet_paced.2 all
  rw [show (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named (wire K G) win).run ((relay T K G α).run ((vet K G α).run A)))) = ((vet K G α).comp (attacking T K named win m)).run from
    funext fun A => ((Hop.composes ..).symm.trans (Hop.composes ..).symm).trans (Hop.composes ..).symm]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds _ _ 8 (Made.reads_comp vet_reads rr)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (solverCalls G) fun N => ?_).1 _ _ _ top fun _ _ _ => trivial)
    ⟨fun z => ?_, fun z => ?_⟩ small ⟨0, fun _ h => nomatch h⟩ (.inl le_rfl)⟩
  · simp only [solverCalls, max_self, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_comm G.n, Nat.add_mul]; omega
  · rcases z with z | z | (((z | z) | z) | z) | z
    exacts [z.elim, flat_side (α := α) (T := T) (K := K) z, KeyOnly.flat_ora.1 z, flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with z | z | (((z | z) | z) | z) | z
    exacts [z.elim, side_kind (α := α) (T := T) (K := K) z, Shape.up (List.mem_append_left _ (KeyOnly.ans_kind z)), Shape.up (point_kind z), more_kind z, own_kind z, z.elim]
theorem forgerIn : ForgerInBound := fun G T K κ _ _ _ _ _ ok s c => by
  have a := behind (T := T) (K := K) (passedOn G) ok (KeyOnly.shapesL G κ false).1 (Hop.small_const Common.Out)
  have b := behind (T := T) (K := K) (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2 (Hop.small_const Common.Out)
  exact ⟨circuit_of a s c fun _ => nma_tables, circuit_of b s c fun _ e => (LightSimulator.sameAdvantage G κ false _ [] ok).1.symm.trans (nma_tables e)⟩
theorem finderIn : FinderInBound := fun G T K κ _ _ _ _ _ _ ok s c => by
  have a := behind (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2 (Hop.small_const _)
  have b := behind (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2 (Hop.small_const _)
  have same (B) : ∀ k, Quantum.SameOnTables (fun _ => true) ((LightSimulator.findingLate G true κ).run B k) (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) k) :=
    fun k σ h s _ => ((LightSimulator.servesLate G ok).2 κ true).2.1 B k σ h s
  exact ⟨circuit_of a s c fun _ e => ⟨congrArg (· + _) (sign_tables e), recover_tables e⟩,
    circuit_of b s c fun _ e => ⟨congrArg (· + _) ((sign_tables (same _)).symm.trans (sign_tables e)), (recover_tables (same _)).symm.trans (recover_tables e)⟩⟩
theorem solversIn : SolversInBound := fun G T K α named win m A q d h N ok few s c => by
  obtain ⟨ans, r⟩ := solver_grows (T := T) (K := K) ok named win m few
  obtain ⟨V, f, g, code, side, e⟩ := ((r.2.2.2.2.2.2 A q d h N s).1 c).2
  refine ⟨V, f, g, code, side, fun b => ⟨e b, ?_⟩⟩
  have t := fun i σ hh t => (e b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
  unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
  exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Vetted
