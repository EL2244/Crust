import MoulinHelped.Sealed.Keys.RealKem.Algorithm.Statement
import MoulinHelped.Sealed.Keys.RealKem.Proof.CountsLast
import MoulinHelped.Proof.ManyKeys.Row
import Moulin.Proof.Gauss.Wide.Plant
/-! # The shape of the reduction and of the solvers -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.RealKem.Shape
open MoulinMajority Classical Finset Function Common Common.Threshold Common.Hop
open MoulinHelped.Sealed.Shape (source Single single_source pay_serve circuit_of nma_tables sign_tables)
open MoulinHelped.Sealed.Keys.Shape (cost more_kind extra_kind flat_extra)
variable {G : Setup} {α : Type} {K : MoulinHelped.Kem} {W : Wire G}

theorem up {β : Type} (m : β ∈ Sealed.kinds) : β ∈ kinds := List.mem_append_left _ m
theorem reply_kind (x : Threshold.Move (real K W)) (h : x.isOracle) : x.Reply ∈ kinds := by
  rcases x with ((z | z) | z) | _ | _ | _ <;> try cases h
  exacts [up (List.mem_append_left _ (KeyOnly.ans_kind z)), up (Sealed.Shape.point_kind z), more_kind z]
theorem small : Small (Threshold.Move.isOracle (S := real K W)) Threshold.Move.Reply :=
  Hop.small_of_kinds kinds (fun β m => (List.mem_append.1 m).elim (fun m => (List.mem_append.1 m).elim ((KeyOnly.shapes G 0).1.1 β) fun m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance) fun m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> infer_instance) reply_kind
theorem route_costs (x : Call G) (s) : Pay (fun x => (Sum.elim Move.isOra (fun _ : Cell G ⊕ Extra G => true) x).toNat) (route x s) (cost x) fun _ => True := by
  rcases x with x | x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (pay_serve x s).via fun y => .ask (Sum.inr (Sum.inl y)) id le_rfl fun _ => trivial,
    .ask (Sum.inr (Sum.inr x)) _ one_le_two fun _ => trivial]
theorem paced (pick : Pick G α) (ok : G.Ok) : let L := reduction K W fun a d => lastBy pick a d
    Hop.Paced L Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) (fun _ s => s.2.1.1.Fit fun _ => True) 0 (1564 * G.n + 600592) (fun _ => 0) ∧
    Hop.Paced L Threshold.Move.isOracle (onBelow (!Move.isOra ·)) (fun _ s => s.2.1.1.Fit fun _ => True) 0 1927 fun _ => 1 := by
  have z (x : Move G) (o) (n : ¬ x.isOra) : cost (.inl (x, o)) ≤ 0 := by simp only [cost]; simpa using n
  have h : Dues (G := G) cost (fun _ => True) 1 0 2 0 := ⟨⟨fun x n => z x _ fun w => n (by simp [apart, w]), fun _ _ => le_rfl⟩, fun _ _ _ _ _ => z _ _ nofun, fun _ => le_rfl,
    fun x n => by cases x <;> first | exact le_rfl | exact n.elim, fun _ _ => le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
    fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => rfl, fun _ _ => le_rfl⟩
  have h' := dues_of (G := G) (Sum.elim (fun y => !y.1.isOra) fun _ => false) (o := 0) (m := 1) (e := 0) (fun _ => le_rfl) (fun _ _ _ => Bool.toNat_le _)
    (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => rfl
  have f₁ : fee G 1 (3 * 0) 2 0 = 1564 * G.n + 600592 := by unfold fee; omega
  have f₂ : fee G 0 (3 * 1) 0 1 = 1927 := by simp [fee]
  exact ⟨⟨fun i => (pays_first h route_costs _ i).spends le_rfl fun _ _ v _ => v,
      fun x s _ u v => (pays_host h route_costs ok _ x s u v).spends f₁.le fun _ _ v _ => v, fun f s _ _ => (pays_last h route_costs f s).calls, fun _ _ v => v⟩,
    ⟨fun i => (pays_first h' (route_pays (!Move.isOra ·)) _ i).spends le_rfl fun _ _ v _ => v,
      fun x s _ u v => (pays_host h' (route_pays (!Move.isOra ·)) ok _ x s u v).spends f₂.le fun _ _ v _ => v,
      fun f s _ _ => (pays_last h' (route_pays (!Move.isOra ·)) f s).calls, fun _ _ v => v⟩⟩
theorem behind (pick : Pick G α) (ok : G.Ok) {I' Q' β T : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → T} {fits} (h : KeyOnly.Shape L o' F data fits) (sm' : Small o' R') :
    ∃ ans, Growing ((reduction K W fun a d => lastBy pick a d).comp L) Threshold.Move.isOracle o' (fun A => F ((reduction K W fun a d => lastBy pick a d).run A))
      (fun s => ((s.1.1, s.1.2.1.1.pads, s.1.2.1.1.left, s.1.2.2), data s.2)) (fun _ d => fits d.2) ans kinds 1 (calls G) 1 := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, fw⟩ := h
  have low : Hop.Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced (K := K) (W := W) pick ok).1 (paced pick ok).2 low
  have e : (fun A => F ((reduction K W fun a d => lastBy pick a d).run A)) = ((reduction K W fun a d => lastBy pick a d).comp L).run :=
    funext fun A => (run _).trans (Hop.composes ..).symm
  rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2) _ kinds _ _ 1 (Made.reads_comp (reads _) r)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (calls G) fun N => ?_).1 _ _ _ all fun _ s v => ft _ v.2)
    ⟨fun | .inl (.inl z) => Sealed.Shape.flat_cell z | .inl (.inr z) => flat_extra z | .inr z => u.1 z,
      fun | .inl (.inl z) => up (Sealed.Shape.cell_kind z) | .inl (.inr z) => extra_kind z | .inr z => up (List.mem_append_left _ (u.2 z))⟩
    small sm' (.inr (.inr ⟨KeyOnly.Forwards.comp (fun x s h => ?_) fw, le_rfl⟩))⟩
  · simp only [calls, max_self, Nat.mul_one, Nat.mul_comm 1927]; omega
  · rw [show (reduction K W fun a d => lastBy pick a d).host x s = _ from host_eq _ s x h]
    rcases x with ((z | z) | z) | _ | _ | _ <;> try cases h
    · exact .inr ⟨.inl (.online (.ora z)), rfl, rfl, rfl⟩
    · rw [routine]
      obtain ⟨_, e⟩ | ⟨c, e', e⟩ := single_source (s.2.1.1.pads, s.2.1.1.left, s.2.2) z <;> rw [e]
      exacts [.inl ⟨_, rfl⟩, .inr ⟨.inr (.inl c), e', rfl, rfl⟩]
    · exact .inr ⟨.inr (.inr (met K s.1 z).1), (met K s.1 z).2, rfl, rfl⟩
theorem forgers : ForgersAreAlgorithms := fun G K W κ ok => by
  have a := behind (K := K) (W := W) (passedOn G) ok (KeyOnly.shapesL G κ false).1 (Hop.small_const Common.Out)
  have b := behind (K := K) (W := W) (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2 (Hop.small_const Common.Out)
  exact ⟨a, b⟩
theorem finders : FindersAreAlgorithms := fun G K W κ ok => by
  have a := behind (K := K) (W := W) (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2 (Hop.small_const _)
  have b := behind (K := K) (W := W) (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2 (Hop.small_const _)
  exact ⟨a, b⟩
theorem forgerIn : ForgerInBound := fun G K W κ _ _ _ _ _ ok s c =>
  ⟨circuit_of (forgers G K W κ ok).1 s c fun _ => nma_tables,
    circuit_of (forgers G K W κ ok).2 s c fun _ e => (LightSimulator.sameAdvantage G κ false _ [] ok).1.symm.trans (nma_tables e)⟩
theorem finderIn : FinderInBound := fun G K W κ _ _ _ _ _ _ ok s c =>
  have same (B) : ∀ k, Quantum.SameOnTables (fun _ => true) ((LightSimulator.findingLate G true κ).run B k) (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) k) :=
    fun k σ h s _ => ((LightSimulator.servesLate G ok).2 κ true).2.1 B k σ h s
  ⟨circuit_of (finders G K W κ ok).1 s c fun _ e => ⟨congrArg (· + _) (sign_tables e), recover_tables e⟩,
    circuit_of (finders G K W κ ok).2 s c fun _ e => ⟨congrArg (· + _) ((sign_tables (same _)).symm.trans (sign_tables e)),
      (recover_tables (same _)).symm.trans (recover_tables e)⟩⟩

/-! ## The solvers of IND-CCA2 -/
def forward : (x : Threshold.Move (real K W)) → Solving G x.Reply
  | .oracle z => oracle z
  | .step .. | .corrupt _ | .ideal .. => .ret none
theorem flat_own : Flat (Own.law (G := G)) := fun z => by cases z <;> exact ⟨_, inferInstance, rfl⟩
theorem own_kind (z : Own G) : z.Ans ∈ kinds := by cases z <;> simp [kinds, Sealed.kinds]
theorem solver_grows (ok : G.Ok) (named) (win : Goal (layered W) α) (m) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) :
    ∃ ans, Growing (attacking K named W win m) Threshold.Move.isOracle (fun _ => false)
      (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named W win).run A)) (fun _ => ((), ())) (fun _ _ => True) ans kinds 1 (solverCalls G) 1 := by
  have r : (solver K named W win).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have r' : (ManyKeys.toMany (kit K G m)).Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ x => Prod.fst <$> (ManyKeys.toMany (kit K G m)).host x (0, []))
    fun _ => 1 := ⟨fun _ _ u => (nomatch u), fun _ _ _ u => nomatch u⟩
  have own : Hop.Paced (solver K named W win) Threshold.Move.isOracle (Sum.elim (fun _ => false) fun _ => true) (fun _ => Fit) 0 (14 * G.n + 5120) fun _ => 5 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 1) (d := 0) (e := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => Pay.calls (P := fun _ => True) (.map _
        (((Pay.ofCalls (k := 1) (w := fun _ => 1) (few a _) fun _ => le_rfl).up (Nat.mul_one _).le).via fun z => .ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => trivial)),
      fun _ _ v => v⟩
  have sent : Hop.Paced (solver K named W win) Threshold.Move.isOracle (onBelow (!(fun _ => false) ·)) (fun _ => Fit) 0 (8 * G.n + 4096) fun _ => 0 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 0) (d := 1) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => (solver_last _ a s).calls, fun _ _ v => v⟩
  have st := ManyKeys.many_steps (kit K G m)
  have low : Hop.Paced (ManyKeys.toMany (kit K G m)) (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ _ => True) 0 0 fun _ => 0 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have all := Hop.Paced.comp (ManyKeys.many_profile _) own sent low
  rw [show (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named W win).run A)) = (attacking K named W win m).run from funext fun A => (Hop.composes ..).symm]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds _ _ 1 (Made.reads_comp r r')
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (solverCalls G) fun N => ?_).1 _ _ _ all fun _ _ _ => trivial)
    ⟨fun z => ?_, fun z => ?_⟩ small ⟨0, fun _ h => nomatch h⟩ (.inr (.inr ⟨fun x s h => ?_, le_rfl⟩))⟩
  · simp only [solverCalls, max_self, Nat.mul_one, Nat.mul_zero, Nat.add_zero]; omega
  · rcases z with (((z | z) | z) | z) | z
    exacts [KeyOnly.flat_ora.1 z, Sealed.Shape.flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with (z | z) | z
    exacts [reply_kind (K := K) (W := W) (.oracle z) rfl, own_kind z, z.elim]
  · cases x with
    | oracle z => exact .inr ⟨.inr (.inl (.inl z)), rfl, rfl, rfl⟩
    | _ => cases h
theorem solvers : SolversAreAlgorithms := fun G K W ok => ⟨fun _ named win m few => solver_grows ok named win m few,
  fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩,
  fun a _ => by cases a; exacts [⟨by simp, fun _ => trivial⟩, trivial, trivial]⟩
theorem solversIn : SolversInBound := fun G K W α named win m A q d h N ok few s c => by
  obtain ⟨ans, r⟩ := solver_grows (K := K) ok named win m few
  obtain ⟨V, f, g, code, side, e⟩ := ((r.2.2.2.2.2.2 A q d h N s).1 c).2
  refine ⟨V, f, g, code, side, fun b => ⟨e b, ?_⟩⟩
  have t := fun i σ hh t => (e b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
  unfold advantage ManyKeys.advantage ManyKeys.cca
  exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
end MoulinHelped.Sealed.Keys.RealKem.Shape
