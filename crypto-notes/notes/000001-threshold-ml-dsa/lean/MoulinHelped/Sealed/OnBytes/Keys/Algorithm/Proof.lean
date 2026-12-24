import MoulinHelped.LateNames.Light.More
import MoulinHelped.Sealed.OnBytes.Keys.Algorithm.Statement
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.CountsLast
import MoulinHelped.Sealed.OnBytes.Keys.Tables.Counts
import MoulinHelped.LateNames.Light.Proof
import MoulinHelped.Proof.ManyKeys.Row
import Moulin.Proof.Gauss.Wide.Plant
/-! # The shape of the relay, the reduction and the solvers -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Shape
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sealed.OnBytes.Shape (pay_serve circuit_of nma_tables sign_tables flat_cell cell_kind point_kind flat_fun fun_kind)
open RealKem (reduction solver kit pays_first pays_host pays_last route_pays pay_solver solver_first solver_last)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinHelped.Kem} {W : Wire G}

theorem up {β : Type} (m : β ∈ OnBytes.kinds) : β ∈ kinds := List.mem_append_left _ m
theorem more_kind (x : More G) : x.Ans ∈ kinds := by cases x <;> simp [kinds, OnBytes.kinds]
theorem extra_kind (c : Extra G) : c.Ans ∈ kinds := by
  cases c with
  | base x => exact more_kind x
  | _ => simp [kinds, OnBytes.kinds]
theorem flat_extra : Flat (Extra.law (G := G)) := fun c => by
  cases c with
  | base x => cases x <;> exact ⟨_, inferInstance, rfl⟩
  | _ => exact ⟨_, inferInstance, rfl⟩
theorem flat_side : Flat (relay T K G α).ν := fun
  | .inl (.inl f) => flat_fun f | .inl (.inr x) => flat_cell (.base x) | .inr x => flat_extra (.base x)
theorem side_kind : ∀ z, (relay T K G α).V z ∈ kinds
  | .inl (.inl f) => up (fun_kind f) | .inl (.inr x) => up (point_kind x) | .inr x => more_kind x
theorem small : Small (Threshold.Move.isOracle (S := onBytes T K G)) Threshold.Move.Reply :=
  Hop.small_of_kinds kinds (fun β m => (List.mem_append.1 m).elim (fun m => (List.mem_append.1 m).elim ((KeyOnly.shapes G 0).1.1 β) fun m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance) fun m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> infer_instance) fun x h => by
    rcases x with ((z | f | z) | z) | _ | _ | _ <;> try cases h
    exacts [up (List.mem_append_left _ (KeyOnly.ans_kind z)), up (fun_kind f), up (point_kind z), more_kind z]

/-! ## The relay -/
theorem relay_reads : (relay T K G α).Reads Threshold.Move.isOracle Threshold.Move.isOracle (fun s => (s.1, s.2.1))
    (fun t x => Prod.fst <$> (relay T K G α).host x (t.1, t.2, fun _ => [])) (· + 1) := by
  have e (z) (s : (relay T K G α).σ) : (Prod.fst <$> (relay T K G α).host (.oracle z) s) = (back T s.1 s.2.1 z).via (asMove T K) :=
    (Functor.map_map ..).trans (id_map' _)
  refine ⟨fun s x u => ?_, fun t x k u => ?_⟩
  · cases x with
    | oracle z => exact (congrArg (fun p => (·, s) <$> p) (e z (s.1, s.2.1, fun _ => []))).symm
    | _ => cases u
  · cases x with
    | oracle z => exact (e z (t.1, t.2, fun _ => [])).symm ▸ (short_back ..).weigh k
    | _ => cases u
theorem relay_paced :
    Hop.Paced (relay T K G α) Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) (fun _ _ => True) 1 8 (fun _ => 0) ∧
    Hop.Paced (relay T K G α) Threshold.Move.isOracle (onBelow (!Threshold.Move.isOracle ·)) (fun _ _ => True) G.n 1 fun _ => 0 := by
  have two {β} {p : Wides G β} (h : Short p) : Law.Calls (Sum.elim (marked T (K := K)) fun _ => true) (p.via (asMove T K)) (2 * 1) := by
    cases h with
    | below => exact ⟨one_le_two, fun _ => trivial⟩
    | side => exact ⟨one_le_two, fun _ => trivial⟩
    | both => exact ⟨one_le_two, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩
  refine ⟨⟨fun i => Law.spends_of_calls (k := 0 * G.n + 1) (calls_le (m := 1) (calls_each (k := 0) fun j => ⟨le_rfl, fun _ => trivial⟩)
        (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl) (by omega) fun _ _ _ => trivial,
      fun x s _ u _ => Law.spends_of_calls (n := 8) ?_ le_rfl fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ v => v⟩,
    ⟨fun i => Law.spends_of_calls (first_calls (k := 1) i fun _ => le_rfl) (by omega) fun _ _ _ => trivial,
      fun x s _ u _ => Law.spends_of_calls (host_calls (α := α) x s).2.1 (Bool.toNat_le _) fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ v => v⟩⟩
  cases x with
  | oracle z => exact (u rfl).elim
  | corrupt i => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | ideal c j => exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | step i run x => exact calls_le (m := 0) (ordered_calls (α := α) s i x _ 2 fun z => two (short_back ..)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl

/-! ## The forger and the finder -/
/-- The calls of oracles, below or private, that a call of the books causes. -/
def cost : Call G → ℕ
  | .inl x => x.1.isOra.toNat
  | .inr (.inl x) => OnBytes.Shape.cost (G := G) (.inr x)
  | .inr (.inr _) => 2
theorem route_costs (x : Call G) (s) : Pay (fun x => (Sum.elim Move.isOra (fun _ : Cell G ⊕ Extra G => true) x).toNat) (route x s) (cost x) fun _ => True := by
  rcases x with x | x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (pay_serve x s).via fun y => .ask (Sum.inr (Sum.inl y)) id le_rfl fun _ => trivial,
    .ask (Sum.inr (Sum.inr x)) _ one_le_two fun _ => trivial]
theorem paced (pick : Pick G α) (ok : G.Ok) : let L := reduction K W fun a d => lastBy pick a d
    Hop.Paced L Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) (fun _ s => s.2.1.1.Fit fun _ => True) 0 (1576 * G.n + 600594) (fun _ => 0) ∧
    Hop.Paced L Threshold.Move.isOracle (onBelow (!Move.isOra ·)) (fun _ s => s.2.1.1.Fit fun _ => True) 0 1927 fun _ => 1 := by
  have z (x : Move G) (o) (n : ¬ x.isOra) : cost (.inl (x, o)) ≤ 0 := by simp only [cost]; simpa using n
  have h : Dues (G := G) cost (fun _ => True) 1 0 2 0 := ⟨⟨fun x n => z x _ fun w => n (by simp [apart, w]), fun _ _ => le_rfl⟩, fun _ _ _ _ _ => z _ _ nofun, fun _ => le_rfl,
    fun x n => by cases x <;> first | exact le_rfl | exact n.elim, fun _ _ => le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
    fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => rfl, fun _ _ => le_rfl⟩
  have h' := dues_of (G := G) (Sum.elim (fun y => !y.1.isOra) fun _ => false) (o := 0) (m := 1) (e := 0) (fun _ => le_rfl) (fun _ _ _ => Bool.toNat_le _)
    (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => rfl
  have f₁ : fee G 1 (3 * 0) 2 0 = 1576 * G.n + 600594 := by unfold fee; omega
  have f₂ : fee G 0 (3 * 1) 0 1 = 1927 := by simp [fee]
  exact ⟨⟨fun i => (pays_first h route_costs _ i).spends le_rfl fun _ _ v _ => v,
      fun x s _ u v => (pays_host h route_costs ok _ x s u v).spends f₁.le fun _ _ v _ => v, fun f s _ _ => (pays_last h route_costs f s).calls, fun _ _ v => v⟩,
    ⟨fun i => (pays_first h' (route_pays (!Move.isOra ·)) _ i).spends le_rfl fun _ _ v _ => v,
      fun x s _ u v => (pays_host h' (route_pays (!Move.isOra ·)) ok _ x s u v).spends f₂.le fun _ _ v _ => v,
      fun f s _ _ => (pays_last h' (route_pays (!Move.isOra ·)) f s).calls, fun _ _ v => v⟩⟩
theorem behind (pick : Pick G α) (ok : G.Ok) {I' Q' β S : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → S} {fits} (h : KeyOnly.Shape L o' F data fits) (sm' : Small o' R') :
    ∃ ans, Growing ((relay T K G α).comp ((reduction K T.wire fun a d => lastBy pick a d).comp L)) Threshold.Move.isOracle o'
      (fun A => F ((reduction K T.wire fun a d => lastBy pick a d).run ((relay T K G α).run A)))
      (fun s => ((s.1.1, s.1.2.1), (s.2.1.1, s.2.1.2.1.1.pads, s.2.1.2.1.1.left, s.2.1.2.2), data s.2.2)) (fun _ d => fits d.2.2) ans kinds 2 (calls G) 4 := by
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, -⟩ := h
  have low : Hop.Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced (K := K) (W := T.wire) pick ok).1 (paced pick ok).2 low
  have rm := Made.reads_comp (RealKem.reads (K := K) (W := T.wire) fun a d => lastBy pick a d) r
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := α) (T := T) (K := K)).1 relay_paced.2 mid
  have e : (fun A => F ((reduction K T.wire fun a d => lastBy pick a d).run ((relay T K G α).run A))) =
      ((relay T K G α).comp ((reduction K T.wire fun a d => lastBy pick a d).comp L)).run :=
    funext fun A => ((run _).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm
  rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2.2) _ kinds _ _ 4 (Made.reads_comp relay_reads rm)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (calls G) fun N => ?_).1 _ _ _ all fun _ s v => ft _ v.2.2)
    ⟨fun | .inl z => flat_side (α := α) (T := T) (K := K) z | .inr (.inl (.inl z)) => flat_cell z | .inr (.inl (.inr z)) => flat_extra z | .inr (.inr z) => u.1 z,
      fun | .inl z => side_kind (α := α) (T := T) (K := K) z | .inr (.inl (.inl z)) => up (cell_kind z) | .inr (.inl (.inr z)) => extra_kind z
          | .inr (.inr z) => up (List.mem_append_left _ (u.2 z))⟩
    small sm' (.inl le_rfl)⟩
  simp only [calls, stride, max_self, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_comm 1927, Nat.mul_comm G.n]; omega
theorem forgers : ForgersAreAlgorithms := fun G T K κ ok => by
  have a := behind (T := T) (K := K) (passedOn G) ok (KeyOnly.shapesL G κ false).1 (Hop.small_const Common.Out)
  have b := behind (T := T) (K := K) (passedOn G) ok ((LightSimulator.servesLate G ok).2 κ false).1.2 (Hop.small_const Common.Out)
  exact ⟨a, b⟩
theorem finders : FindersAreAlgorithms := fun G T K κ ok => by
  have a := behind (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok (KeyOnly.shapesL G κ true).2 (Hop.small_const _)
  have b := behind (T := T) (K := K) (fun same (a : Guess G) d l => a.win (d.place same l)) ok ((LightSimulator.servesLate G ok).2 κ true).2.2 (Hop.small_const _)
  exact ⟨a, b⟩
theorem forgerIn : ForgerInBound := fun G T K κ _ _ _ _ _ ok s c =>
  ⟨circuit_of (forgers G T K κ ok).1 s c fun _ => nma_tables,
    circuit_of (forgers G T K κ ok).2 s c fun _ e => (LightSimulator.sameAdvantage G κ false _ [] ok).1.symm.trans (nma_tables e)⟩
theorem finderIn : FinderInBound := fun G T K κ _ _ _ _ _ _ ok s c =>
  have same (B) : ∀ k, Quantum.SameOnTables (fun _ => true) ((LightSimulator.findingLate G true κ).run B k) (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) k) :=
    fun k σ h s _ => ((LightSimulator.servesLate G ok).2 κ true).2.1 B k σ h s
  ⟨circuit_of (finders G T K κ ok).1 s c fun _ e => ⟨congrArg (· + _) (sign_tables e), recover_tables e⟩,
    circuit_of (finders G T K κ ok).2 s c fun _ e => ⟨congrArg (· + _) ((sign_tables (same _)).symm.trans (sign_tables e)),
      (recover_tables (same _)).symm.trans (recover_tables e)⟩⟩

/-! ## The solvers of IND-CCA2 -/
def forward : (x : Threshold.Move (RealKem.real K W)) → RealKem.Solving G x.Reply
  | .oracle z => RealKem.oracle z
  | .step .. | .corrupt _ | .ideal .. => .ret none
theorem flat_own : Flat (RealKem.Own.law (G := G)) := fun z => by cases z <;> exact ⟨_, inferInstance, rfl⟩
theorem own_kind (z : RealKem.Own G) : z.Ans ∈ kinds := by cases z <;> simp [kinds, OnBytes.kinds]
theorem solver_grows (ok : G.Ok) (named) (win : Goal (layered (T.wire (G := G))) α) (m) (few : ∀ a g, Law.Calls (fun _ => true) (win a g) 5) :
    ∃ ans, Growing (attacking T K named win m) Threshold.Move.isOracle (fun _ => false)
      (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named T.wire win).run ((relay T K G α).run A)))
      (fun s => ((s.1.1, s.1.2.1), (), ())) (fun _ _ => True) ans kinds 2 (solverCalls G) 4 := by
  have r : (solver K named T.wire win).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have r' : (ManyKeys.toMany (kit K G m)).Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ x => Prod.fst <$> (ManyKeys.toMany (kit K G m)).host x (0, []))
    fun _ => 1 := ⟨fun _ _ u => (nomatch u), fun _ _ _ u => nomatch u⟩
  have own : Hop.Paced (solver K named T.wire win) Threshold.Move.isOracle (Sum.elim (fun _ => false) fun _ => true) (fun _ => RealKem.Fit) 0 (16 * G.n + 5224) fun _ => 5 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 1) (d := 0) (e := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => Pay.calls (P := fun _ => True) (.map _
        (((Pay.ofCalls (k := 1) (w := fun _ => 1) (few a _) fun _ => le_rfl).up (Nat.mul_one _).le).via fun z => .ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => trivial)),
      fun _ _ v => v⟩
  have sent : Hop.Paced (solver K named T.wire win) Threshold.Move.isOracle (onBelow (!(fun _ => false) ·)) (fun _ => RealKem.Fit) 0 (16 * G.n + 8192) fun _ => 0 :=
    ⟨fun i => (solver_first i).spends le_rfl fun _ _ v _ => v, fun x s _ u v => (pay_solver ok (a := 0) (d := 1) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (by unfold price rate; omega) x s u v).spends le_rfl fun _ _ v _ => v, fun a s _ _ => (solver_last _ a s).calls, fun _ _ v => v⟩
  have st := ManyKeys.many_steps (kit K G m)
  have low : Hop.Paced (ManyKeys.toMany (kit K G m)) (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ _ => True) 0 0 fun _ => 0 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Hop.Paced.comp (ManyKeys.many_profile _) own sent low
  have rm := Made.reads_comp r r'
  have all := Hop.Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := α) (T := T) (K := K)).1 relay_paced.2 mid
  rw [show (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named T.wire win).run ((relay T K G α).run A))) = (attacking T K named win m).run from
    funext fun A => (Hop.composes ..).symm.trans (Hop.composes ..).symm]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds _ _ 4 (Made.reads_comp relay_reads rm)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (solverCalls G) fun N => ?_).1 _ _ _ all fun _ _ _ => trivial)
    ⟨fun z => ?_, fun z => ?_⟩ small ⟨0, fun _ h => nomatch h⟩ (.inl le_rfl)⟩
  · simp only [solverCalls, max_self, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_comm G.n, Nat.add_mul]; omega
  · rcases z with z | (((z | z) | z) | z) | z
    exacts [flat_side (α := α) (T := T) (K := K) z, KeyOnly.flat_ora.1 z, flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with z | (((z | z) | z) | z) | z
    exacts [side_kind (α := α) (T := T) (K := K) z, up (List.mem_append_left _ (KeyOnly.ans_kind z)), up (point_kind z), more_kind z, own_kind z, z.elim]
theorem solvers : SolversAreAlgorithms := fun G T K ok => ⟨fun _ named win m few => solver_grows ok named win m few,
  fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩,
  fun a _ => by cases a; exacts [⟨by simp, fun _ => trivial⟩, trivial, trivial]⟩
theorem solversIn : SolversInBound := fun G T K α named win m A q d h N ok few s c => by
  obtain ⟨ans, r⟩ := solver_grows (T := T) (K := K) ok named win m few
  obtain ⟨V, f, g, code, side, e⟩ := ((r.2.2.2.2.2.2 A q d h N s).1 c).2
  refine ⟨V, f, g, code, side, fun b => ⟨e b, ?_⟩⟩
  have t := fun i σ hh t => (e b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
  unfold RealKem.advantage ManyKeys.advantage ManyKeys.cca
  exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
end MoulinHelped.Sealed.OnBytes.Keys.Making.Shape
