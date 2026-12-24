import Refine.MoulinSealedBound.Algorithm.Statement
import MoulinMajority.Sealed.OnBytes.Algorithm.Proof
/-! # The layer that passes calls on keeps the shape of the reduction -/
noncomputable section
namespace Refine.MoulinSealedBound.Shape
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinMajority.Sealed.OnBytes MoulinMajority.Sealed.OnBytes.Shape
open MoulinMajority.Sessions (types Room)
variable {G : Setup} {V α : Type} {n₀ M₀ S₀ M : ℕ}

theorem lift_reads (N : Setting G V) : (lift N α).Reads Call.isOra Threshold.Move.isOracle (fun _ => ()) (fun _ x => Prod.fst <$> (lift N α).host x ()) id := by
  refine ⟨fun s x u => ?_, fun t x k u => ?_⟩
  · cases x <;> first | rfl | cases u
  · cases x with
    | step => cases u
    | _ => exact And.intro rfl ⟨le_rfl, fun _ => trivial⟩
theorem lift_paced (N : Setting G V) :
    Paced (lift N α) Call.isOra (Sum.elim Threshold.Move.isOracle fun _ => true) (fun _ _ => True) 0 0 (fun _ => 0) ∧
    Paced (lift N α) Call.isOra (onBelow (!Threshold.Move.isOracle ·)) (fun _ _ => True) 0 1 fun _ => 0 := by
  refine ⟨⟨fun _ => trivial, fun x s _ u _ => Law.spends_of_calls (n := 0) ?_ le_rfl fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ v => v⟩,
    ⟨fun _ => trivial, fun x s _ u _ => Law.spends_of_calls (n := 1) ?_ le_rfl fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ v => v⟩⟩ <;>
  cases x with
  | step i run x =>
    by_cases c : Short x
    · simp only [lift, if_pos c]; exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [lift, if_neg c]; trivial
  | _ => exact (u rfl).elim
theorem around (N : Setting G V) (pick : Pick N.form α Win) (ok : G.Ok) (room : Room N.form.driver n₀ M₀ S₀ M) {I' Q' β T : Type} {R' : Q' → Type}
    {L : Common.Layer Unit (Move.Reply (G := G)) Win I' R' β} {o' F} {data : L.σ → T} {fits} (h : KeyOnly.Shape L o' F data fits) (sm' : Small o' R') :
    ∃ ans, Growing ((lift N α).comp ((relay N α).comp ((unlayerBy N.form pick).comp L))) Call.isOra o'
      (fun A => F ((unlayerBy N.form pick).run ((relay N α).run (lifted N A))))
      (fun s => ((), (), (s.2.2.1.1.pads, s.2.2.1.1.left, s.2.2.1.2), data s.2.2.2)) (fun _ d => fits d.2.2.2) ans kinds 2 (Sealed.OnBytes.calls G n₀ M₀) 4 := by
  have sm := (KeyOnly.shapes G 0).1
  obtain ⟨run, ⟨ans, Inv, r, st, ft, -⟩, u, -⟩ := h
  have low : Paced L Move.isOra (Sum.elim o' fun _ => true) (fun _ => Inv) 4522 4522 fun _ => 4522 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have mid := Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ L _ _ _ _ _ r).1 (paced pick ok room).1 (paced pick ok room).2 low
  have rm := Made.reads_comp (reads pick) r
  have all := Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rm).1 (relay_paced (α := α) N).1 (relay_paced N).2 mid
  have ra := Made.reads_comp (relay_reads (α := α) N) rm
  have top := Paced.comp (Made.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ra).1 (lift_paced (α := α) N).1 (lift_paced N).2 all
  have e : (fun A => F ((unlayerBy N.form pick).run ((relay N α).run (lifted N A)))) = ((lift N α).comp ((relay N α).comp ((unlayerBy N.form pick).comp L))).run :=
    funext fun A => (((run _).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm).trans (Hop.composes ..).symm
  rw [e]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ d => fits d.2.2.2) _ kinds _ _ 4 (Made.reads_comp (lift_reads N) ra)
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Sealed.OnBytes.calls G n₀ M₀) fun K => ?_).1 _ _ _ top fun _ s v => ft _ v.2.2.2)
    ⟨fun | .inl z => z.elim | .inr (.inl (.inl f)) => flat_fun f | .inr (.inl (.inr x)) => flat_cell (.base x) | .inr (.inr (.inl z)) => flat_cell z | .inr (.inr (.inr z)) => u.1 z,
      fun | .inl z => z.elim | .inr (.inl (.inl f)) => fun_kind f | .inr (.inl (.inr x)) => point_kind x | .inr (.inr (.inl z)) => cell_kind z
          | .inr (.inr (.inr z)) => List.mem_append_left _ (u.2 z)⟩
    (Hop.small_of_kinds kinds (fun β m => (List.mem_append.1 m).elim (sm.1 β) fun m => ?_) fun x h => ?_) sm' (.inl le_rfl)⟩
  · simp only [Sealed.OnBytes.calls, max_self, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.mul_comm 387, Nat.add_mul]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · rcases x with z | f | _ <;> try cases h
    exacts [List.mem_append_left _ (sm.2 (.online (.ora z)) rfl), fun_kind f]
theorem forgerIn : MoulinSealedBound.ForgerInBound := fun G V N n₀ M₀ S₀ M κ A _ _ _ _ ok room s c => by
  obtain ⟨-, f, -⟩ := KeyOnly.shapes G κ
  have a := around N (forged N.form) ok room (f false).1 (Hop.small_const Common.Out)
  have b := around N (forged N.form) ok room (((LightSimulator.claims G ok).2.2 κ).1 false).1.2 (Hop.small_const Common.Out)
  exact ⟨circuit_of a s c fun _ => nma_tables, circuit_of b s c fun _ e => (Sealed.OnBytes.light G V N.form κ _ ok).symm.trans (nma_tables e)⟩
theorem finderIn : MoulinSealedBound.FinderInBound := fun G V N n₀ M₀ S₀ M κ pre A _ _ _ _ ok room s c => by
  obtain ⟨-, f, -⟩ := KeyOnly.shapes G κ
  have a := around N (fun (a : Guess) l b => a.win (placeIn b.log.pub.1 l.2.2)) ok room (f true).2 (Hop.small_const _)
  have b := around N (fun (a : Guess) l b => a.win (placeIn b.log.pub.1 l.2.2)) ok room (((LightSimulator.claims G ok).2.2 κ).1 true).2.2 (Hop.small_const _)
  exact ⟨circuit_of a s c fun _ e => congrArg (· + _) (sign_tables e), circuit_of b s c fun _ e => congrArg (· + _) ((secretLight G κ _ pre ok).trans (sign_tables e))⟩
end Refine.MoulinSealedBound.Shape
