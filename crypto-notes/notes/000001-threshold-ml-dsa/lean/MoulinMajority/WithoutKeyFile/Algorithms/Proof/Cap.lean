import MoulinMajority.Proof.UniformRelay.Cap
import MoulinMajority.WithoutKeyFile.Algorithms.Model.UniformCap
import MoulinMajority.WithoutKeyFile.Algorithms.Proof.One
noncomputable section
namespace MoulinMajority.WithoutKeyFile.UniformRelay.Cap
open Classical Shared.Games Moulin.Proof Common MoulinMajority.UniformRelay MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls MoulinMajority.WithoutKeyFile.UniformRelay.Approved
open MoulinMajority.UniformRelay.Cap (Paced grows_mono reducer_grows)
open Common.Hop (tools)
open Common.Hop.Made (reads_comp)
section
variable {G : Setup} {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem counted {L : Layer (Party G → Bytes) R α I' R' β} {data : L.σ → T} {fits fits' : ℕ → T → Prop} {w w' : ℕ} (b : Paced L o o' data fits w)
    (l : w ≤ w') (u : ∀ j d, fits j d → fits' j d) : Approved.Counted L o o' data fits' fun N => w' * (N + 2) :=
  b.counted l u
end
theorem capped : Approved.Capped := by
  intro G k I' Q' β T R' L o' F data fits hk ⟨_, ⟨a', I, r', s', f', _⟩, _⟩
  obtain ⟨a, r⟩ := reads_reducer k
  have b : Paced ((MoulinMajority.UniformRelay.reducer k Win).comp L) ByteMove.isOra o' (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), data s.2))
      (fun N d => entries d.1 ≤ 2 ^ 19 * N ∧ fits d.2) (2 ^ 40 + (2 ^ 30 + 1) * 4522) := by
    refine ⟨_, _, _, rfl, reads_comp r r', grows_mono (MoulinMajority.OnBytes.KemSolverCalls.Grows.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1
      (reducer_grows k hk (reducer_marks k hk)) (reducer_grows k hk (reducer_moves k hk)) (.of_steps s')) (by norm_num) (by norm_num)
      fun _ => by norm_num, fun j s u => ⟨?_, f' _ u.2⟩⟩
    have := u.1.2.1.length; have := u.1.2.2
    simp only [entries, ByteMove.storeData, MoulinMajority.UniformRelay.Cap.size] at *; omega
  have g (α : Type) (aim : α → OnBytes.Aim) := (b.under (leads_map (fun o : Approvals.LayerOutput G α => o.2.1.2) 1)).under
    (leads_approvals k aim 1)
  refine ⟨counted b le_rfl fun _ _ u => u, fun α aim => counted (g α aim) (by norm_num) fun _ _ u => ⟨u.1.trans (by omega), u.2⟩,
    fun n => counted ((g _ _).under (leads_meeting k hk n 1)) (by norm_num) fun _ _ u => ⟨u.1.trans (by omega), u.2⟩⟩
end MoulinMajority.WithoutKeyFile.UniformRelay.Cap
