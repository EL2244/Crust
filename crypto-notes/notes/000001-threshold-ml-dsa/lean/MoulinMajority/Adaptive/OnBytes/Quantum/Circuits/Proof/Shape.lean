import MoulinMajority.Adaptive.OnBytes.Quantum.Circuits.Proof.Leads
import MoulinMajority.Adaptive.OnBytes.Quantum.Circuits.Proof.Twin
import MoulinMajority.Adaptive.Proof.TopCallsAll
import MoulinMajority.Adaptive.Proof.TopShape
import MoulinMajority.Adaptive.Proof.LightSigner
import MoulinMajority.Proof.UniformRelay.Shape
/-! # The solvers as single layers -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Circuits
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open Common (Layer)
open Common.Hop (tools Flat)
open Quantum (Same)
open Moulin.Proof.Chain (Written)
open MoulinMajority.UniformRelay (kinds same_run kinds_comp none_kind wider fun_kind flat_fun)
open MoulinMajority.KeyOnly (leads_for leads_low made_solver forger_eq)
variable {G : Setup} {k : Kit G}

theorem flat_even : Flat UniformCell.law ∧ ∀ c : UniformCell, c.Ans ∈ kinds :=
  ⟨fun | .pub f => flat_fun.1 f | .own _ => ⟨_, inferInstance, rfl⟩, fun | .pub f => fun_kind f | .own _ => by simp [kinds]⟩
theorem same_reduced {α : Type} (A : ByteAdversary G α) (i) : Same (reduced (k := k) A i) ((reducer k α).run A i) := by
  simp only [reduced, reducer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
  exact twin G k α _
theorem small_bytes : Hop.Small ByteMove.isOra (ByteMove.Reply (G := G)) := by
  refine Hop.small_of_kinds kinds (fun β h => ?_) fun x h => ?_
  · simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · cases x <;> first | exact wider (KeyOnly.ans_kind _) | exact fun_kind _ | cases h
theorem behind (hk : k.Ok) {I' Q' β T : Type} [Nonempty β] {R' : Q' → Type} {L : Layer Unit (Act.Reply (G := G)) Win I' R' β} {o'}
    {F : Attacker G Win → I' → Prog Q' R' β} {data : L.σ → T} {fits} (e : ∀ A, F A = L.run A)
    (m : Hop.Shaped L Act.isOra o' data fits (max · 1) 4522 1 False) (u : Flat L.ν ∧ ∀ z, L.V z ∈ KeyOnly.kinds) (s : Hop.Small o' R') :
    IsAlgorithm ((reducer k Win).comp L) o' (fun A => F (reduced (k := k) A)) (fun s => ((storeData s.1.2.2.1.1, s.1.2.2.1.2), data s.2)) (fits ·.2)
      (2 ^ 22 + (2 ^ 17 + (univ.sup fun h => #(k.places h)) + 1) * 4522) := by
  obtain ⟨ans, Inv, r, t, f, -⟩ := (Hop.Shaped.comp'' tools Hop.lasts le_rfl (leads_twin k hk) m).mono (fits' := (fits ·.2))
    (w' := 2 ^ 22 + (2 ^ 17 + (univ.sup fun h => #(k.places h)) + 1) * 4522) (le_of_eq (by rw [max_self, max_self, Nat.mul_one])) fun _ d => d.2
  refine ⟨fun A i => ?_, Hop.Shaped.reduction (adds := False) ⟨ans, Inv, r, t, f, False.elim⟩ (fun _ => rfl) rfl
    (kinds_comp (kinds_comp none_kind (kinds_comp none_kind flat_even)) ⟨u.1, fun z => wider (u.2 z)⟩) small_bytes s (.inl le_rfl)⟩
  show Same (F _ i) _
  rw [tools.composes, e]; exact same_run L (same_reduced A) i
theorem solvers : Solvers := fun G k κ hk => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  refine ⟨fun all => behind hk (L := forgingFalls G all κ) (F := forgerFalls G all κ) (fun A => ?_)
      (joinedFalls κ (leads_falls profilesFalls all) (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2))
        (fun _ => le_max_left ..) le_rfl)
      (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind))) (Hop.small_const Out),
    behind hk (L := findingFalls G κ) (F := fun A => KeyOnly.finder G.caps (seenFrom G true κ A)) (fun A => ?_)
      (joinedFalls κ (leads_falls profilesFalls true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl)
      (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind))) (Hop.small_const Out)⟩
  · simp only [forgingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]
    exact funext fun i => (forger_eq ..).symm
  · simp only [findingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]; rfl
theorem signer : Signer := fun G k κ pre hk => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  have m : Hop.Shaped (findingFalls G κ) Act.isOra (fun _ => true) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written G.caps ·.2.2.2)
      (max · 1) 4522 1 False :=
    joinedFalls κ (leads_falls profilesFalls true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl
  obtain ⟨ans, Inv, r, t, f, -⟩ := (Hop.Shaped.comp'' tools Hop.lasts le_rfl (leads_twin k hk) m).mono (fits' := (Written G.caps ·.2.2.2.2))
    (w' := 2 ^ 22 + (2 ^ 17 + (univ.sup fun h => #(k.places h)) + 1) * 4522) (le_of_eq (by rw [max_self, max_self, Nat.mul_one])) fun _ d => d.2
  have u : Flat (findingFalls G κ).ν ∧ ∀ z, (findingFalls G κ).V z ∈ KeyOnly.kinds :=
    KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind))
  let L := (reducer k Win).comp (findingFalls G κ)
  refine ⟨fun A i => ?_, Hop.Shaped.reduction (L := thenSigning L pre) (adds := False) ⟨ans, fun s => Inv s.1,
      ⟨fun s x hx => (congrArg (Functor.map _) (r.host s.1 x hx)).trans (Functor.map_map ..), r.weigh⟩,
      ⟨fun i => Law.spends_map.2 (Hop.spends_mono (t.first _) (Nat.le_add_right ..)), fun x s hx hs => Law.spends_map.2 (Hop.spends_mono (t.host x s.1 hx hs) (Nat.le_add_right ..)),
        fun a s hs => Hop.calls_add (t.last a s.1 hs) fun key => Signer.calls_below (Signer.calls_sign pre _ key s.2)⟩,
      fun s hs => f s.1 hs, False.elim⟩ (fun _ => rfl) rfl
    (kinds_comp (kinds_comp none_kind (kinds_comp none_kind flat_even)) ⟨u.1, fun z => wider (u.2 z)⟩) small_bytes (Hop.small_const Out) (.inl le_rfl)⟩
  have e₁ : signerFalls G κ (reduced (k := k) A) pre = (thenSigning (findingFalls G κ) pre).run (reduced (k := k) A) := by
    rw [Signer.run_signing]; simp only [findingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]; rfl
  have e₂ : (thenSigning L pre).run A = (thenSigning (findingFalls G κ) pre).run ((reducer k Win).run A) := by
    rw [Signer.run_signing, Signer.run_signing, tools.composes]
  show Same (signerFalls G κ (reduced (k := k) A) pre i) ((thenSigning L pre).run A i)
  rw [e₁, e₂]; exact same_run _ (same_reduced A) i
end MoulinMajority.Adaptive.OnBytes.Circuits
