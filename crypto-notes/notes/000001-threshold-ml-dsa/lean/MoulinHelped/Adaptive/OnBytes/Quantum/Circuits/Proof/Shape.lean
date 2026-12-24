import MoulinHelped.Adaptive.OnBytes.Quantum.Circuits.Proof.Leads
import MoulinHelped.Adaptive.OnBytes.Quantum.Circuits.Proof.Reserve
import MoulinHelped.Adaptive.OnBytes.Quantum.Circuits.Proof.Twin
import MoulinHelped.Adaptive.Proof.TopCallsAll
import MoulinHelped.Adaptive.Proof.TopShape
import MoulinHelped.Proof.UniformRelay.Shape
import MoulinMajority.Adaptive.Proof.LightSigner
/-! # The solvers as single layers -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Circuits
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open Common (Layer)
open Common.Hop (tools Flat)
open Quantum (Same)
open Moulin.Proof.Chain (Written)
open MoulinHelped.UniformRelay (kinds same_run kinds_comp none_kind wider fun_kind flat_fun)
open MoulinHelped.KeyOnly (leads_for leads_low made_solver forger_eq)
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
    {F : Attacker G Win → I' → Prog Q' R' β} {data : L.σ → T} {fits : T → Prop} (e : ∀ A, F A = L.run A)
    (m : ∃ ans Inv φ, L.Reads Act.isOra o' data ans (max · 1) ∧ Reserve L Act.isOra (Sum.elim o' fun _ => true) Inv φ 4522 4522 ∧ ∀ s, Inv s → fits (data s))
    (u : Flat L.ν ∧ ∀ z, L.V z ∈ KeyOnly.kinds) (s : Hop.Small o' R') :
    IsAlgorithm ((reducer k Win).comp L) o' (fun A => F (reduced (k := k) A)) (fun s => ((storeData s.1.2.2.1.1, s.1.2.2.1.2), data s.2)) (fits ·.2)
      (2 ^ 22 + (2 ^ 17 + (univ.sup fun h => #(k.places h)) + 1) * 4522) := by
  obtain ⟨ans, Inv, r, a, b, -⟩ := leads_twin k hk
  obtain ⟨ans', Inv', φ, r', st, f⟩ := m
  have rs := (reserve_below (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1 a b st fun a _ => ⟨a, rfl⟩).mono
    (w₀' := 2 ^ 22 + (2 ^ 17 + (univ.sup fun h => #(k.places h)) + 1) * 4522) (w' := 2 ^ 22 + (2 ^ 17 + (univ.sup fun h => #(k.places h)) + 1) * 4522)
    (by simp only [max_self]; omega) (by simp only [max_self]; omega)
  refine ⟨fun A i => ?_, _, rs.unrolled (Hop.Made.reads_comp r r') le_rfl (fun s hs => f _ hs.2)
    (kinds_comp (kinds_comp none_kind (kinds_comp none_kind flat_even)) ⟨u.1, fun z => wider (u.2 z)⟩) small_bytes s le_rfl⟩
  show Same (F _ i) _
  rw [tools.composes, e]; exact same_run L (same_reduced A) i
theorem solvers : Solvers := fun G k κ hk => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  refine ⟨fun all => behind hk (L := forgingFalls G all κ) (data := fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (fits := (Written G.caps ·.2.2.2)) (o' := fun _ => true)
      (F := forgerFalls G all κ) (fun A => ?_)
      (joinedFalls profilesFalls all κ (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2))
        fun _ => le_max_left ..)
      (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind))) (Hop.small_const Out),
    behind hk (L := findingFalls G κ) (data := fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (fits := (Written G.caps ·.2.2.2)) (o' := fun _ => true)
      (F := fun A => KeyOnly.finder G.caps (seenFrom G true κ A)) (fun A => ?_)
      (joinedFalls profilesFalls true κ (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) fun _ => le_max_left ..)
      (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind))) (Hop.small_const Out)⟩
  · simp only [forgingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]
    exact funext fun i => (forger_eq ..).symm
  · simp only [findingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]; rfl
open MoulinMajority.Adaptive (thenSigning) in
theorem signer : Signer := fun G k κ pre hk => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  obtain ⟨ans, Inv, r, a, b, -⟩ := leads_twin k hk
  obtain ⟨ans', Inv', φ, r', st, f⟩ := joinedFalls (G := G) profilesFalls true κ (leads_low _)
    (made_solver (I' := Mat × Vec 6 Fq) _ (fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0) (·.1) (·.1) (·.2)) fun _ => le_max_left ..
  let w := 2 ^ 22 + (2 ^ 17 + (univ.sup fun h => #(k.places h)) + 1) * 4522
  have t := (reserve_below (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1 a b st fun a _ => ⟨a, rfl⟩).mono (w₀' := w) (w' := w)
    (by simp only [w, max_self]; omega) (by simp only [w, max_self]; omega)
  have r₂ := Hop.Made.reads_comp r r'
  have u : Flat (findingFalls G κ).ν ∧ ∀ z, (findingFalls G κ).V z ∈ KeyOnly.kinds :=
    KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.none_kind (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind))
  let L := (reducer k Win).comp (findingFalls G κ)
  have t' := t.mono (w₀' := w + (2 ^ 18 + 2)) (w' := w + (2 ^ 18 + 2)) (Nat.le_add_right ..) (Nat.le_add_right ..)
  have rs : Reserve (thenSigning L pre) ByteMove.isOra (Sum.elim (fun _ => true) fun _ => true) (fun s => Inv s.1.1 ∧ Inv' s.1.2) (fun s => φ s.1.2)
      (w + (2 ^ 18 + 2)) (w + (2 ^ 18 + 2)) :=
    ⟨fun i => Law.spends_map.2 (t'.first _), fun x s hx hs => Law.spends_map.2 (t'.host x s.1 hx hs),
      fun a s hs => Hop.calls_add (t.last a s.1 hs) fun key => MoulinMajority.Adaptive.Signer.calls_below (MoulinMajority.Adaptive.Signer.calls_sign pre _ key s.2)⟩
  refine ⟨fun A i => ?_, _, rs.unrolled (c := fun n => 2 * max (max n 1) 1)
    ⟨fun s x hx => (congrArg (Functor.map _) (r₂.host s.1 x hx)).trans (Law.bind_assoc ..), r₂.weigh⟩ le_rfl (fun s hs => f _ hs.2)
    (kinds_comp (kinds_comp none_kind (kinds_comp none_kind flat_even)) ⟨u.1, fun z => wider (u.2 z)⟩) small_bytes (Hop.small_const Out) le_rfl⟩
  have e₁ : signerFalls G κ (reduced (k := k) A) pre = (thenSigning (findingFalls G κ) pre).run (reduced (k := k) A) := by
    rw [MoulinMajority.Adaptive.Signer.run_signing]; simp only [findingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]; rfl
  have e₂ : (thenSigning L pre).run A = (thenSigning (findingFalls G κ) pre).run ((reducer k Win).run A) := by
    rw [MoulinMajority.Adaptive.Signer.run_signing, MoulinMajority.Adaptive.Signer.run_signing, tools.composes]
  show Same (signerFalls G κ (reduced (k := k) A) pre i) ((thenSigning L pre).run A i)
  rw [e₁, e₂]; exact same_run _ (same_reduced A) i
end MoulinHelped.Adaptive.OnBytes.Circuits
