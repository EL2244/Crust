import Refine.Glaze.Proof.Crate.AsCode
import Refine.Glaze.Witness.Carried
import Refine.Glaze.Witness.CrateSteer
/-! # The premises of the link to the code hold together -/
noncomputable section
namespace Refine.Glaze.Play.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Witness
open _root_.Glaze.Game (rows Party Deal Dealer Row)

theorem zeros256 : (Vector.ofFn fun _ : Fin 256 => (0 : ℤ)) = Vector.replicate 256 0 := Vector.ext fun i hi => by simp
theorem polys_zero : polys 0 = .replicate 11 (.replicate 256 0) := by
  rw [← zeros256, ← List.ofFn_const]
  refine congrArg List.ofFn (funext fun j => congrArg Vector.ofFn (funext fun k => ?_))
  unfold Glaze.Game.Spec.poly Glaze.Game.Spec.flat
  split <;> rfl

def dealer (ρ : Row) : Dealer ρ := ⟨fun _ _ _ => 0, fun _ => 0, fun _ => True, fun _ => True⟩
def setup (ρ : Row) (shape : Shape) : Setup :=
  ⟨ρ, dealer ρ, .spec 8 0, fun _ _ _ _ => PMF.pure (fun _ => ⟨fun _ _ => 0, 0, 0, 0⟩, 0), shape, 0, ∅, .proved 0 0 0 0, 0⟩
def outer : Outer := ⟨cshake, Fips204.real.H, fun _ _ _ => none, prover.blockCommit, prover.leaf, fun _ _ _ _ => [], prover.prove, fun _ _ _ => none⟩

theorem asCodeMet : AsCodeMet := fun hw => by
  let _ := Witness.zeros
  obtain ⟨a, ea, r, hr, f, -, hn, h8, -⟩ := row8
  have row : IsRow r := .inl ⟨a, ea, hr⟩
  obtain ⟨g, A, K, w, sc, share, pairs', pk, kappa, -, rest, -⟩ := plain r row Argument.level192 (by simp [Argument.levels])
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (rowsHold.1 r row)
  have m := w.made
  have gr := w.row.1
  have pb : g.row.per_block.val ≤ 2 ^ 10 := by rw [gr]; have := S.sizes.2.2.1; omega
  have gf : g.row.format = .MlDsa65 := by rw [gr, f]
  have t0 : (Mldsa.par (setOf g.row.format)).k ≤ six.length ∧ ∀ x ∈ six.val, Refine.Glaze.Small 40 (ip x) :=
    ⟨by show _ ≤ six.val.length; rw [gf, six_val]; decide, fun x hx => by
      rw [six_val] at hx
      rw [(List.mem_replicate.1 hx).2]; exact small_none _⟩
  have cell : 0 ≤ g.derived.cell.val ∧ g.derived.cell.val < 2 ^ 14 := by
    rcases m.cell with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> decide
  have sz := S.sizes
  obtain ⟨T, eT, -⟩ := spec_imp_exists (steers_at { g.public with t0 := six } g.row.format m.key.1.format A g.row.dev2 g.derived.cell
    m.key.1.matrix t0 ⟨by rw [gr]; omega, by rw [gr]; omega⟩ cell)
  rw [f] at pk share
  let g' : session.Group := { g with per_block := g.row.per_block, «public» := { g.public with t0 := six }, steering := T }
  let K' : session.Key := { K with list := none }
  have pub : PublicIs g' A := by
    have := m.key.1
    exact { this with }
  have made : Made g' A Argument.level192 := ⟨m.row, m.derived, ⟨pub, t0⟩, eT, m.samplers, m.proof, pb, m.plain⟩
  have fit : (keyOf K').Fits (own g' A Argument.level192 K' Witness.prover) (setting g') := by
    have old := w.fits
    rw [Key.Fits, own, setting, keyOf] at old ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, -, b3⟩ := old
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, show g.row.number.val = 0 by rw [gr]; exact (rows_plain row).2.2.1, b3⟩
  have hr' : g'.row ∈ a.val := gr ▸ hr
  refine ⟨_, g', A, K', Witness.prover, a, made, w.ok, w.inside, proves _, ea, hr', rfl, fit, ?_⟩
  obtain ⟨ρ, hρ, A', eA, -, h⟩ := sameAsOwn g' A K' Witness.prover a made ea hr' rfl fit
  let shape : Shape := fun _ _ => ((Nonce.restOf K.tested).inverse, (Nonce.restOf K.tested).phi)
  let k : Common.KeyOnly.Public := ((0, fun r s x => (Fips204.intt (A'[r])[s])[x]), 0)
  have pk' : (setting g').pk = k.pk.encode := pk.trans (zero_key _)
  have t8 : (setting g').signers = 8 := show g.row.signers.val = 8 by rw [gr, h8]
  have n8 : (setting g').n = 8 := show g.row.n.val = 8 by rw [gr, hn]
  have pos : ∀ ρ ∈ rows, 0 < ρ.N := by simp [rows]
  have num := (h (dealer ρ) (.spec 8 0) (setup ρ shape).heavy shape 0 ∅ (.proved 0 0 0 0) 0 outer (k, {}, { key := ⟨0, 0⟩, pair := fun j => pairAt j })
    ⟨0, pos _ hρ⟩ ∅ (fun _ => 0) rfl rfl pk').1
  have t : ρ.T = (setting g').signers := (congrArg Setting.signers num).symm
  have n : ρ.N = (setting g').n := (congrArg Setting.n num).symm
  obtain ⟨F⟩ := readable (setup ρ shape) hρ
  let X := ((Funs.mk (Y := setup ρ shape) F.φ fun _ _ => outer).crate.over (Function.uncurry cshake)).X
    (fun z => (Glaze.Game.Streams.oracles (setup ρ shape).N z).support_nonempty.some) 0
  have hH : X.H = cshake := by simp only [X, Funs.over, Outer.over, Function.curry_uncurry]
  have none (j : Party ρ) : (dealer ρ).rest ⟨0, 0⟩ Finset.univ j = 0 := by simp [dealer, Dealer.rest, Deal.share, Deal.heldBy]
  have zero (p n : ℕ) (h : p < 11) : ((keyOf K).share[p]!)[n % 256]! = 0 := by
    rw [share, getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; exact h), List.getElem_replicate,
      getElem!_pos (Vector.replicate 256 (0 : ℤ)) (n % 256) (Nat.mod_lt _ (by norm_num)), Vector.getElem_replicate]
  refine ⟨ρ, hρ, t, n, A', eA, dealer ρ, .spec 8 0, (setup ρ shape).heavy, shape, 0, ∅, .proved 0 0 0 0, 0, ⟨F.φ, fun _ _ => outer⟩,
    fun z => (Glaze.Game.Streams.oracles (setup ρ shape).N z).support_nonempty.some, 0, (k, {}, { key := ⟨0, 0⟩, pair := fun j => pairAt j }), ⟨0, pos _ hρ⟩, Finset.univ,
    ⟨Finset.notMem_empty _, Finset.mem_univ _, (Finset.card_fin _).trans ((n.trans n8).trans (t.trans t8).symm), trivial⟩, rfl, ⟨rfl, rfl, rfl⟩, pk', fun _ _ _ => rfl, six_low, ?_, ?_, rfl⟩
  · refine (h (dealer ρ) (.spec 8 0) (setup ρ shape).heavy shape 0 ∅ (.proved 0 0 0 0) 0 X (k, {}, { key := ⟨0, 0⟩, pair := fun j => pairAt j }) _ _
      (fun _ => 0) hH rfl pk').2.2.2.2.2.2.2.2.2.1 ?_
    have N : ρ.N = 8 := n.trans n8
    refine Prod.ext (congrArg UScalar.val w.party.1) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl pairs'.2))))))
    · refine share.trans (polys_zero.symm.trans (congrArg polys ?_))
      simp [Deal.share]
    · refine sc.trans ?_
      show (1 : ℤ) = ((Finset.Icc 1 (ρ.N - ρ.T + 1)).lcm id : ℕ)
      rw [N, t.trans t8]; rfl
    · refine kappa.trans (Vector.ext fun j hj => ?_)
      show _ = (Vector.ofFn _)[j]
      rw [Vector.getElem_replicate, Vector.getElem_ofFn, Glaze.Game.selfAdjoint]
      split_ifs <;> rfl
    · refine pairs'.1.trans (List.ext_getElem (by simp [keyFor, N, hn]) fun j _ _ => ?_)
      simp only [keyFor, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact (pairAt_ofFn _).symm
    · refine w.party.2.trans ?_
      show _ = ((List.finRange ρ.N).filter (· ∈ Finset.univ)).map (·.val)
      rw [h8, List.filter_eq_self.2 (by simp), ← N]
      exact List.ext_getElem (by simp) (by simp)
  · show Flat (Nonce.restOf K.tested).x ((dealer ρ).rest ⟨0, 0⟩ Finset.univ _)
    rw [none, rest]
    exact ⟨fun x => (zero _ _ (by have := x.isLt; omega)).symm, fun x => (zero _ _ (by have := x.isLt; omega)).symm⟩

end Refine.Glaze.Play.Link
