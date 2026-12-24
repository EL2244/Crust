import Refine.OwnKeys.Witness
/-! # The two ties join -/
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust own_key_timelock OwnKeysHash

theorem ok_first {n : Usize} {m : ℕ} (hm : n.val = m) {c : Result (Array U8 n)} {f : ℕ → Fin 256}
    (h : c ⦃ y => bytes y.val = Refine.Mldsa.read f 0 m ⦄) : c = ok (first n f) := by
  obtain ⟨y, e, hy⟩ := WP.spec_imp_exists h
  subst hm
  have : bytes y.val = bytes (first n f).val := by rw [hy]; simp [first, Refine.Mldsa.read]
  rw [e, Aeneas.Std.Array.ext _ _ (bytes_inj.1 this)]

theorem crate_joins : Joins := by
  intro N K k valid hN hk he
  obtain ⟨g1, g2, -, -, g5, g6, -⟩ := digests_refine
  refine ⟨fun cx => ?_, fun s u hs => ok_first rfl (g1 s u hs), fun s hs => ok_first rfl (g5 s hs),
    fun s hs => ok_first rfl (g6 s hs), fun root cx j => ok_first rfl (g2 root cx j), fun d l M fresh hl => ?_⟩
  · obtain ⟨_, H, r⟩ := hashes_run (crate K) cx hN (fun s => ⟨_, hk.keygen s, hk.key s⟩) (fun e m => ⟨_, hk.encaps e m⟩)
      (fun d c => ⟨_, hk.decaps d c⟩) rfl rfl rfl rfl rfl he
    exact ⟨H, hk.keygen, hk.key, hk.encaps, hk.decaps, r.announce, r.seed, r.mask, r.wrap, r.expand⟩
  · obtain ⟨σ, i, hd⟩ := he.1 d l M fresh
    obtain ⟨a, h⟩ := WP.spec_imp_exists (values_refine.1 d l M fresh σ i hl hd)
    exact ⟨a, σ, h⟩

theorem crate_returns : Returns := by
  intro N K k valid hN hk he
  let _ := crate K
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := crate_joins N K k valid hN hk he
  have ex : ∀ {α : Type} {c : Result α} {P}, WP.spec c P → ∃ y, c = ok y := fun h => (WP.spec_imp_exists h).imp fun _ => And.left
  refine ⟨fun epoch view => ex (context_refines.1 (fun e u => first _ (stream "context" [e, le 8 u.val])) g1 epoch view),
    fun root cx i => ⟨_, (batch_refines.2.1 root cx i).trans (g4 ..)⟩, fun cx salt i r hi => ?_,
    fun epoch i views salt items h => ex (batch_refines.1 (fun s => first _ (stream "batch" [s])) g3 epoch i views salt items h),
    fun epoch view salt an h => ex (@table_refines N (crate K) valid (fun e u => first _ (stream "context" [e, le 8 u.val]))
      (fun s => first _ (stream "table" [s])) hk.valid g1 g2 epoch view salt an h), fun tb g => ?_⟩
  · obtain ⟨H, r'⟩ := g0 cx
    exact (announce_refines k H cx salt i ⟨i.val, hi⟩ r r' rfl).imp ex ex
  · obtain ⟨H, r⟩ := g0 tb.cx
    refine ⟨fun i a => (field_refines k H tb i a g r).symm.imp ex ex, fun label hl => ⟨fun M fresh => ?_,
      fun given x rd => ex (open_refines k H tb label given x rd g r hl)⟩⟩
    obtain ⟨a, σ, h1, h2⟩ := g5 tb.d label M fresh hl
    exact ex (seal_refines k H tb label M fresh a σ g r hl h1 h2)
end Refine.OwnKeys
