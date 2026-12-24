import Refine.RimeEarned.Proof.Session.Commit
import Refine.RimeEarned.Proof.Session.Open
/-! # Commit, Open and the ends of states -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}
theorem Early.expire_spec {σ : Type} (u : σ) (c own : Array U8 32#usize) {n : Name} (h : bytes own.val = n.account) :
    (do let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 c own
        if b then ok none else ok (some u)) ⦃ (· = if bytes c.val = n.account then none else some u) ⦄ := by
  rw [array_eq, bind_tc_ok, ← h]
  by_cases e : c = own
  · simp [e]
  · simp [e, array_val_inj]
open Early in
theorem end_claims : EndClaims states :=
  have e {σ : Type} (u : σ) {v n} (h : IsName v n) : Shows u n (ok v.cm) (ok v.account) (fun c => do
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 c v.account
      if b then ok none else ok (some u)) :=
    ⟨(spec_ok _).2 h.2.2.2.2, (spec_ok _).2 h.2.2.2.1, fun c => expire_spec u c _ h.2.2.2.1⟩
  ⟨fun u _ h => e u h.owner, fun u _ h => ⟨e u h.drawn.owner, (spec_ok _).2 h.fd⟩, fun u _ h => ⟨e u h.owner, (spec_ok _).2 h.set.1⟩,
    fun u _ h => e u h.1.owner, fun u _ h => e u h.owner⟩
theorem commit_spec (C : Laws φ) (hy : IsProcess y p) (account fresh) (b : Slice U8) : session.Process.commit y account fresh b ⦃ r y' =>
    let s := commit φ p (bytes account.val) (bytes fresh.val) (bytes b.val); Gives (Sends IsCommitted) r s.1 ∧ IsProcess y' s.2 ⦄ :=
  Early.commit_spec C hy account fresh b
theorem open_spec (C : Laws φ) (hy : IsProcess y p) (account) {u d f F} (set : U64) (b : Slice U8) (hu : IsCommitted u d) (hF : IsFile f F)
    (hf : Fit p d.owner) : session.Committed.open u y account f set b ⦃ r y' =>
      let s := d.open φ p (bytes account.val) F set.val (bytes b.val); Ends IsOpened u r s.1 ∧ IsProcess y' s.2 ⦄ :=
  Early.open_spec C hy account set b hu hF hf
end Refine.RimeEarned
