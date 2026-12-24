import Refine.Nunatak.Witness.JoinedSignedLent
import Refine.Nunatak.Proof.JoinedSigned.Forge
/-!
# The reply that was signed abroad meets the term for a clash

The win of lender at a constant digest is met by the term for a clash. The schemes that are shown to be Sound are toys that ignore
their keys, so no shown instance makes that term needed: by hand a term of EUF-CMA covers the win there too.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Signed.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function MeasureTheory
open _root_.Nunatak.Engine.Keygen (Str32 PState third)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme shut Valid two)
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Joined.Bound.Witness (Flat)
open Refine.Nunatak.Wire (world)

/-- **The term for a clash is hit** as often as the list of keys is distinct and short. -/
def Clashes : Prop := Words64 → ∀ (_ : Game.Coded) (B : Keygen.Hashes) (Γ : Scheme) (F : Prf B) (C : Linked.Outside B) (D : Whole.Outside)
  (enc : Γ.PK → alloc.vec.Vec U8) own J strong ρ n cs, Takes B → Correct B → Game.Expands B F → Flat B → Sound Γ →
  listed 1 enc own ≤ clash C D 1 enc J strong fun _ => (own, lender ρ n cs)

namespace Lending
variable {B : Keygen.Hashes} {Γ : Scheme}
variable {α β : Type} {c : Party}
def Trace (P : α → List (Party × Bytes) → Prop) : Signing Γ α → List (Party × Bytes) → Prop
  | .ret a, L => P a L
  | .draw _ k, L => ∀ b, Trace P (k b) L
  | .ask y k, L => ∀ σ, Trace P (k σ) (y :: L)
theorem Trace.bind {P : α → _ → Prop} {P' : β → _ → Prop} {p : Signing Γ α} {f : α → Signing Γ β} {L} (h : Trace P p L)
    (hf : ∀ a L, P a L → Trace P' (f a) L) : Trace P' (p >>= f) L := by
  induction p generalizing L with
  | ret a => exact hf a L h
  | draw l k ih => exact fun b => ih b (h b)
  | ask y k ih => exact fun σ => ih σ (h σ)
theorem Trace.of_leaves {P : α → Prop} {p : Signing Γ α} (h : Leaves P p) (L) : Trace (fun a _ => P a) p L := by
  induction p generalizing L with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) L
  | ask y k ih => exact fun σ => ih σ (h σ) _
theorem Trace.grow {y : Party × Bytes} (p : Signing Γ α) {L} (h : y ∈ L) : Trace (fun _ L => y ∈ L) p L := by
  induction p generalizing L with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b h
  | ask x k ih => exact fun σ => ih σ (List.mem_cons_of_mem _ h)
theorem both {P P' : α → _ → Prop} {p : Signing Γ α} {L} (h : Logs c P p L) (h' : Trace P' p L) (ks : Party → Γ.PK × Γ.SK) :
    Leaves (fun a => ∃ L, P a L ∧ P' a L) (p.via (signer ks)) := by
  induction p generalizing L with
  | ret a => exact ⟨L, h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask y k ih => exact Code.leaves_bind (Code.leaves_true _) fun σ _ => ih σ (h.2 σ) (h' σ)
variable {C : Linked.Outside B} {T : Game.Tables B × Whole.Tables} {pk : Party → Γ.PK} {keys : Identity} {cl : ℕ → Party → Prop}
theorem quiet_deliver (k i z) (s : Signed.State B Γ) (f : s.forged = none) :
    Leaves (fun r => r.2.forged = none) (runs C T c pk keys cl (.deliver k i z none) s) := by
  simp only [runs]
  split
  · exact f
  split
  swap; · exact f
  split
  · exact f
  unfold deliver
  refine Code.leaves_bind (Code.leaves_true _) fun y _ => ?_
  dsimp only
  split
  · exact f
  · split <;> exact Code.leaves_bind (Code.leaves_true _) fun σ _ => ite_self _
theorem none_step (m : Bound.Run B) (u : Bytes × Signed.State B Γ) (f : u.2.forged = none) :
    Leaves (fun r => r.2.forged = none) ((holding m u.1).serve (runs C T c pk keys cl) u.2) := by
  have g : (u.2.forged.isSome = true) = False := by rw [f]; simp
  cases m with
  | start ρ =>
    rw [holding, serve_map, serve_call]
    simp only [runs, g, if_false]
    exact Code.leaves_map (Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => f))
  | deliver k i z r =>
    rw [holding]
    split
    · exact f
    · rw [serve_map, serve_call]
      exact Code.leaves_map (quiet_deliver k i z _ f)
  | oracle z => exact f
  | opens k i =>
    rw [holding, serve_map, serve_call]
    simp only [runs, g, if_false]
    exact Code.leaves_map (Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => f))
theorem lender_trace (ρ n cs) : Trace (fun _ L => ((0 : Party), lent B 0 imported []) ∈ L)
    ((lender (Γ := Γ) ρ n cs).first.serve (runs C T 1 pk keys fun _ _ => False) ⟨⟨[], false⟩, [], none⟩) [] := by
  unfold lender
  dsimp only
  rw [serve_seq, serve_call]
  refine Trace.bind (P := fun r _ => r.2.forged = none) (Trace.of_leaves ?_ _) fun r L f => ?_
  · simp only [runs]
    rw [if_neg (by simp)]
    exact Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => rfl)
  show Trace _ (Prog.serve _ (_ >>= _) _) _
  rw [serve_seq, serve_serve_pair]
  refine Trace.bind (P := fun r _ => r.2.forged = none) (Trace.of_leaves (Code.leaves_map (Code.leaves_serve_inv
    (I := fun u : Bytes × Signed.State B Γ => u.2.forged = none) (fun m u h => Code.leaves_map (none_step m u h)) _ f)) _) ?_
  rintro ⟨⟨last, d⟩, s⟩ L fo
  have ask : runs C T 1 pk keys (fun _ _ => False) (.abroad 0 imported []) s =
      (·, { s with abroad := imported :: s.abroad }) <$> sign 0 (lent B 0 imported []) :=
    if_neg (by rw [show s.forged = none from fo]; simp [imported_abroad])
  dsimp only
  rw [serve_seq, serve_call, ask, bind_map_left]
  exact fun σ => Trace.grow _ List.mem_cons_self
theorem lent_clash (W : Words64) (g : Game.Coded) (F : Prf B) (C : Linked.Outside B) (D : Whole.Outside) (enc : Γ.PK → alloc.vec.Vec U8) (own J strong ρ n cs)
    (t : Takes B) (k : Correct B) (E : Game.Expands B F) (flat : Flat B) (S : Witness.Sound Γ) :
    listed 1 enc own ≤ clash C D 1 enc J strong (fun _ => (own, lender ρ n cs)) := by
  obtain ⟨V, G⟩ := S
  refine le_above fun T P => (odds_and (keys_sign G)).trans (odds_le _ fun ks h => ?_)
  have a : Leaves (fun r => ∃ σ, r.2.2.forged = some (0, lent B 0 imported [], σ))
      ((onKeys C D T 1 (fun i => (ks i).1) enc J strong fun _ => (own, lender ρ n cs)).via (signer ks)) :=
    on_keys (fun no => absurd h.2 no) fun Y => (play_keeps (I := fun s => ∃ σ, s.forged = some (0, lent B 0 imported [], σ))
      (lent_first W P t k Y flat ks V (h.1 0))
        fun _ m s h => Code.leaves_mono (Witness.forged_stays m (by obtain ⟨_, e⟩ := h; rw [e]; rfl)) fun _ e => e ▸ h)
  have b : Trace (fun _ L => ((0 : Party), lent B 0 imported []) ∈ L)
      (onKeys C D T 1 (fun i => (ks i).1) enc J strong fun _ => (own, lender ρ n cs)) [] := by
    unfold onKeys
    dsimp only
    rw [if_pos h.2, ← bind_pure_comp]
    refine Trace.bind (P := fun _ L => ((0 : Party), lent B 0 imported []) ∈ L) ?_ fun _ _ x => x
    unfold play
    exact (lender_trace ρ n cs).bind fun _ _ x => Trace.grow _ x
  refine Code.leaves_mono (Signed.leaves_both a (both (keys_logs g Keygen.generates Keygen.bound W P t E V _) b ks)) ?_
  rintro r ⟨⟨σ, e⟩, L, (x | ⟨j, y, σ', e', -, -, x⟩), m⟩
  · cases x.symm.trans e
  · cases e'.symm.trans e
    exact x.resolve_left (not_not.2 m)

end Lending
theorem clashes : Clashes := fun W g _ _ F C D enc own J strong ρ n cs t k E flat S =>
  Lending.lent_clash W g F C D enc own J strong ρ n cs t k E flat S

end Refine.Nunatak.Joined.Signed.Witness
