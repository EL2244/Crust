import Sylvanite.Spec.Math.Quantum.ThinInst
import Sylvanite.Proof.Math.Quantum.Thin
import Sylvanite.Proof.Math.Quantum.ChainSuites
import Sylvanite.Proof.Math.Final.LazyCount
import Sylvanite.Proof.Math.Final.Lengths
/-! The thin extractor of the client proof. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Nizk Quantum Seeding Final Consts
open Sylvanite.Comp hiding pure
variable {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
  {a : ℕ}

private theorem extRows_local {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] {η d N : ℕ}
    {pt : ℕ → F} {f f' : ℕ → Option (Nizk.Leaf F ι η)} (e : ∀ i < N, f i = f' i) (Γ)
    (Cm : Polys F η d) (r) : extRows N pt f Γ Cm r = extRows N pt f' Γ Cm r := by
  classical
  have g : goodSet N pt f Γ Cm = goodSet N pt f' Γ Cm :=
    Finset.filter_congr fun i hi => by rw [e i (Finset.mem_range.1 hi)]
  rw [extRows, extRows, g]
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun x hx => ?_
  have := (Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hx))
  simp only [rowVal, e x (Finset.mem_range.1 (Finset.mem_filter.1 this).1)]

open Classical in
theorem Nizk.TailA.narrow {H : Hashes P} (h31 : c.logN ≤ 31) {g Rel εp} (wf : (c.tail H).Wf g)
    (hs : (c.tail H).front.Sound Rel εp) (ha : c.k + c.l ≤ a) : (TailA.rbr _ wf hs ha).Narrow :=
  ⟨h31, fun _ _ _ _ _ e => funext fun _ => funext fun j =>
    congrArg (Polynomial.coeff · j) (extRows_local e ..)⟩

open Classical in
theorem Nizk.ClientCfg.thin_eq (ok : c.Ok) (H : Hashes P) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a)
    (pk : c.Picks) : c.thin H pk = (TailA.rbr _ ok.wf (ok.sound hn) ha).thin (D := Digest) _ pk.1 pk.2
      (fun _ _ W => Client.toWit (c.read W)) fun st K w => decide (w.Short K st.h st.ct) := by
  unfold ClientCfg.thin Rbr.thin
  congr 1
  · funext q d; cases q <;> rfl
  · funext st K W
    simp only [decide_eq_true_eq]

theorem Nizk.ClientCfg.Ok.thin_implements (ok : c.Ok) (H : Hashes P) (hn : c.Norms num(level))
    (ha : c.k + c.l ≤ a) (h31 : c.logN ≤ 31) (pk : c.Picks) {Q₂ Y : Type} (R₂ : Q₂ → Type)
    [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] (RY : Y → Type) :
    (ok.thin H hn ha pk).Implements (ok.qext R₂ RY H hn ha pk) := by
  rw [ClientCfg.Ok.thin, c.thin_eq ok H hn ha]
  unfold ClientCfg.Ok.qext
  exact @Rbr.thin_implements _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (_) (_) (_) (_) (_) (_) inferInstance (_) _ _ (_) (_)
    (_) _ _ _ (TailA.narrow h31 ..) _ _ _ _ _

variable {C : Consts P} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (ok : c.Ok)
  (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks)

theorem thin_single : Single (bridge h (proofBytes h f)) (ok.thin C.hashes hn ha pk) := by
  rintro ((_ | _ | _ | _ | _) | _) t e 
  case inr => cases e
  all_goals exact inferInstanceAs (Subsingleton Unit)

theorem thin_sizes {n : ℕ} (he : P.e ≤ 1)
    (hs : (c.μ + 3) * (2 * c.B + 1) + c.l * (c.logN + 1) + 2 * c.B + 2 ≤ n) :
    Sizes (bridge h (proofBytes h f)) (ok.thin C.hashes hn ha pk) 65 n n := by
  have one : ∀ i : Fintype Unit, @Fintype.card Unit i = 1 := fun i => by convert Fintype.card_unit
  have two : ∀ i : Fintype (Fin 2 × Fin c.B), @Fintype.card _ i = 2 * c.B := fun i => by
    convert Fintype.card_prod (Fin 2) (Fin c.B) <;> simp
  have hh := fun q => (Cost.ask (R := (c.sys C.hashes).R) (w := fun q => Fintype.card
    ((bridge h (proofBytes h f)).I (.inl (.inr (.inl q))))) (.inl q)).mono (one _).le
  have hx := fun q => (Cost.ask (R := (c.sys C.hashes).R) (w := fun q => Fintype.card
    ((bridge h (proofBytes h f)).I (.inl (.inr (.inl q))))) (.inr q)).mono (two _).le
  refine ⟨fun _ _ => ?_, fun _ _ _ => (one _).trans_le (by omega),
    fun _ _ _ _ => (one _).trans_le (by omega), fun _ _ _ _ _ => (one _).trans_le (by omega),
    fun st K π => ?_, fun st K π => ?_⟩
  · have : ∀ i : Fintype (Option (Fin P.e × Fin 64)), @Fintype.card _ i ≤ 65 := fun i => by
      rw [← Nat.card_eq_fintype_card, Finite.card_option, Nat.card_prod]; simp; omega
    exact this _
  · by_cases e : π.msgs.length = (c.tail C.hashes).iop.n
    swap; · exact (congrArg (Cost _ · n) (if_neg e)).mpr (.pure _ _)
    · refine (congrArg (Cost _ · n) (if_pos e)).mpr <| (weighted_verify (G := gradedCost _ _) (O := romOracle) hh (fun _ _ => hx _) _
        (fun _ _ => hx _) (fun x S e => ((ok.wf (H := C.hashes)).pos.shape x S e).1.le) st π).mono ?_
      rw [e]; exact hs
  · by_cases e : π.msgs.length = (c.tail C.hashes).iop.n
    · refine .inl (((hh _).bind fun _ => (hh _).bind fun _ => Cost.map
        (weighted_replay (G := gradedCost _ _) (O := romOracle) hh (fun _ _ => hx _) ..) _).mono ?_)
      rw [e]
      exact le_trans (show 1 + (1 + (c.μ + 3) * (2 * c.B + 1)) ≤ _ by omega) hs
    · exact .inr (if_neg e)

end Sylvanite
