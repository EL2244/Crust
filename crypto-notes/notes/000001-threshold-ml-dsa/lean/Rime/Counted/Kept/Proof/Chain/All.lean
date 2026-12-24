import Rime.Counted.Kept.Proof.Chain.End
import Rime.Counted.Kept.Proof.Chain.Forgery
import Rime.Counted.Proof.Join.Mono
import Rime.Counted.Proof.Join.Nums
open Cost Rime.Counted.Kept
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted.Blocks
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Rime.Counted.Lin
open Cost.Kept (Truly)
open Rime.Counted.Kept (Bill Priced text takes ends)
open Rime.Counted.Join (onRow toy nums)
structure Served (x : Caps) (n : Nums) (s : ℕ → ℕ) (P : ℕ → ℕ → Bill) : Prop where
  pass : ∃ C, Kept.text C ≤ s 0 ∧ ∀ j < 2, ∀ E t, Priced x 0 j (C j) E (Truly E (Signs x.L Bytes) (2 ^ 23)) passC Circuit.nought (P 0 j) t
  kem : Kept.KemAns x (n.size 1) (s 1) (n.ans 1) (P 1)
  prf : Kept.PrfAns x (n.size 2) (s 2) (n.ans 2) (P 2)
  key : Kept.KeyAns x (n.size 3) (s 3) (n.ans 3) (P 3)
  sis : Kept.SisAns x (n.size 4) (s 4) (n.ans 4) (P 4)
def Checked (c : ℕ → ℕ → ℕ) (n : Nums) (s : ℕ → ℕ) (P : ℕ → ℕ → Bill) : Prop := let size (i : ℕ) := (4 * n.size i + s i + 28) / 5
  Counted.Checked c { n with size := size } ∧ n.mark.s + 3 * n.euf.s + 2 ^ 16 + 2000 + s 0 ≤ c 0 0 ∧ (∀ j < 2, (P 0 j).Under (c 0) j) ∧
    ∀ i < 5, i ≠ 0 → ∀ j < 2, ((P i j).add 12).Under (c i) j
instance {c n s P} : Decidable (Checked c n s P) := by unfold Checked; infer_instance
theorem parts_of {c : Row → ℕ → ℕ → ℕ} (n : Row → Nums) (s : Row → ℕ → ℕ) (B : Row → ℕ → ℕ → Bill)
    (P : ∀ x D, Hyps x D → Proved x (n x.ρ) ∧ Served x (n x.ρ) (s x.ρ) (B x.ρ)) (C : ∀ ρ ∈ Rime.rows, Checked (c ρ) (n ρ) (s ρ) (B ρ)) :
    Kept.Parts c := fun x D H => by
  obtain ⟨P, S⟩ := P x D H
  obtain ⟨⟨c₀, c₁, c₂, c₃, c₄⟩, t₀, u₀, u⟩ := C x.ρ H.row
  obtain ⟨Ch, z, pass⟩ := S.pass
  have room (i) (h : i < 5) (h' : i ≠ 0) : Room (c x.ρ i) (B x.ρ i) ((n x.ρ).size i) (s x.ρ i) ((4 * (n x.ρ).size i + s x.ρ i + 28) / 5) :=
    ⟨by omega, u i h h'⟩
  exact ⟨euf_solved H P.mark P.euf P.eufLaw P.perms c₀ pass (le_trans (Nat.add_le_add_left z _) t₀) u₀, fun r hr =>
    ⟨fun j hj m => kem_solved H P.mark P.turn P.kemUp.1 P.kemUp.2.1 P.laws P.perms hr (room 1 (by omega) (by omega)) m P.kem P.pair P.kemUp.2.2
        P.pairWay S.kem hj c₁,
      fun j => prf_solved H P.mark P.turn P.prfUp.1 P.prfUp.2.1 P.laws P.perms hr (room 2 (by omega) (by omega)) j P.prf P.rand P.prfUp.2.2
        P.keyWay S.prf P.work c₂,
      key_solved H P.mark P.turn P.latUp.1 P.latUp.2.1 P.laws P.perms hr (room 3 (by omega) (by omega)) P.bottom P.keyUp.1 P.keyUp.2.1 P.latUp.2.2
        P.keyUp.2.2.1 P.keyUp.2.2.2 P.work P.cm P.key P.fipsWay S.key c₃,
      sis_solved H P.mark P.turn P.latUp.1 P.latUp.2.1 P.laws P.perms hr (room 4 (by omega) (by omega)) P.bottom P.sisUp.1 P.sisUp.2.1 P.latUp.2.2
        P.sisUp.2.2.1 P.sisUp.2.2.2 P.work P.cm P.sis S.sis c₄⟩⟩
section
variable {x : Caps} {I' Q' α' : Type} [_root_.Cost.Data Q'] {R' : Q' → Type} [∀ z, _root_.Cost.Data (R' z)] {i s s' : ℕ} {c c' : ℕ → ℕ} {P : ℕ → Bill}
  {X : Chain x I' R' α'} [Merges x X.V] {lay at₀ view φ}
theorem forget (A : Kept.AnsCert x i s s' c P X lay at₀ view φ) : AnsCert x i s c X lay at₀ view φ := fun a b d =>
  let ⟨thin, k, _, h₁, _, h₂, h₃, h₄, h₅⟩ := A a b d; ⟨thin, k, h₁, h₂, h₃, h₄, fun D y θ t v hv => (h₅ D y θ t v hv).1⟩
theorem raise (h : Join.Above c' c) (A : Kept.AnsCert x i s s' c' P X lay at₀ view φ) : Kept.AnsCert x i s s' c P X lay at₀ view φ := fun a b d => by
  obtain ⟨thin, k, C, h₁, z, h₂, h₃, h₄, h₅⟩ := A a b d
  refine ⟨thin, k, C, h₁, z, h₂.mono h.1, h₃, h₄, fun D y θ t v hv => ⟨⟨fun z => ((h₅ D y θ t v hv).1.1 z).mono fun _ _ _ u =>
    ⟨u.1, u.2.trans (h.steps y (by rcases z with _ | _ <;> simp [kind]) _)⟩, fun j hj a' g w => ?_⟩, (h₅ D y θ t v hv).2⟩⟩
  obtain ⟨u, l, m⟩ := (h₅ D y θ t v hv).1.2 j hj a' g w
  exact ⟨u, l, fun e => (m e).trans (h.units hj ..)⟩
end
def bare (c : Row → ℕ → ℕ → ℕ) (ρ : Row) (i j : ℕ) : ℕ := if j = 46 ∨ j = 50 ∨ j = 66 ∨ j = 146 then c ρ i j - 12 else c ρ i j
def Covered (c : Row → ℕ → ℕ → ℕ) (s : Row → ℕ → ℕ) (P : Row → ℕ → ℕ → Bill) (ρ : Row) : Prop :=
  (Join.Above (Answers.kemNums ρ) (bare c ρ 1) ∧ Join.Above (Answers.prfNums ρ) (bare c ρ 2) ∧
    Join.Above (Answers.keyNums ρ) (bare c ρ 3) ∧ Join.Above (Answers.sisNums ρ) (bare c ρ 4)) ∧
    Checked (c ρ) (onRow (nums (bare c)) ρ) (s ρ) (P ρ)
instance {c s P ρ} : Decidable (Covered c s P ρ) := by unfold Covered; infer_instance
theorem parts_at {c : Row → ℕ → ℕ → ℕ} {s : Row → ℕ → ℕ} {P : Row → ℕ → ℕ → Bill} (C : ∀ ρ ∈ Rime.rows, Covered c s P ρ)
    (S : ∀ x : Caps, x.ρ ∈ Rime.rows → Served x (nums (fun ρ i => [Answers.kemNums ρ, Answers.prfNums ρ, Answers.keyNums ρ, Answers.sisNums ρ].getD (i - 1) 0) x) (s x.ρ) (P x.ρ)) :
    Kept.Parts c := parts_of (onRow (nums (bare c))) s P (fun x D H => by
  have h : 0 < x.ρ.n ∧ x.ρ.t - 1 ≤ x.ρ.n := (by decide : ∀ ρ ∈ Rime.rows, 0 < ρ.n ∧ ρ.t - 1 ≤ ρ.n) _ H.row
  obtain ⟨a₁, a₂, a₃, a₄⟩ := (C x.ρ H.row).1
  have S := S x H.row
  have S : Served x (nums (bare c) x) (s x.ρ) (P x.ρ) := ⟨S.pass, fun r j m => raise a₁ (S.kem r j m), fun r j => raise a₂ (S.prf r j),
    fun r => raise a₃ (S.key r), fun r => raise a₄ (S.sis r)⟩
  rw [onRow, dif_pos h, Join.same]
  exact ⟨Join.proved x (fun r j m => forget (S.kem r j m)) (fun r j => forget (S.prf r j)) (fun r => forget (S.key r)) fun r => forget (S.sis r), S⟩)
  fun ρ h => (C ρ h).2
end Rime.Counted.Blocks
