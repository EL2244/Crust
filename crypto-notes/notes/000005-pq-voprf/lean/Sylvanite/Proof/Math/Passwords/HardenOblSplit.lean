import Sylvanite.Proof.Math.Passwords.HardenObl
import Sylvanite.Proof.Math.Passwords.OneSecret
/-! Obliviousness with the decoy's term apart: it counts only if an unknown account is checked. -/
open ENNReal
namespace Sylvanite.Pw.Obl
open Final Final.Model Sylvanite.Comp Harden Back Privacy

/-- Checks for accounts that have no record. -/
def unknown : Blind → ℕ
  | .verify _ (.inr _) _ => 1
  | _ => 0

/-- The decoy's term, for `qU` checks of unknown accounts. -/
noncomputable def decoy (qU : ℕ) (ε : ℝ≥0∞) : ℝ≥0∞ := if qU = 0 then 0 else ε

section
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {ob : O → Bytes} {Leak : Type}
  (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H} (S : Scheme Bytes H Leak)
  {X : Uc.Simulator M (ef.world ob blank) Leak} (ver : Bool) (shape : Bytes → Option Shape)
  (A : Adv M Leak Blind Blind.Ans Bool) {a c qH q qU : ℕ}
  (hX : ∀ r s, (X.step r s).Cost (Sum.elim (Sum.elim (ef.world ob blank).M.cost fun _ => 1) fun _ => 1)
    (Sum.elim (fun r => a * Sum.elim M.cost (fun _ => 1) r) (fun _ => c) r))
  (hH : Hashes A qH) (hq : Calls A (Sum.elim (fun _ => 1) fun _ => 0) q)
  (hU : Calls A (Sum.elim unknown fun _ => 0) qU)

include hU in
theorem cells_unknown {N} (ι : Bytes × Bytes → N) :
    Calls (onCells hard S ver shape A (X := X) ι).prune (Sum.elim (fun _ => 1) fun _ => 0) qU := by
  have z := fun {β} (p : (ef.model blank).Prog β) => sp_alone (RG := SumR (fun _ : N => Block) RE)
    (u := Sum.elim (fun _ => 1) fun _ => 0) (SP.of_cost (fit := fun _ _ => True) (Cost.zero p))
  refine SP.prune (P := fun _ => True) ((SP.sim (fun _ => True) (fit := fun _ _ => True) ?_
    (.of_cost hU) trivial).map (fun _ _ => trivial) le_rfl)
  rintro (r | r | r) s -
  · exact (z _).mono fun _ _ => ⟨trivial, trivial⟩
  · refine SP.bind (P := fun _ => True) (m := unknown r) ?_ (fun u _ => (z _).mono fun _ _ => ⟨trivial, trivial⟩) le_rfl
    cases e : s.1.need r
    · trivial
    · refine (SP.ask _).map (fun _ _ => trivial) ?_
      rcases r with _ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> first | exact le_rfl | cases e
  · exact SP.pure' ⟨trivial, trivial⟩

variable {L : Loss} (hL : Laws (ef.model blank) L) {lossP} (hP : CollP (ef.model blank) ob lossP)
  {k₁} (hK : OneSecret (ef.model blank) k₁)
include hX hH hq hU hL hP hK

theorem side_split (b) : let T := a * qH + (2 * c + 6) * q
    Close (L.coll T + lossP T + L.search T (1 / 2 ^ num(digestBits)) + decoy qU (k₁ T (1 / 2 ^ 256)))
      (hybrid hard S X ver (oblivious shape b) A)
      (runP _ (onCells hard S ver shape A (X := X) fun a => ((), pick b a))) := by
  intro T
  have u := cells_unknown hard S ver shape A hU (X := X) fun a => ((), pick b a)
  have k : Close (decoy qU (k₁ T (1 / 2 ^ 256)))
      (runP _ ((onCells hard S ver shape A (X := X) fun a => ((), pick b a)).prune.subst (keyed _ ins)))
      (runP _ (onCells hard S ver shape A (X := X) fun a => ((), pick b a)).prune) := by
    unfold decoy
    split_ifs with e
    · exact .of_eq (keyed_unused ins (e ▸ u))
    · exact hK ins (first 32) (1 / 2 ^ 256) (fun r a r' a' e => by simpa [ins, and_comm] using e)
        (fun k => pr_first (by decide) k) _ _ _ (cells_hashes hard S ver shape A hX hH hq _) u
  rw [runP_subst_prune, runP_prune, ← avg_eq] at k
  refine Close.trans ?_ k
  rw [hybrid_from]
  exact Close.bind_left fun d e => (close_of_pr fun ω => pr_top hard S ver shape A ω b (length_bytes e)).mono
    (bad_le hL hP (from_cost hard S ver shape A hX hH hq b d))

end

end Sylvanite.Pw.Obl
