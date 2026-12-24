import MoulinMajority.Witness.PackedOnBytes.PassOnPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at' ridOf namedOf)
open MoulinMajority.ByteMove.PkWit.R5.OnBytes (Sup)

def cP (j : Sit) : ℕ := 5 + j.val
theorem cP_inj : Injective cP := fun a b e => Fin.ext (by simp only [cP] at e; omega)
variable (S : PkScript) {h : Bytes → Dig} (L : Low2 R5.Below S.g h) (parts : List Bytes)
def moveP (n : ℕ) (j : Sit) : ByteMove Tri := .reply (cP j) (commonP (tP S.key) (at' (tP S.key) n) (S.B n) S.ν (S.X n))
  (privateP (tP S.key) (at' (tP S.key) n) (S.B n) (fun _ _ => []) (S.given n) j)
def HoldsP (j : Sit) (n : ℕ) (l : Link Tri) (m : R5.Below) : Prop :=
  WaitsP (tP S.key) S.ν S.B S.X h parts j n l ∧ l.runBelow = .inl (cP j) ∧ l.first = cP j ∧ l.last = S.B n j ∧
  l.isOpen = !(decide (n = 17) && decide (j ∉ (tP S.key).signers)) ∧
  l.seeds.length = (if j ∈ (tP S.key).rounders then (tP S.key).candidates else 0) ∧ (∀ x ∈ l.seeds, L.named m x) ∧
  (1 ≤ n → ∀ i ∈ (tP S.key).partners j, L.named m (l.runs i))
structure MidP (pk : Sit → Bytes) (ro : List (ℕ × Bytes × Bytes)) (rc : List (Sit × Bytes × KeyInfo × (Sit → ℕ))) (K : ℕ)
    (lv : Sit → ℕ) (w : Wires Tri) (m : R5.Below) : Prop where
  wire : w.pk = pk ∧ w.committees = ro ∧ w.stored = rc
  links : ∀ j, ∃ l, w.links[cP j]? = some l ∧ HoldsP S L parts j (lv j) l m
  core : (L.core m).1.tables = [] ∧ (L.core m).2.runs.length = K ∧ ∀ j, S.RunAt (L.core m) j (lv j) (cP j)
  mates : ∀ i, ∃ l' ∈ w.links.find? (fun x => x.party = i ∧ S.ν i = x.nonce), l'.first = S.f i
end MoulinMajority.ByteMove.PkWit.Pass
