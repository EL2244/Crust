import RobustTools.Witness.Accounts
import RobustTools.Witness.Certificates
import RobustTools.Proof.VerdictAccount
import RobustTools.Statement.Tallies
/-! # The premises at size

There are 25 holders with the points 1 to 25 modulo 8380417, `f = 8`, and the first eight holders are corrupt. The nine slots are 0 and
26 to 33. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Checks Proof
open SeedEngine (Points Sets Slots residues)

namespace Size
local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
abbrev F := ZMod 8380417
theorem apart {a b : ℕ} (ha : a < 8380417) (hb : b < 8380417) (ne : a ≠ b) : IsUnit ((a : F) - b) :=
  isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun e => ne (by
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e))
theorem many : residues F = 8380417 :=
  (Nat.card_congr (Equiv.ofBijective _ ⟨(IsLocalRing.residue _).injective, IsLocalRing.residue_surjective⟩)).symm.trans (Nat.card_zmod _)
theorem field : IsField F := Field.toIsField F
def pts : Points (Fin 25) F := ⟨fun l => (l.val + 1 : ℕ), fun j l h => apart (by omega) (by omega) fun e => h (Fin.ext (by omega))⟩
def nine : Slots pts (Fin 9) := ⟨fun s => (if s.val = 0 then 0 else s.val + 25 : ℕ),
  fun s j => apart (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega),
  fun s t h => apart (by split_ifs <;> omega) (by split_ifs <;> omega) fun e => h (Fin.ext (by split_ifs at e <;> omega))⟩
def eight : Finset (Fin 25) := {l | l.val < 8}
theorem card_eight : #eight = 8 := by decide
theorem hides : HidesAll eight (holding 8 eight) := allHide _ 8 eight card_eight.le (by simp)
abbrev words : Wording (Fin 25) 8 :=
  { Label := Unit, Pos := Bool, S := Fin 9, R := fun _ => F, pts := fun _ => pts, slots := fun _ => nine, corrupt := eight,
    hidden := holding 8 eight }
/-- All 25 send at a place that is packed on nine slots, and the last 17 at an unpacked place. -/
def shapes : Bool → Shape (Fin 25) (Fin 9) := fun p => if p then ⟨univ, .inl univ⟩ else ⟨eightᶜ, .inr 0⟩
abbrev veils : Veiling (Fin 25) 8 :=
  { Label := Unit, Rg := Unit, K := fun _ => F, pts := fun _ => pts, slot := fun _ => nine.a 0, corrupt := eight, hidden := holding 8 eight }
abbrev tallies : Tallying (Fin 25) 8 :=
  { Key := Unit, Blind := Unit, Rg := Unit, Salt := Fin 256 → Bool, Dg := Fin 512 → Bool, S := Fin 9, K := fun _ => F, I := fun _ => Fin 10,
    pts := fun _ => pts, slots := fun _ => nine, base := 0, corrupt := eight, hidden := holding 8 eight, least := 8380417,
    large := fun _ => (ZMod.card _).ge, plain := True }
/-- One ring, with hands of one wire and the affine forms on them. -/
abbrev checks : Checks where
  Rg := Unit
  K _ := F
  η _ := Unit × (Unit → F)
  A _ := Unit
  B _ := Unit
  forms _ := Form.affine ⊤ Unit
  node _ := Nat.cast
  pair _ _ := ((), ())
  cap := 1
/-- The row `u² = k`, with one level of two blocks. -/
def square (k : F) : checks.Statement := fun _ => ⟨[], 0, [⟨[((·.1.2 ()), (·.1.2 ()))], fun _ => -k⟩], [2]⟩
/-- The wire `X⁸`, read at each holder, with zero masks. -/
def hands (l : Fin 25) : checks.Hand := fun _ => (((), fun _ => pts.x l ^ 8), 0)
/-- The message of honest code on the hand `h`, under the coins `a`. -/
def spoken (S : checks.Statement) (h : checks.Hand) (a : checks.Coins) : ℕ → checks.Talk
  | 0 => []
  | n + 1 => spoken S h a n ++ [(part S (spoken S h a n) h, a)]
theorem spoken_length (S h a n) : (spoken S h a n).length = n := by induction n <;> simp [spoken, *]
theorem spoken_take (S h a) {m n : ℕ} (k : m ≤ n) : (spoken S h a n).take m = spoken S h a m := by
  induction n, k using Nat.le_induction with
  | base => exact List.take_of_length_le (spoken_length ..).le
  | succ n k ih => rw [spoken, List.take_append_of_le_length (by rw [spoken_length]; exact k), ih]
theorem spoken_part (S h a n) (m : ℕ) (hm : m < (spoken S h a n).length) :
    (spoken S h a n)[m].1 = part S ((spoken S h a n).take m) h := by
  have k : m + 1 ≤ n := by rwa [spoken_length] at hm
  have e : (spoken S h a n)[m] = ((spoken S h a n).take (m + 1))[m]'(by simp [spoken_length]; omega) := by simp
  rw [e, spoken_take S h a (by omega : m ≤ n)]
  simp only [spoken_take S h a k, spoken]
  rw [List.getElem_append_right (spoken_length ..).le]
  simp [spoken_length]
theorem ok : checks.Ok := fun _ => ⟨Form.affine_const (A := ⊤) Submodule.mem_top 1, SeedEngine.Witness.numbers_are_nodes,
  fun p hp q hq _ => by have hp : p < 1 := hp; have hq : q < 1 := hq; omega⟩
theorem valid (k : F) : Valid (square k) := fun _ => by simp [Claim.Ok, Claim.Plain, Claim.products, Claim.all, square]
theorem straight (k : F) : Straight (square k) := fun c y hy => by
  obtain rfl : y = (⟨[((·.1.2 ()), (·.1.2 ()))], fun _ => -k⟩, 0) := by simpa [Claim.all, square] using hy
  have w : (fun v => v.1.2 ()) ∈ Form.affine (checks.forms c) ℕ := ⟨_, Form.affine_at ⊤ (), 0, fun _ _ => (add_zero _).symm⟩
  exact ⟨fun z hz => by obtain rfl := List.mem_singleton.1 hz; exact ⟨w, w⟩, Form.affine_const (ok c).1 _⟩
theorem fit : Fit pts (checks.forms ()) Set.univ 8 (hands · ()) :=
  ⟨fun φ hφ => affineLies _ _ _ _ pts ⊤ _ 8 φ (fun l => ((), fun _ => pts.x l ^ 8)) hφ ⟨fun ψ _ => Lies.const pts _ 8 (ψ ()), fun _ =>
    ⟨Polynomial.X ^ 8, by simp, fun _ _ => by simp⟩⟩, fun _ => .const ..⟩
/-- Accounts on this ring, with digests of 512 bits. A valid statement has one row, so one input at most. -/
abbrev accounts : Accounting (Fin 25) 8 :=
  { checks with
    Dg := Fin 512 → Bool, Sm := Fin 512 → Bool, P := fun _ => F, emb := fun _ => .id _, ptsP := fun _ => pts, pts := fun _ => pts,
    slot := fun _ => nine.a 0, wide := 256, deep := 4, corrupt := eight, hidden := holding 8 eight }
abbrev Written := Text (Fin 512 → Bool) (Fin 25) (Fin 512 → Bool) (Unit → F) F F Unit
def spelt (x : Written) : Bytes := List.replicate ((exists_injective_nat Written).choose x) 0
/-- A summary names its prover, and the parts of a digest name a set of holders. -/
abbrev judging : Judging 25 8 where
  Kid := Fin 512 → Bool
  Dg := Fin 512 → Bool
  Rg := Unit
  Summary := Fin 25
  Parts := Finset (Fin 25)
  Val := F
  Extra := Unit
  K _ := F
  pts _ := pts
  keys := ()
  slot := 0
  prover := id
  members := id
  read _ := id
  code := spelt
  corrupt := eight
/-- The values on the summary of `j` lie on `(X - p_j)⁸`, and each key is 2, with points on `2 + X⁸`. -/
def world : judging.World := ⟨fun j _ l _ => (pts.x l - pts.x j) ^ 8, fun _ l => 2 + pts.x l ^ 8, fun _ _ => 2⟩
end Size
open Size

/-- **Hidden families, words, veils and tallies among 25.** The family of all sets that hold the eight corrupt holders is hidden and spans
beside each holder, a place packed on nine slots and an unpacked place of 17 senders keep `|P| - |σ| ≥ 2f`, and the settings for veils
and tallies meet their premises. -/
theorem sizeMet : #eight = 8 ∧ HidesAll eight (holding 8 eight) ∧ Hides words.corrupt words.hidden ∧
    (∀ p, 2 * 8 + #(shapes p).σ ≤ #(shapes p).P) ∧ veils.Ok ∧ tallies.Ok := by
  refine ⟨card_eight, hides, hides.1, fun p => ?_, ⟨hides, fun _ => nine.slot 0⟩, hides.1, fun _ => many.ge, fun _ _ => field⟩
  cases p <;> simp [shapes, Shape.σ, card_compl, card_eight]

/-- **The premises of the verdict on an account among 25.** An honest prover `j` proves that the square of its point on `X⁸` is `p_j¹⁶`. On
all coins and veils, the values of the 17 honest holders fit a polynomial of degree 8, whatever the others send, and it is zero at `p_j`. -/
theorem verdictAtSize (j : Fin 25) (a : Size.checks.Coins) (p : Sets (Fin 25) 8 → F) (z : Fin 25 → F) :
    let S := square (pts.x j ^ 16)
    let t := spoken S (hands j) a 3
    Size.checks.Ok ∧ Valid S ∧ Straight S ∧ t.length = depth S + 2 ∧ Fit pts (Size.checks.forms ()) Set.univ 8 (hands · ()) ∧
    2 * 8 + 1 ≤ #eightᶜ ∧ ((∀ l ∉ eight, z l = delta S t () (hands l ()) + veil pts (nine.a 0) j p l) →
      ∃ g : Polynomial F, g.natDegree ≤ 8 ∧ (∀ l ∈ eightᶜ, g.eval (pts.x l) = z l) ∧ g.eval (pts.x j) = 0) := by
  intro S t
  have hl : t.length = depth S + 2 := by simp [t, spoken_length, depth, S, square]
  have hT : 2 * 8 + 1 ≤ #eightᶜ := by simp [card_compl, card_eight]
  refine ⟨ok, valid _, straight _, hl, fit, hT, fun hz => ?_⟩
  obtain ⟨g, h1, h2⟩ := (trueAnswers _ 8 Size.checks () pts (nine.a 0) Set.univ (delta S t ()) (hands · ()) j p
    (deltaForm _ S S t t () ok (straight _)).1 fit).1
  have fits : ∀ l ∈ eightᶜ, g.eval (pts.x l) = z l := fun l k => (h2 l trivial).trans (hz l (mem_compl.1 k)).symm
  refine ⟨g, h1, fits, (accountVerdict _ 8 _ S t () pts _ eight eightᶜ hands j p z g ok (valid _) (straight _) hl fit card_eight.le hz hT h1
    fits).1 (spoken_part _ _ _ _) fun c y hy => ?_⟩
  obtain rfl : y = (⟨[((·.1.2 ()), (·.1.2 ()))], fun _ => -pts.x j ^ 16⟩, 0) := by simpa [Claim.all, S, square] using hy
  simp only [Quad.eval, Claim.wires, hands, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **Accounts and certificates among 25.** The setting for accounts meets its premises. So does a setting for signed claims, with a world
whose values and points have degree 8 and in which each prover's own value is zero. -/
theorem judgingAtSize : Size.accounts.Fine ∧ judging.Ok ∧ Size.world.Ok ∧ ∀ j g, Size.world.value j g (judging.prover j) = 0 := by
  refine ⟨⟨ok, hides, fun _ => ⟨nine.slot 0, fun _ => rfl⟩⟩, ⟨card_eight.le, fun _ _ h => (exists_injective_nat Written).choose_spec
    (by simpa [spelt] using congrArg List.length h)⟩, ⟨fun j _ _ => ⟨(Polynomial.X - Polynomial.C (pts.x j)) ^ 8, ?_, fun _ _ => by simp [Size.world]⟩,
    fun _ => ⟨2, ⟨Polynomial.C 2 + Polynomial.X ^ 8, by compute_degree, by simp, fun _ _ => by simp [Size.world]⟩, fun _ _ => rfl⟩⟩,
    fun j _ => funext fun _ => by simp [Size.world]⟩
  exact Polynomial.natDegree_pow_le.trans (by have := Polynomial.natDegree_X_sub_C_le (pts.x j); omega)

end RobustTools.Witness
