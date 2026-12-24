import RobustTools.MainGrids
import RobustTools.Proof.Keys
import Mathlib.FieldTheory.Finite.GaloisField
/-! # Accounts on grids at the sizes of Yedoma

The ring is the field of `1021²⁶` elements. The part `w` has 24 rows of 64 terms and 26 columns (code/yedoma/src/profile.rs and sign.rs), in one slot (section 7 of
specs/exact-robust.md). Fetch ends in 624 inputs
modulo 1021, and these are the right side of Shift. The block counts are those of `least` in code/seed-engine/src/program/runs.rs. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Grids
open RobustTools.Checks (depth)
open RobustTools.Proof.Form (affine affine_at affine_const mem_sum mem_mul mem_neg)
open SeedEngine (Points residues)
open scoped ENNReal

namespace Fetch
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
abbrev P := GaloisField 1021 26
instance : Fintype P := Fintype.ofFinite _
/-- Hands of numbered points, the affine forms on them, and one weight for each of `2¹⁸` rows. -/
abbrev checks : Checks where
  Rg := Unit
  K _ := P
  η _ := Unit × (ℕ → P)
  A _ := Fin (2 ^ 18)
  B _ := Unit
  forms _ := affine ⊤ ℕ
  node _ := Nat.cast
  pair _ p := (⟨p % 2 ^ 18, Nat.mod_lt _ (by norm_num)⟩, ())
  cap := 2 ^ 18
abbrev Wires := (Unit × (ℕ → P)) × (ℕ → P)
/-- Fetch: the points 0 to 1535 times the points 1536 to 3199, less the inputs. -/
def fetch : Grid Wires P :=
  ⟨1, 24, 26, 64, fun r b _ v => v.1.2 (r * 64 + b), fun c b _ v => v.1.2 (1536 + (c * 64 + b)), fun r c _ v => -v.2 (r * 26 + c)⟩
/-- Shift: the points 3200 to 3823 times the inputs, plus the points from 3824 on. -/
def shift : Grid Wires P :=
  ⟨26, 1, 1, 24, fun _ b o v => v.1.2 (3200 + (b * 26 + o)), fun _ b o v => v.2 (b * 26 + o), fun _ _ o v => v.1.2 (3824 + o)⟩
/-- The value of Fetch at row `r` and column `c`. -/
def dot (r c : ℕ) (u : Unit × (ℕ → P)) : P := ∑ b ∈ range 64, u.2 (r * 64 + b) * u.2 (1536 + (c * 64 + b))
def values : List (Unit × (ℕ → P) → P) := (List.range 624).map fun i => dot (i / 26) (i % 26)
variable (θ : ℕ → P)
/-- Fetch alone folds 64 products. -/
def alone : Statement checks := fun _ => ⟨values, 624, fetch.entries θ, fetch.lines θ 0, [4, 4, 5]⟩
/-- Fetch and Shift fold 688 products. -/
def both : Statement checks := fun _ => ⟨values, 624, fetch.entries θ ++ shift.entries θ, fetch.lines θ 0 ++ shift.lines θ 64, [5, 5, 5, 6]⟩

theorem apart {K : Type} [Field K] [CharP K 1021] {a b : ℕ} (ha : a < 1021) (hb : b < 1021) (ne : a ≠ b) : IsUnit ((a : K) - b) :=
  isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun e => ne (CharP.natCast_injOn_Iio K 1021 ha hb e))
theorem own : Own checks := fun _ p hp q hq e => by
  have : p % 2 ^ 18 = q % 2 ^ 18 := congrArg Fin.val e
  rwa [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at this
theorem ok : checks.Ok := fun c => ⟨affine_const (A := ⊤) Submodule.mem_top 1, fun m hm m' hm' ne => apart (by omega) (by omega) ne,
  fun p hp q hq e => own c hp hq (congrArg Prod.fst e)⟩
theorem many : residues P = 1021 ^ 26 :=
  (Nat.card_congr (Equiv.ofBijective _ ⟨(IsLocalRing.residue _).injective, IsLocalRing.residue_surjective⟩)).symm.trans (GaloisField.card 1021 26 (by norm_num))
theorem perCall : checks.perCall = 14 / 1021 ^ 26 := by
  simp only [Checks.perCall, Fintype.sum_unique, many, Nat.cast_pow, Nat.cast_ofNat]
theorem free : ∃ θ : ℕ → P, LinearIndependent (ZMod 1021) fun c : Fin 26 => θ c := by
  let b := Module.finBasisOfFinrankEq (ZMod 1021) P (GaloisField.finrank 1021 (n := 26) (by norm_num))
  exact ⟨fun c => if h : c < 26 then b ⟨c, h⟩ else 0, by simpa using b.linearIndependent⟩

theorem listed {η K : Type} [CommRing K] (x : Sheet η K) : x.shape.products.length = x.rows.length * x.right.length := by
  have e : x.shape.all.map (fun y => y.1.prods.length) =
      (x.shape.inner.mapIdx (fun i q => q.less i) ++ x.shape.rows).map (·.prods.length) := by
    rw [Claim.all, ← List.zipIdx_map_fst 0 (_ ++ _), List.map_map, List.zipIdx_map_fst]; rfl
  simp only [Claim.products, List.length_flatMap, List.length_map, e, List.map_append, List.sum_append]
  rw [List.sum_eq_zero fun n hn => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hn
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hq
    simp [Sheet.shape, Quad.less]]
  simp [Sheet.shape, comp_def]
theorem entries_fetch : (fetch.entries θ).length = 64 := by simp [Grid.entries, fetch]
theorem entries_shift : (shift.entries θ).length = 624 := by simp [Grid.entries, shift]
theorem lines_fetch (n) : (fetch.lines θ n).length = 24 := by simp [Grid.lines, fetch]
theorem lines_shift (n) : (shift.lines θ n).length = 26 := by simp [Grid.lines, shift]
theorem folds {η K : Type} [CommRing K] {x : Sheet η K} (a : x.rows.length ≠ 0) (b : x.right.length ≠ 0) : ¬ x.shape.Plain := fun p => by
  rcases (Form.plain_iff x).1 p with k | k <;> simp [k] at a b
theorem alone_folds : ¬ (alone θ ()).shape.Plain := folds (by simp [alone, lines_fetch]) (by simp [alone, entries_fetch])
theorem both_folds : ¬ (both θ ()).shape.Plain := folds (by simp [both, lines_fetch, lines_shift]) (by simp [both, entries_fetch, entries_shift])
theorem alone_valid : Valid (alone θ) := fun _ => ⟨by simp [alone, lines_fetch], by rw [if_neg (alone_folds θ)]; simp [alone, entries_fetch]⟩
theorem both_valid : Valid (both θ) := fun _ => ⟨by simp [both, lines_fetch, lines_shift], by
  rw [if_neg (both_folds θ)]; simp [both, entries_fetch, entries_shift]⟩
theorem both_depth : depth (shape (both θ)) = 4 := by simp [depth, shape, Sheet.shape, both]

theorem on_hand (i : ℕ) : (fun v : Wires => v.1.2 i) ∈ affine (checks.forms ()) ℕ := ⟨_, affine_at ⊤ i, 0, fun _ _ => (add_zero _).symm⟩
theorem grid_straight {g : Grid Wires P} (l : ∀ a b o, g.left a b o ∈ affine (checks.forms ()) ℕ) (r : ∀ a b o, g.right a b o ∈ affine (checks.forms ()) ℕ)
    (z : ∀ a b o, g.lin a b o ∈ affine (checks.forms ()) ℕ) (n : ℕ) : (∀ φ ∈ g.entries θ, Affine (checks.forms ()) φ) ∧
      ∀ q ∈ g.lines θ n, (∀ k, Affine (checks.forms ()) (q.left k)) ∧ Affine (checks.forms ()) q.rest := by
  refine ⟨fun φ hφ => ?_, fun q hq => ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hφ
    exact mem_sum (M := affine _ ℕ) _ fun _ _ => mem_mul _ (r ..)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    refine ⟨fun k => ?_, mem_sum (M := affine _ ℕ) (range g.cols) fun c _ => mem_mul (θ c) (z _ c _)⟩
    simp only [Grid.line]
    split_ifs
    exacts [l .., (affine _ ℕ).zero_mem]
theorem both_straight : Straight (both θ) := fun _ => by
  have a := grid_straight θ (g := fetch) (fun _ _ _ => on_hand _) (fun _ _ _ => on_hand _) (fun _ _ _ => mem_neg (affine_at _ _)) 0
  have b := grid_straight θ (g := shift) (fun _ _ _ => on_hand _) (fun _ _ _ => affine_at _ _) (fun _ _ _ => on_hand _) 64
  exact ⟨fun φ k => (List.mem_append.1 k).elim (a.1 φ) (b.1 φ),
    fun q k => (List.mem_append.1 k).elim (fun k => ⟨fun i _ => (a.2 q k).1 i, (a.2 q k).2⟩) fun k => ⟨fun i _ => (b.2 q k).1 i, (b.2 q k).2⟩⟩

theorem fetch_line (r : ℕ) (v : Wires) : (fetch.line θ 0 r 0).eval (both θ ()).right v = ∑ c ∈ range 26, θ c * (dot r c v.1 - v.2 (r * 26 + c)) := by
  have := Lines.line_eval fetch θ [] (shift.entries θ) v r (o := 0) (by simp [fetch])
  simpa only [List.nil_append, List.length_nil, both, Grid.lane, fetch, dot, sub_eq_add_neg] using this
theorem shift_line {o : ℕ} (ho : o < 26) (v : Wires) : (shift.line θ 64 0 o).eval (both θ ()).right v =
    θ 0 * (∑ r ∈ range 24, v.1.2 (3200 + (r * 26 + o)) * v.2 (r * 26 + o) + v.1.2 (3824 + o)) := by
  have := Lines.line_eval shift θ (fetch.entries θ) [] v 0 (o := o) ho
  rw [entries_fetch, List.append_nil] at this
  simpa only [both, Grid.lane, shift, range_one, sum_singleton] using this
theorem first_part (h : checks.Hand) {i : ℕ} (hi : i < 624) : part (both θ) [] h () i = dot (i / 26) (i % 26) (h ()).1 - (h ()).2 (.input i) := by
  simp [part, Checks.Used, shape, Sheet.shape, both, values, hi, Quad.eval]
theorem first_wire (h : checks.Hand) {r c : ℕ} (hr : r < 24) (hc : c < 26) :
    ((shape (both θ) ()).wires (h ()) (part (both θ) [] h ())).2 (r * 26 + c) = dot r c (h ()).1 := by
  have hi : r * 26 + c < 624 := by omega
  rw [Claim.wires]
  dsimp only
  rw [if_pos (by simpa [shape, Sheet.shape, both, values] using hi), first_part θ h hi, Lines.div_lane hc, Lines.mod_lane hc, add_sub_cancel]
theorem both_sound (h : checks.Hand)
    (k : ∀ o < 26, ∑ r ∈ range 24, (h ()).1.2 (3200 + (r * 26 + o)) * dot r o (h ()).1 + (h ()).1.2 (3824 + o) = 0) :
    Sound (both θ) h (part (both θ) [] h) := fun _ q hq => by
  rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq <;> replace hi := List.mem_range.1 hi
  · rw [show fetch.outer = 1 from rfl, Nat.div_one, Nat.mod_one, fetch_line]
    exact sum_eq_zero fun c hc => by rw [first_wire θ h hi (mem_range.1 hc)]; exact (congrArg _ (sub_self _)).trans (mul_zero _)
  · have hi : i < 26 := hi
    rw [show shift.outer = 26 from rfl, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, shift_line θ hi,
      sum_congr rfl fun r hr => by rw [first_wire θ h (mem_range.1 hr) hi]]
    exact (congrArg _ (k i hi)).trans (mul_zero _)

/-- 25 holders with the points 1 to 25. -/
def pts (K : Type) [Field K] [CharP K 1021] : Points (Fin 25) K :=
  ⟨fun l => (l.val + 1 : ℕ), fun j l h => apart (by omega) (by omega) fun e => h (Fin.ext (by omega))⟩
def eight : Finset (Fin 25) := {l | l.val < 8}
/-- Accounts among them, with the first eight corrupt, 624 inputs modulo 1021 and four levels. -/
abbrev accounts : Accounting (Fin 25) 8 :=
  { checks with
    Dg := Fin 512 → Bool, Sm := Fin 512 → Bool, P := fun _ => ZMod 1021, emb := fun _ => algebraMap _ _, ptsP := fun _ => pts _, pts := fun _ => pts _,
    slot := fun _ => 0, wide := 624, deep := 4, corrupt := eight, hidden := holding 8 eight }
/-- Both sides of Fetch and the left side of Shift lie on `X⁸`, the linear parts of Shift are the constant that makes it true at `j`, and the known parts of masks are zero. -/
def hands (j l : Fin 25) : checks.Hand := fun _ => (((), fun i => if i < 3824 then (pts P).x l ^ 8 else -(1536 * (pts P).x j ^ 24)), 0)
theorem fine : accounts.Fine := ⟨ok, Proof.allHide _ 8 eight (by decide) (by simp), fun _ =>
  ⟨fun l => by
    have := apart (K := ZMod 1021) (a := 0) (b := l.val + 1) (by omega) (by omega) (by omega)
    rwa [Nat.cast_zero] at this, fun _ => map_natCast ..⟩⟩
theorem fit (j : Fin 25) : Fit (pts P) (checks.forms ()) Set.univ 8 (hands j · ()) :=
  ⟨fun φ hφ => Proof.affineLies _ _ _ _ (pts P) ⊤ _ 8 φ (fun l => (hands j l ()).1) hφ ⟨fun ψ _ => Lies.const _ _ 8 (ψ ()), fun i => by
    simp only [hands]
    split_ifs
    exacts [⟨Polynomial.X ^ 8, by simp, fun _ _ => by simp⟩, .const ..]⟩, fun _ => .const ..⟩
theorem hands_sound (j : Fin 25) : Sound (both θ) (hands j j) (part (both θ) [] (hands j j)) := both_sound θ _ fun o ho => by
  have a {i : ℕ} (hi : i < 3824) : (hands j j ()).1.2 i = (pts P).x j ^ 8 := if_pos hi
  rw [sum_congr rfl (g := fun _ => 64 * (pts P).x j ^ 24) fun r hr => by
    have := mem_range.1 hr
    rw [a (by omega), dot, sum_congr rfl (g := fun _ => (pts P).x j ^ 16) fun b hb => by
      have := mem_range.1 hb
      rw [a (by omega), a (by omega)]; ring]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]; ring,
    show (hands j j ()).1.2 (3824 + o) = -(1536 * (pts P).x j ^ 24) from if_neg (by omega)]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]; ring
/-- The message of honest code on the hand `h`, under the coins `a`. -/
def spoken (h : checks.Hand) (a : ℕ → checks.Coins) : ℕ → checks.Talk
  | 0 => []
  | n + 1 => spoken h a n ++ [(part (both θ) (spoken h a n) h, a n)]
theorem spoken_length (h a n) : (spoken θ h a n).length = n := by induction n <;> simp [spoken, *]
theorem spoken_honest (h a n) : Account.Honest (both θ) h (spoken θ h a n) := by
  induction n with
  | zero => exact fun _ hn => absurd hn (by simp [spoken])
  | succ n ih => exact ih.snoc _
end Fetch
open Fetch
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

/-- **The premises on grids are met at the sizes of Yedoma.** The settings meet the premises, a call costs `14/1021²⁶`, and 26 independent elements exist. Along any elements, the
statement on Fetch and Shift is valid and of degree two. It holds on each hand on which Shift is true of the values of Fetch, an honest holder among 25 proves it with no foul, and, if the
first element is not zero, it is false on the zero hand with one input off by one. -/
theorem fetchMet : checks.Ok ∧ Own checks ∧ accounts.Fine ∧ checks.perCall = 14 / 1021 ^ 26 ∧
    (∃ θ : ℕ → P, LinearIndependent (ZMod 1021) fun c : Fin 26 => θ c) ∧ ∀ θ : ℕ → P,
      (both θ ()).right.length = 688 ∧ Valid (both θ) ∧ Straight (both θ) ∧
      (∀ h : checks.Hand, (∀ o < 26, ∑ r ∈ range 24, (h ()).1.2 (3200 + (r * 26 + o)) * dot r o (h ()).1 + (h ()).1.2 (3824 + o) = 0) →
        Sound (both θ) h (part (both θ) [] h)) ∧
      (∀ j ∉ eight, ∀ st, ¬ (Log.start (G := accounts)).Fouls (.prove j st (both θ) (hands j))) ∧
      (θ 0 ≠ 0 → ¬ Sound (both θ) 0 fun _ => update 0 0 1) := by
  refine ⟨ok, own, fine, perCall, free, fun θ => ⟨by simp [both, entries_fetch, entries_shift], both_valid θ, both_straight θ, both_sound θ,
    fun j hj st => ?_, fun ne k => ne ?_⟩⟩
  · simp only [Log.Fouls, not_or, not_not]
    refine ⟨hj, rfl, both_valid θ, both_straight θ, (both_depth θ).le, hands_sound θ j, fun _ =>
      ⟨by simp [shape, Sheet.shape, both, values], fit j, fun i hi => ?_⟩⟩
    rw [first_part θ _ hi]
    have x (i : ℕ) : (hands j j ()).1.2 i ∈ (algebraMap (ZMod 1021) P).range := by
      simp only [hands]
      split_ifs
      exacts [pow_mem (natCast_mem _ _) _, neg_mem (mul_mem (ofNat_mem _ _) (pow_mem (natCast_mem _ _) _))]
    exact sub_mem (sum_mem fun _ _ => mul_mem (x _) (x _)) (zero_mem _)
  · have := k () (fetch.line θ 0 0 0) (List.mem_append_left _ (List.mem_map.2 ⟨0, by simp [fetch], rfl⟩))
    have n : (shape (both θ) ()).inner.length = 624 := by simp [shape, Sheet.shape, both, values]
    have d (c) : dot 0 c 0 = 0 := sum_eq_zero fun _ _ => zero_mul _
    rw [fetch_line, sum_eq_single_of_mem 0 (by simp) fun c hc ne => by
      simp only [Claim.wires, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, d, zero_mul, zero_add, update_of_ne ne, ite_self, sub_zero, mul_zero]] at this
    simpa only [Claim.wires, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, d, zero_mul, zero_add, update_self, n, Nat.ofNat_pos, if_true, zero_sub,
      mul_neg, mul_one, neg_eq_zero] using this

/-- **An account on Fetch and Shift among 25.** On all coins the message of an honest `j` is whole. On all veils the values of the 17 honest holders fit a polynomial of degree 8,
whatever the others send, and it is zero at `p_j`. With this message in the log, an honest holder answers on its `Δ` with no foul. -/
theorem fetchPlayed (θ : ℕ → P) (j : Fin 25) (a : ℕ → checks.Coins) :
    let t := spoken θ (hands j j) a 6
    t.length = depth (shape (both θ)) + 2 ∧ 2 * 8 + 1 ≤ #eightᶜ ∧
    (∀ (p : SeedEngine.Sets (Fin 25) 8 → P) (z : Fin 25 → P), (∀ l ∉ eight, z l = delta (both θ) t () (hands j l ()) + veil (pts P) 0 j p l) →
      ∃ g : Polynomial P, g.natDegree ≤ 8 ∧ (∀ l ∈ eightᶜ, g.eval ((pts P).x l) = z l) ∧ g.eval ((pts P).x j) = 0) ∧
    (j ∉ eight → ∀ l ∉ eight, ∀ st sm, ¬ ({ Log.start (G := accounts) with proved := fun _ _ => some (both θ, hands j, some t) } : Log accounts).Fouls
      (.answer j sm l fun w l c => delta (both θ) t c (Accounting.masked (G := accounts) w j st (shape (both θ)) l (hands j l) c))) := by
  intro t
  have hl : t.length = depth (shape (both θ)) + 2 := by rw [spoken_length, both_depth]
  have c8 : #eight = 8 := by decide
  have hT : 2 * 8 + 1 ≤ #eightᶜ := by simp [card_compl, c8]
  refine ⟨hl, hT, fun p z hz => ?_, fun hj l hl st sm => ?_⟩
  · obtain ⟨g, h1, h2⟩ := (Proof.trueAnswers _ 8 checks () (pts P) 0 Set.univ (delta (both θ) t ()) (hands j · ()) j p
      (deltaAffine _ _ t () ok (both_straight θ)) (fit j)).1
    have fits : ∀ l ∈ eightᶜ, g.eval ((pts P).x l) = z l := fun l k => (h2 l trivial).trans (hz l (mem_compl.1 k)).symm
    exact ⟨g, h1, fits, (RobustTools.gridVerdict _ 8 _ (both θ) t () (pts P) _ eight eightᶜ (hands j) j p z g ok (both_valid θ) (both_straight θ) hl (fit j)
      c8.le hz hT h1 fits).1 (spoken_honest θ _ _ _) (hands_sound θ j)⟩
  · simp only [Log.Fouls, not_or, if_neg hj, not_not]
    exact ⟨hl, (fun ⟨_, e, _⟩ => nomatch e), st, _, _, _, rfl, 0, fun _ => ⟨0, Polynomial.natDegree_zero.le.trans (Nat.zero_le _), Polynomial.eval_zero,
      fun _ _ => Polynomial.eval_zero⟩, fun _ _ _ => by rw [Pi.zero_apply, Pi.zero_apply, add_zero]⟩

/-- **Control: the plain form does not take a grid.** Fetch alone folds 64 products with the block counts 4, 4 and 5. Its 24 rows, with the columns joined, list 1,536, and these counts
are not valid for the plain statement. -/
theorem fetchNotPlain (θ : ℕ → P) : Valid (alone θ) ∧ (alone θ ()).right.length = 64 ∧ (shape (alone θ) ()).products.length = 1536 ∧
    ¬ Checks.Valid (shape (alone θ)) := by
  have n : (shape (alone θ) ()).products.length = 1536 := by rw [shape, listed]; simp [alone, lines_fetch, entries_fetch]
  refine ⟨alone_valid θ, entries_fetch θ, n, fun v => ?_⟩
  have := ((if_neg (alone_folds θ)).mp (v ()).2).2
  rw [n] at this
  simp [shape, Sheet.shape, alone] at this

/-- Two rows whose pairs differ in the second place alone. -/
abbrev oneWeight : Checks where
  Rg := Unit
  K _ := Fetch.P
  η _ := Fetch.P × Fetch.P
  A _ := Unit
  B _ := Fin 2
  forms _ := ⊤
  node _ := Nat.cast
  pair _ p := ((), if p = 0 then 0 else 1)
  cap := 2

/-- The rows read one point each. -/
def twoRows : Statement oneWeight := fun _ => ⟨[], 0, [], [⟨0, (·.1.1)⟩, ⟨0, (·.1.2)⟩], []⟩
/-- The points 1 and -1. -/
def opposite : oneWeight.Hand := fun _ => ((1, -1), 0)
theorem twoRows_valid : Valid twoRows := fun _ => ⟨le_rfl, by rw [if_pos ((Form.plain_iff _).2 (.inr rfl))]; rfl⟩
theorem twoRows_free (a : oneWeight.Coins) : ¬ Caught twoRows ([] ++ [(0, a)]) opposite := fun k => (k.resolve_left (by simp)) ()
  (fun z => one_ne_zero (α := P) ((zero_add _).symm.trans (z ⟨0, (·.1.1)⟩ List.mem_cons_self))) (by
  have b : (shape twoRows ()).blocks.length = 0 := by simp [shape, Sheet.shape, twoRows]
  refine (Form.gap_early _ (by simp)).trans ?_
  simp only [b, Nat.min_zero]
  refine (Form.first_error _).trans ?_
  simp [twoRows, Row.eval, Claim.wires, Grids.weight, opposite])

/-- **Control: one weight for two rows.** On the points 1 and -1 both rows are false, and the first call frees the account on all coins. So the bound for a call needs `Own`. -/
theorem oneWeightFails : oneWeight.Ok ∧ Valid twoRows ∧ Caught twoRows [] opposite ∧
    oneWeight.perCall < mean (unif oneWeight.Coins) fun a => ind (¬ Caught twoRows ([] ++ [(0, a)]) opposite) := by
  refine ⟨fun _ => ⟨trivial, fun m hm m' hm' ne => apart (by omega) (by omega) ne, fun p hp q hq e => ?_⟩, twoRows_valid, .inl rfl, ?_⟩
  · have hp : p < 2 := hp
    have hq : q < 2 := hq
    interval_cases p <;> interval_cases q <;> simp_all
  · refine lt_of_lt_of_eq ?_ ((mean_congr _ fun a _ => ind_pos (twoRows_free a)).trans (mean_const _ _)).symm
    simp only [Checks.perCall, Fintype.sum_unique, many]
    exact ENNReal.div_lt_of_lt_mul (by rw [one_mul]; exact_mod_cast (by norm_num : 14 < 1021 ^ 26))

end RobustTools.Witness
