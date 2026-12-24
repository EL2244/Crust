import Graupel.Adaptive.Keygen.Proof.NetBack.Readings.Along
import Graupel.Adaptive.Keygen.Proof.NetBack.Readings.Counts
import Graupel.Keygen.Program.Proof.Gives
import Graupel.Keygen.Program.Proof.Fits
import Graupel.Adaptive.Keygen.Proof.Step
import Moulin.Proof.Engine.FactsCell
/-! # Reading the rows: the sum that a party reads, and the rows that the translator names -/
noncomputable section
namespace Moulin.Engine.Reading
open Classical Finset Function _root_.Common
open Graupel.Keygen.Program (rules layout held unlisted listed form names named heldHom unlisted_map on_sub held_sum)
open Graupel.Adaptive.Keygen.NetBack (otherKey otherPhase Short Kernel Modest)
open Graupel.Adaptive.Keygen.Net (Base task Seat Far Known drawsDown string field only)
variable {N : ℕ}
local notation "total" => Graupel.Adaptive.Keygen.NetBack.total

/-! ## The reading of one party -/
/-- The scene at the start of a run. -/
abbrev start (s : Crs (Base N)) : Scene (Base N) := scene (rules N N ∅ 0 0) s (task _)
/-- The rows of all outputs on the values v. -/
def rowsOn (out : Results) (v : Var → Fp) : Graupel.Keygen.Whole.Held := held (unlisted (out.held.map fun f => f.on v + f.2))
variable (s : Crs (Base N)) (π : Trapdoor (Base N)) (V : Field (Base N) → O)
def phases (j : Seat N) (x : FirstDraws (Base N)) : Slot (Base N) → O | .ph i => otherPhase s π V j x i | _ => 0
variable {s π V} (w : Graupel.Adaptive.Keygen.Net.World N) (f : Seat N → List (Option (FirstDraws (Base N)))) (d : Graupel.Adaptive.Keygen.Net.Digest N)
/-- Party j has a run on the digest d with the first draws x, and it keeps k with the output out. -/
def Has (j : Seat N) (x : FirstDraws (Base N)) (k : Kept (Base N)) (out : Results) : Prop :=
  let i := (w.runs j).findIdx (·.dg = d)
  ∃ a, (w.runs j)[i]? = some a ∧ a.kept = some k ∧ (f j)[i]? = some (some x) ∧ k.out = some out
/-- The sums of the first round. -/
abbrev sums : Field (Base N) → O := d.getLast?.elim 0 (·.body.ring)
variable {w f d} {who : Seat N → Prop} {C : Finset Graupel.Party}
theorem total_some {y} (e : total s π who w f C d = some y) : ∃ j x k out, Has w f d j x k out ∧ who j ∧ j.party ∉ C ∧
    Short s π (sums d) j x ∧ y = rowsOn out ((start s).values k.σ (phases s π (sums d) j x)) := by
  obtain ⟨j, -, e⟩ := List.exists_of_findSome?_eq_some e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨a, run, k, kept, _, first, x, rfl, out, o, _, g, rfl⟩ := e
  unfold guard at g
  split at g
  · rename_i c; exact ⟨j, x, k, out, ⟨a, run, kept, first, o⟩, c.1, c.2.1, c.2.2, rfl⟩
  · cases g
theorem total_isSome {j x k out} (e : Has w f d j x k out) (m : who j) (safe : j.party ∉ C) (short : Short s π (sums d) j x) :
    (total s π who w f C d).isSome := by
  obtain ⟨a, run, kept, first, o⟩ := e
  refine List.findSome?_isSome_iff.2 ⟨j, List.mem_finRange j, ?_⟩
  simp only [Option.bind_eq_bind, run, kept, first, o, Option.bind_some, guard, if_pos (And.intro m (And.intro safe short))]
  rfl
theorem Has.unique {j x k out x' k' out'} (e : Has w f d j x k out) (e' : Has w f d j x' k' out') : x = x' ∧ k = k' ∧ out = out' := by
  obtain ⟨a, run, kept, first, o⟩ := e
  obtain ⟨a', run', kept', first', o'⟩ := e'
  cases run.symm.trans run'; cases kept.symm.trans kept'; cases first.symm.trans first'; cases o.symm.trans o'
  exact ⟨rfl, rfl, rfl⟩
/-- The sum as h reads it. -/
theorem total_own {h x k out} (e : Has w f d h x k out) (safe : h.party ∉ C) (short : Short s π (sums d) h x) :
    total s π (· = h) w f C d = some (rowsOn out ((start s).values k.σ (phases s π (sums d) h x))) := by
  obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 (total_isSome (who := (· = h)) e rfl safe short)
  obtain ⟨_, _, _, _, e', rfl, -, -, rfl⟩ := total_some q
  obtain ⟨rfl, rfl, rfl⟩ := e.unique e'
  exact q

/-! ## Readings agree -/
theorem pair_lt {G : Setup} (s : Crs G) (t : Task G) (n : ℕ) (p) : let D := scene ⟨n, layout⟩ s t
    (D.pair p).1.val < 95 ∧ (D.pair p).2.val < 95 := by
  intro D
  by_cases l : p.val < D.L.pairs.length
  · have := ((Graupel.Keygen.Program.fits G t).pairs.2.2 _ (List.getElem_mem l))
    rw [Scene.pair, List.getD_eq_getElem _ _ l]
    exact ⟨lt_of_le_of_lt this.1 this.2, this.2⟩
  · rw [Scene.pair, List.getD_eq_default _ _ (not_lt.1 l)]; exact ⟨by decide, by decide⟩
section
variable {G : Setup} (D : Scene G) (σ : Var → Fp) (v : Slot G → O)
def fresh (x : Spot) : Fp := σ (.inl x) + cell (v (.ph x.1)) x.2
theorem values_eq : D.values σ v = Sum.elim (fresh σ v) fun x => fresh σ v ((D.pair x.1).1, x.2) * fresh σ v ((D.pair x.1).2, x.2) := rfl
theorem values_inl (y) : D.values σ v (.inl y) = σ (.inl y) + cell (v (.ph y.1)) y.2 := by rw [values_eq, Sum.elim_inl, fresh]
theorem values_inr (y) :
    D.values σ v (.inr y) = D.values σ v (.inl ((D.pair y.1).1, y.2)) * D.values σ v (.inl ((D.pair y.1).2, y.2)) := by
  rw [values_eq, Sum.elim_inr, Sum.elim_inl, Sum.elim_inl]
end
theorem form_off (f) {y : Spot} (l : ¬ y.1.val < 95) : (form f).1 (.inl y) = 0 := if_neg l
theorem on_congr {f : Form} {v v' : Var → Fp} (e : ∀ y, f.1 y * v y = f.1 y * v' y) : f.on v = f.on v' := by simp only [Form.on, e]
attribute [local irreducible] cell listed unlisted held Form.on in
/-- The rows read the values of the first 95 ciphertexts alone. -/
theorem rows_congr {G G' : Setup} {s : Crs G} {s' : Crs G'} {t t' n n' σ σ' v v'} {out : Results} (forms : ∃ g, out.held = listed (form ∘ g))
    (pair : (scene ⟨n, layout⟩ s t).pair = (scene ⟨n', layout⟩ s' t').pair)
    (e : ∀ y : Spot, y.1.val < 95 → σ (.inl y) + cell (v (.ph y.1)) y.2 = σ' (.inl y) + cell (v' (.ph y.1)) y.2) :
    rowsOn out ((scene ⟨n, layout⟩ s t).values σ v) = rowsOn out ((scene ⟨n', layout⟩ s' t').values σ' v') := by
  obtain ⟨g, q⟩ := forms
  rw [rowsOn, rowsOn, q, unlisted_map, unlisted_map]
  refine congrArg held (funext fun o => ?_)
  refine congrArg₂ (· + ·) (on_congr fun y => ?_) rfl
  rcases y with y | y
  · by_cases l : y.1.val < 95
    · rw [values_inl, values_inl, e y l]
    · rw [comp_apply, form_off _ l, zero_mul, zero_mul]
  · have := pair_lt s t n y.1
    rw [values_inr, values_inr, ← pair, values_inl, values_inl, values_inl, values_inl, e (_, y.2) this.1, e (_, y.2) this.2]
/-- Two short readings of one session give one sum. -/
theorem rows_agree (ker : Kernel s) {j j' x x' l} {k k' : Kept (Base N)} {out out'} (keep : Keepsake (start s) x l k) (keep' : Keepsake (start s) x' l k')
    (o : k.out = some out) (o' : k'.out = some out') (short : Short s π V j x) (short' : Short s π V j' x') :
    rowsOn out ((start s).values k.σ (phases s π V j x)) = rowsOn out' ((start s).values k'.σ (phases s π V j' x')) := by
  obtain rfl : out = out' := Option.some.inj (o.symm.trans (keep.2.trans (keep'.2.symm.trans o')))
  refine rows_congr (out_forms _ l (keep.2.symm.trans o)) rfl fun y lt => ?_
  rw [keep.1, keep'.1, ← cell_add, ← cell_add, add_comm, add_comm ((start s).phase x' _)]
  have := agrees N s π V j j' x x' ker short short' y.1 (mem_filter.2 ⟨mem_univ _, lt⟩)
  simp only [phases]
  rw [this]

/-! ## The reading of the simulator -/
variable (hN : N ≤ 128) {h : Seat N} (s : Crs (Far N h)) (π : Trapdoor (Far N h)) (V : Field (Far N h) → O) (x : FirstDraws (Far N h)) (n : ℕ)
abbrev far : Scene (Far N h) := scene (rules N N (Graupel.Adaptive.Keygen.Net.rivals N h) 0 n) s (task _)
include hN in
attribute [local irreducible] rounded cen nth in
theorem key_eq {m : Seat N → Field (Far N h) → O} (own : m h = (far s n).first x 0) (u) :
    otherKey (string s) π (V ∘ field) h (drawsDown x) = (readKeys π univ h V m u).1 := by
  have rest : (univ : Finset (Fin N)) ∩ (Far N h).C = univ.filter (· ≠ h) := by
    ext i
    have := congrArg (i ∈ ·) (only hN (h := h))
    simp only [mem_sdiff, mem_univ, true_and, mem_singleton, eq_iff_iff] at this
    simp only [mem_inter, mem_univ, true_and, mem_filter, ne_eq, ← this, not_not]
  simp only [readKeys, only hN, rest, sum_singleton, erase_singleton, sum_empty, add_zero, own]
  rfl
theorem size_of_len {ι : Type} [Fintype ι] {v : ι → O} {B : ℝ} {b : ℕ} (e : (len2 v : ℝ) ≤ B ^ 2) (B0 : 0 ≤ B) (le : B ≤ b) (i) :
    size (v i) ≤ b := by
  have one : ((size (v i) : ℤ) ^ 2 : ℤ) ≤ len2 v := (size_sq_le _).trans (len2_eq v ▸ single_le_sum (fun j _ => lenSq_nonneg (v j)) (mem_univ i))
  have : (size (v i) : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := le_trans (by exact_mod_cast one) (e.trans (pow_le_pow_left₀ B0 le 2))
  exact_mod_cast (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 this
variable {s π V x n} {k : O × O} (key : otherKey (string s) π (V ∘ field) h (drawsDown x) = k.1)
include key
attribute [local irreducible] cen otherKey in
theorem phase_eq (i) : otherPhase (string s) π (V ∘ field) h (drawsDown x) i = (far s n).rest V ((far s n).first x 0) k (.ph i) := by
  rw [otherPhase, key]; rfl
/-- A good reading is short, if the first draws are. -/
theorem short_of (good : (far s n).Good ((far s n).rest V ((far s n).first x 0) k)) (small : Modest x) :
    Short (string s) π (V ∘ field) h (drawsDown x) := by
  refine ⟨(size_add_le ..).trans ?_, fun i m => (size_add_le ..).trans ?_⟩
  · have := size_of_len (b := 2 ^ 27) (good 1) (by change 0 ≤ 128 * √(5 * 2 ^ 39 / 25 : ℝ) + 1120; positivity) (by
      have : √(5 * 2 ^ 39 / 25 : ℝ) ≤ 2 ^ 19 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
      change 128 * √(5 * 2 ^ 39 / 25 : ℝ) + 1120 ≤ _
      push_cast; linarith) ⟨.sk, rfl⟩
    rw [key]
    exact add_le_add this small.1
  · have := size_of_len (b := 3 * 2 ^ 69) (good 0) (by change 0 ≤ 128 * √(17 * 2 ^ 127 / 25 : ℝ) + 2 ^ (59.05 : ℝ); positivity) (by
      have : √(17 * 2 ^ 127 / 25 : ℝ) ≤ 1.2 * 2 ^ 63 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
      have : (2 : ℝ) ^ (59.05 : ℝ) ≤ 2 ^ 60 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_natCast 2 60)
      change 128 * √(17 * 2 ^ 127 / 25 : ℝ) + 2 ^ (59.05 : ℝ) ≤ _
      push_cast; linarith) ⟨.ph i, rfl, m⟩
    have own := size_sub_le (x.nz i) (cen π0 (pos Q (s.a i * x.w .sk + x.nz i)))
    have cut := size_cen (N := π0) (by norm_num) (pos Q (s.a i * x.w .sk + x.nz i))
    have noise := small.2 i
    rw [phase_eq (n := n) key]
    change size _ + size (x.nz i - cen π0 (pos Q (s.a i * x.w .sk + x.nz i))) ≤ _
    have top : π0 ≤ 2 ^ 51 := by norm_num
    dsimp only at this
    omega
attribute [local irreducible] cell in
/-- The values of the simulator are those of the reading in Base N. -/
theorem values_far (σ) : (far s n).values σ ((far s n).rest V ((far s n).first x 0) k) =
    (start (string s)).values σ (phases (string s) π (V ∘ field) h (drawsDown x)) := by
  have e (i) : (far s n).rest V ((far s n).first x 0) k (.ph i) = phases (string s) π (V ∘ field) h (drawsDown x) (.ph i) :=
    (phase_eq key i).symm
  simp only [Scene.values, e]
  rfl
omit key
theorem unlisted_at (l : List Form) (g : Form → Fp) (o) : unlisted (l.map g) o = (l[(Fintype.equivFin _ o).val]?).elim 0 g := by
  rw [unlisted, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[(Fintype.equivFin _ o).val]? <;> rfl
theorem names_zero (a : Account (Far N h)) (out : Results) {i : Graupel.Party} (l : i.val < N) (ne : i ≠ h.party) :
    names a out (.some i) = 0 := by
  have m : (⟨i.val, l⟩ : Seat N) ∈ (Far N h).C := (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, by simpa [Nat.mod_eq_of_lt i.2] using l,
    fun e => ne (Fin.ext ((Nat.mod_eq_of_lt i.2).symm.trans (congrArg Fin.val e)))⟩⟩)
  simp only [names, nth, l, dif_pos, m, if_true]
include hN in
theorem least (y : Fp) : ∑ c ∈ (Far N h).C, (if ∀ i ∈ (univ : Finset (Seat N)), c ≤ i then y else 0) +
    (if ∀ i ∈ (univ : Finset (Seat N)), h ≤ i then y else 0) = y := by
  have : Nonempty (Seat N) := ⟨h⟩
  rw [← sum_singleton (fun c : Seat N => if ∀ i ∈ (univ : Finset (Seat N)), c ≤ i then y else 0) h, ← only hN, add_comm,
    sum_sdiff (subset_univ _), sum_eq_single (univ.min' univ_nonempty) (fun c _ ne => if_neg fun l => ne
      (le_antisymm (l _ (mem_univ _)) (min'_le _ _ (mem_univ _)))) (by simp), if_pos fun i m => min'_le _ _ m]
theorem held_add (y z) : held y + held z = held (y + z) := (heldHom.map_add y z).symm
include hN in
attribute [local irreducible] held unlisted Form.on in
theorem names_add {a : Account (Far N h)} {v σ} (out : Results) (old : a.t.old = univ) (none : a.σ none = v - σ)
    (some : ∀ j, a.σ (some j) = 0) : names a out .none + held (unlisted (out.held.map ((start (string s)).share h σ))) = rowsOn out v := by
  simp -implicitDefEqProofs only [names, rowsOn, named]
  rw [← held_sum, held_add, held_add]
  refine congrArg held (funext fun o => ?_)
  simp -implicitDefEqProofs only [Pi.add_apply, Finset.sum_apply, unlisted_at]
  generalize out.held[(Fintype.equivFin _ o).val]? = z
  rcases z with _ | f
  · simp -implicitDefEqProofs only [Option.elim_none, sum_const_zero, add_zero]
  have := least hN (h := h) f.2
  have on0 : f.on 0 = 0 := by simpa only [sub_self] using on_sub f 0 0
  simp -implicitDefEqProofs only [Option.elim_some, none, some, old, on_sub, on0, Scene.share, Option.mem_def, reduceCtorEq, false_and,
    exists_false, if_false, Option.some.injEq, exists_eq_left', zero_add, add_zero, show (start (string s)).t.old = univ from rfl]
  rw [add_add_add_comm, sub_add_cancel, this]
include hN in
attribute [local irreducible] held unlisted names rowsOn in
/-- **The named rows.** The ideal engine hands h its real row plus the move from the sum that was read to w. -/
theorem handed_eq {a : Account (Far N h)} {v σ} (out : Results) (old : a.t.old = univ) (none : a.σ none = v - σ)
    (some : ∀ j, a.σ (some j) = 0) (w) :
    Graupel.Keygen.Whole.handed N (Graupel.Adaptive.Keygen.others N h.party) (names a out) w h.party =
      held (unlisted (out.held.map ((start (string s)).share h σ))) + (w - rowsOn out v) := by
  rw [Graupel.Keygen.Whole.handed, if_pos (Graupel.Adaptive.Keygen.One.lead_others
    ((Graupel.Adaptive.Keygen.Net.party_val hN h).trans_lt h.2)).symm, sum_eq_zero fun i m => names_zero a out (mem_filter.1 m).2.1
      (mem_filter.1 m).2.2, ← names_add hN (s := s) out old none some, sub_zero, add_sub_left_comm, add_comm (names a out .none),
    ← sub_sub, sub_self, zero_sub, sub_eq_add_neg]
include hN in
/-- **The join.** A sound run of h with modest first draws has a short reading, and the named rows fit it. -/
theorem joins (π : Trapdoor (Far N h)) (W : World (Far N h)) (b : Run (Far N h)) (k) (out : Results) (party : b.party = h)
    (job : b.dg.1 = task _) (first : b.first = (far s n).first b.x 0)
    (rest : ∀ y ∈ b.rest, y = readKeys π univ h b.sums (fun _ => b.first) fun _ => 0)
    (sound : (scene (rules N N (Graupel.Adaptive.Keygen.Net.rivals N h) 0 n) s b.dg.1).Sound b.sums b.first b.rest k)
    (modest : Modest b.x) (run : W.run b.dg h = some b) (kept : b.kept = some k) :
    let V := b.sums ∘ field; let x := drawsDown b.x; let D := start (string s)
    Short (string s) π V h x ∧ ∀ w, Graupel.Keygen.Whole.handed N (Graupel.Adaptive.Keygen.others N h.party)
      (names (W.past (rules N N (Graupel.Adaptive.Keygen.Net.rivals N h) 0 n) s b k) out) w h.party =
      held (unlisted (out.held.map (D.share h k.σ))) + (w - rowsOn out (D.values k.σ (phases (string s) π V h x))) := by
  obtain ⟨y, m, good, -⟩ := sound
  have key : otherKey (string s) π (b.sums ∘ field) h (drawsDown b.x) = y.1 := by
    rw [rest y m]; exact key_eq hN s π b.sums b.x n first _
  rw [job, first] at good
  refine ⟨short_of key good modest, fun w => handed_eq hN out (congrArg Task.old job) ?_ (fun j => ?_) w⟩
  · have e : b.parts (rules N N (Graupel.Adaptive.Keygen.Net.rivals N h) 0 n) s = (far s n).rest b.sums ((far s n).first b.x 0) y := by
      rw [Run.parts, job, first, show b.rest = some y from m]; rfl
    have old : b.dg.1.old \ (Far N h).C = {h} := by rw [job]; exact only hN
    simp only [World.past, old, mem_singleton, sum_ite_eq', mem_univ, if_true, e]
    rw [run, job, values_far key]
    simp only [Option.bind_some, kept, Option.elim_some]
  · have old : b.dg.1.old \ (Far N h).C = {h} := by rw [job]; exact only hN
    simp only [World.past, old, mem_singleton, party]
    split_ifs <;> rfl
end Moulin.Engine.Reading
