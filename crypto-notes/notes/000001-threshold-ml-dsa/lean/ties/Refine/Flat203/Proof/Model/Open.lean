import Refine.Flat203.Proof.Model.Boundaries
import Refine.Flat203.Proof.Three
/-! # The opening of the model against the opening in the order of the code -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner (point)
open Aggregate.Iop.Inner.Open (Level Code ringClaim ringWeight)
open Aggregate.Iop.Fields (K E4 cm)
open Aggregate.Flat (cat)
open Aggregate.Circuit.Rounds.Prot (ret check)
open Aggregate.Registered (through)

theorem codes_zero (c : Code) (vs : List Level) : (codes c vs)[0]? = some c := by cases vs <;> rfl
theorem replicate_mid (a b : ℕ) (l : List ℕ) :
    List.replicate (a + 1 + b) 0 ++ l = List.replicate a 0 ++ 0 :: (List.replicate b 0 ++ l) := by
  rw [Nat.add_assoc, List.replicate_add, Nat.add_comm 1, List.replicate_succ, List.append_assoc, List.cons_append]

section
variable {E : Type} [Field E]
theorem ext_eqv [CharP E 2] (n : ℕ) (q r : ℕ → E) : Inner.Open.ext n (eqv n q) r = eqPt n q r := by
  have low : ∀ {k j} (p : ℕ → E), j < 2 ^ k → eqv (k + 1) p j = eqv k p j * (1 + p k) := fun p h => by
    rw [eqv, prod_range_succ, Nat.testBit_lt_two_pow h]; rfl
  have high : ∀ {k j} (p : ℕ → E), j < 2 ^ k → eqv (k + 1) p (2 ^ k + j) = eqv k p j * p k := fun p h => by
    rw [eqv, prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
    exact congrArg (· * _) (prod_congr rfl fun b hb => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hb)])
  induction n with
  | zero => simp [Inner.Open.ext, eqv, eqPt]
  | succ n ih =>
    rw [Inner.Open.ext, eqPt] at ih ⊢
    rw [prod_range_succ, ← ih, pow_succ, mul_two, sum_range_add, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.1 hj
    rw [low r h, low q h, high r h, high q h]
    linear_combination (eqv n r j * eqv n q j * r n * q n) * (CharTwo.two_eq_zero : (2 : E) = 0)
theorem eqPt_agree {n : ℕ} {a a' r r' : ℕ → E} (h : ∀ b < n, a b = a' b) (h' : ∀ b < n, r b = r' b) : eqPt n a r = eqPt n a' r' :=
  prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb), h' b (mem_range.1 hb)]
theorem ringWeight_agree {n : ℕ} (ch : E × E) {a a' r r' : ℕ → E} (h : ∀ b < n, a b = a' b) (h' : ∀ b < n, r b = r' b) :
    ringWeight n ch a r = ringWeight n ch a' r' :=
  sum_congr rfl fun _ _ => congrArg _ (eqPt_agree (fun b hb => by rw [h b hb]) h')
theorem sum_point {n : ℕ} (u : ℕ → E) (v : Fin n → E) : ∑ b ∈ range n, u b * point v b = ∑ b : Fin n, u b * v b := by
  simp only [Finset.sum_range, point, Fin.is_lt, dif_pos]
theorem point_fin {n : ℕ} (v : Fin n → E) : (fun z : Fin n => point v z) = v := funext fun z => by simp [point]
end

section
variable [F : Frame] {g : Cell Srt → Val} {E B : Type} [Field E] [Algebra K E] [Fintype E] (c : Coder E) {p : Plan}
  {roots : ℕ → Dig} {f : ℕ → F.Row → ℕ → E} {rt : Decode Unit} (k : Soft St B)
/-- The weight of a group on the rows, once its columns are bound. -/
theorem group_weight (y : Layout) (ch : E × E) (h : E) (rho x r pt : ℕ → E) {n : ℕ} (hn : y.rows ≤ n) :
    ringWeight (y.rows + y.columns) ch rho (Inner.Open.mix y.rows r (patch y.rows y.columns x 0)) =
      Group.weight ⟨rho, x, ch, h⟩ y (Inner.Open.mix n r pt) :=
  ringWeight_agree ch (fun _ _ => rfl) fun b hb => by
    simp only [Inner.Open.mix, patch, cat]; split_ifs <;> first | rfl | omega
/-- The ring switch on the slices, the column rounds and the boundaries of one table. -/
theorem walk_tail (hrt : rt.w = F.hw) (y : Layout) {cd : Code} (hn : cd.n = y.rows) {vs : List Level} {gs : List ℕ}
    (hl : gs.length = vs.length + 1) (hg : ∀ b ∈ gs, b ≠ 0) (slots : ℕ) (rho : ℕ → E) (s : Fin 64 → E)
    (fold : (ℕ → E) → (ℕ → E) → E) (hp : Planned c f p 0 0 y.rows vs)
    (hs : ∀ G : Group E, Serves (g := g) c f p roots 0 (G.commit y 1 (roots 0) slots cd.rate cd.queries)
      (fold (drop y.rows (patch y.rows y.columns G.column 0)))) :
    walkOn g p (fun _ _ => k) (through f (.after (draw (E × E) ret) fun ch =>
      .after (Aggregate.Flat3.bind y.rows y.columns (ringClaim Fields.β ch s) 0) fun o => boundaries cm 0 gs vs
        ⟨o.1, fun r => ringWeight (y.rows + y.columns) ch rho (Inner.Open.mix y.rows r o.2), fold (drop y.rows o.2), cd⟩))
      (.draw (c.el.pair c.el) :: (bindSteps c.el y.columns ++ boundarySteps c.el c.lst rt vs cd))
      (0 :: (List.replicate y.columns 0 ++ boundaryGrinds gs vs y.rows)) roots =
    (c.tape g).drawE >>= fun a => (c.tape g).drawE >>= fun b =>
      bindAt (c.tape g) 0 y.columns (ringClaim Fields.β (a, b) s, 0) >>= fun o =>
      let G : Group E := ⟨rho, o.2, (a, b), o.1⟩
      levels (c.tape g) 0 vs gs (⟨G.claim, y.rows, 0, [], []⟩, G.commit y 1 (roots 0) slots cd.rate cd.queries) >>= fun x =>
      last (c.tape g) (gs.getD vs.length 0) x >>= fun e =>
      Soft.need (Closes g (c.tape g) e.1 y.rows (fun _ => 1) (G.weight y e.1.point) e.2) >>= fun _ => k := by
  rw [through_after, walk_draw, via_pair (source_bare g), c.draw_eq]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun a => bind_congr fun b => ?_
  rw [through_after, walk_bind]
  refine bind_congr fun o => (need_true _).symm.trans ?_
  have := walk_boundaries (total := y.rows) (factor := fun _ _ => 1) (switched := Group.weight ⟨rho, o.2, (a, b), o.1⟩ y)
    c k hrt vs gs 0 0 roots ⟨o.1, y.rows, 0, [], []⟩ _
    ⟨o.1, fun r => ringWeight (y.rows + y.columns) (a, b) rho (Inner.Open.mix y.rows r (patch y.rows y.columns o.2 0)), _, cd⟩
    True hl hg (hs ⟨rho, o.2, (a, b), o.1⟩) hp
    ⟨rfl, hn, hn, rfl, rfl, le_rfl, fun r => by simp [Opened.weight, group_weight y (a, b) o.1 rho o.2 r 0 le_rfl],
      fun _ _ _ => rfl, fun _ => by simp⟩
  rw [hn] at this
  exact this
theorem drop_patch (low m : ℕ) (x : ℕ → E) : ∀ b < m, drop low (patch low m x 0) b = x b := fun b hb => by
  rw [drop, patch, if_pos (by omega), Nat.add_sub_cancel_left]
end

variable (g : Cell Srt → Val) {b : ℕ} {y : Sys} {B : Type} (k : Soft St B) (roots : ℕ → Dig) {s slots r₀ : ℕ}

/-- The coin that opens the code's listing is drawn in the model's run before. -/
theorem walk_whole (hm : (b, y) ∈ systems) (hs : slots = s + y.spare) (zo p : ℕ → E4) (v : E4) :
    ((tapeThree g).drawE >>= fun _ => walkOn g (plan y s r₀) (fun _ _ => k)
      (Aggregate.Flat3.opening y s ⟨drop y.lo zo, drop 13 p, cat y.lo zo p, v⟩) (openSteps y) (openGrinds y) roots) =
    opening g (tapeThree g) ⟨y.n, 13, y.lo, 0, 1⟩ slots y.rate y.queries y.levels y.pow (roots 0) 1
      (fun _ => ⟨zo, p, eqv 6 (drop 13 p), v⟩) >>= fun _ => k := by
  have hy : y.pow.length = y.levels.length + 1 ∧ (∀ b ∈ y.pow, b ≠ 0) ∧
      Planned coderFour (fun _ r => r) (plan y s r₀) 0 0 (y.lo + 13) y.levels := by
    simp only [systems, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> refine ⟨rfl, by decide, ?_⟩ <;>
      repeat first | exact trivial | refine ⟨by decide, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
  have hc : (⟨y.n, 13, y.lo, 0, 1⟩ : Layout).columns = y.n - y.lo := by simp only [Layout.columns, Layout.rows]; omega
  simp only [opening, group, single, if_true, bind_assoc, pure_bind]
  refine bind_congr fun _ => ?_
  rw [← through_id (Aggregate.Flat3.opening ..), Aggregate.Flat3.opening, openingOf, openSteps, openingSteps, through,
    List.cons_append]
  refine (walk_send _ (coderFour.lst 64) ..).trans (coderFour.list_eq (g := g) 64 fun sl => ?_)
  rw [through_after, walk_check, ← through_after, sum_point, point_fin]
  refine bind_congr fun _ => ?_
  have := walk_tail (g := g) (roots := roots) (rt := WordReading.map (Decode.pi 6 Decode.word) fun _ => ()) coderFour k rfl
    ⟨y.n, 13, y.lo, 0, 1⟩ (cd := y.code) rfl hy.1 hy.2.1 slots (cat (y.lo + 13) (cat y.lo zo p) (drop y.lo zo)) sl
    (fun q row => ∑ col ∈ range (y.cols s), eqv (y.n - y.lo) q col * row col) hy.2.2 fun G =>
      ⟨rfl, by simp only [plan, codes_zero]; rfl, by simp [plan, Commit.width, Group.commit, Layout.listed, Sys.cols, hs], rfl, fun row _ => by
        simp only [Commit.fold, Group.commit, Layout.listed, Layout.column, hc, hs, Nat.one_mul, Nat.mod_one, Nat.div_one,
          pow_zero, Nat.mul_one, Nat.zero_add, if_pos (show 1 < 16 by decide)]
        exact sum_congr rfl fun j _ => by rw [eqv_agree (drop_patch _ _ G.column)]; rfl⟩
  rw [hc] at this ⊢
  exact this

theorem sum_listed {M : Type} [AddCommMonoid M] (n : ℕ) (u : ℕ → ℕ → M) :
    ∑ c ∈ range (8 * n) with c % 8 < 7, u c (c % 8 + 7 * (c / 8)) = ∑ c ∈ range (7 * n), u (c % 7 + c / 7 * 2 ^ 3) c := by
  refine sum_nbij' (fun c => c % 8 + 7 * (c / 8)) (fun c => c % 7 + c / 7 * 2 ^ 3) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_range] <;> intro c hc
  · omega
  · omega
  · omega
  · omega
  · congr 1; omega

@[inherit_doc walk_whole]
theorem walk_half (hm : (b, y) ∈ Aggregate.Half.systems) (hs : slots = s + y.spare) (c : ℕ → Claim E4) :
    ((tapeThree g).drawE >>= fun u => walkOn g (Aggregate.Half.plan y s r₀) (fun _ _ => k)
      (Aggregate.Half.opening y s (fun t => Aggregate.Half.claim y (c t).slot (c t).word (c t).bits (c t).value, u))
      (Aggregate.Half.openSteps y) (Aggregate.Half.openGrinds y) roots) =
    opening g (tapeThree g) ⟨y.n, 10, y.lo, 3, 7⟩ slots y.rate y.queries y.levels y.pow (roots 0) 2 c >>= fun _ => k := by
  have hy : y.lo ≤ y.n ∧ y.pow.length = y.levels.length + 1 ∧ (∀ b ∈ y.pow, b ≠ 0) ∧
      Planned coderFour (fun _ r => r) (Aggregate.Half.plan y s r₀) 0 0 (y.lo + 7) y.levels := by
    simp only [Aggregate.Half.systems, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> refine ⟨by decide, rfl, by decide, ?_⟩ <;>
      repeat first | exact trivial | refine ⟨by decide, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
  have hr : (⟨y.n, 10, y.lo, 3, 7⟩ : Layout).rows = y.lo + 7 := rfl
  have hc : (⟨y.n, 10, y.lo, 3, 7⟩ : Layout).columns = 3 + (y.n - y.lo) := by
    have := hy.1
    simp only [Layout.columns, Layout.rows]; omega
  simp only [opening, group, aligned, if_neg (show ¬ 2 = 1 by decide), bind_assoc, pure_bind]
  refine bind_congr fun u => ?_
  rw [← through_id (Aggregate.Half.opening ..), Aggregate.Half.opening, Aggregate.Half.openSteps, Aggregate.Half.openGrinds,
    through_after, replicate_mid]
  refine (coderFour.runs_bind (g := g) 0 _ _ 0 ..).trans ?_
  rw [hc, hr, sum_range_succ, sum_range_one, pow_zero, one_mul, pow_one]
  refine bind_congr fun o => ?_
  rw [openingSteps, through, List.cons_append]
  refine (walk_send _ (coderFour.lst 64) ..).trans (coderFour.list_eq (g := g) 64 fun sl => ?_)
  rw [through_after, walk_check, ← through_after]
  refine Soft.need_congr_bind ?_ fun _ => ?_
  · rw [eq_comm, Flat.ext, show 2 ^ 6 = 64 from rfl, sum_point, Finset.sum_range]
    simp only [Aggregate.Half.claim, Aggregate.Half.group, ext_eqv, mul_assoc]
    rfl
  have := walk_tail (g := g) (roots := roots) (rt := WordReading.map (Decode.pi 6 Decode.word) fun _ => ()) coderFour k rfl
    ⟨y.n, 10, y.lo, 3, 7⟩ (cd := Aggregate.Half.code y) rfl hy.2.1 hy.2.2.1 slots
    (cat (y.lo + 7) (drop (6 + (3 + (y.n - y.lo))) o.2) (drop 6 o.2)) sl
    (fun q row => ∑ col ∈ Aggregate.Half.listed y s, eqv (3 + (y.n - y.lo)) q col * row (Aggregate.Half.stored col)) hy.2.2.2
    fun G => ⟨rfl, by simp only [Aggregate.Half.plan, codes_zero]; rfl, by simp [Aggregate.Half.plan, Commit.width, Group.commit, Layout.listed, Sys.cols, hs], rfl,
      fun row _ => by
        simp only [Commit.fold, Group.commit, Layout.listed, Layout.column, hc, hs, if_pos (show 1 < 16 by decide)]
        refine (sum_listed (y.cols s) fun a b => eqv (3 + (y.n - y.lo)) _ a * Frame.row 0 row b).trans ?_
        exact sum_congr rfl fun j _ => by rw [eqv_agree (drop_patch _ _ G.column)]; rfl⟩
  rw [hc, hr] at this
  rw [point_fin]
  exact this

end Refine.Flat203
