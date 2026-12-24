import Refine.GlazeKeygen.Proof.Defs
import Refine.Glaze.Main
/-! # The numbers of the 13 classes -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Rime.Lemmas.Sampler (ladder half bound blk)

/-- A bound on the size of a value at a variance, also of a draw that fails. -/
def top (v : ℕ) : ℤ := 2 ^ (ladder v (2 ^ 16)).length * 255 + half (ladder v (2 ^ 16))
def most (v : ℕ × ℕ) : ℤ := max (top v.1) (top v.2)

/-- l, k, the widths, T, N and the signers of a row. -/
structure Kind where
  (l k : ℕ)
  w : List ℤ
  (T N s : ℕ)
  deriving DecidableEq
def kinds : List Kind :=
  [⟨5, 6, [7200, 1475], 5, 7, 5⟩, ⟨5, 6, [7200, 1475], 6, 9, 6⟩, ⟨5, 6, [7200, 1475], 7, 10, 7⟩, ⟨5, 6, [7200, 1475], 8, 12, 8⟩,
   ⟨5, 6, [7200, 1475], 9, 13, 9⟩, ⟨5, 6, [7200, 1475], 11, 15, 11⟩, ⟨5, 6, [7200, 1475], 13, 19, 13⟩, ⟨5, 6, [7200, 1475], 13, 19, 14⟩,
   ⟨5, 6, [7200, 1475], 13, 19, 16⟩, ⟨5, 6, [7200, 1475], 13, 19, 19⟩, ⟨5, 6, [7200, 1475], 14, 20, 14⟩, ⟨5, 6, [7200, 1475], 17, 25, 17⟩,
   ⟨5, 6, [7200, 1475], 17, 25, 18⟩, ⟨5, 6, [7200, 1475], 17, 25, 19⟩, ⟨5, 6, [7200, 1475], 17, 25, 21⟩, ⟨5, 6, [7200, 1475], 17, 25, 25⟩,
   ⟨7, 8, [1000, 1000], 13, 19, 13⟩, ⟨7, 8, [1000, 1000], 17, 25, 17⟩, ⟨7, 8, [1000, 663], 13, 19, 13⟩, ⟨7, 8, [1000, 663], 17, 25, 17⟩,
   ⟨7, 8, [1000, 663], 17, 25, 25⟩, ⟨7, 8, [1000, 663], 13, 19, 19⟩]
namespace Kind
variable (κ : Kind) (ch : ℕ → ℕ → ℕ)
def m : ℕ := κ.N - κ.T + 1
def D : ℕ := (Finset.Icc 1 κ.m).lcm id
def variance (v parts : ℕ) : ℕ × ℕ :=
  let num (w : ℤ) := (2 * v * w.toNat ^ 2 * 2 ^ 16 + 10 ^ 9 * parts) / (2 * (10 ^ 9 * parts))
  (num κ.w[0]!, num κ.w[1]!)
def level (s : ℕ) : ℕ × ℕ := κ.variance (alphas (κ.T, κ.N))[s - 1]! 1
def beta (size s a : ℕ) : ℤ :=
  let pairs := (List.range' 1 (κ.m - 1)).flatMap fun s => ((range s).filter (s - 1 - (κ.N - size) ≤ ·)).map (s, ·)
  (weights (κ.T, κ.N, size)).getD (pairs.idxOf (s, a)) 0
def W (size a j : ℕ) : ℤ := if a + 1 < κ.m then -κ.D * κ.beta size (a + 1) (a - j) else
  2 ^ 30 * (κ.D / (κ.m - j) : ℕ) - κ.D * ∑ s ∈ Finset.Ico 1 κ.m, ∑ b ∈ Finset.range s, κ.beta size s b * (ch (κ.m - j - 1) b * ch j (s - 1 - b) : ℕ)
def Fits (v : ℕ × ℕ) : Prop := Gauss.Fits (v.1, 2 ^ 16) (v.2, 2 ^ 16) κ.l κ.k ∧ v.1 < 2 ^ 60 ∧ most v < 2 ^ 13
instance (v) : Decidable (κ.Fits v) := by unfold Fits; infer_instance
def Ok : Prop := (5 ≤ κ.T ∧ κ.T < κ.N ∧ κ.N ≤ 25 ∧ κ.m ≤ 9 ∧ 1 ≤ κ.D ∧ κ.D ≤ 2520 ∧ (κ.l = 5 ∧ κ.k = 6 ∨ κ.l = 7 ∧ κ.k = 8)) ∧
  (κ.T ≤ κ.s ∧ κ.s ≤ κ.N ∧ (alphas (κ.T, κ.N)).length = κ.m ∧ (weights (κ.T, κ.N, κ.s)).length = ∑ g ∈ Finset.Ico 1 κ.m, min g (κ.N - κ.s + 1)) ∧
  ((∀ s ∈ Finset.Icc 1 κ.m, κ.Fits (κ.level s)) ∧ κ.Fits (κ.variance 100000 κ.m)) ∧
  (∀ a < κ.m, ch (κ.N - 1) a ≤ 2 ^ 20 ∧ (ch (κ.N - 1) a : ℤ) * most (κ.level (a + 1)) < 2 ^ 29) ∧
  (∀ a < κ.m, ∀ j ≤ min a (κ.N - κ.s), |κ.W ch κ.s a j| < 2 ^ 50) ∧ (∀ g < κ.m, ∀ b < g, |κ.beta κ.s g b| < 2 ^ 31) ∧
  ∑ a ∈ Finset.range κ.m, ∑ j ∈ Finset.range (min a (κ.N - κ.s) + 1),
    (ch (κ.N - κ.s) j * ch (κ.s - 1) (a - j) : ℕ) * |κ.W ch κ.s a j| * most (κ.level (a + 1)) < 2 ^ 54 - 2 ^ 30 ∧
  ∑ j ∈ Finset.range (min (κ.m - 1) (κ.N - κ.s) + 1),
    (ch (κ.N - κ.s) j * ch (κ.s - 1) (κ.m - 1 - j) * (κ.D / (κ.m - j)) : ℕ) * most (κ.level κ.m) < 2 ^ 41
instance : Decidable (κ.Ok ch) := by unfold Ok; infer_instance
end Kind
theorem kinds_ok : ∀ κ ∈ kinds, κ.Ok Nat.choose := by
  rw [Nat.choose_eq_fast_choose]; decide +kernel
def kindOf (r : glaze.params.Row) : Kind := ⟨(Mldsa.par (Glaze.setOf r.format)).l, (Mldsa.par (Glaze.setOf r.format)).k, ints r.widths.val, r.t.val, r.n.val, r.signers.val⟩
theorem kind_mem {r} (h : IsListed r) (ht : r.t.val < r.n.val) : kindOf r ∈ kinds := by
  obtain ⟨a, e, m⟩ := h
  have s := Glaze.Wide.tabled
  rw [Glaze.Wide.Tabled, e, spec_ok] at s
  have m := List.mem_map_of_mem (f := Glaze.Wide.shown) m
  rw [s] at m
  have all : ∀ x ∈ (Glaze.Wide.centred.flatMap fun (c, rows) => rows.map fun (i, t, n, s, d₁, d₂, d₀, b, l, h, k, bar) =>
      (c, [i, t, n, s, 11, d₁, d₂, d₀, b, l, h, k, bar])) ++ Glaze.Wide.plain.flatMap fun (c, rows) => rows.map fun (i, t, n, s, bits, d₁, d₂, b, l, h, k) =>
      (c, [i, t, n, s, bits, d₁, d₂, 0, b, l, h, k, 0]), x.2[1]! < x.2[2]! → (⟨(Mldsa.par (Glaze.setOf x.1.1)).l, (Mldsa.par (Glaze.setOf x.1.1)).k, x.1.2,
        x.2[1]!.toNat, x.2[2]!.toNat, x.2[3]!.toNat⟩ : Kind) ∈ kinds := by decide +kernel
  simpa [Glaze.Wide.shown, kindOf] using all _ m (by simpa [Glaze.Wide.shown] using ht)

theorem rowOf_some {n x} (h : rowOf n = some x) : IsListed x.1 ∧ x.1.number.val = n ∧ glaze.params.derive x.1 = ok x.2 := by
  unfold rowOf at h
  split at h
  · rename_i e; cases h; exact e.choose_spec
  · cases h
theorem listed_inj {r r'} (h : IsListed r) (h' : IsListed r') (e : r.number.val = r'.number.val) : r = r' := by
  obtain ⟨o, -, s⟩ := spec_imp_exists (Glaze.Wide.row_spec r.number)
  exact Option.some.inj (((s r).2 ⟨h, rfl⟩).symm.trans ((s r').2 ⟨h', UScalar.eq_of_val_eq e.symm⟩))
theorem classOf_some {rows sets c} (h : classOf rows sets = some c) : List.Forall₂ (fun n x => rowOf n = some x) rows c.rows ∧
    c.rows.head?.map (·.1) = some c.first ∧ Glaze.Listed.CheckList c.first rows sets ∧ c.T < c.N ∧ c.sets = sets := by
  simp only [classOf, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at h
  obtain ⟨x, h1, f, h2, u, h3, h4⟩ := h
  cases h4
  split at h3
  · rename_i g
    refine ⟨?_, by simp [h2], g.1, g.2, rfl⟩
    clear h2 g h3
    induction rows generalizing x with
    | nil => cases h1; exact .nil
    | cons a l ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
      obtain ⟨y, e1, z, e2, rfl⟩ := h1
      exact .cons e1 (ih z e2)
  · cases h3
theorem classOf_eq {rows sets c} (h : classOf rows sets = some c) : c.numbers = rows ∧ c.sets = sets := by
  obtain ⟨f, -, -, -, e⟩ := classOf_some h
  refine ⟨?_, e⟩
  unfold Class.numbers
  generalize c.rows = x at f
  clear h
  induction f with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, ih, (rowOf_some a).2.1]
theorem row_facts {rows sets c} (h : classOf rows sets = some c) : ∀ r ∈ c.rows, IsListed r.1 ∧ glaze.params.derive r.1 = ok r.2 ∧ r.1.format = c.first.format ∧
    r.1.t = c.first.t ∧ r.1.n = c.first.n ∧ r.1.widths = c.first.widths := fun r hr => by
  obtain ⟨f, -, k, -, -⟩ := classOf_some h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have g := rowOf_some (f.get (f.length_eq ▸ hi) hi)
  obtain ⟨r', l, e, a, b, d, n⟩ := k.2.2.1 _ (List.get_mem rows ⟨i, f.length_eq ▸ hi⟩)
  obtain rfl := listed_inj l g.1 (e.trans g.2.1.symm)
  exact ⟨g.1, g.2.2, a, d, n, b⟩
/-- The kind of the class at the size of one of its rows. -/
theorem kind_ok {rows sets c} (h : classOf rows sets = some c) {r} (hr : r ∈ c.rows) :
    Kind.Ok ⟨c.par.l, c.par.k, ints c.first.widths.val, c.T, c.N, r.1.signers.val⟩ Nat.choose := by
  obtain ⟨l, -, a, b, d, e⟩ := row_facts h r hr
  have := kinds_ok _ (kind_mem l (by rw [b, d]; exact (classOf_some h).2.2.2.1))
  rwa [kindOf, a, b, d, e] at this
theorem first_mem {rows sets c} (h : classOf rows sets = some c) : ∃ r ∈ c.rows, r.1 = c.first := by
  obtain ⟨r, e, f⟩ := Option.map_eq_some_iff.1 (classOf_some h).2.1
  exact ⟨r, List.mem_of_mem_head? e, f⟩
theorem mem_sizes {c : Class} {s} : s ∈ c.sizes ↔ s ≤ c.N ∧ ∃ x ∈ c.rows, x.1.signers.val = s := by simp [Class.sizes, Nat.lt_succ_iff]

theorem facts {rows sets c} (h : classOf rows sets = some c) : Facts c := by
  obtain ⟨f, hd, k, -, es⟩ := classOf_some h
  obtain ⟨r₀, m₀, -⟩ := first_mem h
  have o := kind_ok h m₀
  have sz (r) (hr : r ∈ c.rows) : r.1.signers.val ∈ c.sizes := mem_sizes.2 ⟨(kind_ok h hr).2.1.2.1, r, hr, rfl⟩
  have inr (s) (hs : s ∈ c.sizes) : c.T ≤ s ∧ s ≤ c.N := by
    obtain ⟨a, r, hr, rfl⟩ := mem_sizes.1 hs; exact ⟨(kind_ok h hr).2.1.1, a⟩
  have N25 : c.N ≤ 25 := o.1.2.2.1
  have lt (S) (hS : S ∈ c.sets) : S < 2 ^ c.N := (k.2.2.2.2.2 S (es ▸ hS)).2.1
  have nd : c.sets.Nodup := es ▸ k.2.2.2.2.1.imp ne_of_lt
  have pw : c.sizes.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨o.1, ⟨fun a ha => (o.2.2.2.1 a ha).1, f.length_eq ▸ k.1, ?_, nd⟩, ⟨hd, (classOf_eq h).1 ▸ k.2.1.imp ne_of_lt⟩,
    fun r hr => ?_, ⟨pw, List.ne_nil_of_mem (sz _ m₀), ?_, inr, fun S hS => ⟨lt S hS, ?_⟩⟩, ⟨o.2.1.2.2.1, fun s hs => ?_⟩,
    fun s hs => ⟨(o.2.2.1.1 s hs).1, (o.2.2.1.1 s hs).2.1⟩, o.2.2.1.2.1, o.2.2.1.2.2.1⟩
  · rw [← List.toFinset_card_of_nodup nd]
    refine (Finset.card_le_card (t := Finset.range (2 ^ 25)) fun S hS => Finset.mem_range.2 ?_).trans (by simp)
    exact (lt S (List.mem_toFinset.1 hS)).trans_le (Nat.pow_le_pow_right (by norm_num) N25)
  · obtain ⟨a, b, d, e, g, i⟩ := row_facts h r hr; exact ⟨a, b, d, e, g, i, sz r hr⟩
  · rw [← List.toFinset_card_of_nodup (pw.imp ne_of_lt)]
    refine (Finset.card_le_card (t := Finset.Icc c.T c.N) fun s hs => Finset.mem_Icc.2 (inr s (List.mem_toFinset.1 hs))).trans ?_
    have : c.N - c.T + 1 ≤ 9 := o.1.2.2.2.1
    rw [Nat.card_Icc]; omega
  · obtain ⟨-, -, r, l, mr, e⟩ := k.2.2.2.2.2 S (es ▸ hS)
    obtain ⟨i, hi, ei⟩ := List.getElem_of_mem mr
    have g := rowOf_some (f.get hi (f.length_eq ▸ hi))
    have : (Run.members c.N S).card = r.signers.val := by
      rw [e]; congr 1; ext u
      simp only [Run.members, Finset.mem_filter, Finset.mem_range]
      refine and_congr_left fun b => ⟨fun _ => by omega, fun _ => ?_⟩
      by_contra n
      rw [Nat.testBit_lt_two_pow ((lt S hS).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at b
      cases b
    rw [this, listed_inj l g.1 (ei.symm.trans g.2.1.symm)]
    exact sz _ (List.get_mem ..)
  · obtain ⟨-, r, hr, rfl⟩ := mem_sizes.1 hs; exact (kind_ok h hr).2.1.2.2.2
theorem IsClass.facts {x c} (h : IsClass x c) : Facts c := GlazeKeygen.facts h.listed
theorem bound_le (v : ℕ) : bound v (2 ^ 16) ≤ top v := by
  unfold bound top
  dsimp only
  gcongr
  exact_mod_cast min_le_left ..
theorem sample_le {c : Class} {v f x} (hv : Gauss.Fits (v.1, 2 ^ 16) (v.2, 2 ^ 16) c.par.l c.par.k) (h : c.sample v f = some x) (e) :
    |x e| ≤ most v ∧ (256 * c.polys ≤ e → x e = 0) := by
  unfold Class.sample at h
  dsimp only at h
  have a (L X g r) := ((Gauss.lane_le hv.1 L X g r).trans (bound_le _)).trans (le_max_left _ (top v.2))
  have b (L X g r) := ((Gauss.lane_le hv.2.1 L X g r).trans (bound_le _)).trans (le_max_right (top v.1) _)
  split at h <;> cases h
  dsimp only
  refine ⟨?_, fun g => by rw [if_neg (by unfold Class.polys at g; omega), if_neg (by omega)]⟩
  split
  · exact a ..
  · split
    · exact b ..
    · exact abs_zero.trans_le ((abs_nonneg _).trans (a 0 (fun _ => false) 0 fun _ => false))
theorem value_le {k : Held} (h : Facts k.c) {G : Finset ℕ} (h1 : 1 ≤ G.card) (h2 : G.card ≤ k.c.m) (e) : |k.value G e| ≤ most (k.c.level G.card) := by
  have f := (h.fits.1 _ (Finset.mem_Icc.2 ⟨h1, h2⟩)).1
  unfold Held.value
  cases d : k.draw G with
  | some x => exact (sample_le f d e).1
  | none =>
    exact abs_zero.trans_le ((abs_nonneg _).trans
      (((Gauss.lane_le f.1 0 (fun _ => false) 0 fun _ => false).trans (bound_le _)).trans (le_max_left ..)))
/-- The figures behind Lemma D (b), for each class and size. -/
theorem figures {rows sets c} (h : classOf rows sets = some c) : (∀ s ∈ Finset.Icc 1 c.m, most (c.level s) < 2 ^ 13) ∧ most c.own < 2 ^ 13 ∧
    (∀ a < c.m, ((c.N - 1).choose a : ℤ) * most (c.level (a + 1)) < 2 ^ 29) ∧ ∀ s ∈ c.sizes,
      (∀ a < c.m, ∀ j ≤ min a (c.N - s), |c.W s a j| < 2 ^ 50) ∧ (∀ g < c.m, ∀ b < g, |c.beta s g b| < 2 ^ 31) ∧
      ∑ a ∈ Finset.range c.m, ∑ j ∈ Finset.range (min a (c.N - s) + 1),
        ((c.N - s).choose j * (s - 1).choose (a - j) : ℕ) * |c.W s a j| * most (c.level (a + 1)) < 2 ^ 54 - 2 ^ 30 ∧
      ∑ j ∈ Finset.range (min (c.m - 1) (c.N - s) + 1),
        ((c.N - s).choose j * (s - 1).choose (c.m - 1 - j) * (c.D / (c.m - j)) : ℕ) * most (c.level c.m) < 2 ^ 41 := by
  obtain ⟨r₀, m₀, -⟩ := first_mem h
  have o := kind_ok h m₀
  refine ⟨fun s hs => (o.2.2.1.1 s hs).2.2, o.2.2.1.2.2.2, fun a ha => (o.2.2.2.1 a ha).2, fun s hs => ?_⟩
  obtain ⟨-, r, hr, rfl⟩ := mem_sizes.1 hs
  exact (kind_ok h hr).2.2.2.2

end Refine.GlazeKeygen
