import QuantumRewinding.NameHashGames
import QuantumRewinding.TestCalls
/-! Places of a proof: chains, the games of the Fills, the collision finder, and the hash terms for explicit programs. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Merkle openings.  A value is a chain of strings; link 0 is the message.  Column p of the type in z
has len z p ≤ lb further links, and sel z p l selects the digest of link l from link l − 1. -/
structure Tree (M : Data) where
  htr : M.Msg → M.Dig
  lb : ℕ
  lk : M.Vv → ℕ → M.Msg
  len : M.Pt → M.Pos → ℕ
  sel : M.Pt → M.Pos → ℕ → M.Msg → M.Dig

namespace Tree
variable {M : Data} (t : Tree M)
/-- What Check tests of digests and openings; values are determined by their links. -/
structure Hyp : Prop where
  len_le : ∀ z p, t.len z p ≤ t.lb
  lk0 : ∀ v, t.lk v 0 = M.vmsg v
  dg : ∀ ρ β, M.Check ρ β → ∀ i < M.rd (M.pt ρ 0), M.hdg (M.msg β i) = M.dig (M.pt ρ i)
  head : ∀ ρ β, M.Check ρ β → ∀ p ∈ M.pos ρ, M.vmsg (M.val 0 β (some p)) = M.msg β 0
  tr : ∀ ρ β, M.Check ρ β → ∀ p ∈ M.pos ρ, ∀ l < t.len (M.pt ρ 0) p,
    t.htr (t.lk (M.val 0 β (some p)) (l + 1)) = t.sel (M.pt ρ 0) p (l + 1) (t.lk (M.val 0 β (some p)) l)
  inj_msg : ∀ i β β', M.msg β i = M.msg β' i → M.val i β none = M.val i β' none
  inj_col : ∀ ρ β ρ' β', M.Check ρ β → M.Check ρ' β' → M.pt ρ 0 = M.pt ρ' 0 → ∀ p ∈ M.pos ρ, p ∈ M.pos ρ' →
    (∀ l ≤ t.len (M.pt ρ 0) p, t.lk (M.val 0 β (some p)) l = t.lk (M.val 0 β' (some p)) l) →
    M.val 0 β (some p) = M.val 0 β' (some p)
/-- The hash of link l. -/
def hash (l : ℕ) : M.Msg → M.Dig := if l = 0 then M.hdg else t.htr
/-- The chains of a round with measured point z, for the first point z₁. -/
def chains (z₁ z : M.Pt) : Chains (Option M.Pos) M.Vv M.Msg M.Dig where
  lk := t.lk
  len p := p.elim 1 fun p => t.len z₁ p + 1
  d0 _ := M.dig z
  sel p := p.elim (fun _ _ => M.dig z) (t.sel z₁)
end Tree

namespace Par
open Classical
variable {M : Data} [Fintype M.Msg] {P : Par M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (t : Tree M)
set_option synthInstance.maxSize 1024
theorem child_fst (l : M.Lab) : (M.child l).1 = M.pt (M.recL l) 0 := by cases l <;> rfl
theorem mem_opens {i : ℕ} {ω : Sup M} {p : M.Pos} (k : some p ∈ opens i ω) : i = 0 ∧ p ∈ M.pos (M.recL (labS ω)) := by
  unfold opens at k; split_ifs at k with c
  · exact ⟨c, by simpa using k⟩
  · simp at k
theorem isChains (ht : t.Hyp) (u : M.Item) {i : ℕ} (hi : i < M.rd u.1) (tb : ℕ → Tb M) (ms : ℕ → Ms M) :
    (supply hP h u i tb ms).IsChains (t.chains u.1 (cur u ms i)) t.hash (if i = 0 then t.lb + 1 else 1) := by
  have f : ∀ ω ∈ (supply hP h u i tb ms).s, M.pt (M.recL (labS ω)) 0 = u.1 ∧ M.Check (M.recL (labS ω)) (bodyS ω) ∧
      M.pt (M.recL (labS ω)) i = cur u ms i := fun ω a => by
    have c : (P.run u).cut i ms ω := (mem_filter.1 a).2
    exact ⟨by rw [← child_fst, c.1], c.2⟩
  refine ⟨fun p hp => ?_, fun ω a p o l hl => ?_, fun ω a ω' a' p o o' e => ?_⟩
  · cases p with
    | none => show 1 ≤ _; split_ifs <;> omega
    | some p =>
      have c : i = 0 := by
        by_contra c; simp [supply, places, c] at hp
      rw [if_pos c]; exact Nat.succ_le_succ (ht.len_le _ _)
  · obtain ⟨e0, ck, ei⟩ := f ω a
    have d := ht.dg _ _ ck i (by rwa [e0])
    rw [ei] at d
    cases p with
    | none =>
      obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
      exact (congrArg M.hdg (ht.lk0 _)).trans d
    | some p =>
      obtain ⟨rfl, o2⟩ := mem_opens o
      cases l with
      | zero => exact (congrArg M.hdg ((ht.lk0 _).trans (ht.head _ _ ck p o2))).trans d
      | succ l =>
        have := ht.tr _ _ ck p o2 l (by rw [e0]; exact Nat.lt_of_succ_lt_succ hl)
        rw [e0] at this; exact this
  · cases p with
    | none => exact ht.inj_msg _ _ _ ((ht.lk0 _).symm.trans ((e 0 Nat.one_pos).trans (ht.lk0 _)))
    | some p =>
      obtain ⟨rfl, o2⟩ := mem_opens o
      exact ht.inj_col _ _ _ _ (f ω a).2.1 (f ω' a').2.1 ((f ω a).1.trans (f ω' a').1.symm) p o2 (mem_opens o').2
        fun l hl => e l (Nat.lt_succ_of_le ((f ω a).1 ▸ hl))
/-- The experiment: the state is Π_u φ/√(d+1). -/
def exper (M : Data) : Prog M.Hs M.Hs M.Item := pick (M.d + 1) M.hasI
/-- The game for round i, epoch j and link l: the experiment, i rounds of the run, then the game of Fill. -/
def fillG (i j l : ℕ) : Game M.Hs (Reg (Tb M) P.F1) M.Msg M.Dig :=
  (exper M).bind fun u => if i < M.rd u.1 ∧ j < Φ.J u i then
    ((P.run u).prog (fill hP h Φ u) i 0 (fun _ _ => none) (ms0 h u)).bind fun s =>
      (supply hP h u i s.1 s.2).FGame (t.chains u.1 (cur u s.2 i)) ((P.run u).H i s.1) P.ν (Φ.acc u i) (FP.N M i)
        (Φ.N' i) (Φ.J u i) (Φ.n u i) (Φ.C u i) j l
  else Prog.stop
/-- The collision finder: the experiment, the whole run, then ι and a measurement of the supply. -/
def finder : Prog M.Hs P.F1 ((ℕ → Tb M) × Sup M) :=
  (exper M).bind fun u => (whole hP h Φ u).bind fun s => Prog.meas (fun ω => (s.1, ω)) fun ω => P.V ω ∘ₗ P.J u
/-- Link l of an entry and link l of the measured body are a collision of g. -/
def coll (g : M.Msg → M.Dig) (l : ℕ) (o : (ℕ → Tb M) × Sup M) : Prop :=
  ∃ i < M.r, ∃ p v, o.1 i p = some v ∧ t.lk v l ≠ t.lk (M.val i (bodyS o.2) p) l ∧
    g (t.lk v l) = g (t.lk (M.val i (bodyS o.2) p) l)

include h in
theorem exper_wt (x : M.Hs) : (exper M).wt x ≤ ‖x‖ ^ 2 := pick_wt (by positivity) (fun b => by
  exact_mod_cast card_img (p := fun u => M.hasI u b) (n := M.d + 1) (M.item b.1) fun u ⟨_, j, hj, e⟩ =>
    ⟨j, Nat.lt_succ_of_le (hj.trans (h.dep_le _)), e⟩) x
theorem exper_ex (f : M.Item → M.Hs → ℝ) (hf : ∀ u (c : ℝ) x, f u ((c : ℂ) • x) = c ^ 2 * f u x) (φ : M.Hs) :
    (exper M).ex f φ = (∑ u, f u (pj (M.hasI u) φ)) / (M.d + 1) := by
  simp only [exper, pick, Prog.ex_meas, LinearMap.smul_apply, hf,
    inv_sqrt_sq' (show (0 : ℝ) ≤ M.d + 1 by positivity), ← Finset.mul_sum, div_eq_inv_mul]
variable {Φ t} (hΦ : Φ.Hyp P.ν) (ht : t.Hyp)
include hΦ in
theorem upto_wt (u : M.Item) (i : ℕ) (x : M.Hs) :
    ((P.run u).prog (fill hP h Φ u) i 0 (fun _ _ => none) (ms0 h u)).wt x ≤ ‖x‖ ^ 2 :=
  Run.prog_wt (hP.run_ok h u) (fun i tb ms => (fill_spec hP h Φ hΦ u i tb ms).wt_le) _ _ _ _ x
include hΦ in
theorem finder_wt (x : M.Hs) : (finder hP h Φ).wt x ≤ ‖x‖ ^ 2 := by
  simp only [finder, Prog.wt, Prog.ex_bind, Prog.ex_meas, comp_apply]
  exact le_trans (Prog.ex_mono _ _ fun u => le_trans (Prog.ex_mono _ _ fun a =>
    (hP.V_orth.sum_le _ _).trans (hP.J_con h _ _)) (upto_wt hP h hΦ _ _ _)) (exper_wt h x)
include hΦ in
/-- The extractor is a program that runs only on Π. -/
theorem extractor_wt (x : M.Hs) : (extractor hP h Φ).wt x ≤ ‖pj M.acc x‖ ^ 2 := by
  simp only [extractor, Prog.wt, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply]
  refine le_trans (Finset.sum_le_sum fun u _ => (upto_wt hP h hΦ u _ _).trans (le_of_eq ?_))
    ((weight h le_rfl one_pos.le (pj M.acc x)).trans (by simp))
  split_ifs
  · simp
  · rw [one_mul, ← Module.End.mul_apply, pj_mul_of fun b hb => hb.1]
include hΦ ht
theorem fillG_valid (i j l : ℕ) : (fillG hP h Φ t i j l).Valid (t.hash l) :=
  Game.Valid.after _ (exper_wt h) fun u => by
    split_ifs with c
    · exact Game.Valid.after _ (upto_wt hP h hΦ u i) fun s => Supply.FGame_valid (isChains hP h t ht u c.1 _ _)
        ((hP.run_ok h u).H_pos i _) (hP.H_le h i _) (hΦ.par u i) j l
    · exact Game.valid_stop _
theorem fillGame_eq (φ : M.Hs) (i j : ℕ) : fillGame hP h Φ φ i j
    = ∑ l ∈ range (if i = 0 then t.lb + 1 else 1), (fillG hP h Φ t i j l).diff φ := by
  simp only [fillG, Game.diff_after, ← Prog.ex_sum]
  rw [exper_ex _ fun u c x => by simp only [Game.diff_smul, Finset.mul_sum], fillGame]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases c : i < M.rd u.1
  · rw [Run.advT_at (i := i) (fun j' ne _ _ _ => if_neg fun k => ne k.1) i _ _ _ _ _ (Nat.zero_add i) c]
    by_cases c' : j < Φ.J u i
    · simp only [c, c', and_self, if_true, Game.diff_after, ← Prog.ex_sum, gap,
        Supply.Gap_eq (isChains hP h t ht u c _ _) (hΦ.par u i)]
    · simp only [c', and_false, if_false, Game.diff_stop, Prog.ex_zero, Finset.sum_const_zero]
  · rw [Run.advT_zero (i := i) (fun j' ne _ _ _ => if_neg fun k => ne k.1) _ _ _ _ _ (by omega)]
    simp only [c, false_and, if_false, Game.diff_stop, Finset.sum_const_zero]
theorem colGame_le (φ : M.Hs) : colGame hP h Φ φ ≤ (finder hP h Φ).pr (coll t M.hdg 0) φ
    + (finder hP h Φ).pr (fun o => ∃ l < t.lb, coll t t.htr (l + 1) o) φ := by
  simp only [finder, Prog.pr, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_plus, comp_apply]
  rw [exper_ex _ fun u c x => by
    simp only [Prog.ex, map_smul, nsmul, Finset.mul_sum, mul_add, mul_ite, mul_zero], colGame]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => Prog.ex_mono _ _ fun a => ?_) (by positivity)
  by_cases y0 : (whole hP h Φ u).K a (pj (M.hasI u) φ) = 0
  · simp [y0]
  have o := hP.run_ok h u
  obtain ⟨mem, q⟩ := Run.prog_inv o (fill_spec hP h Φ hΦ u) (fun k tb ms => ∀ p v, tb p = some v →
      ∃ ω, (P.run u).cut k ms ω ∧ p ∈ opens k ω ∧ M.val k (bodyS ω) p = v)
    (fun k i tb ms m ki a p v e => by simpa only [run, cur_update ms i m k ki] using a p v e)
    (fun i tb ms a x ne p v e => by
      obtain ⟨ω, k, k'⟩ := (supply hP h u i tb ms).Fill_ent (o.H_pos i tb) (hP.H_le h i tb) (hΦ.par u i) a x ne p v e
      exact ⟨ω, (mem_filter.1 k).2, k'⟩)
    (M.rd u.1) 0 (fun _ _ => none) (ms0 h u) (Nat.zero_add _) (pj (M.hasI u) φ)
    ⟨(pj_proj _).ap φ, fun k hk => absurd hk (Nat.not_lt_zero k)⟩ (fun k hk => absurd hk (Nat.not_lt_zero k)) a y0
  change (whole hP h Φ u).K a (pj (M.hasI u) φ) ∈ (P.run u).𝒦 _ ((whole hP h Φ u).out a).2 at mem
  change ∀ k < M.rd u.1, ∀ p v, ((whole hP h Φ u).out a).1 k p = some v →
      ∃ ω, (P.run u).cut k ((whole hP h Φ u).out a).2 ω ∧ p ∈ opens k ω ∧ M.val k (bodyS ω) p = v at q
  generalize (whole hP h Φ u).K a (pj (M.hasI u) φ) = y at *
  generalize (whole hP h Φ u).out a = s at *
  rw [Run.Vne, ev_sum, Run.cov, Finset.filter_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have e : ev ((P.run u).V ω) y = ‖P.V ω (P.J u y)‖ ^ 2 := (ev_conj _ _ _).trans ((hP.V_orth.proj ω).ev_eq _)
  have n := sq_nonneg ‖P.V ω (P.J u y)‖
  by_cases z : (P.run u).V ω y = 0
  · rw [← e, ev, z]; simp
  split_ifs with c c1 c2 c2 <;> try linarith
  exfalso
  refine c.2 fun k hk p op => ?_
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (c.1 k hk p op)
  obtain ⟨ω', cut', op', rfl⟩ := q k hk p v hv
  have cut : (P.run u).cut k s.2 ω := by
    by_contra n; exact z (o.cut0 k hk s.2 y ⟨mem.1, fun j hj => mem.2 j (hj.trans hk)⟩ ω n)
  have ms : ∀ ω, (P.run u).cut k s.2 ω → ω ∈ (supply hP h u k (fun _ _ => some M.dflt) s.2).s := fun ω c =>
    mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun _ _ _ _ => Option.some_ne_none _⟩, c⟩
  by_contra ne
  have ic := isChains hP h t ht u hk (fun _ _ => some M.dflt) s.2
  obtain ⟨l, hl, d1, d2⟩ := ic.collide (ms ω' cut') (ms ω cut) op' op fun e => ne (hv.trans (congrArg some e))
  have hl' := hl.trans_le (ic.len p ((supply hP h u k (fun _ _ => some M.dflt) s.2).sub ω op))
  have kr : k < M.r := hk.trans_le (h.rd_le _)
  cases l with
  | zero => exact c1 ⟨k, kr, p, _, hv, d1, d2⟩
  | succ l => exact c2 ⟨l, by split_ifs at hl' <;> omega, k, kr, p, _, hv, d1, d2⟩
omit hΦ ht

variable (Φ t) in
/-- Cdg, Ctr, Cnm, Xdg and Xtr bound the advantages of the explicit programs on the final state φ. -/
structure AdvFinal (φ : M.Hs) (Cdg Ctr Cnm Xdg Xtr : ℝ) : Prop where
  dg0 : 0 ≤ Cdg
  tr0 : 0 ≤ Ctr
  dg : ∀ i < M.r, ∀ j < Φ.Jmax, (fillG hP h Φ t i j 0).adv φ ≤ Cdg
  tr : ∀ j < Φ.Jmax, ∀ l < t.lb, (fillG hP h Φ t 0 j (l + 1)).adv φ ≤ Ctr
  nm : P.nameG.adv φ ≤ Cnm
  nm1 : P.nameG1.adv φ ≤ Cnm
  nm2 : P.nameG2.adv φ ≤ Cnm
  cdg : (finder hP h Φ).pr (coll t M.hdg 0) φ ≤ Xdg
  ctr : (finder hP h Φ).pr (fun o => ∃ l < t.lb, coll t t.htr (l + 1) o) φ ≤ Xtr
include hΦ ht in
theorem AdvFinal.games {φ : M.Hs} {Cdg Ctr Cnm Xdg Xtr : ℝ} (a : AdvFinal hP h Φ t φ Cdg Ctr Cnm Xdg Xtr) :
    Games hP h Φ φ t.lb Cdg Ctr Cnm (Xdg + Xtr) where
  dg0 := a.dg0
  tr0 := mul_nonneg (Nat.cast_nonneg _) a.tr0
  nm0 := (abs_nonneg _).trans a.nm
  nameT := nameG_le h a.nm
  nameR := nameG1_le h a.nm1
  nameR' := nameG2_le h a.nm2
  col := (colGame_le hP h hΦ ht φ).trans (add_le_add a.cdg a.ctr)
  fill i hi j hj := by
    have d := (le_abs_self _).trans (a.dg i hi j hj)
    rw [fillGame_eq hP h hΦ ht]
    split_ifs with c
    · subst c
      rw [Finset.sum_range_succ', add_comm]
      refine add_le_add d ((Finset.sum_le_card_nsmul _ _ Ctr fun l hl =>
        (le_abs_self _).trans (a.tr j hj l (mem_range.1 hl))).trans (by rw [card_range, nsmul_eq_mul]))
    · simpa using d
end Par

end QuantumRewinding
