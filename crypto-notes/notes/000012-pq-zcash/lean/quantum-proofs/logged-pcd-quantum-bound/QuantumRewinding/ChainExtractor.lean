import QuantumRewinding.LevelExtractor
/-! The extractor of a whole chain. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Par
open Classical
variable {M : Data} [Fintype M.Msg] {P : Par M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (e : NExt M)
/-- Tables and outcomes of one level; the log of all levels. -/
abbrev Tabs (M : Data) := (ℕ → Tb M) × (ℕ → Ms M)
abbrev Log (M : Data) := ℕ → Option (M.Item × Tabs M)
/-- The output of a node's Ext. -/
def word (u : M.Item) (s : Tabs M) : Fin M.k → M.K :=
  e.Ext (cur u s.2 (M.rd u.1 - 1)) u.2.1 u.2.2 (cols s.1) (msgs s.1) (chs s.2)
/-- The test at the end of a level. -/
def pass (u : M.Item) (s : Tabs M) : Prop := wit u s.1 s.2 ∨ (M.node u.1 ∧ M.hdg (msgs s.1 0) = M.dig u.1 ∧
  word e u s ∈ M.valid (cur u s.2 (M.io u.1)) u.2.1 u.2.2 ∧
  e.Pred (cur u s.2 (M.rd u.1 - 1)) u.2.1 u.2.2 (msgs s.1 0) (word e u s))
/-- The histories that pass the levels below j. -/
def st : ℕ → Prog M.Hs M.Hs (Log M)
  | 0 => Prog.one (fun _ => none) (pj M.acc)
  | j + 1 => (st j).bind fun g => (pickL M j).bind fun u => (whole hP h Φ (P.md2 j) u).bind fun s =>
      Prog.one (Function.update g j (some (u, s))) (if pass e u s then 1 else 0)
/-- The histories that fail the test at level j. -/
def failp (j : ℕ) : Prog M.Hs M.Hs Unit :=
  (st hP h Φ e j).bind fun _ => (pickL M j).bind fun u => (whole hP h Φ (P.md2 j) u).bind fun s =>
    Prog.one () (if pass e u s then 0 else 1)
/-- The extractor.  Its histories are listed by the level j at which Π̄_j fails; then o and all cells are measured. -/
def chainX : Prog M.Hs M.Hs (Log M × M.Bs) :=
  (Prog.meas (fun j : Fin (M.d + 2) => j) fun _ => 1).bind fun j => (st hP h Φ e j).bind fun g =>
    Prog.meas (fun b => (g, b)) fun b => pj fun b' => b' = b ∧ M.dep b.1 < j
/-- Success: Acc(o, G), a preimage m₁ for each v_j, the witness, valid words that meet the predicate, and
the slices along the path and the top's body contain these m₁. -/
def okSuccess (o : Log M × M.Bs) : Prop := M.acc o.2 ∧ ∃ s : ℕ → Tabs M,
  (∀ k ≤ M.dep o.2.1, o.1 k = some (M.item o.2.1 k, s k) ∧ M.hdg (msgs (s k).1 0) = M.dig (M.pt (M.rc o.2.1 k) 0)) ∧
  wit (M.item o.2.1 0) (s 0).1 (s 0).2 ∧
  (∀ k < M.dep o.2.1, let u := M.item o.2.1 (k + 1); let Ω := word e u (s (k + 1)); let z := (M.rs o.2.1 (k + 1)).1
    Ω ∈ M.valid z u.2.1 u.2.2 ∧ e.Pred (M.pt (M.rc o.2.1 (k + 1)) (M.rd u.1 - 1)) u.2.1 u.2.2 (msgs (s (k + 1)).1 0) Ω ∧
    M.msg (M.slice z (M.ix o.2.1 (k + 1)) Ω) 0 = msgs (s k).1 0) ∧
  M.msg (M.bd o.2.1) 0 = msgs (s (M.dep o.2.1)).1 0
/-- A recorded m₁ collides under h_dg with the first message of a slice or of the top's body. -/
def colSlice (o : Log M × M.Bs) : Prop := ∃ k ≤ M.d, ∃ u s β, o.1 k = some (u, s) ∧
  (β = M.bd o.2.1 ∨ ∃ u' s', o.1 (k + 1) = some (u', s') ∧
    β = M.slice (M.rs o.2.1 (k + 1)).1 (M.ix o.2.1 (k + 1)) (word e u' s')) ∧
  M.msg β 0 ≠ msgs s.1 0 ∧ M.hdg (M.msg β 0) = M.hdg (msgs s.1 0)
def inv (j : ℕ) (g : Log M) (b : M.Bs) : Prop := M.acc b ∧ ∀ k < j, k ≤ M.dep b.1 ∧ ∃ s, g k = some (M.item b.1 k, s) ∧
  pass e (M.item b.1 k) s ∧ ∀ i < M.rd (M.item b.1 k).1, cur (M.item b.1 k) s.2 i = M.pt (M.rc b.1 k) i
/-- The numbers bound the programs of the run of each level j, of the node runs at levels j' > j on the failed
ends of level j, and the last collision. -/
structure AdvLevels (t : Tree M) (φ : M.Hs) (Cdg Ctr Xdg Xtr : ℝ) : Prop where
  dg0 : 0 ≤ Cdg
  tr0 : 0 ≤ Ctr
  own : ∀ j ≤ M.d, AdvF hP h Φ t (P.md2 j) ((st hP h Φ e j).bind fun _ => pickL M j) φ Cdg Ctr Xdg Xtr
  above : ∀ j j', j < j' → j' ≤ M.d → AdvF hP h Φ t (md1 M) ((failp hP h Φ e j).bind fun _ => pickL M j') φ Cdg Ctr Xdg Xtr
  last : (chainX hP h Φ e).pr (colSlice e) φ ≤ Xdg

include h in
theorem inv_ok (lf : ¬ M.bot) {j : ℕ} {g : Log M} {b : M.Bs} (i : inv e j g b) (hj : M.dep b.1 < j)
    (nc : ¬ colSlice e (g, b)) : okSuccess e (g, b) := by
  obtain ⟨ac, i⟩ := i
  have i' : ∀ k, ∃ s, k ≤ M.dep b.1 → g k = some (M.item b.1 k, s) ∧ pass e (M.item b.1 k) s ∧
      ∀ i < M.rd (M.item b.1 k).1, cur (M.item b.1 k) s.2 i = M.pt (M.rc b.1 k) i := fun k => by
    by_cases c : k ≤ M.dep b.1
    · exact (i k (by omega)).2.imp fun _ a _ => a
    · exact (i 0 (by omega)).2.imp fun _ _ a => absurd a c
  choose s i using i'
  have d := h.dep_le b.1
  have dg : ∀ k ≤ M.dep b.1, M.hdg (msgs (s k).1 0) = M.dig (M.pt (M.rc b.1 k) 0) := fun k hk =>
    (i k hk).2.1.elim (fun w => w.2.1) fun w => w.2.1
  refine ⟨ac, s, fun k hk => ⟨(i k hk).1, dg k hk⟩,
    (i 0 (Nat.zero_le _)).2.1.resolve_right fun w => lf ((h.ALeaf b ac).1 w.1), fun k hk => ?_, ?_⟩
  · have nd : M.node (M.item b.1 (k + 1)).1 := h.ANode b ac k hk
    have io := h.io_lt _ nd
    obtain ⟨-, -, v, p⟩ := (i (k + 1) hk).2.1.resolve_left fun w => w.1 nd
    rw [(i (k + 1) hk).2.2 _ ((Nat.lt_succ_self _).trans io)] at v
    rw [(i (k + 1) hk).2.2 _ (Nat.sub_one_lt (h.rd_pos _).ne')] at p
    refine ⟨v, p, ?_⟩
    have ck := h.check_dg _ _ (h.valid_check _ _ _ _ _ v (h.AEnt b ac k hk).1)
    by_contra ne
    exact nc ⟨k, (le_of_lt hk).trans d, _, _, _, (i k hk.le).1, Or.inr ⟨_, _, (i (k + 1) hk).1, rfl⟩, ne,
      ck.trans ((congrArg (fun ρ => M.dig (M.pt ρ 0)) (h.AEnt b ac k hk).2).trans (dg k hk.le).symm)⟩
  · by_contra ne
    exact nc ⟨_, d, _, _, _, (i _ le_rfl).1, Or.inl rfl, ne, (h.check_dg _ _ (h.ACheck b ac)).trans (dg _ le_rfl).symm⟩
theorem chainX_wt (φ : M.Hs) : (chainX hP h Φ e).wt φ
    = ∑ j ∈ range (M.d + 2), (st hP h Φ e j).ex (fun _ y => ‖pj (fun b => M.dep b.1 < j) y‖ ^ 2) φ := by
  simp only [chainX, Prog.wt, Prog.ex_bind, Prog.ex_meas, Module.End.one_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; funext _ y
  have uq : ∀ b c b' : M.Bs, (b' = b ∧ M.dep b.1 < j) → (b' = c ∧ M.dep c.1 < j) → b = c := fun _ _ _ a a' =>
    a.1.symm.trans a'.1
  rw [← (pj_orth uq).norm_sum, pj_sum _ fun b _ c _ => uq b c, pj_congr (q := fun b => M.dep b.1 < j) fun b =>
    ⟨fun ⟨_, _, a⟩ => a.1 ▸ a.2, fun a => ⟨b, mem_univ _, rfl, a⟩⟩]

variable {Φ} (lv : M.Lev) (hΦ : Φ.Hyp) (hν : 2 + (M.d + 1) * (M.r * P.α + 1) ≤ Φ.ν)
include hP hν in
theorem ν_le : P.ν ≤ Φ.ν := by
  have := hP.α_pos
  have : 0 ≤ M.d * (M.r * P.α + 1) := by positivity
  rw [ν]; linarith
include lv hΦ hν
theorem st_inv (j : ℕ) : ∀ a x b, (st hP h Φ e j).K a x b ≠ 0 → inv e j ((st hP h Φ e j).out a) b := by
  induction j with
  | zero => exact fun a x b ne => ⟨pj_fix_iff.1 ((pj_proj _).ap x) b ne, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ j ih =>
    rintro ⟨a, u, a', _⟩ x b ne
    change M.Item at u
    change (whole hP h Φ (P.md2 j) u).H at a'
    change (if pass e u ((whole hP h Φ (P.md2 j) u).out a') then (1 : M.Hs →ₗ[ℂ] M.Hs) else 0)
      ((whole hP h Φ (P.md2 j) u).K a' (pj (atL j u) ((st hP h Φ e j).K a x))) b ≠ 0 at ne
    show inv e (j + 1) (Function.update ((st hP h Φ e j).out a) j (some (u, (whole hP h Φ (P.md2 j) u).out a'))) b
    split_ifs at ne with ps
    swap; · exact absurd rfl ne
    obtain ⟨b0, n0, a0⟩ := pj_support (p := atL j u) (x := (st hP h Φ e j).K a x) fun z => ne (by rw [z, map_zero]; rfl)
    have f := K_facts (whole_inv hP h hΦ (md2_ok hP h lv hν j)
      (LinearMap.congr_fun (pj_mul_of' (p := atL j u) fun _ => atL_has) _) a'
      fun z => ne (congrArg (fun y : M.Hs => y b) z)).1 ne
    obtain ⟨ac, hj, rfl⟩ := atL_of lv ⟨b0, a0⟩ f.1
    refine ⟨ac, Nat.forall_lt_succ_right.2 ⟨fun k hk => ⟨hk.le.trans hj, ?_⟩, hj, _, Function.update_self .., ps,
      fun i hi => by rw [cur_eq h f i hi.le hi, h.ru_item ac hj]⟩⟩
    have q := (lv b b0 ac a0.1 j hj j a0.2.1 a0.2.2.symm).2 k hk
    rw [Function.update_of_ne hk.ne, q.1, q.2]
    exact ((ih a x b0 n0).2 k hk).2
theorem st_split (j : ℕ) (a : (st hP h Φ e j).H) (x : M.Hs) : ‖(st hP h Φ e j).K a x‖ ^ 2
    = ∑ u, ‖pj (atL j u) ((st hP h Φ e j).K a x)‖ ^ 2 + ‖pj (fun b => M.dep b.1 < j) ((st hP h Φ e j).K a x)‖ ^ 2 := by
  have i := fun b ne => (st_inv hP h e lv hΦ hν j a x b ne).1
  generalize (st hP h Φ e j).K a x = y at *
  rw [atL_wt, pj_supp (p := fun b => M.dep b.1 < j) (q := fun b => M.acc b ∧ ¬ j ≤ M.dep b.1)
    fun b ne => by simp [i b ne], ← norm_split, pj_fix_iff.2 i]
theorem st_wt_step (j : ℕ) (x : M.Hs) : (st hP h Φ e (j + 1)).wt x + (failp hP h Φ e j).wt x
    + (st hP h Φ e j).ex (fun _ y => ‖pj (fun b => M.dep b.1 < j) y‖ ^ 2) x ≤ (st hP h Φ e j).wt x := by
  simp only [st, failp, pickL, Prog.wt, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, ← Prog.ex_plus, ← Finset.sum_add_distrib]
  refine Prog.ex_mono _ _ fun a => ?_
  rw [st_split hP h e lv hΦ hν j a x]
  refine add_le_add (Finset.sum_le_sum fun u _ => le_trans (Prog.ex_mono _ _ fun a => ?_)
    (upto_wt hP h hΦ (md2_ok hP h lv hν j) u _ _)) le_rfl
  split_ifs <;> simp [whole]
theorem st_wt (j : ℕ) (x : M.Hs) : (st hP h Φ e j).wt x
    + ∑ k ∈ range j, (st hP h Φ e k).ex (fun _ y => ‖pj (fun b => M.dep b.1 < k) y‖ ^ 2) x ≤ ‖pj M.acc x‖ ^ 2 := by
  induction j with
  | zero => simp [st, Prog.wt]
  | succ j ih =>
    have : 0 ≤ (failp hP h Φ e j).wt x := Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _
    rw [Finset.sum_range_succ]; linarith [st_wt_step hP h e lv hΦ hν j x]
theorem chainX_le (x : M.Hs) : (chainX hP h Φ e).wt x ≤ ‖pj M.acc x‖ ^ 2 := by
  have : 0 ≤ (st hP h Φ e (M.d + 2)).wt x := Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _
  rw [chainX_wt]; linarith [st_wt hP h e lv hΦ hν (M.d + 2) x]
theorem st_le (j : ℕ) (x : M.Hs) : (st hP h Φ e j).wt x ≤ ‖x‖ ^ 2 :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _)).trans
    ((st_wt hP h e lv hΦ hν j x).trans ((pj_proj _).le x))
theorem failp_le (j : ℕ) (x : M.Hs) : (failp hP h Φ e j).wt x ≤ ‖x‖ ^ 2 := by
  have a : 0 ≤ (st hP h Φ e (j + 1)).wt x := Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _
  have b : 0 ≤ (st hP h Φ e j).ex (fun _ y => ‖pj (fun b => M.dep b.1 < j) y‖ ^ 2) x :=
    Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _
  linarith [st_wt_step hP h e lv hΦ hν j x, st_le hP h e lv hΦ hν j x]
theorem chainX_ok (lf : ¬ M.bot) (φ : M.Hs) :
    (chainX hP h Φ e).wt φ ≤ (chainX hP h Φ e).pr (okSuccess e) φ + (chainX hP h Φ e).pr (colSlice e) φ := by
  simp only [chainX, Prog.wt, Prog.pr, Prog.ex_bind, Prog.ex_meas, Module.End.one_apply, ← Prog.ex_plus,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => Prog.ex_mono _ _ fun a => Finset.sum_le_sum fun b _ => ?_
  by_cases z : pj (fun b' => b' = b ∧ M.dep b.1 < j) ((st hP h Φ e j).K a φ) = 0
  · simp [z]
  obtain ⟨_, ne, rfl, hj⟩ := pj_support z
  split_ifs with c1 c2 c2
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · simp
  · simp
  · exact absurd (inv_ok h e lf (st_inv hP h e lv hΦ hν j a φ _ ne) hj c2) c1

variable {t : Tree M} (ht : t.Hyp) {φ : M.Hs} (hφ : ‖φ‖ ^ 2 = 1) {Cdg Ctr Xdg Xtr : ℝ}
include ht hφ
/-- The weight inequality used at each level. -/
theorem dagger {α : Type} {p : Prog M.Hs M.Hs α} (w : ∀ x, p.wt x ≤ ‖x‖ ^ 2) (n : ℕ) : ∀ j, j + n = M.d →
    (∀ j', j < j' → j' ≤ M.d → AdvF hP h Φ t (md1 M) (p.bind fun _ => pickL M j') φ Cdg Ctr Xdg Xtr) →
    p.ex (fun _ y => P.Aj j y - ev (P.Fge (j + 1)) y) φ ≤ n * (eta M.K P.C + Φ.ζ' + HF Φ t Cdg Ctr Xdg Xtr) := by
  induction n with
  | zero =>
    rintro j rfl -
    have z : ∀ u : M.Item, pj (atL (M.d + 1) u) = 0 := fun u => pj_false fun b a => by
      have := h.dep_le b.1; have := a.2.1; omega
    simp [sort_labels hP h lv, z, Fge]
  | succ n ih =>
    intro j hj a
    have e0 : 0 ≤ eta M.K P.C + Φ.ζ' := add_nonneg (eta_nonneg h _) hΦ.ζ0'
    have i := ih (j + 1) (by omega) fun j' l => a j' (by omega)
    have r := node_run hP h hΦ (ν_le hP hν) ht (prior_pick w (j + 1)) (a (j + 1) (by omega) (by omega))
    simp only [Prog.ex_bind, pickL, Prog.ex_meas] at r
    have s := (Prog.ex_mono (f := fun _ y => (P.Aj j y - ev (P.Fge (j + 1)) y)
      - (P.Aj (j + 1) y - ev (P.Fge (j + 1 + 1)) y) - (eta M.K P.C + Φ.ζ') * ‖y‖ ^ 2) p φ fun k => by
        generalize p.K k φ = y
        refine le_trans ?_ (Finset.sum_le_sum (f := fun u => ev (P.Up u) (pj (atL (j + 1) u) y)
          - ev (P.Fb u) (pj (atL (j + 1) u) y) - ev (P.Eo u) (pj (atL (j + 1) u) y)
          - (eta M.K P.C + Φ.ζ') * ‖pj (atL (j + 1) u) y‖ ^ 2) fun u _ => ?_)
        · have m := mul_le_mul_of_nonneg_left ((atL_orth (j + 1)).sum_le univ y) e0
          rw [sort_labels hP h lv j, Aj, Fge, Finset.sum_eq_sum_Ico_succ_bot (by omega), ev_add, ev_Fl hP h lv, Fge]
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
          linarith
        · by_cases c : isLev (j + 1) u
          · obtain ⟨b, ac, hb, rfl⟩ := c
            have nd : M.node (M.item b.1 (j + 1)).1 := h.ANode b ac j hb
            simp only [Prog.pr, fun tb ms => eq_false fun w : wit (M.item b.1 (j + 1)) tb ms => w.1 nd, if_false,
              Prog.ex_zero, if_pos nd, sub_zero, le_refl]
          · simp [atL_zero c, Prog.pr, Prog.ex]).trans r
    rw [Prog.ex_minus, Prog.ex_minus, Prog.ex_cmul] at s
    have m := mul_le_mul_of_nonneg_left ((w φ).trans hφ.le) e0
    rw [Prog.wt] at m
    push_cast
    linarith
/-- One level. -/
theorem lev_step (he : e.Hyp) (hζ : Φ.ζ = Φ.ζ') {j : ℕ} (hj : j ≤ M.d)
    (a : AdvF hP h Φ t (P.md2 j) ((st hP h Φ e j).bind fun _ => pickL M j) φ Cdg Ctr Xdg Xtr) :
    (st hP h Φ e j).ex (fun _ y => ‖y‖ ^ 2 - ev (P.Fge j) y) φ
      ≤ (st hP h Φ e j).ex (fun _ y => ‖pj (fun b => M.dep b.1 < j) y‖ ^ 2) φ
        + (st hP h Φ e (j + 1)).ex (fun _ y => ‖y‖ ^ 2 - ev (P.Fge (j + 1)) y) φ
        + (failp hP h Φ e j).ex (fun _ y => P.Aj j y - ev (P.Fge (j + 1)) y) φ
        + (eta M.K P.C + Φ.ζ' + HF Φ t Cdg Ctr Xdg Xtr) := by
  have η0 := eta_nonneg h P.C
  have e0 : 0 ≤ eta M.K P.C + Φ.ζ' := add_nonneg η0 hΦ.ζ0'
  set f1 : M.Hs → ℝ := fun y => ‖y‖ ^ 2 - ev (P.Fge (j + 1)) y with h1
  set f2 : M.Hs → ℝ := fun y => P.Aj j y - ev (P.Fge (j + 1)) y with h2
  have z1 : f1 0 = 0 := by simp [h1]
  have z2 : f2 0 = 0 := by simp [h2, Aj]
  have r := level hP h hΦ (md2_ok hP h lv hν j) (prior_pick (st_le hP h e lv hΦ hν j) j) ht a
    (fun u s y => if isLev j u then f1 ((if pass e u s then (1 : M.Hs →ₗ[ℂ] M.Hs) else 0) y)
      + f2 ((if pass e u s then (0 : M.Hs →ₗ[ℂ] M.Hs) else 1) y) else ‖y‖ ^ 2) fun u tb ms x hx => by
    have o := hP.run_ok h False u
    have k1 := (o.H_pos (M.rd u.1) tb).nonneg x
    have k2 : 0 ≤ ev ((P.run False u).Vne tb) x := (Pos.sum _ fun ω _ => o.Vpos ω).nonneg x
    have k3 := sq_nonneg ‖x‖
    have k4 := H_Up hP h False u (M.rd u.1) tb x
    have k5 : (if ∀ i < M.rd u.1, ¬ (P.run (P.md2 j).o u).bad i tb ms then ‖x‖ ^ 2 else 0) ≤ ‖x‖ ^ 2 := by
      split_ifs; exacts [le_rfl, k3]
    by_cases c : isLev j u
    swap
    · refine k5.trans ?_
      simp only [md2, if_neg c, add_zero]; linarith
    by_cases ps : pass e u (tb, ms)
    · refine k5.trans ?_
      simp only [md2, if_pos c, if_pos ps, LinearMap.zero_apply, z2, Module.End.one_apply, ev_add, ev_sub, ev_one]
      simp only [h1]; linarith
    have fx : pj (atL j u) x = x := (atL_eq lv c).symm ▸ hx.1
    have A : P.Aj j x = ‖x‖ ^ 2 - ev (P.Up u) x := by
      rw [Aj, Finset.sum_eq_single u (fun u' _ ne => by
        rw [← fx, ← Module.End.mul_apply, (atL_orth j).orth _ _ ne]; simp) (by simp), fx]
    have k6 : (if ∀ i < M.rd u.1, ¬ (P.run (P.md2 j).o u).bad i tb ms then ‖x‖ ^ 2 else 0)
        ≤ ev ((P.run False u).H (M.rd u.1) tb) x + ev ((P.run False u).Vne tb) x := by
      split_ifs with nb
      · refine (Run.end_eq o nb hx fun w => ps ?_).ge
        by_cases nd : M.node u.1
        · obtain ⟨dg, ρ, p, cu, g⟩ := w.2
          have N := he ρ _ _ _ _ _ (by rwa [p]) g
          rw [p, ← cu _ ((Nat.lt_succ_self _).trans (h.io_lt _ nd)), ← cu _ (Nat.sub_one_lt (h.rd_pos _).ne')] at N
          exact Or.inr ⟨nd, dg, N⟩
        · exact Or.inl (w.2.wit h nd)
      · linarith
    refine k6.trans ?_
    simp only [md2, if_pos c, if_neg ps, LinearMap.zero_apply, z1, Module.End.one_apply, ev_add, ev_sub, ev_one]
    simp only [h2, A]; linarith
  simp only [Prog.ex_bind, pickL, Prog.ex_meas] at r
  have s := (Prog.ex_mono (f := fun _ y => (‖y‖ ^ 2 - ev (P.Fge j) y) - ‖pj (fun b => M.dep b.1 < j) y‖ ^ 2
      - ∑ u, (whole hP h Φ (P.md2 j) u).ex (fun s y => f1 ((if pass e u s then (1 : M.Hs →ₗ[ℂ] M.Hs) else 0) y))
        (pj (atL j u) y)
      - ∑ u, (whole hP h Φ (P.md2 j) u).ex (fun s y => f2 ((if pass e u s then (0 : M.Hs →ₗ[ℂ] M.Hs) else 1) y))
        (pj (atL j u) y) - (eta M.K P.C + Φ.ζ') * ‖y‖ ^ 2) (st hP h Φ e j) φ fun k => by
    have sp := st_split hP h e lv hΦ hν j k φ
    generalize (st hP h Φ e j).K k φ = y at *
    refine le_trans ?_ (Finset.sum_le_sum (f := fun u => ‖pj (atL j u) y‖ ^ 2
      - (whole hP h Φ (P.md2 j) u).ex (fun s y => f1 ((if pass e u s then (1 : M.Hs →ₗ[ℂ] M.Hs) else 0) y)) (pj (atL j u) y)
      - (whole hP h Φ (P.md2 j) u).ex (fun s y => f2 ((if pass e u s then (0 : M.Hs →ₗ[ℂ] M.Hs) else 1) y)) (pj (atL j u) y)
      - ev (P.Fb u) (pj (atL j u) y) - ev (P.Fge (j + 1)) (pj (atL j u) y)
      - (eta M.K P.C + Φ.ζ') * ‖pj (atL j u) y‖ ^ 2) fun u _ => ?_)
    · have m := mul_le_mul_of_nonneg_left ((atL_orth j).sum_le univ y) e0
      have pn := pinch (atL_orth j) (Fge_pos hP (j + 1)) (fun u => by
        by_cases c : isLev j u
        · rw [atL_eq lv c]; exact Fge_P hP h lv c
        · rw [atL_zero c]; exact Commute.zero_left _) y
      rw [Fge, Finset.sum_eq_sum_Ico_succ_bot (by omega), ev_add, ev_Fl hP h lv, ← Fge]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    · by_cases c : isLev j u
      · generalize pj (atL j u) y = x
        have g : ev ((P.run (P.md2 j).o u).H 0 (fun _ _ => none) + (P.md2 j).K u) x
            ≤ ev (P.Fb u) x + ev (P.Fge (j + 1)) x := by
          rw [ev_add, ev_H0]
          simp only [md2, if_pos c, run, false_and, if_false, add_zero, ev_add, ev_sub, ev_one, ev_smul, Fb, ev_sum,
            ← Finset.mul_sum]
          linarith [(Fo_pos (P := P) u).nonneg x]
        have m : (if M.node u.1 then eta M.K P.C + Φ.ζ' else Φ.ζ) * ‖x‖ ^ 2 ≤ (eta M.K P.C + Φ.ζ') * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (sq_nonneg _)
        simp only [if_pos c, Prog.ex_plus]
        linarith
      · simp [atL_zero c, Prog.ex, z1, z2]).trans r
  rw [Prog.ex_minus, Prog.ex_minus, Prog.ex_minus, Prog.ex_minus, Prog.ex_cmul] at s
  have m := mul_le_mul_of_nonneg_left ((st_le hP h e lv hΦ hν j φ).trans hφ.le) e0
  rw [Prog.wt] at m
  simp only [st, failp, pickL, Prog.ex_bind, Prog.ex_meas, Prog.ex_one]
  linarith
/-- The chain extractor with the filters left as numbers. -/
theorem whole_chain_core (lf : ¬ M.bot) (he : e.Hyp) (hζ : Φ.ζ = Φ.ζ') (a : AdvLevels hP h Φ e t φ Cdg Ctr Xdg Xtr) :
    ‖pj M.acc φ‖ ^ 2 - (chainX hP h Φ e).pr (okSuccess e) φ ≤ P.α * P.nameT1 φ + P.nameR2 φ
      + (M.d + 2) ^ 2 / 2 * (eta M.K P.C + Φ.ζ + HF Φ t Cdg Ctr Xdg Xtr) := by
  have tele : ∀ n j, j + n = M.d + 1 → (st hP h Φ e j).ex (fun _ y => ‖y‖ ^ 2 - ev (P.Fge j) y) φ
      ≤ ∑ k ∈ Ico j (M.d + 2), (st hP h Φ e k).ex (fun _ y => ‖pj (fun b => M.dep b.1 < k) y‖ ^ 2) φ
        + n * (n + 1) / 2 * (eta M.K P.C + Φ.ζ' + HF Φ t Cdg Ctr Xdg Xtr) := by
    intro n
    induction n with
    | zero =>
      rintro j rfl
      simp [Fge, pj_true (p := fun b : M.Bs => M.dep b.1 ≤ M.d) fun b => h.dep_le b.1, Nat.lt_succ_iff]
    | succ n ih =>
      intro j hj
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      push_cast
      linarith [ih (j + 1) (by omega), lev_step hP h e lv hΦ hν ht hφ he hζ (by omega) (a.own j (by omega)),
        dagger hP h lv hΦ hν ht hφ (failp_le hP h e lv hΦ hν j) n j (by omega) (a.above j)]
  have s := tele (M.d + 1) 0 (Nat.zero_add _)
  rw [← Finset.range_eq_Ico, ← chainX_wt, st, Prog.ex_one, ← hζ] at s
  have p0 : ∀ {α F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (p : Prog M.Hs F α) A,
      0 ≤ p.pr A φ := fun p A => Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity
  have x0 : 0 ≤ Xdg := (p0 _ _).trans a.last
  have x1 : 0 ≤ Xtr := (p0 _ _).trans (a.own 0 (Nat.zero_le _)).ctr
  have x2 : Xdg ≤ eta M.K P.C + Φ.ζ + HF Φ t Cdg Ctr Xdg Xtr := by
    have := a.dg0
    have := a.tr0
    have : 0 ≤ Φ.Jmax / 2 * (M.r * Cdg + (∑ i ∈ range M.r, t.lb i : ℕ) * Ctr) := by positivity
    rw [HF]; linarith [eta_nonneg h P.C, hΦ.ζ0]
  have x3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) M.d) (x0.trans x2)
  push_cast at s
  linarith [chainX_ok hP h e lv hΦ hν lf φ, a.last, Fge_zero hP h lv φ]
end Par

end QuantumRewinding.WideBottomModel
