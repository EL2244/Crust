import QuantumRewinding.WiderEnergy
import QuantumRewinding.ExtendedEnergyChain
/-! Fills, games and the collision finder for a run after any program. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Merkle openings of the string of each round i, starting from m_i. -/
structure Tree (M : Data) where
  htr : M.Msg → M.Dig
  lb : ℕ → ℕ
  lk : M.Vv → ℕ → M.Msg
  len : M.Pt → M.Pos → ℕ
  sel : M.Pt → M.Pos → ℕ → M.Msg → M.Dig

namespace Tree
variable {M : Data} (t : Tree M)
structure Hyp : Prop where
  len_le : ∀ z, ∀ p ∈ M.pl (M.lvl z), t.len z p ≤ t.lb (M.lvl z)
  lk0 : ∀ v, t.lk v 0 = M.vmsg v
  dg : ∀ ρ β, M.Check ρ β → ∀ i < M.rd (M.pt ρ 0), M.hdg (M.msg β i) = M.dig (M.pt ρ i)
  head : ∀ ρ β, M.Check ρ β → ∀ i < M.rd (M.pt ρ 0), ∀ p ∈ M.pos ρ β i, M.vmsg (M.val i β (some p)) = M.msg β i
  tr : ∀ ρ β, M.Check ρ β → ∀ i < M.rd (M.pt ρ 0), ∀ p ∈ M.pos ρ β i, ∀ l < t.len (M.pt ρ i) p,
    t.htr (t.lk (M.val i β (some p)) (l + 1)) = t.sel (M.pt ρ i) p (l + 1) (t.lk (M.val i β (some p)) l)
  inj_msg : ∀ i β β', M.msg β i = M.msg β' i → M.val i β none = M.val i β' none
  inj_col : ∀ ρ β ρ' β', M.Check ρ β → M.Check ρ' β' → ∀ i < M.rd (M.pt ρ 0), M.pt ρ i = M.pt ρ' i →
    ∀ p ∈ M.pos ρ β i, p ∈ M.pos ρ' β' i →
    (∀ l ≤ t.len (M.pt ρ i) p, t.lk (M.val i β (some p)) l = t.lk (M.val i β' (some p)) l) →
    M.val i β (some p) = M.val i β' (some p)
def hash (l : ℕ) : M.Msg → M.Dig := if l = 0 then M.hdg else t.htr
/-- The chains of round i with measured point z. -/
def chains (i : ℕ) (z : M.Pt) : Chains (Option M.Pos) M.Vv M.Msg M.Dig where
  lk := t.lk
  len p := p.elim 1 fun p => min (t.len z p) (t.lb i) + 1
  d0 _ := M.dig z
  sel p := p.elim (fun _ _ => M.dig z) (t.sel z)
end Tree

/-- Accuracies and parameters of the Fills. -/
structure FP (M : Data) where
  (ζ ζ' ν : ℝ)
  Jmax : ℕ
  acc : M.Item → ℕ → ℝ
  (N N' : ℕ → ℝ)
  (J n C : M.Item → ℕ → ℕ)
open Classical in
structure FP.Hyp {M : Data} (Φ : FP M) : Prop where
  pos : ∀ ρ β i, ((M.pos ρ β i).card + 1 : ℝ) ≤ Φ.N' i
  pl : ∀ i, ((M.pl i).card + 1 : ℝ) ≤ Φ.N i
  par : ∀ u i, FillPar Φ.ν (Φ.acc u i) (Φ.N i) (Φ.N' i) (Φ.J u i) (Φ.n u i) (Φ.C u i)
  J : ∀ u i, Φ.J u i ≤ Φ.Jmax
  sum : ∀ u, ∑ i ∈ range (M.rd u.1), Φ.acc u i ≤ if M.node u.1 then Φ.ζ' else Φ.ζ
  ζ0 : 0 ≤ Φ.ζ
  ζ0' : 0 ≤ Φ.ζ'
/-- The kind of run: with or without the own read, and an energy K u added to every H_i. -/
structure Mode (M : Data) where
  o : Prop
  K : M.Item → M.Hs →ₗ[ℂ] M.Hs
structure Mode.Ok {M : Data} (md : Mode M) (P : Par M) (ν : ℝ) : Prop where
  pos : ∀ u i tb, Pos ((P.run md.o u).H i tb + md.K u)
  le : ∀ u i tb x, ev ((P.run md.o u).H i tb + md.K u) x ≤ ν * ‖x‖ ^ 2
  cP : ∀ u, pj (M.hasI u) * md.K u = md.K u * pj (M.hasI u)
  cN : ∀ u, ∀ i < M.rd u.1, ∀ m, pj (Par.nP u i m) * md.K u = md.K u * pj (Par.nP u i m)
/-- A program that ends by measuring an item. -/
structure Prior {M : Data} (p₀ : Prog M.Hs M.Hs M.Item) : Prop where
  wt : ∀ x, p₀.wt x ≤ ‖x‖ ^ 2
  on : ∀ k x, pj (M.hasI (p₀.out k)) (p₀.K k x) = p₀.K k x

namespace Par
open Classical
variable {M : Data} [Fintype M.Msg] {P : Par M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (t : Tree M) (md : Mode M)
set_option synthInstance.maxSize 1024
/-- The supply of round i. -/
def supply (o : Prop) (u : M.Item) (i : ℕ) (tb : ℕ → Tb M) (ms : ℕ → Ms M) :
    Supply M.Hs P.F1 (Sup M) (Option M.Pos) M.Vv where
  J := P.J u
  V := P.V
  s := (P.run o u).sup i tb ms
  pl := places M i
  opens := opens i
  val ω := M.val i (bodyS ω)
  con := hP.J_con h u
  orth := hP.V_orth
  sub ω := insert_subset_insert _ (image_subset_image (h.pos_sub _ _ _))
def fill (u : M.Item) (i : ℕ) (tb : ℕ → Tb M) (ms : ℕ → Ms M) : Prog M.Hs M.Hs (Tb M) :=
  (supply hP h md.o u i tb ms).Fill ((P.run md.o u).H i tb + md.K u) Φ.ν (Φ.acc u i) (Φ.N' i) (Φ.J u i) (Φ.n u i) (Φ.C u i)
/-- The first i rounds of the run for u, and the whole run. -/
def upto (u : M.Item) (i : ℕ) : Prog M.Hs M.Hs ((ℕ → Tb M) × (ℕ → Ms M)) :=
  (P.run md.o u).prog (fill hP h Φ md u) i 0 (fun _ _ => none) fun _ => (.inl u.1, (h.ok_ne u.1).choose)
def whole (u : M.Item) := upto hP h Φ md u (M.rd u.1)
def fgame (u : M.Item) (i j l : ℕ) : Game M.Hs (Reg (Tb M) P.F1) M.Msg M.Dig :=
  if i < M.rd u.1 ∧ j < Φ.J u i then (upto hP h Φ md u i).bind fun s =>
    (supply hP h md.o u i s.1 s.2).FGame (t.chains i (cur u s.2 i)) ((P.run md.o u).H i s.1 + md.K u) Φ.ν (Φ.acc u i)
      (Φ.N i) (Φ.N' i) (Φ.J u i) (Φ.n u i) (Φ.C u i) j l
  else Prog.stop
variable (p₀ : Prog M.Hs M.Hs M.Item)
/-- The game for round i, epoch j and link l, and the collision finder, after p₀. -/
def fillG (i j l : ℕ) : Game M.Hs (Reg (Tb M) P.F1) M.Msg M.Dig := p₀.bind fun u => fgame hP h Φ t md u i j l
def finder : Prog M.Hs P.F1 ((ℕ → Tb M) × Sup M) :=
  p₀.bind fun u => (whole hP h Φ md u).bind fun s => Prog.meas (fun ω => (s.1, ω)) fun ω => P.V ω ∘ₗ P.J u
/-- A link of an entry and the same link of the measured body collide under g. -/
def coll (g : M.Msg → M.Dig) (L : ℕ → ℕ → Prop) (o : (ℕ → Tb M) × Sup M) : Prop :=
  ∃ i < M.r, ∃ l, L i l ∧ ∃ p v, o.1 i p = some v ∧ t.lk v l ≠ t.lk (M.val i (bodyS o.2) p) l ∧
    g (t.lk v l) = g (t.lk (M.val i (bodyS o.2) p) l)
/-- The numbers bound the advantages of the programs of one run after p₀. -/
structure AdvF (φ : M.Hs) (Cdg Ctr Xdg Xtr : ℝ) : Prop where
  dg : ∀ i < M.r, ∀ j < Φ.Jmax, (fillG hP h Φ t md p₀ i j 0).adv φ ≤ Cdg
  tr : ∀ i < M.r, ∀ j < Φ.Jmax, ∀ l < t.lb i, (fillG hP h Φ t md p₀ i j (l + 1)).adv φ ≤ Ctr
  cdg : (finder hP h Φ md p₀).pr (coll t M.hdg fun _ l => l = 0) φ ≤ Xdg
  ctr : (finder hP h Φ md p₀).pr (coll t t.htr fun i l => 0 < l ∧ l ≤ t.lb i) φ ≤ Xtr
/-- Hash without its last term. -/
def HF (Cdg Ctr Xdg Xtr : ℝ) : ℝ := Φ.Jmax / 2 * (M.r * Cdg + (∑ i ∈ range M.r, t.lb i : ℕ) * Ctr) + Xdg + Xtr

theorem child_fst (l : M.Lab) : (M.child l).1 = M.pt (M.recL l) 0 := by cases l <;> rfl
theorem isChains (ht : t.Hyp) (o : Prop) (u : M.Item) {i : ℕ} (hi : i < M.rd u.1) (tb : ℕ → Tb M) (ms : ℕ → Ms M) :
    (supply hP h o u i tb ms).IsChains (t.chains i (cur u ms i)) t.hash (t.lb i + 1) := by
  have f : ∀ ω ∈ (supply hP h o u i tb ms).s, i < M.rd (M.pt (M.recL (labS ω)) 0) ∧
      M.Check (M.recL (labS ω)) (bodyS ω) ∧ M.pt (M.recL (labS ω)) i = cur u ms i := fun ω a => by
    have c : (P.run o u).cut i ms ω := (mem_filter.1 a).2
    exact ⟨by rwa [← child_fst, c.1], c.2⟩
  have mo : ∀ {ω : Sup M} {p}, some p ∈ opens i ω → p ∈ M.pos (M.recL (labS ω)) (bodyS ω) i := fun k => by
    simpa [opens] using k
  refine ⟨fun p hp => ?_, fun ω a p o l hl => ?_, fun ω a ω' a' p o o' e => ?_⟩
  · cases p with
    | none => exact Nat.le_add_left _ _
    | some p => exact Nat.succ_le_succ (min_le_right _ _)
  · obtain ⟨e0, ck, ei⟩ := f ω a
    have d := ht.dg _ _ ck i e0
    rw [ei] at d
    cases p with
    | none =>
      obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
      exact (congrArg M.hdg (ht.lk0 _)).trans d
    | some p =>
      cases l with
      | zero => exact (congrArg M.hdg ((ht.lk0 _).trans (ht.head _ _ ck i e0 p (mo o)))).trans d
      | succ l =>
        have := ht.tr _ _ ck i e0 p (mo o) l (by rw [ei]; exact (Nat.lt_of_succ_lt_succ hl).trans_le (min_le_left _ _))
        rw [ei] at this; exact this
  · cases p with
    | none => exact ht.inj_msg _ _ _ ((ht.lk0 _).symm.trans ((e 0 Nat.one_pos).trans (ht.lk0 _)))
    | some p =>
      obtain ⟨e0, ck, ei⟩ := f ω a
      have k := ht.len_le (M.pt (M.recL (labS ω)) i) p (by rw [h.lvl_pt _ _ e0]; exact h.pos_sub _ _ _ (mo o))
      rw [h.lvl_pt _ _ e0] at k
      exact ht.inj_col _ _ _ _ ck (f ω' a').2.1 i e0 (ei.trans (f ω' a').2.2.symm) p (mo o) (mo o')
        fun l hl => e l (Nat.lt_succ_of_le (le_min (ei ▸ hl) (hl.trans k)))
variable {Φ t md p₀} (hΦ : Φ.Hyp) (ok : md.Ok P Φ.ν)
include hΦ ok
theorem fill_spec (u : M.Item) (i : ℕ) (tb : ℕ → Tb M) (ms : ℕ → Ms M) :
    FillSpec ((P.run md.o u).H i tb + md.K u) (P.run md.o u).V ((P.run md.o u).sup i tb ms) ((P.run md.o u).full i)
      (Φ.acc u i) (fill hP h Φ md u i tb ms) fun x => 6 / 14.21 * ∑ j ∈ range (Φ.J u i),
        (supply hP h md.o u i tb ms).Gap ((P.run md.o u).H i tb + md.K u) Φ.ν (Φ.acc u i) (Φ.N i) (Φ.N' i) (Φ.J u i)
          (Φ.n u i) (Φ.C u i) j x :=
  (supply hP h md.o u i tb ms).Fill_spec (ok.pos u i tb) (ok.le u i tb) (hΦ.par u i)
    (le_trans (by exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)) (hΦ.pl i))
    fun ω _ => le_trans (by exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))
      (hΦ.pos (M.recL (labS ω)) (bodyS ω) i)
theorem upto_wt (u : M.Item) (i : ℕ) (x : M.Hs) : (upto hP h Φ md u i).wt x ≤ ‖x‖ ^ 2 :=
  Run.prog_wt (hP.run_ok h md.o u) (fun i tb ms => (fill_spec hP h hΦ ok u i tb ms).wt_le) _ _ _ _ x
theorem whole_inv {u : M.Item} {x : M.Hs} (hx : pj (M.hasI u) x = x) (a : (whole hP h Φ md u).H)
    (ne : (whole hP h Φ md u).K a x ≠ 0) :
    (whole hP h Φ md u).K a x ∈ (P.run md.o u).𝒦 (M.rd u.1) ((whole hP h Φ md u).out a).2 ∧
    ∀ k < M.rd u.1, ∀ p v, ((whole hP h Φ md u).out a).1 k p = some v →
      ∃ ω, (P.run md.o u).cut k ((whole hP h Φ md u).out a).2 ω ∧ p ∈ opens k ω ∧ M.val k (bodyS ω) p = v :=
  Run.prog_invK (hP.run_ok h md.o u) (ok.cP u) (ok.cN u) (fill_spec hP h hΦ ok u) (fun k tb ms => ∀ p v, tb p = some v →
      ∃ ω, (P.run md.o u).cut k ms ω ∧ p ∈ opens k ω ∧ M.val k (bodyS ω) p = v)
    (fun k i tb ms m ki a p v e => by simpa only [run, cur_update ms i m k ki] using a p v e)
    (fun i tb ms a x ne p v e => by
      obtain ⟨ω, k, k'⟩ := (supply hP h md.o u i tb ms).Fill_ent (ok.pos u i tb) (ok.le u i tb) (hΦ.par u i) a x ne p v e
      exact ⟨ω, (mem_filter.1 k).2, k'⟩)
    (M.rd u.1) 0 _ _ (Nat.zero_add _) x ⟨hx, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    (fun k hk => absurd hk (Nat.not_lt_zero k)) a ne
variable (hp : Prior p₀) (ht : t.Hyp)
include hp
theorem finder_wt (x : M.Hs) : (finder hP h Φ md p₀).wt x ≤ ‖x‖ ^ 2 := by
  simp only [finder, Prog.wt, Prog.ex_bind, Prog.ex_meas, comp_apply]
  exact le_trans (Prog.ex_mono _ _ fun u => le_trans (Prog.ex_mono _ _ fun a =>
    (hP.V_orth.sum_le _ _).trans (hP.J_con h _ _)) (upto_wt hP h hΦ ok _ _ _)) (hp.wt x)
include ht
theorem fillG_valid (i j l : ℕ) : (fillG hP h Φ t md p₀ i j l).Valid (t.hash l) :=
  Game.Valid.after _ hp.wt fun u => by
    rw [fgame]
    split_ifs with c
    · exact Game.Valid.after _ (upto_wt hP h hΦ ok u i) fun s => Supply.FGame_valid (isChains hP h t ht _ u c.1 _ _)
        (ok.pos u i _) (ok.le u i _) (hΦ.par u i) j l
    · exact Game.valid_stop _
theorem col_le (φ : M.Hs) : p₀.ex (fun u => (whole hP h Φ md u).ex fun s y => ev ((P.run md.o u).Vne s.1) y) φ
    ≤ (finder hP h Φ md p₀).pr (coll t M.hdg fun _ l => l = 0) φ
      + (finder hP h Φ md p₀).pr (coll t t.htr fun i l => 0 < l ∧ l ≤ t.lb i) φ := by
  simp only [finder, Prog.pr, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_plus, comp_apply]
  refine Prog.ex_mono _ _ fun k => Prog.ex_mono _ _ fun a => ?_
  by_cases y0 : (whole hP h Φ md (p₀.out k)).K a (p₀.K k φ) = 0
  · simp [y0]
  obtain ⟨mem, q⟩ := whole_inv hP h hΦ ok (hp.on k φ) a y0
  generalize p₀.K k φ = x at *
  generalize p₀.out k = u at *
  have o := hP.run_ok h md.o u
  generalize (whole hP h Φ md u).K a x = y at *
  generalize (whole hP h Φ md u).out a = s at *
  rw [Run.Vne, ev_sum, Run.cov, Finset.filter_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have e : ev ((P.run md.o u).V ω) y = ‖P.V ω (P.J u y)‖ ^ 2 := (ev_conj _ _ _).trans ((hP.V_orth.proj ω).ev_eq _)
  have n := sq_nonneg ‖P.V ω (P.J u y)‖
  by_cases z : (P.run md.o u).V ω y = 0
  · rw [← e, ev, z]; simp
  split_ifs with c c1 c2 c2 <;> try linarith
  exfalso
  refine c.2 fun k hk p op => ?_
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (c.1 k hk p op)
  obtain ⟨ω', cut', op', rfl⟩ := q k hk p v hv
  have cut : (P.run md.o u).cut k s.2 ω := by
    by_contra n; exact z (o.cut0 k hk s.2 y ⟨mem.1, fun j hj => mem.2 j (hj.trans hk)⟩ ω n)
  have ms : ∀ ω, (P.run md.o u).cut k s.2 ω → ω ∈ (supply hP h md.o u k (fun _ _ => some M.dflt) s.2).s := fun ω c =>
    mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun _ _ _ _ => Option.some_ne_none _⟩, c⟩
  by_contra ne
  have ic := isChains hP h t ht md.o u hk (fun _ _ => some M.dflt) s.2
  obtain ⟨l, hl, d1, d2⟩ := ic.collide (ms ω' cut') (ms ω cut) op' op fun e => ne (hv.trans (congrArg some e))
  have hl' := hl.trans_le (ic.len p ((supply hP h md.o u k (fun _ _ => some M.dflt) s.2).sub ω op))
  have kr : k < M.r := hk.trans_le (h.rd_le _)
  cases l with
  | zero => exact c1 ⟨k, kr, 0, rfl, p, _, hv, d1, d2⟩
  | succ l => exact c2 ⟨k, kr, l + 1, ⟨by omega, by omega⟩, p, _, hv, d1, d2⟩
/-- The potential argument for one run after p₀, with any final payment. -/
theorem level {φ : M.Hs} {Cdg Ctr Xdg Xtr : ℝ} (a : AdvF hP h Φ t md p₀ φ Cdg Ctr Xdg Xtr)
    (post : M.Item → (ℕ → Tb M) × (ℕ → Ms M) → M.Hs → ℝ)
    (base : ∀ u tb ms, ∀ x ∈ (P.run md.o u).𝒦 (M.rd u.1) ms,
      (if ∀ j < M.rd u.1, ¬ (P.run md.o u).bad j tb ms then ‖x‖ ^ 2 else 0)
        ≤ post u (tb, ms) x + ev ((P.run md.o u).Vne tb) x + ev ((P.run md.o u).H (M.rd u.1) tb + md.K u) x) :
    p₀.ex (fun u x => ‖x‖ ^ 2 - (whole hP h Φ md u).ex (post u) x - ev ((P.run md.o u).H 0 (fun _ _ => none) + md.K u) x
      - (if M.node u.1 then eta M.K P.C + Φ.ζ' else Φ.ζ) * ‖x‖ ^ 2) φ ≤ HF Φ t Cdg Ctr Xdg Xtr := by
  refine (Prog.ex_mono (g := fun u x => (whole hP h Φ md u).ex (fun s y => ev ((P.run md.o u).Vne s.1) y) x
    + 6 / 14.21 * ∑ j ∈ range Φ.Jmax, ∑ i ∈ range M.r, ∑ l ∈ range (t.lb i + 1),
      (fgame hP h Φ t md u i j l).diff x) _ _ fun k => ?_).trans ?_
  · have hx := hp.on k φ
    generalize p₀.K k φ = x at *
    generalize p₀.out k = u at *
    have c := Run.chainK (hP.run_ok h md.o u) (ok.cP u) (ok.cN u) (Φ.acc u) (fun i => (hΦ.par u i).ζ0.le)
      (fun i _ tb ms => fill_spec hP h hΦ ok u i tb ms) (fun s y => post u s y + ev ((P.run md.o u).Vne s.1) y) (base u)
      (M.rd u.1) 0 (fun _ _ => none) (fun _ => (.inl u.1, (h.ok_ne u.1).choose)) (Nat.zero_add _) x
      ⟨hx, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    rw [if_pos (fun j hj => absurd hj (Nat.not_lt_zero j)), Prog.ex_plus, Run.advT_sum] at c
    have e : ∑ j ∈ Ico 0 (P.run md.o u).r, (Φ.acc u j + (P.run md.o u).η j)
        ≤ if M.node u.1 then eta M.K P.C + Φ.ζ' else Φ.ζ := by
      have e0 := eta_nonneg h P.C
      rw [Finset.sum_add_distrib, ← Finset.range_eq_Ico]
      refine (add_le_add (hΦ.sum u) (sum_ite_le _ (md.o ∧ M.node u.1) (M.io u.1) e0)).trans ?_
      by_cases n : M.node u.1
      · rw [if_pos n, if_pos n]; split_ifs <;> linarith
      · rw [if_neg n, if_neg n, if_neg fun k => n k.2, add_zero]
    have g : ∑ i ∈ range (M.rd u.1), (upto hP h Φ md u i).ex (fun s y => 6 / 14.21 * ∑ j ∈ range (Φ.J u i),
        (supply hP h md.o u i s.1 s.2).Gap ((P.run md.o u).H i s.1 + md.K u) Φ.ν (Φ.acc u i) (Φ.N i) (Φ.N' i) (Φ.J u i)
          (Φ.n u i) (Φ.C u i) j y) x = 6 / 14.21 * ∑ j ∈ range Φ.Jmax, ∑ i ∈ range M.r, ∑ l ∈ range (t.lb i + 1),
        (fgame hP h Φ t md u i j l).diff x := by
      rw [Finset.sum_comm, ← Finset.sum_subset (range_subset_range.2 (h.rd_le u.1)) fun i _ hi => by
        simp [fgame, mt mem_range.2 hi, Game.diff_stop], Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_subset (range_subset_range.2 (hΦ.J u i)) fun j _ hj => by
        simp [fgame, mt mem_range.2 hj, Game.diff_stop], Prog.ex_cmul, Prog.ex_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      simp only [fgame, mem_range.1 hi, mem_range.1 hj, and_self, if_true, Game.diff_after, ← Prog.ex_sum,
        ← Supply.Gap_eq (isChains hP h t ht _ u (mem_range.1 hi) _ _) (hΦ.par u i)]
    have e' := mul_le_mul_of_nonneg_right e (sq_nonneg ‖x‖)
    simp only [whole, upto] at g ⊢
    linarith
  · rw [Prog.ex_plus, Prog.ex_cmul]
    simp only [Prog.ex_sum, ← Game.diff_after]
    have b : ∀ j ∈ range Φ.Jmax, ∑ i ∈ range M.r, ∑ l ∈ range (t.lb i + 1), (fillG hP h Φ t md p₀ i j l).adv φ
        ≤ M.r * Cdg + (∑ i ∈ range M.r, t.lb i : ℕ) * Ctr := fun j hj => by
      refine (Finset.sum_le_sum (g := fun i => Cdg + t.lb i * Ctr) fun i hi => ?_).trans
        (by simp [Finset.sum_add_distrib, Finset.sum_mul])
      rw [Finset.sum_range_succ', add_comm]
      exact add_le_add (a.dg i (mem_range.1 hi) j (mem_range.1 hj)) ((Finset.sum_le_card_nsmul _ _ Ctr fun l hl =>
        a.tr i (mem_range.1 hi) j (mem_range.1 hj) l (mem_range.1 hl)).trans (by rw [card_range, nsmul_eq_mul]))
    have b1 := Finset.sum_le_sum b
    have b2 : ∑ j ∈ range Φ.Jmax, ∑ i ∈ range M.r, ∑ l ∈ range (t.lb i + 1), (fillG hP h Φ t md p₀ i j l).diff φ
        ≤ ∑ j ∈ range Φ.Jmax, ∑ i ∈ range M.r, ∑ l ∈ range (t.lb i + 1), (fillG hP h Φ t md p₀ i j l).adv φ :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_abs_self _
    have b3 : 0 ≤ ∑ j ∈ range Φ.Jmax, ∑ i ∈ range M.r, ∑ l ∈ range (t.lb i + 1), (fillG hP h Φ t md p₀ i j l).adv φ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Finset.sum_const, card_range, nsmul_eq_mul] at b1
    have c := col_le hP h hΦ ok hp ht φ
    simp only [fillG] at b1 b2 b3
    rw [HF]
    linarith [a.cdg, a.ctr]
end Par

end QuantumRewinding.WideBottomModel
