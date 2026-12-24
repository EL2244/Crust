import QuantumRewinding.FillCollapsingGames
import QuantumRewinding.TestCalls
/-! The compiled argument and its main theorem.  Rounds are numbered from 0. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- A deterministic adaptive verifier: decide, or read position p of string i and go on. -/
inductive DTree (Pos Sym : Type)
  | leaf : Bool → DTree Pos Sym
  | ask : ℕ → Pos → (Sym → DTree Pos Sym) → DTree Pos Sym
namespace DTree
variable {Pos Sym : Type}
def run (f : ℕ → Pos → Sym) : DTree Pos Sym → Bool
  | leaf b => b
  | ask i p k => run f (k (f i p))
def reads (f : ℕ → Pos → Sym) (j : ℕ) (q : Pos) : DTree Pos Sym → Prop
  | leaf _ => False
  | ask i p k => (i = j ∧ p = q) ∨ reads f j q (k (f i p))
theorem run_congr {f g : ℕ → Pos → Sym} (t : DTree Pos Sym) (h : ∀ j q, t.reads f j q → g j q = f j q) :
    t.run g = t.run f := by
  induction t with
  | leaf b => rfl
  | ask i p k ih => rw [run, run, h i p (Or.inl ⟨rfl, rfl⟩)]; exact ih _ fun j q a => h j q (Or.inr a)
end DTree

/-- The compiled argument and a prover.  A transcript is a first message m₀ (instance and first root) and
ω = the challenge and the next message of each round. -/
structure Arg (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  (Ch Ms Pos Sym Vv Str Dg : Type)
  [fCh : Fintype Ch] [nCh : Nonempty Ch] [fMs : Fintype Ms] [fPos : Fintype Pos] [fVv : Fintype Vv] [fStr : Fintype Str]
  (r t k : ℕ)
  /-- positions of string i -/
  pl : ℕ → Finset Pos
  /-- the IOP verifier -/
  ver : Ms → (Fin r → Ch × Ms) → DTree Pos Sym
  h : Str → Dg
  root : Ms → Dg
  /-- links of a chain, their number, the digest selected from a link, the symbol, the default symbol -/
  lk : Vv → ℕ → Str
  len : Ms → ℕ → Pos → ℕ
  sel : Ms → ℕ → Pos → ℕ → Str → Dg
  sym : Ms → ℕ → Pos → Vv → Sym
  dflt : Sym
  /-- the opening of position p of string i that the transcript holds -/
  op : Ms → (Fin r → Ch × Ms) → ℕ → Pos → Vv
  /-- Kraus operators of the prover: U₀ and measuring m₀; U_(i+1) on the challenge and measuring the message -/
  K0 : Ms → E →ₗ[ℂ] E
  K : ℕ → Ms → (Fin r → Ch × Ms) → E →ₗ[ℂ] E
attribute [instance] Arg.fCh Arg.nCh Arg.fMs Arg.fPos Arg.fVv Arg.fStr

namespace Arg
open Classical
variable (A : Arg E)
abbrev Tr := Fin A.r → A.Ch × A.Ms
abbrev Tb := Bx A.Pos A.Vv
variable {A}
def upd (ω : A.Tr) (i : ℕ) (x : A.Ch × A.Ms) : A.Tr := fun j => if j.1 = i then x else ω j
/-- ω extends the first i rounds of σ. -/
def ext (i : ℕ) (σ ω : A.Tr) : Prop := ∀ j : Fin A.r, j.1 < i → ω j = σ j
/-- The root of string i. -/
def rt (m : A.Ms) (ω : A.Tr) : ℕ → A.Dg
  | 0 => A.root m
  | i + 1 => if h : i < A.r then A.root (ω ⟨i, h⟩).2 else A.root m
def chains (m : A.Ms) (ω : A.Tr) (i : ℕ) : Chains A.Pos A.Vv A.Str A.Dg :=
  { lk := A.lk, len := A.len m i, d0 := fun _ => rt m ω i, sel := A.sel m i }
/-- v is a chain for position p of string i. -/
def isChain (m : A.Ms) (ω : A.Tr) (i : ℕ) (p : A.Pos) (v : A.Vv) : Prop :=
  ∀ l < A.len m i p, A.h (A.lk v l) = (chains m ω i).dig p l (pf A.lk l v)
def syms (m : A.Ms) (ω : A.Tr) (i : ℕ) (p : A.Pos) : A.Sym := A.sym m i p (A.op m ω i p)
/-- The verifier of the argument. -/
def acc (m : A.Ms) (ω : A.Tr) : Prop :=
  (A.ver m ω).run (syms m ω) = true ∧ ∀ i p, (A.ver m ω).reads (syms m ω) i p → isChain m ω i p (A.op m ω i p)
variable (A)
/-- The same argument, whose verifier also demands the bit β of the transcript. -/
@[reducible] def only (β : A.Ms → A.Tr → Bool) : Arg E := { A with ver := fun m ω => if β m ω then A.ver m ω else .leaf false }
theorem only_acc (β : A.Ms → A.Tr → Bool) (m : A.Ms) (ω : A.Tr) : acc (A := A.only β) m ω ↔ β m ω = true ∧ acc m ω := by
  by_cases b : β m ω = true
  · simp only [acc, b, if_true, true_and]; rfl
  · simp [acc, b, DTree.run]
structure Hyp : Prop where
  reads : ∀ m ω f i p, (A.ver m ω).reads f i p → i < A.r ∧ p ∈ A.pl i
  card : ∀ m ω f i, (univ.filter fun p => (A.ver m ω).reads f i p).card ≤ A.t
  len : ∀ m i p, A.len m i p ≤ A.k
  canon : ∀ m ω ω' i p, (∀ l < A.len m i p, A.lk (A.op m ω i p) l = A.lk (A.op m ω' i p) l) →
    A.op m ω i p = A.op m ω' i p
  K0 : ∀ x, ∑ m, ‖A.K0 m x‖ ^ 2 = ‖x‖ ^ 2
  K : ∀ i < A.r, ∀ m σ ρ x, ∑ m', ‖A.K i m (upd σ i (ρ, m')) x‖ ^ 2 = ‖x‖ ^ 2
  loc : ∀ i m σ ω, ext (i + 1) σ ω → A.K i m ω = A.K i m σ
theorem Hyp.only {A : Arg E} (h : A.Hyp) (β : A.Ms → A.Tr → Bool) : (A.only β).Hyp :=
  { h with
    reads := fun m ω f i p a => by
      by_cases b : β m ω = true
      exacts [h.reads m ω f i p (by simpa only [b, if_true] using a), by simp [b, DTree.reads] at a]
    card := fun m ω f i => by
      by_cases b : β m ω = true
      exacts [by simpa only [b, if_true] using h.card m ω f i, by simp [b, DTree.reads]] }
/-- A uniform challenge and the prover's step. -/
def step (i : ℕ) (m : A.Ms) (ω : A.Tr) : E →ₗ[ℂ] E := (((√(Fintype.card A.Ch))⁻¹ : ℝ) : ℂ) • A.K i m ω
/-- n rounds from round i, along ω. -/
def rest (m : A.Ms) (ω : A.Tr) : ℕ → ℕ → E →ₗ[ℂ] E
  | 0, _ => 1
  | n + 1, i => rest m ω n (i + 1) ∘ₗ A.step i m ω
/-- Pr[P is accepted, 𝒢] on the initial state ψ. -/
def real (𝒢 : A.Ms → Prop) (ψ : E) : ℝ := ∑ m, ∑ ω, if 𝒢 m ∧ acc m ω then ‖A.rest m ω A.r 0 (A.K0 m ψ)‖ ^ 2 else 0
/-- Outcomes: first message, tables, transcript so far. -/
abbrev St := A.Ms × (ℕ → A.Tb) × A.Tr
variable {A}
def opens (m : A.Ms) (i : ℕ) (ω : A.Tr) : Finset A.Pos := univ.filter fun p => (A.ver m ω).reads (syms m ω) i p
/-- The ω in V_(<i). -/
def cov (i : ℕ) (s : A.St) : Finset A.Tr :=
  univ.filter fun ω => ext i s.2.2 ω ∧ acc s.1 ω ∧ ∀ j < i, ∀ p ∈ opens s.1 j ω, s.2.1 j p ≠ none

theorem ext_upd {i : ℕ} (hi : i < A.r) {σ ω : A.Tr} {x : A.Ch × A.Ms} :
    ext (i + 1) (upd σ i x) ω ↔ ext i σ ω ∧ ω ⟨i, hi⟩ = x :=
  ⟨fun h => ⟨fun j hj => by rw [h j (by omega), upd, if_neg hj.ne], by rw [h ⟨i, hi⟩ (Nat.lt_succ_self i), upd, if_pos rfl]⟩,
    fun h j hj => by
      rw [upd]; split_ifs with e
      · rw [← h.2]; exact congrArg ω (Fin.ext e)
      · exact h.1 j (by omega)⟩
theorem ext_top {σ ω : A.Tr} {i : ℕ} (hi : A.r ≤ i) : ext i σ ω ↔ ω = σ :=
  ⟨fun h => funext fun j => h j (j.2.trans_le hi), fun h j _ => by rw [h]⟩
theorem rt_ext {i j : ℕ} (ji : j ≤ i) (m : A.Ms) {σ ω : A.Tr} (h : ext i σ ω) : chains m ω j = chains m σ j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [chains, rt]
    split_ifs with c
    · rw [h ⟨j, c⟩ ji]
    · rfl
variable (h : A.Hyp)
include h
theorem Hyp.split {i : ℕ} (hi : i < A.r) (m : A.Ms) (σ : A.Tr) (Q : A.Tr → Prop) [DecidablePred Q] (x : E) :
    ∑ ω ∈ univ.filter fun ω => ext i σ ω ∧ Q ω, ‖A.rest m ω (A.r - i) i x‖ ^ 2
      = ∑ y, ∑ ω ∈ univ.filter fun ω => ext (i + 1) (upd σ i y) ω ∧ Q ω,
        ‖A.rest m ω (A.r - (i + 1)) (i + 1) (A.step i m (upd σ i y) x)‖ ^ 2 := by
  rw [← Finset.sum_fiberwise _ fun ω : A.Tr => ω ⟨i, hi⟩, show A.r - i = A.r - (i + 1) + 1 by omega]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr (by ext ω; simp only [mem_filter, ext_upd hi]; tauto)
    fun ω hω => ?_
  rw [rest, comp_apply, step, step, h.loc i m _ ω (mem_filter.1 hω).2.1]
theorem Hyp.step_wt {i : ℕ} (hi : i < A.r) (m : A.Ms) (σ : A.Tr) (x : E) :
    ∑ y, ‖A.step i m (upd σ i y) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have c : (Fintype.card A.Ch : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_prod_type, step, LinearMap.smul_apply, nsmul, ← Finset.mul_sum, h.K i hi, inv_sqrt_sq,
    Finset.sum_const, card_univ, nsmul_eq_mul]
  field_simp
theorem Hyp.tot (m : A.Ms) (n : ℕ) : ∀ i σ x, A.r - i = n →
    ∑ ω ∈ univ.filter fun ω => ext i σ ω ∧ True, ‖A.rest m ω (A.r - i) i x‖ ^ 2 = ‖x‖ ^ 2 := by
  induction n with
  | zero =>
    intro i σ x e
    rw [e, Finset.sum_eq_single σ (fun ω a ne => absurd ((ext_top (by omega)).1 (mem_filter.1 a).2.1) ne)
      (fun a => (a (mem_filter.2 ⟨mem_univ _, fun _ _ => rfl, trivial⟩)).elim)]
    rfl
  | succ n ih =>
    intro i σ x e
    rw [h.split (i := i) (by omega) m σ fun _ => True, ← h.step_wt (i := i) (by omega) m σ x]
    exact Finset.sum_congr rfl fun y _ => ih _ _ _ (by omega)
/-- The supply of round i: ι_i runs the rest of the interaction coherently, V_ω = |ω⟩⟨ω|. -/
def supply (i : ℕ) (s : A.St) : Supply E (Reg A.Tr E) A.Tr A.Pos A.Vv where
  J := col fun ω => if ext i s.2.2 ω then A.rest s.1 ω (A.r - i) i else 0
  V ω := blk fun ω' => if ω' = ω then 1 else 0
  s := cov i s
  pl := A.pl i
  opens := opens s.1 i
  val ω := A.op s.1 ω i
  con x := by
    rw [col_norm, ← h.tot s.1 _ i s.2.2 x rfl, Finset.sum_filter]
    exact le_of_eq (Finset.sum_congr rfl fun ω _ => by by_cases e : ext i s.2.2 ω <;> simp [e])
  orth := ⟨fun ω => blk_proj fun _ => Proj.one.ite _, fun ω ω' ne => by
    rw [blk_mul]
    refine (congrArg blk (funext fun x => ?_)).trans blk_zero
    split_ifs with a b
    · exact absurd (a.symm.trans b) ne
    all_goals simp⟩
  sub ω p hp := (h.reads _ _ _ _ _ (mem_filter.1 hp).2).2
theorem ev_Vc (i : ℕ) (s : A.St) {u : Finset A.Tr} (hu : ∀ ω ∈ u, ext i s.2.2 ω) (x : E) :
    ev (∑ ω ∈ u, (supply h i s).Vc ω) x = ∑ ω ∈ u, ‖A.rest s.1 ω (A.r - i) i x‖ ^ 2 := by
  rw [ev_sum]
  refine Finset.sum_congr rfl fun ω a => ?_
  rw [Supply.Vc, ev_conj]
  simp only [supply]
  rw [ev_blk, Finset.sum_eq_single ω (fun ω' _ ne => by rw [if_neg ne, ev_zero]) (by simp), if_pos rfl, ev_one, col_ap,
    if_pos (hu ω a)]

variable (ζ : ℝ) (J C : ℕ) (n : ℕ → ℕ)
/-- Fill of round i, with H = 0 and accuracy ζ/r. -/
def fin (i : ℕ) (s : A.St) : FillIn E (Reg A.Tr E) A.Tr A.Pos A.Vv A.Str A.Dg :=
  { S := supply h i s, ch := chains s.1 s.2.2 i, H := 0, ν := 0, ζ := ζ / A.r, N := (A.pl i).card, N' := min A.t (A.pl i).card,
    J := J, n := n i, C := C }
/-- The first i rounds of P': Fill, which fixes the string, then a uniform challenge and the next message. -/
def pre : ℕ → Prog E E A.St
  | 0 => Prog.meas (fun m => (m, fun _ _ => none, fun _ => (Classical.arbitrary _, m))) A.K0
  | i + 1 => (pre i).bind fun s => (fin h ζ J C n i s).gfill.bind fun tb =>
      Prog.meas (fun y => (s.1, Function.update s.2.1 i tb, upd s.2.2 i y)) fun y => A.step i s.1 (upd s.2.2 i y)
/-- The game of round i, epoch j and link l on this supply; Arg.cgame also records the verifier's decision. -/
def game (i j l : ℕ) : Game E (Reg Bool (Reg A.Tb (Reg A.Tr E))) A.Str A.Dg :=
  (pre h ζ J C n i).bind fun s => (fin h ζ J C n i s).ggame j l
omit h in
/-- The IOP verifier accepts the strings of recorded symbols. -/
def iop (s : A.St) : Prop := (A.ver s.1 s.2.2).run (fun i p => (s.2.1 i p).elim A.dflt (A.sym s.1 i p)) = true
omit h in
/-- An entry and an opening of the final transcript hold a collision. -/
def coll (s : A.St) : Prop := ∃ i p v l, (s.2.1 i p = some v ∧ l < A.len s.1 i p ∧ acc s.1 s.2.2 ∧ (A.ver s.1 s.2.2).reads (syms s.1 s.2.2) i p) ∧
  A.lk v l ≠ A.lk (A.op s.1 s.2.2 i p) l ∧ A.h (A.lk v l) = A.h (A.lk (A.op s.1 s.2.2 i p) l)
variable {ζ J C n} (par : ∀ i < A.r, GPar 0 (ζ / A.r) (A.pl i).card (min A.t (A.pl i).card) J (n i) C)
include par
theorem fin_ok {i : ℕ} (hi : i < A.r) (s : A.St) : (fin h ζ J C n i s).GOk (fun _ => A.h) A.k where
  pos := Pos.zero
  le x := by simp [fin]
  par := par i hi
  places := le_rfl
  opens ω _ := le_min (Nat.cast_le.2 (h.card _ _ _ _)) (Nat.cast_le.2 (Finset.card_le_card ((supply h i s).sub ω)))
  chains := ⟨fun p _ => h.len _ i p, fun ω a p o l hl => by
      have a := (mem_filter.1 a).2
      have := a.2.1.2 i p (mem_filter.1 o).2 l hl
      rwa [rt_ext le_rfl _ a.1] at this, fun ω _ ω' _ p _ _ => h.canon _ ω ω' i p⟩
theorem pre_wt : ∀ i ≤ A.r, ∀ ψ, (pre h ζ J C n i).wt ψ ≤ ‖ψ‖ ^ 2
  | 0, _, ψ => (h.K0 ψ).le
  | i + 1, hi, ψ => by
    refine le_trans ?_ (pre_wt i (by omega) ψ)
    simp only [pre, Prog.wt, Prog.ex_bind, Prog.ex_meas, h.step_wt hi]
    exact Prog.ex_mono _ _ fun a => (fin_ok h par hi _).wt _
theorem pre_ent (ψ : E) : ∀ i ≤ A.r, ∀ a, (pre h ζ J C n i).K a ψ ≠ 0 → ∀ j < i, ∀ p v,
    ((pre h ζ J C n i).out a).2.1 j p = some v →
      isChain ((pre h ζ J C n i).out a).1 ((pre h ζ J C n i).out a).2.2 j p v ∧ ∃ ω, A.op ((pre h ζ J C n i).out a).1 ω j p = v
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | i + 1, hi, ⟨a, b, y⟩, ne, j, hj => by
    intro p v e
    have ih := pre_ent ψ i (by omega) a
    let s := (pre h ζ J C n i).out a
    have ne1 : (fin h ζ J C n i s).gfill.K b ((pre h ζ J C n i).K a ψ) ≠ 0 := fun z =>
      ne ((congrArg (A.step i s.1 (upd s.2.2 i y)) z).trans (map_zero _))
    have x : ext i s.2.2 (upd s.2.2 i y) := fun j hj => if_neg hj.ne
    change Function.update s.2.1 i ((fin h ζ J C n i s).gfill.out b) j p = some v at e
    change isChain s.1 (upd s.2.2 i y) j p v ∧ _
    rw [isChain, rt_ext (Nat.le_of_lt_succ hj) _ x]
    by_cases c : j = i
    · subst c
      rw [Function.update_self] at e
      obtain ⟨ω, a, o, rfl⟩ := (fin_ok h par hi s).ent b _ ne1 p v e
      exact ⟨(fin_ok h par hi s).chains.link ω a p o, ω, rfl⟩
    · rw [Function.update_of_ne c] at e
      exact ih (fun z => ne1 (by rw [z, map_zero])) j (by omega) p v e
omit par in
/-- The mean of 1_𝒢 ι_i†V_(<i)ι_i before Fill i. -/
def val (ζ : ℝ) (J C : ℕ) (n : ℕ → ℕ) (𝒢 : A.Ms → Prop) (ψ : E) (i : ℕ) : ℝ := (pre h ζ J C n i).ex
  (fun s x => if 𝒢 s.1 then ∑ ω ∈ cov i s, ‖A.rest s.1 ω (A.r - i) i x‖ ^ 2 else 0) ψ
theorem val_step (𝒢 : A.Ms → Prop) {ψ : E} (hψ : ‖ψ‖ = 1) {i : ℕ} (hi : i < A.r) :
    val h ζ J C n 𝒢 ψ i ≤ val h ζ J C n 𝒢 ψ (i + 1)
      + (ζ / A.r + 0.461 * ∑ j ∈ range J, ∑ l ∈ range A.k, Game.diff (game h ζ J C n i j l) ψ) := by
  have g := FillIn.fill_lemma_signed (pre h ζ J C n i) ψ (by simpa [hψ] using pre_wt h par i hi.le ψ) (fin h ζ J C n i)
    (fin_ok h par hi) (par i hi).ζ0.le (fun _ => ⟨rfl, rfl⟩) fun s => 𝒢 s.1
  rw [← sub_le_iff_le_add', ← Prog.ex_minus] at g
  rw [← sub_le_iff_le_add']
  refine le_of_eq_of_le ?_ g
  simp only [val, pre, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_minus]
  congr 1; funext s x
  split_ifs
  swap; · simp
  have e : ∀ tb y, ev (∑ ω ∈ (fin h ζ J C n i s).S.s.filter ((fin h ζ J C n i s).S.full tb),
      (fin h ζ J C n i s).S.Vc ω) y = ∑ z, ∑ ω ∈ cov (i + 1) (s.1, Function.update s.2.1 i tb, upd s.2.2 i z),
        ‖A.rest s.1 ω (A.r - (i + 1)) (i + 1) (A.step i s.1 (upd s.2.2 i z) y)‖ ^ 2 := fun tb y => by
    refine (ev_Vc h i s (fun ω a => (mem_filter.1 (mem_filter.1 a).1).2.1) y).trans (Eq.trans ?_ ((h.split hi s.1 s.2.2
      (fun ω => acc s.1 ω ∧ ∀ j < i + 1, ∀ p ∈ opens s.1 j ω, Function.update s.2.1 i tb j p ≠ none) y).trans ?_))
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      refine (@mem_filter _ _ (_) _ _).trans ?_
      simp only [fin, supply, cov, Supply.full, mem_filter, mem_univ, true_and, Nat.forall_lt_succ_right,
        Function.update_self, and_assoc]
      exact and_congr_right' (and_congr_right' (and_congr_left'
        (forall₂_congr fun j hj => by rw [Function.update_of_ne hj.ne])))
    · refine Finset.sum_congr rfl fun z _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext ω; simp only [cov, mem_filter]
  have e0 : ev (∑ ω ∈ (fin h ζ J C n i s).S.s, (fin h ζ J C n i s).S.Vc ω) x = _ :=
    ev_Vc h i s (u := cov i s) (fun ω a => (mem_filter.1 a).2.1) x
  simp only [ev_add, ev_sub, ev_one, e, e0, show (fin h ζ J C n i s).H = 0 from rfl, ev_zero, zero_add, Prog.ex_minus,
    Prog.wt]
  ring
/-- The main theorem, with the signed advantages. -/
theorem main_signed_bound (hr : 0 < A.r) (𝒢 : A.Ms → Prop) {ψ : E} (hψ : ‖ψ‖ = 1) :
    A.real 𝒢 ψ - ζ - 0.461 * (∑ i ∈ range A.r, ∑ j ∈ range J, ∑ l ∈ range A.k, Game.diff (game h ζ J C n i j l) ψ)
      - (pre h ζ J C n A.r).pr coll ψ ≤ (pre h ζ J C n A.r).pr (fun s => (iop s ∧ acc s.1 s.2.2) ∧ 𝒢 s.1) ψ := by
  have a : ∀ i ≤ A.r, val h ζ J C n 𝒢 ψ 0 ≤ val h ζ J C n 𝒢 ψ i + (i * (ζ / A.r)
      + 0.461 * ∑ i ∈ range i, ∑ j ∈ range J, ∑ l ∈ range A.k, Game.diff (game h ζ J C n i j l) ψ) := fun i hi => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := val_step h par 𝒢 hψ hi; have := ih (by omega); rw [Finset.sum_range_succ]; push_cast; linarith
  have a := a A.r le_rfl
  have r0 : (A.r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_div_cancel₀ _ r0] at a
  have b : val h ζ J C n 𝒢 ψ 0 = A.real 𝒢 ψ := by
    simp only [val, pre, Prog.ex_meas, real, cov, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases g : 𝒢 m <;> simp [g, ext]
  have c : val h ζ J C n 𝒢 ψ A.r
      ≤ (pre h ζ J C n A.r).pr (fun s => (iop s ∧ acc s.1 s.2.2) ∧ 𝒢 s.1) ψ + (pre h ζ J C n A.r).pr coll ψ := by
    rw [Prog.pr, Prog.pr, ← Prog.ex_plus]
    refine Prog.ex_mono _ _ fun i => ?_
    have en := pre_ent h par ψ A.r le_rfl i
    generalize (pre h ζ J C n A.r).K i ψ = x at *
    generalize (pre h ζ J C n A.r).out i = s at *
    have x0 := sq_nonneg ‖x‖
    by_cases z : x = 0
    · simp [z]
    by_cases m : 𝒢 s.1 ∧ s.2.2 ∈ cov A.r s
    · rw [if_pos m.1, Finset.sum_eq_single_of_mem _ m.2 fun ω a ne =>
        absurd ((ext_top le_rfl).1 (mem_filter.1 a).2.1) ne, Nat.sub_self]
      show ‖x‖ ^ 2 ≤ _
      by_cases cl : coll s
      · rw [if_pos cl]; split_ifs <;> linarith
      obtain ⟨-, -, ac, fu⟩ := mem_filter.1 m.2
      suffices io : iop s by rw [if_neg cl, add_zero, if_pos ⟨⟨io, ac⟩, m.1⟩]
      refine (DTree.run_congr _ fun j p rd => ?_).trans ac.1
      have jr := (h.reads _ _ _ _ _ rd).1
      obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 (fu j jr p (mem_filter.2 ⟨mem_univ _, rd⟩))
      obtain ⟨c1, ω, rfl⟩ := en z j jr p v e
      suffices q : A.op s.1 s.2.2 j p = A.op s.1 ω j p by rw [e, syms, q]; rfl
      refine h.canon _ _ _ j p fun l hl => ?_
      induction l using Nat.strong_induction_on with
      | _ l ih =>
        by_contra ne
        refine cl ⟨j, p, _, l, ⟨e, hl, ac, rd⟩, Ne.symm ne, ?_⟩
        rw [c1 l hl, ac.2 j p rd l hl]
        congr 1; funext i; exact (ih i i.2 (i.2.trans hl)).symm
    · refine le_trans (le_of_eq ?_) (show (0 : ℝ) ≤ _ by split_ifs <;> linarith)
      split_ifs with g
      · exact Finset.sum_eq_zero fun ω a => absurd ⟨g, (ext_top le_rfl).1 (mem_filter.1 a).2.1 ▸ a⟩ m
      · rfl
  linarith
end Arg

theorem signed_sum {r J k : ℕ} {Clp : ℝ} (c0 : 0 ≤ Clp) (d : ℕ → ℕ → ℕ → ℝ) (h : ∀ i < r, ∀ j < J, ∀ l < k, d i j l ≤ Clp) :
    0.461 * ∑ i ∈ range r, ∑ j ∈ range J, ∑ l ∈ range k, d i j l ≤ 1 / 2 * J * r * k * Clp := by
  have a := Finset.sum_le_sum fun i (hi : i ∈ range r) => Finset.sum_le_sum fun j (hj : j ∈ range J) =>
    Finset.sum_le_sum fun l (hl : l ∈ range k) => h i (mem_range.1 hi) j (mem_range.1 hj) l (mem_range.1 hl)
  simp only [Finset.sum_const, card_range, nsmul_eq_mul] at a
  have : 0 ≤ (r : ℝ) * (J * (k * Clp)) := by positivity
  linarith
open Classical in
/-- The challenge of round i is uniform given all outcomes and table i. -/
theorem legal (A : Arg E) (h : A.Hyp) {ζ : ℝ} {J C : ℕ} {n : ℕ → ℕ} {i : ℕ} (hi : i < A.r)
    (Q : A.St → A.Tb → A.Ch → Prop) (R : A.St → Prop)
    (hR : ∀ s tb ρ m', R (s.1, Function.update s.2.1 i tb, Arg.upd s.2.2 i (ρ, m')) ↔ Q s tb ρ) (ψ : E) :
    (Arg.pre h ζ J C n (i + 1)).pr R ψ = (Arg.pre h ζ J C n i).ex (fun s x => (Arg.fin h ζ J C n i s).gfill.ex
      (fun tb y => ((univ.filter (Q s tb)).card / Fintype.card A.Ch) * ‖y‖ ^ 2) x) ψ := by
  simp only [Prog.pr, Arg.pre, Prog.ex_bind, Prog.ex_meas, Fintype.sum_prod_type, hR]
  congr 1; funext s x; congr 1; funext tb y
  have : ∀ ρ, (∑ m', if Q s tb ρ then ‖A.step i s.1 (Arg.upd s.2.2 i (ρ, m')) y‖ ^ 2 else 0)
      = if Q s tb ρ then (Fintype.card A.Ch : ℝ)⁻¹ * ‖y‖ ^ 2 else 0 := fun ρ => by
    split_ifs
    · simp only [Arg.step, LinearMap.smul_apply, nsmul, ← Finset.mul_sum, h.K i hi, inv_sqrt_sq]
    · simp
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
/-- The Test inside the games has its call count: (tpar τ).2 − 1 ≤ 1 + 3/√τ. -/
theorem tpar_calls {τ : ℝ} (hτ : 0 < τ) : ((tpar τ).2 : ℝ) - 1 ≤ 1 + 3 / √τ := by
  classical
  obtain ⟨μ, n, p, c⟩ := test_calls hτ
  obtain ⟨n0, a0, a1, a2, -⟩ := (test_param hτ).choose_spec
  have e : (test_param hτ).choose = μ := by
    have := p.eq; have := p.pos; have := p.lt
    generalize (test_param hτ).choose = x at *
    have z : (x - μ) * (x * μ - 1) = 0 := by
      have : μ * (1 - x) ^ 2 = x * (1 - μ) ^ 2 := by rw [a2, p.eq]; ring
      nlinarith
    rcases mul_eq_zero.1 z with z | z
    · linarith
    · nlinarith
  have : (tpar τ).2 ≤ n := by
    rw [tpar, dif_pos hτ]
    exact Nat.find_min' _ ⟨a0, a1, a2, e ▸ p.small⟩
  have : ((tpar τ).2 : ℝ) ≤ n := by exact_mod_cast this
  linarith

end QuantumRewinding
