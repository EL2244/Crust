import QuantumRewinding.FillCallCounts
/-! Interactive oracle proofs, their soundness, and their compilation with Merkle trees: Kilian's protocol for one
round and interactive BCS for several. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A public-coin IOP with r rounds.  String i has ℓ i ≤ N positions.  The verifier is a decision tree chosen by the
instance and the challenges alone, and reads at most t positions of each string. -/
structure IOP where
  (X Ch Sym : Type)
  [fX : Fintype X] [fCh : Fintype Ch] [iCh : Inhabited Ch] [fSym : Fintype Sym] [iSym : Inhabited Sym]
  (r t N : ℕ)
  ℓ : ℕ → ℕ
  ver : X → (Fin r → Ch) → DTree (Fin N) Sym
  r1 : 1 ≤ r
  t1 : 1 ≤ t
  len : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ N
  reads : ∀ x ρ f i p, (ver x ρ).reads f i p → i < r ∧ p.1 < ℓ i
  card : ∀ x ρ f i, (univ.filter fun p => (ver x ρ).reads f i p).card ≤ t
attribute [instance] IOP.fX IOP.fCh IOP.iCh IOP.fSym IOP.iSym

namespace IOP
variable (I : IOP)
abbrev Coins := Fin I.r → I.Ch
abbrev Strs := ℕ → Fin I.N → I.Sym
/-- An IOP prover: string i depends only on the challenges before round i. -/
def Causal (F : I.Coins → I.Strs) : Prop :=
  ∀ i ρ ρ', (∀ j : Fin I.r, j.1 < i → ρ j = ρ' j) → F ρ i = F ρ' i
/-- The probability over the challenges that the strings F and the challenges satisfy Q. -/
def prob (Q : I.Strs → I.Coins → Prop) (F : I.Coins → I.Strs) : ℝ :=
  (univ.filter fun ρ => Q (F ρ) ρ).card / (Fintype.card I.Ch : ℝ) ^ I.r
/-- The probability that the verifier accepts. -/
def acc (x : I.X) : (I.Coins → I.Strs) → ℝ := I.prob fun f ρ => (I.ver x ρ).run f = true
/-- Soundness error ε for the language L. -/
def Sound (L : I.X → Prop) (ε : ℝ) : Prop := ∀ x, ¬ L x → ∀ F, I.Causal F → I.acc x F ≤ ε
/-- Straight-line knowledge error κ: ext reads the instance, the strings and the challenges. -/
def Knows {W : Type} (Rel : I.X → W → Prop) (ext : I.X → I.Strs → I.Coins → W) (κ : ℝ) : Prop :=
  ∀ x F, I.Causal F → I.prob (fun f ρ => (I.ver x ρ).run f = true ∧ ¬ Rel x (ext x f ρ)) F ≤ κ

/-- The depth of the tree of string i. -/
def depth (i : ℕ) : ℕ := Nat.clog 2 (I.ℓ i)
/-- The largest number of links in an opening. -/
def links : ℕ := Nat.clog 2 I.N + 1
variable (Dg : Type)
/-- An opening: the preimages from the root down to the leaf. -/
abbrev Path := Fin I.links → Dg × Dg
/-- A message: instance, root, and t pairs of a position and its opening for each string.  The verifier reads the
instance in the first message, a root in each message but the last, and the openings in the last. -/
abbrev Msg := I.X × Dg × (Fin I.r → Fin I.t → Fin I.N × I.Path Dg)
abbrev Tr := Fin I.r → I.Ch × I.Msg Dg
variable [Fintype Dg] [Inhabited Dg] (E)
/-- A quantum prover for the compiled argument: one instrument for each message, which may depend on the transcript
up to the current challenge. -/
structure Prover where
  K0 : I.Msg Dg → E →ₗ[ℂ] E
  K : ℕ → I.Msg Dg → I.Tr Dg → E →ₗ[ℂ] E
  sum0 : ∀ x, ∑ m, ‖K0 m x‖ ^ 2 = ‖x‖ ^ 2
  sum : ∀ i < I.r, ∀ m (σ : I.Tr Dg) ρ x, ∑ m', ‖K i m (fun j => if j.1 = i then (ρ, m') else σ j) x‖ ^ 2 = ‖x‖ ^ 2
  loc : ∀ i m σ ω, (∀ j : Fin I.r, j.1 < i + 1 → ω j = σ j) → K i m ω = K i m σ
variable {I Dg E}
/-- The opening that the last message lists for position p of string i, cut to the depth of that tree. -/
def opening (ω : I.Tr Dg) (i : ℕ) (p : Fin I.N) : I.Path Dg := fun l =>
  if h : i < I.r ∧ l.1 ≤ I.depth i then
    ((List.ofFn ((ω ⟨I.r - 1, Nat.sub_lt I.r1 one_pos⟩).2.2.2 ⟨i, h.1⟩)).lookup p).getD default l
  else default
def link (v : I.Path Dg) (l : ℕ) : Dg × Dg := if h : l < I.links then v ⟨l, h⟩ else default
/-- The argument under the hash h.  Link l + 1 is a preimage of the left or right half of link l, by the bits of the
position from the top, and the last link holds the symbol. -/
def compile (h : Dg × Dg → Dg) (dec : Dg × Dg → I.Sym) (P : I.Prover E Dg) : Arg E where
  Ch := I.Ch
  Ms := I.Msg Dg
  Pos := Fin I.N
  Sym := I.Sym
  Vv := I.Path Dg
  Str := Dg × Dg
  Dg := Dg
  r := I.r
  t := I.t
  k := I.links
  pl i := univ.filter fun p => p.1 < I.ℓ i
  ver m ω := I.ver m.1 fun j => (ω j).1
  h := h
  root m := m.2.1
  lk := link
  len _ i _ := I.depth i + 1
  sel _ i p l a := if p.1.testBit (I.depth i - l) then a.2 else a.1
  sym _ i _ v := dec (link v (I.depth i))
  dflt := default
  op _ := opening
  K0 := P.K0
  K := P.K

theorem depth_lt (i : ℕ) : I.depth i < I.links := Nat.lt_succ_of_le (Nat.clog_mono_right 2 (I.len i).2)
variable (h : Dg × Dg → Dg) (dec : Dg × Dg → I.Sym)
theorem compile_hyp (P : I.Prover E Dg) : (compile h dec P).Hyp where
  reads m ω f i p a := ⟨(I.reads _ _ _ _ _ a).1, mem_filter.2 ⟨mem_univ _, (I.reads _ _ _ _ _ a).2⟩⟩
  card m ω f i := I.card m.1 (fun j => (ω j).1) f i
  len _ i _ := depth_lt i
  canon m ω ω' i p e := funext fun l => by
    by_cases c : l.1 ≤ I.depth i
    · simpa only [compile, link, dif_pos l.2] using e l.1 (Nat.lt_succ_of_le c)
    · simp only [compile, opening, c, and_false, dif_neg, not_false_eq_true]
  K0 := P.sum0
  K := P.sum
  loc := P.loc
theorem compile_card (P : I.Prover E Dg) (i : ℕ) : ((compile h dec P).pl i).card = I.ℓ i := by
  show (univ.filter fun p : Fin I.N => p.1 < I.ℓ i).card = _
  rw [Fin.card_filter_val_lt, min_eq_right (I.len i).2]

/-! Soundness of P'. -/
def put (ρ : I.Coins) (i : ℕ) (c : I.Ch) : I.Coins := fun j => if j.1 = i then c else ρ j
/-- The probability of x for the best prover, n rounds from round i. -/
def val (x : I.Strs → I.Coins → Prop) : ℕ → ℕ → I.Strs → I.Coins → ℝ
  | 0, _, f, ρ => if x f ρ then 1 else 0
  | n + 1, i, f, ρ => univ.sup' univ_nonempty fun g =>
      (∑ c, val x n (i + 1) (Function.update f i g) (put ρ i c)) / Fintype.card I.Ch
theorem val_strategy (x : I.Strs → I.Coins → Prop) (n : ℕ) : ∀ i f ρ₀, i + n = I.r → ∃ F, I.Causal F ∧ (∀ ρ, ∀ j < i, F ρ j = f j) ∧
    val x n i f ρ₀ * (Fintype.card I.Ch : ℝ) ^ n = (univ.filter fun ρ : I.Coins =>
      (∀ j : Fin I.r, j.1 < i → ρ j = ρ₀ j) ∧ x (F ρ) ρ).card := by
  induction n with
  | zero =>
    intro i f ρ₀ e
    refine ⟨fun _ => f, fun _ _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    have : ∀ ρ : I.Coins, (∀ j : Fin I.r, j.1 < i → ρ j = ρ₀ j) ↔ ρ = ρ₀ := fun ρ =>
      ⟨fun a => funext fun j => a j (by omega), fun a _ _ => by rw [a]⟩
    simp only [this, val, pow_zero, mul_one, filter_and, filter_eq', mem_univ, if_true]
    split_ifs with c
    · rw [singleton_inter_of_mem (by simpa using c)]; simp
    · rw [singleton_inter_of_notMem (by simpa using c)]; simp
  | succ n ih =>
    intro i f ρ₀ e
    have hi : i < I.r := by omega
    obtain ⟨g, -, hg⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin I.N → I.Sym)) fun g =>
      (∑ c, val x n (i + 1) (Function.update f i g) (put ρ₀ i c)) / Fintype.card I.Ch
    choose F c1 c2 c3 using fun c => ih (i + 1) (Function.update f i g) (put ρ₀ i c) (by omega)
    refine ⟨fun ρ => F (ρ ⟨i, hi⟩) ρ, fun j ρ ρ' a => ?_, fun ρ j hj => ?_, ?_⟩
    · by_cases c : j ≤ i
      · exact (c2 _ _ j (by omega)).trans (c2 _ _ j (by omega)).symm
      · show F _ ρ j = F _ ρ' j
        rw [a ⟨i, hi⟩ (not_le.1 c)]; exact c1 _ j ρ ρ' a
    · exact (c2 _ _ j (by omega)).trans (Function.update_of_ne hj.ne _ _)
    · have c0 : (Fintype.card I.Ch : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [val, hg, pow_succ', ← mul_assoc, div_mul_cancel₀ _ c0, sum_mul, card_eq_sum_card_fiberwise
        (f := fun ρ : I.Coins => ρ ⟨i, hi⟩) (t := univ) (fun _ _ => mem_univ _), Nat.cast_sum]
      refine sum_congr rfl fun c _ => (c3 c).trans ?_
      refine congrArg _ (congrArg Finset.card (Finset.ext fun ρ => ?_))
      simp only [mem_filter, mem_univ, true_and]
      unfold put
      constructor
      · rintro ⟨a, b⟩
        have k : ρ ⟨i, hi⟩ = c := (a ⟨i, hi⟩ (Nat.lt_succ_self i)).trans (if_pos rfl)
        exact ⟨⟨fun j hj => (a j (by omega)).trans (if_neg hj.ne), by rwa [k]⟩, k⟩
      · rintro ⟨⟨a, b⟩, rfl⟩
        refine ⟨fun j hj => ?_, b⟩
        split_ifs with k
        · exact congrArg ρ (Fin.ext k)
        · exact a j (by omega)
theorem val_le {ε : ℝ} {x : I.Strs → I.Coins → Prop} (s : ∀ F, I.Causal F → I.prob x F ≤ ε) (f ρ) : val x I.r 0 f ρ ≤ ε := by
  obtain ⟨F, c, -, e⟩ := val_strategy x I.r 0 f ρ (zero_add _)
  have c0 : (0 : ℝ) < (Fintype.card I.Ch : ℝ) ^ I.r := pow_pos (by exact_mod_cast Fintype.card_pos) _
  refine le_of_eq_of_le ?_ (s F c)
  rw [prob, eq_div_iff c0.ne', e]; simp
theorem val_step (x : I.Strs → I.Coins → Prop) (n i : ℕ) (f ρ g) : (∑ c, val x n (i + 1) (Function.update f i g) (put ρ i c))
    / Fintype.card I.Ch ≤ val x (n + 1) i f ρ := by rw [val]; exact le_sup'_of_le _ (mem_univ g) le_rfl
theorem val_nonneg (x : I.Strs → I.Coins → Prop) (n : ℕ) : ∀ i f ρ, 0 ≤ val x n i f ρ := by
  induction n with
  | zero => intro i f ρ; rw [val]; split_ifs <;> norm_num
  | succ n ih =>
    intro i f ρ
    rw [val]
    exact le_sup'_of_le _ (mem_univ default) (div_nonneg (sum_nonneg fun c _ => ih _ _ _) (Nat.cast_nonneg _))
end IOP

theorem Prog.pr_split {α : Type} (p : Prog E E α) {A B C : α → Prop} (h : ∀ a, A a → B a ∨ C a) {ψ : E} {ε : ℝ}
    (k : p.pr C ψ ≤ ε) : p.pr A ψ ≤ p.pr B ψ + ε := by
  refine le_trans ?_ (add_le_add le_rfl k)
  rw [Prog.pr, Prog.pr, Prog.pr, ← Prog.ex_plus]
  refine Prog.ex_mono _ _ fun i => ?_
  have := sq_nonneg ‖p.K i ψ‖
  have := h (p.out i)
  split_ifs <;> first | linarith | tauto
/-- A potential that the best string and a uniform challenge do not raise is not raised by P'. -/
theorem Arg.pre_potential {A : Arg E} (h : A.Hyp) {ζ : ℝ} {J C : ℕ} {n : ℕ → ℕ}
    (par : ∀ i < A.r, GPar 0 (ζ / A.r) (A.pl i).card (min A.t (A.pl i).card) J (n i) C) (W : ℕ → A.St → ℝ)
    (W0 : ∀ i s, 0 ≤ W i s) (hW : ∀ i < A.r, ∀ s tb, ∃ w : A.Ch → ℝ, (∑ c, w c) / Fintype.card A.Ch ≤ W i s ∧
      ∀ c m, W (i + 1) (s.1, Function.update s.2.1 i tb, Arg.upd s.2.2 i (c, m)) = w c) (ψ : E) :
    ∀ i ≤ A.r, (Arg.pre h ζ J C n i).ex (fun s x => W i s * ‖x‖ ^ 2) ψ
      ≤ (Arg.pre h ζ J C n 0).ex (fun s x => W 0 s * ‖x‖ ^ 2) ψ
  | 0, _ => le_rfl
  | i + 1, hi => by
    refine le_trans ?_ (pre_potential h par W W0 hW ψ i (by omega))
    simp only [Arg.pre, Prog.ex_bind, Prog.ex_meas]
    refine Prog.ex_mono _ _ fun a => ?_
    generalize (Arg.pre h ζ J C n i).out a = s
    generalize (Arg.pre h ζ J C n i).K a ψ = x
    refine le_trans (Prog.ex_mono (g := fun _ y => W i s * ‖y‖ ^ 2) _ _ fun b => ?_) ?_
    · obtain ⟨w, a, e⟩ := hW i hi s ((Arg.fin h ζ J C n i s).gfill.out b)
      simp only [Fintype.sum_prod_type, e, Arg.step, LinearMap.smul_apply, nsmul, ← Finset.mul_sum, h.K i hi, inv_sqrt_sq,
        ← mul_assoc, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
    · rw [Prog.ex_cmul]; exact mul_le_mul_of_nonneg_left ((Arg.fin_ok h par hi s).wt x) (W0 _ _)

namespace IOP
variable {I : IOP} {Dg : Type} [Fintype Dg] [Inhabited Dg] (h : Dg × Dg → Dg) (dec : Dg × Dg → I.Sym)
/-- The strings that P' has sent and the challenges that it has received. -/
def strs (P : I.Prover E Dg) (s : (compile h dec P).St) : I.Strs := fun j p =>
  (s.2.1 j p).elim default fun v => dec (link v (I.depth j))
def coins (P : I.Prover E Dg) (s : (compile h dec P).St) : I.Coins := fun j => (s.2.2 j).1
/-- An event that no IOP prover reaches with probability above ε has probability at most ε for P'. -/
theorem pre_bound (P : I.Prover E Dg) (β : I.Msg Dg → I.Tr Dg → Bool) (Q : I.X → I.Strs → I.Coins → Prop) {ε : ℝ}
    (s : ∀ x F, I.Causal F → I.prob (Q x) F ≤ ε) {ζ : ℝ} {J C : ℕ} {n : ℕ → ℕ}
    (par : ∀ i < I.r, GPar 0 (ζ / I.r) ((compile h dec P).pl i).card (min I.t ((compile h dec P).pl i).card) J (n i) C)
    {ψ : E} (hψ : ‖ψ‖ = 1) :
    (Arg.pre ((compile_hyp h dec P).only β) ζ J C n I.r).pr (fun s => Q s.1.1 (strs h dec P s) (coins h dec P s)) ψ ≤ ε := by
  have k := Arg.pre_potential ((compile_hyp h dec P).only β) par
    (fun i s => val (Q s.1.1) (I.r - i) i (strs h dec P s) (coins h dec P s)) (fun i s => val_nonneg _ _ _ _ _)
    (fun i hi s tb => ?_) ψ I.r le_rfl
  · refine le_trans (Prog.ex_mono _ _ fun a => ?_) (k.trans ?_)
    · simp only [Nat.sub_self, val]
      split_ifs <;> simp
    · simp only [Arg.pre, Prog.ex_meas]
      have t : ∑ m, ε * ‖P.K0 m ψ‖ ^ 2 ≤ ε := by rw [← mul_sum, P.sum0, hψ]; simp
      exact le_trans (sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (val_le (s _) _ _) (sq_nonneg _)) t
  · have hi' : i < I.r := hi
    refine ⟨fun c => val (Q s.1.1) (I.r - (i + 1)) (i + 1) (Function.update (strs h dec P s) i
      fun p => (tb p).elim default fun v => dec (link v (I.depth i))) (put (coins h dec P s) i c), ?_, fun c' m => ?_⟩
    · rw [show I.r - i = I.r - (i + 1) + 1 by omega]
      exact val_step _ _ _ _ _ _
    · congr 1
      · funext j; by_cases e : j = i
        · subst e; funext p; simp [strs]
        · funext p; simp [strs, e]
      · funext j; exact apply_ite Prod.fst _ _ _
theorem Sound.prob {L : I.X → Prop} {ε : ℝ} (ε0 : 0 ≤ ε) (s : I.Sound L ε) (x F) (c : I.Causal F) :
    I.prob (fun f ρ => (I.ver x ρ).run f = true ∧ ¬ L x) F ≤ ε := by
  by_cases l : L x
  · simpa [IOP.prob, l] using ε0
  · simpa only [l, not_false_eq_true, and_true, acc] using s x l F c

/-! A classical prover that commits to strings and opens them. -/
variable (enc : I.Sym → Dg × Dg)
/-- The preimage of the node at height a and index q in the tree of the string f. -/
def node (f : Fin I.N → I.Sym) : ℕ → ℕ → Dg × Dg
  | 0, q => enc (if c : q < I.N then f ⟨q, c⟩ else default)
  | a + 1, q => (h (node f a (2 * q)), h (node f a (2 * q + 1)))
def rootOf (f : I.Strs) (i : ℕ) : Dg := h (node h enc (f i) (I.depth i) 0)
def pathOf (f : I.Strs) (i : ℕ) (p : Fin I.N) : I.Path Dg := fun l =>
  node h enc (f i) (I.depth i - l) (p.1 / 2 ^ (I.depth i - l))
def slots (x : I.X) (ρ : I.Coins) (f : I.Strs) (i : ℕ) (j : Fin I.t) : Fin I.N :=
  (univ.filter fun p => (I.ver x ρ).reads f i p).toList.getD j ⟨0, (I.len 0).1.trans (I.len 0).2⟩
/-- The message after i challenges. -/
def msg (x : I.X) (F : I.Coins → I.Strs) (i : ℕ) (ρ : I.Coins) : I.Msg Dg :=
  let ρ' : I.Coins := fun j => if j.1 < i then ρ j else default
  (x, rootOf h enc (F ρ') i, fun a j => (slots x ρ' (F ρ') a j, pathOf h enc (F ρ') a (slots x ρ' (F ρ') a j)))
def ind {α : Type} (m a : α) : ℂ →ₗ[ℂ] ℂ := if m = a then 1 else 0
theorem one_sum {α : Type} [Fintype α] (a : α) (x : ℂ) : ∑ m, ‖ind m a x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Finset.sum_eq_single a (fun m _ ne => by simp [ind, ne]) (by simp)]; simp [ind]
theorem msg_congr (x : I.X) (F : I.Coins → I.Strs) (i : ℕ) {ρ ρ' : I.Coins} (e : ∀ j : Fin I.r, j.1 < i → ρ j = ρ' j) :
    msg h enc x F i ρ = msg h enc x F i ρ' := by
  have : (fun j : Fin I.r => if j.1 < i then ρ j else default) = fun j => if j.1 < i then ρ' j else default :=
    funext fun j => by split_ifs with c; exacts [e j c, rfl]
  simp only [msg, this]
def committer (x : I.X) (F : I.Coins → I.Strs) : I.Prover ℂ Dg where
  K0 m := ind m (msg h enc x F 0 default)
  K i _ ω := if c : i < I.r then ind (ω ⟨i, c⟩).2 (msg h enc x F (i + 1) fun j => (ω j).1) else 0
  sum0 := one_sum _
  sum i hi m σ ρ y := by
    have : ∀ m' : I.Msg Dg, msg h enc x F (i + 1) (fun j => (if j.1 = i then (ρ, m') else σ j).1)
        = msg h enc x F (i + 1) (put (fun j => (σ j).1) i ρ) := fun m' =>
      msg_congr h enc x F _ fun j _ => by simp only [put]; split_ifs <;> rfl
    simp only [dif_pos hi, if_true, this, one_sum]
  loc i m σ ω e := by
    by_cases c : i < I.r
    · simp only [dif_pos c]
      rw [e ⟨i, c⟩ (Nat.lt_succ_self i), msg_congr h enc x F (i + 1) (ρ' := fun j => (σ j).1) fun j hj => by rw [e j hj]]
    · simp only [dif_neg c]
theorem reads_congr {Pos Sym : Type} {f g : ℕ → Pos → Sym} (t : DTree Pos Sym) (h : ∀ j q, t.reads f j q → g j q = f j q)
    {j q} (a : t.reads g j q) : t.reads f j q := by
  induction t with
  | leaf b => exact a
  | ask i p k ih =>
    rw [DTree.reads, h i p (Or.inl ⟨rfl, rfl⟩)] at a
    exact a.imp_right (ih _ fun j q a => h j q (Or.inr a))
theorem lookup_graph {α β : Type} [BEq α] [LawfulBEq α] (g : α → β) (p : α) (l : List α) (m : p ∈ l) :
    (l.map fun a => (a, g a)).lookup p = some (g p) := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    by_cases e : p = a
    · subst e; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne e]; exact ih ((List.mem_cons.1 m).resolve_left e)
/-- The transcript of the committer on the challenges ρ. -/
def honest (x : I.X) (F : I.Coins → I.Strs) (ρ : I.Coins) : I.Tr Dg := fun j => (ρ j, msg h enc x F (j.1 + 1) ρ)
theorem opening_honest (x : I.X) (F : I.Coins → I.Strs) (ρ i p) (rd : (I.ver x ρ).reads (F ρ) i p) (l) (hl : l ≤ I.depth i) :
    link (opening (honest h enc x F ρ) i p) l = node h enc (F ρ i) (I.depth i - l) (p.1 / 2 ^ (I.depth i - l)) := by
  have e : (fun j : Fin I.r => if j.1 < I.r - 1 + 1 then ρ j else default) = ρ :=
    funext fun j => if_pos (by have := j.2; omega)
  rw [link, dif_pos (hl.trans_lt (depth_lt i)), opening, dif_pos ⟨(I.reads _ _ _ _ _ rd).1, hl⟩]
  simp only [honest, msg, e]
  rw [show (List.ofFn fun j => (slots x ρ (F ρ) i j, pathOf h enc (F ρ) i (slots x ρ (F ρ) i j)))
    = (List.ofFn (slots x ρ (F ρ) i)).map fun a => (a, pathOf h enc (F ρ) i a) by rw [List.map_ofFn]; rfl,
    lookup_graph]
  · rfl
  obtain ⟨j, hj, q⟩ := List.mem_iff_getElem.1 (mem_toList.2 (show p ∈ univ.filter fun p =>
    (I.ver x ρ).reads (F ρ) i p from mem_filter.2 ⟨mem_univ p, rd⟩))
  exact List.mem_ofFn.2 ⟨⟨j, hj.trans_le ((length_toList _).trans_le (I.card _ _ _ _))⟩,
    (List.getD_eq_getElem _ _ hj).trans q⟩
theorem syms_honest (hd : ∀ a, dec (enc a) = a) (x : I.X) (F : I.Coins → I.Strs) (ρ i p) (rd : (I.ver x ρ).reads (F ρ) i p) :
    dec (link (opening (honest h enc x F ρ) i p) (I.depth i)) = F ρ i p := by
  rw [opening_honest h enc x F ρ i p rd _ le_rfl, Nat.sub_self, node, hd, pow_zero, Nat.div_one, dif_pos p.2]
/-- If the root of string i depends only on earlier challenges, the argument accepts whenever the IOP verifier does. -/
theorem committer_real (hd : ∀ a, dec (enc a) = a) (x : I.X) (F : I.Coins → I.Strs)
    (hF : ∀ i ρ ρ', (∀ j : Fin I.r, j.1 < i → ρ j = ρ' j) → rootOf h enc (F ρ) i = rootOf h enc (F ρ') i) :
    I.acc x F ≤ (compile h dec (committer h enc x F)).real (fun m => m.1 = x) 1 := by
  set A := compile h dec (committer h enc x F)
  let m₀ : I.Msg Dg := msg h enc x F 0 default
  let tr : I.Coins → I.Tr Dg := honest h enc x F
  have rs : ∀ ρ n i y, i + n = I.r → ‖A.rest m₀ (tr ρ) n i y‖ ^ 2 = ((Fintype.card I.Ch : ℝ) ^ n)⁻¹ * ‖y‖ ^ 2 := by
    intro ρ n
    induction n with
    | zero => intro i y _; simp [Arg.rest]
    | succ n ih =>
      intro i y e
      have : A.K i m₀ (tr ρ) = 1 := (dif_pos (show i < I.r by omega)).trans (if_pos rfl)
      show ‖A.rest m₀ (tr ρ) n (i + 1) ((((√(Fintype.card I.Ch))⁻¹ : ℝ) : ℂ) • A.K i m₀ (tr ρ) y)‖ ^ 2 = _
      rw [ih _ _ (by omega), this, nsmul, inv_sqrt_sq,
        pow_succ (Fintype.card I.Ch : ℝ), mul_inv, mul_assoc]
      rfl
  have ac : ∀ ρ, (I.ver x ρ).run (F ρ) = true → Arg.acc (A := A) m₀ (tr ρ) := fun ρ a => by
    have op := opening_honest h enc x F ρ
    have sy := syms_honest h dec enc hd x F ρ
    refine ⟨(DTree.run_congr _ sy).trans a, fun i p rd l hl => ?_⟩
    have rd := reads_congr _ sy rd
    have hl : l ≤ I.depth i := Nat.le_of_lt_succ hl
    show h (link (opening (tr ρ) i p) l) = _
    rw [op i p rd l hl]
    cases l with
    | zero =>
      rw [Nat.sub_zero, Nat.div_eq_of_lt (b := 2 ^ I.depth i)
        ((I.reads _ _ _ _ _ rd).2.trans_le (Nat.le_pow_clog one_lt_two _))]
      show rootOf h enc (F ρ) i = Arg.rt (A := A) m₀ (tr ρ) i
      cases i with
      | zero => exact hF _ _ _ fun j hj => absurd hj (Nat.not_lt_zero _)
      | succ i =>
        have : i < I.r := by have := (I.reads _ _ _ _ _ rd).1; omega
        refine Eq.trans ?_ (dif_pos this).symm
        exact hF _ _ _ fun j hj => (if_pos hj).symm
    | succ l =>
      show _ = if p.1.testBit (I.depth i - (l + 1)) then (link (opening (tr ρ) i p) l).2 else (link (opening (tr ρ) i p) l).1
      rw [op i p rd l (by omega), show I.depth i - l = I.depth i - (l + 1) + 1 by omega, node, pow_succ,
        ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
      generalize p.1 / 2 ^ (I.depth i - (l + 1)) = q
      by_cases c : q % 2 = 1
      · simp only [c, decide_true, if_true]; congr 2; omega
      · simp only [c, decide_false, Bool.false_eq_true, if_false]; congr 2; omega
  refine le_trans ?_ (single_le_sum (f := fun m => ∑ ω, if m.1 = x ∧ Arg.acc m ω then
    ‖A.rest m ω A.r 0 (A.K0 m 1)‖ ^ 2 else 0) (fun m _ => sum_nonneg fun ω _ => by positivity) (mem_univ m₀))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ((univ.filter fun ρ =>
    (I.ver x ρ).run (F ρ) = true).image tr)) fun _ _ _ => by positivity)
  have inj : Function.Injective tr := fun ρ ρ' e => funext fun j => congrArg Prod.fst (congrFun e j)
  refine le_of_eq (Eq.trans ?_ ((sum_congr rfl (f := fun _ => ((Fintype.card I.Ch : ℝ) ^ I.r)⁻¹) fun ρ m => Eq.symm ?_).trans
    (sum_image inj.injOn).symm))
  · rw [sum_const, nsmul_eq_mul, acc, prob, div_eq_mul_inv]; congr
  · have : A.K0 m₀ = 1 := if_pos rfl
    refine (if_pos ⟨rfl, ac ρ (mem_filter.1 m).2⟩).trans ((rs ρ _ 0 _ (zero_add _)).trans ?_)
    rw [this]; simp
end IOP

/-- The verifier reads one bit and accepts if it equals the challenge. -/
def guessIOP : IOP where
  X := Unit
  Ch := Bool
  Sym := Bool
  r := 1
  t := 1
  N := 1
  ℓ _ := 1
  ver _ ρ := .ask 0 0 fun b => .leaf (b == ρ 0)
  r1 := le_rfl
  t1 := le_rfl
  len _ := ⟨le_rfl, le_rfl⟩
  reads x ρ f i p a := by
    rcases a with ⟨rfl, -⟩ | a
    exacts [⟨Nat.one_pos, p.2⟩, a.elim]
  card _ _ _ _ := (card_le_univ _).trans_eq (Fintype.card_fin 1)
theorem guess_sound : guessIOP.Sound (fun _ => False) (1 / 2) := fun x _ F c => by
  have : (univ.filter fun ρ => (guessIOP.ver x ρ).run (F ρ) = true).card ≤ 1 := card_le_one.2 fun ρ a ρ' b => by
    have a : F ρ 0 (0 : Fin 1) = ρ (0 : Fin 1) := eq_of_beq (α := Bool) (mem_filter.1 a).2
    have b : F ρ' 0 (0 : Fin 1) = ρ' (0 : Fin 1) := eq_of_beq (α := Bool) (mem_filter.1 b).2
    rw [c 0 ρ ρ' fun j hj => absurd hj (Nat.not_lt_zero _)] at a
    exact funext fun j : Fin 1 => by rw [Subsingleton.elim j 0]; exact a.symm.trans b
  exact div_le_div₀ zero_le_one (Nat.cast_le_one.2 (by convert this)) two_pos (show (2 : ℝ) ≤ (Fintype.card Bool : ℝ) ^ 1 by simp)

end QuantumRewinding
