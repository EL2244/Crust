import HashSignerSecurity.ForgeryProofFrame
import HashSignerSecurity.BinomialMeans
import HashSignerSecurity.QuantumWeights
/-! The forgery bound with quantum queries and a ground digest; decision trees as programs. -/
open Finset BigOperators Classical Function
namespace HashSigs
open QuantumForgery
theorem Fam.bound {Ω Q A O : Type} [Fintype Ω] {R : Reg Q A} {ans : Ω → Hs Q A → Q → A} {ev : Q → Prop}
    {S : Ω → Hs Q A → Q → Prop} {wt : Ω → Q → ℝ} (F : Fam ans ev S wt) (hR : ∀ x, ev (R.pt x))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : Prog R O) (ψ : R.St) :
    𝔼 ω, chg a b (ans ω) (fun θ q => ind (S ω θ q)) p ψ ≤ 𝔼 ω, chg a b (ans ω) (fun _ q => wt ω q) p ψ := by
  letI := F.fW; letI := F.nW; letI := F.fι
  exact (expect_le_expect fun ω _ => chg_mono ha hb _ _ fun θ q => ind_mono (F.hS ω θ q)).trans
    (QuantumForgery.hidden ha hb p ψ ans F.l F.hid F.tgt wt F.ha F.hb (fun ω x a θ i => F.he ω _ a θ i (hR x)) F.hc F.hd F.hw)

theorem small4 {Ω Q A O : Type} [Fintype Ω] {R : Reg Q A} {ans : Ω → Hs Q A → Q → A} {ev : Q → Prop}
    {S1 S2 S3 S4 : Ω → Hs Q A → Q → Prop} {w1 w2 w3 w4 : Ω → Q → ℝ} (F1 : Fam ans ev S1 w1)
    (F2 : Fam ans ev S2 w2) (F3 : Fam ans ev S3 w3) (F4 : Fam ans ev S4 w4) (hR : ∀ x, ev (R.pt x)) (ε : Ω → ℝ)
    (h : ∀ ω q, w1 ω q + (w2 ω q + (w3 ω q + w4 ω q)) ≤ if ev q then ε ω else 0) (p : Prog R O) (ψ : R.St) :
    Small ev ans (fun ω θ q => S1 ω θ q ∨ S2 ω θ q ∨ S3 ω θ q ∨ S4 ω θ q) ε p ψ := fun a b ha hb =>
  (chg_or ha hb ans _ _ _ _ p ψ (F1.bound hR ha hb p ψ) (chg_or ha hb ans _ _ _ _ p ψ (F2.bound hR ha hb p ψ)
    (chg_or ha hb ans _ _ _ _ p ψ (F3.bound hR ha hb p ψ) (F4.bound hR ha hb p ψ)))).trans
    (expect_le_expect fun ω _ => chg_mono ha hb _ _ fun _ q => h ω q)

theorem ex_le' {Ω : Type} {i j : Fintype Ω} {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (@univ Ω i).expect f ≤ (@univ Ω j).expect g := by
  obtain rfl := Subsingleton.elim i j; exact expect_le_expect fun ω _ => h ω

namespace OracleWorlds
theorem clean_Clean {t : Ty} {S : Hist t → Qry t → Prop} {θ : Hist t} (h : clean S θ) : Clean S θ := by
  induction θ with
  | nil => intro η q a k; simp at k
  | cons e θ ih =>
    intro η q a k
    rcases List.suffix_cons_iff.1 k with k | k
    · injection k with k1 k2; subst k1 k2; exact h.1
    · exact ih h.2 _ _ _ k
variable {t : Ty} [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
    [Nonempty t.Out] [Fintype t.C] [Fintype t.Dig] [Fintype t.Zs] [Nonempty t.Zs] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)
    {G : Reg (Qry t) (Ans t)} {Ot : Type} (p : Prog G Ot) (ψ : G.St) (Q : t.U → ℕ)
def E0 (ω : Oq t Q) (θ : Hist t) : Prop := Good A ω.1 ∧ WinQ A mk Q (psi0 A mk ω).1.world θ

theorem world0 (hψ : ‖ψ‖ = 1) :
    𝔼 w : World t, prob (fun _ => real A mk w) (fun _ θ => WinQ A mk Q w θ) p [] ψ ≤
      (𝔼 ω : Oq t Q, prob (ans0 A mk ω) (fun _ => E0 A mk Q ω) p [] ψ) +
        crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out) := by
  rw [← ((lW (t := t) (Q := Q)).fst (Ex t)).expect_get]
  refine (ex_inj _ (fun ω => (prob_le _ _ _ _).trans (by simp [hψ])) (fun ω : Oq t Q => Good A ω.1)
    (psi0 A mk) fun _ _ => psi0_inj A mk).trans (add_le_add (expect_le_expect fun ω _ => ?_) ?_)
  · split_ifs with g
    · rw [show ans0 A mk ω = fun _ => real A mk (psi0 A mk ω).1.world from
        funext fun θ => funext fun q => (psi0_real A mk g θ q).symm]
      exact prob_mono (fun _ _ h => ⟨g, h⟩) _ _ _
    · exact prob_nonneg _ _ _ _
  · refine le_trans (le_of_eq ?_) (partGood (Q := Q) A)
    unfold pr; rw [ex_prod]; exact expect_congr rfl fun i _ => by by_cases g : Good A i <;> simp [g]

theorem law (hG : ∀ x, (G.pt x).isEval = true) :
    𝔼 ω : Oq t Q, prob (ans1 A mk ω) (fun _ θ => E0 A mk Q ω θ ∧ clean (S1 ω) θ) p [] ψ ≤
      𝔼 ω : Oq t Q, prob (ansL A mk (theta A ω)) (fun _ => E1 A mk (theta A ω).1) p [] ψ := by
  rw [← ex_bij (theta A) (theta_inv A).injective
    (fun ω : Oq t Q => prob (ansL A mk ω) (fun _ => E1 A mk ω.1) p [] ψ)]
  exact relabel _ _ _ _ (phi A) (phi_inj A)
    (fun f ω _ h => (phi_E1 A mk ω f f).1 (win_E1 A mk h.1.1 h.1.2 (clean_Clean h.2)))
    (fun f ω θ x s => phi_ans_ev A mk ω s (hG x)) (fun f ω θ q a s => phi_ans_ask A mk ω s) p ψ

/-- q quantum queries, c classical evaluations; a run that signs more than Q u messages under key u loses -/
theorem forgery_bound_quantum (q c : ℕ) (δ : ℝ) (hm : MkInj A mk) (ht : ∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val)
    (hδ : ∀ V T, T ≠ A.top → pr (A.hit V T) ≤ max (1 / crd t.Val) δ) (hG : ∀ x, (G.pt x).isEval = true) (hψ : ‖ψ‖ = 1) (hq : nq p q) (hc : nc (fun y => y.isEval = true) p c) :
    √(𝔼 w : World t, prob (fun _ => real A mk w) (fun _ θ => WinQ A mk Q w θ) p [] ψ) ≤
      2 * q * (√(eps1 t) + √(𝔼 L : (u : t.U) → Fin (Q u) → t.Dig, eps2 A δ L)) +
      √(c * (eps1 t + 𝔼 L : (u : t.U) → Fin (Q u) → t.Dig, eps2 A δ L) +
        crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out)) := by
  have := two_hops Ev (ans0 A mk) (ans1 A mk) (fun ω => ansL A mk (theta A ω))
    (ans2 A mk) S1 (S2 A mk) (fun ω : Oq t Q => Good A ω.1) (fun ω => Good A ω.1)
    (fun ω _ => E0 A mk Q ω) (fun ω _ => E1 A mk (theta A ω).1) p ψ hψ q c hq hc (fun _ => eps1 t) (fun ω => eps2 A δ ω.1.L)
    (fun _ => eps1_nonneg) (fun _ => eps2_nonneg A _ _) _ _ (by positivity)
    (world0 A mk p ψ Q hψ) (fun _ _ _ h => h.1) (fun _ g _ _ h => ans01 A mk g h) (small4 (fam1 A mk) (fam2 A mk) (fam3 A mk) (fam4 A mk) hG _ (wsum1 A mk) p ψ) (law A mk p ψ Q hG)
    (fun _ _ _ h => h.1) (fun _ g _ _ h => ansL2 A mk g h) (small4 (fam5 A mk hm ht) (fam6 A mk hm) (fam7 A mk δ ht hδ) (fam8 A mk) hG _ (wsum2 A mk δ hm ht hδ) p ψ)
    (fun ω _ θ h k => E1_false A mk hm h (clean_Clean k))
  rw [Fintype.expect_const] at this
  rw [← ((lL (t := t) (Q := Q)).fst (Ex t)).expect_get]
  exact this
end OracleWorlds
inductive Tree (X Y α : Type) where
  | ret (a : α)
  | ask (x : X) (k : Y → Tree X Y α)
namespace Tree
variable {X Y α β : Type}
def val (h : X → Y) : Tree X Y α → α
  | ret a => a
  | ask x k => (k (h x)).val h
def tr (h : X → Y) : Tree X Y α → List X
  | ret _ => []
  | ask x k => x :: (k (h x)).tr h
def bind : Tree X Y α → (α → Tree X Y β) → Tree X Y β
  | ret a, f => f a
  | ask x k, f => ask x fun y => (k y).bind f
theorem bind_spec (h : X → Y) (t : Tree X Y α) (f : α → Tree X Y β) :
    (t.bind f).tr h = t.tr h ++ (f (t.val h)).tr h ∧ (t.bind f).val h = (f (t.val h)).val h := by
  induction t with
  | ret a => exact ⟨rfl, rfl⟩
  | ask x k ih => exact ⟨by simp only [bind, tr, val, (ih _).1, List.cons_append], (ih _).2⟩
end Tree
variable {X Y α β ι : Type}
def Cmp (T : (X → Y) → List X) (v : (X → Y) → α) : Prop := ∃ t : Tree X Y α, ∀ h, t.tr h = T h ∧ t.val h = v h
theorem Cmp.pure (a : α) : Cmp (X := X) (Y := Y) (fun _ => []) (fun _ => a) := ⟨.ret a, fun _ => ⟨rfl, rfl⟩⟩
theorem Cmp.one (x : X) : Cmp (Y := Y) (fun _ => [x]) (fun h => h x) := ⟨.ask x .ret, fun _ => ⟨rfl, rfl⟩⟩
theorem Cmp.bind {T : (X → Y) → List X} {v : (X → Y) → α} {T' : α → (X → Y) → List X} {v' : α → (X → Y) → β}
    (a : Cmp T v) (b : ∀ x, Cmp (T' x) (v' x)) : Cmp (fun h => T h ++ T' (v h) h) (fun h => v' (v h) h) := by
  obtain ⟨t, ht⟩ := a
  choose f hf using b
  refine ⟨t.bind f, fun h => ?_⟩
  rw [(t.bind_spec h f).1, (t.bind_spec h f).2, (ht h).1, (ht h).2, (hf _ h).1, (hf _ h).2]
  exact ⟨rfl, rfl⟩
theorem Cmp.of {T T' : (X → Y) → List X} {v v' : (X → Y) → α} (a : Cmp T v) (e : ∀ h, T h = T' h ∧ v h = v' h) :
    Cmp T' v' := a.imp fun _ ht h => ⟨(ht h).1.trans (e h).1, (ht h).2.trans (e h).2⟩
theorem Cmp.list {T : ι → (X → Y) → List X} {v : ι → (X → Y) → α} (a : ∀ i, Cmp (T i) (v i)) (l : List ι) :
    Cmp (fun h => l.flatMap fun i => T i h) (fun h => l.map fun i => v i h) := by
  induction l with
  | nil => exact Cmp.pure []
  | cons i l ih =>
    exact ((a i).bind fun x => ih.bind fun y => Cmp.pure (x :: y)).of fun h => by simp

namespace QuantumForgery
variable {Q A O X Y α : Type} {R : Reg Q A}
def Prog.bind : Prog R O → (O → Prog R O) → Prog R O
  | .done o, k => k o
  | .meas n K hK nx, k => .meas n K hK fun i => (nx i).bind k
  | .qry p, k => .qry (p.bind k)
  | .ask q nx, k => .ask q fun a => (nx a).bind k
theorem nq_bind {k : O → Prog R O} (hk : ∀ o q, nq (k o) q) (p : Prog R O) (q) (h : nq p q) : nq (p.bind k) q := by
  induction p generalizing q with
  | done o => exact hk _ _
  | meas n K hK nx ih => exact fun i => ih i _ (h i)
  | qry p ih => obtain ⟨q', e, h⟩ := h; exact ⟨q', e, ih _ h⟩
  | ask y nx ih => exact fun a => ih _ _ (h _)
theorem nc_bind {ev : Q → Prop} {k : O → Prog R O} {n : ℕ} (hk : ∀ o c, nc ev (k o) (c + n)) (p : Prog R O) (c)
    (h : nc ev p c) : nc ev (p.bind k) (c + n) := by
  induction p generalizing c with
  | done o => exact hk _ _
  | meas n K hK nx ih => exact fun i => ih i _ (h i)
  | qry p ih => exact ih _ h
  | ask y nx ih => obtain ⟨c', e, h⟩ := h; exact ⟨c' + n, by omega, fun a => ih _ _ (h _)⟩
theorem prob_bind {ans : Hs Q A → Q → A} {E E' : O → Hs Q A → Prop} {k : O → Prog R O}
    (hk : ∀ o θ ψ, E o θ → ‖ψ‖ ^ 2 ≤ prob ans E' (k o) θ ψ) (p : Prog R O) (θ ψ) :
    prob ans E p θ ψ ≤ prob ans E' (p.bind k) θ ψ := by
  induction p generalizing θ ψ with
  | done o =>
    by_cases h : E o θ
    · exact (prob_le _ _ _ _).trans (hk _ _ _ h)
    · exact le_trans (by simp [prob, tot, ind_neg h]) (prob_nonneg _ _ _ _)
  | meas n K hK nx ih => exact sum_le_sum (s := univ) fun i _ => ih i θ (K i ψ)
  | qry p ih => exact add_le_add le_rfl (ih _ _)
  | ask y nx ih => exact add_le_add le_rfl (ih _ _ _)
/-- Run a decision tree for at most n steps. -/
def tp (g : X → Q) (rd : A → Y) (o : O) : Tree X Y α → ℕ → Prog R O
  | .ask x k, n + 1 => .ask (g x) fun a => tp g rd o (k (rd a)) n
  | _, _ => .done o
variable (g : X → Q) (rd : A → Y) (o : O)
theorem nq_tp (t : Tree X Y α) (n q) : nq (tp (R := R) g rd o t n) q := by
  induction n generalizing t with
  | zero => cases t <;> trivial
  | succ n ih => cases t with
    | ret a => trivial
    | ask x k => exact fun a => ih _
theorem nc_tp {ev : Q → Prop} (h : ∀ x, ev (g x)) (t : Tree X Y α) (n c) :
    nc ev (tp (R := R) g rd o t n) (c + n) := by
  induction n generalizing t with
  | zero => cases t <;> trivial
  | succ n ih => cases t with
    | ret a => trivial
    | ask x k => exact ⟨c + n, by simp [h x, add_assoc], fun a => ih _⟩
theorem prob_tp (F : Q → A) (E : O → Hs Q A → Prop) (t : Tree X Y α) (n) (θ) (ψ : R.St)
    (h : (t.tr fun x => rd (F (g x))).length ≤ n)
    (hE : ∀ η, (∀ q, asked η q ↔ asked θ q ∨ ∃ x ∈ t.tr fun x => rd (F (g x)), g x = q) → E o η) :
    ‖ψ‖ ^ 2 ≤ prob (fun _ => F) E (tp g rd o t n) θ ψ := by
  induction t generalizing n θ with
  | ret a => simp [tp, prob, tot, ind_pos (hE θ (by simp [Tree.tr]))]
  | ask x k ih =>
    obtain _ | n := n
    · simp [Tree.tr] at h
    · have := ih (rd (F (g x))) n ((g x, F (g x)) :: θ) (by simpa [Tree.tr] using h) fun η k => hE η fun q => by
        rw [k, asked_cons]; simp only [Tree.tr, List.mem_cons, exists_eq_or_imp]; tauto
      simpa only [tp, prob, tot, Pi.zero_apply, zero_mul, zero_add] using this
end QuantumForgery

end HashSigs
#print axioms HashSigs.OracleWorlds.forgery_bound_quantum
