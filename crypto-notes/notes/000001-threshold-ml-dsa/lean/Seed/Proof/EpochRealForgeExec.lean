import Seed.Proof.SessionTree
import Seed.Proof.CapsulesTree
import Seed.Proof.PhaseKemTree
import Common.Tools.Law
import Seed.Statement.PhaseReal
/-! # Programs that draw nothing, run under pure hosts, and how the phase follows takeovers and erasures -/
noncomputable section
namespace Seed.Exec
open Classical Common Finset
variable {Q Q' α β σ σ' τ ι : Type} {R : Q → Type} {R' : Q' → Type}

section Paths
open Seed.Tree hiding val
open scoped ENNReal
variable {Ω D : Type}
/-- The state of a pure host after a path. -/
def run (h : (x : Q) → σ → R x × σ) (s₀ : σ) (xs : List Q) : σ := xs.foldr (fun x s => (h x s).2) s₀

theorem law_joined (H : (y : Q') → τ → R' y × τ) (hd : (x : Q) → σ → Prog Q' R' (R x × σ))
    (C : (x : Q) → σ × τ → R x × σ × τ)
    (hC : ∀ x s t, lawWith (fun y t => .pure (H y t)) (hd x s) t =
      .pure (((C x (s, t)).1, (C x (s, t)).2.1), (C x (s, t)).2.2))
    (E : α → σ × τ → Prop) (u₀ : σ × τ) (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun y t => .pure (H y t)) (p.serve hd (run C u₀ xs).1) (run C u₀ xs).2).map
        fun r => E r.1.1 (r.1.2, r.2)) True =
      Tree.val (fun xs x => (C x (run C u₀ xs)).1) (fun a ys => if E a (run C u₀ ys) then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [Prog.serve, lawWith, Tree.val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (run C u₀ xs) <;> simp [hE]
  | draw q k ih => simp only [Prog.serve, lawWith, Tree.val, PMF.map_bind, PMF.bind_apply, ih _ xs]
  | ask x k ih =>
    have hb := lawWith_seq (h := fun y t => PMF.pure (H y t)) (hd x (run C u₀ xs).1)
      (fun r => (k r.1).serve hd r.2) (run C u₀ xs).2
    rw [hC, PMF.pure_bind] at hb
    show ((lawWith _ (hd x (run C u₀ xs).1 >>= fun r => (k r.1).serve hd r.2) (run C u₀ xs).2).map _) True = _
    rw [hb, Tree.val]
    exact ih _ (x :: xs)

/-- A program that acts as one that draws e, serves 𝒜 and gives out a result, as a game on the draws of both. -/
theorem chance_joined [Fintype Ω] [Nonempty Ω] [Fintype D] [Nonempty D] (I : Fintype (Ω × D)) {σ : D → Type}
    (H : Ω → (y : Q') → τ → R' y × τ) (t₀ : τ) (hd : Ω → (e : D) → (x : Q) → σ e → Prog Q' R' (R x × σ e))
    (s₀ : (e : D) → σ e) (out : (e : D) → α × σ e → β) (C : (z : Ω × D) → (x : Q) → σ z.2 × τ → R x × σ z.2 × τ)
    (hC : ∀ z x s t, lawWith (fun y t => .pure (H z.1 y t)) (hd z.1 z.2 x s) t =
      .pure (((C z x (s, t)).1, (C z x (s, t)).2.1), (C z x (s, t)).2.2))
    (𝒜 : Prog Q R α) (B : Prog Q' R' β) (hB : ∀ ω, lawWith (fun y t => .pure (H ω y t)) B t₀ = (unif D).bind fun e =>
      lawWith (fun y t => .pure (H ω y t)) (𝒜.serve (hd ω e) (s₀ e) >>= fun r => pure (out e r)) t₀)
    (E : β → Ω → τ → Prop) :
    chance H t₀ B E = (@prob _ _ _ _ I (fun z xs x => (C z x (run (C z) (s₀ z.2, t₀) xs)).1) 𝒜 fun a z xs =>
      E (out z.2 (a, (run (C z) (s₀ z.2, t₀) xs).1)) z.1 (run (C z) (s₀ z.2, t₀) xs).2).toReal := by
  obtain rfl : I = instFintypeProd _ _ := Subsingleton.elim _ _
  unfold chance prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, mul_comm,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [hB, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_seq, PMF.map_bind]
  have := law_joined (H ω) (hd ω e) (C (ω, e)) (hC (ω, e)) (fun a u => E (out e (a, u.1)) ω u.2) (s₀ e, t₀) 𝒜 []
  rw [← this]
  congr 1
  simp only [lawWith_pure, PMF.pure_map]
  rfl

/-- Two games that answer alike and agree on an event along good paths. -/
theorem close_along [Fintype Ω] [Nonempty Ω] {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop}
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep ω ys x = ideal ω ys x)
    {E₁ E₂ : α → Ω → List Q → Prop} (hE : ∀ a xs ω, good ω xs → (E₁ a ω xs ↔ E₂ a ω xs)) (𝒜 : Prog Q R α) :
    |(prob ideal 𝒜 E₂).toReal - (prob rep 𝒜 E₁).toReal| ≤ (prob ideal 𝒜 fun _ ω xs => ¬ good ω xs).toReal := by
  have r := fun {a b : ℝ≥0∞} (hb : b ≠ ∞) (h : a ≤ b) => ENNReal.toReal_mono hb h
  have h1 := r (prob_ne_top _ _ _) (good_le (rep := rep) (ideal := ideal) (good := good) (fun _ y => y)
    (fun _ => Set.injOn_id _) h (E₁ := E₁) (E₂ := E₂) (fun a xs y g e => (hE a xs y g).2 e) 𝒜)
  have h2 := r (prob_ne_top _ _ _) (good_le (rep := rep) (ideal := ideal) (good := good) (fun _ y => y)
    (fun _ => Set.injOn_id _) h (E₁ := fun a y xs => ¬ E₁ a y xs) (E₂ := fun a y xs => ¬ E₂ a y xs)
    (fun a xs y g e e' => e ((hE a xs y g).1 e')) 𝒜)
  have cut : ∀ D : α → _ → _ → Prop, (prob ideal 𝒜 D).toReal ≤
      (prob ideal 𝒜 fun a y xs => D a y xs ∧ good y xs).toReal +
        (prob ideal 𝒜 fun _ y xs => ¬ good y xs).toReal := fun D =>
    (r (prob_ne_top _ _ _) (prob_mono _ _ fun _ y xs h => (Classical.em (good y xs)).imp_left (⟨h, ·⟩))).trans
      (toReal_or' ..)
  have h3 := cut E₂
  have h4 := cut fun a y xs => ¬ E₂ a y xs
  rw [toReal_not] at h2 h4
  rw [abs_le]
  constructor <;> linarith
end Paths

def exec (h : (x : Q) → σ → R x × σ) : Prog Q R α → σ → α × σ
  | .ret a, s => (a, s)
  | .draw p k, s => exec h (k p.support_nonempty.some) s
  | .ask x k, s => exec h (k (h x s).1) (h x s).2
/-- The program draws nothing, and each of its calls meets P. -/
def Only (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => P x ∧ ∀ a, Only P (k a)
variable {h : (x : Q) → σ → R x × σ} {P : Q → Prop}
@[simp] theorem exec_pure (a : α) (s : σ) : exec h (pure a) s = (a, s) := rfl
@[simp] theorem exec_call (x : Q) (s : σ) : exec h (call x) s = h x s := rfl
@[simp] theorem exec_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    exec h (p >>= f) s = exec h (f (exec h p s).1) (exec h p s).2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact ih _ s
  | ask x k ih => exact ih _ _
@[simp] theorem exec_map (f : α → β) (p : Prog Q R α) (s : σ) :
    exec h (f <$> p) s = (f (exec h p s).1, (exec h p s).2) := exec_bind p _ s
theorem only_pure (a : α) : Only P (pure a : Prog Q R α) := trivial
theorem only_call {x : Q} (hx : P x) : Only P (call x : Prog Q R (R x)) := ⟨hx, fun _ => trivial⟩
theorem Only.bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only P p) (hf : ∀ a, Only P (f a)) :
    Only P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact hp.elim
  | ask x k ih => exact ⟨hp.1, fun a => ih a (hp.2 a)⟩
theorem Only.map {p : Prog Q R α} (f : α → β) (hp : Only P p) : Only P (f <$> p) := hp.bind fun _ => trivial
theorem only_ite (c : Prop) [Decidable c] {p q : Prog Q R α} (hp : Only P p) (hq : Only P q) :
    Only P (if c then p else q) := by split_ifs <;> assumption
theorem only_mapM {g : ι → Prog Q R β} (hg : ∀ i, Only P (g i)) (l : List ι) : Only P (l.mapM g) := by
  induction l with
  | nil => exact trivial
  | cons i l ih => rw [List.mapM_cons]; exact (hg i).bind fun _ => ih.bind fun _ => trivial
theorem only_forM {g : ι → Prog Q R Unit} (l : List ι) (hg : ∀ i ∈ l, Only P (g i)) : Only P (l.forM g) := by
  induction l with
  | nil => exact trivial
  | cons i l ih =>
    exact (hg i List.mem_cons_self).bind fun _ => ih fun j hj => hg j (List.mem_cons_of_mem _ hj)
theorem law_exec {p : Prog Q R α} (hp : Only P p) (s : σ) :
    lawWith (fun x s => .pure (h x s)) p s = .pure (exec h p s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact hp.elim
  | ask x k ih => exact (PMF.pure_bind _ _).trans (ih _ (hp.2 _) _)
theorem law_serve_exec (H : (y : Q') → τ → R' y × τ) (hd : (x : Q) → σ → Prog Q' R' (R x × σ))
    (C : (x : Q) → σ × τ → R x × σ × τ) (hC : ∀ x s t, lawWith (fun y t => .pure (H y t)) (hd x s) t =
      .pure (((C x (s, t)).1, (C x (s, t)).2.1), (C x (s, t)).2.2)) {p : Prog Q R α} (hp : Only P p) (s t) :
    lawWith (fun y t => .pure (H y t)) (p.serve hd s) t =
      .pure (((exec C p (s, t)).1, (exec C p (s, t)).2.1), (exec C p (s, t)).2.2) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw q k ih => exact hp.elim
  | ask x k ih =>
    refine (lawWith_seq _ (hd x s) (fun r => (k r.1).serve hd r.2) t).trans ?_
    rw [hC, PMF.pure_bind]
    exact ih _ (hp.2 _) _ _
theorem exec_rel {h' : (x : Q) → σ' → R x × σ'} {Rel : σ → σ' → Prop}
    (hr : ∀ x, P x → ∀ s s', Rel s s' → (h x s).1 = (h' x s').1 ∧ Rel (h x s).2 (h' x s').2) {p : Prog Q R α}
    (hp : Only P p) {s s'} (r : Rel s s') :
    (exec h p s).1 = (exec h' p s').1 ∧ Rel (exec h p s).2 (exec h' p s').2 := by
  induction p generalizing s s' with
  | ret a => exact ⟨rfl, r⟩
  | draw q k ih => exact hp.elim
  | ask x k ih =>
    obtain ⟨a, b⟩ := hr x hp.1 s s' r
    simp only [exec, ← a]
    exact ih _ (hp.2 _) b
theorem exec_inv {I : σ → Prop} (hr : ∀ x, P x → ∀ s, I s → I (h x s).2) {p : Prog Q R α} (hp : Only P p) {s}
    (r : I s) : I (exec h p s).2 :=
  (exec_rel (h' := h) (Rel := fun s s' => s = s' ∧ I s) (fun x hx s _ e => by
    obtain ⟨rfl, e⟩ := e; exact ⟨rfl, rfl, hr x hx s e⟩) hp ⟨rfl, r⟩).2.2
theorem exec_mapM {I : σ → Prop} {g : ι → Prog Q R β} {v : ι → β}
    (hg : ∀ i s, I s → (exec h (g i) s).1 = v i ∧ I (exec h (g i) s).2) (l : List ι) {s} (hs : I s) :
    (exec h (l.mapM g) s).1 = l.map v ∧ I (exec h (l.mapM g) s).2 := by
  induction l generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons i l ih =>
    simp only [List.mapM_cons, exec_bind, exec_pure, List.map_cons]
    exact ⟨by rw [(hg i s hs).1, (ih (hg i s hs).2).1], (ih (hg i s hs).2).2⟩
theorem exec_forM (g : ι → Prog Q R Unit) (l : List ι) (s : σ) :
    (exec h (l.forM g) s).2 = l.foldl (fun s i => (exec h (g i) s).2) s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact (congrArg Prod.snd (exec_bind (g i) (fun _ => l.forM g) s)).trans (ih _)

/-- A served program under a pure host, as a game on the calls of the adversary. -/
theorem chance_served {Ω : Type} [Fintype Ω] [Nonempty Ω] (H : Ω → (y : Q') → τ → R' y × τ) (t₀ : τ)
    (hd : (x : Q) → σ → Prog Q' R' (R x × σ)) (ho : ∀ x s, Only (fun _ => True) (hd x s)) (s₀ : σ) (out : α × σ → β)
    (𝒜 : Prog Q R α) (E : β → Ω → τ → Prop) :
    let C ω (x : Q) (u : σ × τ) : R x × σ × τ :=
      let o := exec (H ω) (hd x u.1) u.2; (o.1.1, o.1.2, o.2)
    chance H t₀ (out <$> 𝒜.serve hd s₀) E = (Tree.prob (fun ω xs x => (C ω x (run (C ω) (s₀, t₀) xs)).1) 𝒜
      fun a ω xs => E (out (a, (run (C ω) (s₀, t₀) xs).1)) ω (run (C ω) (s₀, t₀) xs).2).toReal := by
  intro C
  unfold chance Tree.prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_map, PMF.map_comp, ← law_joined (H ω) hd (C ω) (fun x s t => law_exec (ho x s) t)
    (fun a u => E (out (a, u.1)) ω u.2) (s₀, t₀) 𝒜 []]
  rfl
end Seed.Exec

namespace Seed.Phase.Host
open Classical Finset
variable {F : Type} [Field F] {τ : Types} (g : Host F τ)
/-- σ' has the members, log, roots and secret of σ. -/
def Unmoved (σ σ' : Scene F τ) : Prop := σ'.mem = σ.mem ∧ σ'.log = σ.log ∧ σ'.fixed = σ.fixed ∧ σ'.secret = σ.secret
theorem read_all (E : Finset F) (hE : E ⊆ g.plan.committee) (hl : #E ≤ g.limit) (l : List F) (hm : ∀ j ∈ l, j ∈ E)
    (σ : Scene F τ) (h1 : σ.exposed ⊆ E) (h2 : ∀ j ∈ E, j ∈ σ.exposed ∨ (j ∉ σ.wiped ∧ j ∉ g.first)) :
    let σ' := (l.map Act.corrupt).foldl g.step σ
    σ'.exposed = σ.exposed ∪ l.toFinset ∧ σ'.wiped = σ.wiped ∧ σ'.corrupt = σ.corrupt ∪ l.toFinset ∧
      Unmoved σ σ' := by
  induction l generalizing σ with
  | nil => exact ⟨by simp, rfl, by simp, rfl, rfl, rfl, rfl⟩
  | cons j l ih =>
    have hj := hm j List.mem_cons_self
    have e : g.step σ (.corrupt j) = { σ with corrupt := insert j σ.corrupt, exposed := insert j σ.exposed } := by
      rw [step]
      by_cases c : j ∈ σ.exposed
      · rw [if_pos (by simp [c]), insert_eq_of_mem c]
      · obtain ⟨a, b⟩ := (h2 j hj).resolve_left c
        rw [if_neg (by simp [a, b, c]), if_pos ⟨hE hj, lt_of_lt_of_le
          (card_lt_card (ssubset_iff_of_subset h1 |>.2 ⟨j, hj, c⟩)) hl⟩]
    obtain ⟨a, b, c, d⟩ := ih (fun i hi => hm i (List.mem_cons_of_mem _ hi)) (g.step σ (.corrupt j))
      (e ▸ insert_subset hj h1) (fun i hi => e ▸ (h2 i hi).imp_left mem_insert_of_mem)
    simp only [List.map_cons, List.foldl_cons]
    rw [e] at a b c d ⊢
    exact ⟨a.trans (by simp), b, c.trans (by simp), d⟩
theorem erase_all (l : List F) (σ : Scene F τ) : let σ' := (l.map Act.erase).foldl g.step σ
    σ'.exposed = σ.exposed ∧ σ'.wiped = σ.wiped ∪ l.toFinset ∧ σ'.corrupt = σ.corrupt ∧ Unmoved σ σ' := by
  induction l generalizing σ with
  | nil => exact ⟨rfl, by simp, rfl, rfl, rfl, rfl, rfl⟩
  | cons j l ih =>
    obtain ⟨a, b, c, d⟩ := ih (g.step σ (.erase j))
    exact ⟨a, b.trans (by simp [step]), c, d⟩
theorem take_all (l : List F) (σ : Scene F τ) (hm : ∀ j ∈ l, j ∈ σ.wiped ∪ σ.exposed ∪ g.first) :
    let σ' := (l.map Act.corrupt).foldl g.step σ
    σ'.exposed = σ.exposed ∧ σ'.wiped = σ.wiped ∧ σ'.corrupt = σ.corrupt ∪ l.toFinset ∧ Unmoved σ σ' := by
  induction l generalizing σ with
  | nil => exact ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩
  | cons j l ih =>
    have e : g.step σ (.corrupt j) = { σ with corrupt := insert j σ.corrupt } := by
      rw [step, if_pos (hm j List.mem_cons_self)]
    obtain ⟨a, b, c, d⟩ := ih (g.step σ (.corrupt j)) fun i hi => e ▸ hm i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, List.foldl_cons]
    rw [e] at a b c d ⊢
    exact ⟨a, b, c.trans (by simp), d⟩
/-- The three passes: E is read, C is wiped and D is taken over, and none is refused. -/
theorem follow_all (E C D : Finset F) (hE : E ⊆ g.plan.committee) (hl : #E ≤ g.limit)
    (hD : ∀ j ∈ D, j ∈ C ∨ j ∈ E ∨ j ∈ g.first) (σ : Scene F τ) (h1 : σ.exposed ⊆ E)
    (h2 : ∀ j ∈ E, j ∈ σ.exposed ∨ (j ∉ σ.wiped ∧ j ∉ g.first)) :
    let σ' := (E.toList.map Act.corrupt ++ C.toList.map Act.erase ++ D.toList.map Act.corrupt).foldl g.step σ
    σ'.exposed = E ∧ (∀ j, j ∈ σ'.wiped ↔ j ∈ σ.wiped ∨ j ∈ C) ∧ (D ⊆ σ'.corrupt ∧ E ⊆ σ'.corrupt) ∧
      Unmoved σ σ' := by
  simp only [List.foldl_append]
  obtain ⟨a1, a2, a3, a4⟩ := read_all g E hE hl E.toList (fun j h => mem_toList.1 h) σ h1 h2
  obtain ⟨b1, b2, b3, b4⟩ := erase_all g C.toList ((E.toList.map Act.corrupt).foldl g.step σ)
  rw [toList_toFinset] at a1 b2
  rw [a1, union_eq_right.2 h1] at b1
  rw [a2] at b2
  obtain ⟨c1, c2, c3, c4⟩ := take_all g D.toList _ fun j h => by
    rw [b1, b2]
    simp only [mem_union]
    have := hD j (mem_toList.1 h)
    tauto
  exact ⟨c1.trans b1, fun j => c2.trans b2 ▸ mem_union, ⟨by rw [c3, toList_toFinset]; exact subset_union_right,
    by rw [c3, b3, a3, toList_toFinset]; exact subset_union_right.trans subset_union_left⟩,
    c4.1.trans (b4.1.trans a4.1),
    c4.2.1.trans (b4.2.1.trans a4.2.1), c4.2.2.1.trans (b4.2.2.1.trans a4.2.2.1),
    c4.2.2.2.trans (b4.2.2.2.trans a4.2.2.2)⟩
end Seed.Phase.Host
