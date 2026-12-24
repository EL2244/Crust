import KeyMoves.Proof.EnginePlan
import MoulinCores.Proof.Counts
import Common.Tools.Coupled

/-! # Weights of calls on all paths, and the working keys that a program calls -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Finset Function Classical
open MoulinCores (Costs)
variable {Q Q' α β σ ι : Type} {R : Q → Type} {R' : Q' → Type} {c c₁ c₂ : Q → ℕ} {c' : Q' → ℕ}

namespace Spend
theorem mono {p : Prog Q R α} {a b : ℕ} (h : p.Spent c₂ a) (hc : ∀ x, c₁ x ≤ c₂ x) (l : a ≤ b) : p.Spent c₁ b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x) l
  | ask x k ih =>
    have := h.1; have := hc x
    exact ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩
theorem le {p : Prog Q R α} {a b : ℕ} (h : p.Spent c a) (l : a ≤ b) : p.Spent c b := mono h (fun _ => le_rfl) l
theorem bindOn {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hp : p.Spent c a) (hl : Leaves P p)
    (hf : ∀ x, P x → (f x).Spent c b) (l : a + b ≤ n) : (p >>= f).Spent c n := by
  induction p generalizing a n with
  | ret x => exact le (hf x hl) (by omega)
  | draw q k ih => exact fun x => ih x (hp x) (hl x) l
  | ask x k ih =>
    have := hp.1
    exact ⟨by omega, fun r => ih r (hp.2 r) (hl r) (by omega)⟩
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hp : p.Spent c a) (hf : ∀ x, (f x).Spent c b) (l : a + b ≤ n) : (p >>= f).Spent c n :=
  bindOn hp (leaves_true p) (fun x _ => hf x) l
theorem pure (a : α) (n : ℕ) : (Pure.pure a : Prog Q R α).Spent c n := trivial
theorem map {p : Prog Q R α} {f : α → β} {a : ℕ} (hp : p.Spent c a) : (f <$> p).Spent c a :=
  bind hp (f := fun x => Pure.pure (f x)) (fun x => pure (f x) 0) le_rfl
theorem call {x : Q} {n : ℕ} (h : c x ≤ n) : (Common.call x : Prog Q R (R x)).Spent c n := ⟨h, fun _ => trivial⟩
theorem ite {P : Prop} {_ : Decidable P} {p p' : Prog Q R α} {n : ℕ} (h : P → p.Spent c n) (h' : ¬ P → p'.Spent c n) :
    (if P then p else p').Spent c n := by split <;> solve_by_elim
theorem zero (p : Prog Q R α) (n : ℕ) : p.Spent (fun _ => 0) n := by
  induction p with
  | ret x => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Spent c' (c x)) {p : Prog Q R α} {n : ℕ}
    (hp : p.Spent c n) (s : σ) : (p.serve h s).Spent c' n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact bind (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Spent c' (c x)) {p : Prog Q R α} {n : ℕ} (hp : p.Spent c n) : (p.via g).Spent c' n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact bind (hg x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)
theorem times (j : ℕ) {p : Prog Q R α} {a : ℕ} (h : p.Spent c a) : p.Spent (fun x => j * c x) (j * a) := by
  induction p generalizing a with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨Nat.mul_le_mul_left j h.1, fun r => le (ih r (h.2 r)) (by rw [Nat.mul_sub])⟩
theorem foldlM {f : β → α → Prog Q R β} (hf : ∀ b x, (f b x).Spent c 0) (l : List α) (b : β) : (l.foldlM f b).Spent c 0 := by
  induction l generalizing b with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact bind (hf b x) ih le_rfl
theorem gathered {V : ι → Type} (d : (i : ι) → V i) {x : (i : ι) → Prog Q R (V i)} (h : ∀ i, (x i).Spent c 0) (l : List ι) : (gather d x l).Spent c 0 := by
  induction l with
  | nil => trivial
  | cons i l ih => exact bind (h i) (fun _ => map ih) le_rfl
theorem aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n} (h : p.Spent (Sum.elim c fun _ => 0) n) :
    (Common.aside ν p).Spent c n := by
  refine map (serve ?_ h _)
  rintro (z | z) T
  · exact map (call le_rfl)
  · simp only [keeps]; split
    exacts [trivial, map fun _ => trivial]
theorem calls {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Spent (fun x => (o x).toNat) n) : p.Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem costs {p : Prog Q R α} {n : ℕ} (h : p.Spent c n) : Costs c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {d : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P d) (hf : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (d >>= f) := by
  induction d with
  | ret a => exact hf a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_seq {P' : β → Prop} (d : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (d >>= f) :=
  leaves_bind (leaves_true d) fun a _ => hf a
theorem leaves_map {P' : β → Prop} (d : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> d) := leaves_seq d (f := fun a => Pure.pure (f a)) hf
theorem leaves_serve {P : α → Prop} {d : Prog Q R α} (h : Leaves P d) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (P ·.1) (d.serve k s) := by
  induction d generalizing s with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b) s
  | ask x f ih => exact leaves_seq (k x s) fun r => ih r.1 (h r.1) r.2
end Spend

section Named
variable {f : Q → Option ι} {f' : Q' → Option ι} {n : Finset ι → Prop} (down : ∀ S S', S ⊆ S' → n S' → n S)
/-- The weight 1 on calls that name a value outside `S`. -/
def outside (f : Q → Option ι) (S : Finset ι) (x : Q) : ℕ := if ∀ b ∈ f x, b ∈ S then 0 else 1
include down
theorem few_less {p : Prog Q R α} {S S' : Finset ι} (h : Names f n p S') (e : S ⊆ S') : Names f n p S := by
  induction p generalizing S S' with
  | ret a => exact down _ _ e h
  | draw l k ih => exact fun b => ih b (h b) e
  | ask x k ih => exact fun r => ih r (h r) (union_subset_union_left e)
theorem few_bind {P : α → Prop} {p : Prog Q R α} {k : α → Prog Q R β} {S : Finset ι} (hp : p.Spent (outside f S) 0) (hl : Leaves P p)
    (hk : ∀ a, P a → Names f n (k a) S) : Names f n (p >>= k) S := by
  induction p with
  | ret a => exact hk a hl
  | draw l g ih => exact fun b => ih b (hp b) (hl b)
  | ask x g ih =>
    have e : (f x).toFinset ⊆ S := fun b hb => by
      have := hp.1
      rw [outside] at this
      split at this
      exacts [‹∀ b ∈ f x, b ∈ S› b (by simpa using hb), by omega]
    exact fun r => few_less down (ih r (Spend.le (hp.2 r) (Nat.sub_le ..)) (hl r)) (union_subset Subset.rfl e)
theorem few_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Finset ι → Prop}
    (hh : ∀ x s S S', I s S → (∀ b ∈ S, b ∈ S') → (∀ b ∈ f x, b ∈ S') → (h x s).Spent (outside f' S') 0 ∧ Leaves (I ·.2 S') (h x s))
    {p : Prog Q R α} {S : Finset ι} (hp : Names f n p S) {s : σ} (hs : I s S) : Names f' n (p.serve h s) S := by
  induction p generalizing s S with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih =>
    have := hh x s S (S ∪ (f x).toFinset) hs (fun b hb => mem_union_left _ hb) fun b hb => mem_union_right _ (by simpa using hb)
    exact few_less down (few_bind down this.1 this.2 fun r hr => ih r.1 (hp r.1) hr) subset_union_left
omit down in
theorem few_map {p : Prog Q R α} {S : Finset ι} (g : α → β) (h : Names f n p S) : Names f n (g <$> p) S := by
  induction p generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
end Named

/-! ## The gates -/
variable {T : Sorts} {D : Design T} {g : ℕ} (π : Plan D g) (N : ℕ)
/-- The acts by which a party loads a working key. -/
def Act.loads : Act T → Prop | .stream _ _ _ (.other _) | .point .. | .piece .. => True | _ => False
variable {π}
/-- An order to the honest code. -/
def order (w : Serving D g) (y : (π.at' w).Move) (l : Option (π.Loaded w)) : π.Gated ((π.at' w).Reply y) := call (R := Plan.Call.Reply π) (.inr ⟨⟨w, y⟩, l⟩)
/-- The attempts in use after a move with the reply `r`. -/
def usedAfter (U : Finset (Serving D g × ℕ)) (w : Serving D g) : (y : (π.at' w).Move) → (π.at' w).Reply y → Finset (Serving D g × ℕ)
  | .commit _ a, some _ => insert (w, a) U
  | _, _ => U
/-- The moves that the gates answer alone. -/
def Team.Kept {t : Team} : t.Move → Prop | .key .. | .fix _ | .read _ => True | _ => False
theorem gates_job (v pub) (w : Serving D g) {y : (π.at' w).Move} (hy : ¬ Team.Kept y) (s : π.Gates) : π.gates N v pub (.inr ⟨w, y⟩) s =
    match (π.at' w).gate y with
    | none => (·, s) <$> order w y none
    | some (none, no) => if w ∈ s.served then (·, s) <$> order w y none else pure (no, s)
    | some (some j, no) => if s.born ∧ ∀ i a, y = .commit i a → (w, a) ∈ s.used ∨ #s.used < N then π.load s w j >>= fun o => o.elim (pure (no, s)) fun l =>
        (fun r => (r, { s with served := insert w s.served, used := usedAfter s.used w y r })) <$> order w y (some l) else pure (no, s) := by
  rcases y with z | _ | _ | _ | j | ⟨j, x⟩ | ⟨j, k⟩ | ⟨j, a⟩ | ⟨j, k, i, u⟩ | x | z | ⟨j, k, u⟩ | ⟨j, k, u⟩ | ⟨j, k, u⟩
  case key | fix | read => exact (hy trivial).elim
  case late =>
    cases x
    all_goals first
      | rfl
      | exact ite_congr rfl (fun _ => congrArg _ (funext fun o => by cases o <;> rfl)) fun _ => rfl
  case commit =>
    refine ite_congr rfl (fun _ => congrArg _ (funext fun o => ?_)) fun _ => rfl
    cases o
    exacts [rfl, congrArg (· <$> _) (funext fun r => by cases r <;> rfl)]
  all_goals first
    | rfl
    | exact ite_congr rfl (fun _ => congrArg _ (funext fun o => by cases o <;> rfl)) fun _ => rfl
variable {c : π.Call → ℕ} (load : ∀ x, Act.loads x → c (.inl (.inr x)) = 0)
include load
theorem spent_all (w j) {x} (hx : ∀ X U, Act.loads (x X U)) : (π.all w j x).Spent c 0 :=
  Spend.foldlM (fun _ _ => Spend.map (Spend.call (load _ (hx _ _)).le)) _ _
theorem spent_load (s w j) : (π.load s w j).Spent c 0 := by
  refine Spend.bind (b := 0) (spent_all load w j fun _ _ => trivial) (fun r => Spend.ite (fun _ => trivial) fun _ => ?_) le_rfl
  split
  exacts [Spend.map (Spend.call (load (.point ..) trivial).le), Spend.map (spent_all load w j fun _ _ => trivial)]
/-- What the gates pass on for one call. -/
theorem spent_gates (v pub) (x : (Bytes ⊕ Act T) ⊕ π.Job) (s : π.Gates) {n : ℕ} (hash : ∀ z, x = .inl (.inl z) → c (.inl (.inl z)) ≤ n)
    (act : ∀ y, x = .inl (.inr y) → ¬ π.Barred s y → c (.inl (.inr y)) ≤ n) (bear : ∀ g b k, c (.inl (.inr (.bear g b k))) = 0)
    (job : ∀ w y l, x = .inr ⟨w, y⟩ → ¬ Team.Kept y → ((π.at' w).gate y = none → l = none) → c (.inr ⟨⟨w, y⟩, l⟩) ≤ n) :
    (π.gates N v pub x s).Spent c n := by
  rcases x with (z | y) | ⟨w, y⟩
  · exact Spend.map (Spend.call (hash z rfl))
  · cases y
    case bear => exact Spend.map (Spend.call ((bear ..).le.trans (Nat.zero_le _)))
    all_goals exact Spend.ite (fun _ => trivial) fun b => Spend.map (Spend.call (act _ rfl b))
  · by_cases hy : Team.Kept y
    · cases y <;> first | exact hy.elim | trivial
    rw [gates_job N v pub w hy]
    split
    · exact Spend.map (Spend.call (job w y _ rfl hy fun _ => rfl))
    · exact Spend.ite (fun _ => Spend.map (Spend.call (job w y _ rfl hy fun _ => rfl))) fun _ => trivial
    · rename_i j no e
      refine Spend.ite (fun _ => Spend.bind (b := n) (spent_load load s w j) (fun o => ?_) (by omega)) fun _ => trivial
      cases o
      exacts [trivial, Spend.map (Spend.call (job w y _ rfl hy (by simp [e])))]
omit load in
/-- Only the working key of the call joins those that have served. -/
theorem gates_served (v pub) (x : (Bytes ⊕ Act T) ⊕ π.Job) (s : π.Gates) :
    Leaves (fun r => ∀ w ∈ r.2.served, w ∈ s.served ∨ x.getRight?.map (·.1) = some w) (π.gates N v pub x s) := by
  rcases x with (z | y) | ⟨w, y⟩
  · exact Spend.leaves_map _ fun _ _ => .inl
  · cases y
    case bear => exact Spend.leaves_map _ fun _ _ => .inl
    all_goals
      simp only [Plan.gates]
      split
      exacts [fun _ => .inl, Spend.leaves_map _ fun _ _ => .inl]
  · by_cases hy : Team.Kept y
    · cases y <;> first | exact hy.elim | exact fun _ => .inl
    rw [gates_job N v pub w hy]
    split
    · exact Spend.leaves_map _ fun _ _ => .inl
    · split
      exacts [Spend.leaves_map _ fun _ _ => .inl, fun _ => .inl]
    · split
      · refine Spend.leaves_seq _ fun o => ?_
        cases o
        exacts [fun _ => .inl, Spend.leaves_map _ fun _ w' h => (Set.mem_insert_iff.1 h).elim (fun e => .inr (congrArg some e.symm)) .inl]
      · exact fun _ => .inl

end KeyMoves.OnEngine
