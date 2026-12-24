import Quantum.Proof.BridgeParts
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Pruning a tree to the outcomes that can happen, and counts read on paths

The pruned tree follows the set of vectors that can reach each node along some path of the shadow. An outcome that no
such vector makes possible, and the rest of a tree after a layer that no answers pass, become a default output. Only
outcomes of chance zero change, so the law stays, and each path of the skeleton is then a path of the shadow. -/
noncomputable section
namespace Quantum
open Classical Common Matrix
variable {Q α β γ : Type} {R : Q → Type} {S : Regs}

/-! ## Paths that end, and programs whose calls are marked -/
/-- A path of p inside the supports of its draws that ends at the result b, with its calls. -/
inductive Ends : Prog Q R β → List ((x : Q) × R x) → β → Prop
  | ret (b : β) : Ends (.ret b) [] b
  | ask (x : Q) (k : R x → Prog Q R β) (r l b) : Ends (k r) l b → Ends (.ask x k) (⟨x, r⟩ :: l) b
  | draw {γ : Type} (p : PMF γ) (k : γ → Prog Q R β) (c l b) : c ∈ p.support → Ends (k c) l b → Ends (.draw p k) l b
/-- Each call on each path is marked by a. -/
def Marks (a : Q → Bool) : Prog Q R β → Prop
  | .ret _ => True
  | .draw p k => ∀ c ∈ p.support, Marks a (k c)
  | .ask x k => a x ∧ ∀ r, Marks a (k r)
theorem marks_of_plain {a : Q → Bool} {f : Prog Q R β} {j : ℕ} (h : Law.Plain a f j) : Marks a f := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2.2 r)⟩
theorem Marks.bind {a : Q → Bool} {p : Prog Q R β} {g : β → Prog Q R γ} (h : Marks a p) (hg : ∀ b, Marks a (g b)) :
    Marks a (p >>= g) := by
  induction p with
  | ret b => exact hg b
  | draw q k ih => exact fun c hc => ih c (h c hc)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem marks_each {a : Q → Bool} (n : ℕ) (f : Fin n → Prog Q R β) (h : ∀ i, Marks a (f i)) : Marks a (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih _ fun i => h i.succ).bind fun _ => trivial
theorem marks_every {a : Q → Bool} {f : S.X → Prog Q R S.V} (h : ∀ x, Marks a (f x)) : Marks a (every f) :=
  (marks_each _ _ fun _ => h _).bind fun _ => trivial
theorem Ends.filter_eq {a : Q → Bool} {p : Prog Q R β} {l b} (h : Ends p l b) (m : Marks a p) :
    l.filter (fun y => !a y.1) = [] := by
  induction h with
  | ret b => rfl
  | ask x k r l b _ ih => rw [List.filter_cons_of_neg (by simpa using m.1)]; exact ih (m.2 r)
  | draw p k c l b hc _ ih => exact ih (m c hc)
theorem Ends.walk {p : Prog Q R β} {g : β → Prog Q R γ} {l b l' e} (h : Ends p l b) (w : Walk (g b) l' e) :
    Walk (p >>= g) (l ++ l') e := by
  induction h with
  | ret b => exact w
  | ask x k r l b _ ih => exact .ask x (fun r => k r >>= g) r _ e (ih w)
  | draw q k c l b hc _ ih => exact .draw q (fun c => k c >>= g) c _ e hc (ih w)
/-- Two continuations need to be alike only at the results that a path reaches. -/
theorem alike_bind_ends {p : Prog Q R β} {g g' : β → Prog Q R γ} (h : ∀ l b, Ends p l b → Alike (g b) (g' b)) :
    Alike (p >>= g) (p >>= g') := by
  induction p with
  | ret b => exact h [] b (.ret b)
  | draw q k ih => exact Alike.draw q fun c hc => ih c fun l b e => h l b (.draw q k c l b hc e)
  | ask x k ih => exact .ask x fun r => ih r fun l b e => h _ b (.ask x k r l b e)
theorem walk_ret {x : β} {l e} (w : Walk (.ret x : Prog Q R β) l e) : l = [] ∧ e = none := by
  cases w; exact ⟨rfl, rfl⟩

/-! ## Counts on paths -/
theorem walkCalls : WalkCalls := fun Q α R c p n => by
  constructor
  · intro h l e w
    induction w generalizing n with
    | stop p => simp
    | wait x k => simpa using h.1
    | ask x k r l e _ ih =>
      have := ih _ (h.2 r); have h1 := h.1
      cases hx : c x <;> simp only [List.filter_cons, hx, if_true, List.length_cons, Bool.toNat_true, Bool.toNat_false,
        Bool.false_eq_true, if_false] at this h1 ⊢ <;> omega
    | draw q k b l e hb _ ih => exact ih _ (h b hb)
  · intro h
    induction p generalizing n with
    | ret a => trivial
    | draw q k ih => exact fun b hb => ih b _ fun l e w => h l e (.draw q k b l e hb w)
    | ask x k ih =>
      refine ⟨by simpa using h [] _ (.wait x k), fun r => ih r _ fun l e w => ?_⟩
      have := h _ e (.ask x k r l e w)
      cases hx : c x <;> simp only [List.filter_cons, hx, if_true, List.length_cons, Bool.toNat_true, Bool.toNat_false,
        Bool.false_eq_true, if_false] at this ⊢ <;> omega

/-! ## The pruned tree -/
/-- The vectors after the outcome o, from vectors of Ψ at which o can happen. -/
def afterAct {m : ℕ} (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) (o : Fin (m + 1)) (Ψ : Set (S.Basis → ℂ)) :
    Set (S.Basis → ℂ) := {φ | ∃ ψ ∈ Ψ, o ∈ (born op ψ).support ∧ φ = op o *ᵥ ψ}
/-- The vectors after a layer, at the values that some answers give to its routines. -/
def afterLayer (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (Ψ : Set (S.Basis → ℂ)) : Set (S.Basis → ℂ) :=
  {φ | ∃ ψ ∈ Ψ, ∃ w v, Ends (every f) w v ∧ φ = shift l v ψ}
variable [Nonempty α]
def Tree.prune : Tree S Q R α → Set (S.Basis → ℂ) → Tree S Q R α
  | .ret a, _ => .ret a
  | .draw p k, Ψ => .draw p fun b => (k b).prune Ψ
  | .ask x k, Ψ => .ask x fun r => (k r).prune Ψ
  | .act m op k, Ψ => .act m op fun o =>
      if (afterAct op o Ψ).Nonempty then (k o).prune (afterAct op o Ψ) else .ret (Classical.arbitrary α)
  | .layer l f k, Ψ => .layer l f
      (if (afterLayer l f Ψ).Nonempty then k.prune (afterLayer l f Ψ) else .ret (Classical.arbitrary α))
theorem caps_prune {o : Q → Bool} {ok : Prog Q R S.V → Prop} {t : Tree S Q R α} {q d h : ℕ} (Ψ : Set (S.Basis → ℂ))
    (c : t.Caps o ok q d h) : (t.prune Ψ).Caps o ok q d h := by
  induction t generalizing Ψ q d h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b Ψ (c b hb)
  | ask x k ih => exact ⟨c.1, fun r => ih r Ψ (c.2 r)⟩
  | act m op k ih =>
    refine ⟨c.1, fun i => ?_⟩
    dsimp only
    split_ifs
    · exact ih i _ (c.2 i)
    · trivial
  | layer l f k ih =>
    refine ⟨c.1, c.2.1, c.2.2.1, ?_⟩
    split_ifs
    · exact ih _ c.2.2.2
    · trivial
theorem alike_prune (t : Tree S Q R α) {Ψ : Set (S.Basis → ℂ)} {ψ} (h : ψ ∈ Ψ) :
    Alike ((t.prune Ψ).shadow ψ) (t.shadow ψ) := by
  induction t generalizing Ψ ψ with
  | ret a => exact .ret a
  | draw p k ih => exact Alike.draw p fun b _ => ih b h
  | ask x k ih => exact .ask x fun r => ih r h
  | act m op k ih =>
    refine Alike.draw (born op ψ) fun o ho => ?_
    have mem : op o *ᵥ ψ ∈ afterAct op o Ψ := ⟨ψ, h, ho, rfl⟩
    dsimp only
    rw [if_pos ⟨_, mem⟩]; exact ih o mem
  | layer l f k ih =>
    refine alike_bind_ends fun w v e => ?_
    have mem : shift l v ψ ∈ afterLayer l f Ψ := ⟨ψ, h, w, v, e, rfl⟩
    rw [if_pos ⟨_, mem⟩]; exact ih mem
theorem paths_prune {a o : Q → Bool} {ok : Prog Q R S.V → Prop} (hok : ∀ f, ok f → ∃ j, Law.Plain a f j)
    {t : Tree S Q R α} {q d h : ℕ} {Ψ : Set (S.Basis → ℂ)} (c : t.Caps o ok q d h) (n : Ψ.Nonempty) {l e}
    (w : Walk (t.prune Ψ).skel l e) :
    ∃ ψ ∈ Ψ, ∃ l', Walk (t.shadow ψ) l' e ∧ l.filter (fun y => !a y.1) = l'.filter fun y => !a y.1 := by
  have quiet (t : Tree S Q R α) (Ψ : Set (S.Basis → ℂ)) (n : Ψ.Nonempty) : ∃ ψ ∈ Ψ, ∃ l',
      Walk (t.shadow ψ) l' none ∧ ([] : List ((x : Q) × R x)).filter (fun y => !a y.1) = l'.filter fun y => !a y.1 :=
    ⟨_, n.some_mem, [], .stop _, rfl⟩
  induction t generalizing Ψ q d h l e with
  | ret x => obtain ⟨rfl, rfl⟩ := walk_ret w; exact quiet _ _ n
  | draw p k ih =>
    cases w with
    | stop => exact quiet _ _ n
    | draw _ _ b _ _ hb w =>
      obtain ⟨ψ, hψ, l', w', e'⟩ := ih b (c b hb) n w
      exact ⟨ψ, hψ, l', .draw p _ b l' _ hb w', e'⟩
  | ask x k ih =>
    cases w with
    | stop => exact quiet _ _ n
    | wait => exact ⟨_, n.some_mem, [], .wait x _, rfl⟩
    | ask _ _ r l _ w =>
      obtain ⟨ψ, hψ, l', w', e'⟩ := ih r (c.2 r) n w
      exact ⟨ψ, hψ, _, .ask x _ r l' _ w', by simp only [List.filter_cons, e']⟩
  | act m op k ih =>
    cases w with
    | stop => exact quiet _ _ n
    | draw _ _ i _ _ _ w =>
      dsimp only at w
      split_ifs at w with live
      · obtain ⟨_, ⟨ψ, hψ, hi, rfl⟩, l', w', e'⟩ := ih i (c.2 i) live w
        exact ⟨ψ, hψ, l', .draw (born op ψ) _ i l' _ hi w', e'⟩
      · obtain ⟨rfl, rfl⟩ := walk_ret w; exact quiet _ _ n
  | layer s f k ih =>
    change Walk (Tree.skel (if _ then _ else _)) l e at w
    split_ifs at w with live
    · obtain ⟨_, ⟨ψ, hψ, u, v, hu, rfl⟩, l', w', e'⟩ := ih c.2.2.2 live w
      have m : Marks a (every f) := marks_every fun x => (hok _ (c.1 x)).elim fun _ => marks_of_plain
      exact ⟨ψ, hψ, u ++ l', hu.walk w', by rw [List.filter_append, hu.filter_eq m, List.nil_append, e']⟩
    · obtain ⟨rfl, rfl⟩ := walk_ret w; exact quiet _ _ n
theorem prune : Prune := fun _ _ _ _ _ t ψ _ ⟨_, _, _, _, _, c, hok⟩ =>
  ⟨t.prune {ψ}, fun _ _ _ _ _ c' => caps_prune _ c', fun _ _ w => by
    obtain ⟨_, rfl, l', w', e'⟩ := paths_prune hok c (Set.singleton_nonempty ψ) w
    exact ⟨l', w', e'⟩, alike_prune t rfl⟩
end Quantum
