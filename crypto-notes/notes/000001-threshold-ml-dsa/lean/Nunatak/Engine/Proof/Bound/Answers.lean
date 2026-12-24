import Nunatak.Engine.Proof.Bound.Calls
/-! # Answers that a result carries

`AnswersFrom made g p`: on every path of `p`, each pair of a point and a value that `g` lists for the result is a call of the
path with its answer, or is in `made`. Under the table of random oracles the last table then holds these values. The
honest dealer's reply carries the answers of its two MACs. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine

section General
variable {Z α β : Type} {V : Z → Type}
/-- On every path, each point and value that `g` lists for the result was called with that answer, or is in `made`. -/
def AnswersFrom (g : α → List (Σ z, V z)) : List (Σ z, V z) → Prog Z V α → Prop
  | made, .ret a => ∀ e ∈ g a, e ∈ made
  | made, .draw _ k => ∀ b, AnswersFrom g made (k b)
  | made, .ask z k => ∀ v, AnswersFrom g (⟨z, v⟩ :: made) (k v)

theorem AnswersFrom.mono {g : α → List (Σ z, V z)} {p : Prog Z V α} {m m' : List (Σ z, V z)} (h : AnswersFrom g m p)
    (hm : ∀ e ∈ m, e ∈ m') : AnswersFrom g m' p := by
  induction p generalizing m m' with
  | ret a => exact fun e he => hm e (h e he)
  | draw l k ih => exact fun b => ih b (h b) hm
  | ask z k ih =>
    intro v
    refine ih v (h v) fun e he => ?_
    rcases List.mem_cons.1 he with rfl | he
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hm e he)
theorem answersFrom_bind {g : β → List (Σ z, V z)} {p : Prog Z V α} {f : α → Prog Z V β}
    (hf : ∀ a m, AnswersFrom g m (f a)) (m : List (Σ z, V z)) : AnswersFrom g m (p >>= f) := by
  induction p generalizing m with
  | ret a => exact hf a m
  | draw l k ih => exact fun b => ih b m
  | ask z k ih => exact fun v => ih v _
theorem answersFrom_bind_sup {g : β → List (Σ z, V z)} {p : Prog Z V α} {f : α → Prog Z V β} {m : List (Σ z, V z)}
    (hf : ∀ a m', (∀ e ∈ m, e ∈ m') → AnswersFrom g m' (f a)) : AnswersFrom g m (p >>= f) := by
  induction p generalizing m with
  | ret a => exact hf a m fun _ h => h
  | draw l k ih => exact fun b => ih b hf
  | ask z k ih =>
    intro v
    exact ih v fun a m' h => hf a m' fun e he => h e (List.mem_cons_of_mem _ he)
theorem answersFrom_bind_comp {g₁ : α → List (Σ z, V z)} {g : β → List (Σ z, V z)} {p : Prog Z V α}
    {f : α → Prog Z V β} {m : List (Σ z, V z)} (hp : AnswersFrom g₁ m p)
    (hf : ∀ a m', (∀ e ∈ g₁ a, e ∈ m') → (∀ e ∈ m, e ∈ m') → AnswersFrom g m' (f a)) : AnswersFrom g m (p >>= f) := by
  induction p generalizing m with
  | ret a => exact hf a m hp fun _ h => h
  | draw l k ih => exact fun b => ih b (hp b) hf
  | ask z k ih =>
    intro v
    exact ih v (hp v) fun a m' h₁ h₂ => hf a m' h₁ fun e he => h₂ e (List.mem_cons_of_mem _ he)
theorem answersFrom_call_bind {m} {g : β → List (Σ z, V z)} (z : Z) {f : V z → Prog Z V β}
    (hf : ∀ v, AnswersFrom g (⟨z, v⟩ :: m) (f v)) : AnswersFrom g m (call z >>= f) := hf

/-- **The table holds the answers that a result lists.** -/
theorem lawWith_ro_answers (ν : (z : Z) → PMF (V z)) {g : α → List (Σ z, V z)} {m : List (Σ z, V z)} {p : Prog Z V α}
    (hp : AnswersFrom g m p) (T : Tab V) (hT : ∀ e ∈ m, T e.1 = some e.2) :
    ∀ r ∈ (lawWith (ro ν) p T).support, ∀ e ∈ g r.1, r.2 e.1 = some e.2 := by
  induction p generalizing m T with
  | ret a =>
    intro r hr e he
    obtain rfl := mem_lawWith_pure.1 hr
    exact hT e (hp e he)
  | draw l k ih =>
    intro r hr e he
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp b) T hT r hb e he
  | ask z k ih =>
    intro r hr e he
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨e1, e2⟩ := mem_ro ν hu
    refine ih u.1 (hp u.1) u.2 (fun e' he' => ?_) r hb e he
    rcases List.mem_cons.1 he' with rfl | hm'
    · rw [e1]; simp
    · obtain ⟨z', v'⟩ := e'
      have ht := hT ⟨z', v'⟩ hm'
      by_cases h : z' = z
      · subst h
        rw [e1]; simp only [update_self]
        rw [e2 v' ht]
      · rw [e1, update_of_ne h]; exact ht
/-- The same under the host of a plain world beside random oracles, for the points of the oracles. -/
theorem lawWith_rh_answers (ν : (z : Z) → PMF (V z)) {g : α → List (Σ z, V z)} {m : List (Σ z, V z)}
    {p : Prog (Empty ⊕ Z) (Two (fun _ : Empty => Unit) V) α}
    (hp : AnswersFrom (V := Two (fun _ : Empty => Unit) V) (fun a => (g a).map fun e => ⟨.inr e.1, e.2⟩)
      (m.map fun e => ⟨.inr e.1, e.2⟩) p) (T : Tab V) (hT : ∀ e ∈ m, T e.1 = some e.2) :
    ∀ r ∈ (lawWith (rh ν) p T).support, ∀ e ∈ g r.1, r.2 e.1 = some e.2 := by
  induction p generalizing m T with
  | ret a =>
    intro r hr e he
    obtain rfl := mem_lawWith_pure.1 hr
    obtain ⟨z, v⟩ := e
    obtain ⟨⟨z', v'⟩, he', h'⟩ := List.mem_map.1 (hp _ (List.mem_map_of_mem he))
    simp only [Sigma.mk.inj_iff, Sum.inr.injEq] at h'
    obtain ⟨rfl, h''⟩ := h'
    obtain rfl := eq_of_heq h''
    exact hT _ he'
  | draw l k ih =>
    intro r hr e he
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp b) T hT r hb e he
  | ask y k ih =>
    intro r hr e he
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases y with q | z
    · exact q.elim
    · obtain ⟨e1, e2⟩ := mem_ro ν hu
      refine ih u.1 (m := ⟨z, u.1⟩ :: m) (hp u.1) u.2 (fun e' he' => ?_) r hb e he
      rcases List.mem_cons.1 he' with rfl | hm'
      · rw [e1]; simp
      · obtain ⟨z', v'⟩ := e'
        have ht := hT ⟨z', v'⟩ hm'
        by_cases h : z' = z
        · subst h
          rw [e1]; simp only [update_self]
          rw [e2 v' ht]
        · rw [e1, update_of_ne h]; exact ht
end General

section Dealer
variable {F : Field₂} {M : EtaMac}
/-- The two MACs that the honest dealer's reply carries, with their answers. -/
def dealerMacs (seedA seedB : Sid → Seed F M) (s : Sid) (out : (PartOne F M × B32) × (PartTwo F M × B32)) :
    List (Σ y : Call F M, Call.Reply F M y) :=
  [⟨.mac (seedA s).linkMac (.one out.1.1), out.1.2⟩, ⟨.mac (seedB s).linkMac (.two out.2.1), out.2.2⟩]

theorem dealer_answers (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Sid → Seed F M) (keyA keyB : ModPair)
    (m : List (Σ y : Call F M, Call.Reply F M y)) :
    AnswersFrom (dealerMacs seedA seedB s) m (dealer A rq s seedA seedB keyA keyB) := by
  dsimp only [dealer, ask']
  repeat' (first
    | refine answersFrom_call_bind _ fun _ => ?_
    | refine answersFrom_bind (fun _ _ => ?_) _
    | split)
  intro e he
  simp only [dealerMacs, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
  rcases he with rfl | rfl <;> simp
end Dealer
end Nunatak.Engine.Bound
