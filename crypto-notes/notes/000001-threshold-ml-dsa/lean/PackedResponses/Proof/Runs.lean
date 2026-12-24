import PackedResponses.Proof.Tools
import PackedResponses.Proof.Graph
/-! # Runs of the game: the log, single use and the last worker of each label -/
set_option linter.unusedSectionVars false
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
variable {Q S : Type} {R : Q → Type}

/-- A property of each step along a fixed list of calls. -/
def Along (nx : S → Q → S) (p : S → Q → Prop) : S → List Q → Prop
  | _, [] => True
  | s, x :: xs => p s x ∧ Along nx p (nx s x) xs
theorem Along.trace {nx : S → Q → S} {f f' : S → (x : Q) → R x} {xs s} (h : Along nx (fun s x => f s x = f' s x) s xs) :
    trace nx f s xs = trace nx f' s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [Proof.trace, Proof.trace, h.1, ih h.2]
theorem Along.mono {nx : S → Q → S} {p p' : S → Q → Prop} (I : S → Prop) (keep : ∀ s x, I s → I (nx s x))
    (imp : ∀ s x, I s → p s x → p' s x) {xs s} (h : Along nx p s xs) (hs : I s) : Along nx p' s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih => exact ⟨imp s x hs h.1, ih h.2 (keep s x hs)⟩
theorem Along.and {nx : S → Q → S} {p p' : S → Q → Prop} {xs s} (h : Along nx p s xs) (h' : Along nx p' s xs) :
    Along nx (fun s x => p s x ∧ p' s x) s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih => exact ⟨⟨h.1, h'.1⟩, ih h.2 h'.2⟩
theorem trace_affine {G : Type} [AddCommGroup G] (nx : S → Q → S) (f : G → S → (x : Q) → R x)
    (h : ∀ a b c s x, f a s x = f b s x → f (a + c - b) s x = f c s x) (a b c : G) (xs : List Q) (s : S)
    (e : trace nx (f a) s xs = trace nx (f b) s xs) : trace nx (f (a + c - b)) s xs = trace nx (f c) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [trace, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e ⊢
    exact ⟨h a b c s x e.1, ih _ e.2⟩

variable {P α : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ} (G : Setting L)
def nx (log : Log L) (x : Call L) : Log L := if G.Passes log x then Setting.next log x else log
def wrap (value : Log L → (x : Call L) → x.Value) (log : Log L) (x : Call L) : Option x.Value :=
  if G.Passes log x then some (value log x) else none
theorem play_eq (value : Log L → (x : Call L) → x.Value) (A : Adversary L α) :
    G.play value A = lawWith (host (nx G) (wrap G value)) A [] := by
  unfold Setting.play
  congr 1
  funext x log
  unfold host nx wrap
  split_ifs <;> rfl
theorem sub_nx (log : Log L) (x : Call L) : log ⊆ nx G log x := by
  unfold nx
  split_ifs
  · cases x <;> simp [Setting.next]
  · exact List.Subset.refl _
theorem mem_nx {log : Log L} {c : Call L} {z : L.Lab × P} (h : z ∈ nx G log c) :
    z ∈ log ∨ c = .respond z.1 z.2 ∧ G.Passes log c := by
  unfold nx at h
  split_ifs at h with p
  · cases c with
    | respond x i => rcases List.mem_cons.1 h with rfl | h; exacts [.inr ⟨rfl, p⟩, .inl h]
    | _ => exact .inl h
  · exact .inl h
theorem along_final (xs : List (Call L)) (s : Log L) : s ⊆ xs.foldl (nx G) s ∧
    Along (nx G) (fun s' x => nx G s' x ⊆ xs.foldl (nx G) s) s xs := by
  induction xs generalizing s with
  | nil => exact ⟨List.Subset.refl _, trivial⟩
  | cons x xs ih => exact ⟨List.Subset.trans (sub_nx G s x) (ih _).1, (ih _).1, (ih _).2⟩

/-- Each response came from a state, and a state responded once. -/
def Inv (log : Log L) : Prop := (∀ x i, (x, i) ∈ log → (i, L.cls x i) ∈ G.St) ∧
  ∀ x x' i, (x, i) ∈ log → (x', i) ∈ log → L.cls x i = L.cls x' i → x = x'
theorem inv_nil : Inv G [] := ⟨by simp, by simp⟩
theorem inv_nx (log : Log L) (c : Call L) (h : Inv G log) : Inv G (nx G log c) := by
  refine ⟨fun x i m => ?_, fun x x' i m m' e => ?_⟩
  · rcases mem_nx G m with m | ⟨rfl, p⟩; exacts [h.1 x i m, p.2.2.1]
  · rcases mem_nx G m with a | ⟨e₁, p⟩ <;> rcases mem_nx G m' with a' | ⟨e', p'⟩
    · exact h.2 x x' i a a' e
    · subst e'; exact absurd e (p'.2.2.2 x a)
    · subst e₁; exact absurd e.symm (p.2.2.2 x' a')
    · cases e₁.symm.trans e'; rfl
theorem inv_final (xs : List (Call L)) (s : Log L) (h : Inv G s) : Inv G (xs.foldl (nx G) s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (inv_nx G s x h)

theorem worker {log : Log L} {x : L.Lab} {i : P} (p : G.Passes log (.respond x i)) : i ∈ L.W x \ G.C :=
  mem_sdiff.2 ⟨p.2.1, G.honest _ p.2.2.1⟩
theorem few : #G.C ≤ ρ.f := G.U₀.2 ▸ card_le_card G.holds
/-- All honest workers have responded. -/
def Rel (log : Log L) (x : L.Lab) : Prop := ∀ g ∈ L.W x \ G.C, (x, g) ∈ log
/-- The chosen worker of a label responds last, or never. -/
def Last (piv : L.Lab → P) (log : Log L) (c : Call L) : Prop :=
  ∀ x i, c = .respond x i → G.Passes log c → (G.Others log x i ↔ i = piv x)
theorem not_rel {s : Log L} {x : L.Lab} (h : ¬ Rel G s x) : ∃ g, g ∈ L.W x \ G.C ∧ (x, g) ∉ s := by
  by_contra t
  exact h fun g hg => by_contra fun m => t ⟨g, hg, m⟩
theorem exists_last [Nonempty P] (xs : List (Call L)) (s : Log L) : ∃ piv : L.Lab → P,
    (∀ x, ¬ Rel G s x → piv x ∈ L.W x \ G.C ∧ (x, piv x) ∉ s) ∧ Along (nx G) (Last G piv) s xs := by
  induction xs generalizing s with
  | nil =>
    choose! piv h using fun x (h : ¬ Rel G s x) => not_rel G h
    exact ⟨piv, h, trivial⟩
  | cons c xs ih =>
    obtain ⟨piv, a, b⟩ := ih (nx G s c)
    by_cases r : ∃ x i, c = .respond x i ∧ G.Passes s c ∧ G.Others s x i
    · obtain ⟨x, i, rfl, p, o⟩ := r
      have rel : Rel G (nx G s (.respond x i)) x := fun g hg => by
        by_cases e : g = i
        · simp [nx, p, Setting.next, e]
        · exact sub_nx G _ _ (o g (mem_erase.2 ⟨e, hg⟩))
      refine ⟨update piv x i, fun x' h => ?_, fun x' i' e _ => ?_, b.mono (Rel G · x) (fun s c h g hg => sub_nx G _ _ (h g hg)) ?_ rel⟩
      · by_cases e : x' = x
        · subst e; rw [update_self]; exact ⟨worker G p, fun m => p.2.2.2 _ m rfl⟩
        · rw [update_of_ne e]
          have := a x' fun t => h fun g hg => (mem_nx G (t g hg)).elim id fun t => by cases t.1; exact absurd rfl e
          exact ⟨this.1, fun m => this.2 (sub_nx G _ _ m)⟩
      · cases e; simpa using o
      · intro s' c h l x' i' e p'
        subst e
        rw [update_of_ne fun e => by subst e; exact p'.2.2.2 _ (h _ (worker G p')) rfl]
        exact l _ _ rfl p'
    · have keep x (h : ¬ Rel G s x) : ¬ Rel G (nx G s c) x := fun t => by
        obtain ⟨g, hg, m⟩ := not_rel G h
        obtain ⟨e, p⟩ := (mem_nx G (t g hg)).resolve_left m
        refine r ⟨x, g, e, p, fun g' hg' => (mem_nx G (t g' (mem_erase.1 hg').2)).elim id fun e' => ?_⟩
        exact absurd (by have := e'.1.symm.trans e; cases this; rfl) (mem_erase.1 hg').1
      refine ⟨piv, fun x h => ⟨(a x (keep x h)).1, fun m => (a x (keep x h)).2 (sub_nx G _ _ m)⟩, fun x i e p => ?_, b⟩
      subst e
      refine iff_of_false (fun o => r ⟨x, i, rfl, p, o⟩) fun e => ?_
      refine (a x (keep x fun t => p.2.2.2 _ (t _ (worker G p)) rfl)).2 ?_
      simp [nx, p, Setting.next, ← e]
end PackedResponses.Proof
