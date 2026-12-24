import Glaze.Game.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Proof.Argument.Counted
/-! # An honest pool adds its written nodes and stands -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {V : Trail Γ} {C : Finset (Party Γ.ρ)} {W : Dig → Dig → Dig → Prop} {g : Bench Γ} {s₀ s s' : Finset Dig}

/-- A tree that is read over honest values has an honest top. -/
theorem ours_grow (h : Spine V C W s₀ g) {d : ℕ} {x : ℕ → Dig} {τ : HashTree Dig} (hx : ∀ j, Ours V C (x j))
    (r : Walks (Says V g) (HashTree.grow (fun l r => ora₃ (.tree l r)) d x) τ) : Ours V C τ.top := by
  induction d generalizing x τ with
  | zero => obtain rfl : τ = .leaf (x 0) := r
            exact hx 0
  | succ d ih =>
    simp only [HashTree.grow, walks_bind, walks_pure, walks_ora] at r
    obtain ⟨l, hl, r, hr, u, hu, rfl⟩ := r
    obtain k | k := says_tree h hu
    · exact .node k (ih hx hl) (ih (fun _ => hx _) hr)
    · exact .label (h.ours _ _ _ k).1
theorem leads_grown (h : Spine V C W s₀ g) {d p : ℕ} {x : ℕ → Dig} {τ : HashTree Dig} {W' : Dig → Dig → Dig → Prop}
    (sub : ∀ l r z, W l r z → W' l r z) (r : Walks (Says V g) (HashTree.grow (fun l r => ora₃ (.tree l r)) d x) τ) (lt : p < 2 ^ d) :
    Leads (Joined V W') d p (x p) τ.top :=
  (leads_grow r lt).mono fun _ _ _ k => (says_tree h ((walks_ora ..).1 k)).imp_right (sub _ _ _)
/-- The written nodes together with those of a list. -/
def With (W : Dig → Dig → Dig → Prop) (w : List (ℕ × (Dig × Dig) × Dig)) (l r z : Dig) : Prop := W l r z ∨ ∃ h, (h, (l, r), z) ∈ w
/-- What holds of a tree that is planted below the label `top`. -/
structure Sown (V : Trail Γ) (C : Finset (Party Γ.ρ)) (W : Dig → Dig → Dig → Prop) (s s' : Finset Dig) (d : ℕ) (x : ℕ → Dig) (top : Dig)
    (τ : HashTree Dig) (w : List (ℕ × (Dig × Dig) × Dig)) : Prop where
  grows : s ⊆ s'
  each : ∀ e ∈ w, V.label e.2.2 ∧ e.2.2 ∈ s' ∧ (e.2.2 = top ∨ e.2.2 ∉ s) ∧ Ours V C e.2.1.1 ∧ Ours V C e.2.1.2
  once : ∀ e ∈ w, ∀ e' ∈ w, e.2.2 = e'.2.2 → e = e'
  ours : Ours V C τ.top
  top : 0 < d → τ.top = top
  leads : ∀ p < 2 ^ d, Leads (Joined V (With W w)) d p (x p) τ.top
/-- One more written node above a planted tree and a tree that is read. -/
theorem Sown.fork {d : ℕ} {x y : ℕ → Dig} {top u : Dig} {τ l r : HashTree Dig} {w} (k : Sown V C W (insert u s) s' d y u τ w) (new : u ∉ s)
    (lab : V.label top) (old : top ∈ s) (hl : Ours V C l.top) (hr : Ours V C r.top)
    (left : ∀ p < 2 ^ d, Leads (Joined V (With W w)) d p (x p) l.top)
    (right : ∀ p < 2 ^ d, Leads (Joined V (With W w)) d p (x (2 ^ d + p)) r.top) :
    Sown V C W s s' (d + 1) x top (.fork top l r) ((d + 1, (l.top, r.top), top) :: w) := by
  have sub : s ⊆ s' := (subset_insert ..).trans k.grows
  have out (e) (he : e ∈ w) : e.2.2 ∉ s := (k.each e he).2.2.1.elim (fun c => c ▸ new) fun c m => c (mem_insert_of_mem m)
  have more (a b z) (j : Joined V (With W w) a b z) : Joined V (With W ((d + 1, (l.top, r.top), top) :: w)) a b z :=
    j.imp_right fun j => j.imp_right fun j => j.imp fun _ => List.mem_cons_of_mem _
  refine ⟨sub, fun e he => ?_, fun e he e' he' same => ?_, .label lab, fun _ => rfl, fun p lt => ?_⟩
  · obtain rfl | he := List.mem_cons.1 he
    · exact ⟨lab, sub old, .inl rfl, hl, hr⟩
    · obtain ⟨a, b, -, c⟩ := k.each e he
      exact ⟨a, b, .inr (out e he), c⟩
  · obtain rfl | he := List.mem_cons.1 he <;> obtain rfl | he' := List.mem_cons.1 he'
    · rfl
    · exact (out e' he' (same ▸ old)).elim
    · exact (out e he (same ▸ old)).elim
    · exact k.once e he e' he' same
  · refine ⟨l.top, r.top, .inr (.inr ⟨d + 1, List.mem_cons_self⟩), ?_⟩
    split
    · next c => exact (left p c).mono more
    · have := (right (p - 2 ^ d) (by omega)).mono more
      rwa [show 2 ^ d + (p - 2 ^ d) = p by omega] at this
theorem sown (h : Spine V C W s₀ g) {d p : ℕ} {x : ℕ → Dig} {top : Dig} {y} (hx : ∀ j, Ours V C (x j)) (lab : V.label top) (old : top ∈ s)
    (r : Moves V.step (plants g d x p top) s y s') : Sown V C W s s' d x top y.1 y.2 := by
  induction d generalizing x p top y s with
  | zero =>
    obtain ⟨rfl, rfl⟩ : y = (.leaf (x 0), []) ∧ s' = s := r
    exact ⟨subset_rfl, nofun, nofun, hx 0, nofun, fun p lt => by obtain rfl : p = 0 := by omega
                                                                 exact ⟨rfl, rfl⟩⟩
  | succ d ih =>
    by_cases c : p < 2 ^ d
    · simp only [plants, if_pos c, moves_bind, moves_pure, moves_up, walks_reads] at r
      obtain ⟨u, _, nd, z, t, rec, τ, _, ⟨grown, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := r
      obtain ⟨lu, new, rfl⟩ := (moves_node u).1 nd
      have k := ih hx (.inr lu) (mem_insert_self ..) rec
      exact k.fork new lab old k.ours (ours_grow h (fun _ => hx _) grown) k.leads fun p lt => leads_grown h (fun _ _ _ => .inl) grown lt
    · simp only [plants, if_neg c, moves_bind, moves_pure, moves_up, walks_reads] at r
      obtain ⟨u, _, nd, z, t, rec, τ, _, ⟨grown, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := r
      obtain ⟨lu, new, rfl⟩ := (moves_node u).1 nd
      have k := ih (fun _ => hx _) (.inr lu) (mem_insert_self ..) rec
      exact k.fork new lab old (ours_grow h hx grown) k.ours (fun p lt => leads_grown h (fun _ _ _ => .inl) grown lt) k.leads
/-- An entry after the writes is old or listed. -/
theorem written {w : List (ℕ × (Dig × Dig) × Dig)} {T : ℕ → Dig × Dig → Option Dig} {h y z}
    (e : w.foldl (fun (T : ℕ → Dig × Dig → Option Dig) x => update T x.1 (update (T x.1) x.2.1 (some x.2.2))) T h y = some z) : T h y = some z ∨ (h, y, z) ∈ w := by
  induction w generalizing T with
  | nil => exact .inl e
  | cons a w ih =>
    obtain k | k := ih e
    · dsimp only at k
      by_cases c : h = a.1
      · subst c
        rw [update_self] at k
        by_cases c' : y = a.2.1
        · subst c'
          rw [update_self] at k
          exact .inr (Option.some.inj k ▸ List.mem_cons_self)
        · exact .inl (update_of_ne c' _ (T a.1) ▸ k)
      · exact .inl (update_of_ne c _ T ▸ k)
    · exact .inr (List.mem_cons_of_mem _ k)
theorem moves_labels {n : ℕ} {v : Fin n → Seed} (r : Moves V.step (labels n) s v s') : s' = s ∧ ∀ i, ∃ l, V.label l ∧ v i = narrow l :=
  moves_each (P := fun _ a => ∃ l, V.label l ∧ a = narrow l) (fun _ _ _ _ k => by
    obtain ⟨l, k', rfl⟩ := (moves_map ..).1 k
    exact ⟨((moves_seed l).1 k').2, l, .inl ((moves_seed l).1 k').1, rfl⟩) r
attribute [local irreducible] HashTree.grow labels in
/-- A block of an honest pool stands in the calls. -/
theorem walks_front {b : Name Γ} {a} (e : short b = some a) {x t f} (r : Walks (Says V g) (front b x fun _ => t) f) :
    (∃ u, V (.hash (.inr (.inr (.inr (.inl (a, f.tree.top, f.test)))))) u ∧ narrow u = f.digest) ∧
      ∀ p : Fin 8192, Leads (Nodes V) 13 p (x p) f.tree.top := by
  simp only [front, walks_bind, walks_pure, walks_ora] at r
  obtain ⟨τ, grown, -, -, d, hd, rfl⟩ := r
  refine ⟨(says_block e).1 hd, fun p => ?_⟩
  have := (leads_grow grown (p := p) p.2).mono fun _ _ _ k => says_node.1 ((walks_ora ..).1 k)
  rwa [Fin.ofNat_val_eq_self] at this

attribute [local irreducible] labels plants front in
theorem makes_ok : Makes := by
  intro Γ C V W g g' seen seen' id i root B row h honest pos small lab new r
  have K := Game.Argument.eight_le row
  have KB := Nat.mul_le_mul_left B K
  have sh (b : Fin B) : short ((id, i, b) : Name Γ) = some (id, i, ⟨b, by have := b.2; omega⟩) := dif_pos _
  simp only [makes, moves_bind, moves_pure] at r
  obtain ⟨blocks, s₁, hb₀, leaves, s₂, hl₀, y, s₃, hp, rfl, rfl⟩ := r
  obtain ⟨rfl, hb⟩ := moves_each (P := fun (b : Fin B) (y : (Fin 8192 → Seed) × Front) =>
      (∀ p, ∃ l, V.label l ∧ y.1 p = narrow l) ∧ ∃ t, Walks (Says V g) (front (id, i, b) y.1 fun _ => t) y.2) (fun b t a t' k => by
    simp only [moves_bind, moves_map, moves_sample, moves_up, walks_reads] at k
    obtain ⟨x, _, hx, u, _, ⟨-, rfl⟩, f, ⟨hf, rfl⟩, rfl⟩ := k
    exact ⟨(moves_labels hx).1, (moves_labels hx).2, u, hf⟩) hb₀
  obtain ⟨rfl, hl⟩ := moves_labels hl₀
  have stands (b : Fin B) := walks_front (sh b) (hb b).2.choose_spec
  have k := sown h (fun j => ?_) lab (mem_insert_self ..) hp
  swap
  · unfold poolLeaves
    split
    · next c =>
      obtain ⟨u, a, e⟩ := (stands ⟨j, c⟩).1
      show Ours V C (widen (blocks ⟨j, c⟩).2.digest)
      rw [← e]; exact .block honest a
    · split
      · next c =>
        obtain ⟨l, a, e⟩ := hl ⟨j - B, c⟩
        exact e ▸ .leaf a
      · exact .zero
  have out (e) (he : e ∈ y.2) : e.2.2 ∉ seen := (k.each e he).2.2.1.elim (fun c => c ▸ new) fun c m => c (mem_insert_of_mem m)
  have deep : 0 < depth Γ B := Nat.clog_pos (by norm_num) (by omega)
  have wide : B + B * Γ.ρ.K ≤ 2 ^ depth Γ B := Nat.le_pow_clog (by norm_num) _
  refine ⟨With W y.2, _, fun _ _ _ => .inl, k.grows, ⟨fun j l r z e => ?_, ?_, ?_⟩, rfl, rfl, k.top deep, fun b (lt : b < B) => ?_⟩
  · exact (written e).imp (h.path j l r z) fun m => ⟨j, m⟩
  · rintro l r z (a | ⟨j, a⟩)
    · obtain ⟨a₁, a₂, a₃⟩ := h.ours l r z a
      exact ⟨a₁, k.grows (mem_insert_of_mem a₂), a₃⟩
    · obtain ⟨a₁, a₂, -, a₃⟩ := k.each _ a
      exact ⟨a₁, a₂, a₃⟩
  · rintro l r l' r' z (a | ⟨j, a⟩) (b | ⟨j', b⟩)
    · exact h.single _ _ _ _ _ a b
    · exact (out _ b (h.ours _ _ _ a).2.1).elim
    · exact (out _ a (h.ours _ _ _ b).2.1).elim
    · have := k.once _ a _ b rfl
      simp only [Prod.mk.injEq] at this
      exact this.2.1
  · refine ⟨blocks ⟨b, lt⟩, dif_pos lt, _, sh ⟨b, lt⟩, (stands ⟨b, lt⟩).1, fun p => ⟨(stands ⟨b, lt⟩).2 p, (hb ⟨b, lt⟩).1 p⟩, ?_⟩
    have := k.leads b (by omega)
    rwa [poolLeaves, dif_pos lt] at this

end Glaze.Game.Quantum.Argument.Agree
