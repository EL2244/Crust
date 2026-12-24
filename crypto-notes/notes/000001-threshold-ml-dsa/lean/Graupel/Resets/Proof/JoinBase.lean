import Graupel.Adaptive.Whole.Proof.JoinAll
import Graupel.Resets.Proof.Sealed
import Graupel.Resets.Proof.WidePlan
/-! # The join under copies: tables, hosts and the judgement -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law fixed_leaves)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide.Scene (Low law_fall)
open Graupel.Falls.Sums (Tries)
variable {E : Evaluator} {α β : Type}

/-- The scene of the adaptive join, with the corrupt parties and the keys of pairs. -/
structure Scene (E : Evaluator) extends Falls.Wide.Scene E where (C : Finset Party) (K : Party × Party → Key)
namespace Scene
variable (G : Scene E)
abbrev P : Setting E := ⟨G.toScene.P, G.C, G.K⟩
abbrev dealt : Dealt := ⟨G.κ.1, G.κ.2, G.K⟩
def own : (z : Cell) → z.Ans | .seal z => G.g (.own z) | .gate z => G.g (.gate z) | .coin z => G.g (.coin z)
def right := Up.beside G.own G.sums
abbrev R (t : Low) := onHost G.right t
theorem right_cell (t z) : (G.R t).run (cell z) (G.own z) := lawWith_call ..
theorem below_law (x t) : lawWith G.right (below x) t = G.sums x t := lawWith_call ..
theorem right_top (t z) : (G.R t).run (Resets.Wide.top z) (G.top z) := G.below_law ..
/-- The corrupt parties fall one after the other. -/
theorem run_falls (hC : #G.C < G.n) : ∀ {n : ℕ} (f : Fin n → Party) (t : Tries (Vec 5 Fq)), Injective f → t.fallen ⊆ G.C →
    (∀ k, f k ∉ t.fallen) → lawWith G.right (each n fun k => if f k ∈ G.C then below (.fall (f k)) else pure none) (t, []) =
      .pure (fun k => if f k ∈ G.C then some (G.κ.2 (f k)) else none, { t with fallen := t.fallen ∪ univ.image f ∩ G.C }, [])
  | 0, f, t, _, _, _ => congrArg PMF.pure (Prod.ext (funext fun i => i.elim0) (by simp))
  | n + 1, f, t, inj, sub, out => by
    let D := if f 0 ∈ G.C then insert (f 0) t.fallen else t.fallen
    have step : lawWith G.right (if f 0 ∈ G.C then below (.fall (f 0)) else pure none) (t, []) =
        .pure (if f 0 ∈ G.C then some (G.κ.2 (f 0)) else none, { t with fallen := D }, []) := by
      by_cases c : f 0 ∈ G.C
      · simp only [D, if_pos c]
        have : #t.fallen < #G.C := card_lt_card (ssubset_iff_of_subset sub |>.2 ⟨_, c, out 0⟩)
        exact (G.below_law ..).trans (law_fall ⟨out 0, by omega⟩)
      · simp only [D, if_neg c]; rfl
    have ih := run_falls hC (fun k => f k.succ) { t with fallen := D } (fun _ _ e => Fin.succ_injective _ (inj e))
      (by simp only [D]; split_ifs with c; exacts [insert_subset c sub, sub]) fun k => by
        simp only [D]; split_ifs
        exacts [fun u => (mem_insert.1 u).elim (fun e => Fin.succ_ne_zero _ (inj e)) (out _), out _]
    refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) step).trans ((PMF.pure_bind ..).trans ((lawWith_seq ..).trans
      ((congrArg (PMF.bind · _) ih).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure (Prod.ext ?_ (Prod.ext ?_ rfl))))))))
    · exact Fin.cons_self_tail fun k => if f k ∈ G.C then some (G.κ.2 (f k)) else none
    · refine congrArg (fun F => ({ t with fallen := F } : Tries (Vec 5 Fq))) (Finset.ext fun k => ?_)
      simp only [D, mem_union, mem_inter, mem_image, mem_univ, true_and, Fin.exists_fin_succ]
      split_ifs with c
      · rw [mem_insert]; constructor
        · rintro ((rfl | u) | u); exacts [.inr ⟨.inl rfl, c⟩, .inl u, .inr ⟨.inr u.1, u.2⟩]
        · rintro (u | ⟨rfl | u, v⟩); exacts [.inl (.inr u), .inl (.inl rfl), .inr ⟨u, v⟩]
      · constructor
        · rintro (u | u); exacts [.inl u, .inr ⟨.inr u.1, u.2⟩]
        · rintro (u | ⟨rfl | u, v⟩); exacts [.inl u, absurd v c, .inr ⟨u, v⟩]

/-! ## The judgement -/
/-- Programs of the left game. -/
abbrev Above := Prog (Empty ⊕ Table') (Two Nothing Table'.Ans)
/-- The left program on the table is simulated by the right program from the state t below. -/
def J (t : Low) (p : Above α) (p' : Below β) (post : α → β → Low → Prop) : Prop :=
  Sim (fun a b => post a b.1 b.2) (fixed G.left p) (lawWith G.right p' t)
variable {G} {w : Low} {α' β' : Type} {p : Above α} {p' : Below β} {f : α → Above α'} {f' : β → Below β'} {post : α' → β' → Low → Prop}
theorem J.ret {a : α'} {b : β'} (h : post a b w) : G.J w (pure a) (pure b) post := Sim.pure h
theorem J.bind {mid} (h : G.J w p p' mid) (k : ∀ a b w', mid a b w' → G.J w' (f a) (f' b) post) : G.J w (p >>= f) (p' >>= f') post := by
  unfold J; rw [fixed_bind, lawWith_seq]; exact Sim.bind h fun a b m => k a b.1 b.2 m
theorem J.map {mid} {f : α → α'} {f' : β → β'} (h : G.J w p p' mid) (k : ∀ a b w', mid a b w' → post (f a) (f' b) w') :
    G.J w (f <$> p) (f' <$> p') post := h.bind fun a b w' m => .ret (k a b w' m)
theorem J.left {a} {q : Below β'} (h : G.L.run p a) (k : G.J w (f a) q post) : G.J w (p >>= f) q post := by
  unfold J; rw [fixed_bind, h, PMF.pure_bind]; exact k
theorem J.right {b w' q} (h : lawWith G.right p' w = .pure (b, w')) (k : G.J w' q (f' b) post) : G.J w q (p' >>= f') post := by
  unfold J; rw [lawWith_seq, h, PMF.pure_bind]; exact k
theorem J.both {a b} {post : α → β → Low → Prop} (h : G.L.run p a) (h' : (G.R w).run p' b) (k : post a b w) : G.J w p p' post := by
  unfold J; rw [h, h']; exact Sim.pure k
theorem J.draw (d : PMF α) {f' : α → Below β'} (k : ∀ a, G.J w (f a) (f' a) post) : G.J w (sample d >>= f) (sample d >>= f') post :=
  Sim.draw d fun a _ => k a
theorem J.shift [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (k : ∀ a, G.J w (f a) (f' (e a)) post) :
    G.J w (sample (unif α) >>= f) (sample (unif β) >>= f') post := Sim.equiv e k
theorem J.sample (d : PMF α) : G.J w (sample d) (sample d) fun a b t' => a = b ∧ t' = w := Sim.draw d fun _ _ => Sim.pure ⟨rfl, rfl⟩
theorem J.ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p q} {p' q' : Below β} {post : α → β → Low → Prop} (e : c' ↔ c)
    (h : c → G.J w p p' post) (h' : ¬ c → G.J w q q' post) : G.J w (if c then p else q) (if c' then p' else q') post := by
  by_cases d : c
  · rw [if_pos d, if_pos (e.2 d)]; exact h d
  · rw [if_neg d, if_neg (mt e.1 d)]; exact h' d
theorem J.mapLeft {q : Below β} {f : α → α'} {post : α' → β → Low → Prop}
    (h : G.J w p q fun a b w => post (f a) b w) : G.J w (f <$> p) q post := by
  have := h.map (f := f) (f' := id) (post := post) fun _ _ _ => id
  rwa [id_map] at this
theorem J.mono {mid post : α → β → Low → Prop} (h : G.J w p p' mid) (k : ∀ a b w, mid a b w → post a b w) : G.J w p p' post :=
  Sim.mono h fun _ _ => k _ _ _
theorem J.pair {γ δ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β → Above γ} {f' : α × β → Below δ} {post}
    (k : ∀ a b, G.J w (f a b) (f' (a, b)) post) :
    G.J w (Common.sample (unif α) >>= fun a => Common.sample (unif β) >>= f a) (Common.sample (unif (α × β)) >>= f') post :=
  Sim.congr (Sim.draw _ fun a _ => Sim.draw _ fun b _ => k a b) rfl (Reprogram.unif_prod fun u => lawWith G.right (f' u) w)
/-- The same code on both sides, where the left one reads the table and the right one its private oracles. -/
theorem J.shared {Z : Type} {V : Z → Type} {r : (z : Z) → Above (V z)} {r' : (z : Z) → Below (V z)}
    (e : (z : Z) → V z) (h : ∀ z, G.L.run (r z) (e z)) (h' : ∀ z, (G.R w).run (r' z) (e z)) (q : Prog Z V α) :
    G.J w (q.via r) (q.via r') fun a b w' => a = b ∧ w' = w := by
  induction q with
  | ret a => exact .ret ⟨rfl, rfl⟩
  | draw d k ih => exact Sim.draw d fun a _ => ih a
  | ask z k ih => exact .left (h z) (.right (h' z) (ih _))
end Scene
end Graupel.Resets.Wide
