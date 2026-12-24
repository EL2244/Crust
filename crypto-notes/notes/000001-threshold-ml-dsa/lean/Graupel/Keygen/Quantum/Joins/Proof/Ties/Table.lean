import Graupel.Keygen.Quantum.Joins.Proof.Ties.Middle
import Graupel.Keygen.Joins.Proof.Many.Guess
/-! # The table of the further oracles in the state, and these oracles as calls -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Table
open Classical Function Common Whole Links MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs Top)
open Program (rules)
open Links.Joins (face ordered Player many)
open Game (Hashing net Sim onLeft mapM_still constants_via serve_passed)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

section
variable {Z Z' Y β : Type} {V : Z → Type} {V' : Z' → Type} {RY : Y → Type} (ν : (z : Z') → PMF (V' z))
theorem then_ret (p : Prog Z V β) : p.bind .ret = p := bind_pure (m := Prog Z V) p
theorem map_same {γ : Type} {f g : γ → β} (p : Prog Z V γ) (e : ∀ a, f a = g a) : f <$> p = g <$> p := congrArg (· <$> p) (funext e)
theorem maps {γ δ : Type} (f : γ → δ) (g : δ → β) (p : Prog Z V γ) : g <$> f <$> p = (fun a => g (f a)) <$> p := Functor.map_map ..
theorem keeps_left (p : Prog Z V β) (t) : (p.via fun z => .ask (.inl z) .ret).serve (keeps ν) t = (·, t) <$> p :=
  (serve_passed (g' := call) (fun _ => rfl) p).trans (congrArg _ (via_self p))
theorem left_serve {τ : Type} (h : (z : Z) → τ → Prog Z' V' (V z × τ)) (p : Prog Z V β) (t) :
    (p.via fun z => .ask (.inl z) .ret).serve (onLeft (RY := RY) h) t = (p.serve h t).via fun z => .ask (.inl z) .ret := by
  rw [serve_via, via_serve]
  exact congrArg (fun h => p.serve h t) (funext fun _ => funext fun _ => then_ret _)
theorem keeps_via {Z₁ : Type} {V₁ : Z₁ → Type} {g : (z : Z) → Prog Z₁ V₁ (V z)} {g' : (z : Z ⊕ Z') → Prog (Z₁ ⊕ Z') (Two V₁ V') (Two V V' z)}
    (e : ∀ z t, (g' (.inl z)).serve (keeps ν) t = (·, t) <$> g z) (e' : ∀ z, g' (.inr z) = .ask (.inr z) .ret) (p : Prog (Z ⊕ Z') (Two V V') β) (t) :
    (p.via g').serve (keeps ν) t = (p.serve (keeps ν) t).via g := by
  rw [serve_via, via_serve]
  refine congrArg (fun h => p.serve h t) (funext fun x => funext fun t => ?_)
  rcases x with z | z
  · rw [e, keeps, via_map, via_call]
  · rw [e']
    refine (then_ret _).trans ?_
    rw [keeps, keeps]; split <;> rfl
theorem ite_map {γ : Type} {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {f : γ → β} {p q : Prog Z V β} {p' q' : Prog Z V γ} (e : c ↔ c')
    (h : p = f <$> p') (h' : q = f <$> q') : @ite _ c i p q = f <$> @ite _ c' i' p' q' := by
  by_cases u : c
  · rw [if_pos u, if_pos (e.1 u), h]
  · rw [if_neg u, if_neg (u ∘ e.2), h']
theorem elim_map {γ δ : Type} {f : γ → β} (o : Option δ) {p : Prog Z V β} {p' : Prog Z V γ} {q : δ → Prog Z V β} {q' : δ → Prog Z V γ}
    (h : p = f <$> p') (h' : ∀ y, q y = f <$> q' y) : o.elim p q = f <$> o.elim p' q' := by cases o; exacts [h, h' _]
end
def inward (z : Oracle) : Base J.late z.Ans := .ask (.inl (.inl (.inl z))) .ret

/-- The state with the table t. -/
def put (k : (Closed J loads F ρ Q).σ) (t : Tab ρ.V) : (Closed J loads F ρ Q).σ := (((k.1.1.1, k.1.1.2.1, k.1.1.2.2.1, t), k.1.2), k.2)
theorem enter_put (v e) (k : (Closed J loads F ρ Q).σ) (t) :
    (Closed J loads F ρ Q).enter v e (put k t) = (fun r => (r.1, put r.2 t)) <$> (Closed J loads F ρ Q).enter v e k := by
  refine ite_map Iff.rfl (congrArg Prog.ret (Prod.ext rfl ?_)) rfl
  show (ite _ _ _, k.2) = put (ite _ _ _, k.2) t
  split <;> rename_i c
  exacts [by erw [if_pos c]; rfl, by erw [if_neg c]; rfl]
theorem many_put {Λ : Tools} {F : Later O RO Λ.Hist α} (s x) (u : Links.Joins.Many.All Λ (F.over ρ)) (t : Tab ρ.V) :
    (many Λ T N C loads (F.over ρ) Q).answer (.within s x) ((u.1.1, u.1.2.1, u.1.2.2.1, t), u.2) =
      (fun r => (r.1, (r.2.1.1, r.2.1.2.1, r.2.1.2.2.1, t), r.2.2)) <$> (many Λ T N C loads (F.over ρ) Q).answer (.within s x) u := by
  rw [Links.Joins.Many.within_eq, Links.Joins.Many.within_eq]
  refine elim_map _ rfl fun y => ?_
  by_cases f : x.Fits s
  swap; · rw [if_neg f, if_neg f]; rfl
  rw [if_pos f, if_pos f, Links.Joins.Many.sit_visit f, Links.Joins.Many.sit_visit f]
  simp only [Functor.map_map]
  refine .trans (map_same _ fun r => ?_) (maps _ _ _).symm
  simp only [Links.Joins.Split.owner]
  split_ifs
  · rcases r.2.2 with _ | o <;> rfl
  · rfl
theorem within_put (s x) (k : (Closed J loads F ρ Q).σ) (t) : (Closed J loads F ρ Q).answer (.inl (.within s x)) (put k t) =
    (fun r => (r.1, put r.2 t)) <$> (Closed J loads F ρ Q).answer (.inl (.within s x)) k :=
  ((congrArg (_ <$> ·) (many_put (Q := Q) s x k.1 t)).trans (maps ..)).trans
    (maps (fun r => (r.1, r.2, k.2)) (fun r => (r.1, put r.2 t)) ((many J.late T N C loads (F.over ρ) Q).answer (.within s x) k.1)).symm
theorem around_put (x : Top (face J loads (F.over ρ) Q)) (k : (Closed J loads F ρ Q).σ) (t) :
    (fun r => (r.1.1, put r.1.2 r.2)) <$> ((later J loads F ρ Q).around x k).serve (keeps ρ.ν) t = (Closed J loads F ρ Q).around x (put k t) := by
  have up {β : Type} {p p' : Base J.late (β × (Closed J loads F ρ Q).σ)} (e : p' = (fun r => (r.1, put r.2 t)) <$> p) :
      (fun r => (r.1.1, put r.1.2 r.2)) <$> (p.via fun z => .ask (.inl z) .ret).serve (keeps ρ.ν) t = p' := by
    rw [keeps_left, Functor.map_map, e]
  obtain ⟨⟨⟨s, o, g, u⟩, l⟩, w⟩ := k
  rcases x with (((z | m | ⟨m, x⟩ | x) | ⟨_ | v, ⟨a, b⟩ | ⟨a, b, c⟩⟩)) | ⟨exact, m⟩ | ⟨v, e⟩
  · exact up rfl
  · exact up rfl
  · exact up (within_put ..)
  · refine (congrArg (_ <$> ·) ((serve_map ..).trans (congrArg (_ <$> ·)
      (keeps_via ρ.ν (g := inward) (fun _ _ => rfl) (fun _ => rfl) _ t)))).trans (.symm ?_)
    refine (congrArg (_ <$> ·) (congrArg (_ <$> ·) (via_map ..))).trans ?_
    refine ((maps ..).trans (maps ..)).trans (.symm ((maps ..).trans ?_))
    rfl
  · exact up (ite_map Iff.rfl rfl rfl)
  · exact up rfl
  · exact up rfl
  · exact up (ite_map Iff.rfl ((congrArg _ (funext fun _ => enter_put ..)).trans (_root_.map_bind ..).symm) rfl)
  · rfl
  · exact up (enter_put ..)
theorem last_put (a) (k : (Closed J loads F ρ Q).σ) (t) :
    Prod.fst <$> ((later J loads F ρ Q).last a k).serve (keeps ρ.ν) t = (Closed J loads F ρ Q).last a (put k t) := by
  refine (congrArg (_ <$> ·) ((serve_map ..).trans (congrArg (_ <$> ·)
    (keeps_via ρ.ν (g := inward) (fun _ _ => rfl) (fun _ => rfl) _ t)))).trans (.symm ?_)
  refine (congrArg (_ <$> ·) (congrArg (_ <$> ·) (via_map ..))).trans ?_
  simp only [Functor.map_map]
  exact map_same _ fun _ => decide_eq_decide.2 Iff.rfl
end Graupel.Keygen.Quantum.Joins.Table
