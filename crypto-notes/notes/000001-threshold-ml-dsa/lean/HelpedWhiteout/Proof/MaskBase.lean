import HelpedWhiteout.Proof.Base
import Common.Hops.Proof.Table
import Common.Tools.Law
/-! # Two-sided simulations between games on related tables -/
noncomputable section
namespace HelpedWhiteout.Mask
open Common Common.Hop Classical Finset Function
open scoped ENNReal
variable {I Q Q' Z Z' α β α' β' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- Each of the two distributions lies below the other along the relation. -/
def Both (p : PMF α) (q : PMF β) (C : α → β → Prop) : Prop :=
  (∀ F F', (∀ a b, C a b → F a ≤ F' b) → avg p F ≤ avg q F') ∧ ∀ F F', (∀ a b, C a b → F' b ≤ F a) → avg q F' ≤ avg p F
namespace Both
variable {p : PMF α} {q : PMF β} {C C' : α → β → Prop}
theorem mono (h : Both p q C) (i : ∀ a b, C a b → C' a b) : Both p q C' :=
  ⟨fun F F' d => h.1 F F' fun a b c => d a b (i a b c), fun F F' d => h.2 F F' fun a b c => d a b (i a b c)⟩
theorem pure {a : α} {b : β} (h : C a b) : Both (.pure a) (.pure b) C := by
  constructor <;> intro F F' d <;> rw [avg_pure, avg_pure] <;> exact d a b h
theorem same (p : PMF α) : Both p p Eq :=
  ⟨fun _ _ d => avg_le_avg fun a _ => d a a rfl, fun _ _ d => avg_le_avg fun a _ => d a a rfl⟩
theorem bind {f : α → PMF α'} {f' : β → PMF β'} {D : α' → β' → Prop} (h : Both p q C)
    (h' : ∀ a b, C a b → Both (f a) (f' b) D) : Both (p.bind f) (q.bind f') D := by
  constructor <;> intro F F' d <;> rw [avg_bind, avg_bind]
  exacts [h.1 _ _ fun a b c => (h' a b c).1 F F' d, h.2 _ _ fun a b c => (h' a b c).2 F F' d]
theorem map {f : α → α'} {f' : β → β'} {D : α' → β' → Prop} (h : Both p q fun a b => D (f a) (f' b)) :
    Both (p.map f) (q.map f') D := h.bind fun _ _ c => .pure c
theorem mapR {f' : β → β'} {D : α → β' → Prop} (h : Both p q fun a b => D a (f' b)) : Both p (q.map f') D := by
  have := map (f := id) h
  rwa [PMF.map_id] at this
/-- A fact on the left values may be added. -/
theorem knows {P : α → Prop} (h : Both p q C) (l : ∀ a ∈ p.support, P a) : Both p q fun a b => C a b ∧ P a := by
  refine ⟨fun F F' d => le_trans (avg_le_avg fun a m => ?_) (h.1 (fun a => if P a then F a else 0) F' fun a b c => ?_),
    fun F F' d => le_trans (h.2 (fun a => if P a then F a else ⊤) F' fun a b c => ?_) (avg_le_avg fun a m => ?_)⟩
  · rw [if_pos (l a m)]
  · split_ifs with x; exacts [d a b ⟨c, x⟩, zero_le]
  · split_ifs with x; exacts [d a b ⟨c, x⟩, le_top]
  · rw [if_pos (l a m)]
end Both
theorem leaves_fixed (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; rwa [(PMF.mem_support_pure_iff ..).1 m]
  | draw l k ih => intro a m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) a m
  | ask z k ih => exact ih _ (h _)
theorem fixed_sample (g : (z : Z) → V z) (l : PMF α) : fixed g (sample l) = l := PMF.bind_pure _
theorem fixed_route (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (g : (z : Z') → V' z) (p : Prog Z V α) :
    fixed g (p.via fun z => m z <$> call (e z)) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x t => fixed g (h x t)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem fixed_second (g : (z : Z ⊕ Z') → Two V V' z) (p : Prog Z' V' α) :
    fixed g (second p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
/-- Two games have one probability if, at each table of the second, they run alike with the first on the relabelled table. -/
theorem on_eq [∀ z, Countable (V' z)] {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (e : Z → Z')
    (m : (z : Z) → V' (e z) → V z) (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z)
    {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
    {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool} (Rel : σ → τ → Prop)
    (first : ∀ g, Both (fixed (fun z => m z (g (e z))) f) (fixed g f') fun a b => a.1 = b.1 ∧ Rel a.2 b.2)
    (step : ∀ g x s t, Rel s t → Both (fixed (fun z => m z (g (e z))) (h x s)) (fixed g (h' x t)) fun a b => a.1 = b.1 ∧ Rel a.2 b.2)
    (last : ∀ g a s t, Rel s t → fixed (fun z => m z (g (e z))) (l a s) = fixed g (l' a t)) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (Game.on ν' f' h' l').chance A := by
  rw [← on_via (ν' := ν') (fun z => m z <$> call (e z)) fun p => Moment.tables.1 _ _ _ _ _ ν ν' e m p inj law]
  refine le_antisymm (on_le ν' (fun _ => Rel) (fun g F F' d => ?_) (fun g x s t F F' r d => ?_) (fun g a s t r => ?_) A)
    (on_le ν' (fun _ t s => Rel s t) (fun g F F' d => ?_) (fun g x t s F F' r d => ?_) (fun g a t s r => ?_) A) <;>
    rw [fixed_route]
  · exact (first g).1 F F' (by rintro ⟨i, s⟩ ⟨_, t⟩ ⟨⟨⟩, r⟩; exact d i s t r)
  · exact (step g x s t r).1 F F' (by rintro ⟨i, s⟩ ⟨_, t⟩ ⟨⟨⟩, r⟩; exact d i s t r)
  · rw [last g a s t r]
  · exact (first g).2 F' F (by rintro ⟨i, s⟩ ⟨_, t⟩ ⟨⟨⟩, r⟩; exact d i t s r)
  · exact (step g x s t r).2 F' F (by rintro ⟨i, s⟩ ⟨_, t⟩ ⟨⟨⟩, r⟩; exact d i t s r)
  · rw [last g a s t r]

/-! ## One code with a state on two tables -/
/-- From related states the code gives equal values and related states. -/
def Par (g g' : (z : Z) → V z) (N : σ → σ → Prop) (p : StateT σ (Prog Z V) α) : Prop :=
  ∀ s t, N s t → Both (fixed g (p.run s)) (fixed g' (p.run t)) fun a b => a.1 = b.1 ∧ N a.2 b.2
namespace Par
variable {g g' : (z : Z) → V z} {N : σ → σ → Prop}
theorem pure (a : α) : Par g g' N (Pure.pure a) := fun _ _ n => .pure ⟨rfl, n⟩
theorem bind {p : StateT σ (Prog Z V) α} {f : α → StateT σ (Prog Z V) β} (h : Par g g' N p) (h' : ∀ a, Par g g' N (f a)) :
    Par g g' N (p >>= f) := fun s t n => by
  rw [st_bind, st_bind, fixed_bind, fixed_bind]
  exact (h s t n).bind fun (a, s) (_, t) ⟨rfl, n⟩ => h' a s t n
theorem map {p : StateT σ (Prog Z V) α} (f : α → β) (h : Par g g' N p) : Par g g' N (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem each {n : ℕ} {f : Fin n → StateT σ (Prog Z V) α} (h : ∀ i, Par g g' N (f i)) : Par g g' N (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem challenged {G : Setting} (A : Mat) {hash : Bytes → StateT σ (Prog Z V) Out}
    {com : Label G → Seed → StateT σ (Prog Z V) (Dig × Pad G.b)} (h : ∀ y, Par g g' N (hash y)) (h' : ∀ x o, Par g g' N (com x o))
    (S rq sd) : Par g g' N (challenged A hash com S rq sd) := by
  refine bind (each fun j => ?_) fun got => ?_ <;> split_ifs
  exacts [h' _ _, .pure _, map _ ((h _).bind fun _ => (h _).bind fun _ => .pure _), .pure _]
end Par

/-! ## A code on a table beside a code under a host -/
/-- The left code runs on the table g, and the right code under the host H from the state t. -/
def Link (g : (z : Z) → V z) (H : (x : Q) → τ → PMF (R x × τ)) (p : Prog Z V α) (q : Prog Q R β) (t : τ)
    (C : α → β → τ → Prop) : Prop := Both (fixed g p) (lawWith H q t) fun a b => C a b.1 b.2
namespace Link
variable {g : (z : Z) → V z} {H : (x : Q) → τ → PMF (R x × τ)} {p : Prog Z V α} {q : Prog Q R β} {t : τ} {C C' : α → β → τ → Prop}
theorem mono (h : Link g H p q t C) (i : ∀ a b t, C a b t → C' a b t) : Link g H p q t C' := Both.mono h fun _ _ => i _ _ _
theorem pure {a : α} {b : β} (h : C a b t) : Link g H (Pure.pure a) (Pure.pure b) t C := Both.pure h
theorem bind {f : α → Prog Z V α'} {f' : β → Prog Q R β'} {D : α' → β' → τ → Prop} (h : Link g H p q t C)
    (h' : ∀ a b t, C a b t → Link g H (f a) (f' b) t D) : Link g H (p >>= f) (q >>= f') t D := by
  rw [Link, fixed_bind, lawWith_seq]; exact Both.bind h fun _ _ => h' _ _ _
theorem map {f : α → α'} {f' : β → β'} {D : α' → β' → τ → Prop} (h : Link g H p q t fun a b => D (f a) (f' b)) :
    Link g H (f <$> p) (f' <$> q) t D := h.bind fun _ _ _ c => .pure c
end Link
end HelpedWhiteout.Mask
