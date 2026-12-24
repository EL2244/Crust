import Rime.Model.Protocol
import Shared.Games.Base.MeanRime
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Function Shared.Games Shared.GamesRime Common
variable {Z Z' α β σ : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z)

def Can : Prog Z V α → α → Prop
  | .ret a, b => b = a
  | .draw _ k, b => ∃ x, Can (k x) b
  | .ask z k, b => Can (k (g z)) b
def ev : Prog Z V α → α
  | .ret a => a
  | .draw p k => ev (k p.support_nonempty.some)
  | .ask z k => ev (k (g z))
variable {g}
theorem can_of_mem {p : Prog Z V α} : ∀ {b}, b ∈ (fixed g p).support → Can g p b := by
  induction p with
  | ret a => intro b h; exact (PMF.mem_support_pure_iff _ _).1 h
  | draw p k ih => intro b h; obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ⟨x, ih x hx⟩
  | ask z k ih => intro b h; exact ih _ h
@[simp] theorem can_pure (a b : α) : Can g (pure a : Prog Z V α) b ↔ b = a := Iff.rfl
@[simp] theorem can_bind (p : Prog Z V α) (f : α → Prog Z V β) (b : β) :
    Can g (p >>= f) b ↔ ∃ a, Can g p a ∧ Can g (f a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩
  | draw p k ih =>
    exact ⟨fun ⟨x, h⟩ => let ⟨a, h1, h2⟩ := (ih x).1 h; ⟨a, ⟨x, h1⟩, h2⟩, fun ⟨a, ⟨x, h1⟩, h2⟩ => ⟨x, (ih x).2 ⟨a, h1, h2⟩⟩⟩
  | ask z k ih => exact ih _
@[simp] theorem can_map (f : α → β) (p : Prog Z V α) (b : β) : Can g (f <$> p) b ↔ ∃ a, Can g p a ∧ b = f a :=
  can_bind p (fun a => pure (f a)) b
@[simp] theorem can_call (z : Z) (b : V z) : Can g (call z) b ↔ b = g z := Iff.rfl
theorem can_ev {p : Prog Z V α} (h : NoDraw p) (b : α) : Can g p b ↔ b = ev g p := by
  induction p with
  | ret a => exact Iff.rfl
  | draw p k ih => exact h.elim
  | ask z k ih => exact ih _ (h _)
theorem can_each {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : Can g (each n f) v) (i : Fin n) : Can g (f i) (v i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, h1, h⟩ := (can_bind _ _ _).1 h
    obtain ⟨w, h2, h⟩ := (can_bind _ _ _).1 h
    cases h
    cases i using Fin.cases with
    | zero => exact h1
    | succ i => exact ih h2 i
theorem can_via {g' : (z : Z') → V' z} {h : (z : Z) → Prog Z' V' (V z)} (hh : ∀ z b, Can g' (h z) b ↔ b = g z)
    (p : Prog Z V α) (b : α) : Can g' (p.via h) b ↔ Can g p b := by
  induction p with
  | ret a => exact Iff.rfl
  | draw p k ih => exact exists_congr ih
  | ask z k ih =>
    refine (can_bind (h z) _ b).trans ⟨fun ⟨a, h1, h2⟩ => ?_, fun h1 => ⟨g z, (hh z _).2 rfl, (ih _).2 h1⟩⟩
    obtain rfl := (hh z a).1 h1; exact (ih _).1 h2
theorem can_serve {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Prog Z V (R x × σ)} {I : σ → Prop}
    (step : ∀ x s r, I s → Can g (h x s) r → I r.2) (p : Prog Q R α) : ∀ s r, I s → Can g (p.serve h s) r → I r.2 := by
  induction p with
  | ret a => intro s r hs hr; cases hr; exact hs
  | draw p k ih => intro s r hs ⟨x, hx⟩; exact ih x s r hs hx
  | ask x k ih =>
    intro s r hs hr
    obtain ⟨a, h1, h2⟩ := (can_bind (h x s) _ r).1 hr
    exact ih _ _ r (step x s a hs h1) h2
@[simp] theorem ev_pure (a : α) : ev g (pure a : Prog Z V α) = a := id rfl
@[simp] theorem ev_bind (p : Prog Z V α) (f : α → Prog Z V β) : ev g (p >>= f) = ev g (f (ev g p)) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem ev_map (f : α → β) (p : Prog Z V α) : ev g (f <$> p) = f (ev g p) := ev_bind p fun a => pure (f a)
@[simp] theorem ev_call (z : Z) : ev g (call z) = g z := id rfl
@[simp] theorem ev_each (n : ℕ) (f : Fin n → Prog Z V α) : ev g (each n f) = fun i => ev g (f i) := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih => simp only [each, ev_bind, ev_pure, ih]; funext i; cases i using Fin.cases <;> rfl
@[simp] theorem ev_mapM (l : List β) (f : β → Prog Z V α) : ev g (l.mapM f) = l.map fun x => ev g (f x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, ev_bind, ev_pure, ih, List.map_cons]
theorem ev_ite (c : Prop) [Decidable c] (p p' : Prog Z V α) : ev g (if c then p else p') = if c then ev g p else ev g p' := by
  split <;> rfl
theorem ev_elim {γ : Type} (p : Option γ) (d : β) (q : γ → Prog Z V α) (F : γ → α → β) :
    ev g (p.elim (pure d) fun x => q x >>= fun y => pure (F x y)) = p.elim d fun x => F x (ev g (q x)) := by
  cases p with
  | none => rfl
  | some x => exact ev_bind _ _
theorem still_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem still_call (z : Z) : NoDraw (call z : Prog Z V (V z)) := fun _ => trivial
theorem still_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw p) (h' : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact h.elim
  | ask z k ih => exact fun v => ih v (h v)
theorem still_map {p : Prog Z V α} (f : α → β) (h : NoDraw p) : NoDraw (f <$> p) := still_bind h fun _ => trivial
theorem still_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact still_bind (h 0) fun _ => still_bind (ih fun i => h i.succ) fun _ => trivial
theorem still_mapM {l : List β} {f : β → Prog Z V α} (h : ∀ x, NoDraw (f x)) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact still_bind (h x) fun _ => still_bind ih fun _ => trivial

def muAt (h : Bytes → Out) (k : PK) (msg : Bytes) : Bytes := take 64 (h (take 64 (h k.encode) ++ msg))
def steerAt (h : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (hidden : ℕ) (mu : Bytes) (w : Vec 6 Fq) : Option Pick :=
  let C := cells A hidden w
  let ct := fun j => take 48 (h (mu ++ w1Encode (C.w1 j)))
  (choose hidden t C fun j => sampleInBall (h (ct j))).map fun j => ⟨mu ++ w1Encode (C.w1 j), ct j, sampleInBall (h (ct j))⟩
theorem ev_digest (hash : Bytes → Prog Z V Out) (k msg) : ev g (digest hash k msg) = muAt (fun y => ev g (hash y)) k msg := by
  simp only [digest, ev_bind, ev_pure, muAt]
theorem ev_steer (hash : Bytes → Prog Z V Out) (A t hidden mu w) :
    ev g (steer hash A t hidden mu w) = steerAt (fun y => ev g (hash y)) A t hidden mu w := by
  simp only [steer, ev_bind, ev_pure, ev_each, ev_map, steerAt]
theorem still_digest {hash : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (hash y)) (k msg) : NoDraw (digest hash k msg) :=
  still_bind (h _) fun _ => still_bind (h _) fun _ => trivial
theorem still_steer {hash : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (hash y)) (A t hidden mu w) :
    NoDraw (steer hash A t hidden mu w) :=
  still_bind (still_each fun _ => still_map _ (h _)) fun _ => still_bind (still_each fun _ => still_map _ (h _)) fun _ => trivial
end Rime.OpenForm.Blame
