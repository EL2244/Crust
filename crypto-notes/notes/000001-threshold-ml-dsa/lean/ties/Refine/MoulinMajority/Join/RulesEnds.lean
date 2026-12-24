import Refine.MoulinMajority.Join.RulesRun
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β γ δ : Type} (X : Tables)

def Ends (p : Prog Query Query.Ans α) (l : Line) (a : α) (l' : Line) : Prop := exec X p l = (.ok a, l') ∧ next X p l = .done a l'

variable {X}
theorem ends_pure (a : α) (l : Line) : Ends X (pure a) l a l := ⟨rfl, rfl⟩
theorem ends_bind {p : Prog Query Query.Ans α} {f : α → Prog Query Query.Ans β} {l l₁ l₂ : Line} {a : α} {b : β}
    (h₁ : Ends X p l a l₁) (h₂ : Ends X (f a) l₁ b l₂) : Ends X (p >>= f) l b l₂ :=
  ⟨by rw [exec_bind, h₁.1]; exact h₂.1, by rw [next_bind, h₁.2]; exact h₂.2⟩
theorem ends_map {p : Prog Query Query.Ans α} {l l' : Line} {a : α} (h : Ends X p l a l') (f : α → β) :
    Ends X (f <$> p) l (f a) l' :=
  ⟨by rw [exec_map, h.1], by rw [next_map, h.2]⟩
theorem ends_ite {c : Prop} [Decidable c] {p q : Prog Query Query.Ans α} {l l' : Line} {a : α}
    (h₁ : c → Ends X p l a l') (h₂ : ¬ c → Ends X q l a l') : Ends X (if c then p else q) l a l' := by
  split_ifs with hc
  exacts [h₁ hc, h₂ hc]
theorem ends_fn (g : Fun) (l : Line) : Ends X (call (Query.fn g)) l (X.call g) l := ⟨rfl, rfl⟩
theorem ends_ora (z : Ora) (l : Line) : Ends X (call (Query.ora z)) l (X.ora z) l := ⟨rfl, rfl⟩
theorem ends_leave (m : Option Bytes) (l : Line) : Ends X (call (Query.leave m)) l () (l.leave m) := ⟨rfl, rfl⟩
theorem ends_fresh (l : Line) : Ends X (call Query.fresh) l (l.host.source X) { l with host := l.host.later } := ⟨rfl, rfl⟩
theorem ends_store (x : Stored) (l : Line) : Ends X (call (Query.store x)) l () { l with stored := some x } := ⟨rfl, rfl⟩
theorem ends_dec (ct : Bytes) (l : Line) : Ends X (call (Query.dec ct)) l (l.host.dec X ct) l := ⟨rfl, rfl⟩

variable (X) in
def EndsP (x : Prg α) (l : Line) (e : Except Halt α) (l' : Line) : Prop := Ends X x.run l e l'

theorem endsP_pure (a : α) (l : Line) : EndsP X (pure a : Prg α) l (.ok a) l := ⟨rfl, rfl⟩
theorem endsP_halt (h : Halt) (l : Line) : EndsP X (halt h : Prg α) l (.error h) l := ⟨rfl, rfl⟩
theorem endsP_need (c : Prop) [Decidable c] (h : Halt) (l : Line) :
    EndsP X (need c h) l (if c then .ok () else .error h) l := by
  unfold need; split_ifs <;> exact ⟨rfl, rfl⟩
theorem endsP_need_pos {c : Prop} [Decidable c] (h : Halt) (l : Line) (hc : c) : EndsP X (need c h) l (.ok ()) l := by
  have := endsP_need (X := X) c h l; rwa [if_pos hc] at this
theorem endsP_need_neg {c : Prop} [Decidable c] (h : Halt) (l : Line) (hc : ¬ c) : EndsP X (need c h) l (.error h) l := by
  have := endsP_need (X := X) c h l; rwa [if_neg hc] at this
theorem endsP_query {q : Query} {l l' : Line} {a : q.Ans} (h : Ends X (call q) l a l') : EndsP X (query q) l (.ok a) l' :=
  ends_map h Except.ok
theorem endsP_bind_ok {x : Prg α} {f : α → Prg β} {l l₁ l₂ : Line} {a : α} {e : Except Halt β}
    (h₁ : EndsP X x l (.ok a) l₁) (h₂ : EndsP X (f a) l₁ e l₂) : EndsP X (x >>= f) l e l₂ :=
  ⟨by rw [exec_prg_bind, h₁.1]; exact h₂.1, by rw [next_prg_bind, h₁.2]; exact h₂.2⟩
theorem endsP_bind_err {x : Prg α} {f : α → Prg β} {l l₁ : Line} {h : Halt}
    (h₁ : EndsP X x l (.error h) l₁) : EndsP X (x >>= f) l (.error h) l₁ :=
  ⟨by rw [exec_prg_bind, h₁.1], by rw [next_prg_bind, h₁.2]⟩
theorem endsP_map {x : Prg α} {l l' : Line} {a : α} (h : EndsP X x l (.ok a) l') (g : α → β) :
    EndsP X (g <$> x) l (.ok (g a)) l' := by
  rw [map_eq_pure_bind]; exact endsP_bind_ok h (endsP_pure _ _)
theorem endsP_map_err {x : Prg α} {l l' : Line} {h : Halt} (hx : EndsP X x l (.error h) l') (g : α → β) :
    EndsP X (g <$> x) l (.error h) l' := by
  rw [map_eq_pure_bind]; exact endsP_bind_err hx
theorem endsP_seq {x : Prg (α → β)} {y : Prg α} {l l₁ l₂ : Line} {g : α → β} {a : α}
    (h₁ : EndsP X x l (.ok g) l₁) (h₂ : EndsP X y l₁ (.ok a) l₂) : EndsP X (x <*> y) l (.ok (g a)) l₂ := by
  rw [seq_eq_bind_map]; exact endsP_bind_ok h₁ (endsP_map h₂ g)
theorem endsP_ite {c : Prop} [Decidable c] {p q : Prg α} {l l' : Line} {e : Except Halt α}
    (h₁ : c → EndsP X p l e l') (h₂ : ¬ c → EndsP X q l e l') : EndsP X (if c then p else q) l e l' := by
  split_ifs with hc
  exacts [h₁ hc, h₂ hc]

theorem endsP_mapM (I : Line → Prop) (f : γ → Prg δ) (g : γ → δ) (st : γ → Line → Line) :
    ∀ (xs : List γ) (l : Line), (∀ x ∈ xs, ∀ l, I l → EndsP X (f x) l (.ok (g x)) (st x l) ∧ I (st x l)) → I l →
      EndsP X (xs.mapM f) l (.ok (xs.map g)) (xs.foldl (fun l x => st x l) l)
  | [], l, _, _ => endsP_pure _ _
  | x :: xs, l, hf, hl => by
    rw [List.mapM_cons]
    obtain ⟨h1, hi⟩ := hf x List.mem_cons_self l hl
    exact endsP_bind_ok h1 (endsP_bind_ok (endsP_mapM I f g st xs _ (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hi)
      (endsP_pure _ _))
theorem endsP_mapM_quiet (f : γ → Prg δ) (g : γ → δ) (xs : List γ) (l : Line)
    (hf : ∀ x ∈ xs, ∀ l, EndsP X (f x) l (.ok (g x)) l) : EndsP X (xs.mapM f) l (.ok (xs.map g)) l := by
  have e : ∀ (ys : List γ) (l : Line), ys.foldl (fun l _ => l) l = l := fun ys => by induction ys <;> simp_all
  have := endsP_mapM (X := X) (fun _ => True) f g (fun _ l => l) xs l (fun x hx l _ => ⟨hf x hx l, trivial⟩) trivial
  rwa [e] at this

theorem endsP_foldlM (I : Line → Prop) (f : β → γ → Prg β) (g : β → γ → β) (st : β → γ → Line → Line) :
    ∀ (xs : List γ) (b : β) (l : Line), (∀ b, ∀ x ∈ xs, ∀ l, I l → EndsP X (f b x) l (.ok (g b x)) (st b x l) ∧ I (st b x l)) →
      I l → EndsP X (xs.foldlM f b) l (.ok (xs.foldl g b)) (xs.foldl (fun (q : β × Line) x => (g q.1 x, st q.1 x q.2)) (b, l)).2
  | [], b, l, _, _ => endsP_pure _ _
  | x :: xs, b, l, hf, hl => by
    rw [List.foldlM_cons]
    obtain ⟨h1, hi⟩ := hf b x List.mem_cons_self l hl
    exact endsP_bind_ok h1 (endsP_foldlM I f g st xs (g b x) _ (fun b y hy => hf b y (List.mem_cons_of_mem _ hy)) hi)

theorem endsP_filterM (f : γ → Prg Bool) (g : γ → Bool) (xs : List γ) (l : Line)
    (hf : ∀ x ∈ xs, ∀ l, EndsP X (f x) l (.ok (g x)) l) : EndsP X (xs.filterM f) l (.ok (xs.filter g)) l := by
  have aux : ∀ (ys : List γ) (accept : List γ), (∀ x ∈ ys, ∀ l, EndsP X (f x) l (.ok (g x)) l) →
      EndsP X (List.filterAuxM f ys accept) l (.ok ((ys.filter g).reverse ++ accept)) l := by
    intro ys
    induction ys with
    | nil => intro accept _; exact endsP_pure _ _
    | cons y ys ih =>
      intro accept hy
      have e : ((y :: ys).filter g).reverse ++ accept = (ys.filter g).reverse ++ cond (g y) (y :: accept) accept := by
        cases hg : g y <;> simp [hg]
      rw [e, List.filterAuxM]
      exact endsP_bind_ok (hy y List.mem_cons_self l) (ih _ fun x hx => hy x (List.mem_cons_of_mem _ hx))
  unfold List.filterM
  have h := endsP_bind_ok (f := fun zs => (pure zs.reverse : Prg (List γ))) (aux xs [] hf) (endsP_pure _ l)
  have e : ((xs.filter g).reverse ++ []).reverse = xs.filter g := by simp
  rw [e] at h
  exact h

theorem endsP_each : ∀ (n : ℕ) (f : Fin n → Prg δ) (g : Fin n → δ) (l : Line), (∀ i l, EndsP X (f i) l (.ok (g i)) l) →
    EndsP X (each n f) l (.ok g) l
  | 0, f, g, l, _ => by
    have : g = Fin.elim0 := funext fun i => i.elim0
    subst this; exact endsP_pure _ _
  | n + 1, f, g, l, hf => by
    have e : g = Fin.cons (g 0) (fun i => g i.succ) := (Fin.cons_self_tail g).symm
    rw [e]
    exact endsP_bind_ok (hf 0 l) (endsP_bind_ok (endsP_each n _ _ l fun i l => hf i.succ l) (endsP_pure _ _))

variable (X) in
def EndsR (x : Run G α) (H : Here G) (l : Line) (e : Except Halt (α × Here G)) (l' : Line) : Prop := Ends X (Run.prog x H) l e l'

theorem endsR_pure (a : α) (H : Here G) (l : Line) : EndsR X (pure a : Run G α) H l (.ok (a, H)) l := ⟨rfl, rfl⟩
theorem endsR_get (H : Here G) (l : Line) : EndsR X (get : Run G (Here G)) H l (.ok (H, H)) l := ⟨rfl, rfl⟩
theorem endsR_set (H H' : Here G) (l : Line) : EndsR X (set H' : Run G PUnit) H l (.ok (⟨⟩, H')) l := ⟨rfl, rfl⟩
theorem endsR_modify (g : Here G → Here G) (H : Here G) (l : Line) :
    EndsR X (modify g : Run G PUnit) H l (.ok (⟨⟩, g H)) l := ⟨rfl, rfl⟩
theorem endsR_lift {p : Prg α} {H : Here G} {l l' : Line} {a : α} (h : EndsP X p l (.ok a) l') :
    EndsR X (lift p : Run G α) H l (.ok (a, H)) l' := by
  unfold EndsR; rw [run_lift]; exact endsP_map h _
theorem endsR_lift_err {p : Prg α} {H : Here G} {l l' : Line} {e : Halt} (h : EndsP X p l (.error e) l') :
    EndsR X (lift p : Run G α) H l (.error e) l' := by
  unfold EndsR; rw [run_lift]; exact endsP_map_err h _
theorem endsR_bind_ok {x : Run G α} {f : α → Run G β} {H H₁ : Here G} {l l₁ l₂ : Line} {a : α}
    {e : Except Halt (β × Here G)} (h₁ : EndsR X x H l (.ok (a, H₁)) l₁) (h₂ : EndsR X (f a) H₁ l₁ e l₂) :
    EndsR X (x >>= f) H l e l₂ :=
  ⟨by rw [exec_run_bind, h₁.1]; exact h₂.1, by rw [next_run_bind, h₁.2]; exact h₂.2⟩
theorem endsR_bind_err {x : Run G α} {f : α → Run G β} {H : Here G} {l l₁ : Line} {e : Halt}
    (h₁ : EndsR X x H l (.error e) l₁) : EndsR X (x >>= f) H l (.error e) l₁ :=
  ⟨by rw [exec_run_bind, h₁.1], by rw [next_run_bind, h₁.2]⟩
end Refine.Moulin
