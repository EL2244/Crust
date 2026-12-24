import Common.Hops.Proof.On
import Rime.Proof.Claims
open Common Common.Hop
noncomputable section
namespace Rime.Shake.Forge
open Classical Function Shared.Games Shared.GamesRime Common
variable {Q Q' Z Z' Z₀ α β σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {V₀ : Z₀ → Type}

def Ends (ok : (z : Z) → V z → Prop) : Prog Z V α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw _ k, P => ∀ b, Ends ok (k b) P
  | .ask z k, P => ∀ v, ok z v → Ends ok (k v) P
abbrev Any : (z : Z) → V z → Prop := fun _ _ => True
abbrev At (g : (z : Z) → V z) : (z : Z) → V z → Prop := fun z v => v = g z
variable {ok : (z : Z) → V z → Prop} {ok' : (z : Z') → V' z → Prop} {p : Prog Z V α} {P P' : α → Prop}
theorem Ends.mono (h : Ends ok p P) (i : ∀ a, P a → P' a) : Ends ok p P' := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v e => ih v (h v e)
theorem Ends.and (h : Ends ok p P) (h' : Ends ok p P') : Ends ok p fun a => P a ∧ P' a := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v e => ih v (h v e) (h' v e)
theorem ends_all (h : ∀ a, P a) : Ends ok p P := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask z k ih => exact fun v _ => ih v
theorem Ends.any (h : Ends Any p P) : Ends ok p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v _ => ih v (h v trivial)
theorem Ends.bind {f : α → Prog Z V β} {E : β → Prop} (h : Ends ok p P) (h' : ∀ a, P a → Ends ok (f a) E) :
    Ends ok (p >>= f) E := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v e => ih v (h v e)
theorem ends_then {f : α → Prog Z V β} {E : β → Prop} (h' : ∀ a, Ends ok (f a) E) : Ends ok (p >>= f) E :=
  (ends_all (P := fun _ => True) fun _ => trivial).bind fun a _ => h' a
theorem Ends.map {f : α → β} {E : β → Prop} (h : Ends ok p fun a => E (f a)) : Ends ok (f <$> p) E := h.bind fun _ e => e
theorem ends_pure {a : α} (h : P a) : Ends ok (pure a : Prog Z V α) P := h
theorem Ends.via {r : (z : Z) → Prog Z' V' (V z)} (link : ∀ z, Ends ok' (r z) (ok z)) (h : Ends ok p P) : Ends ok' (p.via r) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact (link z).bind fun v e => ih v (h v e)
theorem Ends.viaAny {r : (z : Z) → Prog Z' V' (V z)} (h : Ends Any p P) : Ends ok' (p.via r) P :=
  h.via fun _ => ends_all fun _ => trivial
theorem Ends.serve {h : (z : Z) → σ → Prog Z' V' (V z × σ)} {Inv : σ → Prop}
    (link : ∀ z s, Inv s → Ends ok' (h z s) fun r => ok z r.1 ∧ Inv r.2) (e : Ends ok p P) :
    ∀ s, Inv s → Ends ok' (p.serve h s) fun r => P r.1 ∧ Inv r.2 := by
  induction p with
  | ret a => exact fun s i => ⟨e, i⟩
  | draw q k ih => exact fun s i b => ih b (e b) s i
  | ask z k ih => exact fun s i => (link z s i).bind fun r u => ih r.1 (e r.1 u.1) r.2 u.2
theorem Ends.each {n : ℕ} {f : Fin n → Prog Z V α} {E : Fin n → α → Prop} (h : ∀ i, Ends ok (f i) (E i)) :
    Ends ok (Common.each n f) fun v => ∀ i, E i (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a e => (ih (E := fun i => E i.succ) fun i => h i.succ).bind fun v u i => Fin.cases e u i
theorem Ends.support {g : (z : Z) → V z} (h : Ends (At g) p P) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b e; rw [show b = a by simpa [fixed] using e]; exact h
  | draw q k ih =>
    intro a e
    obtain ⟨b, _, u⟩ := (PMF.mem_support_bind_iff ..).1 e
    exact ih b (h b) a u
  | ask z k ih => exact ih _ (h _ rfl)
theorem Drawless.ends (g : (z : Z) → V z) (h : Model.Drawless p) : ∃ a, Ends (At g) p (· = a) := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw q k ih => exact h.elim
  | ask z k ih => obtain ⟨a, e⟩ := ih _ (h (g z)); exact ⟨a, fun v u => u ▸ e⟩
theorem Ends.sure {g : (z : Z) → V z} {p : Prog Z V Bool} (h : Ends (At g) p (· = true)) : fixed g p true = 1 :=
  (PMF.apply_eq_one_iff _ _).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, h.support⟩)
def onLeft (ok : (x : Q) → R x → Prop) : (c : Q ⊕ Z) → Two R V c → Prop | .inl x, r => ok x r | .inr _, _ => True
theorem Ends.right {ok : (x : Q) → R x → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Ends (onLeft ok) p P) :
    Ends (onLeft ok) (Common.right (V₀ := V₀) p) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => rcases z with x | z <;> exact fun v e => ih v (h v e)

variable {u : OptionT (Prog Z V) α}
def Gives (ok : (z : Z) → V z → Prop) (u : OptionT (Prog Z V) α) (P : α → Prop) : Prop := Ends ok u.run fun o => ∀ a ∈ o, P a
theorem gives_then {f : α → OptionT (Prog Z V) β} {E : β → Prop} (h : ∀ a, Gives ok (f a) E) : Gives ok (u >>= f) E :=
  ends_then fun | some a => h a | none => fun _ e => nomatch e
theorem Gives.bind {f : α → OptionT (Prog Z V) β} {E : β → Prop} (e : Gives ok u P) (h : ∀ a, P a → Gives ok (f a) E) :
    Gives ok (u >>= f) E := Ends.bind e fun | some a, i => h a (i a rfl) | none, _ => fun _ e => nomatch e
theorem gives_pure {a : α} (h : P a) : Gives ok (pure a : OptionT (Prog Z V) α) P := fun _ e => Option.some.inj e ▸ h
theorem gives_fail : Gives ok (failure : OptionT (Prog Z V) α) P := fun _ e => nomatch e
theorem gives_mapM {ι : Type} {f : ι → OptionT (Prog Z V) α} (h : ∀ i, Gives ok (f i) P) (l : List ι) :
    Gives ok (l.mapM f) fun r => ∀ a ∈ r, P a := by
  induction l with
  | nil => exact gives_pure nofun
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (h i).bind fun a e => ih.bind fun r u => gives_pure (List.forall_mem_cons.2 ⟨e, u⟩)
def Sure (u : OptionT (Prog Z V) α) : Prop := Ends Any u.run (·.isSome)
theorem Sure.bind {f : α → OptionT (Prog Z V) β} (e : Sure u) (h : ∀ a, Sure (f a)) : Sure (u >>= f) :=
  Ends.bind e fun | some a, _ => h a | none, i => nomatch i
theorem sure_pure (a : α) : Sure (pure a : OptionT (Prog Z V) α) := rfl
theorem sure_lift (p : Prog Z V α) : Sure (OptionT.lift p) := ends_then fun _ => rfl
theorem sure_mapM {ι : Type} {f : ι → OptionT (Prog Z V) α} (h : ∀ i, Sure (f i)) (l : List ι) : Sure (l.mapM f) := by
  induction l with
  | nil => exact sure_pure _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => sure_pure _

theorem inv_le {I : Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l l' : α → σ → Prog Z V Bool} (Inv : ((z : Z) → V z) → σ → Prop)
    (first : ∀ g, Ends (At g) f fun y => Inv g y.2) (step : ∀ g x s, Inv g s → Ends (At g) (h x s) fun y => Inv g y.2)
    (last : ∀ g a s, Inv g s → fixed g (l a s) true ≤ fixed g (l' a s) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f h l').chance A :=
  on_le ν (fun g s t => s = t ∧ Inv g s)
    (fun g _ _ e => avg_le_avg fun y m => e y.1 y.2 y.2 ⟨rfl, (first g).support y m⟩)
    (fun g x s _ _ _ r e => r.1 ▸ avg_le_avg fun y m => e y.1 y.2 y.2 ⟨rfl, (step g x s r.2).support y m⟩)
    (fun g a s _ r => r.1 ▸ last g a s r.2) A
end Rime.Shake.Forge
