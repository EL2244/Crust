import Gyre.Links.Proof.InvHost
import Gyre.Links.Proof.Walk
import Common.Tools.Coupled
/-! # One table against two, until a guess: the tables -/
noncomputable section
namespace Gyre.Links
open Common Gyre.Circuit Gyre.Engine Classical Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {Q α β σ τ : Type} {R : Q → Type}

theorem coupled_support {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (c : Coupled Rel 1 0 a b) :
    Coupled (fun x y => Rel x y ∧ y ∈ b.support) 1 0 a b := fun F F' h1 h => by
  have := c F (fun y => if y ∈ b.support then F' y else ⊤) h1 fun x y r => by
    split
    · exact h x y ⟨r, ‹_›⟩
    · exact le_top
  rwa [mean_congr b (g' := F') fun y hy => if_pos hy] at this
/-- Two hosts give equal answers on legal calls until the second state is dead. -/
theorem path_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Dead : τ → Prop}
    {ok : Q → Prop} {ans : (x : Q) → R x → Prop} {post : α → Prop}
    (step : ∀ x s t, ok x → Rel s t →
      Coupled (fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ ans x r.1 ∧ Rel r.2 r'.2)) 1 0 (h x s) (h' x t))
    (stay : ∀ x t, Dead t → ∀ r ∈ (h' x t).support, Dead r.2) {c : Prog Q R α} (hc : Path ok ans post c) {s t} (hs : Rel s t) :
    Coupled (fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2))
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (hc b) hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (step x s t hc.1 hs).bind (Rel₂ := fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) (k₂ := 1) (ε₂ := 0)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with d | ⟨e1, e2, e3⟩
        · exact .of_forall _ fun b hb _ => .inl (lawWith_inv (Inv := Dead) stay _ d b hb)
        · have := ih r.1 (hc.2 r.1 e2) e3; rwa [e1] at this ⊢
    simpa [lawWith] using this
theorem path_any (c : Prog Q R α) : Path (fun _ => True) (fun _ _ => True) (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩

abbrev Owned (p : Setup) (π : Primitives) := Batch p π → Party p → Prop
variable (z : Seeds p.N π) (keys : ℕ → Party p → Key) (A : Owned p π)
/-- `Mine`, for any set of dealers that have dealt. -/
def MineOn (T : Tab₂ p π) : In p π → Prop
  | .kappa k sid i l | .half k sid i l | .tag k sid i l _ | .stream k sid i l => drawn keys sid i l = some k ∧ A sid i
  | x => Private z keys T x
def GuessedOn (T : Tab₂ p π) : Prop := ∃ x, MineOn z keys A T x ∧ T (.inl x) ≠ none
structure Alike (T₁ : Tab (In.Out (p := p) (π := π))) (T : Tab₂ p π) : Prop where
  mine : ∀ x, MineOn z keys A T x → T₁ x = T (.inr x)
  other : ∀ x, ¬ MineOn z keys A T x → T₁ x = T (.inl x) ∧ T (.inr x) = none
variable {z keys A}
theorem MineOn.mono {A' : Owned p π} {T T' : Tab₂ p π} (a : ∀ sid i, A sid i → A' sid i) (g : ∀ w v, T w = some v → T' w = some v)
    {x} (h : MineOn z keys A T x) : MineOn z keys A' T' x := by
  cases x with
  | pad => obtain ⟨n, a, b, c, d, u, v, e1, e2, e3⟩ := h; exact ⟨n, a, b, c, d, u, v, g _ _ e1, g _ _ e2, e3⟩
  | kappa | half | tag | stream => exact ⟨h.1, a _ _ h.2⟩
  | _ => exact h
theorem GuessedOn.mono {A' : Owned p π} {T T' : Tab₂ p π} (a : ∀ sid i, A sid i → A' sid i)
    (g : ∀ w v, T w = some v → T' w = some v) (h : GuessedOn z keys A T) : GuessedOn z keys A' T' := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h2
  exact ⟨x, h1.mono a g, by simp [g _ _ hv]⟩
/-- The tables after more inputs have become ours. -/
theorem Alike.grow {A' : Owned p π} {T₁ T₁' T T'} (h : Alike z keys A T₁ T) (a : ∀ sid i, A sid i → A' sid i)
    (g : ∀ w v, T w = some v → T' w = some v) (n : ¬ GuessedOn z keys A' T') {x₀ : Option (In p π)}
    (off : ∀ x, some x ≠ x₀ → T₁' x = T₁ x ∧ T' (.inl x) = T (.inl x) ∧ T' (.inr x) = T (.inr x))
    (here : ∀ x, some x = x₀ → (MineOn z keys A' T' x → T₁' x = T' (.inr x)) ∧
      (¬ MineOn z keys A' T' x → T₁' x = T' (.inl x) ∧ T' (.inr x) = none)) : Alike z keys A' T₁' T' := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> by_cases e : some x = x₀
  · exact (here x e).1 hx
  · obtain ⟨a1, a2, a3⟩ := off x e
    by_cases m : MineOn z keys A T x
    · rw [a1, a3, h.mine x m]
    · have : T' (.inl x) = none := by by_contra hh; exact n ⟨x, hx, hh⟩
      rw [a1, a3, (h.other x m).1, (h.other x m).2, ← a2, this]
  · exact (here x e).2 hx
  · obtain ⟨a1, a2, a3⟩ := off x e
    rw [a1, a2, a3]
    exact h.other x fun m => hx (m.mono a g)
theorem Alike.extend {A' : Owned p π} {T₁ T} (h : Alike z keys A T₁ T) (a : ∀ sid i, A sid i → A' sid i) :
    GuessedOn z keys A' T ∨ Alike z keys A' T₁ T :=
  (Classical.em _).imp_right fun n => h.grow a (fun _ _ => id) n (x₀ := none) (fun _ _ => ⟨rfl, rfl, rfl⟩) nofun
abbrev Near₂ (z : Seeds p.N π) (keys : ℕ → Party p → Key) (A : Owned p π) (r : α × Tab (In.Out (p := p) (π := π)))
    (r' : α × Tab₂ p π) : Prop := GuessedOn z keys A r'.2 ∨ (r.1 = r'.1 ∧ Alike z keys A r.2 r'.2)
theorem read_priv {T₁ T} (h : Alike z keys A T₁ T) {x} (m : MineOn z keys A T x) :
    Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (call x) T₁) (lawWith (ro law₂) (priv x) T) := by
  rw [priv, lawWith_call, lawWith_call]
  cases h0 : T (.inr x) with
  | some v => rw [ro_some _ h0, ro_some _ ((h.mine x m).trans h0)]; exact .pure (.inr ⟨rfl, h⟩)
  | none =>
    have h1 := (h.mine x m).trans h0
    rw [ro_none _ h0, ro_none _ h1]
    refine .map ((Coupled.refl x.law).mono (fun v v' e => ?_) le_rfl le_rfl)
    subst e
    have a := Adds.update h0 v
    have a1 := Adds.update h1 v
    refine (Classical.em _).imp_right fun n => ⟨rfl, h.grow (fun _ _ => id) (fun _ _ => a.old) n (x₀ := some x) (fun y hy => ?_) fun y hy => ?_⟩
    · have : y ≠ x := fun e => hy (e ▸ rfl)
      exact ⟨a1.off y this, a.off _ nofun, a.off _ (by simpa using this)⟩
    · cases hy
      exact ⟨fun _ => a1.here.trans a.here.symm, fun hn => (hn (m.mono (fun _ _ => id) fun _ _ => a.old)).elim⟩
theorem read_pub {T₁ T} (h : Alike z keys A T₁ T) (x) :
    Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (call x) T₁) (lawWith (ro law₂) (pub x) T) := by
  rw [pub, lawWith_call, lawWith_call]
  by_cases m : MineOn z keys A T x
  · refine .of_forall _ fun b hb _ => .inl ⟨x, m.mono (fun _ _ => id) fun w v e => ?_, by simp [(mem_ro _ hb).1]⟩
    exact table_grows (pub x) (by rwa [pub, lawWith_call]) e
  cases h0 : T (.inl x) with
  | some v => rw [ro_some _ h0, ro_some _ ((h.other x m).1.trans h0)]; exact .pure (.inr ⟨rfl, h⟩)
  | none =>
    have h1 := (h.other x m).1.trans h0
    rw [ro_none _ h0, ro_none _ h1]
    refine .map ((Coupled.refl x.law).mono (fun v v' e => ?_) le_rfl le_rfl)
    subst e
    have a := Adds.update h0 v
    have a1 := Adds.update h1 v
    refine (Classical.em _).imp_right fun n => ⟨rfl, h.grow (fun _ _ => id) (fun _ _ => a.old) n (x₀ := some x) (fun y hy => ?_) fun y hy => ?_⟩
    · have : y ≠ x := fun e => hy (e ▸ rfl)
      exact ⟨a1.off y this, a.off _ (by simpa using this), a.off _ nofun⟩
    · cases hy
      exact ⟨fun hm => (n ⟨x, hm, fun e => by cases a.here.symm.trans e⟩).elim,
        fun _ => ⟨a1.here.trans a.here.symm, (a.off (.inr x) nofun).trans (h.other x m).2⟩⟩
/-- Sequencing, where a guess stays. -/
theorem near_bind {c : One p π α} {c' : Tabs p π α} {f : α → One p π β} {f' : α → Tabs p π β} {T₁ T}
    (h : Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) c T₁) (lawWith (ro law₂) c' T))
    (hf : ∀ a U₁ U, (a, U) ∈ (lawWith (ro law₂) c' T).support → Alike z keys A U₁ U →
      Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (f a) U₁) (lawWith (ro law₂) (f' a) U)) :
    Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (c >>= f) T₁) (lawWith (ro law₂) (c' >>= f') T) := by
  rw [lawWith_seq, lawWith_seq]
  have := (coupled_support h).bind (Rel₂ := Near₂ z keys A) (k₂ := 1) (ε₂ := 0)
    (f := fun r => lawWith (ro In.law) (f r.1) r.2) (f' := fun r => lawWith (ro law₂) (f' r.1) r.2) fun r r' e => by
      rcases e with ⟨d | ⟨e1, e2⟩, s⟩
      · exact .of_forall _ fun b hb _ => .inl (d.mono (fun _ _ => id) fun _ _ => table_grows _ hb)
      · rw [e1]; exact hf _ _ _ s e2
  simpa using this

/-- An input that honest code may read. -/
def Legit (A : Owned p π) : In p π → Prop
  | .kappa _ sid i _ | .half _ sid i _ | .tag _ sid i _ _ | .stream _ sid i _ => i ∉ p.C → A sid i
  | .pad _ sid _ _ _ i l => i ∉ p.C → l ∉ p.C → A sid i ∧ A sid l
  | _ => True
/-- The halves that game 1 reads before a pad. -/
def before (keys : ℕ → Party p → Key) (honest : Prop) (m : Mem p π) : In p π → One p π Unit
  | .pad k sid V G v i l => if honest ∨ (m.Shown sid i l ∧ m.Shown sid l i) then halvesFirst keys (.pad k sid V G v i l) else pure ()
  | _ => pure ()
theorem drawn_honest {sid : Batch p π} {i l k} (h : drawn keys sid i l = some k) : i ∉ p.C := fun hi => by simp [drawn, hi] at h
theorem look_near (honest : Prop) (m : Mem p π) (sh : ∀ sid i l, m.Shown sid i l → A sid i) {x} (hx : honest → Legit A x) {T₁ T}
    (h : Alike z keys A T₁ T) : Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (before keys honest m x >>= fun _ => call x) T₁)
      (lawWith (ro law₂) (look 1 z keys honest m x) T) := by
  have keyed {x : In p π} {c : Prop} [Decidable c] (hc : c → MineOn z keys A T x) : Coupled (Near₂ z keys A) 1 0
      (lawWith (ro In.law) (pure () >>= fun _ => call x) T₁) (lawWith (ro law₂) (if c then priv x else pub x) T) := by
    rw [pure_bind]; split
    exacts [read_priv h (hc ‹_›), read_pub h x]
  have own {k sid i l} (e : honest → i ∉ p.C → A sid i)
      (c : drawn keys sid i l = some k ∧ (honest ∨ (1 : Stage) = 0 ∨ m.Shown sid i l)) : drawn keys sid i l = some k ∧ A sid i :=
    ⟨c.1, c.2.elim (fun a => e a (drawn_honest c.1)) fun a => a.elim nofun (sh _ _ _)⟩
  cases x with
  | mask => exact keyed fun c => c.2
  | kappa | half | tag => exact keyed (own hx)
  | stream =>
    simp only [look, show ¬ (1 : Stage) = 3 from nofun, if_false]
    exact keyed (own hx)
  | deal | coin => exact pure_bind (m := One p π) () _ ▸ read_pub h _
  | pad k sid V G v i l =>
    have plain : Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (pure () >>= fun _ => call (In.pad k sid V G v i l)) T₁)
        (lawWith (ro law₂) (pub (.pad k sid V G v i l)) T) := by rw [pure_bind]; exact read_pub h _
    by_cases il : i = l
    · simpa only [look, before, halvesFirst, if_pos il, ite_self] using plain
    cases ha : drawn keys sid i l with
    | none => simpa only [look, before, halvesFirst, ha, ite_self] using plain
    | some a => cases hb : drawn keys sid l i with
      | none => simpa only [look, before, halvesFirst, ha, hb, ite_self] using plain
      | some b =>
        simp only [look, before, halvesFirst, ha, hb, if_neg il, show ¬ (1 : Stage) = 0 from nofun, false_or]
        split
        · next hc =>
          have both : A sid i ∧ A sid l := hc.elim (fun e => hx e (drawn_honest ha) (drawn_honest hb))
            fun e => ⟨sh _ _ _ e.1, sh _ _ _ e.2⟩
          simp only [bind_assoc, pure_bind]
          refine near_bind (read_priv h (x := .half a sid i l) ⟨ha, both.1⟩) fun u U₁ U hu h1 =>
            near_bind (read_priv h1 (x := .half b sid l i) ⟨hb, both.2⟩) fun w W₁ W hw h2 => ?_
          have e1 : U (.inr (.half a sid i l)) = some u := by
            rw [priv, lawWith_call] at hu; have := (mem_ro _ hu).1; dsimp only at this; simp [this]
          have e2 : W (.inr (.half b sid l i)) = some w := by
            rw [priv, lawWith_call] at hw; have := (mem_ro _ hw).1; dsimp only at this; simp [this]
          split
          · exact read_priv h2 ⟨il, a, ha, b, hb, u, w, table_grows _ hw e1, e2, ‹_›⟩
          · exact read_pub h2 _
        · exact plain
end Gyre.Links
