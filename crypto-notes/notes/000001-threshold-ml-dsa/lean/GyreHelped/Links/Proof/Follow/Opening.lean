import GyreHelped.Links.Proof.Follow.Still
import GyreHelped.Links.Proof.Follow.Face
/-! # The first two steps of the links, which draw encapsulations, in both games -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {Q α β : Type} {R : Q → Type}

/-- Each call meets `ok`, and each result meets `P`. -/
def Only (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Only ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok P (k r)
namespace Only
variable {ok : Q → Prop} {P : β → Prop}
theorem bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Only ok (fun _ => True) c) (hf : ∀ a, Only ok P (f a)) :
    Only ok P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only ok (fun _ => True) (f i)) : Only ok (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
end Only

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ}
/-- The cells that the first two steps read. -/
def Inert : (net p L).Cell κ → Prop | .inl _ | .inr (.key ..) | .inr (.link ..) => True | _ => False
theorem only_peers {γ : Type} (a) {f : (net p L).P → (net p L).Tables κ γ} (h : ∀ b, Only Inert (fun _ => True) (f b)) :
    Only Inert (fun _ => True) (Net.peers a f) :=
  Only.bind (Only.each fun _ => by dsimp only; split; exacts [(h _).bind fun _ => trivial, trivial]) fun _ => trivial
theorem only_enclose {S : ℕ} (z : Seeds p L κ S) (x e) : Only Inert (fun _ => True) (Net.enclose z x e) := by
  cases x; exacts [fun _ => trivial, trivial]
/-- What such a step leaves of the book. -/
structure Opened (b b₁ : (net p L).Book κ) : Prop where
  used : b₁.used = b.used
  nonces : b₁.nonces = b.nonces
  made : ∀ r a c z, .tag r a c z ∈ b₁.made → .tag r a c z ∈ b.made
  up : ∀ r a, b.ends r a matches .linked .. → b₁.ends r a matches .linked ..
  honest : (∀ r a, b.ends r a matches .idle ∨ a ∈ (net p L).honest) → ∀ r a, b₁.ends r a matches .idle ∨ a ∈ (net p L).honest
theorem put_ends {b : (net p L).Ends κ} {r a e} (r' a') : b.put r a e r' a' = if r' = r ∧ a' = a then e else b r' a' := by
  unfold Net.Ends.put
  by_cases h : r' = r
  · subst h; by_cases h' : a' = a <;> simp [h']
  · simp [h]
theorem opened_put {b : (net p L).Book κ} {r a e m l} (h1 : ¬ b.ends r a matches .linked ..)
    (h2 : a ∈ (net p L).honest ∨ ¬ b.ends r a matches .idle) (h3 : ∀ r a c z, .tag r a c z ∈ m → .tag r a c z ∈ b.made) :
    Opened b { b with ends := b.ends.put r a e, made := m, started := l } := by
  refine ⟨rfl, rfl, h3, fun r' a' h => ?_, fun k r' a' => ?_⟩
  · dsimp only; rw [put_ends, if_neg]; exact h
    rintro ⟨rfl, rfl⟩; exact h1 h
  · dsimp only; rw [put_ends]
    by_cases h : r' = r ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := h; exact .inr (h2.elim id fun h => (k _ _).resolve_left h)
    · rw [if_neg h]; exact k r' a'
theorem Opened.refl (b : (net p L).Book κ) : Opened b b := ⟨rfl, rfl, fun _ _ _ _ h => h, fun _ _ h => h, id⟩
/-- The first two steps. -/
def Opening : (net p L).Ask κ → Prop | .first .. | .second .. => True | _ => False
theorem only_ideal {S : ℕ} (z : Seeds p L κ S) (x) (hx : Opening x) (b) : Only Inert (fun y => Opened b y.2) (Net.ideal z x b) := by
  cases x <;> try exact hx.elim
  all_goals simp only [Net.ideal]; split
  · next e _ =>
    split
    · next h => exact (only_peers _ fun _ => only_enclose ..).bind fun _ => opened_put (by simp [e]) (.inl h) fun _ _ _ _ h => h
    · exact .refl _
  · exact .refl _
  · next e _ =>
    refine (only_peers _ fun c => Only.bind ?_ fun _ => (only_enclose ..).bind fun _ => ?_).bind fun y =>
      opened_put (by simp [e]) (.inr (by simp [e])) fun _ _ _ _ h => ?_
    · unfold Net.keyWith; split; · trivial
      split <;> exact ⟨trivial, fun _ => trivial⟩
    · split <;> exact ⟨trivial, fun _ => trivial⟩
    · refine (List.mem_append.1 h).resolve_left fun h => ?_
      obtain ⟨c, -, h⟩ := List.mem_filterMap.1 h
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
      cases h
  · exact .refl _
theorem ideal_used {S : ℕ} (z : Seeds p L κ S) (x) (hx : Opening x) (b : (net p L).Book κ) (l) : Net.ideal z x { b with used := l } =
    (fun y => (y.1, { y.2 with used := l })) <$> Net.ideal z x b := by
  cases x <;> try exact hx.elim
  all_goals simp only [Net.ideal]; split
  · split <;> simp
  · rfl
  · simp
  · rfl
/-- Inert cells are read at their own places in both games. -/
theorem inert_coupled {P : α → Prop} {c : (net p L).Tables κ α} (h : Only Inert P c) (u : Ghost p L κ) (I : Engine.State p L) :
    Coupled (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ r'.2 = I ∧ ∃ l, r.2 = { u with seen := l ++ u.seen } ∧ ∀ y ∈ l, ∃ w, y = .inr w ∧ Inert w) 1 0
      (fixed X.far ((c.via fun w => call (R := Own.Out) (.inr w)).serve (watch X.cap) u))
      (fixed X.g ((c.via fun w => table (.inr w)).serve (low X.H X.E X.sl X.ω) I)) := by
  induction c generalizing u with
  | ret a => exact Coupled.pure ⟨rfl, h, rfl, [], rfl, fun _ h => by cases h⟩
  | draw l k ih =>
    have := (Coupled.refl l).bind (f := fun b => fixed X.far (((k b).via fun w => call (R := Own.Out) (.inr w)).serve (watch X.cap) u))
      (f' := fun b => fixed X.g (((k b).via fun w => table (.inr w)).serve (low X.H X.E X.sl X.ω) I))
      fun b b' e => by subst e; exact ih b (h b) u
    rwa [mul_one, add_zero] at this
  | ask x k ih =>
    have e : fixed X.far (((Prog.ask x k).via fun w => call (R := Own.Out) (.inr w)).serve (watch X.cap) u) =
        fixed X.far (((k (X.g (.inl (.inr x)))).via fun w => call (R := Own.Out) (.inr w)).serve (watch X.cap)
          { u with seen := .inr x :: u.seen }) := by
      rcases x with x | x
      · rfl
      · cases x <;> first | rfl | exact h.1.elim
    rw [e]
    refine (ih _ (h.2 _) _).mono ?_ le_rfl le_rfl
    rintro r r' ⟨a, b, c, l, d, f⟩
    refine ⟨a, b, c, l ++ [.inr x], by simpa using d, fun y hy => (List.mem_append.1 hy).elim (f y) fun hy => ⟨x, by simpa using hy, h.1⟩⟩

theorem Rel.opened {w : St p L κ} {s t} (h : Rel X w s t) {b₁} (o : Opened w.b b₁) {l} (hl : ∀ y ∈ l, ∃ v, y = .inr v ∧ Inert v) :
    Rel X ⟨b₁, { w.u with seen := l ++ w.u.seen }, { b₁ with used := w.b'.used }, w.c, w.I⟩ s t := by
  have W := h.wire
  refine { h with
    wire := { W with
      ends := rfl, made := rfl, count := rfl, started := rfl, honest := o.honest W.honest
      seen := fun y => (W.seen y).trans ⟨List.mem_append_right _, fun e => (List.mem_append.1 e).resolve_left fun e => ?_⟩
      fresh := fun a n e => o.nonces ▸ W.fresh a n ((List.mem_append.1 e).resolve_left fun e => ?_)
      used := o.used ▸ W.used }
    takes := h.takes.imp fun _ _ e => ⟨e.1, { e.2.1 with }, e.2.2⟩
    batch := fun x hx => { h.batch x hx with }
    key := fun x hx => { h.key x hx with linked := o.up _ _ (h.key x hx).linked }
    made := fun r a c z e => h.made r a c z (o.made r a c z e) }
  · obtain ⟨_, e, -⟩ := hl _ e; cases e
  · obtain ⟨_, e, k⟩ := hl _ e; cases e; exact k
/-- The first two steps keep `Rel`. -/
theorem opening_coupled {w : St p L κ} {s t} (h : Rel X w s t) (x) (hx : Opening x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel X ⟨r.2.1, r.2.2, r'.2.1.1, r'.2.1.2, r'.2.2⟩ s t) 1 0
      (fixed X.far (hostA X.cap X.z (.inl x) (w.b, w.u))) (fixed X.g (hostI X.cap X.H X.E X.sl X.z X.ω (.inl x) ((w.b', w.c), w.I))) := by
  have e : w.b' = { w.b with used := w.b'.used } := by
    have W := h.wire
    dsimp only; rw [← W.ends, ← W.made, ← W.count, ← W.started]
  have e1 : fixed X.far (hostA X.cap X.z (.inl x) (w.b, w.u)) = (fixed X.far (((Net.ideal X.z x w.b).via fun v =>
      call (R := Own.Out) (.inr v)).serve (watch X.cap) w.u)).map fun y => (y.1.1, y.1.2, y.2) := fixed_map' ..
  have e2 : fixed X.g (hostI X.cap X.H X.E X.sl X.z X.ω (.inl x) ((w.b', w.c), w.I)) = (fixed X.g (((Net.ideal X.z x w.b).via
      fun v => table (.inr v)).serve (low X.H X.E X.sl X.ω) w.I)).map fun y => (y.1.1, ({ y.1.2 with used := w.b'.used }, w.c), y.2) := by
    rw [← fixed_map']
    simp only [hostI, respond]
    rw [e, ideal_used _ _ hx]
    simp only [via_map, serve_map, Functor.map_map]
  rw [e1, e2]
  refine Coupled.map ((inert_coupled (only_ideal X.z x hx w.b) w.u w.I).mono ?_ le_rfl le_rfl)
  rintro ⟨⟨a, b₁⟩, u⟩ ⟨r', I⟩ ⟨rfl, b, rfl, l, rfl, f⟩
  exact ⟨rfl, h.opened b f⟩
end GyreHelped.Links
