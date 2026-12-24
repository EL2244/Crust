import RobustTables.Proof.Batches.Over.Basic
import MoulinTables.Proof.Engine.Runs.Local

/-! # Programs that draw and call alike, and states of the simulator that differ in streams that no run reads -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables.Run.Local (flat onto)
open RobustTools RobustTools.Extra

section Par
variable {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Two programs make the same draws and the same calls, all of which meet ok, and their results are related. -/
inductive Par (ok : Q → Prop) (Rel : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : Rel a b → Par ok Rel (.ret a) (.ret b)
  | draw {ι : Type} (l : PMF ι) {k k'} : (∀ c, Par ok Rel (k c) (k' c)) → Par ok Rel (.draw l k) (.draw l k')
  | ask (x : Q) {k k'} : ok x → (∀ r, Par ok Rel (k r) (k' r)) → Par ok Rel (.ask x k) (.ask x k')
/-- All calls are allowed. -/
abbrev Any : Q → Prop := fun _ => True
namespace Par
variable {ok : Q → Prop} {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {x : Prog Q R α} {y : Prog Q R β}
theorem pure {a b} (h : Rel a b) : Par ok Rel (Pure.pure a : Prog Q R α) (Pure.pure b) := .ret h
theorem bind (h : Par ok Rel x y) {f : α → Prog Q R γ} {f' : β → Prog Q R δ} (hf : ∀ a b, Rel a b → Par ok Rel' (f a) (f' b)) :
    Par ok Rel' (x >>= f) (y >>= f') := by
  induction h with
  | ret r => exact hf _ _ r
  | draw l _ ih => exact .draw l ih
  | ask c o _ ih => exact .ask c o ih
theorem map (h : Par ok Rel x y) {f : α → γ} {f' : β → δ} (hf : ∀ a b, Rel a b → Rel' (f a) (f' b)) : Par ok Rel' (f <$> x) (f' <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun a b r => pure (hf a b r)
theorem mono {Rel' : α → β → Prop} (h : Par ok Rel x y) (hf : ∀ a b, Rel a b → Rel' a b) : Par ok Rel' x y := by
  rw [← bind_pure x, ← bind_pure y]; exact h.bind fun a b r => pure (hf a b r)
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {x' : Prog Q R α} {y' : Prog Q R β} (e : c ↔ c') (h : c → Par ok Rel x y) (h' : ¬ c → Par ok Rel x' y') :
    Par ok Rel (if c then x else x') (if c' then y else y') := by
  by_cases a : c
  · rw [if_pos a, if_pos (e.1 a)]; exact h a
  · rw [if_neg a, if_neg (mt e.2 a)]; exact h' a
theorem call {z : Q} (h : ok z) : Par ok Eq (Common.call z : Prog Q R _) (Common.call z) := .ask z h fun _ => .ret rfl
theorem sample (l : PMF α) : Par ok Eq (Common.sample l : Prog Q R _) (Common.sample l) := .draw l fun _ => .ret rfl
/-- A step that both programs share. -/
theorem seq (h : Par ok Eq x x) {f : α → Prog Q R γ} {f' : α → Prog Q R δ} (hf : ∀ a, Par ok Rel' (f a) (f' a)) : Par ok Rel' (x >>= f) (x >>= f') :=
  h.bind fun a _ e => e ▸ hf a
theorem leaves {J : α → Prop} (h : Leaves J x) : Par Any (fun a b => a = b ∧ J a) x x := by
  induction x with
  | ret a => exact .ret ⟨rfl, h⟩
  | draw l _ ih => exact .draw l fun c => ih c (h c)
  | ask c _ ih => exact .ask c trivial fun r => ih r (h r)
theorem refl (x : Prog Q R α) : Par Any Eq x x := (leaves (MoulinTables.Run.Local.leaves_true x)).mono fun _ _ h => h.1
/-- A program and its image under a map. -/
theorem image {J : α → Prop} (h : Leaves J x) (f : α → β) : Par Any (fun a b => b = f a ∧ J a) x (f <$> x) := by
  have := (leaves h).map (f := id) (f' := f) (Rel' := fun a b => b = f a ∧ J a) fun a b r => ⟨r.1 ▸ rfl, r.2⟩
  rwa [id_map] at this
theorem via {ok' : Q' → Prop} (h : Par ok Rel x y) {g : (c : Q) → Prog Q' R' (R c)} (hg : ∀ c, ok c → Par ok' Eq (g c) (g c)) :
    Par ok' Rel (x.via g) (y.via g) := by
  induction h with
  | ret r => exact .ret r
  | draw l _ ih => exact .draw l ih
  | ask c o _ ih => exact (hg c o).seq ih
/-- Hosts that agree on the allowed calls give related results. -/
theorem run (h : Par ok Rel x y) {H : (c : Q) → σ → PMF (R c × σ)} {H' : (c : Q) → τ → PMF (R c × τ)} {S : σ → τ → Prop}
    (hH : ∀ c s t, ok c → S s t → Coupled (fun a b => a.1 = b.1 ∧ S a.2 b.2) 1 0 (H c s) (H' c t)) {s t} (r : S s t) :
    Coupled (fun a b => Rel a.1 b.1 ∧ S a.2 b.2) 1 0 (lawWith H x s) (lawWith H' y t) := by
  induction h generalizing s t with
  | ret e => exact Coupled.pure ⟨e, r⟩
  | draw l _ ih => exact MoulinCores.coupled_binds l fun c _ => ih c r
  | ask c o _ ih =>
    refine MoulinCores.coupled_seq (hH c s t o r) ?_
    rintro ⟨a, s'⟩ ⟨_, t'⟩ ⟨rfl, r'⟩
    exact ih a r'
end Par
end Par

variable {G : Setting} [G.Chosen] {E : Extra G}
variable (G) in
/-- The name and the program of each run that has started. -/
abbrev Tags := G.H → ℕ → Option (G.Dg × G.Program)
variable (G) in
abbrev Known := Option (G.Program → G.Table)
def tableOf (k : Known G) (P : G.Program) : G.Table := k.getD (Classical.arbitrary _) P
/-- The known streams agree where runs read them. -/
def Meet (as : Tags G) (k k' : Known G) : Prop := ∀ i n rid P, as i n = some (rid, P) → flat (tableOf k' P) rid = flat (tableOf k P) rid
/-- The streams of spoiled batches, under their own names. -/
def worlds (s : E.Sim) (rid : G.Dg) : Option (G.Table × G.Cars × G.Track) := (s.world rid).map fun w => (flat w.1 rid, w.2)
/-- Two states of the simulator with the known streams k and k'. -/
structure Sims (as : Tags G) (k k' : Known G) (s s' : E.Sim) : Prop where
  known : s.base.known = k
  same : s' = { s with base := onto k' s.base, world := s'.world }
  world : worlds s' = worlds s
  base : ∀ i n c, copied (s.base.runs i n) = some c → as i n = some (c.view.rid, c.req.prog)
  live : ∀ i n L, s.runs i n = some L → as i n = some (L.view.rid, L.req.prog)
  verdict : ∀ rid v ok, s.verdict rid = some (v, ok) → v.rid = rid
/-- The same, with the public memory. -/
structure Pair (as : Tags G) (k k' : Known G) (u u' : E.Mem × E.Sim) : Prop where
  mem : u'.1 = u.1
  runs : ∀ i n c, u.1.runs i n = some c → as i n = some (c.view.rid, c.req.prog)
  sims : Sims as k k' u.2 u'.2
/-- The call is no start. -/
def NoStart : G.Both ⊕ E.Hash → Prop | .inl (.inl (.start ..)) => False | _ => True

end RobustTables.Batch.Over.Near
