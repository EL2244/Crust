import Refine.Nunatak.Proof.WholeLink.Strip
/-! # Records with other keys of signing's links -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey RState RandState Seed RAsk Bad Hook engine)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Sim LinkAsk Holder holder away leaves_bind leaves_true leaves_map leaves_mono)
open nunatak (Abort)

variable {α β γ : Type}
theorem sim_of_map {p : world.Prog α} {q : world.Prog β} {f : α → γ} {g : β → γ} {Bad} (e : f <$> p = g <$> q) :
    Sim (fun a b => f a = g b) Bad p q := by
  induction p generalizing q with
  | ask x => exact x.elim
  | ret a =>
    cases q with
    | ask x => exact x.elim
    | ret b => exact .ret (Prog.ret.inj e)
    | draw => cases e
  | draw l k ih =>
    cases q with
    | ask x => exact x.elim
    | ret b => cases e
    | draw l' k' =>
      obtain ⟨rfl, e₁, e₂⟩ := Prog.draw.inj e
      obtain rfl := eq_of_heq e₁
      exact .draw l fun x => ih x (congrFun (eq_of_heq e₂) x)
theorem map_leaves {Q : Type} {R : Q → Type} {p : Prog Q R α} {P : α → Prop} {f g : α → β} (h : Leaves P p)
    (e : ∀ a, P a → f a = g a) : f <$> p = g <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (e a h)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem still (p : world.Prog α) : p.serve (fun x (t : Unit) => (·, t) <$> (call x : world.Prog _)) () = (·, ()) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x => exact x.elim
set_option maxRecDepth 4000 in
theorem fetch_here {Q σ : Type} {R : Q → Type} (H : Hook gfField etaMac world Q R σ) {p rq sd v}
    (hv : ∀ s, Leaves (·.1 = v) (H.src p (some rq) sd s)) (s) : Leaves (·.1 sd = v) (H.fetch p rq sd s) := by
  unfold Hook.fetch
  refine leaves_bind (hv s) fun a e => leaves_bind (leaves_true _) fun b _ => ?_
  refine (show Leaves _ (pure _) from ?_)
  exact (if_pos (Eq.refl sd)).trans e

abbrev Records := Party × Sid → Record
/-- What a run on tables holds fixed. -/
structure Board where (C : Outside) (c : Corruption) (h : Coded) (T : Tables) (K : Keys) (keys : Party → PairKey)
def lifting (T : Tables) : (y : world.Q ⊕ Call gfField etaMac) → world.Prog (Two world.R (Call.Reply gfField etaMac) y)
  | .inl y => y.elim
  | .inr z => pure (T.1 z)
def wipe (st : RandState gfField etaMac) : RandState gfField etaMac := { st with seeds := fun _ => none }
def erase (u : Engines) : Engines := ((u.1.1, wipe u.1.2), u.2)
/-- The records ρ with the keys κ. -/
def plant (κ : Party × Sid → B32) (ρ : Records) : Records := fun y => ({ (ρ y).1 with onlineMac := κ y }, (ρ y).2)
def swap (c : Corruption) (κ : Party × Sid → B32) : (x : Asking) → Engines → Answering x → Answering x
  | .inr (.pass (.onlineKey i) h), u, r => (shows c (.inr (.pass (.onlineKey i) h)) u).elim r fun y => some (κ y)
  | _, _, r => r
namespace Board
variable (Y : Board) (ρ : Records)
abbrev hook : Hook gfField etaMac world world.Q world.R (RandState gfField etaMac) :=
  letI := EarlyRule.specified
  Nunatak.Engine.Wire.hook world Y.c Y.C.Fw (lifting Y.T) (fun p s => (·.1) <$> (pure (ρ (p, s)) : world.Prog Record))
    Y.K.a Y.K.s Y.K.piece Y.keys
abbrev pad (p : Party) (s : Sid) (i : Signer) (j : Fin 1025) : world.Prog (Fin padLen → Fin 256) :=
  if hiddenKey Y.c p then (·.2 i j) <$> (pure (ρ (p, s)) : world.Prog Record) else pure ((Y.C.Fw (Y.keys p) s).2 i j)
abbrev atop (H : Hook gfField etaMac world world.Q world.R (RandState gfField etaMac)) (ρ : Records) :=
  Nunatak.Engine.Wire.host (crateCode Y.h) H (fun y => pure (Y.T.2 y)) (Y.pad ρ) Y.K.a.2 Y.c Y.K.piece
/-- The parties on the tables and the records ρ. -/
def host : (x : Asking) → Engines → world.Prog (Answering x × Engines) := Y.atop (Y.hook ρ) ρ
theorem host_eq : Y.host ρ = opened Y.C Y.c Y.h (lifting Y.T) (fun y => pure (Y.T.2 y)) (fun p s => pure (ρ (p, s))) Y.K Y.keys := rfl
/-- The same parties, which show the keys κ. -/
def swapped (κ : Party × Sid → B32) (x : Asking) (u : Engines) : world.Prog (Answering x × Engines) :=
  (fun r => (swap Y.c κ x u r.1, r.2)) <$> Y.host ρ x u
def plain (σ : Party × Sid → Sd) : Hook gfField etaMac world world.Q world.R (RandState gfField etaMac) :=
  { Y.hook ρ with src := fun p rq sd st => pure (if hiddenKey Y.c p then
      (σ (p, sd), wipe (Nunatak.Engine.Wire.note st p rq sd (σ (p, sd)))) else (strip (Y.C.Fw (Y.keys p) sd).1, st)) }
theorem follows : Nunatak.Engine.Follows (Y.plain ρ fun y => strip (ρ y).1) (shorn (Y.hook ρ))
    (fun x (t : Unit) => (·, t) <$> (call x : world.Prog _)) fun st => (wipe st, ()) where
  ora y s := by rw [still]; simp only [plain, shorn, Nunatak.Engine.Wire.hook, Functor.map_map]; rfl
  hiddenKeys _ := rfl
  src p rq sd s := by
    rw [still]
    simp only [plain, shorn, Nunatak.Engine.Wire.hook]
    split
    · simp only [map_pure, Nunatak.Engine.up, Nunatak.Engine.Wire.note]
      cases rq
      · rfl
      · by_cases m : (p, sd) ∈ s.readSeeds <;> simp only [wipe, m, ↓reduceIte] <;> rfl
    · rfl
  sign x s := by rw [still]; simp only [plain, shorn, Nunatak.Engine.Wire.hook, Functor.map_map]; rfl
  settle _ _ _ _ _ := rfl
theorem base (x u) : Y.atop (Y.plain ρ fun y => strip (ρ y).1) ρ x (erase u) =
    (fun r => (r.1, erase r.2)) <$> Y.atop (shorn (Y.hook ρ)) ρ x u := by
  have e := Nunatak.Engine.Wire.host_serve (crateCode Y.h) (hash₁ := fun y => pure (Y.T.2 y)) (hash := fun y => pure (Y.T.2 y))
    (fun _ _ => rfl) (pad₁ := Y.pad ρ) (pad := Y.pad ρ) (fun _ _ _ _ _ => still _) (Y.follows ρ) Y.K.a.2 Y.c Y.K.piece x u.1.1 u.1.2 u.2
  rw [still] at e
  have := congrArg (Prod.fst <$> ·) e
  simp only [Functor.map_map] at this
  exact (id_map _).symm.trans this
/-- The key that the ask shows. -/
def shown (i : ℕ) (u : Engines) : Option B32 := u.1.1.runs[i]?.bind fun r => r.request.bind fun rq => r.sid.map fun s =>
  if hiddenKey Y.c (rq.plan.roles 0) then (ρ (rq.plan.roles 0, s)).1.onlineMac else (Y.C.Fw (Y.keys (rq.plan.roles 0)) s).1.onlineMac
theorem key_leaves (i h u) : Leaves (·.1 = Y.shown ρ i u) (Y.host ρ (.inr (.pass (.onlineKey i) h)) u) := by
  obtain ⟨⟨z, s⟩, f⟩ := u
  refine leaves_map ?_
  simp only [engine, shown]
  cases z.runs[i]? with
  | none => rfl
  | some r =>
    dsimp only [Option.bind_some]
    cases r.request with
    | none => rfl
    | some rq =>
      cases r.sid with
      | none => rfl
      | some sd =>
        generalize hv : (if hiddenKey Y.c (rq.plan.roles 0) then (ρ (rq.plan.roles 0, sd)).1
          else (Y.C.Fw (Y.keys (rq.plan.roles 0)) sd).1) = v
        refine leaves_bind (P := fun a : (Piece → Sid → Sd) × _ => a.1 2 sd = v)
          (leaves_bind (P := fun a : (Piece → Sid → Sd) × _ => a.1 2 sd = v) ?_ fun _ e => e) fun a e => ?_
        · subst hv
          refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
            leaves_bind (fetch_here _ (fun s => ?_) _) fun _ e => e
          show Leaves _ (if hiddenKey Y.c (rq.plan.roles 0) then _ else _)
          split <;> rfl
        · show some (a.1 2 sd).onlineMac = _
          rw [e, ← hv]; dsimp only [Option.bind_some, Option.map_some]; split <;> rfl
theorem erased_other (x) (k : ∀ i h, x ≠ .inr (.pass (.onlineKey i) h)) (u) : (fun r => (r.1, erase r.2)) <$> Y.host ρ x u =
    Y.atop (Y.plain ρ fun y => strip (ρ y).1) ρ x (erase u) := by
  rw [base, atop, host_shorn _ (fun _ _ _ _ _ => rfl) _ _ _ _ _ _ x k]; rfl
theorem erased_key (i h u) (a : Option B32 → Option B32) :
    (fun r => (a r.1, erase r.2)) <$> Y.host ρ (.inr (.pass (.onlineKey i) h)) u = (fun r => (a (Y.shown ρ i u), r.2)) <$>
      Y.atop (Y.plain ρ fun y => strip (ρ y).1) ρ (.inr (.pass (.onlineKey i) h)) (erase u) := by
  rw [base, Functor.map_map, map_leaves (Y.key_leaves ρ i h u) (g := fun r => (a (Y.shown ρ i u), erase r.2)) fun _ e => by rw [e]]
  obtain ⟨⟨z, s⟩, f⟩ := u
  simp only [host, Nunatak.Engine.Wire.host, key_shorn, Functor.map_map]
theorem plant_step (κ x) {u u'} (e : erase u' = erase u) : (fun r => (r.1, erase r.2)) <$> Y.host (plant κ ρ) x u' =
    (fun r => (r.1, erase r.2)) <$> Y.swapped ρ κ x u := by
  have same : Y.atop (Y.plain (plant κ ρ) fun y => strip (plant κ ρ y).1) (plant κ ρ) =
      Y.atop (Y.plain ρ fun y => strip (ρ y).1) ρ := rfl
  by_cases k : ∃ i h, x = .inr (.pass (.onlineKey i) h)
  · obtain ⟨i, h, rfl⟩ := k
    have z : u'.1.1 = u.1.1 := congrArg (·.1.1) e
    rw [swapped, Functor.map_map]
    refine (Y.erased_key _ i h u' fun a => a).trans
      (.trans ?_ (Y.erased_key ρ i h u fun a => swap Y.c κ (.inr (.pass (.onlineKey i) h)) u a).symm)
    rw [same, e]
    refine congrArg (fun a => (fun r : Option B32 × Engines => (a, r.2)) <$> _) ?_
    simp only [shown, swap, shows, z]
    cases u.1.1.runs[i]? with
    | none => rfl
    | some r =>
      dsimp only [Option.bind_some]
      cases r.request with
      | none => rfl
      | some rq =>
        cases r.sid with
        | none => rfl
        | some sd => dsimp only [Option.bind_some, Option.map_some]; split <;> rfl
  · have k' : ∀ i h, x ≠ .inr (.pass (.onlineKey i) h) := fun i h e => k ⟨i, h, e⟩
    have s : ∀ a, swap Y.c κ x u a = a := fun a => by
      rcases x with y | y | ⟨x, hx⟩ | _ | _ <;> try rfl
      cases x <;> first | rfl | exact absurd rfl (k' _ _)
    rw [swapped, Functor.map_map, Y.erased_other _ x k', same, e, ← Y.erased_other _ x k']
    simp only [s]
theorem plant_serve (κ) (q : Above α) {u u'} (e : erase u' = erase u) : Sim (fun a b => a.1 = b.1 ∧ erase a.2 = erase b.2)
    (fun _ => False) (q.serve (Y.host (plant κ ρ)) u') (q.serve (Y.swapped ρ κ) u) := by
  induction q generalizing u u' with
  | ret a => exact .ret ⟨rfl, e⟩
  | draw l k ih => exact .draw l fun x => ih x e
  | ask x k ih =>
    refine (sim_of_map (Bad := fun _ => False) (Y.plant_step ρ κ x e)).bind (fun a b r => ?_) fun _ x => x.elim
    have := Prod.mk.inj r
    rw [this.1]; exact ih _ this.2
end Board

end Refine.Nunatak.Whole
