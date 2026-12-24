import Refine.GyreHelpedBatch.Proof.Play.Hashed.ModelLocal
import Refine.GyreHelpedBatch.Proof.Play.Hashed.ModelLaws
/-! # Streams drawn at a join give a table drawn whole -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal
variable {c : Scene} {α : Type}

abbrev Place (c : Scene) := Fin 2 × Fin 3 × Fin c.M × Fin c.M
def places (c : Scene) (j : Fin c.M) : List (Place c) :=
  (univ : Finset (Place c)).toList.filter fun x => (x.2.2.1 = j ∨ x.2.2.2 = j) ∧ x.2.2.1 ∉ c.Ch ∧ x.2.2.2 ∉ c.Ch
def fill (ρ : Rid c.p) (C : Cells c) (x : Place c) : Pg (Cells c) :=
  if (C ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome then pure C else C.place ρ x <$> sample (unif Stream)
/-- The batch and helper of the process that a move joins. -/
def joins (mv : Move c.p lock) (s : Rec c) : Option (Rid c.p × Fin c.M) := match mv with
  | .join n _ => match s.batches[n]? with
    | some ⟨.inl j, r, t, some ns, _, _, _, _, _, _, _⟩ => some (⟨r, t, ns⟩, j)
    | _ => none
  | _ => none
def refill (C : Cells c) : Option (Rid c.p × Fin c.M) → Pg (Cells c)
  | some x => (places c x.2).foldlM (fill x.1) C
  | none => pure C
/-- The model's host on a whole table, and on streams that are drawn at each join. -/
def whole (ω : Table c.p lock) (mv : Move c.p lock) (z : Rec c × Cooked c) : Pg (mv.Reply × Rec c × Cooked c) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> cooked (model ω mv z.1) z.2
def late (ω : Table c.p lock) (mv : Move c.p lock) (z : (Rec c × Cooked c) × Cells c) : Pg (mv.Reply × (Rec c × Cooked c) × Cells c) := do
  let y ← whole (tableOf ω z.2) mv z.1
  (fun C => (y.1, y.2, C)) <$> refill z.2 (joins mv y.2.1)

def Cells.Under (C C' : Cells c) : Prop := ∀ ρ t u a b, (C ρ t u a b).isSome → (C' ρ t u a b).isSome
def Stocked (C : Cells c) (ρ : Rid c.p) (j : Fin c.M) : Prop := ∀ x ∈ places c j, (C ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome
def Ready (s : Rec c) (C : Cells c) : Prop := Shape s ∧ ∀ x ∈ s.batches, ∀ j ns, x.party = .inl j → x.nonces = some ns → Stocked C ⟨x.run, x.task, ns⟩ j

theorem keySame_cells (ω β : Table c.p lock) (C C' : Cells c) : KeySame (tableOf ω C) (tableOf (mix ω β) C') :=
  fun _ => ⟨fun _ a b _ => by cases a <;> cases b <;> rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem streams_cell {ω ω' : Table c.p lock} {C : Cells c} {ρ : Rid c.p} {k u} (hk : k < 2) (hu : u < 3) {a b} (h : (C ρ ⟨k, hk⟩ ⟨u, hu⟩ a b).isSome) (i) :
    (tableOf ω C).streams ρ.run (.inl (ρ.task, ρ.nonces)) k (.inl a) (.inl b) (Nat.pair u i) =
      (tableOf ω' C).streams ρ.run (.inl (ρ.task, ρ.nonces)) k (.inl a) (.inl b) (Nat.pair u i) := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h
  unfold Table.streams
  split
  · simp only [tableOf, Nat.unpair_pair, hk, hu, and_self, ↓reduceDIte]
    rw [show C ⟨ρ.run, ρ.task, ρ.nonces⟩ ⟨k, hk⟩ ⟨u, hu⟩ a b = some v from e]; rfl
  · rfl
theorem whole_cells {s C} (h : Ready s C) (ω β : Table c.p lock) (mv U) : whole (tableOf ω C) mv (s, U) = whole (tableOf (mix ω β) C) mv (s, U) := by
  unfold whole model
  rw [answer_local (keySame_cells ω β C C) h.1 fun x hx j ns hj hn k hk b hb u hu i => ?_]
  obtain ⟨⟨j', e, good⟩, -⟩ := h.1 x hx
  obtain rfl : j' = j := Sum.inl.inj (e.symm.trans hj)
  have f := h.2 x hx j' ns hj hn
  exact ⟨streams_cell (ρ := ⟨x.run, x.task, ns⟩) hk hu (f (⟨k, hk⟩, ⟨u, hu⟩, j', b) (by simp [places, good, hb])) i,
    streams_cell (ρ := ⟨x.run, x.task, ns⟩) hk hu (f (⟨k, hk⟩, ⟨u, hu⟩, b, j') (by simp [places, good, hb])) i⟩

theorem leaves_support {P : α → Prop} {p : Pg α} (h : Leaves P p) : ∀ a ∈ (lawOf p).support, P a := by
  induction p with
  | ret a =>
    intro b hb
    rw [show lawOf (Prog.ret a) = .pure a from Env.law_pure _ _, PMF.mem_support_pure_iff] at hb
    exact hb ▸ h
  | draw l k ih =>
    intro b hb
    rw [show lawOf (Prog.draw l k) = l.bind fun x => lawOf (k x) from Env.law_sample_seq .., PMF.mem_support_bind_iff] at hb
    obtain ⟨x, -, hx⟩ := hb
    exact ih x (h x) b hx
  | ask x => exact x.elim
theorem leaves_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind_all (g x s) fun r => ih r.1 (h r.1) r.2
theorem fills_leave (ρ : Rid c.p) (l : List (Place c)) (C : Cells c) :
    Leaves (fun C' => C.Under C' ∧ ∀ x ∈ l, (C' ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome) (l.foldlM (fill ρ) C) := by
  induction l generalizing C with
  | nil => exact ⟨fun _ _ _ _ _ h => h, by simp⟩
  | cons x l ih =>
    rw [List.foldlM_cons]
    refine leaves_bind (leaves_mono (P := fun C₁ => C.Under C₁ ∧ (C₁ ρ x.1 x.2.1 x.2.2.1 x.2.2.2).isSome) ?_ fun C₁ h => leaves_mono (ih C₁) fun C' h' =>
      ⟨fun _ _ _ _ _ e => h'.1 _ _ _ _ _ (h.1 _ _ _ _ _ e), fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h'.1 _ _ _ _ _ h.2) (h'.2 y)⟩)
    unfold fill
    split_ifs with e
    · exact ⟨fun _ _ _ _ _ h => h, e⟩
    · refine leaves_map _ (leaves_all _ fun v => ⟨fun ρ' t u a b h => ?_, by simp [Cells.place]⟩)
      unfold Cells.place; split_ifs; exacts [rfl, h]
theorem ready_after {s s' : Rec c} {C mv} (h : Ready s C) (a : After s mv s') : Leaves (Ready s') (refill C (joins mv s')) := by
  have go (C') (le : C.Under C') (new : ∀ ρ j, joins mv s' = some (ρ, j) → Stocked C' ρ j) : Ready s' C' := by
    refine ⟨a.1, fun x hx j ns hj hn => ?_⟩
    rcases a.2 x hx with e | ⟨y, hy, e1, e2, e3, e4⟩ | ⟨n, ns', rfl, e⟩
    · cases e.symm.trans hn
    · rw [e2, e3]; exact fun z hz => le _ _ _ _ _ (h.2 y hy j ns (e1 ▸ hj) (e4 ▸ hn) z hz)
    · refine new _ _ ?_
      cases x; cases hj; cases hn
      simp only [joins, e]
  cases e : joins mv s' with
  | none => exact go C (fun _ _ _ _ _ h => h) fun _ _ t => by cases e.symm.trans t
  | some x => exact leaves_mono (fills_leave x.1 _ C) fun C' h' => go C' h'.1 fun _ _ t => by cases e.symm.trans t; exact h'.2

theorem fills_mean (ω : Table c.p lock) (ρ : Rid c.p) (G : Table c.p lock → ℝ≥0∞) (l : List (Place c)) (C : Cells c) :
    mean (lawOf (l.foldlM (fill ρ) C)) (fun C' => mean (tables c.p lock) fun β => G (tableOf (mix ω β) C')) =
      mean (tables c.p lock) fun β => G (tableOf (mix ω β) C) := by
  induction l generalizing C with
  | nil => simp only [List.foldlM_nil, lawOf, Env.law_pure, mean_pure]
  | cons x l ih =>
    simp only [List.foldlM_cons, lawOf, law_seq, mean_bind] at ih ⊢
    simp only [ih]
    unfold fill
    split_ifs with e
    · rw [Env.law_pure, mean_pure]
    · rw [Env.law_map, Env.law_sample, mean_map, mean_comm]
      conv_rhs => rw [← put_law ρ x, mean_bind]
      simp only [mean_map, put_eq ω _ C ρ x _ (Option.not_isSome_iff_eq_none.1 e)]
theorem late_mean (ω : Table c.p lock) (F : α × Rec c → ℝ≥0∞) (p : Moves c α) {s U C} (h : Ready s C) :
    mean (lawOf (p.serve (late ω) ((s, U), C))) (fun r => F (r.1, r.2.1.1)) =
      mean (tables c.p lock) fun β => mean (lawOf (p.serve (whole (tableOf (mix ω β) C)) (s, U))) fun r => F (r.1, r.2.1) := by
  induction p generalizing s U C with
  | ret a =>
    have e {σ : Type} (g : (x : Move c.p lock) → σ → Pg (x.Reply × σ)) (z) : lawOf ((Prog.ret a).serve g z) = .pure (a, z) := Env.law_pure _ _
    simp only [e, mean_pure, mean_const]
  | draw l k ih =>
    have e {σ : Type} (g : (x : Move c.p lock) → σ → Pg (x.Reply × σ)) (z) : lawOf ((Prog.draw l k).serve g z) = l.bind fun b => lawOf ((k b).serve g z) :=
      Env.law_sample_seq ..
    simp only [e, mean_bind, ih _ h]
    exact mean_comm ..
  | ask mv k ih =>
    have e {σ : Type} (g : (x : Move c.p lock) → σ → Pg (x.Reply × σ)) (z) : lawOf ((Prog.ask mv k).serve g z) =
        (lawOf (g mv z)).bind fun r => lawOf ((k r.1).serve g r.2) := law_seq ..
    simp only [e, mean_bind, ← whole_cells h]
    rw [mean_comm, late, lawOf, law_seq, mean_bind]
    refine mean_congr _ fun y hy => ?_
    have a : After s mv y.2.1 := leaves_support (P := fun y => After s mv y.2.1) (leaves_map _ (leaves_served (answer_after h.1 mv) _ _)) y hy
    rw [Env.law_map, mean_map, mean_congr _ fun C' hC => ih y.1 (leaves_support (ready_after h a) C' hC)]
    cases joins mv y.2.1 with
    | none => simp only [refill, Env.law_pure, mean_pure]
    | some x => exact fills_mean ω x.1 (fun ω' => mean (lawOf ((k y.1).serve (whole ω') y.2)) fun r => F (r.1, r.2.1)) _ C
/-- **From the start**, the two hosts give one mean of each function that reads key generation's part of the table alone. -/
theorem late_whole (F : Table c.p lock → α × Rec c → ℝ≥0∞) (hF : ∀ ω ω', KeySame ω ω' → F ω = F ω') (p : Moves c α) :
    mean (tables c.p lock) (fun ω => mean (lawOf (p.serve (late ω) ((.empty, fun _ => none), .none))) fun r => F ω (r.1, r.2.1.1)) =
      mean (tables c.p lock) fun ω => mean (lawOf (p.serve (whole ω) (.empty, fun _ => none))) fun r => F ω (r.1, r.2.1) := by
  conv_rhs => rw [← mix_law, mean_bind]
  refine mean_congr _ fun ω _ => ?_
  rw [late_mean ω (F ω) p ⟨fun _ h => (by cases h), fun _ h => by cases h⟩, mean_map]
  refine mean_congr _ fun β _ => ?_
  have := keySame_cells ω β .none .none
  rw [tableOf_none, tableOf_none] at this
  rw [tableOf_none, hF _ _ this]
end Refine.GyreHelpedBatch.Play.Hashed
