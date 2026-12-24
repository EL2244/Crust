import Graupel.Keygen.Joins.Proof.Flat.Steps
import Graupel.Keygen.Joins.Proof.Staged.Over
import Graupel.Flat.Tamper.Seeds.Proof.Game
/-! # The flat form after key generation: each move keeps the two games tied -/
noncomputable section
namespace Graupel.Flat.Tamper.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Graupel.Tamper (mm mb bm Short)
open Graupel.Keygen.Links.Trim (leaves_via)
open Graupel.Flat.Witness (Conf ownStep answerWith carry_allows)
open Seeds (Blind turned fixed_turn plain_step answer_oracle)
open Turns.Keys (Stage)
open scoped ENNReal
attribute [local irreducible] Short

/-! ## Two hosts under fixed answers -/
section
variable {Q Z Z' σ σ' α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (g' : (z : Z') → V' z)
theorem bind_le {μ : PMF α} {f f' : α → PMF Prop} (h : ∀ a ∈ μ.support, f a True ≤ f' a True) : μ.bind f True ≤ μ.bind f' True := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases m : a ∈ μ.support
  exacts [mul_le_mul_right (h a m) _, by rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]]
theorem le_bind {μ : PMF α} {p : PMF Prop} {f : α → PMF Prop} (h : ∀ a, p True ≤ f a True) : p True ≤ μ.bind f True :=
  (congrArg (· True) (PMF.bind_const μ p)).ge.trans (bind_le fun a _ => h a)
theorem fixed_leaves {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun a m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) a m
  | ask z k ih => exact ih _ (h _)
theorem fixed_renamed (e : Z' → Z) (m : (z : Z') → V (e z) → V' z) (p : Prog Z' V' α) :
    fixed g (p.via fun z => m z <$> call (e z)) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
/-- Both laws are images of one draw, with equal replies and tied states. -/
def Twin {ρ : Type} (I : σ → σ' → Prop) (p : PMF (ρ × σ)) (p' : PMF (ρ × σ')) : Prop :=
  ∃ (γ : Type) (μ : PMF γ) (r : γ → ρ) (a : γ → σ) (b : γ → σ'), p = μ.map (fun c => (r c, a c)) ∧ p' = μ.map (fun c => (r c, b c)) ∧
    ∀ c ∈ μ.support, I (a c) (b c)
theorem Twin.pure {ρ : Type} {I : σ → σ' → Prop} {p p'} (r : ρ) {s s'} (e : p = .pure (r, s)) (e' : p' = .pure (r, s')) (h : I s s') :
    Twin I p p' := ⟨Unit, .pure (), fun _ => r, fun _ => s, fun _ => s', e.trans (PMF.pure_map (fun _ => (r, s)) ()).symm,
      e'.trans (PMF.pure_map (fun _ => (r, s')) ()).symm, fun _ _ => h⟩
theorem Twin.of {ρ : Type} {I : σ → σ' → Prop} {p q : PMF (ρ × σ)} {p' q' : PMF (ρ × σ')} (e : p = q) (e' : p' = q') (h : Twin I q q') :
    Twin I p p' := e ▸ e' ▸ h
theorem serve_le {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → σ' → Prog Z' V' (R x × σ')} {I : σ → σ' → Prop}
    (step : ∀ x s s', I s s' → Twin I (fixed g (h x s)) (fixed g' (h' x s'))) {φ : α × σ → Prog Z V Prop} {φ' : α × σ' → Prog Z' V' Prop}
    (last : ∀ a s s', I s s' → fixed g (φ (a, s)) True ≤ fixed g' (φ' (a, s')) True) (p : Prog Q R α) : ∀ s s', I s s' →
    fixed g (p.serve h s >>= φ) True ≤ fixed g' (p.serve h' s' >>= φ') True := by
  induction p using Prog.induction_do with
  | hp a => exact last a
  | hs γ l k ih =>
    intro s s' i
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact bind_le fun b _ => ih b s s' i
  | hc x k ih =>
    intro s s' i
    obtain ⟨γ, μ, r, a, b, e, e', u⟩ := step x s s' i
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    rw [Hop.fixed_bind, Hop.fixed_bind, e, e', PMF.bind_map, PMF.bind_map]
    exact bind_le fun c m => ih _ _ _ (u c m)
end

/-! ## The tables of the oracles -/
abbrev Wide := (z : Graupel.Oracle ⊕ Oracle) → Two Graupel.Oracle.Ans Oracle.Ans z
variable (g : Wide) (s u : Key)
/-- The answers that the flat form reads. -/
def flatOf : (z : Oracle) → z.Ans
  | .inl (.inr (.expandA ρ)) => g (.inl (.expandA ρ)) | .inl (.inr (.halvesSk y)) => g (.inl (.halvesSk y))
  | .inl (.inr (.halvesOk y)) => g (.inl (.halvesOk y)) | z => g (.inr z)
theorem fixed_route {α : Type} (p : Prog Oracle Oracle.Ans α) : fixed g (p.via route) = fixed (flatOf g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rcases z with (z | _ | _ | _ | _ | _) | z <;> exact ih _
theorem turned_twice (f : (z : Oracle) → z.Ans) (z) : turned s u (turned s u f) z = f z := by
  rcases z with (z | _ | _ | _ | _ | _) | z
  any_goals rfl
  exacts [congrArg (fun y => f (.inl (.inr (.halvesSk y)))) (Equiv.swap_apply_self ..),
    congrArg (fun y => f (.inl (.inr (.halvesOk y)))) (Equiv.swap_apply_self ..),
    congrArg (fun y => f (.inl (.inr (.zMatrix y)))) (Equiv.swap_apply_self ..)]
/-- The point of each oracle of the reduction's game among the oracles of the first game. -/
def placed : Oracle ⊕ Graupel.Oracle → Graupel.Oracle ⊕ Oracle
  | .inl (.inl (.inr (.expandA ρ))) => .inl (.expandA ρ)
  | .inl (.inl (.inr (.halvesSk y))) => .inl (.halvesSk (Equiv.swap s u y))
  | .inl (.inl (.inr (.halvesOk y))) => .inl (.halvesOk (Equiv.swap s u y))
  | .inl (.inl (.inr (.zMatrix y))) => .inr (.inl (.inr (.zMatrix (Equiv.swap s u y))))
  | .inl z => .inr z
  | .inr (.expandA ρ) => .inr (.inl (.inr (.expandA ρ)))
  | .inr (.halvesSk y) => .inr (.inl (.inr (.halvesSk y)))
  | .inr (.halvesOk y) => .inr (.inl (.inr (.halvesOk y)))
  | .inr z => .inl z
def back (z : Oracle ⊕ Graupel.Oracle) : Two Graupel.Oracle.Ans Oracle.Ans (placed s u z) → Two Oracle.Ans Graupel.Oracle.Ans z := by
  rcases z with ((z | _ | _ | _ | _ | _) | z) | z
  case inr => cases z <;> exact id
  all_goals exact id
def unplaced : Graupel.Oracle ⊕ Oracle → Oracle ⊕ Graupel.Oracle
  | .inl (.expandA ρ) => .inl (.inl (.inr (.expandA ρ)))
  | .inl (.halvesSk y) => .inl (.inl (.inr (.halvesSk (Equiv.swap s u y))))
  | .inl (.halvesOk y) => .inl (.inl (.inr (.halvesOk (Equiv.swap s u y))))
  | .inl z => .inr z
  | .inr (.inl (.inr (.expandA ρ))) => .inr (.expandA ρ)
  | .inr (.inl (.inr (.halvesSk y))) => .inr (.halvesSk y)
  | .inr (.inl (.inr (.halvesOk y))) => .inr (.halvesOk y)
  | .inr (.inl (.inr (.zMatrix y))) => .inl (.inl (.inr (.zMatrix (Equiv.swap s u y))))
  | .inr z => .inl z
theorem placed_inj : Injective (placed s u) := LeftInverse.injective (g := unplaced s u) (by
  rintro (((z | _ | _ | _ | _ | _) | z) | z)
  case inr => cases z <;> rfl
  all_goals simp only [placed, unplaced, Equiv.swap_apply_self])
theorem placed_law (z) : (laws Graupel.Oracle.dist Oracle.dist (placed s u z)).map (back s u z) = laws Oracle.dist Graupel.Oracle.dist z := by
  rcases z with ((z | _ | _ | _ | _ | _) | z) | z
  case inr => cases z <;> exact PMF.map_id _
  all_goals exact PMF.map_id _
def wideOf (z : Oracle ⊕ Graupel.Oracle) : Two Oracle.Ans Graupel.Oracle.Ans z := back s u z (g (placed s u z))
theorem fixed_left {α : Type} (p : Prog Oracle Oracle.Ans α) :
    fixed (wideOf g s u) (p.via fun z => call (Sum.inl z)) = fixed (turned s u (flatOf g)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rcases z with (z | _ | _ | _ | _ | _) | z <;> exact ih _

/-! ## The two games -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {D : Type}
abbrev Now := Bool × Bool × Conf (rehashed F) T N
/-- The game of the reduction, with the private oracles passed on. -/
def lower : (x : Keygen.Call ideal (rehashed F) T N ⊕ Graupel.Oracle) → Now F T N → Prog (Oracle ⊕ Graupel.Oracle) (Two Oracle.Ans Graupel.Oracle.Ans)
    (Two (Keygen.Reply ideal (rehashed F) T N) Graupel.Oracle.Ans x × Now F T N)
  | .inl x, v => (Keygen.answer ideal (rehashed F) T N C x v).via fun z => call (Sum.inl z)
  | .inr z, v => (·, v) <$> call (Sum.inr z)
abbrev beside : Routing _ (Two Graupel.Oracle.Ans Oracle.Ans) := .beside Oracle.dist
variable (K : Party × Party → Key)
def leftHost (x : Ideal.Call (later F T N C D)) (v : Ideal.Stage D × (signing F T N C D).S) :=
  (unover (signing F T N C D) beside x).serve (Ideal.answer T N C (signing F T N C D) beside.up K) v
def rightHost (x : Ideal.Call (later F T N C D)) (v : (Stage × Finset Party) × Now F T N) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (relay F T N C s u x v.1).serve (lower F T N C) v.2
def reseeded (κ : Keys) : Keys := { κ with table := IdealKeygen.seeded s κ.table }
variable {F T N}
/-- The state with the two matrices of t. -/
def filled (t : Table) (v : State E) : State E := { v with secrets.table := { v.secrets.table with wMatrix := t.wMatrix, zMatrix := t.zMatrix } }
/-- The reduction's game before the change. -/
structure Early (κ : Keys) (c : Conf (rehashed F) T N) : Prop where
  shared : c.shared = κ
  log : c.log.events = C.toList.map (Event.corrupt (S := scheme (rehashed F) T N))
  pub : c.log.pub.toTable = κ.table
  mask : c.log.pub.zMatrix = flatOf g (.inl (.inr (.zMatrix s)))
  seed : spread κ.table.ρ κ.table.seed = s
  state : ∀ i, ∃ t h x, c.state i = (⟨⟨i, T, N, t, h, x, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩ : State E)
variable (T N) in
def held (κ : Keys) (d : Naming D) (t : Table) (i : Party) : Secrets :=
  ⟨i, T, N, t, d.handle, d.share C κ i, fun j => if j ∈ C then d.keys (min i j, max i j) else K (min i j, max i j)⟩
/-- Both games after the change, when the parties of S have stored. -/
structure Late (κ : Keys) (d : Naming D) (S : Finset Party) (w : (signing F T N C D).S) (c : Conf (rehashed F) T N) : Prop where
  shared : c.shared = d.change.moved κ
  table : c.log.pub.toTable = d.change.table κ.table
  mask : c.log.pub.zMatrix = flatOf g (.inl (.inr (.zMatrix s)))
  sums : c.log.pub.wMatrix = flatOf g (.inl (.inr (.wMatrix (F.name (IdealKeygen.seeded s c.log.pub.toTable).toPublished))))
  parties : w.1.1 = S
  whole : ¬ w.1.2
  log : w.2.log = relog F w.2.log.pub c.log
  pub : S.Nonempty → w.2.log.pub.toTable = IdealKeygen.seeded s c.log.pub.toTable
  inner : ∀ i ∈ S, i ∈ Keygen.Whole.honest N C ∧ Inside N (held T N C K κ d c.log.pub i) (c.state i) ∧ filled c.log.pub (w.2.state i) = lift N s (c.state i)
  outer : ∀ i ∈ Keygen.Whole.honest N C, i ∉ S → c.state i = (⟨held T N C K κ d c.log.pub i, fun _ => .idle, fun _ => none⟩ : State E)
inductive Tied : Ideal.Stage D × (signing F T N C D).S → (Stage × Finset Party) × Now F T N → Prop
  | choosing {κ c} : Early g s C K κ c → Tied (.choosing (reseeded s κ), (signing F T N C D).init) ((.choosing, ∅), false, false, c)
  | naming {κ c} : Early g s C K κ c → Tied (.naming (reseeded s κ), (signing F T N C D).init) ((.changing, ∅), true, false, c)
  | storing {κ d S w c} : Late g s C K κ d S w c → Tied (.storing (reseeded s κ) d S, w) ((.signing, S), true, true, c)
variable {g s C K}

/-! ## One move -/
theorem lower_tell (x) (v : Now F T N) : fixed (wideOf g s u) ((tell F T N x).serve (lower F T N C) v) =
    fixed (turned s u (flatOf g)) (Keygen.answer ideal (rehashed F) T N C x v) := (congrArg _ (serve_call ..)).trans (fixed_left ..)
theorem lower_ora (z) (v : Now F T N) : fixed (wideOf g s u) ((Seeds.turn s u (fun z => tell F T N (.inl (.inl (.oracle z)))) z).serve
    (lower F T N C) v) = .pure (flatOf g z, v) := by
  have one (z) : fixed (wideOf g s u) ((tell F T N (.inl (.inl (.oracle z)))).serve (lower F T N C) v) = .pure (turned s u (flatOf g) z, v) :=
    (lower_tell ..).trans (answer_oracle ..)
  rw [← turned_twice s u (flatOf g) z]
  rcases z with (z | _ | _ | _ | _ | _) | z <;> exact one _
theorem right_map {x : Ideal.Call (later F T N C D)} {k} {v : Now F T N} {β : Type} {p : Moves F T N β} (f : β → x.Ans × Stage × Finset Party)
    (e : relay F T N C s u x k = f <$> p) : fixed (wideOf g s u) (rightHost s u F T N C x (k, v)) =
      (fixed (wideOf g s u) (p.serve (lower F T N C) v)).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  rw [rightHost, e, serve_map, mm, Hop.fixed_map]
theorem right_pure {x : Ideal.Call (later F T N C D)} {k} {v v' : Now F T N} {β : Type} {p : Moves F T N β} (f : β → x.Ans × Stage × Finset Party) {b}
    (e : relay F T N C s u x k = f <$> p) (e' : fixed (wideOf g s u) (p.serve (lower F T N C) v) = .pure (b, v')) :
    fixed (wideOf g s u) (rightHost s u F T N C x (k, v)) = .pure ((f b).1, (f b).2, v') := by rw [right_map u f e, e', PMF.pure_map]
section
variable {G : Primitives E} (i : Party) (run : ℕ) (x : Command types ⊕ Input)
def Allowed (w : Log (scheme G T N)) : Prop := ¬ w.Corrupt i ∧ (model G T N).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
variable (G) in
def moved (v : State E) : Prog Oracle Oracle.Ans (Output × State E) :=
  (input v.secrets x).elim (pure (.refused, v)) fun x => (ownStep v run x).via (primitives G v.secrets.keys)
variable {i run x} (f : (z : Oracle) → z.Ans) (c : Conf G T N)
theorem step_no (h : ¬ Allowed i run x c.log) : fixed f ((model G T N).answer (.step i run x) c) = .pure (none, c) :=
  (Witness.answer_real ..).symm.trans (congrArg (fixed f) (if_neg h))
theorem step_yes (h : Allowed i run x c.log) {v : State E} (e : c.state i = v) : fixed f ((model G T N).answer (.step i run x) c) =
    (fixed f (moved G run x v)).map fun y => (some (y.1, notes y.1),
      ⟨c.log.add (.step i run x y.1 (notes y.1)), update c.state i y.2, c.shared⟩) := by
  subst e
  exact (Witness.answer_real ..).symm.trans ((congrArg (fixed f) (if_pos h)).trans (Hop.fixed_map ..))
variable {p : Secrets} {v : State E} (ins : Inside N p v) (lt : p.id.val < N) (size : p.N = N)
include ins lt size
theorem moved_recut (blind : Blind E) : moved F run x (lift N s v) = (fun y => (y.1, lift N s y.2)) <$> moved (rehashed F) run x v := by
  obtain rfl := ins.same
  unfold moved
  rw [show input (lift N s v).secrets x = input v.secrets x from rfl]
  cases input v.secrets x with
  | none => rfl
  | some y => exact moved_lift blind F s ins lt size run y
theorem moved_inside : Leaves (fun y => Inside N p y.2) (moved G run x v) := by
  unfold moved
  cases input v.secrets x with
  | none => exact ins
  | some y => exact leaves_via (step_near ins lt size run y).leaves _
omit ins lt size in
theorem moved_turn : (moved G run x v).via (Seeds.turn s u call) = moved G run x v := by
  unfold moved
  cases input v.secrets x with
  | none => rfl
  | some y =>
    refine (via_via ..).trans ((plain_step _ run y).via_eq ?_)
    rintro (((z | z) | z) | y | _) h
    exacts [rfl, h.elim, rfl, rfl, rfl]
end
theorem Late.step (blind : Blind E) {κ d S w c} (h : Late g s C K (D := D) (F := F) (T := T) (N := N) κ d S w c) {i} (m : i ∈ S) (run x) :
    Twin (ρ := Option (Output × List (Note types))) (Late g s C K κ d S) (fixed g ((signing F T N C D).answer (.inl (i, run, x)) w))
      (fixed (turned s u (flatOf g)) ((model (rehashed F) T N).answer (.step i run x) c)) := by
  obtain ⟨⟨S', b⟩, w⟩ := w
  obtain rfl : S' = S := h.parties
  obtain ⟨hi, ins, fill⟩ := h.inner i m
  have lt : i.val < N := (mem_filter.1 hi).2.1
  have load : fixed (flatOf g) (loaded F (w.state i)) = .pure (lift N s (c.state i)) := by
    have e : (State.secrets (w.state i)).table.toTable = IdealKeygen.seeded s c.log.pub.toTable :=
      (congrArg (fun v : State E => v.secrets.table.toTable) fill).trans (congrArg (fun p => (recut N s p).table.toTable) ins.same)
    have e' : (State.secrets (w.state i)).table.seed = s := congrArg (·.seed) e
    refine congrArg PMF.pure (Eq.trans ?_ fill)
    unfold filled
    rw [h.mask, h.sums, ← e, ← e']
  have left : fixed g ((signing F T N C D).answer (.inl (i, run, x)) ((S', b), w)) = (fixed (flatOf g) ((model F T N).answer (.step i run x)
      { w with state := update w.state i (lift N s (c.state i)) })).map fun r => (r.1, (S', b), r.2) := by
    refine (congrArg (fixed g) (if_pos m)).trans ((fixed_route ..).trans ((Hop.fixed_bind ..).trans ?_))
    rw [load, PMF.pure_bind]
    exact Hop.fixed_map ..
  have keep (y : State E) (e) (ins' : Inside N (held T N C K κ d c.log.pub i) y) : Late g s C K κ d S' ((S', b),
      ⟨w.log.add (Witness.carryEvent F e), update (update w.state i (lift N s (c.state i))) i (lift N s y), w.shared⟩)
      ⟨c.log.add e, update c.state i y, c.shared⟩ := by
    refine ⟨h.shared, h.table, h.mask, h.sums, rfl, h.whole, congrArg (Log.add · (Witness.carryEvent F e)) h.log, h.pub, fun j a => ?_, fun j a n => ?_⟩
    · rcases eq_or_ne j i with rfl | n
      · dsimp only
        erw [update_self, update_self]
        obtain ⟨p, _, _⟩ := y
        obtain rfl : p = _ := ins'.same
        exact ⟨hi, ins', rfl⟩
      · dsimp only
        erw [update_of_ne n, update_of_ne n, update_of_ne n]
        exact h.inner j a
    · exact (update_of_ne (fun e : j = i => n (e ▸ m)) ..).trans (h.outer j a n)
  have same : Allowed i run x w.log ↔ Allowed i run x c.log := by
    rw [show w.log = _ from h.log]
    exact and_congr relog_corrupt.not (and_congr (carry_allows (G := F) (w := c.log))
      (imp_congr_right fun _ => forall_congr' fun _ => relog_started.not))
  let w' : Conf F T N := { w with state := update w.state i (lift N s (c.state i)) }
  by_cases ok : Allowed i run x c.log
  swap
  · refine Twin.pure none (left.trans ((congrArg _ (step_no _ w' (mt same.1 ok))).trans (PMF.pure_map ..))) (step_no _ _ ok)
      ⟨h.shared, h.table, h.mask, h.sums, rfl, h.whole, h.log, h.pub, fun j a => ?_, h.outer⟩
    rcases eq_or_ne j i with rfl | n
    · refine ⟨hi, ins, (congrArg (filled _) (update_self j _ w.state)).trans ?_⟩
      generalize c.state j = y at ins
      obtain ⟨p, _, _⟩ := y
      obtain rfl : p = _ := ins.same
      rfl
    · obtain ⟨a, b, e⟩ := h.inner j a
      exact ⟨a, b, (congrArg (filled _) (update_of_ne n _ w.state)).trans e⟩
  refine ⟨_, fixed (flatOf g) (moved (rehashed F) run x (c.state i)), fun y => some (y.1, notes y.1), _, _, ?_, ?_,
    fun y a => keep y.2 (.step i run x y.1 (notes y.1)) (fixed_leaves _ (moved_inside ins lt rfl) y a)⟩
  · refine left.trans ((congrArg _ (step_yes _ w' (same.2 ok) (update_self i _ w.state))).trans ((PMF.map_comp ..).trans ?_))
    rw [moved_recut ins lt rfl blind, Hop.fixed_map]
    exact PMF.map_comp ..
  · refine (step_yes _ _ ok rfl).trans ?_
    exact congrArg _ ((fixed_turn ..).symm.trans (congrArg _ (moved_turn ..)))
theorem Early.late {κ c} (h : Early g s C K (F := F) (T := T) (N := N) κ c) (d : Naming D) :
    Late g s C K κ d ∅ (signing F T N C D).init (config (rehashed F) T N C d.change
      (turned s u (flatOf g) (.inl (.inr (place d.change (rehashed F).name c.log.pub)))) c) := by
  have t : d.change.table c.log.pub.toTable = d.change.table κ.table := congrArg _ h.pub
  refine ⟨congrArg d.change.moved h.shared, t, h.mask, ?_, rfl, id, ?_, nofun, nofun, fun i a _ => ?_⟩
  · refine congrArg (fun y => flatOf g (.inl (.inr (.wMatrix (F.hash (.table y)))))) ?_
    show { (d.change.table c.log.pub.toTable).toPublished with seed := spread c.log.pub.toTable.ρ c.log.pub.toTable.seed } = _
    rw [h.pub, h.seed, ← h.pub]
    rfl
  · refine congrArg (Log.mk _) ?_
    show _ = c.log.events.map _
    rw [h.log, List.map_map]
    rfl
  · obtain ⟨t, n, x, e⟩ := h.state i
    have no : i ∉ C := (mem_filter.1 a).2.2
    show Tamper.state (rehashed F) T N C d.change _ _ i (c.state i) = _
    rw [e, h.shared]
    simp only [Tamper.state, held, no, false_or]
    rfl
theorem Late.store {κ d S w c} (h : Late g s C K (D := D) (F := F) (T := T) (N := N) κ d S w c) {i} (a : i ∈ Keygen.Whole.honest N C) (n : i ∉ S) :
    Late g s C K κ d (insert i S) ((signing F T N C D).store (d.stored T N C (reseeded s κ) K i) w) c := by
  obtain ⟨⟨S', b⟩, w⟩ := w
  obtain rfl : S' = S := h.parties
  have t : d.change.table (reseeded s κ).table = IdealKeygen.seeded s c.log.pub.toTable := by rw [h.table]; rfl
  refine ⟨h.shared, h.table, h.mask, h.sums, rfl, fun e => e.elim h.whole fun e => e.2 (t.trans (h.pub e.1).symm),
    congrArg (Log.mk _) (congrArg Log.events h.log :), fun _ => t, fun j m => ?_,
    fun j m e => h.outer j m fun v => e (mem_insert_of_mem v)⟩
  rcases eq_or_ne j i with rfl | ne
  · refine ⟨a, h.outer j a n ▸ ⟨rfl, fun _ => trivial, fun _ _ => nofun⟩, ?_⟩
    refine (congrArg (filled _) (update_self j _ w.state)).trans ?_
    rw [h.outer j a n]
    exact congrArg (fun y => (⟨⟨j, T, N, ⟨y, _, _⟩, _, _, _⟩, _, _⟩ : State E)) t
  · obtain ⟨x, y, z⟩ := h.inner j ((mem_insert.1 m).resolve_left ne)
    exact ⟨x, y, (congrArg (filled _) (update_of_ne ne _ w.state)).trans z⟩
theorem tied_step (blind : Blind E) (x : Ideal.Call (later F T N C D)) (v v') (h : Tied g s C K v v') :
    Twin (Tied g s C K) (fixed g (leftHost F T N C K x v)) (fixed (wideOf g s u) (rightHost s u F T N C x v')) := by
  obtain ⟨σ, w⟩ := v; obtain ⟨k, v'⟩ := v'
  cases x with
  | oracle z =>
    refine Twin.pure (g (.inl z)) rfl ?_ h
    cases z
    case expandA y => exact right_pure u (·, k) rfl (lower_ora u (.inl (.inr (.expandA y))) _)
    case halvesSk y => exact right_pure u (·, k) rfl (lower_ora u (.inl (.inr (.halvesSk y))) _)
    case halvesOk y => exact right_pure u (·, k) rfl (lower_ora u (.inl (.inr (.halvesOk y))) _)
    all_goals rfl
  | later x =>
    rcases x with ⟨i, run, x⟩ | z
    swap
    · refine Twin.pure (flatOf g z) ?_ (right_pure u (·, k) rfl (lower_ora u z _)) h
      rcases z with (z | _ | _ | _ | _ | _) | z <;> rfl
    have left : fixed g (leftHost F T N C K (.later (.inl (i, run, x))) (σ, w)) =
        (fixed g ((signing F T N C D).answer (.inl (i, run, x)) w)).map fun r => (r.1, σ, r.2) :=
      (congrArg _ (serve_call ..)).trans (Hop.fixed_map ..)
    have no (a : i ∉ w.1.1) (b : i ∉ k.2) : Twin (Tied g s C K) (fixed g (leftHost F T N C K (.later (.inl (i, run, x))) (σ, w)))
        (fixed (wideOf g s u) (rightHost s u F T N C (.later (.inl (i, run, x))) (k, v'))) :=
      Twin.pure none (left.trans ((congrArg (fun p => (fixed g p).map _) (if_neg a)).trans (PMF.pure_map ..)))
        (right_pure u (x := .later (.inl (i, run, x))) (β := Option (Output × List (Note types))) (p := pure none) (·, k)
          (congrArg ((·, k) <$> ·) (if_neg b)) rfl) h
    cases h with
    | choosing | naming => exact no nofun nofun
    | @storing κ d S _ c h =>
      by_cases m : i ∈ S
      swap; · exact no (h.parties ▸ m) m
      obtain ⟨γ, μ, r, a, b, e, e', ok⟩ := h.step u blind m run x
      refine ⟨γ, μ, r, _, _, left.trans ((congrArg _ e).trans (PMF.map_comp ..)), ?_, fun y m => .storing (ok y m)⟩
      refine (right_map u (x := .later (.inl (i, run, x))) (p := tell F T N (.inl (.inl (.step i run x)))) (·, Stage.signing, S)
        (congrArg ((·, Stage.signing, S) <$> ·) (if_pos m))).trans ((congrArg _ ((lower_tell ..).trans ((Hop.fixed_map ..).trans
        (congrArg _ ((Hop.fixed_map ..).trans (congrArg _ e')))))).trans ?_)
      exact (congrArg _ ((congrArg _ (PMF.map_comp ..)).trans (PMF.map_comp ..))).trans (PMF.map_comp ..)
  | choose ch =>
    cases h with
    | @choosing κ c h =>
      refine ⟨_, ideal.draw ch κ, fun y => some y.1, fun y => (.naming (reseeded s (put κ y)), _), fun y => (_, true, false,
        ⟨{ c.log with pub := Keygen.fill y.1 c.log.pub }, c.state, put κ y⟩), ?_, ?_,
        fun y _ => .naming ⟨rfl, h.log, congrArg (IdealKeygen.fill y.1) h.pub, h.mask, h.seed, h.state⟩⟩
      · have law : ch.draw (reseeded s κ) = (ideal.draw ch κ).map fun y => reseeded s (put κ y) := by
          simp only [Drawing.draw, IdealKeygen.Choice.draw, bind, pure, PMF.map_bind, PMF.pure_map]
          rfl
        refine (congrArg _ (serve_call ..)).trans ((Hop.fixed_map ..).trans ?_)
        rw [Proof.Text.fixed_sample, law, PMF.map_comp]
        rfl
      · refine (right_map u _ rfl).trans ((congrArg _ ((lower_tell ..).trans (Hop.fixed_map ..))).trans ?_)
        rw [Proof.Text.fixed_sample, PMF.map_comp, ← h.shared]
        rfl
    | naming h => exact Twin.pure none rfl rfl (.naming h)
    | storing h => exact Twin.pure none rfl rfl (.storing h)
  | name d =>
    cases h with
    | choosing h => exact Twin.pure () rfl rfl (.choosing h)
    | naming h => exact Twin.pure () rfl rfl (.storing (h.late u d))
    | storing h => exact Twin.pure () rfl rfl (.storing h)
  | store i =>
    cases h with
    | choosing h => exact Twin.pure () rfl rfl (.choosing h)
    | naming h => exact Twin.pure () rfl rfl (.naming h)
    | @storing κ d S _ c h =>
      by_cases a : i ∈ Keygen.Whole.honest N C ∧ i ∉ S
      · exact Twin.pure () (congrArg (fun y => PMF.pure ((), y)) (if_pos a))
          (congrArg (fun y => PMF.pure ((), (Stage.signing, y), true, true, c)) (if_pos a.1)) (.storing (h.store a.1 a.2))
      · refine Twin.pure () (congrArg (fun y => PMF.pure ((), y)) (if_neg a))
          (congrArg (fun y => PMF.pure ((), (Stage.signing, y), true, true, c)) ?_) (.storing h)
        split_ifs with b
        exacts [insert_eq_of_mem (not_not.1 fun n => a ⟨b, n⟩), rfl]
theorem tied_last (a) (v v') (h : Tied (F := F) (T := T) (N := N) (D := D) g s C K v v') :
    fixed g ((v.1.Passes T N C ∧ ·) <$> (signing F T N C D).last a v.2) True ≤ fixed (wideOf g s u)
      (((fun won => v'.2.2.1 ∧ Short v'.2.2.2.shared ∧ won) <$> unpadded (rehashed F) T N a v'.2.2.2).via fun z => call (Sum.inl z)) True := by
  have none {p : PMF Prop} {x} : (p.map (False ∧ ·)) True ≤ x := by
    rw [PMF.map_apply]; simp
  cases h with
  | choosing | naming => exact (congrArg (fun p : PMF Prop => p True) (Hop.fixed_map ..)).trans_le none
  | @storing κ d S w c h =>
    by_cases ok : (Ideal.Stage.storing (reseeded s κ) d S).Passes T N C
    swap
    · rw [Hop.fixed_map, eq_false ok]; exact none
    have short : Short c.shared := by
      have := ok.2.1
      rw [h.shared]
      unfold Short at this ⊢
      exact this
    have pk : w.2.log.pub.pk = c.log.pub.pk := (congrArg Graupel.Table.pk (h.pub ok.1) :)
    have quiet : (unpadded (rehashed F) T N a c).via (Seeds.turn s u call) = unpadded (rehashed F) T N a c := by
      unfold unpadded Model.valid
      simp only [via_bind, via_pure]
      exact congrArg (· >>= _) (congrArg (· >>= _) (via_accepts' ..))
    rw [fixed_left, Hop.fixed_map, Hop.fixed_map, ← fixed_turn, quiet]
    refine le_of_eq (congrArg (fun p : PMF Prop => p True) ?_)
    refine (congrArg _ ((Hop.fixed_map ..).trans (congrArg _ (fixed_route ..)))).trans ((PMF.map_comp ..).trans ?_)
    rw [padded_relog a w.2 c h.log pk]
    exact congrArg (PMF.map · _) (funext fun won => propext ⟨fun e => ⟨rfl, short, e.2.resolve_left h.whole⟩, fun e => ⟨ok, .inr e.2.2⟩⟩)
end Graupel.Flat.Tamper.Joins
