import Graupel.Proof.Resharing.OutOwes
open Common.Hop Graupel.Proof.Text
/-! # Graupel across resharing: coins are fresh draws unless a string repeats -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open Graupel.Out (leaves_fixed leaves_mono play_le avg_serve serve_onto)
open scoped ENNReal
open Graupel.Out (Slot slot shift note freshen read_once)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z Z' α β σ τ : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## The invariant -/
variable {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment}
def started (w : Log (scheme F)) : ℕ := blocks w + requests w
/-- No slot is owed twice or owed after it was read, and all strings lie in W. -/
structure Spent (W : Finset Seed) (g : Players F) (l : List Slot) : Prop where
  single : ∀ (π π' : Seat L × Place) t, owed (g.core π.1) π.2 t → owed (g.core π'.1) π'.2 t → π = π'
  unread : ∀ (π : Seat L × Place) t, owed (g.core π.1) π.2 t → t ∉ l
  nodup : l.Nodup
  strings : ∀ t, (t ∈ l ∨ ∃ π : Seat L × Place, owed (g.core π.1) π.2 t) → t.1 ∈ W
  few : W.card ≤ started g.log
theorem Spent.after {W W' : Finset Seed} {g : Players F} {l l' : List Slot} {i r x y tr} {New S : Set Slot} (good : Spent W g l)
    (new : ∀ t ∈ New, t.1 ∉ W ∧ t.1 ∈ W') (sh : Shifted (g.core i) New S y.2) (nd : l'.Nodup) (log : ∀ t ∈ l', t ∈ l ∨ t ∈ S)
    (ws : W ⊆ W') (few : W'.card ≤ started (Out.after F g i r x y tr).log) : Spent W' (Out.after F g i r x y tr) l' := by
  obtain ⟨D, src, out, inside, one⟩ := sh
  have at_i : (Out.after F g i r x y tr).core i = y.2 := update_self ..
  have lift {t} : (t ∈ New ∨ ∃ π, D π ∧ owed (g.core i) π t) →
      t ∈ New ∨ ∃ π : Seat L × Place, (π.1 = i ∧ D π.2) ∧ owed (g.core π.1) π.2 t := Or.imp id fun ⟨π, d, h⟩ => ⟨(i, π), ⟨rfl, d⟩, h⟩
  have key := shift (D := fun π : Seat L × Place => π.1 = i ∧ D π.2)
    (O' := fun π => owed ((Out.after F g i r x y tr).core π.1) π.2) (l' := l') good.single good.unread
    (fun t m => ⟨fun h => (new t m).1 (good.strings t (.inl h)), fun π h => (new t m).1 (good.strings t (.inr ⟨π, h⟩))⟩)
    (fun t m => lift (src t m)) (fun ⟨j, π⟩ d => ?_) (fun ⟨j, π⟩ ⟨e, d⟩ t h => ?_) (fun ⟨j, π⟩ ⟨j', π'⟩ ⟨e, d⟩ ⟨e', d'⟩ t h h' => ?_) log
  · refine ⟨key.1, key.2.1, nd, fun t m => ?_, few⟩
    rcases key.2.2 t m with n | ml | ⟨π, h⟩
    exacts [(new t n).2, ws (good.strings t (.inl ml)), ws (good.strings t (.inr ⟨π, h⟩))]
  · by_cases e : j = i
    · subst e; dsimp only; rw [at_i]; exact out π fun h => d ⟨rfl, h⟩
    · exact congrArg (owed · π) (update_of_ne e ..)
  · cases e; dsimp only at h; rw [at_i] at h
    exact ⟨(inside π d t h).1, lift (inside π d t h).2⟩
  · cases e; cases e'; dsimp only at h h'; rw [at_i] at h h'
    rw [one π π' d d' t h h']
theorem spent_step (G : (z : Z) → V z) {ora} {box : Box L kem.CT V (τ × List Slot)}
    (hb : ∀ s x t, ∀ y ∈ (fixed G (box (s, x) t)).support, Notes x t y.2) (w : Players F × τ × List Slot) (i r x)
    (good : ∃ W, Spent W w.1 w.2.2) (ok : Allowed F w.1.log i r x) :
    Rare (fixed G (stepping F ora box w i r x)) (fun y => ∃ W, Spent W (next F w i r x y).1 (next F w i r x y).2.2)
      (fun y => started (next F w i r x y).1.log) (started w.1.log) (2 ^ 64 + 2 ^ 32) (2 ^ 384)⁻¹ := by
  obtain ⟨W, good⟩ := good
  have grows (y) : started w.1.log ≤ started (next F w i r x y).1.log := Nat.add_le_add (blocks_le ..) (requests_le ..)
  have all {W' New p} (h : Shifting τ F (w.1.core i) New p) (new : ∀ t ∈ New, t.1 ∉ W ∧ t.1 ∈ W') (ws : W ⊆ W')
      (few : ∀ y, W'.card ≤ started (next F w i r x y).1.log) : ∀ y ∈ (fixed G (p.serve (served F ora box i) (w.1.trace, w.2))).support,
      ∃ W, Spent W (next F w i r x y).1 (next F w i r x y).2.2 := fun y m => by
    obtain ⟨S, a, b, d⟩ := (h (w.1.trace, w.2) good.nodup fun t m => m.elim (fun n h => (new t n).1 (good.strings t (.inl h)))
      fun ⟨π, h⟩ => good.unread (i, π) t h).support G (hb i) y m
    exact ⟨W', good.after new a b d ws (few y)⟩
  rcases step_shifts (τ := τ) (F := F) (w.1.core i) r x with h | ⟨kind, rest, e, h⟩
  · exact .inl fun y m => ⟨all h nofun subset_rfl (fun y => good.few.trans (grows y)) y m, grows y⟩
  have more (y) : started w.1.log < started (next F w i r x y).1.log := by
    rcases kind with ⟨t, rfl⟩ | ⟨g, new, aux, rfl⟩
    · exact Nat.add_lt_add_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (requests_le ..)
    · exact Nat.add_lt_add_of_le_of_lt (blocks_le ..) (requests_start ..).ge
  refine .inr ⟨fun y _ => ⟨more y, Nat.add_le_add ((blocks_add ..).trans_le ok.2.1.1) ((requests_add ..).trans_le ok.2.1.2.2)⟩, ?_⟩
  unfold stepping
  rw [e]
  refine (Hyb.avg_bind' ..).trans_le ((misses W (fun _ => Hyb.avg_le_one _ fun _ => fails_le _) fun σ new => ?_).trans ?_)
  · refine fails_none (all (W' := insert σ W) (h σ) (fun t m => ?_) (Finset.subset_insert ..) fun y =>
      (Finset.card_insert_le ..).trans (Nat.succ_le_of_lt (good.few.trans_lt (more y))))
    rw [show t.1 = σ from m]; exact ⟨new, Finset.mem_insert_self ..⟩
  · rw [card_bytes]; exact mul_le_mul_left (Nat.cast_le.2 good.few) _

/-! ## A log of the cells that the box reads -/
variable (F C moment)
theorem stage_serve (H : (z : Z) → σ → Prog Z V (V z × σ)) {ora : (z : Oracles) → Prog Z V z.Ans} (box : Box L kem.CT V τ) (first)
    (kept : ∀ z s, (ora z).serve H s = (·, s) <$> ora z) (s : σ) (A : Adversary F) :
    (stage F C ora box first A).serve H s = (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> stage F C ora
      (Law.nest box H) ((fun y => (y.1.1, y.1.2, y.2)) <$> first.serve H s) A := by
  have code (i) (x : Ask E L kem.CT) (u : Trace E L × τ × σ) : (fun y => (y.1, (y.2.1, y.2.2.1), y.2.2.2)) <$>
      served F ora (Law.nest box H) i x u = Law.nest (served F ora box i) H x ((u.1, u.2.1), u.2.2) := by
    cases x <;> simp only [served, Law.nest, Proof.Text.serve_map, kept, map_twice]
    rfl
  have host (x : Move (scheme F)) (w : Players F × τ × σ) : (fun y => (y.1, (y.2.1, y.2.2.1), y.2.2.2)) <$>
      hosting F ora (Law.nest box H) x w = Law.nest (hosting F ora box) H x ((w.1, w.2.1), w.2.2) := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · simp only [hosting, Law.nest, Proof.Text.serve_map, kept, map_twice]
    · simp only [hosting, Law.nest]
      split_ifs; swap; rfl
      have := serve_onto (fun u : Trace E L × τ × σ => ((u.1, u.2.1), u.2.2)) (code i) ((w.1.core i).step n x) (w.1.trace, w.2)
      rw [Law.serve_serve] at this
      have := congrArg ((fun y => ((some (y.1.1, notes w.1.log.pub.1.pk y.1.1) : (Move.step i n x).Reply),
        (after F w.1 i n x y.1 y.2.1.1, y.2.1.2), y.2.2)) <$> ·) this
      simp only [map_twice] at this
      simp only [stepping, Proof.Text.serve_map, map_twice]
      exact this
    · rfl
    · exact x.elim
  simp only [stage, opening, serve_then, then_assoc, map_then, then_map]
  refine congrArg _ (funext fun k => ?_)
  rw [Proof.Text.serve_via, serve_kept (r := fun z => ora (.inl z)) fun z => kept .., map_then]
  refine congrArg _ (funext fun d => ?_)
  have := serve_onto (fun w : Players F × τ × σ => ((w.1, w.2.1), w.2.2)) host (A (begun F C k.1.1 d).1)
    ((begun F C k.1.1 d).2, k.1.2, k.2)
  rw [Law.serve_serve] at this
  have := congrArg ((fun y => ((y.1, y.2.1), y.2.2)) <$> ·) this
  simp only [map_twice] at this
  exact (id_map _).symm.trans this.symm
theorem fst_note {κ : Type} (key : Z → Option κ) (p : Prog Z V α) (l) : Prod.fst <$> p.serve (note key) l = p := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b l)
  | ask z k ih => exact congrArg _ (funext fun y => ih y _)
theorem note_none {κ : Type} (key : Z → Option κ) {p : Prog Z V α} (h : Law.Calls (fun z => (key z).isSome) p 0) (G l) :
    ∀ y ∈ (fixed G (p.serve (note key) l)).support, y.2 = l := by
  induction p with
  | ret a => intro y m; rw [(PMF.mem_support_pure_iff ..).1 m]
  | draw q k ih => intro y m; obtain ⟨b, n, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b n) y m
  | ask z k ih =>
    have e : key z = none := by cases e : key z; rfl; have := h.1; simp [e] at this
    intro y m
    refine ih (G z) ((Nat.zero_sub _) ▸ h.2 _) y ?_
    have : (key z).toList ++ l = l := by rw [e]; rfl
    exact this ▸ m

/-! ## The stores -/
attribute [local irreducible] rings
theorem closed_via (r : (z : Z) → Prog Z' V' (V z)) (p : Closed α) : (closed p : Prog Z V α).via r = closed p := by
  rw [closed, via_twice]; exact congrArg p.via (funext fun e => e.elim)
theorem via_each (r : (z : Z) → Prog Z' V' (V z)) {n : ℕ} (f : Fin n → Prog Z V α) : (each n f).via r = each n fun i => (f i).via r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih, Hop.via_pure]
theorem vault_via (r : (z : Z) → Prog Z' V' (V z)) (level strict k use x v) : (vault F C level strict (means k use) x v).via r =
    vault F C level strict (means k fun n o x => (use n o x).via r) x v := by
  have ev (k : Hidden L kem.CT) (o x) : (k.elim (fun k => pure (F.prf k x)) (use · o x) : Prog Z V _).via r =
      k.elim (fun k => pure (F.prf k x)) fun n => (use n o x).via r := by cases k <;> rfl
  obtain ⟨s, x⟩ := x
  cases x <;> simp only [vault, means, Hop.via_map, via_ite, Hop.via_pure, via_sample, via_each, ev]
  case link r' me k tid got =>
    cases ((v.ring s).sent r' k).filter fun _ => s ∉ C
    · rfl
    · simp only [Option.elim, Hop.via_map, via_ite, Hop.via_pure, Hop.via_bind, ev]
  case keep =>
    refine congrArg _ (congrArg _ (funext fun j => ?_))
    split_ifs <;> try rfl
    split <;> simp only [Hop.via_map, Hop.via_pure, ev]
def inSlot : PrfIn CT → Option Slot | .base x => slot x | .draw _ f d _ => some (drawSlot f d) | _ => none
def cellSlot : Oracles ⊕ Spot L CT → Option Slot | .inl _ => none | .inr c => inSlot c.2
abbrev Cells (L : Line) (CT : Type) := Joint (Spot.Ans (L := L) (CT := CT))
def spot (c : Spot L CT) : Prog (Oracles ⊕ Spot L CT) (Cells L CT) c.Ans := call (Sum.inr c)
def route : (y : Empty ⊕ Z) → Prog (Oracles ⊕ Z) (Joint V) (Two Nothing V y) | .inl e => e.elim | .inr z => call (Sum.inr z)
theorem boxed_eq (p : Prog (Empty ⊕ Z) (Two Nothing V) α) : boxed p = p.via route := by
  rw [boxed, right_eq, raise, via_twice]
  exact congrArg p.via (funext fun | .inl e => e.elim | .inr _ => rfl)
theorem hidden_via (r : (z : Z) → Prog Z' V' (V z)) (stage) (read : (c : Spot L CT) → Prog Z V c.Ans) (n o x) :
    (hidden stage read n o x).via r = hidden stage (fun c => (read c).via r) n o x := via_ite ..
/-- The stores with hidden keys, on the cells of the flat game. -/
def keeping (stage : ℕ) : Box L kem.CT (Cells L kem.CT) (Lasting L kem) := fun x t =>
  (fun y => (y.1, t.1, y.2)) <$> vault F C 6 (1 ≤ stage) (means t.1 (hidden stage spot)) x t.2
def starting (level : ℕ) : Prog Z V (Issued L kem × Lasting L kem) :=
  (fun k => (issued C k, k, .start C level k.2)) <$> closed (rings L kem)
def Cells.law : (z : Oracles ⊕ Spot L CT) → PMF (Cells L CT z) := laws Oracles.dist fun c => c.2.dist
variable (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans Bool)
def judged (r : Forgery (types L kem.EK) × Players F × Lasting L kem) : Prog _ (Cells L kem.CT) Bool :=
  (sound · r.2.2.2) <$> (fin r.1 r.2.1).via cell
theorem named_chance (n : ℕ) (A : Adversary F) : Game.chance ((players F C fin).comp (named F C n sound)) A =
    (lazy Cells.law (stage F C cell (keeping F C n) (starting C 6) A >>= judged F fin) (fun _ => none) true).toReal := by
  have host : (fun x t => boxed ((named F C n sound).host x t)) = keeping F C n := funext fun x => funext fun t =>
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (congrArg
      (fun u => vault F C 6 (1 ≤ n) (means t.1 u) x t.2) (funext fun _ => funext fun _ => funext fun _ => hidden_via ..)))))
  have first : boxed ((named F C n sound).first ()) = starting C 6 :=
    (boxed_eq _).trans ((Hop.via_map ..).trans (congrArg _ (closed_via ..)))
  have last : ending F fin (named F C n sound) = judged F fin := funext fun r =>
    congrArg (((fin r.1 r.2.1).via cell) >>= ·) (funext fun a => (boxed_eq _).trans (Hop.via_pure ..))
  have law : laws Oracles.dist (named F C n sound).ν = Cells.law := rfl
  have same {p q : Prog (Oracles ⊕ Spot L kem.CT) (Cells L kem.CT) Bool} (h : p = q) :
      (lazy Cells.law p (fun _ => none) true).toReal = (lazy Cells.law q (fun _ => none) true).toReal := by rw [h]
  rw [chain_chance, staging, host, first, last, law]
  exact same rfl
theorem named_notes (G) (s x) (t : Lasting L kem × List Slot) :
    ∀ y ∈ (fixed G (Law.nest (keeping F C 1) (note cellSlot) (s, x) t)).support, Notes x t y.2 := by
  have ev (k : Hidden L kem.CT) (o) {x} (h : inSlot x = none) : Law.Calls (fun z => (cellSlot z).isSome)
      (k.elim (fun k => pure (F.prf k x)) (hidden 1 spot · o x) : Prog _ (Cells L kem.CT) _) 0 := by
    cases k; exacts [calls_pure _, calls_call _ (by simp [cellSlot, h])]
  have one {β : Type} (k : Hidden L kem.CT) (o x') (f : PrfIn.Ans x' → β) (e : inSlot x' = keySlot x) :
      Leaves (fun y => y.2 = t.2 ∨ ∃ k ∈ keySlot x, y.2 = k :: t.2) ((f <$> (k.elim (fun k => pure (F.prf k x'))
        (hidden 1 spot · o x') : Prog _ (Cells L kem.CT) _)).serve (note cellSlot) t.2) := by
    cases k; exact .inl rfl
    intro v
    show (inSlot x').toList ++ t.2 = _ ∨ ∃ k ∈ _, (inSlot x').toList ++ t.2 = _
    rw [e]; cases keySlot x; exacts [.inl rfl, .inr ⟨_, rfl, rfl⟩]
  intro y m
  unfold Law.nest keeping at m
  rw [Proof.Text.serve_map, map_twice, fixed_map] at m
  obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  cases x
  case sign | draw => exact leaves_fixed G (one _ _ _ _ (by rfl)) y my
  all_goals
    refine .inl (note_none cellSlot ?_ G _ y my)
    simp only [vault, means]
  case link r me k tid got =>
    cases ((t.1.2.ring s).sent r k).filter fun _ => s ∉ C
    · exact calls_pure _
    · refine Law.calls_map.2 (calls_ite (calls_pure _) (calls_ite ?_ ?_)) <;>
        refine calls_add (n := 0) (m := 0) (calls_pure _) fun _ => calls_add (n := 0) (m := 0) (ev _ _ (by rfl)) fun _ => ?_ <;>
        exact calls_add (n := 0) (m := 0) (ev _ _ (by rfl)) fun _ => calls_pure _
  case keep =>
    refine Law.calls_map.2 (calls_each (n := 0) fun j => calls_ite (calls_ite (calls_pure _)
      (Law.calls_map.2 (ev _ _ rfl))) ?_)
    split; exacts [calls_pure _, Law.calls_map.2 (ev _ _ rfl)]
  case send => exact Law.calls_map.2 (calls_ite (Law.calls_map.2 (calls_sample _)) (Law.calls_map.2 (ev _ _ rfl)))
  case test => exact calls_ite (calls_pure _) (Law.calls_map.2 (ev _ _ rfl))
  all_goals exact Law.calls_map.2 (ev _ _ rfl)

/-! ## The hop -/
theorem freshen_run (A : Adversary F) :
    (stage F C cell (keeping F C 1) (starting C 6) A >>= judged F fin).via (freshen Cells.law cellSlot) =
      stage F C cell (keeping F C 2) (starting C 6) A >>= judged F fin := by
  have e₁ : (fun z => (cell z).via (freshen (Cells.law (L := L) (CT := kem.CT)) cellSlot)) = cell := funext fun z => via_call ..
  have e₂ : (fun n o x => (hidden 1 spot n o x).via (freshen (Cells.law (L := L) (CT := kem.CT)) cellSlot)) = hidden 2 spot := by
    funext n o x
    refine (via_call ..).trans ?_
    rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  have e₃ : (fun x t => (keeping F C 1 x t).via (freshen Cells.law cellSlot)) = keeping F C 2 := funext fun x => funext fun t =>
    (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (by rw [e₂]; rfl)))
  have e₄ : (starting C 6 : Prog _ (Cells L kem.CT) _).via (freshen Cells.law cellSlot) = starting (kem := kem) C 6 :=
    (Hop.via_map ..).trans (congrArg _ (closed_via ..))
  rw [Hop.via_bind, stage_via, e₁, e₃, e₄]
  exact congrArg _ (funext fun r => by rw [judged, Hop.via_map, via_twice, e₁])
theorem coins_of (A : Adversary F) : Game.chance ((players F C fin).comp (named F C 1 sound)) A ≤
    Game.chance ((players F C fin).comp (named F C 2 sound)) A + 1 / 2 ^ 255 := by
  rw [named_chance, named_chance, ← freshen_run]
  have kept (z : Oracles) (l) : (cell z : Prog _ (Cells L kem.CT) _).serve (note cellSlot) l = (·, l) <$> cell z := rfl
  have noted := stage_serve F C (note cellSlot) (keeping F C 1) (starting C 6) kept [] A
  have last (r l) : (judged F fin r).serve (note cellSlot) l = (·, l) <$> judged F fin r := by
    rw [judged, Proof.Text.serve_map, Proof.Text.serve_via, serve_kept (r := cell) fun z => kept z l, map_twice, map_twice]
  have once := read_once Cells.law cellSlot (stage F C cell (keeping F C 1) (starting C 6) A >>= judged F fin) []
    (fun _ => none) (fun _ => none) (fun _ _ => rfl) fun _ _ _ _ => rfl
  have once := ENNReal.toReal_mono (PMF.apply_ne_top _ true) once
  refine le_trans ?_ (add_le_add once le_rfl)
  conv_lhs => rw [← fst_note cellSlot (stage F C cell (keeping F C 1) (starting C 6) A) []]
  rw [serve_then, noted, map_twice, map_then, map_then, then_map]
  simp only [last, map_twice]
  refine split_rare (n := 255) Cells.law _ _ _ (fun r : _ × Players F × Lasting L kem × List Slot => ∃ W, Spent W r.2.1 r.2.2.2)
    (fun G r ⟨_, h⟩ => le_of_eq ?_) fun G => ?_
  · simp only [h.nodup, decide_true, Bool.and_true, id_map']
  · refine (stage_rare F C _ _ _ G (fun w : Players F × Lasting L kem × List Slot => ∃ W, Spent W w.1 w.2.2)
      started (2 ^ 64 + 2 ^ 32) (2 ^ 384)⁻¹ (fun k m d => ?_)
      (spent_step G (named_notes F C G)) A).trans ((left_zero (m := 2 ^ 129) (by norm_num)).trans_eq (pow_ratio (n := 255) rfl))
    have none (π : Seat L × Place) (t) : ¬ owed ((begun F C k.1 d).2.core π.1) π.2 t := by
      obtain ⟨i, a | a | a⟩ := π
      · rintro ⟨s, e, h⟩; simp only [begun, cores] at e; split_ifs at e <;> cases e; exact h
      · rintro ⟨s, e, h⟩; simp only [begun, cores] at e; split_ifs at e <;> cases e; exact h
      · exact id
    rw [fixed_map] at m
    obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have e : y.2 = [] := note_none cellSlot (Law.calls_mono (n := 0) ?_ le_rfl) G _ y my
    · exact ⟨∅, fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, e ▸ List.nodup_nil,
        fun t m => m.elim (fun m => by simp [e] at m) fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩
    · exact Law.calls_map.2 (calls_via (k := 0) (calls_none _) fun e => e.elim)
theorem coins (P) (A : Adversary F) : (staged F C moment 1 P).chance A ≤ (staged F C moment 2 P).chance A + 1 / 2 ^ 255 :=
  coins_of F C _ A
end Graupel.Reshare.Out
namespace Graupel.Reshare
theorem fresh : Fresh := fun _ _ _ F C moment A _ => ⟨Out.coins F C moment _ A, Out.novel A⟩
end Graupel.Reshare
