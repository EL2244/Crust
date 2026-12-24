import Block.Signer.Proof.Late.Base
import Common.Tools.Law
/-! # A caller that checks the late win itself, and then hands in a key -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late.Wrap
open Moulin Moulin.IdealSigner
open Common Classical Function
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg)
open scoped ENNReal

abbrev Held₀ := Option LateSeed × Option (PK × Vec 6 Fq)
/-- The seed of the key generation with the key, and the book. -/
abbrev Notes := Held₀ × Book
abbrev Boxed := Prog Call Call.Reply
def ask (x : Bytes) : Boxed Out := call (Call.oracle (.hash x))
def before (k : Option (PK × Vec 6 Fq)) : Call → Common.P (Option (Bytes × Bytes))
  | .commit _ _ msg .. => k.elim (pure none) fun k => (fun mu => some (msg, mu)) <$> digest call k.1 msg
  | _ => pure none
def keyOf (rho : Rho) (b : Bool × Bool) (t' : Vec 6 Fp) (A : Mat) : Option (PK × Vec 6 Fq) :=
  if Moulin.Kept b t' then some (.of (rho, A) (reduceQ t'), reduceQ t') else none
def after (w : Held₀) : (x : Call) → x.Reply → Prog Rho (fun _ => Mat) Held₀
  | .seed n, some sd => pure (if n = 0 then some sd else w.1, w.2)
  | .publish, some y => (fun A => (w.1, keyOf (w.1.getD 0).rho y.1 y.2 A)) <$> call (w.1.getD 0).rho
  | _, _ => pure w
def expand (rho : Rho) : Boxed Mat := call (Call.oracle (.expandA rho))
def wrapHost (x : Call) (w : Notes) : Boxed (x.Reply × Notes) := do
  let e ← (before w.1.2 x).via ask; let r ← call x; let k ← (after w.1 x r).via expand
  pure (r, k, w.2.note e x r)
def shown (w : Notes) : State := ⟨[], false, w.1.2, [], w.2.released, [], fun _ => []⟩
def guess (w : Notes) (b : Bool) : Output :=
  ⟨none, if b then (w.1.2.map fun k => Classical.epsilon (ValidKey k.1.A k.2)).toList else []⟩
def wrapLast (o : Output) (w : Notes) : Boxed Output := guess w <$> (wins call .mu o (shown w) : Common.P Bool).via ask
def wrap (A : Adversary) : Adversary := fun _ => (A ()).serve wrapHost ((none, none), .empty) >>= fun r => wrapLast r.1 r.2

/-! ## The wrapper over any host whose oracles are fixed -/
def seed0 (σ : State) : Option LateSeed := (σ.runs.lookup 0).bind (·.sd)
def held (σ : State) : Held₀ := (seed0 σ, σ.key)
/-- What a step does to the seed, the key and the log is what the wrapper notes. -/
def Moves (H : Bytes → Out) (E : Rho → Mat) (σ σ' : State) (x : Call) (r : x.Reply) : Prop :=
  held σ' = Hop.eval E (after (held σ) x r) ∧
    ∀ B : Book, B.note (Hop.eval H (before σ.key x)) x r = B.note σ'.log.head? x r
variable {τ β : Type} (h : (x : Call) → τ → PMF (x.Reply × τ)) (st : τ → State) (H : τ → Bytes → Out) (E : τ → Rho → Mat)
  (Inv : τ → Prop)
structure Fits : Prop where
  hash : ∀ x t, h (.oracle (.hash x)) t = .pure (H t x, t)
  expand : ∀ r t, h (.oracle (.expandA r)) t = .pure (E t r, t)
  moves : ∀ x t, Inv t → ∀ r ∈ (h x t).support, Inv r.2 ∧ Moves (H t) (E r.2) (st t) (st r.2) x r.1
theorem law_via {Z : Type} {V : Z → Type} {r : (z : Z) → Boxed (V z)} {G : (z : Z) → V z} {t : τ}
    (e : ∀ z, lawWith h (r z) t = .pure (G z, t)) (p : Prog Z V β) : lawWith h (p.via r) t = (fixed G p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (lawWith_seq ..).trans (by rw [e, PMF.pure_bind]; exact ih _)
/-- A host on a part of the state. -/
theorem val_abs {Q α σ σ' : Type} {R : Q → Type} {a : (x : Q) → σ → PMF (R x × σ)} {a' : (x : Q) → σ' → PMF (R x × σ')}
    {fin : α → σ → ℝ≥0∞} {fin' : α → σ' → ℝ≥0∞} (f : σ' → σ) (step : ∀ x s, a x (f s) = (a' x s).map fun r => (r.1, f r.2))
    (last : ∀ o s, fin o (f s) = fin' o s) (p : Prog Q R α) (s : σ') : val a fin p (f s) = val a' fin' p s := by
  induction p generalizing s with
  | ret o => rw [val_ret, val_ret, last]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => rw [val_ask, val_ask, step, Shared.Gauss.Core.avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem noDraw_before (k x) : NoDraw (before k x) := by
  cases x <;> try trivial
  cases k; exacts [trivial, fun _ _ => trivial]
theorem noDraw_after (w x r) : NoDraw (after w x r) := by
  cases x <;> (try trivial) <;> cases r <;> first | trivial | exact fun _ => trivial
theorem via_wins {Q : Type} {R : Q → Type} (r : Bytes → Prog Q R Out) (new o σ) :
    (wins call new o σ : Common.P Bool).via r = wins r new o σ := by
  unfold wins
  rcases σ.key with _ | k; · rfl
  rcases o.forgery with _ | f; · rfl
  simp only [Option.elim, via_bind, via_accepts', via_digest', via_call, via_pure]
variable {h st H E Inv} (F : Fits h st H E Inv)
include F
theorem law_call (x : Call) (t : τ) : lawWith h (call x) t = h x t := PMF.bind_pure _
theorem law_host (x : Call) (w : Notes) (t : τ) : lawWith h (wrapHost x w) t = (h x t).map fun r =>
    ((r.1, Hop.eval (E r.2) (after w.1 x r.1), w.2.note (Hop.eval (H t) (before w.1.2 x)) x r.1), r.2) := by
  have a (t) (z) : lawWith h (ask z) t = .pure (H t z, t) := (law_call F ..).trans (F.hash ..)
  have b (t) (z) : lawWith h (expand z) t = .pure (E t z, t) := (law_call F ..).trans (F.expand ..)
  simp only [wrapHost, lawWith_seq, law_via h (a _), law_via h (b _), Hop.fixed_eval _ (noDraw_before ..),
    Hop.fixed_eval _ (noDraw_after ..), PMF.pure_map, PMF.pure_bind, law_call F]
  rfl
theorem law_last (o : Output) (w : Notes) (t : τ) :
    lawWith h (wrapLast o w) t = .pure (guess w (decide (WinsAt (H t) .mu o (shown w))), t) := by
  have a (z) : lawWith h (ask z) t = .pure (H t z, t) := (law_call F ..).trans (F.hash ..)
  rw [wrapLast, map_eq_pure_bind, lawWith_seq, law_via h a, fixed_wins (H := H t) fun _ => rfl, PMF.pure_map, PMF.pure_bind]; rfl
/-- The host with the wrapper's notes, and the host with the book. -/
def noted (x : Call) (s : Notes × τ) : PMF (x.Reply × Notes × τ) :=
  (lawWith h (wrapHost x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
omit F in
theorem val_wrap (fin : Output → τ → ℝ≥0∞) (p : Boxed Output) (w : Notes) (t : τ) :
    val h fin (p.serve wrapHost w >>= fun r => wrapLast r.1 r.2) t =
      val (noted (h := h)) (fun o s => val h fin (wrapLast o s.1) s.2) p (w, t) := by
  induction p generalizing w t with
  | ret a => exact (val_ret (noted (h := h)) (fun o s => val h fin (wrapLast o s.1) s.2) a (w, t)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b w t)).trans (val_draw ..).symm)
  | ask x k ih =>
    rw [val_ask, noted, Shared.Gauss.Core.avg_map]
    refine (congrArg (val h fin · t) (Law.bind_assoc (wrapHost x w) _ _)).trans ?_
    refine (congrArg (avg · _) (lawWith_seq ..)).trans ((Shared.Gauss.Core.avg_bind' ..).trans ?_)
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
def withBook (x : Call) (s : τ × Book) : PMF (x.Reply × τ × Book) :=
  (h x s.1).map fun r => (r.1, r.2, s.2.note (st r.2).log.head? x r.1)
/-- The notes are the seed, the key and the book. -/
def Same (s : Notes × τ) (u : τ × Book) : Prop := s.2 = u.1 ∧ s.1 = (held (st u.1), u.2) ∧ Inv u.1
theorem noted_eq (x : Call) {s u} (e : Same (st := st) (Inv := Inv) s u) (G : x.Reply × Notes × τ → ℝ≥0∞) :
    avg (noted (h := h) x s) G = avg (h x u.1) fun r => G (r.1, (held (st r.2), u.2.note (st r.2).log.head? x r.1), r.2) := by
  obtain ⟨w, t⟩ := s
  obtain ⟨rfl, rfl, i⟩ := e
  rw [noted, law_host F, PMF.map_comp, Shared.Gauss.Core.avg_map]
  refine mean_congr _ fun r hr => ?_
  obtain ⟨-, a, b⟩ := F.moves x _ i r hr
  simp only [comp, ← a]
  exact congrArg (fun B => G (r.1, (_, B), r.2)) (b _)
theorem wrap_le {fin : Output → τ → ℝ≥0∞} {fin' : Output → τ × Book → ℝ≥0∞}
    (last : ∀ o t B (b : Bool), Inv t → (b ↔ WinsAt (H t) .mu o { st t with log := B.released }) →
      fin (guess (held (st t), B) b) t ≤ fin' o (t, B))
    (A : Adversary) (t : τ) (i : Inv t) (e : held (st t) = (none, none)) :
    val h fin (wrap A ()) t ≤ val (withBook (h := h) (st := st)) fin' (A ()) (t, .empty) := by
  rw [wrap, val_wrap]
  refine val_le_rel (Same (st := st) (Inv := Inv)) ?_ (fun x s u G G' r le => ?_) _ _ _ ⟨rfl, by rw [e], i⟩
  · rintro o ⟨w, t⟩ ⟨u, B⟩ ⟨(rfl : t = u), (rfl : w = (held (st t), B)), i⟩
    simp only [val, law_last F, avg_pure]; exact last o _ B _ i decide_eq_true_iff
  · rw [noted_eq F x r, withBook, Shared.Gauss.Core.avg_map]
    exact avg_le_avg fun y hy => le _ _ _ ⟨rfl, rfl, (F.moves x _ r.2.2 y hy).1⟩
theorem le_wrap {fin : Output → τ → ℝ≥0∞} {fin' : Output → τ × Book → ℝ≥0∞}
    (last : ∀ o t B (b : Bool), Inv t → (b ↔ WinsAt (H t) .mu o { st t with log := B.released }) →
      fin' o (t, B) ≤ fin (guess (held (st t), B) b) t)
    (A : Adversary) (t : τ) (i : Inv t) (e : held (st t) = (none, none)) :
    val (withBook (h := h) (st := st)) fin' (A ()) (t, .empty) ≤ val h fin (wrap A ()) t := by
  rw [wrap, val_wrap]
  refine val_le_rel (fun u s => Same (st := st) (Inv := Inv) s u) ?_ (fun x u s G G' r le => ?_) _ _ _ ⟨rfl, by rw [e], i⟩
  · rintro o ⟨u, B⟩ ⟨w, t⟩ ⟨(rfl : t = u), (rfl : w = (held (st t), B)), i⟩
    simp only [val, law_last F, avg_pure]; exact last o _ B _ i decide_eq_true_iff
  · rw [noted_eq F x r, withBook, Shared.Gauss.Core.avg_map]
    exact avg_le_avg fun y hy => le _ _ _ ⟨rfl, rfl, (F.moves x _ r.2.2 y hy).1⟩
end BlockSigner.Late.Wrap
