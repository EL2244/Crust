import Moulin.IdealSigner.Proof.Strong.Base
import Moulin.IdealSigner.Proof.Released.Wrap
/-! # A caller that checks the strong win itself, and then hands in a key -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Wrap
open Common Classical Function
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg fixed_bind fixed_map fixed_pure)
open Released (picked fixed_pick)
open Released.Wrap (Held₀ Boxed ask before after expand held Moves Fits law_via law_call noDraw_before noDraw_after)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick

/-! ## The verdict and the entries at a fixed hash -/
def Won (H : Bytes → Out) (new : Fresh) (o : Output × Sig) (key : Option (PK × Vec 6 Fq)) (l : List Entry) : Prop := ∃ k ∈ key,
  (∃ f ∈ o.1.forgery, (okAt H k.1 f.1 f.2 ∧ weight f.2.h ≤ 55) ∧ (New new l ⟨f.1, muAt H k.1 f.1, f.2.ct⟩ ∨
    (okAt H k.1 f.1 o.2 ∧ weight o.2.h ≤ 55) ∧ o.2.ct = f.2.ct ∧ o.2 ≠ f.2)) ∨ ∃ x ∈ o.1.guesses, ValidKey k.1.A k.2 x
def readWith {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (k : Option (PK × Vec 6 Fq)) (e : Option (Bytes × Bytes)) :
    (x : Call) → x.Reply → Prog Q R (Option Entry)
  | .commit _ _ msg rest pub, some w => k.elim (pure none) fun k => Option.map (fun p => ⟨msg, (e.map Prod.snd).getD [], p.ct⟩) <$>
      pick hash k.1.A ((e.map Prod.snd).getD []) (rounded w rest pub)
  | _, _ => pure none
def seen (H : Bytes → Out) (k : Option (PK × Vec 6 Fq)) (e : Option (Bytes × Bytes)) : (x : Call) → x.Reply → Option Entry
  | .commit _ _ msg rest pub, some w => k.bind fun k => (picked H k.1.A (rounded w rest pub) fun j =>
      H (hashPoint k.1.A ((e.map Prod.snd).getD []) (rounded w rest pub) j)).map fun p => ⟨msg, (e.map Prod.snd).getD [], p.ct⟩
  | _, _ => none
section
variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {H : Bytes → Out} (e : ∀ x, fixed g (h x) = .pure (H x))
include e
theorem fixed_won (new o key l) : fixed g (wins h new o key l) = .pure (decide (Won H new o key l)) := by
  unfold wins Won
  rcases key with _ | ⟨pk, t⟩
  · simp [fixed_pure]; rfl
  · rcases o.1.forgery with _ | ⟨m, s⟩ <;>
      simp [accepts, fixed_bind, fixed_pure, fixed_map, fixed_verify e, fixed_digest e, fixed_ok, fixed_mu, PMF.pure_map] <;> rfl
theorem fixed_read (k d) (x : Call) (r : x.Reply) : fixed g (readWith h k d x r) = .pure (seen H k d x r) := by
  cases x <;> try rfl
  cases r; · rfl
  cases k; · rfl
  simp only [readWith, Option.elim, fixed_map, fixed_pick e, PMF.pure_map]; rfl
end
theorem readEntry_eq (x : Call) (r : x.Reply) (u : State × Table) : readEntry x r u = readWith u.2.read u.1.key u.1.log.head? x r := by
  cases x <;> try rfl
  cases r <;> rfl

/-! ## The wrapper -/
abbrev Notes := Held₀ × Book
def wrapHost (x : Call) (w : Notes) : Boxed (x.Reply × Notes) := do
  let e ← (before w.1.2 x).via ask; let r ← call x; let k ← (after w.1 x r).via expand
  let n ← (readWith call k.2 e x r : Common.P _).via ask
  pure (r, k, w.2.note n x r)
def guess (w : Held₀) (b : Bool) : Output := Released.Wrap.guess (w, .empty) b
def wrapLast (o : Output × Sig) (w : Notes) : Boxed Output := guess w.1 <$> (wins call .mu o w.1.2 w.2.released : Common.P Bool).via ask
def wrap (A : Adversary) : IdealSigner.Adversary := fun _ => (A ()).serve wrapHost ((none, none), .empty) >>= fun r => wrapLast r.1 r.2
theorem note_seen {H E σ σ'} {x : Call} {r : x.Reply} (m : Moves H E σ σ' x r) (H' k) (B : Book) :
    B.note (seen H' k (Hop.eval H (before σ.key x)) x r) x r = B.note (seen H' k σ'.log.head? x r) x r := by
  cases x
  case commit no j _ _ _ =>
    rcases r with _ | w; · rfl
    have := congrArg (·.opened (no, j)) (m.2 .empty)
    simp only [Released.Book.note, update_self] at this
    rw [this]
  all_goals rfl
variable {τ : Type} {h : (x : Call) → τ → PMF (x.Reply × τ)} {st : τ → State} {H : τ → Bytes → Out} {E : τ → Rho → Mat} {Inv : τ → Prop}
  (F : Fits h st H E Inv)
include F
theorem law_host (x : Call) (w : Notes) (t : τ) : lawWith h (wrapHost x w) t = (h x t).map fun r =>
    ((r.1, Hop.eval (E r.2) (after w.1 x r.1), w.2.note (seen (H r.2) (Hop.eval (E r.2) (after w.1 x r.1)).2
      (Hop.eval (H t) (before w.1.2 x)) x r.1) x r.1), r.2) := by
  have a (t) (z) : lawWith h (ask z) t = .pure (H t z, t) := (law_call F ..).trans (F.hash ..)
  have b (t) (z) : lawWith h (expand z) t = .pure (E t z, t) := (law_call F ..).trans (F.expand ..)
  have c (G : Bytes → Out) (k d) (r : x.Reply) : fixed G (readWith call k d x r : Common.P _) = .pure (seen G k d x r) :=
    fixed_read (fun _ => rfl) ..
  simp only [wrapHost, lawWith_seq, law_via h (a _), law_via h (b _), Hop.fixed_eval _ (noDraw_before ..),
    Hop.fixed_eval _ (noDraw_after ..), c, PMF.pure_map, PMF.pure_bind, law_call F]
  rfl
theorem law_last (o : Output × Sig) (w : Notes) (t : τ) :
    lawWith h (wrapLast o w) t = .pure (guess w.1 (decide (Won (H t) .mu o w.1.2 w.2.released)), t) := by
  have a (z) : lawWith h (ask z) t = .pure (H t z, t) := (law_call F ..).trans (F.hash ..)
  rw [wrapLast, map_eq_pure_bind, lawWith_seq, law_via h a, fixed_won (H := H t) fun _ => rfl, PMF.pure_map, PMF.pure_bind]; rfl
def noted (x : Call) (s : Notes × τ) : PMF (x.Reply × Notes × τ) :=
  (lawWith h (wrapHost x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
omit F in
theorem val_wrap (fin : Output → τ → ℝ≥0∞) (p : Boxed (Output × Sig)) (w : Notes) (t : τ) :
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
  (h x s.1).map fun r => (r.1, r.2, s.2.note (seen (H r.2) (st r.2).key (st r.2).log.head? x r.1) x r.1)
def Same (s : Notes × τ) (u : τ × Book) : Prop := s.2 = u.1 ∧ s.1 = (held (st u.1), u.2) ∧ Inv u.1
theorem noted_eq (x : Call) {s u} (e : Same (st := st) (Inv := Inv) s u) (G : x.Reply × Notes × τ → ℝ≥0∞) :
    avg (noted (h := h) x s) G = avg (h x u.1) fun r =>
      G (r.1, (held (st r.2), u.2.note (seen (H r.2) (st r.2).key (st r.2).log.head? x r.1) x r.1), r.2) := by
  obtain ⟨w, t⟩ := s
  obtain ⟨rfl, rfl, i⟩ := e
  rw [noted, law_host F, PMF.map_comp, Shared.Gauss.Core.avg_map]
  refine mean_congr _ fun r hr => ?_
  obtain ⟨-, m⟩ := F.moves x _ i r hr
  simp only [comp, ← m.1]
  exact congrArg (fun B => G (r.1, (_, B), r.2)) (note_seen m ..)
theorem wrap_le {fin : Output → τ → ℝ≥0∞} {fin' : Output × Sig → τ × Book → ℝ≥0∞}
    (last : ∀ o t B (b : Bool), Inv t → (b ↔ Won (H t) .mu o (st t).key B.released) → fin (guess (held (st t)) b) t ≤ fin' o (t, B))
    (A : Adversary) (t : τ) (i : Inv t) (e : held (st t) = (none, none)) :
    val h fin (wrap A ()) t ≤ val (withBook (h := h) (st := st) (H := H)) fin' (A ()) (t, .empty) := by
  rw [wrap, val_wrap]
  refine val_le_rel (Same (st := st) (Inv := Inv)) ?_ (fun x s u G G' r le => ?_) _ _ _ ⟨rfl, by rw [e], i⟩
  · rintro o ⟨w, t⟩ ⟨u, B⟩ ⟨(rfl : t = u), (rfl : w = (held (st t), B)), i⟩
    simp only [val, law_last F, avg_pure]; exact last o _ B _ i decide_eq_true_iff
  · rw [noted_eq F x r, withBook, Shared.Gauss.Core.avg_map]
    exact avg_le_avg fun y hy => le _ _ _ ⟨rfl, rfl, (F.moves x _ r.2.2 y hy).1⟩
theorem le_wrap {fin : Output → τ → ℝ≥0∞} {fin' : Output × Sig → τ × Book → ℝ≥0∞}
    (last : ∀ o t B (b : Bool), Inv t → (b ↔ Won (H t) .mu o (st t).key B.released) → fin' o (t, B) ≤ fin (guess (held (st t)) b) t)
    (A : Adversary) (t : τ) (i : Inv t) (e : held (st t) = (none, none)) :
    val (withBook (h := h) (st := st) (H := H)) fin' (A ()) (t, .empty) ≤ val h fin (wrap A ()) t := by
  rw [wrap, val_wrap]
  refine val_le_rel (fun u s => Same (st := st) (Inv := Inv) s u) ?_ (fun x u s G G' r le => ?_) _ _ _ ⟨rfl, by rw [e], i⟩
  · rintro o ⟨u, B⟩ ⟨w, t⟩ ⟨(rfl : t = u), (rfl : w = (held (st t), B)), i⟩
    simp only [val, law_last F, avg_pure]; exact last o _ B _ i decide_eq_true_iff
  · rw [noted_eq F x r, withBook, Shared.Gauss.Core.avg_map]
    exact avg_le_avg fun y hy => le _ _ _ ⟨rfl, rfl, (F.moves x _ r.2.2 y hy).1⟩
end Moulin.IdealSigner.Strong.Wrap
