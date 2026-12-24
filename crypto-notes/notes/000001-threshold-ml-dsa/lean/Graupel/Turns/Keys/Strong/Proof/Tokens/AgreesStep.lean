import Graupel.Turns.Keys.Proof.Tokens.Agrees
import Graupel.Turns.Keys.Strong.Proof.Tokens.AgreesOver
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: one request in the two games, at a fixed table -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens.Agrees
open Classical Finset Function Common Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Common.Hop (once)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Up (avg_under first_under first_on val_call val_via law_side)
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole.Wide (Tokens.Call)
open Graupel.Proof.Two.Whole.Wide.Tokens (Ground World Memory Links Cells Content names answer_step op imitating)
open Graupel.Proof.Two.Whole.Wide.Tokens.Ground (Left empty early tops left_fin right_fin)
open Graupel.Proof.Two.Whole.Wide.Ground (does_less)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask)
open Graupel.Release.Marks (against given against_le)
open Graupel.Release.Above (Over)
open Graupel.Tamper (Only)
open scoped ENNReal
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {β : Type}

/-! ## One request -/
section
variable {G : Ground C S} {s : Memory S} {w : World C S} {L : Book S} {P : Content S → Fin 56 → Bytes → Prop}
theorem Ties.calm {t : Imitated C S} (h : Ties G L P t.1.2 t.2) {T : Up.Table E} (e : T.pk.encode = G.κ.table.pk.encode)
    (x : Tokens.Call C S) (opens : ∀ n i a W m, x = .opens n i → s.tries n i ≠ .marked a W m)
    (close : ∀ n i ls a W ρ o l', x = .close n i ls → s.tries n i = .told a W ρ o → ls i ≠ some l') :
    Over G.HR (HG G) strip (fun _ t' => t'.1.1 = t.1.1 ∧ Ties G (closings s x ++ L.1, L.2) P t'.1.2 t'.2)
      (Whole.Wide.Tokens.answer G.R G.N T x s) t := by
  have none : closings s x = [] := by
    cases x <;> try rfl
    simp only [closings]; split
    exacts [(close _ _ _ _ _ _ _ _ rfl ‹_› ‹_›).elim, rfl]
  rw [none]
  refine h.plain (does_less (answer_step G.R G.N _ _ e x s) ?_)
  rintro (y | y) c
  swap; · trivial
  cases y <;> try trivial
  · obtain ⟨n, i, rfl, c⟩ := c; exact opens _ _ _ _ _ rfl c
  · obtain ⟨n, i, rfl, c, d⟩ := c; exact close _ _ _ _ _ _ _ _ rfl c d
variable (G) in
/-- Each try that picked its challenge has a noted point, and the commitments give each noted point. -/
def Pointed (s : Memory S) (w : World C S) (l : List (Picked S)) : Prop := Noted s l ∧ ∀ n ∈ l, Spots G w.lots n.1 n.2.2.1 n.2.2.2
theorem Ties.step (z : G.Inv s w) (pin : Pointed G s w L.2) {γ} (h : Ties G L (Spots G w.lots) w.toLate (γ, (G.right w).2))
    (x : Tokens.Call C S) : Over G.HR (HG G) strip (fun _ t' => t'.1.1 = G.κ.table ∧ Ties G (closings s x ++ L.1, L.2)
      (fun W i y => Spots G w.lots W i y ∨ (Clean G w.lots W i → Spots G t'.1.2.lots W i y)) t'.1.2 t'.2)
      (Whole.Wide.Tokens.answer G.R G.N G.T x s) ((G.κ.table, w.toLate), γ, (G.right w).2) := by
  by_cases one : ∃ n i a W m, x = .opens n i ∧ s.tries n i = .marked a W m
  · obtain ⟨n, i, a, W, m, rfl, T⟩ := one
    rw [Whole.Wide.Tokens.answer, T]
    exact .map (h.opens z T)
  by_cases two : ∃ n i ls a W ρ o l', x = .close n i ls ∧ s.tries n i = .told a W ρ o ∧ ls i = some l'
  · obtain ⟨n, i, ls, a, W, ρ, o, l', rfl, T, hl⟩ := two
    obtain ⟨p, noted⟩ := pin.1 n i W ρ (by rw [T]; rfl)
    rw [Whole.Wide.Tokens.answer, closings, T, hl]
    exact .map ((h.close z T hl noted (pin.2 _ noted)).mono fun _ _ u => ⟨u.1, u.2.weaken [] fun _ _ _ _ _ => .inl⟩)
  exact (Ties.calm (t := ((G.κ.table, w.toLate), γ, (G.right w).2)) (T := G.T) h rfl x (fun _ _ _ _ _ a b => one ⟨_, _, _, _, _, a, b⟩)
    fun _ _ _ _ _ _ _ _ a b c => two ⟨_, _, _, _, _, _, _, _, a, b, c⟩).mono fun _ _ u => ⟨u.1, u.2.weaken [] fun _ _ _ _ _ => .inl⟩
theorem Ties.errors {R N} {g : (z : Cells C E) → z.Ans S} {κ e e' l n}
    (h : Ties ⟨R, N, g, κ, e⟩ ([], []) (fun _ _ _ => False) l n) : Ties ⟨R, N, g, κ, e'⟩ ([], []) P l n :=
  ⟨⟨h.follows.key, h.follows.keys, h.follows.mirror⟩, fun _ _ _ _ _ _ _ v => let ⟨_, m, _⟩ := h.signed _ _ _ _ _ _ _ v; (nomatch m),
    fun τ y v => let ⟨_, _, _, _, _, _, _, u⟩ := h.named τ y v; u.elim,
    fun _ v => let ⟨_, m, _⟩ := mem_freed.1 (h.freed v); (nomatch m)⟩
end

/-! ## The two games at a fixed table -/
section
variable (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) (H : ℕ)
def leftTop := ((Ground.padded R N).under (middle₀ R N C H) g).under (booking R N C) fun e => e.elim
def summing := (Ground.drawn g).under (Whole.Pass.holders R C H given) fun z => g (.inr (.inl z))
def guardBox := (summing R g H).under (guard₀ R) fun e => e.elim
def rightTop := ((guardBox R g H).under (Whole.Wide.Tokens.toHanded R N C Sign.Output) fun z => g (.inr (.inr z))).under
  (Whole.Wide.Tokens.control R N C Sign.Output) fun e => e.elim
end
variable (G : Ground C S) (H : ℕ)
theorem guard_host (x s F) : avg ((guardBox G.R G.g H).host x s) F = avg (watching G x s) F :=
  (avg_under ..).trans ((val_map ..).trans ((val_guarding G.top G.R s.1.1 (fun x => G.PR (.inl x)) (fun z u F =>
    (val_call G.PR (Sum.inl (Ask.sum (.ora z) 0 0)) (fun a t => F (a, t)) u).symm.trans (G.ora_any ..)) ..).trans (Hyb.avg_map ..).symm))
theorem step_left (x T s L t F) : avg ((leftTop G.R G.N G.g H).host x (((T, s), L), t)) F = Hop.val G.HL
    (fun r t => F (r.1.1, ((T, r.1.2), closings s x ++ L.1, r.2 ++ L.2), t)) (answering G.R G.N (added T (s.e.getD 0)) x s) t :=
  (avg_under ..).trans (val_map ..)
theorem step_right (x T s t F) : avg ((rightTop G.R G.N G.g H).host x ((T, s), t)) F =
    Hop.val (HG G) (fun r t => F (r.1, (T, r.2), t)) (Whole.Wide.Tokens.answer G.R G.N (added T (s.e.getD 0)) x s) t := by
  have e : Up.beside (fun e : Empty => e.elim) ((guardBox G.R G.g H).under (Whole.Wide.Tokens.toHanded G.R G.N C Sign.Output)
      fun z => G.g (.inr (.inr z))).host = HG G := by
    funext y t
    rcases y with x | e
    swap; · exact e.elim
    refine Sign.Once.pmf_ext fun F => (avg_under ..).trans ((val_map ..).trans ?_)
    rw [show (guardBox G.R G.g H).host = watching G from funext₂ fun x s => Sign.Once.pmf_ext (guard_host G H x s)]
    exact (Hyb.avg_map (lawWith (PG G) (imitating G.R G.N t.1.1 x t.1.2) t.2) (fun r => (r.1.1, (t.1.1, r.1.2), r.2)) F).symm
  exact (avg_under ..).trans ((val_map ..).trans (congrArg (Hop.val · _ _ _) e))
/-- Calls of oracles leave the state of the layer guard as it is. -/
theorem only_val (p : Whole.Wide.Tokens.Lower C S β) (h : Only Ask.isOra p) (γ F) :
    ∀ u, Hop.val (PG G) F p (γ, u) = Hop.val G.PR (fun a t => F a (γ, t)) p u := by
  induction p with
  | ret a => exact fun u => (val_ret ..).trans (val_ret G.PR (fun a t => F a (γ, t)) a u).symm
  | draw q k ih => exact fun u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b (h b) u)).trans (val_draw ..).symm)
  | ask y k ih =>
    intro u
    rw [val_ask, val_ask]
    rcases y with x | z
    · obtain ⟨o, h⟩ := h
      rcases x with _ | ⟨z | _ | _ | _ | _ | _ | _, r, n⟩ | _ | _ | _ <;> try cases o
      exact (Hyb.avg_map ..).trans (congrArg _ (funext fun r => ih r.1 (h _) r.2))
    · exact (avg_pure ..).trans ((ih _ (h _) u).trans
        (avg_pure (G.own z, u) fun r => Hop.val G.PR (fun a t => F a (γ, t)) (k r.1) r.2).symm)
theorem ora_val (z T l γ u F) : Hop.val (HG G) F (op (.ora z)) ((T, l), γ, u) =
    Hop.val G.HR (fun a t => F a (t.1, γ, t.2)) (op (.ora z)) ((T, l), u) := by
  refine (val_call (HG G) (Sum.inl (.ora z)) ..).trans ((Hyb.avg_map ..).trans (Eq.trans ?_ (G.right_any ..).symm))
  refine only_val G (imitating G.R G.N T (.ora z) l) ?_ γ (fun q s => F q.1 ((T, q.2), s)) u
  rcases z with z | y
  · exact ⟨rfl, fun _ => trivial⟩
  · refine Only.map _ ?_
    unfold Commit.State.read; cases l.lots.place y.1 y.2
    exacts [trivial, fun _ _ => trivial]
variable (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S)
theorem first_right (F) : avg (rightTop R N g H).first F = avg (fixed (tops g) (Two.Up.start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (S.whole κ) a; let T := Up.Sums.tableOf (tops g) κ.table.toPublic
    F ((T.toPublic, y.1), (T, empty none), (T, early 0), (κ, ⟨0, [], fun _ => none, fun _ => none, []⟩), (κ, .start, y.2), []) := by
  refine (first_under ..).trans ((first_under ..).trans ((first_under ..).trans ((first_under ..).trans
    ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ((val_map ..).trans ?_))))))
  refine (val_bind ..).trans ((val_via (fun _ _ => law_side ..) ..).trans (congrArg _ (funext fun κ => ?_)))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => (val_pure ..).trans ((val_pure ..).trans ?_))))
  let G : Ground C S := ⟨R, N, g, κ, 0⟩
  have read (z : Sign.Top) (s) (F : z.Ans E → _ → ℝ≥0∞) : Hop.val (Up.beside G.own (guardBox R g H).host) F
      (call (Sum.inl (Ask.sum (.ora z) 0 0))) s = F (tops g z) s :=
    (val_call _ (Sum.inl (Ask.sum (.ora z) 0 0)) ..).trans ((guard_host G H ..).trans ((Hyb.avg_map ..).trans
      ((val_call G.PR (Sum.inl (Ask.sum (.ora z) 0 0)) (fun a t => F a (s.1, t)) _).symm.trans (G.ora_any ..))))
  exact (val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans
    ((val_pure ..).trans (val_pure ..)))))))
theorem fin_left (o s L) (t : Left C S) : (leftTop R N g H).fin o ((s, L), t) = (Ground.leftBox R N g H (fun a _ _ => a)
    (against (freed R N t.1.1 (added t.1.1.table t.1.2.1.1.e) L))).fin (o, s.2.log) t := val_pure ..
theorem fin_right (o s l γ t) : (rightTop R N g H).fin o (s, l, γ, t) =
    (Ground.rightBox R N g H (fun a _ _ => a) (against γ.2.freed)).fin (o, []) (l, t) := by
  refine (val_pure ..).trans ((val_pure ..).trans ((val_pure ..).trans ?_))
  exact Eq.symm ((val_pure ..).trans rfl)
theorem last_le (o s L κ e b b' n t t' d W P T l γ rd) (sub : Seen.freed γ.2 ⊆ freed R N κ (added κ.table e) L) (nd : rd.Nodup) :
    (leftTop R N g H).fin o ((s, L), (κ, (⟨e, b, n, t⟩, d), W), P) ≤
      (rightTop R N g H).fin o (s, (T, l), γ, (κ, ⟨e, b', n, t'⟩, d), rd) := by
  refine ((fin_left ..).trans (left_fin ..)).trans_le (le_of_le_of_eq ?_ ((fin_right ..).trans (right_fin ..)).symm)
  split_ifs with c c'
  exacts [against_le _ sub _ _ _ _, (c' ⟨⟨c.1.1, c.1.2.1⟩, nd⟩).elim, zero_le, le_rfl]
variable (C) in
def guardPart : Up.Part ((Whole.Wide.Tokens.toHanded R N C Sign.Output).comp ((guard₀ R).comp
    ((Whole.Pass.holders R C H given).comp (once Up.Tokens.Draws.dist false)))) (Whole.Wide.Tokens.Cells.law (C := C) S) :=
  let p := Whole.Pass.Above.guardPart C H R N; ⟨p.e, p.m, p.inj, p.law⟩
end Graupel.Turns.Keys.Strong.Tokens.Agrees
