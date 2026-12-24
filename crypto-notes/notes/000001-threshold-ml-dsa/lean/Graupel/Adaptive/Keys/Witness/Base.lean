import Graupel.Adaptive.Keys.Proof.Clear
import Graupel.Adaptive.Keys.Witness.Spec
import Graupel.Adaptive.Whole.Witness.Controls
import Graupel.Witness.Tamper.Game
/-! # The game in three stages and its variants, for a program that makes its choice and its change in a row -/
noncomputable section
namespace Graupel.Adaptive.After.Control
export Graupel.Adaptive.Control (Conf start)
export Graupel.Release (Entry)
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Control (pr_first)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type} {g : (z : Query) → z.Ans}
attribute [local irreducible] Tamper.Short

theorem serve_moves {σ : Type} {ans : (x : Call S F T N) → Play F T N → Prog Query Query.Ans (Reply S F T N x × Play F T N)}
    {h : (x : Move (scheme F T N)) → σ → Prog Query Query.Ans (x.Reply × σ)} (φ : σ → Play F T N)
    (e : ∀ x s, ans (.inl (.inl x)) (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (p : Adaptive.Control.Player F T N α) :
    ∀ s, (moves S F T N p).serve ans (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve h s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q f ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    intro s
    refine (congrArg (· >>= _) (e x s)).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
    exact bind_congr fun r => ih _ _
theorem serve_then {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog Query Query.Ans (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) :
    ∀ s, (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact fun s => (bind_congr fun (r : R x × σ) => ih r.1 r.2).trans (LawfulMonad.bind_assoc ..).symm
variable (M : Model (scheme F T N)) (move : Change → Keys → Conf F T N → Conf F T N)
  (notes : Keys → Conf F T N → (x : Move (scheme F T N)) → x.Reply → List Entry)
/-- The answers before the change, and those after it with the record. -/
def sooner : (x : Move (scheme F T N)) → Conf F T N → Prog Query Query.Ans (x.Reply × Conf F T N)
  | .step .., w => pure (none, w)
  | .corrupt i, w => (fun r => (r.1.map bare, r.2)) <$> M.answer (.corrupt i) w
  | x, w => M.answer x w
def reading (κ : Keys) (x : Move (scheme F T N)) (s : Conf F T N × List Entry) : Prog Query Query.Ans (x.Reply × Conf F T N × List Entry) :=
  (fun r => (r.1, r.2, notes κ s.1 x r.1 ++ s.2)) <$> M.answer x s.1
variable (S) in
/-- One form for the game and its variants. -/
def general : (x : Call S F T N) → Play F T N → Prog Query Query.Ans (Reply S F T N x × Play F T N)
  | .inl (.inl x), s => if s.changed then (fun r => (r.1, { s with g := r.2.1, record := r.2.2 })) <$> reading M notes s.κ x (s.g, s.record)
      else (fun r => (r.1, { s with g := r.2 })) <$> sooner M x s.g
  | .inl (.inr d), s => pure ((), if s.chosen ∧ ¬ s.changed then { s with changed := true, κ := d.moved s.κ, g := move d s.κ s.g } else s)
  | .inr c, s => answer S F T N Tamper.Release.Opens (.inr c) s
theorem answer_eq (test) : answer S F T N test = general S (model F T N) (changed F T N) (entries F T N test) := by
  funext x ⟨a, b, κ, w, l⟩
  rcases x with (x | d) | c
  · cases b
    · cases x <;> rfl
    · exact Eq.symm (mm ..)
  all_goals rfl
theorem varied_eq : varied S F T N M move = general S M move fun _ _ _ _ => [] := by
  funext x ⟨a, b, κ, w, l⟩
  rcases x with (x | d) | c
  · cases b
    · cases x <;> rfl
    · exact Eq.symm (mm ..)
  all_goals rfl
/-- What the corruptions show before the change. -/
def shown (r : ByParty (History E)) : ByParty (History E) := fun j => (r j).map bare
theorem falls_pure : ∀ (l : List Party) (w : Conf F T N), ∃ r, (falls F T N l).serve M.answer w = pure r ∧
    (falls F T N l).serve (sooner M) w = pure (shown r.1, r.2)
  | [], w => ⟨_, rfl, rfl⟩
  | j :: l, w => by
    let y : Option (History E) × Conf F T N := if M.corruptible w.log j ∧ ¬ w.log.Corrupt j then
      (some (w.state j), { w with log := w.log.add (.corrupt j) }) else (none, w)
    obtain ⟨r, a, b⟩ := falls_pure l y.2
    have e : shown (update r.1 j y.1) = update (shown r.1) j (y.1.map bare) := funext fun i => by
      by_cases e : i = j
      · subst e; simp [shown]
      · simp [shown, e]
    exact ⟨(update r.1 j y.1, r.2), (serve_then _ (falls F T N l) _ y.2).trans (by rw [a]; rfl),
      (serve_then _ (falls F T N l) _ y.2).trans (by rw [b, e]; rfl)⟩
def fell (l : List Party) (w : Conf F T N) : ByParty (History E) × Conf F T N := (falls_pure M l w).choose
variable (C : Finset Party) (c : S.Choice) (d : Change) (p : Table → ByParty (History E) → Adaptive.Control.Player F T N α)
theorem serve_around (y : Given E) (κ w) : (around S F T N C c d p y).serve (general S M move notes) ⟨false, false, κ, w, []⟩ =
    sample (S.draw c κ) >>= fun z => (fun r => (r.1, ⟨true, true, d.moved (withParts κ z), r.2.1, r.2.2⟩)) <$>
      (p (d.table (fill z.1 y.1)) (shown (fell M C.toList w).1)).serve (reading M notes (d.moved (withParts κ z)))
        (move d (withParts κ z) (fell M C.toList w).2, []) := by
  refine (serve_then ..).trans ?_
  rw [serve_moves (fun w => ⟨false, false, κ, w, []⟩) (h := sooner M) (fun _ _ => rfl), (falls_pure M C.toList w).choose_spec.2]
  exact congrArg (Prog.draw _) (funext fun z => serve_moves (fun s => ⟨true, true, d.moved (withParts κ z), s.1, s.2⟩)
    (h := reading M notes _) (fun _ _ => rfl) _ (_, []))
variable (F T N) in
/-- The first state for the dealer's draws. -/
abbrev first (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) : Conf F T N :=
  start F T N (κ.table, (Tamper.Control.dealt F T N κ a K).state E T N)
theorem opening_eq : opening F T N = dealing >>= fun κ => sample (unif _) >>= fun a => sample (unif _) >>= fun K =>
    pure ((fill 0 κ.table, fun _ => none), κ, first F T N κ a K) := by
  unfold opening Tamper.dealer
  simp only [via_bind, via_sample, via_pure, mb]
  rfl
theorem law_dealing : lazy Query.law dealing (fun _ => none) = keyGenDist := Hop.Moment.tables.1 _ _ _ _ _ Oracle.dist Query.law
  Sum.inl (fun _ v => v) keyGen Sum.inl_injective fun _ => PMF.map_id _
/-- The dealer's key is short, and t is its image. -/
def Keyed (κ : Keys) : Prop := κ.s ∈ testedKey.support ∧ κ.table.t = Common.image κ.table.A κ.s
theorem sure_dealing : Sure g dealing Keyed := Adaptive.Control.sure_left fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨hs, rfl⟩
theorem sure_reading {κ P} {q : Adaptive.Control.Player F T N α} : ∀ {w l}, Sure g (q.serve M.answer w) P →
    Sure g (q.serve (reading M notes κ) (w, l)) fun r => P (r.1, r.2.1) := by
  induction q with
  | ret a => exact id
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih => exact fun h => sure_bind.2 (sure_map.2 ((sure_bind.1 h).mono fun _ => ih _))
/-- If the keys decide the result, the chance is that of the keys. -/
theorem around_chance (win : List Entry → α → Conf F T N → Prog Query Query.Ans Prop) (P : Prop)
    (h : ∀ g κ a K z r, Keyed κ → (falls F T N C.toList).serve M.answer (first F T N κ a K) = pure r → Short (d.moved (withParts κ z)) →
      Sure g ((p (d.moved (withParts κ z)).table (shown r.1)).serve M.answer (move d (withParts κ z) r.2))
        fun u => ∀ l, Sure g (win l u.1 u.2) (· ↔ P)) :
    (Env.random Query.law).Pr (opening F T N >>= fun y => (around S F T N C c d p y.1).serve (general S M move notes)
      ⟨false, false, y.2.1, y.2.2, []⟩ >>= fun r => (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$> win r.2.record r.1 r.2.g) =
    if P then passes S c d else 0 := by
  let prep := dealing >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
    (κ, a, K, ·) <$> sample (S.draw c κ)
  have law : ((Env.random Query.law).law prep).map (fun y => withParts y.1 y.2.2.2) =
      keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ) := by
    rw [Out.law_random, lazy_bind, ← law_dealing, lazy_eq_map dealing, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact congrArg _ (PMF.bind_pure _)
  refine Eq.trans (congrArg _ ?_) ((pr_first Query.law prep (fun y => let κ := withParts y.1 y.2.2.2; let r := fell M C.toList (first F T N y.1 y.2.1 y.2.2.1)
      (p (d.moved κ).table (shown r.1)).serve (reading M notes (d.moved κ)) (move d κ r.2, []) >>= fun u =>
        (Short (d.moved κ) ∧ ·) <$> win u.2.2 u.1 u.2.1) (fun y => Short (d.moved (withParts y.1 y.2.2.2)) ∧ P) fun g => ?_).trans ?_)
  · simp only [opening_eq, prep, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, bm]
    refine bind_congr fun κ => bind_congr fun a => bind_congr fun K => bind_congr fun z => bind_congr fun u => ?_
    exact congrArg (· <$> win u.2.2 u.1 u.2.1) (funext fun _ => propext (and_iff_right trivial))
  · refine sure_dealing.bind fun κ key a _ K _ z _ => ?_
    show Sure g (_ >>= _) (· ↔ Short (d.moved (withParts κ z)) ∧ P)
    by_cases ok : Short (d.moved (withParts κ z))
    · exact sure_bind.2 ((sure_reading M notes (h g κ a K z _ key (falls_pure M C.toList _).choose_spec.1 ok)).mono fun u v =>
        sure_map.2 ((v _).mono fun _ => and_congr_right'))
    · exact sure_skip fun _ => sure_map.2 (sure_all _ fun _ => by simp only [ok, false_and])
  · rw [passes, ← law, PMF.toOuterMeasure_map_apply]
    split_ifs with u <;> simp [u, Set.preimage]
end Graupel.Adaptive.After.Control
