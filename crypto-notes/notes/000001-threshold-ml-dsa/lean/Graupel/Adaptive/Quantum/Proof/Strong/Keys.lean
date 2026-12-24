import Graupel.Adaptive.Quantum.Proof.Strong.KeysTools
/-! # Keys are drawn when they are shown, for any verdict -/
noncomputable section
namespace Graupel.Falls.Wide.Steady.Ended
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open Common (onBelow)
open Graupel.Adaptive.Strong (Verdict Asker)
open SealHop (goes_pure)
open KeyHop (ask_base ask_own)
variable {α : Type} {E : Evaluator} (F : Primitives E) (n N : ℕ) (fin : Verdict E α) (B : Asker E α)
/-- The layer's own steps do not call the PRF at a key. -/
theorem no_asks {o : Keyed.Call Key names → Bool} (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8)
    (o1 : ∀ h x k, o (.eval h x k) = false) (o2 : ∀ h, o (.show h) = false) {m : ℕ} (h : Sends Call.isOra B m) :
    (Strong.keyed F n N fin).Own Call.isOra (onBelow o) B 0 := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  let w (x : Keyed.Call Key names) : ℕ := (o x).toNat
  have sh (h) : w (.show h) ≤ 0 := by simp [w, o2]
  have ev (x) : w (.eval (pair x) x rfl) ≤ 0 := by simp [w, o1]
  have below (x : Keyed.Call Key names) (c : ℕ) (l : w x ≤ c) : (countJudge (Whole.sided w 0)).Still (· ≤ ·) c
      (call (Sum.inl x) : Prog _ (Two (Keyed.Call.Reply PrfInput.Ans names) Ground.Ans) _) (call (Sum.inl x)) := by
    simpa using still_count (φ := 0) (Whole.costs_call (R := Two (Keyed.Call.Reply PrfInput.Ans names) Ground.Ans)
      (w := Whole.sided w 0) (Sum.inl x) l)
  have gate (x s) := Still.gateReal le (fun e : Gate.Edge => below _ 0 (ev (.gate e.1.1 e.1.2 e.2.1 e.2.2)))
    (fun z => side_free w (Ground.mask z)) x s
  have := vault_own F n N fin (w := Whole.sided w 0) (c := onBelow o) (ν := Ground.law) (up := keyedTools.up) (s₀ := Gate.Record.start)
    (ok := (¬ ·.bad)) (code := fun P κ => Wide.plain P κ keyedTools) (extra := fun _ => .only fun _ _ v =>
      { up := keyedTools.up, commit st o := keyedTools.seal (st, o), coin := keyedTools.toss
        gate d i κ a := call (Sum.inr (Ground.mask (d, i, κ, a))), other := keyedTools.other
        shown k | .gate i j d t => pure (v ((i, j), d, t)) | x => keyedTools.other k x })
    (by rintro (x | z) <;> exact le_rfl) ⟨0, 1, 0, 0, 0, 0, 0⟩ (fun k _ _ _ n => k ≤ n) (fun _ _ _ z => side_free _ (Ground.top z))
    (fun P κ => plain_follows P κ (t := keyedTools) (t' := keyedTools)
      (fun _ _ _ _ _ _ => le_trans) (fun _ _ _ z => side_free _ (Ground.top z)) (fun _ _ _ z => side_free _ (Ground.seal z))
      (fun _ _ _ z => side_free _ (Ground.coin z)) (fun _ _ _ i i' k x => below _ 0 (ev (.pad i i' k x)))
      (fun _ _ _ z => below _ 0 (ev (.coins z.j z.string z.u z.x)))
      (fun _ _ _ k x _ => below (.ask k x) 1 (Bool.toNat_le _)) (fun _ s _ _ _ _ _ k w r => count_any ((gate _ s).map _) r fun a _ l => ⟨a, rfl, l⟩)
      (fun _ x k s _ w r => count_any (gate x s) r fun a _ l => ⟨a, rfl, l⟩)
      (fun v i k _ _ w r => Still.each0 le (fun a => .elim (below (.show (min i a, max i a)) 0 (sh _)) fun _ => .pure le _) k w r)
      fun _ _ _ _ _ _ r => r)
    (fun _ _ _ e => count_moves fun s => gate (.edge e) s) (a := 0) (b := 0) (p := 0) (fun _ _ _ => goes_pure) (fun _ _ _ => goes_pure)
    le_rfl (fun _ => le_rfl) plain h
  rwa [zero_mul] at this
/-! ## The entry into the games on the gate -/
def leftPart : Up.Part ((Strong.keyed F n N fin).comp (Keyed.late names PrfInput.dist)) Both.law :=
  let p := Wide.leftPart F n N true; ⟨p.e, p.m, p.inj, p.law⟩
def rightPart : Up.Part ((Strong.gated F n N fin).comp Gate.real) Both.law :=
  let p := Wide.rightPart F n N true; ⟨p.e, p.m, p.inj, p.law⟩
theorem entry : (Keyed.late names PrfInput.dist).chance ((Strong.keyed F n N fin).run B) ≤
    Gate.real.chance ((Strong.gated F n N fin).run B) := by
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (leftPart F n N fin) (rightPart F n N fin) B B fun g => (congrArg (·.worth B) (Up.fix_comp ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (·.worth B) ((Up.fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (box_fix ..)))).symm)
  have own {τ Q' : Type} {R' : Q' → Type} {H' : (x : Q') → τ → PMF (R' x × τ)} {T} (x : PrfInput) {p' : Prog Q' R' x.Ans}
      (e' : ∀ t, lawWith H' p' t = .pure ((leftPart F n N fin).pull g (.inr (.own (pair x) x)), t)) :
      (simJudge (Up.beside (fun z => (leftPart F n N fin).pull g (.inl z)) (lateAt fun z => (leftPart F n N fin).pull g (.inr z))) H').Still
        (fun _ => T) 0 (keyedTools.prf x) p' := still_pure _ (fun _ => (lawWith_call ..).trans (lateAt_eval ..)) e'
  refine vault_le F n N fin _ _ _ _ (fun v s _ (w : List _ × _) => s = w.2 ∧ (∀ y ∈ w.1, v.1 y.1 = some y.2) ∧ ∀ p k, v.1 p = some k → (p, k) ∈ w.1)
    (fun _ z => ?_) (fun _ s _ l t b p r => ?_) (fun P κ => ?_) (fun P m s _ v => ?_) (fun _ _ _ => goes_pure) (fun _ _ _ => goes_pure)
    rfl rfl ⟨rfl, nofun, nofun⟩ B
  · exact still_pure (g (.ground (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · refine le_of_eq_of_le ((Up.fin_on ..).trans ((avg_true _).symm.trans (avg_pure ..))) (indB_le ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← show s = t from r.1]; tauto
  swap
  · refine ⟨fun z => still_pure (g (.ground (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..,
      fun st o => still_pure (g (.ground (.seal (st, o)))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..,
      fun z => still_pure (g (.ground (.coin z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..,
      fun d i k a => still_pure (g (.ground (.mask (d, i, k, a)))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..,
      fun k x e => ask_base (fun _ r => r.2.1) e fun _ => lawWith_call .., fun k x e => ?_⟩
    cases x
    · exact ask_own (fun _ r => r.2.2 _ _ e) fun _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))
    · exact .pure (fun _ _ _ _ r => r) _
    · exact ask_own (fun _ r => r.2.2 _ _ e) fun _ => lawWith_call ..
  refine plain_follows P κ (t := keyedTools) (t' := gatedTools) (o := 0) (fun _ _ _ _ _ _ _ r => r)
    (fun _ _ _ z => still_pure (g (.ground (.top z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ z => still_pure (g (.ground (.seal z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ z => still_pure (g (.ground (.coin z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
    (fun _ _ _ i i' k x => own (.pad i i' k x) fun _ => (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)))
    (fun _ _ _ z => own (.coins z.j z.string z.u z.x) fun _ => lawWith_call ..) 
    (fun _ _ _ _ _ e => ask_base (fun _ r => r.2.1) e fun _ => lawWith_call ..) ?_ ?_ ?_ fun _ _ _ _ _ _ r => r
  · rintro v s _ d i k a _ ⟨l, t⟩ r
    refine sim_of (.pure (g (.ground (.mask (d, i, k, a))))) (·, l) (·, t) ?_ ?_ fun _ => ⟨rfl, r⟩
    · exact (PMF.pure_bind ..).trans (PMF.pure_map (·, l) _).symm
    · exact (PMF.pure_bind ..).trans (PMF.pure_map (·, t) _).symm
  · rintro v x k s _ ⟨l, _⟩ ⟨rfl, r⟩
    refine Judge.mapR _ (sim_right (post := fun a b w => a.1 = b ∧ a.2 = w.2 ∧ w.1 = l) ?_) fun _ _ _ e => ⟨e.1, e.2.1, e.2.2 ▸ r⟩
    refine Judge.mono _ (mid := fun a b (w : _ × Unit) => a = b ∧ w.1 = l) ?_ fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
    refine Still.gateReal (j := simJudge _ _) (T := fun _ (w : _ × Unit) => w.1 = l) (fun _ _ _ _ r => r)
      (value := fun e => keyedTools.prf (.gate e.1.1 e.1.2 e.2.1 e.2.2)) (fun e => ?_)
      (mask := fun z => call (Sum.inr (Ground.mask z))) (fun z => ?_) x s 0 (l, ()) rfl
    · exact own (.gate e.1.1 e.1.2 e.2.1 e.2.2) fun _ => lawWith_call ..
    · exact still_pure (g (.ground (.mask z))) (fun _ => lawWith_call ..) fun _ => lawWith_call ..
  · rintro v i k s _ ⟨l, t⟩ r
    have inj : Injective fun a : Party => (min i a, max i a) := fun a b e => by
      obtain ⟨u, v⟩ := Prod.mk.inj e; rcases le_total i a with c | c <;> rcases le_total i b with d | d <;> simp_all
    refine Judge.mono _ (KeyHop.shows _ _ v.1 t _ inj l fun b u m => by rw [r.2.1 _ m]; nofun) ?_
    rintro K _ ⟨l' : List ((Party × Party) × Key), t'⟩ ⟨rfl, e, same, sub, up, new⟩
    have all (b) : ((min i b, max i b), K b) ∈ l' := by
      cases c : v.1 (min i b, max i b) with
      | none => exact new b c
      | some u => rw [same b u c]; exact up (r.2.2 _ _ c)
    refine ⟨rfl, r.1.trans e.symm, fun y m => (sub y m).elim (fun m => ?_) ?_, fun p u c => ?_⟩
    · have := r.2.1 y m
      simp only [shownKeys]
      split_ifs with c c
      · exact congrArg some (same _ _ (by rwa [min_eq_left c.2, max_eq_right c.2, ← c.1]))
      · exact congrArg some (same _ _ (by rwa [min_eq_right c.2, max_eq_left c.2, ← c.1]))
      · exact this
    · rintro ⟨b, rfl⟩
      rcases le_total i b with c | c
      · simp [shownKeys, c]
      · simp only [shownKeys, min_eq_right c, max_eq_left c, c, and_self, if_true, le_rfl, and_true]
        split_ifs with d; exacts [d ▸ rfl, rfl]
    · obtain ⟨p1, p2⟩ := p
      simp only [shownKeys] at c
      split_ifs at c with d d
      · cases c; have := all p2; rwa [min_eq_left d.2, max_eq_right d.2, ← d.1] at this
      · cases c; have := all p1; rwa [min_eq_right d.2, max_eq_left d.2, ← d.1] at this
      · exact up (r.2.2 _ _ c)
end Graupel.Falls.Wide.Steady.Ended
namespace Graupel.Adaptive.Strong
open Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
set_option exponentiation.threshold 600 in
theorem keys : Keys := fun _ F n N _ fin B _ _ _ plain v m _ gains sends => by
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (keyed F n N fin).σ := ((κ, 0), .start, .start, 0)
  have near := keysApart Key _ _ PrfInput.Ans names PrfInput.dist ((keyed F n N fin).run B) _ (fun _ _ _ a b => a.symm.trans b)
    (Pass.bounds_layer s₀ (Wide.Steady.KeyHop.profile F n N true fun _ _ => rfl)
      (Wide.Steady.Ended.no_asks F n N fin B plain (fun _ _ _ => rfl) (fun _ => rfl) sends) gains)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [show Fintype.card Key = 256 ^ 32 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]; norm_num
  simp only [Gains.under, max_self, mul_zero, add_zero, c] at near
  rwa [← chance_comp] at near
end Graupel.Adaptive.Strong
