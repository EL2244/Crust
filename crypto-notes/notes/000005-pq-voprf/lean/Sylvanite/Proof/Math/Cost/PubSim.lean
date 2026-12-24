import Sylvanite.Spec.Math.Cost.PubSim
import Sylvanite.Proof.Math.Cost.PubTape
import Sylvanite.Proof.Math.Oracle.Bridge
/-! The simulator that reads its challenge streams from the oracle. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Privacy Sylvanite.Comp Suite

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq (Q St Msg Leaf D)]
  [Fintype X] [Nonempty X] [Fintype D] [Nonempty D] [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] (P : Iop St Wit Coins Msg Part Leaf X)
  (vw : List X → List ℕ → List Msg × List Leaf) (st : St)

noncomputable def lazySim (tree : Fin (2 * 2 ^ P.logN) → D) (hs : ℕ → D) :
    Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X)
      (Option (Proof Msg Part D) × TLog St Msg Leaf D X) := do
  let h₀ ← romOracle.hash (.init st)
  let xs ← forFin fun i : Fin P.n => romOracle.xof (.chal i (hs i))
  let ys ← forFin fun s : Fin P.maxNonce => romOracle.xof (.query (hs P.n) s)
  .pure (P.asm vw st h₀ (tree, fun i => hs i, xs, ys))

/-- `K` on the proof, from the table `L` with the new entries. -/
noncomputable def thenK (K : Proof Msg Part D → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) Bool)
    (r : Option (Proof Msg Part D) × TLog St Msg Leaf D X) (L : TLog St Msg Leaf D X) : PMF Bool :=
  r.1.elim (PMF.pure false) fun π => out (unif _) (K π) (r.2 ++ L)

theorem thenK_same (K : Proof Msg Part D → _) (r) {L L' : TLog St Msg Leaf D X} (h : L.Same L') :
    thenK K r L = thenK K r L' := by
  obtain ⟨_ | π, E⟩ := r
  exacts [rfl, run_ro_same _ _ (h.append _)]

open Classical in
noncomputable abbrev mix (y y' : Fin P.maxNonce → X) (s : Fin P.maxNonce) : X :=
  if P.Reached y s then y s else y' s

theorem at'_mix (y y') {s} (h : P.Reached y s) : at' (P.mix y y') s = at' y s := by
  unfold at'
  by_cases e : s < P.maxNonce
  · rw [dif_pos e, dif_pos e]; exact if_pos h
  · rw [dif_neg e, dif_neg e]

theorem reached_mix (y y') (s : ℕ) : P.Reached (P.mix y y') s ↔ P.Reached y s := by
  induction s with
  | zero => simp [reached_zero]
  | succ s ih =>
    have k : ∀ z, P.Reached z (s + 1) ↔ P.Reached z s ∧ P.grind (at' z s) = false := fun z =>
      Nat.forall_lt_succ_right
    rw [k, k, ih]
    exact and_congr_right fun h => by rw [P.at'_mix _ _ h]

theorem asm_mix (h₀ : D) (a b xs y y') :
    P.asm vw st h₀ (a, b, xs, P.mix y y') = P.asm vw st h₀ (a, b, xs, y) := by
  have e : ∀ q : Q St Msg Leaf D, (∀ s, slotOf q = .nonce s → P.Reached y s) →
      P.ans (a, b, xs, P.mix y y') q = P.ans (a, b, xs, y) q := by
    rintro ((_ | _ | _ | _ | _) | (_ | ⟨_, s⟩)) h
    all_goals first | rfl | exact P.at'_mix _ _ (h s rfl)
  have e1 : P.tapePos (D := D) (a, b, xs, P.mix y y') = P.tapePos (a, b, xs, y) := by
    unfold tapePos
    rw [trace_congr fun x hx => e _ fun s hs => ?_]
    obtain ⟨s', h, -, -, h3⟩ := (P.keys_findNonce (a, b, xs, y) _ _ _ (P.reached_zero _) _).1
      ⟨x, hx, rfl⟩
    rw [h] at hs; cases hs; exact h3
  simp only [asm, assemble, e1]
  have := trace_congr (H := P.ans (a, b, xs, y)) (H' := P.ans (a, b, xs, P.mix y y'))
    fun x hx => e _ (((P.script (vw (P.tapeXs (a, b, xs, y)) (P.tapePos (a, b, xs, y))).1)
      |>.streams_afterLeaves (a, b, xs, y) st () () h₀ (fun i => at' a (2 ^ P.logN + i))
        fun _ => (vw (P.tapeXs (a, b, xs, y)) (P.tapePos (a, b, xs, y))).2.map P.part).1 x hx)
  exact congrArg (fun o => (o.1, o.2 ++ _)) this

theorem asm_keys (h₀ : D) (t : P.Tape D) (h : (P.asm vw st h₀ t).1 ≠ none) :
    (∀ i < P.n, (P.asm vw st h₀ t).2.get (.inr (.chal i (at' t.2.1 i))) ≠ none) ∧
    ∀ s < P.maxNonce, P.Reached t.2.2.2 s →
      (P.asm vw st h₀ t).2.get (.inr (.query (at' t.2.1 P.n) s)) ≠ none := by
  obtain ⟨h1, h2⟩ := ((P.script (vw (P.tapeXs t) (P.tapePos t)).1).streams_afterLeaves t st () ()
    h₀ _ _).2 h
  refine ⟨fun i hi => ?_, fun s hs hr => ?_⟩
  · obtain ⟨e, he, h3⟩ := h1 i hi
    exact Log.get_ne_none.2 ⟨e, List.mem_append_left _ he, h3⟩
  · obtain ⟨e, he, h3⟩ := h2 s hs hr
    exact Log.get_ne_none.2 ⟨e, List.mem_append_left _ he, h3⟩

/-- No stream with one of the seeds `hs` is in the table. -/
def Fresh (hs : ℕ → D) (L : TLog St Msg Leaf D X) : Prop :=
  (∀ i < P.n, L.get (.inr (.chal i (hs i))) = none) ∧ ∀ s, L.get (.inr (.query (hs P.n) s)) = none

variable (K : Proof Msg Part D → Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) Bool)
  (tree : Fin (2 * 2 ^ P.logN) → D) (hs : ℕ → D)

abbrev fC (i : Fin P.n) : XQ D := .chal i (hs i)
abbrev fQ (s : Fin P.maxNonce) : XQ D := .query (hs P.n) s
theorem fC_inj : Function.Injective (P.fC hs) := fun _ _ e => Fin.ext (XQ.chal.inj e).1
theorem fQ_inj : Function.Injective (P.fQ hs) := fun _ _ e => Fin.ext (XQ.query.inj e).2

theorem thenK_mix (h₀ : D) (xs y) {L : TLog St Msg Leaf D X} (hL : P.Fresh hs L) :
    thenK K (P.asm vw st h₀ (tree, fun i => hs i, xs, y)) L =
      (U (Fin P.maxNonce → X)).bind fun y' => thenK K (P.asm vw st h₀ (tree, fun i => hs i, xs, y))
        (strmLog (P.fQ hs) (P.mix y y') ++ (strmLog (P.fC hs) xs ++ L)) := by
  have hk := P.asm_keys vw st h₀ (tree, fun i => hs i, xs, y)
  generalize P.asm vw st h₀ (tree, fun i => hs i, xs, y) = r at hk ⊢
  obtain ⟨_ | π, E⟩ := r
  · exact (PMF.bind_const _ _).symm
  obtain ⟨k1, k2⟩ := hk (by simp)
  have a1 : ∀ i < P.n + 1, at' (fun i : Fin (P.n + 1) => hs i) i = hs i := fun i h => dif_pos h
  rw [show at' (fun i : Fin (P.n + 1) => hs i) P.n = hs P.n from a1 _ (Nat.lt_succ_self _)] at k2
  simp only [thenK, Option.elim]
  rw [← out_run _ (forFin fun s => romOracle.xof (P.fQ hs s)),
    run_streams (P.fQ_inj hs) (fun o => out _ (K π) o.2) fun _ _ _ h => run_ro_same _ _ h]
  congr 1; funext y'
  refine run_ro_same _ _ fun q => ?_
  by_cases hq : ∃ s, q = .inr (P.fQ hs s)
  · obtain ⟨s, rfl⟩ := hq
    rw [get_ent (P.fQ_inj hs), Log.get_append, get_ent (P.fQ_inj hs), fill, Log.get_append, hL.2]
    cases e : Log.get E (.inr (P.fQ hs s)) with
    | some v => rfl
    | none => exact congrArg some (if_neg fun h => k2 s s.2 h e).symm
  push Not at hq
  rw [get_ent_ne _ _ hq, Log.get_append, Log.get_append, get_ent_ne _ _ hq]
  by_cases hc : ∃ i, q = .inr (P.fC hs i)
  · obtain ⟨i, rfl⟩ := hc
    have := k1 i i.2
    rw [a1 _ (by omega)] at this
    obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 this
    rw [e]; rfl
  · push Not at hc
    rw [get_ent_ne _ _ hc]

theorem lazySim_eq {L : TLog St Msg Leaf D X} (hL : P.Fresh hs L) :
    (((P.lazySim vw st tree hs).run (ro (unif _)) L).bind fun o => thenK K o.1 o.2) =
      (ro (unif (Ans St Msg Leaf D X)) (.inl (.init st)) L).bind fun o =>
        (U (Fin P.n → X)).bind fun xs => (U (Fin P.maxNonce → X)).bind fun y =>
          thenK K (P.asm vw st o.1 (tree, fun i => hs i, xs, y)) o.2 := by
  classical
  simp only [lazySim, run_bind, PMF.bind_bind, run_pure, PMF.pure_bind]
  erw [run_ask]
  refine bind_congr_support _ fun o ho => ?_
  have hM : P.Fresh hs o.2 := ⟨fun i hi => (ro_get_ne _ ho (by simp)).trans (hL.1 i hi),
    fun s => (ro_get_ne _ ho (by simp)).trans (hL.2 s)⟩
  obtain ⟨h₀, M⟩ := o
  have inner := fun xs N => run_streams (P.fQ_inj hs)
    (fun o => thenK K (P.asm vw st h₀ (tree, fun i => hs i, xs, o.1)) o.2)
    (fun _ _ _ h => thenK_same K _ h) N
  simp only [inner]
  rw [run_streams (P.fC_inj hs) (fun o => (U (Fin P.maxNonce → X)).bind fun y =>
    thenK K (P.asm vw st h₀ (tree, fun i => hs i, o.1, fill (P.fQ hs) o.2 y))
      (strmLog (P.fQ hs) (fill (P.fQ hs) o.2 y) ++ o.2)) fun _ N N' h => ?_]
  · congr 1; funext xs
    have e1 : fill (P.fC hs) M xs = xs := funext fun i => by rw [fill, hM.1 i i.2]; rfl
    have e2 : ∀ y, fill (P.fQ hs) (strmLog (P.fC hs) xs ++ M) y = y := fun y => funext fun s => by
      rw [fill, get_ent_ne _ _ (by simp), hM.2]; rfl
    simp only [e1, e2]
    rw [U, ← uniform_mix (fun y s => P.Reached y s) fun y y' s => P.reached_mix y y' s]
    congr 1; funext y
    rw [P.thenK_mix vw st K tree hs h₀ xs y hM]
    congr 1; funext y'
    exact congrArg (thenK K · _) (P.asm_mix vw st h₀ _ _ _ y y')
  · congr 1; funext y
    have e : fill (P.fQ hs) N y = fill (P.fQ hs) N' y := funext fun s => by rw [fill, h, fill]
    rw [e]; exact thenK_same K _ (h.append _)

/-- Uniform seeds fail to be fresh for the log `L` with probability at most `L.length / |D|`. -/
theorem pr_not_fresh (L : TLog St Msg Leaf D X) :
    Pr (U (Fin (P.n + 1) → D)) (fun h => ¬ P.Fresh (at' h) L) ≤ L.length / Fintype.card D := by
  induction L with
  | nil => simp [Fresh]
  | cons e L ih =>
    obtain ⟨i, hi, d, hd⟩ : ∃ i < P.n + 1, ∃ d, ∀ h : ℕ → D, h i ≠ d → P.Fresh h L →
        P.Fresh h (e :: L) := by
      rcases e with ⟨q | (⟨i, d⟩ | ⟨d, s⟩), r⟩
      · exact ⟨0, by omega, default, fun h _ f => ⟨fun i hi => (Log.get_cons_ne (by simp) _ _).trans
          (f.1 i hi), fun s => (Log.get_cons_ne (by simp) _ _).trans (f.2 s)⟩⟩
      · refine ⟨min i P.n, by omega, d, fun h hd f => ⟨fun j hj => (Log.get_cons_ne ?_ _ _).trans
          (f.1 j hj), fun s => (Log.get_cons_ne (by simp) _ _).trans (f.2 s)⟩⟩
        intro e
        obtain ⟨rfl, rfl⟩ := XQ.chal.inj (Sum.inr.inj e)
        exact hd (by rw [min_eq_left hj.le])
      · exact ⟨P.n, by omega, d, fun h hd f => ⟨fun j hj => (Log.get_cons_ne (by simp) _ _).trans
          (f.1 j hj), fun s => (Log.get_cons_ne (by simp [hd]) _ _).trans (f.2 s)⟩⟩
    refine (Pr_mono _ (F := fun h => ¬ P.Fresh (at' h) L ∨ at' h i = d) fun h _ hn => ?_).trans
      ((Pr_or _ _ _).trans ?_)
    · by_contra c; push Not at c; exact hn (hd _ c.2 c.1)
    · rw [List.length_cons, Nat.cast_succ, ENNReal.add_div, one_div]
      refine add_le_add ih ?_
      simp only [at', dif_pos hi]
      rw [Pr_U_coord _ (· = d), Pr_U_eq]

end Nizk.Iop
end Sylvanite
