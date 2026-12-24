import GyreHelped.Links.Proof.Places.Twin
import GyreHelped.Engine.Proof.Lazy.Keeps
import Common.Tools.Prog
/-! # A step of a process in the ideal game, with named streams cut -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common GyreHelped.Engine GyreHelped.Engine.Lazy
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

/-- A move of a process, with the streams that it names cut. -/
def cutM : Engine.Move p L → Engine.Move p L
  | .deal n nm => .deal n (cutNamed p nm)
  | .take n nm got => .take n (cutNamed p nm) got
  | mv => mv
theorem stepPlan_cut {k : ℕ} {α : Type} (mk : Marks p k) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    {sent sent' : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)} (c : Plan k Fq α) (mv : Engine.Move p L) (x : Engine.Proc p k)
    (said : Log p) (hs : ∀ a b c', c = .deal a b c' → ∀ nm,
      sent x.dealNamed.length nm ⟨a, b⟩ = sent' x.dealNamed.length (cutNamed p nm) ⟨a, b⟩) :
    (fun y => (y.1, cutProc y.2.1, y.2.2)) <$> stepPlan (Q := Q) (R := R) mk j cv sent c mv x said =
      stepPlan mk j cv sent' c (cutM mv) (cutProc x) said := by
  cases hh : x.halted with
  | true => simp only [stepPlan, hh, show (cutProc x).halted = x.halted from rfl, if_true, map_pure]
  | false =>
    have hh' : (cutProc x).halted = false := hh
    obtain ⟨echo, sealOf, coin, own⟩ := mk
    cases mv <;> cases c <;> simp only [stepPlan, cutM, hh, hh', Bool.false_eq_true, if_false, map_pure, Functor.map_map] <;>
      first
        | rfl
        | (rw [hs _ _ _ rfl]; simp only [cutProc, List.map_append, List.map_cons, List.map_nil, List.length_map, hh])
        | (simp only [cutProc, List.map_append, List.map_cons, List.map_nil, hh]; done)
        | (rw [apply_ite cutProc]; rfl)
        | (cases sealOf <;> first | rfl | (dsimp only; rw [apply_ite cutProc]; rfl))

variable (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
theorem signPlan_cut (x : Engine.Proc p p.κ) : (cutProc x).signPlan E ω = x.signPlan E ω := by
  funext V
  obtain ⟨party, run, task, nonces, pk, dn, cs, tn, got, view, halted⟩ := x
  cases party with
  | inr => rfl
  | inl j =>
    cases nonces with
    | none => rfl
    | some ns => exact ((twin_cut _ ω _).signOn j task (E pk.1) V).symm
theorem signAt_ideal (x : Engine.Proc p p.κ) : (cutProc x).signAt E ω = x.signAt E ω := by
  funext V
  unfold Engine.Proc.signAt
  rw [signPlan_cut]
  rfl
theorem cut_deal {k : ℕ} (x : Engine.Proc p k) (nm : Role p → ℕ → Fq) :
    ({ cutProc x with dealNamed := (cutProc x).dealNamed ++ [cutNamed p nm] } : Engine.Proc p k) =
      cutProc { x with dealNamed := x.dealNamed ++ [nm] } := by
  simp only [cutProc, List.map_append, List.map_cons, List.map_nil]

theorem procStep_batch_cut (plant : Plant p L) (mv : Engine.Move p L) (n : ℕ) {s : Engine.State p L} (ht : Tidy s) :
    (fun r => (r.1, cutState r.2)) <$> Engine.procStep (Q := Q) (R := R) E sl plant ω mv (.inl n) s =
      Engine.procStep E sl plant ω (cutM mv) (.inl n) (cutState s) := by
  unfold Engine.procStep
  simp only [show (cutState s).batches = s.batches.map cutProc from rfl, List.getElem?_map]
  cases hx : s.batches[n]? with
  | none => rfl
  | some x =>
    have few := ht.batches x (List.mem_of_getElem? hx)
    have fit := fit_signPlan E ω x x.view
    simp only [Option.map_some, show (cutProc x).party = x.party from rfl, show (cutProc x).nonces = x.nonces from rfl]
    cases hq : x.party with
    | inr => rfl
    | inl j =>
      cases hn : x.nonces with
      | none => rfl
      | some ns =>
        dsimp only
        rw [signAt_ideal]
        have e := stepPlan_cut (Q := Q) (R := R) { echo := .echo ⟨x.run, x.task, ns⟩, sealOf := none, coin := fun V t => (.inl (⟨x.run, x.task, ns⟩, V), t) } j
          (fun k => (x.held ω (.inl (x.task, ns)) x.view k).2)
          (sent := fun k nm cnt => (List.finRange p.M).map (Deal.sent p.toGeometry cnt
            (Engine.Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) k) j))
          (sent' := fun k nm cnt => (List.finRange p.M).map (Deal.sent p.toGeometry cnt
            (Engine.Proc.streams ω { cutProc x with dealNamed := (cutProc x).dealNamed ++ [nm] } (.inl (x.task, ns)) k) j))
          (x.signAt E ω x.view) mv x s.said fun a b c' hc nm => by
            obtain ⟨ha, hb⟩ := fit.deals hc
            rw [cut_deal]
            exact congrArg (List.map · _) ((twin_cut _ ω _).sent p.κ _ ha hb j)
        rw [stepPlan_reads (x := cutProc x) _ _ _ _ _ (cv' := fun k => ((cutProc x).held ω (.inl (x.task, ns)) x.view k).2)
          (fun v k hc i hi => (twin_cut _ ω x).covers few _ _ (by have := fit.shows hc; exact lt_of_lt_of_le (Nat.add_lt_add_left hi _) this))
          fun _ _ _ _ _ => rfl] at e
        simp only [show (cutProc x).party = x.party from rfl, show (cutProc x).nonces = x.nonces from rfl, hq, hn] at e
        refine Eq.trans ?_ (congrArg (_ <$> ·) e)
        simp only [Functor.map_map, cutState, List.map_set]

variable (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
include hp hs
theorem keyAt_ideal (x : Engine.Proc p 1) (V : List (Input 1)) :
    (x.keyAt E sl ω V).map id trim = ((cutProc x).keyAt E sl ω V).map id trim := (twin_cut _ ω x).keyAt sl hp hs rfl E V
theorem procStep_key_cut (mv : Engine.Move p L) (n : ℕ) {s : Engine.State p L} (ht : Tidy s) :
    (fun r => (r.1, cutState r.2)) <$> Engine.procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω mv (.inr n) s =
      Engine.procStep E sl (fun _ _ _ _ v => v) ω (cutM mv) (.inr n) (cutState s) := by
  cases hx : s.keys[n]? with
  | none =>
    unfold Engine.procStep
    simp only [show (cutState s).keys = s.keys.map cutProc from rfl, List.getElem?_map, hx, Option.map_none, map_pure]
  | some x =>
    have few := ht.keys x (List.mem_of_getElem? hx)
    have hx' : (cutState s).keys[n]? = some (cutProc x) := by
      simp only [show (cutState s).keys = s.keys.map cutProc from rfl, List.getElem?_map, hx, Option.map_some]
    cases hq : x.party with
    | inl j =>
      have e0 := keyAt_ideal E sl ω hp hs x x.view
      have fit := fit_keyPlan E sl ω x x.view
      have e1 : keyPre sl (cutM mv) ((cutProc x).keyAt E sl ω x.view) (cutProc x) j (cutState s) =
          cutState (keyPre sl mv (x.keyAt E sl ω x.view) x j s) := by
        rw [← keyPre_map trim, ← e0, keyPre_map]
        generalize x.keyAt E sl ω x.view = c
        cases c with
        | echo k => cases k <;> cases mv <;> first | rfl | (simp only [keyPre, cutM]; rw [apply_ite cutState]; rfl)
        | _ => cases mv <;> first | rfl | (simp only [keyPre, cutM]; rw [apply_ite cutState]; rfl)
      have e2 : keyLast sl ω (cutM mv) ((cutProc x).keyAt E sl ω x.view) (cutProc x) = keyLast sl ω mv (x.keyAt E sl ω x.view) x := by
        rw [← keyLast_trim, ← e0, keyLast_trim]
        generalize x.keyAt E sl ω x.view = c
        unfold keyLast
        rw [← (twin_cut _ ω x).toHolders sl hp hs]
        cases mv <;> rfl
      rw [procStep_key E sl _ ω mv hx hq, procStep_key E sl _ ω (cutM mv) hx' hq]
      simp only [show (cutProc x).view = x.view from rfl, show (cutProc x).run = x.run from rfl]
      rw [e1, e2, ← stepPlan_map trim (c := (cutProc x).keyAt E sl ω x.view), ← e0, stepPlan_map]
      have e := stepPlan_cut (Q := Q) (R := R) (keyMarks x.run fun _ v => v) j (fun k => (x.held ω (.inr ()) x.view k).2)
        (sent := keySent sl ω x j) (sent' := keySent sl ω (cutProc x) j) (x.keyAt E sl ω x.view) mv x
        (keyPre sl mv (x.keyAt E sl ω x.view) x j s).said fun a b c' hc nm => by
          obtain ⟨ha, hb⟩ := fit.deals hc
          unfold keySent
          dsimp only
          rw [cut_deal, ← (twin_cut _ ω _).formsSent sl hp hs rfl]
          split
          · rfl
          · exact congrArg (List.map · _) ((twin_cut _ ω _).sent 1 _ ha hb j)
      rw [stepPlan_reads (x := cutProc x) _ _ _ _ _ (cv' := fun k => ((cutProc x).held ω (.inr ()) x.view k).2)
        (fun v k hc i hi => (twin_cut _ ω x).covers few _ _ (by have := fit.shows hc; exact lt_of_lt_of_le (Nat.add_lt_add_left hi _) this))
        fun _ _ _ _ _ => rfl] at e
      refine Eq.trans ?_ (congrArg (_ <$> ·) e)
      simp only [Functor.map_map, cutState, List.map_set]
    | inr i =>
      unfold Engine.procStep
      simp only [hx, hx', hq, show (cutProc x).party = x.party from rfl]
      cases mv <;> try rfl
      rename_i m nm
      simp only [cutM, map_pure, show (cutProc x).halted = x.halted from rfl,
        show (cutProc x).dealNamed = x.dealNamed.map (cutNamed p) from rfl, List.map_eq_nil_iff]
      split_ifs
      · have e := (twin_cut (.inr ()) ω { x with dealNamed := [nm] }).formsSent sl hp hs rfl
        simp only [hq] at e
        simp only [e, cutState, List.map_set, cutProc, List.map_cons, List.map_nil]
      · rfl
theorem procStep_cut (mv : Engine.Move p L) (n : PId) {s : Engine.State p L} (ht : Tidy s) :
    (fun r => (r.1, cutState r.2)) <$> Engine.procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω mv n s =
      Engine.procStep E sl (fun _ _ _ _ v => v) ω (cutM mv) n (cutState s) := by
  cases n
  exacts [procStep_batch_cut E sl ω _ mv _ ht, procStep_key_cut E sl ω hp hs mv _ ht]
end GyreHelped.Links.Places
