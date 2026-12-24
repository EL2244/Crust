import Common.Hops.Proof.Eval
import Rime.Mldsa87.Proof.EndStopFirst
import Rime.Mldsa87.Proof.EndStopRare
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Box (head Named)
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] {α β : Type}

def viewOf (d : Data ρ) (mu : Dig) (sv : Seed ρ) : View ρ :=
  ⟨fun _ => none, fun k => (sv k).1, fun k => ptAt d mu sv k⟩
variable (O : Opener ρ Cn)
def peekRest (stop : Bool) (a : Addr ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (s : State ρ T) (sv : Seed ρ) :
    X ρ T Cn (Option (Option (Fin ρ.K → Bool × Option (Vec 7 Fq))) × State ρ T) := do
  let v := viewOf d mu sv
  let fail ← sample (each ρ.K fun _ => Constants.coin O.φ)
  let mark (r : Option Dig) := update s.used tk (update (s.used tk) i (some r))
  if i = d.a.lead ∧ ∃ k, (v.r k).elim (fail k) (·.2.isNone) then pure (some none, { s with used := mark none }) else do
    let p ← each ρ.K fun k => Stamped.pick (fun y => cell (.f y)) ρ.filt (v.x k)
    let β ← cell (.coins a)
    let out (k : Fin ρ.K) : Prop := (p k).isSome ∧ d.All β k ∧ ∀ j ∈ d.a.H, mark (some mu) tk j = some (some mu)
    if stop ∧ ∃ k, out k ∧ ¬ v.Lone k then pure (none, { s with lost := true }) else do
      let z ← sample (each ρ.K fun k => ((p k).filter fun _ => out k).elim (pure none) fun y =>
        (fun Z => some (modq Z.1 + scale y.c ((ρ.L : Fq)⁻¹ • modq d.a.e.1))) <$> d.law O k (v.u k) y.c)
      pure (some (some fun k => ((p k).isSome && heads ρ (β k i), z k)),
        { s with used := mark (some mu), given := ((List.finRange ρ.K).filter (out ·)).map v.x ++ s.given })
def peekP (stop : Bool) (a : Addr ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (s : State ρ T) :
    X ρ T Cn (Option (Option (Fin ρ.K → Bool × Option (Vec 7 Fq))) × State ρ T) := do
  if Named tk mu (← cell (.gm (head mu))) then cell (.seed a) >>= fun sv => peekRest O stop a d tk mu i s sv
  else pure (none, s)
variable {O}
omit [Fintype Cn] [Nonempty Cn] in
theorem hidden_not {m : Mode} (hm : m ≠ .planted) (d : Data ρ) (tk : Fin T) (mu : Dig) :
    hidden (Cn := Cn) m d tk mu = pure none := by simp [hidden, hm]
theorem each_const {Q : Type} {R : Q → Type} {n : ℕ} (f : Fin n → α) :
    (each n fun i => (pure (f i) : Prog Q R α)) = pure f := by
  induction n with
  | zero => simp only [each]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [each]; rw [ih fun i => f i.succ]
    exact congrArg Prog.ret (Fin.cons_self_tail f)
omit [Fintype Cn] [Nonempty Cn] in
theorem view_not {m : Mode} (hm : m ≠ .planted) (d : Data ρ) (tk : Fin T) (mu : Dig) :
    view O m d tk mu = (viewOf d mu) <$> cell (.seed (addr m d tk mu)) := by
  unfold view
  rw [hidden_not hm]
  show (cell _ >>= fun sv => each ρ.K (fun _ => pure none) >>= _) = _
  rw [each_const (fun _ => (none : Option (Digits ρ × Option Pair)))]
  rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem read_not {m : Mode} (hm : m ≠ .planted) (σ : Slots ρ T) (y : Bytes) : read O m σ y = cell (.f y) := by
  simp [read, hm]
omit [Fintype Cn] [Nonempty Cn] in
theorem answer_peek {m : Mode} (hm : m ≠ .planted) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (s : State ρ T) :
    answer O m (.peek tk mu i) s = match s.slots tk with
      | some d => if ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none then
          peekP O (decide (m ≠ .first)) (addr m d tk mu) d tk mu i s else pure (none, s)
      | none => pure (none, s) := by
  have hr : read O m s.slots = fun y => cell (.f y) := funext (read_not hm _)
  simp only [answer, peekP, peekRest, view_not hm, hr, hm, if_false, decide_eq_true_eq, bind_map_left]
  rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem peekP_route (σ : Slots ρ T) (b : Bool) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (s : State ρ T) :
    (peekP O b (none, tk, mu) d tk mu i s).via (route σ) = peekP O b (σ tk, tk, mu) d tk mu i s := by
  simp only [peekP, peekRest, Hop.via_bind, Hop.via_pure, Keygen.via_ite, Keygen.via_each, Keygen.via_sample, cell,
    Keygen.via_call]
  rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem reading_route (σ : Slots ρ T) (x : Call ρ T) (hx : x.isOra) :
    (reading O .first σ x).via (route σ) = reading O .plain σ x := by
  cases x <;> simp [Call.isOra] at hx
  · simp only [reading, read_not (show Mode.first ≠ .planted by decide), read_not (show Mode.plain ≠ .planted by decide)]
    exact Keygen.via_call _ _
  · exact Keygen.via_call _ _
  · rename_i tk mu k
    show Prog.via (route σ) ((σ tk).elim _ _) = (σ tk).elim _ _
    cases e : σ tk with
    | none => rfl
    | some d =>
      simp only [Option.elim, hidden_not (show Mode.first ≠ .planted by decide), hidden_not (show Mode.plain ≠ .planted by decide),
        Hop.via_bind, Hop.via_pure, cell, Keygen.via_call, route, addr, pure_bind, opened_none]
      rw [e]; rfl
  · rename_i tk mu k
    show Prog.via (route σ) ((σ tk).elim _ _) = (σ tk).elim _ _
    cases e : σ tk with
    | none => rfl
    | some d =>
      simp only [Option.elim, Hop.via_map, cell, Keygen.via_call, route, addr]
      rw [e]; rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem peekRest_lone (a : Addr ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (s : State ρ T) (sv : Seed ρ)
    (h : ∀ k, (viewOf d mu sv).Lone k) : peekRest O true a d tk mu i s sv = peekRest O false a d tk mu i s sv := by
  simp only [peekRest, h, not_true_eq_false, and_false, exists_false, Bool.false_eq_true]
theorem lone_of (d : Data ρ) (mu : Dig) (sv : Seed ρ) (good : Lemmas.OneRound.Lat.Good ρ.V d.A) (h : ¬ Shared d mu sv) :
    ∀ k, (viewOf d mu sv).Lone k := fun k j e => by
  by_contra ne
  exact h ⟨good, j, k, ne, e⟩
end Rime.Mldsa87.Ideal.Stopping
