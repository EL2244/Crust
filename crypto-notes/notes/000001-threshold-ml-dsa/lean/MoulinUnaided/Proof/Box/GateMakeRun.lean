import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Box.GateRun
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} (O : Table)

def simMake (m : Sim G) (N : Named G) (h : Party G) (o : KeygenOut G (Sh G)) (v : Moved) (b : Bool × Bool) (Tz : Vec 6 Moulin.Fp) (A : Mat)
    (u : Fin 21 → Moulin.Fp) (ψ : Fin 127 → Fin 21 → Fq) : Firsts G × Sim G :=
  let P := G.on N.ρ
  let z := o.move.map (stand P h); let w (x : Option (Party G)) : Auth Moulin.Fp := fun p => o.deal.holds P N.off x (.inl p) + o.Δ p
  let out := m.s.addKeygen N.ρ N.rid (m.s.Fair N (o.deal.holds P N.off))
    (fun j => (w (some j) + curve Moulin.Fp N.ρ (-w none) 0 j, N.simQ P h v ψ j))
    (fun j => if j = h then (z.aim v 0 u, (o.tee.map (stand P h)).aim A b Tz)
      else (o.move.map (share P j), o.tee.map (share P j)))
    fun j => if j = h then z.first (Least P h) v 0 u else (o.move.map (share P j)).sent (Least P j) (N.loose.wide j)
  (out.1, { m with
    s := out.2, told := update m.told m.s.runs.length ⟨0, v.ω, z.told v u, elem ![bitVals b 0, bitVals b 1, 0], Tz⟩ })
def newKey (cls : Moulin.Proof.Class) (e : Signs) : Box.KeyState := ⟨cls, keyOf e, [], none, none, ⟨[], []⟩⟩
abbrev OwnM := (Fin 21 → Moulin.Fp) × (Fin 127 → Fin 21 → Fq)
def bothMake (D : Duo G) (N : Named G) (h : Party G) (o : KeygenOut G (Sh G)) (e : Signs) (wm : Vec 5 ℤ) (ω : Omega)
    (wb : Fin 21 → ℤ) (qm : Moulin.Proof.Quotient) (x : OwnM) : Firsts G × Duo G :=
  let v := shows O (keyOf e) N.rid wm ω wb; let A := O (.a (rhoOf ω)); let k := newKey (G.cls N.ρ) e
  let out := simMake D.1 N h o v (Moulin.Proof.bits (G.cls N.ρ).row (keyOf e)) (opened A (keyOf e) qm) A x.1 x.2
  (out.1, out.2, (D.2 ++ [k]).set D.1.s.made (afterOpen O (afterMove k 0 N.rid v) ω qm))
variable {O} {D : Duo G} {s : State G} {N : Named G} {h : Party G} {o : KeygenOut G (Sh G)}
theorem canMake_some (hc : s.canKeygen N = some (h, o)) : lead (G.on N.ρ) = some h ∧ N.x.out (keygen G N.ρ N.g) = some o ∧
    s.made < G.R ∧ N.Fits (G.on N.ρ) (keygen G N.ρ N.g) (·.deal) N.x := by
  simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at hc
  obtain ⟨_, h1, _, h2, ⟨h3, h4, -⟩, rfl, rfl⟩ := hc
  exact ⟨h1, h2, h3, h4⟩
theorem both_make (f : D.Facts O) (hc : D.1.s.canKeygen N = some (h, o)) (F : Firsts G × Duo G → ℝ≥0∞) :
    avg (fixed O (both (.keygen N) D)) F = avg (unif Signs) fun e => avg wideM fun wm => avg (unif Omega) fun ω =>
      avg wideB fun wb => avg (unif Moulin.Proof.Quotient) fun qm => avg (unif OwnM) fun x => F (bothMake O D N h o e wm ω wb qm x) := by
  have h1 : D.2.length = D.1.s.made := f.counts.1
  rw [both_eq, Sim.judged, Sim.make, hc]
  dsimp only
  rw [run_bind, run_key O _ (h1.trans_lt (canMake_some hc).2.2.1)]
  refine congrArg _ (funext fun e => ?_)
  have h2 : D.1.s.made < (D.2 ++ [newKey (G.cls N.ρ) e]).length := by simp [h1]
  have h3 : D.2 ++ [newKey (G.cls N.ρ) e] = (D.2 ++ [newKey (G.cls N.ρ) e]).set D.1.s.made (newKey (G.cls N.ρ) e) := by
    simp [← h1]
  change run O _ _ (D.2 ++ [newKey (G.cls N.ρ) e]) _ = _
  rw [h3, run_bind, run_moveIn O _ h2 _ rfl (Nat.zero_le _) (.inl rfl)]
  refine congrArg _ (funext fun wm => congrArg _ (funext fun ω => congrArg _ (funext fun wb => ?_)))
  rw [run_bind, run_opens O _ h2 (afterMove_lookup rfl _ _) rfl rfl]
  refine congrArg _ (funext fun qm => ?_)
  dsimp only
  rw [run_bind, run_ora, run_bind, run_sample]
  exact congrArg _ (funext fun x => run_pure O _ _ _)
theorem both_make_none (hc : D.1.s.canKeygen N = none) (F : Firsts G × Duo G → ℝ≥0∞) :
    avg (fixed O (both (.keygen N) D)) F = F (none, D) := by
  rw [both_eq, Sim.judged, Sim.make, hc]
  exact run_pure O _ _ _

def realMake (s : State G) (N : Named G) (o : KeygenOut G (Sh G)) (a : (Party G → Auth Moulin.Fp) × (Party G → Conversion Moulin.Fp × Image Moulin.Fp))
    (x : (Party G → Mv ℤ) × (Party G → Party G → Mv Fq)) : Firsts G × State G := let P := G.on N.ρ
  s.addKeygen N.ρ N.rid (s.Fair N (o.deal.holds P N.off)) (fun j => (a.1 j, ∑ i ∈ P, x.2 i j + N.offq j)) a.2
    fun j => (a.2 j).1.sent (Least P j) (x.1 j)
def loosed (N : Named G) (h : Party G) (wm : Vec 5 ℤ) (wb : Fin 21 → ℤ) (ψ : Fin 127 → Mv Fq) :
    (Party G → Mv ℤ) × (Party G → Party G → Mv Fq) :=
  (update N.loose.wide h (wm, wb), fun j i => N.loose.at (G.t N.ρ) j (some i) +
    if j = h then curve Fq N.ρ (Mv.modq (wm, wb) - (N.loose.wide h).modq) ψ i else 0)
theorem mean_loose (hL : WideGives) (hG : G.Ok) (N : Named G) (h : Party G)
    (F : (Party G → Mv ℤ) × (Party G → Party G → Mv Fq) → ℝ≥0∞) :
    avg (N.loose.redraw h N.ρ) (fun x => F (x.wide, fun j i => x.at (G.t N.ρ) j (some i))) =
      avg wideM fun wm => avg wideB fun wb => avg (unif (Fin 127 → Mv Fq)) fun ψ => F (loosed N h wm wb ψ) := by
  have := congrArg (avg · F) (hL G N.loose h N.ρ hG)
  simp only [mean_map, mean_bind', mean_pure'] at this
  exact this
abbrev FreeM := Signs × Moulin.Proof.Quotient × (Fin 3 → Moulin.Fp) × (Fin 127 → Auth Moulin.Fp) × Moving × Moulin.F × (Fin 256 × Fin 2 → Moulin.F)
def drawnMake (N : Named G) (h : Party G) (o : KeygenOut G (Sh G)) (x : FreeM) : (Party G → Auth Moulin.Fp) × (Party G → Conversion Moulin.Fp × Image Moulin.Fp) :=
  let P := G.on N.ρ; let r := (G.cls N.ρ).row; let s := keyOf x.1; let u := o.deal.holds P N.off; let y := x.2.2.2.2
  (fun j => (fun p => u (some j) (.inl p) + o.Δ p) +
      curve Moulin.Fp N.ρ (whole r s x.2.2.1 - fun p => u none (.inl p) + o.Δ p) x.2.2.2.1 j,
    fun j => if j = h then ((o.move.map (stand P h)).plus (modP s).1 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2,
      (o.tee.map (stand P h)).plus r s x.2.1 y.2.1 y.2.2) else (o.move.map (share P j), o.tee.map (share P j)))
theorem answer_make (hM : KeygenGives) (hL : WideGives) (hG : G.Ok) (hc : s.canKeygen N = some (h, o))
    (F : Firsts G × State G → ℝ≥0∞) : avg (fixed O (answer (.keygen N) s)) F = avg (unif FreeM) fun x =>
      avg wideM fun wm => avg wideB fun wb => avg (unif (Fin 127 → Mv Fq)) fun ψ =>
        F (realMake s N o (drawnMake N h o x) (loosed N h wm wb ψ)) := by
  obtain ⟨h1, h2, -, h4⟩ := canMake_some hc
  have := congrArg (avg · fun a => avg wideM fun wm => avg wideB fun wb => avg (unif (Fin 127 → Mv Fq)) fun ψ =>
    F (realMake s N o a (loosed N h wm wb ψ))) (hM G N h o hG (lead_mem h1) h2 h4)
  rw [mean_map, mean_map] at this
  rw [answer, hc]
  dsimp only
  rw [at_bind, at_sample]
  refine Eq.trans (congrArg _ (funext fun o' => ?_)) this
  rw [at_bind, at_sample]
  simp only [at_pure]
  exact mean_loose hL hG N h fun x => F (realMake s N o (fun j p => o'.deal.holds (G.on N.ρ) N.off (some j) (.inl p) + o'.Δ p,
    fun j => (o'.move.map (share (G.on N.ρ) j), o'.tee.map (share (G.on N.ρ) j))) x)
theorem answer_make_none (hc : s.canKeygen N = none) (F : Firsts G × State G → ℝ≥0∞) :
    avg (fixed O (answer (.keygen N) s)) F = F (none, s) := by
  rw [answer, hc]
  exact at_pure O _ _
end MoulinUnaided.Box.Gate
