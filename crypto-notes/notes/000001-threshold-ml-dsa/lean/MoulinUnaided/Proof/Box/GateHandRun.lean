import MoulinUnaided.Proof.Box.GateGrow
import MoulinUnaided.Proof.Box.GateMakeRun
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} (O : Table)

abbrev OwnH := Auth Fp × (Fin 21 → Fp) × (Fin 127 → Fin 21 → Fq)
def simHand (m : Sim G) (P : Finset (Party G)) (key : StoredShare) (N : Named G) (h : Party G) (o : ReshareOut G (Sh G)) (v : Moved)
    (π : Streams G (Auth Fp)) (x : OwnH) : Firsts G × Sim G :=
  let z := o.move.map (stand P h); let e := o.entry.map (stand P h)
  let w (x : Option (Party G)) : Auth Fp := fun p => o.deal.holds P N.off x (.inl p)
  let out := m.s.addReshare P key N.ρ N.rid (m.s.Fair N (o.deal.holds P N.off)) π
    (fun j => (w (some j) + curve Fp N.ρ (-x.1 - w none) 0 j, N.simQ P h v x.2.2 j))
    (fun j => if j = h then (⟨e.k - x.1, e.key⟩, z.aim v x.1.v.s.1 x.2.1) else (o.entry.map (share P j), o.move.map (share P j)))
    fun j => if j = h then z.first (Least P h) v x.1.v.s.1 x.2.1 else (o.move.map (share P j)).sent (Least P j) (N.loose.wide j)
  (out.1, { m with s := out.2, told := update m.told m.s.runs.length ⟨x.1, v.ω, z.told v x.2.1, 0, 0⟩ })
def bothHand (D : Duo G) (P : Finset (Party G)) (key : StoredShare) (N : Named G) (h : Party G) (o : ReshareOut G (Sh G)) (wm : Vec 5 ℤ)
    (ω : Omega) (wb : Fin 21 → ℤ) (π : Streams G (Auth Fp)) (x : OwnH) : Firsts G × Duo G :=
  let k := D.holder key.of; let v := shows O k.s N.rid wm ω wb
  let out := simHand D.1 P key N h o v π x
  (out.1, out.2, D.2.set key.of (afterMove k (D.1.s.runs.length + 1) N.rid v))
variable {O} {D : Duo G} {s : State G} {P : Finset (Party G)} {key : StoredShare} {N : Named G} {h : Party G} {o : ReshareOut G (Sh G)}
theorem canHand_some (hc : s.canReshare P key N = some (h, o)) : lead P = some h ∧ N.x.out (reshare G N.ρ N.g) = some o ∧
    s.reshares < G.Rh ∧ s.Takes P key ∧ G.cls N.ρ = G.cls key.home ∧ N.Fits P (reshare G N.ρ N.g) (·.deal) N.x := by
  simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at hc
  obtain ⟨_, h1, _, h2, ⟨h3, h4, -, h5, h6, -⟩, rfl, rfl⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6⟩
theorem has_key (f : D.Facts O) (h1 : lead P = some h) (h2 : D.1.s.Takes P key) : D.Has O key :=
  f.recs (h, key) (h2.2.2 h (lead_mem h1))
theorem both_hand (f : D.Facts O) (hc : D.1.s.canReshare P key N = some (h, o)) (F : Firsts G × Duo G → ℝ≥0∞) :
    avg (fixed O (both (.reshare P key N) D)) F = avg wideM fun wm => avg (unif Omega) fun ω => avg wideB fun wb =>
      avg (unif (Streams G (Auth Fp))) fun π => avg (unif OwnH) fun x => F (bothHand O D P key N h o wm ω wb π x) := by
  obtain ⟨h1, -, h2, h3, -⟩ := canHand_some hc
  have hk := has_key f h1 h3
  obtain ⟨-, -, k1, k2, -⟩ := f.keys _ (holder_mem D hk.lt)
  rw [both_eq, Sim.judged, Sim.reshare, hc]
  dsimp only
  rw [run_bind, ← set_holder D hk.lt, run_moveIn O _ hk.lt _ (lookup_none fun x hx => by have := k1 x hx; omega)
    (by change _ ≤ G.Rh; omega) (.inr (by rw [hk.live]; rfl))]
  refine congrArg _ (funext fun wm => congrArg _ (funext fun ω => congrArg _ (funext fun wb => ?_)))
  rw [run_bind, run_sample]
  refine congrArg _ (funext fun π => ?_)
  rw [run_bind, run_sample]
  exact congrArg _ (funext fun x => run_pure O _ _ _)
theorem both_hand_none (hc : D.1.s.canReshare P key N = none) (F : Firsts G × Duo G → ℝ≥0∞) :
    avg (fixed O (both (.reshare P key N) D)) F = F (none, D) := by
  rw [both_eq, Sim.judged, Sim.reshare, hc]
  exact run_pure O _ _ _

def realHand (s : State G) (P : Finset (Party G)) (key : StoredShare) (N : Named G) (o : ReshareOut G (Sh G))
    (a : (Party G → Auth Fp) × (Party G → Loading Fp × Conversion Fp)) (x : (Party G → Mv ℤ) × (Party G → Party G → Mv Fq))
    (π : Streams G (Auth Fp)) : Firsts G × State G :=
  s.addReshare P key N.ρ N.rid (s.Fair N (o.deal.holds P N.off)) π (fun j => (a.1 j, ∑ i ∈ P, x.2 i j + N.offq j)) a.2
    fun j => (a.2 j).2.sent (Least P j) (x.1 j)
abbrev FreeH := Auth Fp × (Fin 982 → Moulin.F) × (Fin 127 → Auth Fp) × Moving
def drawnHand (P : Finset (Party G)) (N : Named G) (h : Party G) (o : ReshareOut G (Sh G)) (x : FreeH) :
    (Party G → Auth Fp) × (Party G → Loading Fp × Conversion Fp) := let u := o.deal.holds P N.off; let y := x.2.2.2
  (fun j => (fun p => u (some j) (.inl p)) + curve Fp N.ρ (x.1 - fun p => u none (.inl p)) x.2.2.1 j,
    fun j => if j = h then ((o.entry.map (stand P h)).plus x.1 x.2.1,
      (o.move.map (stand P h)).plus x.1.v.s.1 y.1 y.2.1 y.2.2.1 y.2.2.2) else (o.entry.map (share P j), o.move.map (share P j)))
theorem answer_hand (hH : ReshareGives) (hL : WideGives) (hG : G.Ok) (hc : s.canReshare P key N = some (h, o))
    (F : Firsts G × State G → ℝ≥0∞) : avg (fixed O (answer (.reshare P key N) s)) F = avg (unif FreeH) fun x =>
      avg wideM fun wm => avg wideB fun wb => avg (unif (Fin 127 → Mv Fq)) fun ψ => avg (unif (Streams G (Auth Fp))) fun π =>
        F (realHand s P key N o (drawnHand P N h o x) (loosed N h wm wb ψ) π) := by
  obtain ⟨h1, h2, -, -, -, h4⟩ := canHand_some hc
  have := congrArg (avg · fun a => avg wideM fun wm => avg wideB fun wb => avg (unif (Fin 127 → Mv Fq)) fun ψ =>
    avg (unif (Streams G (Auth Fp))) fun π => F (realHand s P key N o a (loosed N h wm wb ψ) π))
    (hH G N P h o hG (mem_sdiff.1 (lead_mem h1)).1 h2 h4)
  rw [mean_map, mean_map] at this
  rw [answer, hc]
  dsimp only
  rw [at_bind, at_sample]
  refine Eq.trans (congrArg _ (funext fun o' => ?_)) this
  rw [at_bind, at_sample]
  simp only [at_bind, at_sample, at_pure]
  exact mean_loose hL hG N h fun x => avg (unif (Streams G (Auth Fp))) fun π => F (realHand s P key N o
    (fun j p => o'.deal.holds P N.off (some j) (.inl p), fun j => (o'.entry.map (share P j), o'.move.map (share P j))) x π)
theorem answer_hand_none (hc : s.canReshare P key N = none) (F : Firsts G × State G → ℝ≥0∞) :
    avg (fixed O (answer (.reshare P key N) s)) F = F (none, s) := by
  rw [answer, hc]
  exact at_pure O _ _
end MoulinUnaided.Box.Gate
