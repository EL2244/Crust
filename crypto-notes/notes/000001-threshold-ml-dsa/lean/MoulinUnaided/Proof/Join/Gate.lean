import MoulinUnaided.Proof.Join.Boxed
import MoulinUnaided.Proof.Join.Split
open _root_.Common Moulin Moulin.Engine MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Join
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Layout
open Moulin.Engine (prior Tossed Fair)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {β γ δ : Type} {a : Account (eng G)} {u : Secrets} {out : Results}
  (w : State G × Tossed (eng G)) (T : Tab Ora.Ans) (rid : Dig)

attribute [local irreducible] script placing
abbrev run (p : X β) (T : Tab Ora.Ans) : PMF (β × Tab Ora.Ans) := lazyT Ora.law p T
theorem run_sample (p : PMF β) (k : β → X γ) : run (sample p >>= k) T = p.bind fun b => run (k b) T := rfl
theorem bind_of_map {μ : PMF β} {ν : PMF γ} {f : β → δ} {g : γ → δ} (h : μ.map f = ν.map g) {ε : Type} (k : δ → PMF ε) :
    (μ.bind fun b => k (f b)) = ν.bind fun c => k (g c) := (PMF.bind_map μ f k).symm.trans (h ▸ PMF.bind_map ν g k)
theorem bind_through (μ : PMF β) (f : β → γ) (k : γ → PMF δ) : (μ.bind fun b => k (f b)) = (μ.map f).bind k :=
  (PMF.bind_map μ f k).symm
def back (r : Firsts G × State G) : Firsts G × State G × Tossed (eng G) := (r.1, { r.2 with tosses := w.1.tosses }, w.2)
def beside (r : Firsts G × State G) : Firsts G × State G × Tossed (eng G) := (r.1, r.2, w.2)
theorem back_made (ρ rid f h o t) : back w ((synced w).addKeygen ρ rid f h o t) = beside w (w.1.addKeygen ρ rid f h o t) := rfl
theorem back_batch (P key A π π' o t) :
    back w ((synced w).addBatch P key A π π' o t) = beside w (w.1.addBatch P key A π π' o t) := rfl
theorem back_hand (P key ρ rid f π h o t) :
    back w ((synced w).addReshare P key ρ rid f π h o t) = beside w (w.1.addReshare P key ρ rid f π h o t) := rfl
theorem answer_gate : answer (.gate rid a u out) w = back w <$> (translate (.gate rid a u out)).serve Box.answer (synced w) := rfl
theorem fair_up {ρ g v} (h : Fair w.2 ρ g v) (N : Named G) (hρ : N.ρ = ρ) (hg : N.g = upCoin g) :
    (synced w).Fair N (upPoints v) = True := by
  obtain ⟨z, hz, h0, h1⟩ := h
  refine eq_true ⟨upPoints z, List.mem_map.2 ⟨_, hz, by rw [hρ, hg]⟩, congrArg (fun y : Engine.Dealt => upPlaces y.1) h0, fun i hi => ?_⟩
  exact congrArg (fun y : Engine.Dealt => upPlaces y.1) (h1 i (hρ ▸ hi))
def entered (e : Entered G) : X (Firsts G × State G × Tossed (eng G)) := beside w <$> enter rid e w.1
variable (hp : Passed G placing a u out) (hh : lead a.t.old = some a.h) (ht : Takes a.t w.1)
include hp hh ht
theorem gate_make (hM : KeygenOnEngine) {ρ} (hk : a.t.kind = .make ρ) (hf : ∀ ρ ∈ a.t.to, Fair w.2 ρ a.last.g (a.points u)) :
    run (answer (.gate rid a u out) w) T =
      (Common.given prior (a.Agrees u)).bind fun u' => run (entered w rid (a.entry u' out)) T := by
  have hto : a.t.to = some ρ := by rw [Task.to, hk]
  have hold : a.t.old = G.on ρ := by rw [Task.old, hk]; rfl
  obtain ⟨o, h1, h2, h3, h4, h5⟩ := hM G placing a u out ρ rid hp hk
  set x := script a u out (placing (kindOf a.t)) with hx
  have hs : w.1.made < G.R := by rw [Takes, hk] at ht; exact ht
  have hc : (synced w).canKeygen (named a u ρ rid x) = some (a.h, o) := by
    rw [hold] at hh
    simp only [State.canKeygen, show (named a u ρ rid x).ρ = ρ from rfl, show (named a u ρ rid x).x = x from rfl, hh, h1,
      Option.bind_eq_bind, Option.bind_some]
    exact if_pos ⟨hs, h2, h3⟩
  let k (z : ((Box.Party G → Auth Fp) × (Box.Party G → Conversion Fp × Image Fp)) × WideInputs G) := PMF.pure
    (beside w (w.1.addKeygen ρ rid True
      (fun j => (z.1.1 j, (named a u ρ rid x).heldQ (G.on ρ) z.2 j)) z.1.2 fun j => (z.1.2 j).1.sent (Least (G.on ρ) j) (z.2.wide j)), T)
  have e1 (u') : run (entered w rid (a.entry u' out)) T = k (madeOf (a.entry u' out), looseOf a u') := by
    rw [entered, enter, if_pos (show Takes (a.entry u' out).t w.1 from ht), show (a.entry u' out).t.kind = _ from hk]
    simp only [k, ← hold, heldQ_eq hp.setup hto hp.hub]
    rfl
  rw [funext e1, bind_through _ (fun u' => (madeOf (a.entry u' out), looseOf a u')) k,
    keying_law hp.keeps hp.setup hto _ fun ω y => (entry_modP (u := (ω.1, ω.2, y)) (u' := put u ω) rfl rfl out).1, ← h5,
    answer_gate, translate, ← hx, hk]
  dsimp only
  rw [serve_call, Box.answer, hc]
  dsimp only
  rw [show (named a u ρ rid x).ρ = ρ from rfl, h4, fair_up w (hf ρ hto) _ rfl rfl, PMF.bind_bind, PMF.bind_map, _root_.map_bind, run_sample]
  refine congrArg _ (funext fun o' => ?_)
  rw [Function.comp_apply, PMF.bind_map]
  simp only [_root_.map_bind, map_pure, back_made, run_sample]
  rfl
theorem gate_batch (hB : BatchOnEngine) {P home no K} (hk : a.t.kind = .batch P home no K) :
    run (answer (.gate rid a u out) w) T =
      (Common.given prior (a.Agrees u)).bind fun u' => run (entered w rid (a.entry u' out)) T := by
  have hto : a.t.to = none := by rw [Task.to, hk]
  have hold : a.t.old = P := by rw [Task.old, hk]
  obtain ⟨o, h1, h2, h5⟩ := hB G placing a u out P home no K hp hk
  set x := script a u out (placing (kindOf a.t)) with hx
  have hs := ht
  rw [Takes, hk] at hs
  obtain ⟨rfl, s1, s2, s3, s4, s5⟩ := hs
  have hc : (synced w).canBatch P (recOf no) (K / 4) x = some (a.h, o) := by
    rw [hold] at hh
    simp only [State.canBatch, hh, h1, Option.bind_eq_bind, Option.bind_some]
    exact if_pos ⟨s1, s2, s3, s4, s5, h2⟩
  let k (z : Box.Party G → Batch Fp) := run (beside w <$> do
    let A ← call (Ora.a (recOf no).rho); let (π, π') ← sample (unif _); let dth ← sample (dithers G (G.cls (recOf no).home).row)
    pure (w.1.addBatch P (recOf no) A π π' z fun j i y => y.third (G.cls (recOf no).home).row A (dth j i))) T
  have e1 (u') : run (entered w rid (a.entry u' out)) T = k (batchOf (K / 4) (a.entry u' out)) := by
    rw [entered, enter, if_pos (show Takes (a.entry u' out).t w.1 from ht), show (a.entry u' out).t.kind = _ from hk]
  rw [funext e1, bind_of_map ((batch_law hp.keeps hto (fun u' => batchOf (K / 4) (a.entry u' out)) fun ω y => (entry_modP (u := (ω.1, ω.2, y)) (u' := put u ω) rfl rfl out).2.2 _).trans h5.symm) k,
    answer_gate, translate, ← hx, hk]
  dsimp only
  rw [if_pos rfl, serve_call, Box.answer, hc]
  dsimp only
  rw [_root_.map_bind, run_sample]
  refine congrArg _ (funext fun o' => congrArg (run · T) ?_)
  simp only [_root_.map_bind, map_pure, back_batch]
theorem gate_hand (hH : ReshareOnEngine) {P home no ρ} (hk : a.t.kind = .hand P home no ρ)
    (hf : ∀ ρ ∈ a.t.to, Fair w.2 ρ a.last.g (a.points u)) : run (answer (.gate rid a u out) w) T =
      (Common.given prior (a.Agrees u)).bind fun u' => run (entered w rid (a.entry u' out)) T := by
  have hto : a.t.to = some ρ := by rw [Task.to, hk]
  have hold : a.t.old = P := by rw [Task.old, hk]
  obtain ⟨o, h1, h2, h3, h4, h5⟩ := hH G placing a u out P home no ρ rid hp hk
  set x := script a u out (placing (kindOf a.t)) with hx
  have hs := ht
  rw [Takes, hk] at hs
  obtain ⟨rfl, s1, s2, s3, s4⟩ := hs
  have hc : (synced w).canReshare P (recOf no) (named a u ρ rid x) = some (a.h, o) := by
    rw [hold] at hh
    simp only [State.canReshare, show (named a u ρ rid x).ρ = ρ from rfl, show (named a u ρ rid x).x = x from rfl, hh, h1,
      Option.bind_eq_bind, Option.bind_some]
    exact if_pos ⟨s1, s2, s3, s4, h2, h3⟩
  let k (z : ((Box.Party G → Auth Fp) × (Box.Party G → Loading Fp × Conversion Fp)) × WideInputs G) := (unif (Streams G (Auth Fp))).bind fun π => PMF.pure
    (beside w (w.1.addReshare P (recOf no) ρ rid True π
      (fun j => (z.1.1 j, (named a u ρ rid x).heldQ P z.2 j)) z.1.2 fun j => (z.1.2 j).2.sent (Least P j) (z.2.wide j)), T)
  have e1 (u') : run (entered w rid (a.entry u' out)) T = k (reshareOf (a.entry u' out), looseOf a u') := by
    rw [entered, enter, if_pos (show Takes (a.entry u' out).t w.1 from ht), show (a.entry u' out).t.kind = _ from hk]
    simp only [k, ← hold, heldQ_eq hp.setup hto hp.hub]
    rfl
  rw [funext e1, bind_through _ (fun u' => (reshareOf (a.entry u' out), looseOf a u')) k,
    keying_law hp.keeps hp.setup hto _ fun ω y => (entry_modP (u := (ω.1, ω.2, y)) (u' := put u ω) rfl rfl out).2.1, ← h5,
    answer_gate, translate, ← hx, hk]
  dsimp only
  rw [if_pos rfl, serve_call, Box.answer, hc]
  dsimp only
  rw [show (named a u ρ rid x).ρ = ρ from rfl, h4, fair_up w (hf ρ hto) _ rfl rfl, PMF.bind_bind, PMF.bind_map, _root_.map_bind, run_sample]
  refine congrArg _ (funext fun o' => ?_)
  rw [Function.comp_apply, PMF.bind_map]
  simp only [_root_.map_bind, map_pure, back_hand, run_sample]
  rfl
end MoulinUnaided.Join
