import Graupel.Keygen.Links.Witness.CorruptPlants
import Graupel.Keygen.Links.Witness.CorruptCounts
/-! # The relay with corrupt parties ends well, and the forger wins after it -/
noncomputable section
namespace Graupel.Keygen.Links.Corrupt
open Classical Finset Function Common Common.Threshold Whole Relay
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open Graupel.Proof.Whole (costs_map)
open _root_.Graupel.Keygen.Links.Control
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {E : Evaluator} {F : Primitives E} {g : (z : Spots Λ) → z.Ans} {β : Type}

variable (T N C F) in
def first : Stage Λ T N F := (false, (Seat.blank, firstConfig T N C F, []), ⟨default, 0, fun _ => none⟩)
def seats : (Party → Seat Λ) × Ring Λ := (fun i => { Seat.blank i with round := 22 }, ⟨default, 0, fun _ => none⟩)
variable (T N C F) in
def named (w : Held) : Both Λ T N F := (seats, true,
  (fun i => { Seat.blank i with held := handed N C 0 w i, round := 22 }, firstConfig T N C F, []), ⟨default, 0, fun _ => none⟩)
theorem plays_name {w p} {P : β → _} (h : Plays C g w p (named T N C F w) P) :
    Plays C g w ((.ask (.inr 0) .ret : Player Λ T N F Unit) >>= fun _ => p) (seats, first T N C F) P := h
theorem waits {W : Walk Λ} (fit : Whole.Relay.Fit W.T W.N C) {w t} (e : W.held = handed W.N C 0 w) :
    At C W.toStore t W.start (named W.T W.N C F w) := by
  refine ⟨rfl, rfl, rfl, fun i _ => ⟨fun c => ⟨?_, fun n => absurd rfl n, rfl⟩, fun _ => ⟨⟨?_, fun n => absurd rfl n, rfl⟩, nofun⟩⟩⟩
  · have : W.held i = 0 := by
      rw [e]; exact if_neg fun l : i = lead W.N C => (Whole.Relay.mem_honest.1 fit.lead_mem).2 (l ▸ c)
    exact congrArg (fun h => { Seat.blank (Λ := Λ) i with held := h, round := 22 }) this.symm
  · exact congrArg (fun h : Party → Held => { Seat.blank (Λ := Λ) i with held := h i, round := 22 }) e.symm
theorem mixes (x : Relay.Seed) (fit : Whole.Relay.Fit T N C) : Mixes C g (walk T N C x g).toStore := ⟨rfl, rfl, rfl, fit.inside⟩
/-- The whole relay, from the naming of the shares to the store. -/
theorem plays_upTo (x : Relay.Seed) (fit : Whole.Relay.Fit T N C) (e : Relay.Agrees g (table T N C x)) (good : Good T N C x) {k} (hk : k ≤ 9) :
    let W := walk T N C x g
    Plays C g x.d.whole (upTo Λ T N F k) (seats, first T N C F) fun y u => y = (W.parts k, W.said (23 + k)) ∧ After C W (23 + k) u := by
  intro W
  have start : At C W.toStore (W.view 32).table W.start (named W.T W.N C F x.d.whole) := waits fit rfl
  have := plays_begun (W := W) (w := x.d.whole) (tied x fit e) (mixes x fit) good.1 good.sizes hk start
  exact plays_name this
theorem trial_ge {p : Player Λ T N F β} {test} (h : ∀ (x : Relay.Seed) g, Relay.Agrees g (table T N C x) → Good T N C x →
      Plays C g x.d.whole p (seats, first T N C F) fun _ u => test x.d.made u.2.2) :
    Whole.Control.rate T N C (·.bit = 1) ≤ (wire Λ T N C (fun _ => True) F).trial N C (Control.ends Λ T N F (joining Λ T N C F p)) test := by
  have e := Trials.trial_eq (wire Λ T N C (fun _ => True) F) N C (Control.ends Λ T N F (joining Λ T N C F p)) test
  replace e := e.trans (worth_seeds (T := T) (N := N) (C := C) fun d => (fun r : Forgery types × Stage Λ T N F => test d.made r.2.2) <$>
    (Control.ends Λ T N F (joining Λ T N C F p) ()).serve (game T N C F d.whole) (first T N C F))
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1 (le_of_le_of_eq (rate_eq.trans_le ?_) e.symm)
  exact overSeeds_mono fun x _ => le_worth _ _ fun g e good => sure_map.2 (sure_serve_bind.2
    (Plays.joining (P := fun _ u => test x.d.made u.2) rfl (h x g e good)))
theorem chance_ge {p : Player Λ T N F (Forgery types)} (h : ∀ x : Relay.Seed, x.d ∈ Whole.Drawn.law.support → ∀ g,
      Relay.Agrees g (table T N C x) → Good T N C x →
      Plays C g x.d.whole p (seats, first T N C F) fun f u => Sure g ((wire Λ T N C (fun _ => True) F).last f u.2.2) id) :
    Whole.Control.rate T N C (·.bit = 1) ≤ (wire Λ T N C (fun _ => True) F).chance N C fun _ => joining Λ T N C F p := by
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1
    (le_of_le_of_eq ?_ (Trials.chance_eq (wire Λ T N C (fun _ => True) F) N C fun _ => joining Λ T N C F p).symm)
  refine rate_eq.trans_le (le_of_le_of_eq (overSeeds_mono fun x m => le_worth _ _ fun g e good => sure_bind.2 ?_)
    (worth_seeds (T := T) (N := N) (C := C) fun d => (joining Λ T N C F p).serve (Early.known N C (wire Λ T N C (fun _ => True) F) d.whole)
      (first T N C F) >>= fun r => (wire Λ T N C (fun _ => True) F).last r.1 r.2.2).symm)
  exact Plays.joining (P := fun f u => Sure g ((wire Λ T N C (fun _ => True) F).last f u.2) id) rfl (h x m g e good)
theorem plays_won {W : Walk Λ} (h : W.Tied) (mix : Mixes C g W.toStore) (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P)
    (fit : Whole.Relay.Fit W.T W.N C) (hd : W.d ∈ Whole.Drawn.law.support) {w} {u : Both Λ W.T W.N F} (msg)
    (run : Plays C g w (upTo Λ W.T W.N F 9) u fun y u => y = (W.parts 9, W.said 32) ∧ After C W 32 u) :
    Plays C g w (Control.forging Λ W.T W.N F msg ()) u fun f u' => Sure g ((wire Λ W.T W.N C (fun _ => True) F).last f u'.2.2) id := by
  refine run.bind ?_
  rintro _ _ ⟨rfl, hu⟩
  exact plays_breaking h mix sizes fit hu hd msg
theorem ends : EndsWithCorrupt := fun Λ T N C E F room most few inside => by
  have fit : Whole.Relay.Fit T N C := ⟨room, most, few, inside⟩
  refine ⟨counted (k := 0) fun _ _ _ => costs_map (weighs_joining weighs_relay), trial_ge fun x g e good => ?_⟩
  exact (plays_upTo x fit e good le_rfl).mono fun _ _ hu => stored (tied x fit e) good.sizes fit hu.2
theorem won : WonWithCorrupt := fun Λ T N C E F room most few inside msg => by
  have fit : Whole.Relay.Fit T N C := ⟨room, most, few, inside⟩
  refine ⟨counted (k := 10) fun a _ _ => (weighs_joining (weighs_forging msg)).mono (by rw [← mul_add]; rfl), chance_ge fun x m g e good => ?_⟩
  have := plays_won (tied x fit e) (mixes x fit) good.sizes fit m msg (plays_upTo (F := F) x fit e good le_rfl)
  exact this
end Graupel.Keygen.Links.Corrupt
