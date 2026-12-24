import MoulinUnaided.Carries.Proof.Honest.Path
import MoulinUnaided.Carries.Proof.Joined.Board
import MoulinUnaided.Carries.Proof.Joined.Looked
import MoulinUnaided.Proof.Joined.PathGame
/-! # Paths in the real joined game, on fixed oracles -/
noncomputable section
namespace MoulinUnaided.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Crs World Tossed Top Mid Upper After Face Outputs distM ofLaw)
open MoulinUnaided.Engine.Witness (relaysAtC Used Tosses toldBy)
open MoulinUnaided.Layout (kindOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay table mem_pure mem_map mem_lazy mem_unif)
attribute [local irreducible] Prog.Same handed Engine.crs relaysAtC

/-- A session of the engine, in which the relay passes all messages on. Its runs have the numbers from `o`. -/
def sessionC (o : ℕ) (t : Job pair ∅ 2) (v : Entry) : Player (Option Unit) := ofCoins (relaysAtC o t (layout t) ((kindOf t).last + 4) v)
/-- A batch on the engine. The relay reads the public part of the nonce of attempt 0 from the replies that the first run got. It gets
none if the batch does not pass. -/
def batchedC (o : ℕ) (t : Job pair ∅ 2) (v : Entry) : Player (Option (Vec 5 Fp × Vec 6 Fp)) := do
  let r ← sessionC o t v; let l ← call Engine.Move.look
  pure (r.bind fun _ => l[o]?.bind fun x => (toldBy (layout t) x.2.1.2).map fun told => pubOf t (unlisted told) 0)

variable {α β : Type}
def LeadsC (p : Player α) (t : Under caps pair ∅ 2) (P : α → Under caps pair ∅ 2 → Prop) : Prop :=
  ∃ r ∈ (fixed table (p.serve (realC str 4) t)).support, P r.1 r.2
theorem LeadsC.then {p : Player α} {f : α → Player β} {t P P'} (h : LeadsC p t P) (i : ∀ a c, P a c → LeadsC (f a) c P') : LeadsC (p >>= f) t P' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h⟩ := i _ _ h
  exact ⟨r', by rw [serve_seq]; exact Middle.fixed_bind' table _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, hr'⟩, h⟩
theorem LeadsC.mono {p : Player α} {t P P'} (h : LeadsC p t P) (i : ∀ a c, P a c → P' a c) : LeadsC p t P' :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem LeadsC.goes {p : OptionT Player α} {f : α → OptionT Player β} {t} {P : α → _ → Prop} {P'} (h : LeadsC p.run t fun r c => ∃ a, r = some a ∧ P a c)
    (i : ∀ a c, P a c → LeadsC (f a).run c P') : LeadsC (p >>= f).run t P' := h.then fun _ c ⟨a, e, h⟩ => by subst e; exact i a c h
theorem serve_moveC (p : Relay α) (w live coins) (g : Cfg caps) : (p.via move).serve (realC str 4) (w, (g, live), coins) =
    (fun r => (r.1, w, (r.2, live), coins)) <$> p.serve (gate caps live (model caps).answer) g := by
  induction p generalizing g with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b g)
  | ask x k ih =>
    have e : (move x).serve (realC str 4) (w, (g, live), coins) = (fun r => (r.1, w, (r.2, live), coins)) <$> gate caps live (model caps).answer x g := by
      cases x <;> rw [move, serve_map, below_realC, Functor.map_map] <;> rfl
    show (move x >>= fun r => (k r).via move).serve _ _ = _ <$> (gate caps live (model caps).answer x g >>= _)
    rw [serve_seq, e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem Can.leadsC {p : Relay α} {live g P} (h : Can live p g P) (w coins) :
    LeadsC (later p).run (w, (g, live), coins) fun r t => ∃ a, r = some a ∧ P a t.2.1.1 ∧ t.1 = w ∧ t.2.1.2 = live ∧ t.2.2 = coins := by
  obtain ⟨a, c, hr, h⟩ := h
  refine ⟨(some a, w, (c, live), coins), ?_, a, rfl, h, rfl, rfl, rfl⟩
  erw [serve_moveC, fixed_map']
  exact (PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩

/-! ## The engine's runs -/
/-- A session of the path passes, and enters its outputs with any draw that `handed` allows. After a batch, the replies tell the public
part of each nonce. -/
theorem leads_passedC {t : Job pair ∅ 2} (ht : t.Ok) (hk : kindOf t ∈ [Layout.Kind.keygen, .batch 1]) {w₀ ts κ} (u : Used w₀ ts κ) (new : t ∉ ts)
    (hR : t.to.isSome → κ < 2) (hn : w₀.runs.length + #(t.old ∪ t.new) ≤ 4) : ∃ (e : Outputs (pair.setup ∅ 2)) (l : Tossed _) (w : World _), e.t = t ∧
      (t = made → Moulin.Proof.Wit.MadeZero (G := box pair ∅ 2) e 0) ∧ (t = loaded → Moulin.Proof.Wit.TriedZero (G := box pair ∅ 2) e univ (rowOf .small)) ∧
      l.length ≤ (if t.to.isSome then 1 else 0) ∧ Used w (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧
      w.runs.length = w₀.runs.length + #(t.old ∪ t.new) ∧ ∀ (v : Entry) (g : Cfg caps) live coins f, List.length coins < 2 →
        Takes caps ∅ g.shared.1.1 v.sid (taskOf v.key t) → f ∈ (handed v (Engine.honestPart e)).support →
        (LeadsC (sessionC w₀.runs.length t v) (w₀, (g, live), coins) fun r z => r = some () ∧ z = (w, entered t e v g live f, l ++ coins)) ∧
        (t.to = none → 0 ∈ (taskOf v.key t).S → LeadsC (batchedC w₀.runs.length t v) (w₀, (g, live), coins) fun r z =>
          r = some ((f 0).pub 0) ∧ z = (w, entered t e v g live f, l ++ coins)) := by
  obtain ⟨e, l, w, rfl, h1, h2, h3, h4, h5, go⟩ := Moulin.Proof.Wit.pathRunC (G := box pair ∅ 2) (box_ok pair_ok) (setup_ok pair_ok) (by decide) ht hk
    tosses (ρ := (rules 4 : Engine.Rules (pair.setup ∅ 2))) rfl u new hR hn
  refine ⟨e, l, w, rfl, fun h => h1 0 h (by rw [h]; rfl), fun h => by have := h2 _ _ _ h; rw [h] at this; exact this, h3, h4, h5, fun v g live coins f hc tk hf => ?_⟩
  have enter (e' : Outputs (pair.setup ∅ 2)) (he : e'.t = e.t) (c) : distM 0 ((still (after caps pair ∅ 2) table).enter v e' ((g, live), c)) =
      (handed v (Engine.honestPart e')).map fun f => (some (), entered e.t e' v g live f, c) := by
    refine (Engine.Bridge.lawM_ofLaw ..).trans ?_
    rw [show (after caps pair ∅ 2).enter v e' ((g, live), c) = _ from (if_pos trivial).trans (congrArg _ (if_pos (he ▸ tk))), ← he]
    rfl
  have path := go v ((g, live), coins) () (entered e.t e v g live f, coins) hc (by rw [enter e rfl]; exact (PMF.mem_support_map_iff ..).2 ⟨f, hf, rfl⟩)
  have one : LeadsC (sessionC w₀.runs.length e.t v) (w₀, (g, live), coins) fun r z => r = some () ∧ z = (w, entered e.t e v g live f, l ++ coins) := by
    erw [law_still, ofCoins_serve, serve_serve_pair, fixed_map', PMF.mem_support_map_iff] at path
    obtain ⟨r, hr, e'⟩ := path
    exact ⟨r, hr, congrArg (·.1.1) e', Prod.ext (congrArg (·.1.2) e') (congrArg (·.2) e')⟩
  refine ⟨one, fun hb zero => one.then ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨a, e', ha, he, told, m⟩ := Engine.Witness.Enter.told_enteredC (rules_ok 4 _ ht) hb path
  rw [enter e' he] at m
  obtain ⟨f', hf', q⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl : f' = f := by simpa using congrArg (·.2.1.1.shared.1.1.drawn v.sid) q
  refine ⟨_, mem_pure _, ?_, rfl⟩
  rw [handed_pub hf' (notMem_empty _) (he ▸ zero)]
  simp only [Option.bind_some, List.getElem?_map, ha, Option.map_some]
  rw [show toldBy (layout e.t) a.dg.2 = _ from told, ← he]; rfl
theorem play_realC {G : Engine.Setup} {F : Face G} (K : After F α) (ρ : Engine.Rules G) (p : Prog (Engine.Move F) Engine.Move.Reply α) {i z}
    (hi : K.init = pure (i, z)) {a} (ha : K.around = a) : Prog.Same (Q := K.Z) (R := K.V) ((K.realC ρ).play fun _ => p) (Engine.draws Engine.crs >>= fun s =>
      p.serve (fun y (t : World G × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answerC ρ s (Engine.realC ρ s) y t.1)).serve a t.2)
        (⟨[], [], [], []⟩, z) >>= fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2) := by
  subst ha
  simp only [Game.play, Hop.play, Engine.After.realC, Engine.After.underC, (Hop.plays.1 _ _ _).1, hi]
  erw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun _ => True) (φ := fun t : World G × K.σ => ((s, Engine.realC ρ s), t))
    (h := fun y t => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answerC ρ s (Engine.realC ρ s) y t.1)).serve K.around t.2)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answerC ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2)
    (mark := fun _ => false) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun _ _ _ _ => by rw [Functor.map_map])
    p (Prog.Calls.none _ 0).law (⟨[], [], [], []⟩, z) trivial).left fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2.2
  exact .trans this (.of_eq (bind_map_left ..))
theorem pos_ofC {G : Engine.Setup} {F : Face G} (K : After F α) (ρ A) (p : Prog K.Z K.V Bool) (h : Prog.Same ((K.realC ρ).play A) p)
    (g : (z : K.Z) → K.V z) (hg : ∀ z, g z ∈ (K.ν z).support) (m : true ∈ (fixed g p).support) : 0 < (K.realC ρ).chance A := by
  rw [chance_realC _ _ _ _ h]
  exact ENNReal.toReal_pos (mem_lazy hg m _ nofun) (PMF.apply_ne_top _ _)
theorem chance_posC {win : Goal (scheme caps) α} {p : Player α} (h : LeadsC p start fun a t => True ∈ (fixed table (win a t.2.1.1)).support) :
    0 < ((judged win).realC (rules 4)).chance fun _ => p := by
  obtain ⟨r, hr, w⟩ := h
  refine pos_ofC (judged win) _ _ _ (play_realC (judged win) _ p rfl (a := (after caps pair ∅ 2).around) (funext₂ fun x _ => by cases x <;> rfl))
    table (fun z : Oracle => show table z ∈ (Oracle.law z).support by cases z <;> exact mem_unif _) (Witness.mem_then str ?_ (Witness.mem_then r hr ?_))
  · erw [fixed_draws]; exact Moulin.Proof.Wit.pathString_mem (G := box pair ∅ 2)
  · exact (congrArg (_ ∈ PMF.support ·) ((fixed_map' ..).trans (congrArg _ (fixed_map' ..)))).mpr
      ((PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨True, w, rfl⟩, by simp⟩)
end MoulinUnaided.Joined.Path
