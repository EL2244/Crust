import MoulinUnaided.Proof.Joined.PathValues
import MoulinUnaided.Proof.Joined.Board
import MoulinUnaided.Proof.Joined.Looked
import Moulin.Proof.Engine.Bridge
/-! # Paths in the real joined game, on fixed oracles -/
noncomputable section
namespace MoulinUnaided.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Crs World Tossed Top Mid Upper After Face Outputs distM ofLaw)
open MoulinUnaided.Engine.Witness (relaysAt Used Tosses toldBy)
open MoulinUnaided.Layout (kindOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay table mem_pure mem_map mem_lazy mem_unif)
attribute [local irreducible] Prog.Same handed Engine.crs relaysAt

abbrev Player := Prog (Engine.Move (rest caps pair ∅ 2).face) Engine.Move.Reply
/-- The joined game with the goal `win`. -/
def judged {α : Type} (win : Goal (scheme caps) α) : After (rest caps pair ∅ 2).face α :=
  let K := after caps pair ∅ 2; ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, K.enter, fun a w => (decide ·) <$> win a w.1.1⟩
/-- A session of the engine, in which the relay passes all messages on. Its runs have the numbers from `o`. -/
def session (o : ℕ) (t : Job pair ∅ 2) (v : Entry) : Player (Option Unit) := ofCoins (relaysAt o t (layout t) ((kindOf t).last + 4) v)
/-- A batch on the engine. The relay reads the public part of the nonce of attempt 0 from the replies that the first run got. It gets
none if the batch does not pass. -/
def batched (o : ℕ) (t : Job pair ∅ 2) (v : Entry) : Player (Option (Vec 5 Fp × Vec 6 Fp)) := do
  let r ← session o t v; let l ← call Engine.Move.look
  pure (r.bind fun _ => l[o]?.bind fun x => (toldBy (layout t) x.2.1.2).map fun told => pubOf t (unlisted told) 0)
/-- A move of the scheme's game, as a move of the joined game. -/
def move : (x : Move (scheme caps)) → Player x.Reply
  | .oracle z => (·.getD (Oracle.law z).support_nonempty.some) <$> below caps pair ∅ 2 (.oracle z)
  | .step i n x => Option.join <$> below caps pair ∅ 2 (.step i n x)
  | .corrupt i => Option.join <$> below caps pair ∅ 2 (.corrupt i)
  | .ideal c x => Option.join <$> below caps pair ∅ 2 (.ideal c x)
/-- Rounds after the engine, in which the relay stops at the first refused move or missing sum. -/
def later {α : Type} (p : Relay α) : OptionT Player α := OptionT.mk ((Witness.Stops.stopping p).via move)
/-- The coordinator notes a valid signature, and it is built from the four rounds of the signers, of which none is corrupt. -/
def built : Goal (scheme caps) (Session τ × Request τ) := fun x g => do
  pure ((← (model caps).delivered x g) ∧ Witness.Built g.log id g.state (Witness.shown g.shared.2 g.log.Corrupt x.2.msg) 0 x.1 x.2)

variable {α β : Type}
theorem fixed_map' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f :=
  Middle.fixed_bind' g p _
abbrev str : Crs (pair.setup ∅ 2) := Moulin.Proof.Wit.pathString (box pair ∅ 2)
def Leads (p : Player α) (t : Under caps pair ∅ 2) (P : α → Under caps pair ∅ 2 → Prop) : Prop :=
  ∃ r ∈ (fixed table (p.serve (real str 4) t)).support, P r.1 r.2
theorem Leads.then {p : Player α} {f : α → Player β} {t P P'} (h : Leads p t P) (i : ∀ a c, P a c → Leads (f a) c P') : Leads (p >>= f) t P' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h⟩ := i _ _ h
  exact ⟨r', by rw [serve_seq]; exact Middle.fixed_bind' table _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, hr'⟩, h⟩
theorem Leads.mono {p : Player α} {t P P'} (h : Leads p t P) (i : ∀ a c, P a c → P' a c) : Leads p t P' :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem Leads.goes {p : OptionT Player α} {f : α → OptionT Player β} {t} {P : α → _ → Prop} {P'} (h : Leads p.run t fun r c => ∃ a, r = some a ∧ P a c)
    (i : ∀ a c, P a c → Leads (f a).run c P') : Leads (p >>= f).run t P' := h.then fun _ c ⟨a, e, h⟩ => by subst e; exact i a c h
theorem serve_move (p : Relay α) (w live coins) (g : Cfg caps) : (p.via move).serve (real str 4) (w, (g, live), coins) =
    (fun r => (r.1, w, (r.2, live), coins)) <$> p.serve (gate caps live (model caps).answer) g := by
  induction p generalizing g with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b g)
  | ask x k ih =>
    have e : (move x).serve (real str 4) (w, (g, live), coins) = (fun r => (r.1, w, (r.2, live), coins)) <$> gate caps live (model caps).answer x g := by
      cases x <;> rw [move, serve_map, below_real, Functor.map_map] <;> rfl
    show (move x >>= fun r => (k r).via move).serve _ _ = _ <$> (gate caps live (model caps).answer x g >>= _)
    rw [serve_seq, e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem Can.leads {p : Relay α} {live g P} (h : Can live p g P) (w coins) :
    Leads (later p).run (w, (g, live), coins) fun r t => ∃ a, r = some a ∧ P a t.2.1.1 ∧ t.1 = w ∧ t.2.1.2 = live ∧ t.2.2 = coins := by
  obtain ⟨a, c, hr, h⟩ := h
  refine ⟨(some a, w, (c, live), coins), ?_, a, rfl, h, rfl, rfl, rfl⟩
  erw [serve_move, fixed_map']
  exact (PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩

/-! ## The engine's runs -/
section
variable {G : Engine.Setup} {F : Face G} (K : After F α) (g : (z : K.Z) → K.V z)
/-- The later game on the fixed oracles `g`. -/
def still : Upper F := ⟨K.σ, ofLaw (fixed g K.init), fun x w => ofLaw (fixed g (K.answer x w)), fun v e w => ofLaw (fixed g (K.enter v e w))⟩
theorem law_still (p : Mid F β) (w : K.σ) : distM 0 (p.serve (Engine.around (still K g)) w) = fixed g ((ofCoins p).serve K.around w) := by
  induction p generalizing w with
  | ret b => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext fun i => ih i w)
  | ask x k ih =>
    have e : distM 0 (Engine.around (still K g) x w) = fixed g (K.around x w) := by
      cases x with
      | draw x l => exact (Engine.lawM_map _ _ _).trans (congrArg _ (Engine.Bridge.lawM_draw x l))
      | _ => exact Engine.Bridge.lawM_ofLaw ..
    refine (Engine.lawM_bind _ _ _).trans (Eq.trans ?_ (Middle.fixed_bind' g _ _).symm)
    rw [e]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem ofCoins_serve {X Y σ : Type} {RX : X → Type} {RY : Y → Type} (p : Coin.Prog X RX β) (h : (x : X) → σ → Coin.Prog Y RY (RX x × σ)) (s) :
    ofCoins (p.serve h s) = (ofCoins p).serve (fun x s => ofCoins (h x s)) s := by
  induction p generalizing s with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext fun i => ih i s)
  | ask x k ih => exact (ofCoins_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
end
theorem tosses : Tosses 0 (still (after caps pair ∅ 2) table) (·.2) fun w c => (w.1, c) := by
  refine ⟨fun _ _ => ⟨rfl, fun _ => rfl, rfl⟩, fun v e w c => ?_, fun ρ v w => ?_⟩
  · refine (Engine.Bridge.lawM_ofLaw ..).trans (Eq.trans ?_ (congrArg _ (Engine.Bridge.lawM_ofLaw ..).symm))
    exact (congrArg (fixed table) ((rest caps pair ∅ 2).handOver_coins v e w c)).trans (fixed_map' ..)
  · refine (congrArg _ (bind_pure ((still (after caps pair ∅ 2) table).answer (.inr (none, .toss ρ v)) w))).trans
      ((Engine.Bridge.lawM_ofLaw ..).trans ?_)
    by_cases h : List.length w.2 < 2
    exacts [(congrArg (fixed table) (if_pos h)).trans (Eq.trans rfl (if_pos h).symm), (congrArg (fixed table) (if_neg h)).trans (Eq.trans rfl (if_neg h).symm)]
theorem handed_pub {Z : Members} {C R} {v : Entry} {e : Outputs (Z.setup C R)} {f} (hf : f ∈ (handed v e).support) {i} (hC : i ∉ C)
    (hi : i ∈ (taskOf v.key e.t).S) : (f i).pub = pubOf e.t (unlisted e.told) := by
  unfold handed at hf
  obtain ⟨_, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
  obtain ⟨_, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hf
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hf
  rw [kept, if_pos ⟨hC, .inl hi⟩]
  refine funext fun a => ite_eq_left_iff.2 fun n => ?_
  exact (congrArg (Option.elim · _ _) (Option.not_isSome_iff_eq_none.1 n)).symm
/-- The state after a session that enters the draw `f`. -/
abbrev entered (t : Job pair ∅ 2) (e : Outputs (pair.setup ∅ 2)) (v : Entry) (g : Cfg caps) (live : Lives) (f : ℕ → Fetched) : Cfg caps × Lives :=
  ({ g with shared := (({ g.shared.1.1.name caps (· ∈ (∅ : Finset ℕ)) v.sid (taskOf v.key t) ⟨0, 0, 0, 0, 0, 0, 0⟩ with
    drawn := update g.shared.1.1.drawn v.sid (some f) }, 0), g.shared.2) }, update live v.sid (Live t (unlisted e.told)))
/-- A session of the path passes, and enters its outputs with any draw that `handed` allows. After a batch, the replies tell the public
part of each nonce. -/
theorem leads_passed {t : Job pair ∅ 2} (ht : t.Ok) (hk : kindOf t ∈ [Layout.Kind.keygen, .batch 1]) {w₀ ts κ} (u : Used w₀ ts κ) (new : t ∉ ts)
    (hR : t.to.isSome → κ < 2) (hn : w₀.runs.length + #(t.old ∪ t.new) ≤ 4) : ∃ (e : Outputs (pair.setup ∅ 2)) (l : Tossed _) (w : World _), e.t = t ∧
      (t = made → Moulin.Proof.Wit.MadeZero (G := box pair ∅ 2) e 0) ∧ (t = loaded → Moulin.Proof.Wit.TriedZero (G := box pair ∅ 2) e univ (rowOf .small)) ∧
      l.length ≤ (if t.to.isSome then 1 else 0) ∧ Used w (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧
      w.runs.length = w₀.runs.length + #(t.old ∪ t.new) ∧ ∀ (v : Entry) (g : Cfg caps) live coins f, List.length coins < 2 →
        Takes caps ∅ g.shared.1.1 v.sid (taskOf v.key t) → f ∈ (handed v (Engine.honestPart e)).support →
        (Leads (session w₀.runs.length t v) (w₀, (g, live), coins) fun r z => r = some () ∧ z = (w, entered t e v g live f, l ++ coins)) ∧
        (t.to = none → 0 ∈ (taskOf v.key t).S → Leads (batched w₀.runs.length t v) (w₀, (g, live), coins) fun r z =>
          r = some ((f 0).pub 0) ∧ z = (w, entered t e v g live f, l ++ coins)) := by
  obtain ⟨e, l, w, rfl, h1, h2, h3, h4, h5, go⟩ := Moulin.Proof.Wit.pathRun (G := box pair ∅ 2) (box_ok pair_ok) (setup_ok pair_ok) (by decide) ht hk
    tosses (ρ := (rules 4 : Engine.Rules (pair.setup ∅ 2))) rfl u new hR hn
  refine ⟨e, l, w, rfl, fun h => h1 0 h (by rw [h]; rfl), fun h => by have := h2 _ _ _ h; rw [h] at this; exact this, h3, h4, h5, fun v g live coins f hc tk hf => ?_⟩
  have enter (e' : Outputs (pair.setup ∅ 2)) (he : e'.t = e.t) (c) : distM 0 ((still (after caps pair ∅ 2) table).enter v e' ((g, live), c)) =
      (handed v (Engine.honestPart e')).map fun f => (some (), entered e.t e' v g live f, c) := by
    refine (Engine.Bridge.lawM_ofLaw ..).trans ?_
    rw [show (after caps pair ∅ 2).enter v e' ((g, live), c) = _ from (if_pos trivial).trans (congrArg _ (if_pos (he ▸ tk))), ← he]
    rfl
  have path := go v ((g, live), coins) () (entered e.t e v g live f, coins) hc (by rw [enter e rfl]; exact (PMF.mem_support_map_iff ..).2 ⟨f, hf, rfl⟩)
  have one : Leads (session w₀.runs.length e.t v) (w₀, (g, live), coins) fun r z => r = some () ∧ z = (w, entered e.t e v g live f, l ++ coins) := by
    erw [law_still, ofCoins_serve, serve_serve_pair, fixed_map', PMF.mem_support_map_iff] at path
    obtain ⟨r, hr, e'⟩ := path
    exact ⟨r, hr, congrArg (·.1.1) e', Prod.ext (congrArg (·.1.2) e') (congrArg (·.2) e')⟩
  refine ⟨one, fun hb zero => one.then ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨a, e', ha, he, told, m⟩ := Engine.Witness.Enter.told_entered (rules_ok 4 _ ht) hb path
  rw [enter e' he] at m
  obtain ⟨f', hf', q⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl : f' = f := by simpa using congrArg (·.2.1.1.shared.1.1.drawn v.sid) q
  refine ⟨_, mem_pure _, ?_, rfl⟩
  rw [handed_pub hf' (notMem_empty _) (he ▸ zero)]
  simp only [Option.bind_some, List.getElem?_map, ha, Option.map_some]
  rw [show toldBy (layout e.t) a.dg.2 = _ from told, ← he]; rfl
def start : Under caps pair ∅ 2 := (⟨[], [], [], []⟩, (Cfg.start ∅ caps 0, fun _ _ => False), [])
theorem play_real {G : Engine.Setup} {F : Face G} (K : After F α) (ρ : Engine.Rules G) (p : Prog (Engine.Move F) Engine.Move.Reply α) {i z}
    (hi : K.init = pure (i, z)) {a} (ha : K.around = a) : Prog.Same (Q := K.Z) (R := K.V) ((K.real ρ).play fun _ => p) (Engine.draws Engine.crs >>= fun s =>
      p.serve (fun y (t : World G × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ s (Engine.real ρ s) y t.1)).serve a t.2)
        (⟨[], [], [], []⟩, z) >>= fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2) := by
  subst ha
  simp only [Game.play, Hop.play, Engine.After.real, Engine.After.under, (Hop.plays.1 _ _ _).1, hi]
  erw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun s => ?_
  have := (serve_hosts (B := fun _ => True) (φ := fun t : World G × K.σ => ((s, Engine.real ρ s), t))
    (h := fun y t => (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ s (Engine.real ρ s) y t.1)).serve K.around t.2)
    (h' := fun x t => (fun r => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2)
    (mark := fun _ => false) (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun _ _ _ _ => by rw [Functor.map_map])
    p (Prog.Calls.none _ 0).law (⟨[], [], [], []⟩, z) trivial).left fun r => (fun b => b && @decide True (propDecidable _)) <$> K.last r.1 r.2.2.2
  exact .trans this (.of_eq (bind_map_left ..))
theorem fixed_draws {γ : Type} (q : Engine.M γ) : fixed table (Engine.draws q : Prog Oracle Oracle.Answer γ) = distM 0 q := by
  induction q with
  | ret => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih => cases x <;> first | exact ih _ | exact congrArg (PMF.bind _) (funext ih)
theorem pos_of {G : Engine.Setup} {F : Face G} (K : After F α) (ρ A) (p : Prog K.Z K.V Bool) (h : Prog.Same ((K.real ρ).play A) p)
    (g : (z : K.Z) → K.V z) (hg : ∀ z, g z ∈ (K.ν z).support) (m : true ∈ (fixed g p).support) : 0 < (K.real ρ).chance A := by
  rw [chance_real _ _ _ _ h]
  exact ENNReal.toReal_pos (mem_lazy hg m _ nofun) (PMF.apply_ne_top _ _)
theorem chance_pos {win : Goal (scheme caps) α} {p : Player α} (h : Leads p start fun a t => True ∈ (fixed table (win a t.2.1.1)).support) :
    0 < ((judged win).real (rules 4)).chance fun _ => p := by
  obtain ⟨r, hr, w⟩ := h
  refine pos_of (judged win) _ _ _ (play_real (judged win) _ p rfl (a := (after caps pair ∅ 2).around) (funext₂ fun x _ => by cases x <;> rfl))
    table (fun z : Oracle => show table z ∈ (Oracle.law z).support by cases z <;> exact mem_unif _) (Witness.mem_then str ?_ (Witness.mem_then r hr ?_))
  · erw [fixed_draws]; exact Moulin.Proof.Wit.pathString_mem (G := box pair ∅ 2)
  · exact (congrArg (_ ∈ PMF.support ·) ((fixed_map' ..).trans (congrArg _ (fixed_map' ..)))).mpr
      ((PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨True, w, rfl⟩, by simp⟩)
end MoulinUnaided.Joined.Path
