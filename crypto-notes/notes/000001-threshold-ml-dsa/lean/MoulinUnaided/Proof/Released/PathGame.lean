import MoulinUnaided.Witness.ReleasedJoined
import MoulinUnaided.Witness.JoinedPath
import MoulinUnaided.Proof.Released.Lazy
import MoulinUnaided.Proof.Released.Late
/-! # Paths in the joined game, for any answers of the scheme's game -/
noncomputable section
namespace MoulinUnaided.Joined.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Crs World Tossed Top Outputs)
open MoulinUnaided.Engine.Witness (relaysAt Used Tosses)
open MoulinUnaided.Layout (kindOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay table com request oracle sig0 mem_pure mem_then mem_unif mem_true mem_of_eq party)
open _root_.MoulinUnaided.Joined.Path (pair made loaded keygen sign go round vow str start play_real pos_of fixed_draws fixed_map' still law_still Can At
  Told Fresh clean upto two keyOn Keyed Tried cmd hold bat reheard bump)
variable {α β γ : Type} {h : Answers} {win : Goal (scheme caps) γ}
attribute [local irreducible] Prog.Same handed Engine.crs relaysAt

/-! ## The real game as a host -/
def real (h : Answers) (win : Goal (scheme caps) γ) (s : Crs (pair.setup ∅ 2)) (y : Engine.Move (restBy h win).face) (t : Under caps pair ∅ 2) :
    Prog Oracle Oracle.Answer (y.Reply × Under caps pair ∅ 2) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Engine.answer (rules 4) s (Engine.real (rules 4) s) y t.1)).serve ((restBy h win).after layout).around t.2
theorem below_real (s x) (t : Under caps pair ∅ 2) : (below x).serve (real h win s) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> gate caps t.2.1.2 h x t.2.1.1 := by
  rw [below, serve_call, real, Engine.answer, if_pos (show (restBy h win).face.outer (Sum.inl x) from rfl)]
  show _ <$> (((restBy h win).functionality layout (.inl x) t.2).bind _) = _
  simp only [Engine.Rest.functionality]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
theorem serve_move (s) (p : Relay α) (w live coins) (g : Cfg caps) : (p.via move).serve (real h win s) (w, (g, live), coins) =
    (fun r => (r.1, w, (r.2, live), coins)) <$> p.serve (gate caps live h) g := by
  induction p generalizing g with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b g)
  | ask x k ih =>
    have e : (move x).serve (real h win s) (w, (g, live), coins) = (fun r => (r.1, w, (r.2, live), coins)) <$> gate caps live h x g := by
      cases x <;> rw [move, serve_map, below_real, Functor.map_map] <;> rfl
    show (move x >>= fun r => (k r).via move).serve _ _ = _ <$> (gate caps live h x g >>= _)
    rw [serve_seq, e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
def Leads (p : Player h win α) (t : Under caps pair ∅ 2) (P : α → Under caps pair ∅ 2 → Prop) : Prop :=
  ∃ r ∈ (fixed table (p.serve (real h win str) t)).support, P r.1 r.2
theorem Leads.then {p : Player h win α} {f : α → Player h win β} {t P P'} (l : Leads p t P) (i : ∀ a c, P a c → Leads (f a) c P') :
    Leads (p >>= f) t P' := by
  obtain ⟨r, hr, l⟩ := l
  obtain ⟨r', hr', l⟩ := i _ _ l
  exact ⟨r', by rw [serve_seq]; exact Middle.fixed_bind' table _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, hr'⟩, l⟩
theorem Leads.goes {p : OptionT (Player h win) α} {f : α → OptionT (Player h win) β} {t} {P : α → _ → Prop} {P'}
    (l : Leads p.run t fun r c => ∃ a, r = some a ∧ P a c) (i : ∀ a c, P a c → Leads (f a).run c P') : Leads (p >>= f).run t P' :=
  l.then fun _ c ⟨a, e, l⟩ => by subst e; exact i a c l
theorem Leads.map {p : Player h win α} {f : α → β} {t P} (l : Leads p t fun a => P (f a)) : Leads (f <$> p) t P := by
  rw [map_eq_pure_bind]; exact l.then fun _ _ l => ⟨_, mem_pure _, l⟩
theorem Leads.mono {p : Player h win α} {t P P'} (l : Leads p t P) (i : ∀ a c, P a c → P' a c) : Leads p t P' :=
  let ⟨r, hr, l⟩ := l; ⟨r, hr, i _ _ l⟩
theorem tosses : Tosses 0 (still ((restBy h win).after layout) table) (·.2) fun w c => (w.1, c) := by
  refine ⟨fun _ _ => ⟨rfl, fun _ => rfl, rfl⟩, fun v e w c => ?_, fun ρ v w => ?_⟩
  · refine (Engine.Bridge.lawM_ofLaw ..).trans (Eq.trans ?_ (congrArg _ (Engine.Bridge.lawM_ofLaw ..).symm))
    exact (congrArg (fixed table) ((restBy h win).handOver_coins v e w c)).trans (fixed_map' ..)
  · refine (congrArg _ (bind_pure ((still ((restBy h win).after layout) table).answer (.inr (none, .toss ρ v)) w))).trans
      ((Engine.Bridge.lawM_ofLaw ..).trans ?_)
    by_cases q : List.length w.2 < 2
    exacts [(congrArg (fixed table) (if_pos q)).trans (Eq.trans rfl (if_pos q).symm), (congrArg (fixed table) (if_neg q)).trans (Eq.trans rfl (if_neg q).symm)]
theorem leads_session {t : Job pair ∅ 2} (ht : t.Ok) (hk : kindOf t ∈ [Layout.Kind.keygen, .batch 1]) {w₀ ts κ} (u : Used w₀ ts κ) (new : t ∉ ts)
    (hR : t.to.isSome → κ < 2) (hn : w₀.runs.length + #(t.old ∪ t.new) ≤ 4) : ∃ (e : Outputs (pair.setup ∅ 2)) (l : Tossed _) (w : World _), e.t = t ∧
      (t = made → Moulin.Proof.Wit.MadeZero (G := box pair ∅ 2) e 0) ∧ (t = loaded → Moulin.Proof.Wit.TriedZero (G := box pair ∅ 2) e univ (rowOf .small)) ∧
      l.length ≤ (if t.to.isSome then 1 else 0) ∧ Used w (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧
      w.runs.length = w₀.runs.length + #(t.old ∪ t.new) ∧ ∀ (v : Entry) (g : Cfg caps) live coins f, List.length coins < 2 →
        Takes caps ∅ g.shared.1.1 v.sid (taskOf v.key t) → f ∈ (handed v (Engine.honestPart e)).support →
        (Leads (h := h) (win := win) (session w₀.runs.length t v) (w₀, (g, live), coins) fun r z =>
          r = some () ∧ z = (w, Path.entered t e v g live f, l ++ coins)) ∧
        (t.to = none → 0 ∈ (taskOf v.key t).S → Leads (h := h) (win := win) (batched w₀.runs.length t v) (w₀, (g, live), coins) fun r z =>
          r = some ((f 0).pub 0) ∧ z = (w, Path.entered t e v g live f, l ++ coins)) := by
  obtain ⟨e, l, w, rfl, h1, h2, h3, h4, h5, go⟩ := Moulin.Proof.Wit.pathRun (G := box pair ∅ 2) (box_ok Path.pair_ok) (setup_ok Path.pair_ok) (by decide) ht hk
    (tosses (h := h) (win := win)) (ρ := (rules 4 : Engine.Rules (pair.setup ∅ 2))) rfl u new hR hn
  refine ⟨e, l, w, rfl, fun q => h1 0 q (by rw [q]; rfl), fun q => by have := h2 _ _ _ q; rw [q] at this; exact this, h3, h4, h5, fun v g live coins f hc tk hf => ?_⟩
  have enter (e' : Outputs (pair.setup ∅ 2)) (he : e'.t = e.t) (c) : Engine.distM 0 ((still ((restBy h win).after layout) table).enter v e' ((g, live), c)) =
      (handed v (Engine.honestPart e')).map fun f => (some (), Path.entered e.t e' v g live f, c) := by
    refine (Engine.Bridge.lawM_ofLaw ..).trans ?_
    rw [show ((restBy h win).after layout).enter v e' ((g, live), c) = _ from (if_pos trivial).trans (congrArg _ (if_pos (he ▸ tk))), ← he]
    rfl
  have path := go v ((g, live), coins) () (Path.entered e.t e v g live f, coins) hc (by rw [enter e rfl]; exact (PMF.mem_support_map_iff ..).2 ⟨f, hf, rfl⟩)
  have one : Leads (h := h) (win := win) (session w₀.runs.length e.t v) (w₀, (g, live), coins) fun r z =>
      r = some () ∧ z = (w, Path.entered e.t e v g live f, l ++ coins) := by
    erw [law_still, Path.ofCoins_serve, serve_serve_pair, fixed_map', PMF.mem_support_map_iff] at path
    obtain ⟨r, hr, e'⟩ := path
    exact ⟨r, hr, congrArg (·.1.1) e', Prod.ext (congrArg (·.1.2) e') (congrArg (·.2) e')⟩
  refine ⟨one, fun hb zero => one.then ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨a, e', ha, he, told, m⟩ := Engine.Witness.Enter.told_entered (rules_ok 4 _ ht) hb path
  rw [enter e' he] at m
  obtain ⟨f', hf', q⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl : f' = f := by simpa using congrArg (·.2.1.1.shared.1.1.drawn v.sid) q
  refine ⟨_, mem_pure _, ?_, rfl⟩
  rw [Path.handed_pub hf' (notMem_empty _) (he ▸ zero)]
  simp only [Option.bind_some, List.getElem?_map, ha, Option.map_some]
  rw [show Engine.Witness.toldBy (layout e.t) a.dg.2 = _ from told, ← he]; rfl
theorem chance_pos {p : Player h win γ} (l : Leads p start fun a t => True ∈ (fixed table (win a t.2.1.1)).support) :
    0 < (((restBy h win).after layout).real (rules 4)).chance fun _ => p := by
  obtain ⟨r, hr, w⟩ := l
  refine pos_of ((restBy h win).after layout) _ _ _ (play_real ((restBy h win).after layout) _ p rfl rfl)
    table (fun z : Oracle => show table z ∈ (Oracle.law z).support by cases z <;> exact mem_unif _) (Witness.mem_then str ?_ (Witness.mem_then r hr ?_))
  · erw [fixed_draws]; exact Moulin.Proof.Wit.pathString_mem (G := box pair ∅ 2)
  · exact (congrArg (_ ∈ PMF.support ·) ((fixed_map' ..).trans (congrArg _ (fixed_map' ..)))).mpr
      ((PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨True, w, rfl⟩, by simp⟩)

/-! ## From early notes to late notes, for a relay that reads no notes -/
def Blind {α : Type} : Relay α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Blind (k b)
  | .ask (.step ..) k => (∀ o l l', k (some (o, l)) = k (some (o, l'))) ∧ ∀ r, Blind (k r)
  | .ask (.oracle _) k | .ask (.corrupt _) k | .ask (.ideal ..) k => ∀ r, Blind (k r)
theorem Blind.bind {p : Relay α} {f : α → Relay β} (b : Blind p) (hf : ∀ a, Blind (f a)) : Blind (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact fun x => ih x (b x)
  | ask x k ih =>
    cases x with
    | step i n y => exact ⟨fun o l l' => congrArg (Prog.bind · f) (b.1 o l l'), fun r => ih r (b.2 r)⟩
    | _ => exact fun r => ih r (b r)
theorem Blind.stopping {p : Relay α} (b : Blind p) : Blind (MoulinUnaided.Witness.Stops.stopping p) := by
  have stop {x r} {q : Relay (Option α)} (h : Blind q) : Blind (if MoulinUnaided.Witness.Stops.Missing x r then .ret none else q) := by
    split_ifs; exacts [trivial, h]
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun x => ih x (b x)
  | ask x k ih =>
    cases x with
    | step i n y => exact ⟨fun o l l' => (if_neg nofun).trans ((congrArg _ (b.1 o l l')).trans (if_neg nofun).symm), fun r => stop (ih r (b.2 r))⟩
    | _ => exact fun r => stop (ih r (b r))
/-- The two logs differ in the notes of release alone. -/
def Held (v w : Log (scheme caps)) : Prop :=
  v.Corrupt = w.Corrupt ∧ v.Started = w.Started ∧ (∀ i n y, (∀ z, y ≠ .release z) → (v.Noted i n y ↔ w.Noted i n y)) ∧
    ∀ p x, Witness.NotedOn v p x → Witness.NotedOn w p x
def Quiet (w : Log (scheme caps)) : Prop := ∀ i n y, ¬ w.Noted i n (.release y)
def isSum : Move (scheme caps) → Bool | .step _ _ (.inr (.sum _)) => true | _ => false
theorem mem_step {g : Middle.Table} {c : Cfg caps} {i n x y} : y ∈ (fixed g ((model caps).answer (.step i n x) c)).support ↔
    if ¬ c.log.Corrupt i ∧ (model caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) then
      ∃ r ∈ (fixed g (((c.state i).step i n x).serve (link caps c.log.Corrupt i) c.shared)).support,
        (some r.1.1, (⟨c.log.add (.step i n x r.1.1.1 r.1.1.2), @update _ _ (fun _ _ => propDecidable _) c.state i r.1.2, r.2⟩ : Cfg caps)) = y
    else y = (none, c) := by
  rw [step_eq]
  split_ifs
  · show y ∈ (PMF.bind (PMF.pure ()) _).support ↔ _
    rw [PMF.pure_bind]; erw [fixed_map', PMF.mem_support_map_iff]
  · exact PMF.mem_support_pure_iff ..
theorem other_log {x : Move (scheme caps)} (hx : ∀ i n y, x ≠ .step i n y) {c : Cfg caps} {w} (e : c.log.Corrupt = w.Corrupt) :
    (model caps).answer x { c with log := w } = (fun r => (r.1, { r.2 with log := w })) <$> (model caps).answer x c ∧
      Leaves (fun r => r.2.log = c.log) ((model caps).answer x c) := by
  cases x with
  | oracle z => exact ⟨rfl, fun _ => rfl⟩
  | step i n x => exact (hx _ _ _ rfl).elim
  | corrupt i => simp only [Model.answer, model, capped, Model.static, false_and, if_false]; exact ⟨rfl, rfl⟩
  | ideal k y =>
    simp only [Model.answer, ← e]; split_ifs
    exacts [⟨by rw [Functor.map_map], Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)⟩, ⟨rfl, rfl⟩]
theorem lift (live) {p : Relay α} (b : Blind p) : ∀ {c : Cfg caps} {w}, Held c.log w →
    ∀ r ∈ (fixed table (p.serve (gate caps live (model caps).answer) c)).support, ∃ w', (r.1, ({ r.2 with log := w' } : Cfg caps)) ∈
      (fixed table (p.serve (gate caps live (answer caps)) { c with log := w })).support ∧ Held r.2.log w' ∧ (p.Calls isSum 0 → Quiet w → Quiet w') := by
  induction p with
  | ret a => intro c w H r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨w, mem_pure _, H, fun _ => id⟩
  | draw d k ih =>
    intro c w H r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨w', m, H', q⟩ := ih y (b y) H r hr
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, m⟩, H', fun s => q (s y)⟩
  | ask x k ih =>
    intro c w H r hr
    rw [show fixed table ((Prog.ask x k).serve _ c) = _ from Middle.fixed_bind' table (gate caps live (model caps).answer x c) _] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have bl : ∀ r, Blind (k r) := by cases x <;> first | exact b.2 | exact b
    suffices ∃ a w₁, (a, ({ y.2 with log := w₁ } : Cfg caps)) ∈ (fixed table (gate caps live (answer caps) x { c with log := w })).support ∧
        k a = k y.1 ∧ Held y.2.log w₁ ∧ (isSum x = false → Quiet w → Quiet w₁) by
      obtain ⟨a, w₁, m₁, e, H₁, q₁⟩ := this
      obtain ⟨w', m, H', q⟩ := ih y.1 (bl _) H₁ r hr
      have no (s : (Prog.ask x k).Calls isSum 0) : isSum x = false := by have := s.1; cases e : isSum x <;> simp_all
      exact ⟨w', mem_then (p := gate caps live (answer caps) x _) _ m₁ (by dsimp only; rw [e]; exact m), H',
        fun s u => q (by simpa using s.2 y.1) (q₁ (no s) u)⟩
    by_cases ho : Open caps live x
    swap
    · obtain ⟨a, e⟩ := gate_shut ho
      rw [e] at hy; cases (PMF.mem_support_pure_iff ..).1 hy
      exact ⟨a, w, by rw [e]; exact mem_pure _, rfl, H, fun _ => id⟩
    rw [gate_open ho] at hy ⊢
    by_cases hx : ∀ i n z, x ≠ .step i n z
    · have e : answer caps x = (model caps).answer x := by cases x <;> first | rfl | exact (hx _ _ _ rfl).elim
      rw [e, (other_log hx H.1).1, fixed_map']
      exact ⟨y.1, w, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩, rfl, Core.fix_leaves table (other_log hx H.1).2 y hy ▸ H, fun _ => id⟩
    push Not at hx
    obtain ⟨i, n, x, rfl⟩ := hx
    have e : (¬ w.Corrupt i ∧ (model caps).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) ↔
        ¬ c.log.Corrupt i ∧ (model caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
      simp only [model, capped, ← H.1, ← H.2.1]
    rw [answer_step, fixed_map']
    rw [mem_step] at hy
    split_ifs at hy with q
    swap
    · subst hy
      exact ⟨none, w, (PMF.mem_support_map_iff ..).2 ⟨(none, _), mem_step.2 (by rw [if_neg (mt e.1 q)]), rfl⟩, rfl, H, fun _ => id⟩
    obtain ⟨u, hu, rfl⟩ := hy
    refine ⟨some (u.1.1.1, Released.notes n x (c.state i) u.1.1.2), w.add (.step i n x u.1.1.1 (Released.notes n x (c.state i) u.1.1.2)),
      (PMF.mem_support_map_iff ..).2 ⟨_, mem_step.2 (by rw [if_pos (e.2 q)]; exact ⟨u, H.1 ▸ hu, rfl⟩), rfl⟩, b.1 ..,
      ⟨Released.corrupt_add.trans (H.1.trans Released.corrupt_add.symm), ?_, fun j m z hz => ?_, fun p y no x' o l σ m s => ?_⟩, fun s u j m z v => ?_⟩
    · funext j m t; exact propext (Released.started_add.trans (H.2.1 ▸ Released.started_add.symm))
    · refine Released.noted_add.trans (((H.2.2.1 j m z hz).or (and_congr_right' (and_congr_right' ?_))).trans Released.noted_add.symm)
      cases z <;> first | exact (hz _ rfl).elim | simp [Released.notes]
    · refine (List.mem_cons.1 m).elim (fun e => ?_) fun m => H.2.2.2 p y (fun _ _ _ _ m => no _ _ _ _ (List.mem_cons_of_mem _ m)) _ _ _ _ m s
      obtain ⟨e₁, e₂, rfl, -, rfl⟩ := Event.step.inj e
      exact no _ _ _ σ (by rw [e₁, e₂]; exact List.mem_cons_self) (by simpa [Released.notes] using s)
    · refine (Released.noted_add.1 v).elim (u _ _ _) fun v => ?_
      have := Released.release_mem v.2.2
      rcases x with _ | x; · cases this
      cases x <;> first | cases this | cases s
/-- A path with early notes is a path with late notes. -/
theorem leads {p : Relay α} {live} {g : Cfg caps} {P L} (c : Can live p g P) (b : Blind p) (H : Held g.log L) (w coins) :
    Leads (h := answer caps) (win := win) (p.via move) (w, ({ g with log := L }, live), coins) fun a t => ∃ g' L', P a g' ∧ Held g'.log L' ∧
      (p.Calls isSum 0 → Quiet L → Quiet L') ∧ t = (w, ({ g' with log := L' }, live), coins) := by
  obtain ⟨r, hr, c⟩ := c.loose
  obtain ⟨L', m, H', q⟩ := lift live b H r hr
  refine ⟨(r.1, w, (_, live), coins), ?_, r.2, L', c, H', q, rfl⟩
  rw [serve_move, fixed_map']
  exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
theorem calls_stopping {c} {p : Relay α} {n} (u : p.Calls c n) : (MoulinUnaided.Witness.Stops.stopping p).Calls c n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun y => ih y (u y)
  | ask x k ih => exact ⟨u.1, fun r => by beta_reduce; split_ifs; exacts [trivial, ih r (u.2 r)]⟩
/-- The same for the relay that stops. -/
theorem stops {p : Relay α} {live} {g : Cfg caps} {P L} (c : Can live p g P) (b : Blind p) (H : Held g.log L) (w coins) :
    Leads (h := answer caps) (win := win) (later p).run (w, ({ g with log := L }, live), coins) fun r t => ∃ a, r = some a ∧ ∃ g' L', P a g' ∧
      Held g'.log L' ∧ (p.Calls isSum 0 → Quiet L → Quiet L') ∧ t = (w, ({ g' with log := L' }, live), coins) := by
  obtain ⟨a, g', hr, c⟩ := c
  obtain ⟨L', m, H', q⟩ := lift live b.stopping H _ hr
  refine ⟨(some a, w, (_, live), coins), ?_, a, rfl, g', L', c, H', fun s => q (calls_stopping s), rfl⟩
  erw [serve_move, fixed_map']
  exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
theorem both {p : Relay α} {live} {g : Cfg caps} {P P' w coins} (c : Can live p g P) (b : Blind p) (u : ∀ a g' L', P a g' → Held g'.log L' →
    (p.Calls isSum 0 → Quiet g.log → Quiet L') → P' a (w, ({ g' with log := L' }, live), coins)) :
    Leads (h := answer caps) (win := win) (p.via move) (w, (g, live), coins) P' ∧
      Leads (h := answer caps) (win := win) (later p).run (w, (g, live), coins) fun r t => ∃ a, r = some a ∧ P' a t :=
  have H : Held g.log g.log := ⟨rfl, rfl, fun _ _ _ _ => .rfl, fun _ _ => id⟩
  ⟨(leads c b H w coins).mono fun a _ ⟨g', L', p, H', q, e⟩ => e ▸ u a g' L' p H' q,
    (stops c b H w coins).mono fun _ _ ⟨a, r, g', L', p, H', q, e⟩ => ⟨a, r, e ▸ u a g' L' p H' q⟩⟩

/-! ## What the relays call -/
theorem blind_go (i n x) : Blind (go i n x) := ⟨fun _ _ _ => rfl, fun _ => trivial⟩
theorem blind_look (y) : Blind (Witness.look y) := fun _ => trivial
theorem blind_round (n x p) : Blind (round n x p) := (blind_go ..).bind fun _ => (blind_go ..).bind fun _ => (blind_look _).bind fun _ => trivial
theorem blind_vow (n x p) : Blind (vow n x p) := (blind_go ..).bind fun _ => (blind_go ..).bind fun _ => (blind_look _).bind fun _ =>
  (blind_look _).bind fun _ => (blind_go ..).bind fun _ => (blind_go ..).bind fun _ => trivial
theorem blind_both (n x) : Blind (Path.both n x) := (blind_go ..).bind fun _ => (blind_go ..).bind fun _ => trivial
theorem blind_keygen : Blind keygen := (blind_round ..).bind fun _ => (blind_round ..).bind fun _ => (blind_vow ..).bind fun _ =>
  (blind_round ..).bind fun _ => (blind_vow ..).bind fun _ => (blind_both ..).bind fun _ => trivial
theorem blind_bet (key msg) : Blind (bet key msg) := fun _ _ _ _ => trivial
theorem blind_sign (key pub msg) : Blind (sign key pub msg) := (blind_round ..).bind fun _ => (blind_vow ..).bind fun _ => (blind_both ..).bind fun _ =>
  (blind_round ..).bind fun _ => (blind_round ..).bind fun _ => (blind_round ..).bind fun _ => (blind_round ..).bind fun _ =>
  (blind_go ..).bind fun _ => (blind_go ..).bind fun _ => trivial
theorem blind_halt (key msg) : Blind (halt key msg) := by
  have a (i x) : Blind (acts i x) := (blind_look _).bind fun _ => (blind_go ..).bind fun _ => (blind_look _).bind fun _ => trivial
  exact .bind ((blind_round ..).bind fun _ => (blind_vow ..).bind fun _ => (blind_both ..).bind fun _ => trivial) fun _ => (a _ _).bind fun _ =>
    (a _ _).bind fun _ => .bind ((blind_look _).bind fun _ => (blind_round ..).bind fun _ => (a _ _).bind fun _ => (a _ _).bind fun _ => trivial)
    fun _ => (blind_bet _ _).bind fun _ => trivial
section
open Prog.Calls
/-- A mark that weighs at most `a` on the oracles and `b` on looks and on steps of parties 0 and 1 other than round 4. -/
structure Weighs (c : Move (scheme caps) → Bool) (a b : ℕ) : Prop where
  oracle : ∀ z, (c (.oracle z)).toNat ≤ a
  look : ∀ y, (c (.ideal none (.inr (.inr y)))).toNat ≤ b
  step : ∀ i ≤ 1, ∀ n x, isSum (.step i n x) = false → (c (.step i n x)).toNat ≤ b
variable {c : Move (scheme caps) → Bool} {a b : ℕ} (W : Weighs c a b)
include W
theorem calls_go {i} (hi : i ≤ 1) (n x) (s : isSum (.step i n x) = false) : (go i n x).Calls c b := ((Prog.Calls.call _).mono (W.step i hi n x s)).map
theorem calls_look (y) : (Witness.look y).Calls c b := (Prog.Calls.call _).mono (W.look y)
theorem calls_round (n x p) (s : ∀ i, isSum (.step i n x) = false) : (round n x p).Calls c (3 * b) :=
  bind_le (calls_go W zero_le_one _ _ (s _)) (fun _ => bind_le (calls_go W le_rfl _ _ (s _)) (fun _ => bind_le (calls_look W _) (fun _ => pure _ 0) le_rfl)
    le_rfl) (by omega)
theorem calls_both (n x) (s : ∀ i, isSum (.step i n x) = false) : (Path.both n x).Calls c (2 * b) :=
  bind_le (calls_go W zero_le_one _ _ (s _)) (fun _ => bind_le (calls_go W le_rfl _ _ (s _)) (fun _ => pure _ 0) le_rfl) (by omega)
theorem calls_vow (n x p) (s : ∀ i, isSum (.step i n (.inr x)) = false) : (vow n x p).Calls c (6 * b) :=
  bind_le (calls_go W zero_le_one _ _ (s _)) (fun _ => bind_le (calls_go W le_rfl _ _ (s _)) (fun _ => bind_le (calls_look W _) (fun _ =>
    bind_le (calls_look W _) (fun _ => calls_both W n (.inr .committed) fun _ => rfl) le_rfl) le_rfl) le_rfl) (by omega)
theorem calls_keygen : keygen.Calls c (23 * b) :=
  bind_le (calls_round W _ _ _ fun _ => rfl) (fun _ => bind_le (calls_round W _ _ _ fun _ => rfl) (fun _ => bind_le (calls_vow W _ _ _ fun _ => rfl)
    (fun _ => bind_le (calls_round W _ _ _ fun _ => rfl) (fun _ => bind_le (calls_vow W _ _ _ fun _ => rfl)
      (fun _ => bind_le (calls_both W _ _ fun _ => rfl) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
theorem calls_bet (key msg) : (bet key msg).Calls c (4 * a) := by
  have o (z) : (oracle z).Calls c a := (Prog.Calls.call _).mono (W.oracle z)
  exact bind_le (o _) (fun _ => bind_le (a := a + a) (bind_le (o _) (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) (by omega))
    (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
theorem calls_load (key) : (load key).Calls c (11 * b) :=
  bind_le (calls_round W _ _ _ fun _ => rfl) (fun _ => bind_le (calls_vow W _ _ _ fun _ => rfl)
    (fun _ => bind_le (calls_both W _ _ fun _ => rfl) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
theorem calls_acts {i} (hi : i ≤ 1) (x) (s : isSum (.step i 2 x) = false) : (acts i x).Calls c (3 * b) :=
  bind_le (calls_look W _) (fun _ => bind_le (calls_go W hi _ _ s) (fun _ => bind_le (calls_look W _) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
theorem calls_rounds (key y msg) : (rounds23 key y msg).Calls c (10 * b) :=
  bind_le (calls_look W _) (fun _ => bind_le (calls_round W _ _ _ fun _ => rfl) (fun _ => bind_le (calls_acts W zero_le_one _ rfl)
    (fun _ => bind_le (calls_acts W le_rfl _ rfl) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) (by omega)
theorem calls_halt (key msg) : (halt key msg).Calls c (4 * a + 27 * b) :=
  bind_le (calls_load W _) (fun _ => bind_le (calls_acts W zero_le_one _ rfl) (fun _ => bind_le (calls_acts W le_rfl _ rfl) (fun _ =>
    bind_le (calls_rounds W ..) (fun _ => bind_le (calls_bet W ..) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
end
theorem no_sum : Weighs isSum 0 0 := ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ s => by rw [s]; rfl⟩
theorem session_calls {c : Engine.Move (restBy h win).face → Bool} {k : ℕ} (hc : ∀ y, (∀ x, y ≠ .base x) → (c y).toNat ≤ k)
    (o) (t : Job pair ∅ 2) (v) : (session (h := h) (win := win) o t v).Calls c (k * 100) := by
  let T {β : Type} (p : Coin.Prog (Engine.Move (restBy h win).face) Engine.Move.Reply β) (n : ℕ) := (ofCoins p).Calls c n
  have bind {β γ : Type} {p : Coin.Prog _ _ β} {g : β → Coin.Prog _ _ γ} {a b} (u : T p a) (h' : ∀ x, T (g x) b) : T (p >>= g) (a + b) := by
    show (ofCoins (p >>= g)).Calls c _
    rw [ofCoins_bind']; exact u.bind h'
  have one (y) (u : ∀ x, y ≠ .base x) : T (Coin.call y) k := ⟨hc y u, fun _ => trivial⟩
  have each {β γ : Type} {g : β → Coin.Prog _ _ γ} (u : ∀ x, T (g x) k) (l : List β) : T (l.mapM g) (k * l.length) := by
    induction l with
    | nil => trivial
    | cons x l ih =>
      rw [List.mapM_cons]
      exact Prog.Calls.mono (bind (u x) fun _ => bind (b := 0) ih fun _ => trivial) (by simp only [List.length_cons]; nlinarith)
  have roll {β : Type} (d : β) {g} (u : ∀ x y, T (g x y) k) :
      T (Engine.Witness.roll (t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)) d g) (k * 4) := by
    refine Prog.Calls.mono (bind (b := 0) (each (fun x => u _ _) _) fun _ => trivial) (Nat.mul_le_mul_left k ?_)
    rw [List.length_zipIdx, List.length_append, length_sort, length_sort]
    exact add_le_add (card_le_univ _) (card_le_univ _)
  have fold {β : Type} {g : β → ℕ → Coin.Prog _ _ β} (u : ∀ r x, T (g r x) (k * 4)) (l : List ℕ) (r) : T (l.foldlM g r) (k * 4 * l.length) := by
    induction l generalizing r with
    | nil => trivial
    | cons x l ih =>
      rw [List.foldlM_cons]
      exact Prog.Calls.mono (bind (u r x) ih) (by simp only [List.length_cons]; nlinarith)
  unfold session relaysAt
  refine Prog.Calls.mono (bind (a := k * 4) (b := k * 4 * 21 + k) (roll _ fun _ _ => ?_) fun first => bind ?_ fun _ => ?_) (by omega)
  · exact one _ nofun
  · refine Prog.Calls.mono (fold (fun _ _ => ?_) _ first) (by
      rw [List.length_range]; exact Nat.mul_le_mul_left _ (by cases Layout.kindOf t <;> simp [Layout.Kind.last]))
    refine roll _ fun _ _ => ?_
    exact one _ nofun
  · exact one _ nofun
theorem move_calls {c : Engine.Move (restBy h win).face → Bool} {p : Relay α} {k} (u : p.Calls (fun x => c (.base (.inl x))) k) :
    (p.via (move (h := h) (win := win))).Calls c k :=
  (Prog.Calls.via (k := 1) (fun x => by cases x <;> exact ((Prog.Calls.call _).mono (one_mul _).ge).map) u).mono (one_mul _).le
theorem meets {A : Player (answer caps) ((model caps).unreleased 4) (Forgery τ)} {M} (hM : M ≤ 256)
    (u : ∀ (c : Engine.Move (restBy (answer caps) ((model caps).unreleased 4)).face → Bool) a b, Weighs (fun x => c (.base (.inl x))) a b →
      (∀ y, (∀ x, y ≠ .base x) → (c y).toNat ≤ b) → A.Calls c (4 * a + M * b)) : Meets (fun _ => A) 4 M := by
  refine ⟨Path.pair_ok, rfl, ⟨by decide, by decide, by norm_num, by norm_num⟩,
    fun _ => ((u _ 1 0 ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩ fun y n => ?_).mono (by omega)).law,
    fun _ => ((u _ 0 1 ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩ fun _ _ => Bool.toNat_le _).mono (by omega)).law, by omega⟩
  cases y <;> first | exact (n _ rfl).elim | exact le_rfl
theorem calls_opening {c : Engine.Move (restBy h win).face → Bool} {a b} (W : Weighs (fun x => c (.base (.inl x))) a b)
    (e : ∀ y, (∀ x, y ≠ .base x) → (c y).toNat ≤ b) : (opening (h := h) (win := win)).Calls c (123 * b) :=
  Prog.Calls.bind_le (session_calls e ..) (fun _ => move_calls (calls_keygen W)) (by omega)
end MoulinUnaided.Joined.Late.Witness
