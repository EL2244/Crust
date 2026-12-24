import Rime.Reasons.Statement.AnyReason
import Rime.Reasons.Proof.All
import Rime.Reasons.Proof.Formulas
/-! # Rime with reasons: each rule is the game that shows secrets under explainBy -/
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Quantum
open Rime.Model.Hosted (pointwise_one plain_kept tree_shadow)
open Rime.Model.Adaptive.Cost (serve_calls up_calls)
open Rime.Model.Adaptive.Lifting (under_bare under_skel)
variable {ρ : Row} {W : World ρ.n} {Φ : Face (signer ρ W)} {read : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans} {D : Type}
  {g : Rule ρ W D} {c κ : ℕ}

theorem publicPart_eq (s : Model.State ρ W) : publicPart s = blank s := by
  have e : (publicRun : Run (setting ρ W) → _) = blankInst := funext fun a => by cases a <;> rfl
  unfold publicPart blank; rw [e]; rfl
theorem width_le (hρ : ρ ∈ allowed) (W : World ρ.n) : (setting ρ W).width ≤ 15 := by
  obtain ⟨z, -⟩ := Closed.entry ρ hρ
  have a := (Costs.parts_length (setting ρ W)).trans z.P; have b := z.n
  unfold Setting.width; change ρ.n + _ ≤ 15; omega
theorem still_keysAt {k} (hk : ∀ j a r, Live.Sure (k j a r)) (y : Move ρ W) (s) : NoDraw (keysAt k y s) := by
  cases y <;> try trivial
  exact Hop.noDraw_map _ ((Live.Sure.test _).bind fun _ => (Live.Sure.need _).bind fun ⟨_, _⟩ => (Live.Sure.need _).bind fun _ => hk ..)
theorem keysAt_shown (t : Control.Table (signer ρ W)) (y : Move ρ W) {s : Model.State ρ W} (h : Inv s) :
    Live.ev t (keysAt (keysFrom (Live.ev t ((secrets W).tell y s))) y (blank s)) = Live.ev t (keysAt roundKeys y s) := by
  have told : Live.ev t ((secrets W).tell y s) = (Live.val t (shownAt y s)).getD .none := Live.ev_map ..
  rw [told]
  obtain ⟨seed, vk, p, runs, procs, kept, log⟩ := s
  cases y <;> try rfl
  rename_i m r
  rw [keysAt, keysAt, Live.ev_map, Live.ev_map]
  refine congrArg (fun o : Option (List Key) => o.getD []) ?_
  show Live.val t _ = Live.val t _
  simp only [shownAt, blank, Live.val_bind, Live.val_need, List.getElem?_map]
  rcases p with _ | p
  · simp [Live.val_test]
  rcases e : runs[m]? with _ | ⟨j, _ | a⟩
  · simp
  · simp
  simp only [Option.map_some, Option.bind_some, Live.val_test, Option.isSome_some, if_true, val_attempt, Live.val_pure,
    Option.getD_some, keys_from t j (h.lens _ (List.mem_of_getElem? e) a rfl)]
theorem only_keysAt (v) (y : Move ρ W) (s) : Keygen.Asks Plain (keysAt (keysFrom v) y s) := by
  cases y <;> try trivial
  rename_i m r
  refine Keygen.asks_bind (show Only _ from (Only.test _).bind fun _ => (Only.need _).bind fun ⟨_, _⟩ => (Only.need _).bind fun a => ?_)
    fun _ => trivial
  cases a <;> cases r <;> unfold keysFrom <;> first
    | exact .pure _ | exact Only.bind (Only.mapM fun j => .H (x := .pairKey (v.pairs.getD j.val 0)) trivial) fun _ => .pure _
theorem cost_keysAt (v) (y : Move ρ W) (s) : Law.Calls (fun _ => true) (keysAt (keysFrom v) y s) (2 * (setting ρ W).width + 1) := by
  cases y <;> try trivial
  exact Law.calls_map.2 ((Model.Cost.bind (Model.cost_test _) fun _ => Model.Cost.bind (Model.cost_need _) fun ⟨_, _⟩ =>
    Model.Cost.bind (Model.cost_need _) fun _ => cost_spiltKeys ..).mono (by omega))
theorem joint_by (x : Tests) (y : Move ρ W) (e : Model.State ρ W × History ρ W D) (s : Model.State ρ W) :
    twice (explainsBy read g) (host (secrets W) x Φ) (.inr y) (e, s) =
    (answer (secrets W) x y s).via Φ.text >>= fun r =>
      (if refuses y r.1.1 then (keysAt (keysFrom r.1.2) y e.1 >>= fun k => g.say k r.1.2 y e.1 e.2).via fun z => (read z).via Φ.shown
        else pure g.quiet) >>= fun w => (fun s' => ((r.1.1, w), (s'.getD e.1, ⟨y, r.1.1, w⟩ :: e.2), r.2)) <$>
          (track y r.1.1 e.1).run.via fun z => (read z).via Φ.shown := by
  show _ <$> ((answer (secrets W) x y s).via Φ.text >>= fun r => Prog.serve _ _ r.2) = _
  rw [bind_map']
  refine congrArg _ (funext fun r => ?_)
  show _ <$> Prog.serve (host (secrets W) x Φ) ((if refuses y r.1.1 then
    here read (keysAt (keysFrom r.1.2) y e.1 >>= fun k => g.say k r.1.2 y e.1 e.2) else pure g.quiet) >>= fun w =>
    (fun s' => ((r.1.1, w), s'.getD e.1, ⟨y, r.1.1, w⟩ :: e.2)) <$> here read (track y r.1.1 e.1).run) r.2 = _
  rw [serve_bind, bind_map']
  split
  · simp only [serve_here, Adaptive.serve_map, map_bind', map_map']
  · show _ <$> Prog.serve _ _ r.2 = _
    rw [Adaptive.serve_map, serve_here, map_map', map_map']; rfl
/-- A move of the game with a rule, at a table. -/
theorem fixed_rule {G} {t : Control.Table (signer ρ W)} (ht : ∀ z, fixed G (Φ.text z) = .pure (t z)) (x : Tests) (y : Move ρ W)
    (s : Model.State ρ W × History ρ W D) : fixed G (g.host x Φ (.inr y) s) = (fixed t (Model.answer x y s.1)).bind fun r =>
      (if refuses y r.1 then fixed t (g.say (Live.ev t (keysAt roundKeys y s.1)) (Live.ev t ((secrets W).tell y s.1)) y (blank s.1) s.2)
        else .pure g.quiet).map fun d => ((r.1, d), r.2, ⟨y, r.1, d⟩ :: s.2) := by
  rw [Rule.host, fixed_map, Sim.fixed_via ht, answer, fixed_bind, PMF.map_bind]
  congr 1; funext r
  rw [fixed_map, PMF.map_comp]
  split
  · simp only [Rule.tell, fixed_bind, Live.fixed_of_noDraw t (still_secrets y s.1),
      Live.fixed_of_noDraw t (still_keysAt sure_roundKeys y s.1), PMF.pure_bind, publicPart_eq]
    rfl
  · rfl
theorem rule_keeps (few : ρ.n ≤ 5) (st : Φ.Steady) (G) (x : Tests) (y) (s : Model.State ρ W × History ρ W D) (inv : Inv s.1) :
    ∀ r ∈ (fixed G (g.host x Φ y s)).support, Inv r.2.1 := fun r m => by
  choose t ht using fun z => Sim.Drawless.pure G (st.2.2 z)
  rcases y with o | y
  · rw [Rule.host, fixed_map, PMF.mem_support_map_iff] at m
    obtain ⟨_, -, rfl⟩ := m; exact inv
  · rw [fixed_rule ht, PMF.mem_support_bind_iff] at m
    obtain ⟨u, m, e⟩ := m
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
    exact (tracks few x y inv u m).1
theorem follows_by (few : ρ.n ≤ 5) (st : Φ.Steady) (same : ∀ z, Plain z → (read z).via Φ.shown = Φ.text z) (fit : g.Fits read c)
    (x k least weak A) : g.chance x Φ k least weak A = chance (secrets W) x Φ k least weak (explainBy read g A) := by
  have := st.1
  have joint : chance (secrets W) x Φ k least weak (explainBy read g A) =
      (Game.on Φ.ν ((fun y => (y.1, (opened y.1, []), y.2)) <$> setup.via Φ.text) (twice (explainsBy read g) (host (secrets W) x Φ))
        fun a u => (final k least weak (a, 0) u.2).via Φ.text).chance A := by
    rw [Tops.chance_plain, Tops.plain, chance_on, chance_on]
    congr 2
    unfold play explainBy
    simp only [map_bind', map_map', Adaptive.serve_map, serve_serve]
  rw [joint]
  refine on_eq Φ.ν (fun s => ((blank s.1, s.2), s.1)) (Inv ·.1) (fun G => ?_)
    (fun G y s inv => ⟨?_, rule_keeps few st G x y s inv⟩) (fun _ _ => by rfl) A
  all_goals choose t ht using fun z => Sim.Drawless.pure G (st.2.2 z)
  · rw [fixed_map, fixed_map, Sim.fixed_via ht, PMF.map_comp]
    refine ⟨bind_congr fun y m => by simp only [comp_apply, (opens y m).2], fun y m => ?_⟩
    obtain ⟨u, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (opens u m').1
  rcases y with o | y
  · show fixed G (_ <$> (((·, s.1) <$> Φ.shown o) >>= _)) = (fixed G ((·, s) <$> Φ.shown o)).map _
    rw [← fixed_map, map_bind', bind_map', map_map']; rfl
  have at' {β : Type} {p : Y (signer ρ W) β} (o : Only p) (n : Live.Sure p) :
      fixed G (p.run.via fun z => (read z).via Φ.shown) = .pure (Live.val t p) := by
    rw [via_only same o, Sim.fixed_via ht, Live.fixed_of_noDraw t n]; rfl
  rw [fixed_rule ht, joint_by, fixed_bind, Sim.fixed_via ht, fixed_told t (secrets W) still_secrets, PMF.bind_map, PMF.map_bind]
  refine bind_congr fun r m => ?_
  obtain ⟨-, next, only⟩ := tracks (g := t) few x y inv r m
  simp only [comp_apply, fixed_bind, fixed_map, at' only (sure_track ..), PMF.pure_map, next, PMF.map_comp]
  split
  · rw [Hop.via_bind, fixed_bind, via_only same (only_keysAt ..), Sim.fixed_via ht,
      Live.fixed_of_noDraw t (still_keysAt (sure_spiltKeys _) y _), PMF.pure_bind, keysAt_shown t y inv,
      (fit _ _ y (blank s.1) _).2 inv.label, Sim.fixed_via ht]; rfl
  · rw [PMF.pure_map]; exact PMF.pure_bind ..

section
variable (few : ∀ z, Law.Calls (fun _ => true) (read z) κ) (wd : (setting ρ W).width ≤ 15) (fit : g.Fits read c)
include few wd fit
theorem counts_by {m : Φ.O ⊕ Move ρ W → Bool} {a b : Bool} (ha : ∀ o, m (.inl o) = a) (hb : ∀ y, m (.inr y) = b) :
    (∀ y s, Sum.isLeft y → Law.Calls m (explainsBy read g y s) a.toNat) ∧
    ∀ y s, ¬ Sum.isLeft y → Law.Calls m (explainsBy read g y s) (a.toNat * (κ * (c + 50)) + b.toNat) := by
  constructor <;> rintro (o | y) s u
  · exact ⟨by rw [ha], fun _ => trivial⟩
  · cases u
  · exact (u rfl).elim
  refine calls_le (n := b.toNat) (calls_call _ (by rw [hb])) (fun r => calls_add
    (calls_ite (here_calls few ha (calls_add (cost_keysAt r.2 y s.1) fun k => (fit k r.2 y s.1 s.2).1)) (calls_pure _)) fun _ => Law.calls_map.2 (here_calls few ha (cost_track y r.1 s.1))) ?_
  rw [← mul_add, add_comm, mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
omit few wd fit in
variable (read g) in
def layerBy (α : Type) : Layer (Model.Keys ρ W) (Replies Φ D) α (Model.Keys ρ W) (Replies Φ ShownValues) α where
  σ := Model.State ρ W × History ρ W D
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, opened vk, [])
  host y s := Cost.up (explainsBy read g y s)
  last f _ := pure f
omit few wd fit in
theorem layerBy_run {α : Type} (A : Player Φ D α) : (layerBy read g α).run A = explainBy read g A := funext fun vk => by
  rw [← Cost.aside_up (layerBy read g α).ν (explainBy read g A vk)]
  refine congrArg (aside _) ?_
  unfold explainBy Cost.up
  rw [Hop.via_map, Hop.via_serve]
  rfl
theorem costs_by {α : Type} (A : Player Φ D α) (N) (hN : Sends Sum.isLeft A N) : Sends Sum.isLeft (explainBy read g A) N ∧
    (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (explainBy read g A i) (q + κ * (c + 50) * N)) ∧
    ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (κ * (c + 50) * (N + 2))).Bounds Sum.isLeft (explainBy read g A) := by
  have left := counts_by few wd fit (m := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) fun _ => rfl
  have right := counts_by few wd fit (m := (!Sum.isLeft ·)) (a := false) (b := true) (fun _ => rfl) fun _ => rfl
  simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, zero_add] at left right
  refine ⟨fun vk => Law.calls_map.2 (Law.calls_mono (serve_calls right.1 right.2 _ _ 0 N (.inl rfl) (hN _)) (by omega)),
    fun q hq vk => Law.calls_map.2 (Law.calls_mono (serve_calls left.1 left.2 _ _ q N (.inr (hq _)) (hN _)) (by omega)), fun v hv => ?_⟩
  have s : (layerBy read g α).Steps Sum.isLeft (onBelow Sum.isLeft) (fun _ => True) (κ * (c + 50)) :=
    ⟨fun _ => trivial, fun y k h _ => Law.spends_of_calls (up_calls (left.2 y k h)) le_rfl fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  have o := (Pass.owns _ _ _ _ _ _ _ _ (layerBy read g α) Sum.isLeft (onBelow Sum.isLeft) A N hN).1 _ _ s
  rw [← layerBy_run]
  refine Pass.bounds_layer (L := layerBy read g α) (opened fun _ => none, []) ?_ o hv
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
theorem lifts_by : Law.Pointwise Sum.isLeft Sum.isLeft 1 (explainsBy read g) ∧ ∀ (F : QuantumAdversary Φ D) q d h N,
    F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft (fun i => (F.tree i).skel) N →
    let F' : QuantumAdversary Φ ShownValues :=
      ⟨F.S, F.start, fun vk => Hosted.tree (explainsBy read g) (fun a _ => .ret a) (F.tree vk) (opened vk, [])⟩
    F'.shadow = explainBy read g F.shadow ∧ F'.Caps Sum.isLeft 1 q d (h + κ * (c + 50) * N) ∧
    Sends Sum.isLeft (fun i => (F'.tree i).skel) N ∧ ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
      F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d (h + κ * (c + 50) * N) := by
  have one : ∀ y s, Sum.isLeft y → ∃ z, ∃ m : Replies Φ ShownValues z → Replies Φ D y,
      Sum.isLeft z ∧ explainsBy read g y s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s u
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases u]
  have left := counts_by few wd fit (m := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) fun _ => rfl
  have right := counts_by few wd fit (m := (!Sum.isLeft ·)) (a := false) (b := true) (fun _ => rfl) fun _ => rfl
  simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, zero_add] at left right
  refine ⟨pointwise_one _ one, fun F q d n N u hN => ?_⟩
  have plain f s (u : Law.Plain Sum.isLeft f 1) := plain_kept (γ := F.S.V) (o := Sum.isLeft) (o' := Sum.isLeft) _ one f s 1 u
  have skel (i) := Law.calls_mono (m := n + κ * (c + 50) * N)
    (under_skel _ id left.1 left.2 (fun f s u => (plain f s u).1) _ (opened i, []) q d n N (u.2 i) (hN _)) (by omega)
  refine ⟨funext fun i => tree_shadow .., ⟨u.1, fun i => caps_of_skel (under_bare _ id plain _ _ _ _ _ (u.2 _)) (skel i)⟩,
    fun i => Law.calls_mono (under_skel _ id right.1 right.2 (fun f s u => (plain f s u).1) _ _ q d n N (u.2 _) (hN _)) (by omega),
    fun enc enc' code v => ⟨v.1, fun i => caps_of_skel (under_bare _ id (fun f s v => ?_) _ _ _ _ _ (v.2 _)) (skel i)⟩⟩
  obtain ⟨z | y, v, rfl⟩ := v
  · exact ⟨rfl, .inl z, rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
  · cases v
end

theorem both_readers {P P' : (Φ : Face (signer ρ W)) → ((z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) → ℕ → Prop} (h : Readers P)
    (h' : Readers P') : Readers fun Φ read κ => P Φ read κ ∧ P' Φ read κ :=
  ⟨⟨h.1, h'.1⟩, fun w hw => let ⟨a, b, c⟩ := h.2 w hw; let ⟨a', b', c'⟩ := h'.2 w hw
    ⟨fun whole => ⟨a whole, a' whole⟩, ⟨b, b'⟩, c, c'⟩⟩
theorem anyReason : AnyReason := fun ρ hρ W => (both_readers (reads_same hρ) reads_few).imp fun _ _ _ h _ _ _ fit =>
  ⟨follows_by (allowed_sizes ρ hρ).1.2.2 h.1.1 h.1.2 fit, costs_by h.2 (width_le hρ W) fit, lifts_by h.2 (width_le hρ W) fit⟩

/-! ## The two rules -/
theorem sure_own (k v) (y : Move ρ W) (s l) : NoDraw ((ownRule W).say k v y s l) :=
  sure_whyWith _ (fun _ _ _ => .pure _) (fun _ _ _ => (Live.Sure.test _).bind fun _ => .pure _) y s
theorem own_value (t : Control.Table (signer ρ W)) (y : Move ρ W) {s : Model.State ρ W} (h : Inv s) (l) :
    Live.ev t ((ownRule W).say (Live.ev t (keysAt roundKeys y s)) (Live.ev t ((secrets W).tell y s)) y (blank s) l) =
      Live.ev t ((reasons W).tell y s) := by
  refine Eq.trans ?_ (why_from t y h)
  rw [← keysAt_shown t y h]
  generalize Live.ev t ((secrets W).tell y s) = v
  generalize blank s = e
  cases y <;> try rfl
  rename_i m r
  rw [keysAt, Live.ev_map]
  change Live.val t (whyWith W.C (fun _ _ _ => pure ((Live.val t (do
    test e.description.isSome; let (j, a) ← need e.runs[m]?; keysFrom v j (← need a) r)).getD []))
    (fun _ _ _ => do test (v.box ≠ []); pure v.box) (.deliver m r) e) = _
  simp only [whyFrom, whyWith, Live.val_bind, Live.val_need, Live.val_pure, Live.val_test]
  rcases e.description with _ | p
  · rfl
  rcases e.runs[m]? with _ | ⟨j, _ | a⟩
  · rfl
  · rfl
  have some : ∃ k, Live.val t (keysFrom v j a r) = some k := by
    cases a <;> cases r <;> try exact ⟨_, rfl⟩
    simp only [keysFrom, Live.val_bind, Live.val_mapM', Live.val_H, Live.mapM_some, Option.bind_some, Live.val_pure]
    exact ⟨_, rfl⟩
  obtain ⟨k, e⟩ := some
  simp [e]
theorem own_chance (few : ρ.n ≤ 5) (st : Φ.Steady) (x k least weak A) :
    (ownRule W).chance x Φ k least weak A = chance (reasons W) x Φ k least weak A := by
  have := st.1
  rw [Tops.chance_plain]
  refine on_eq Φ.ν (·.1) (Inv ·.1) (fun G => ?_) (fun G y s inv => ⟨?_, rule_keeps few st G x y s inv⟩) (fun _ _ => by rfl) A
  all_goals choose t ht using fun z => Sim.Drawless.pure G (st.2.2 z)
  · rw [fixed_map, Sim.fixed_via ht, PMF.map_comp]
    refine ⟨(PMF.map_id _).symm, fun y m => ?_⟩
    obtain ⟨u, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (opens u m').1
  rcases y with o | y
  · show fixed G ((·, s.1) <$> Φ.shown o) = (fixed G ((·, s) <$> Φ.shown o)).map _
    rw [← fixed_map, map_map']
  refine ((Sim.fixed_via ht _).trans (fixed_told t (reasons W) still_reasons x y s.1)).trans ?_
  rw [fixed_rule ht, PMF.map_bind, PMF.map]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.map_comp, Live.fixed_of_noDraw t (sure_own ..), own_value t y inv, comp_apply]
  split <;> rw [PMF.pure_map] <;> rfl
theorem only_own (few : ρ.n ≤ 5) (k v) (y : Move ρ W) {s : Model.State ρ W} (h : ∀ p ∈ s.description, p.name.length < 256) (l) :
    Keygen.Asks Plain ((ownRule W).say k v y s l) := by
  cases y
  case deliver m r =>
    exact Only.needed fun p e => (Only.need _).bind fun ⟨j, _⟩ => (Only.need _).bind fun a => (Only.test _).bind fun _ =>
      (Only.pure _).bind fun _ => only_roundWhy few (h p e) ..
  case name p => exact only_whyFrom few v (.name p) h
  case start j => exact only_whyFrom few v (.start j) h
  case recover j r => exact only_whyFrom few v (.recover j r) h
  case ack j gid => exact only_whyFrom few v (.ack j gid) h
  case request m y => exact only_whyFrom few v (.request m y) h
theorem cost_own (k v) (y : Move ρ W) (s l) : Law.Calls (fun _ => true) ((ownRule W).say k v y s l) (50 * ((setting ρ W).width + 1) ^ 2) :=
  cost_whyWith _ (fun _ _ _ => .pure _) (fun _ _ _ => (Model.Cost.bind (Model.cost_test _) fun _ => .pure0 _).mono (by omega)) y s
theorem only_sender (few : ρ.n ≤ 5) {p : Description (setting ρ W)} (h : p.name.length < 256) (i k a r) : Only (senderWhy p i k a r) := by
  have n := Whole.num_lt (G := setting ρ W) few
  cases a <;> cases r <;> unfold senderWhy <;> try exact .pure _
  refine .guard fun t => .firstOf (.naming fun j m => ?_) (.last (.pure _))
  refine (Only.H (x := .pair ..) ⟨n _, n _⟩).bind fun _ => (Only.H (x := .tag ..) ?_).bind fun _ => (Only.test _).bind fun _ =>
    (Only.H (x := .description _) h).bind fun _ => (Only.H (x := .pad _) trivial).bind fun _ =>
    (Only.H (x := .dealDigest ..) (Whole.hide_lt few ..)).bind fun _ => .test _
  have := Whole.sent_lt (G := setting ρ W) few j i; have := t.2 j m; show _ < _; omega
theorem cost_sender (p : Description (setting ρ W)) (i k a r) : Cost (5 * (setting ρ W).width) (senderWhy p i k a r) := by
  cases a <;> cases r <;> simp only [senderWhy] <;> try exact .pure _
  exact (cost_firstOf (cost_orSay (cost_test _)) (cost_firstOf (cost_naming (len_below _) fun _ => Cost.bind (cost_H _) fun _ =>
    Cost.bind (cost_H _) fun _ => Cost.bind (cost_test _) fun _ => Cost.bind (cost_H _) fun _ => Cost.bind (cost_H _) fun _ =>
    Cost.bind (cost_H _) fun _ => cost_test _) (cost_last (.pure0 _)))).mono (by omega)
theorem rules : Rules := fun ρ hρ W => (reads_same hρ).imp fun Φ read _ h => by
  have few := (allowed_sizes ρ hρ).1.2.2
  have wd := width_le hρ W
  have fit : (ownRule W).Fits read 12800 := fun k v y s l =>
    ⟨Law.calls_mono (cost_own k v y s l) (by nlinarith), fun u => via_only h.2 (only_own few k v y u l)⟩
  refine ⟨fit, fun k v y s l => ?_, own_chance few h.1⟩
  have three (m e parcel) : Law.Calls (fun _ => true) ((bySender W).say k v (.deliver m (.three e parcel)) s l) 12800 ∧
      ((∀ p ∈ s.description, p.name.length < 256) → Keygen.Asks Plain ((bySender W).say k v (.deliver m (.three e parcel)) s l)) :=
    ⟨(Model.Cost.bind (Model.cost_need _) fun _ => Model.Cost.bind (Model.cost_need _) fun ⟨_, _⟩ =>
      Model.Cost.bind (Model.cost_need _) fun _ => cost_sender ..).mono (by omega),
    fun u => Only.needed fun p e => (Only.need _).bind fun ⟨_, _⟩ => (Only.need _).bind fun _ => only_sender few (u p e) ..⟩
  cases y
  case deliver m r =>
    cases r
    case three e parcel => exact ⟨(three m e parcel).1, fun u => via_only h.2 ((three m e parcel).2 u)⟩
    case one e => exact fit k v (.deliver m (.one e)) s l
    case two e => exact fit k v (.deliver m (.two e)) s l
    case four e => exact fit k v (.deliver m (.four e)) s l
  case name p => exact fit k v (.name p) s l
  case start j => exact fit k v (.start j) s l
  case recover j r => exact fit k v (.recover j r) s l
  case ack j gid => exact fit k v (.ack j gid) s l
  case request m y => exact fit k v (.request m y) s l
theorem differ : Differ := fun ρ W t p n => by
  let i : Party (setting ρ W) := ⟨2, n⟩
  let j₀ : Party (setting ρ W) := ⟨0, by change 0 < ρ.n; omega⟩
  let j₁ : Party (setting ρ W) := ⟨1, by change 1 < ρ.n; omega⟩
  have l₀ : j₀ < i := Nat.zero_lt_two
  have l₁ : j₁ < i := Nat.one_lt_two
  have low : Rime.below i = [j₀, j₁] := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a (not_lt.2 b.le)) ((List.pairwise_lt_finRange _).filter _)
      (List.pairwise_pair.2 Nat.zero_lt_one)
      ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp [j₀, j₁])).2 fun j => ?_)
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
      Fin.lt_def, Fin.ext_iff, i, j₀, j₁]
    omega
  let parcel (j : Party (setting ρ W)) : Parcel (setting ρ W) := ((W.kem.enc (W.kem.gen 0).1 0).1, List.replicate (sent j i).length 0)
  let τ (j : Party (setting ρ W)) : Dig := t (.h (.tag (t (.h (.pair 0 0 (number j) (number i) (parcel j).1))) (parcel j).2))
  let e (j : Party (setting ρ W)) : ThirdEntry (setting ρ W) :=
    ⟨List.replicate (above j).length (if j = j₀ then τ j else τ j + 1), 0, List.replicate (above j).length 0, none,
      if dealtBy j = [] then none else some (0, List.replicate (dealtBy j).length 0)⟩
  have at' (j) (h : j < i) : (e j).tags[(above j).idxOf i]? = some (if j = j₀ then τ j else τ j + 1) :=
    List.getElem?_replicate_of_lt (List.idxOf_lt_length_of_mem (by simp [above, h]))
  have ne : j₁ ≠ j₀ := by simp [j₀, j₁]
  have off : τ j₁ + 1 ≠ τ j₁ := fun h => by simpa using congrFun h 0
  have shape (j) : (e j).tags.length = (above j).length ∧ Listed j (e j).pairIds (e j).sessionKey ∧
      (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length :=
    ⟨List.length_replicate, ⟨List.length_replicate, ⟨nofun, fun h => (h rfl).elim⟩⟩, by dsimp only [e]; split <;> simp⟩
  refine ⟨i, [], .three 0 0 0 0 (fun _ => ⟨0, 0, []⟩) 0 0 0 (e i), .three e parcel, ?_, ?_⟩
  · refine (@Formulas.guard ρ W t _ _ True instDecidableTrue _ _ _ ((Live.val_test_some t _ ()).trans ⟨fun _ => trivial, fun _ => ⟨rfl, fun _ _ => by simp [parcel],
      shape⟩⟩) fun _ => Formulas.step t (Formulas.val_naming t (b := (· = j₁)) fun j m => ?_)
      (Formulas.step t (Formulas.val_naming t (b := fun _ => True) fun j m => ?_) rfl)).trans ?_
    · rw [low] at m
      simp only [Live.val_bind, Live.val_H, Option.bind_some, Live.val_test_some, List.getD_nil]
      rcases List.mem_cons.1 m with rfl | m
      · rw [at' _ l₀, if_pos rfl]; simp [ne.symm, τ]
      · obtain rfl := List.mem_singleton.1 m
        rw [at' _ l₁, if_neg ne]; simpa [τ] using off
    · simp [FirstEntry.deal]
    · simp [Formulas.naming, low, ne.symm, number, j₁]
  · refine (@Formulas.guard ρ W t _ _ True instDecidableTrue _ _ _ ((Live.val_test_some t _ ()).trans ⟨fun _ => trivial, fun _ => ⟨rfl, fun _ _ => by simp [parcel]⟩⟩)
      fun _ => Formulas.step t (Formulas.val_naming t (b := fun _ => True) fun j m => ?_) rfl).trans ?_
    · simp [FirstEntry.deal, Option.bind_eq_some_iff]
    · simp [Formulas.naming, low, number, j₀]
end Rime.Reasons
