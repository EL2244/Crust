import Refine.MoulinMajorityFull.Stock.Proof.Ball
import Refine.MoulinMajorityFull.Stock.Proof.Unapproved
import Refine.MoulinMajorityFull.Stock.Proof.Verify
/-! # The claim on forgery by the standard's verifier

A loss by the standard's verifier is a loss by the game's verifier at the decoded output, or the output names a commitment
hash whose 256 bytes do not serve SampleInBall. The first event passes to the game as in the other claims, and a search
bounds the second. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority MeasureTheory
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-! ## Attackers whose calls are renamed -/
section
variable {I Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (y : Q → Q') (φ : (x : Q) → R' (y x) → R x) (f : α → β)
/-- The layer that answers a call x by the call y x, and maps the output by f. -/
def through : Common.Layer I R α I R' β where
  σ := Unit
  Z := Empty
  V := Common.Nothing
  ν e := e.elim
  first i := pure (i, ())
  host x s := .ask (.inl (y x)) fun r => .ret (φ x r, s)
  last a _ := pure (f a)
/-- The program that the layer makes. -/
def renamed (p : Common.Prog Q R α) : Common.Prog Q' R' β := f <$> p.via fun x => .ask (y x) fun r => .ret (φ x r)
theorem through_run (A : I → Common.Prog Q R α) : (through y φ f).run A = fun i => renamed y φ f (A i) := by
  funext i
  unfold Common.Layer.run
  simp only [through]
  rw [aside_empty]
  show Common.Prog.via _ (Common.Prog.bind (Common.Prog.serve _ (A i) ()) fun r => Common.Prog.ret (f r.1)) = renamed y φ f (A i)
  generalize A i = p
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext fun r => ih (φ x r))
theorem calls_renamed {c : Q → Bool} {c' : Q' → Bool} (h : ∀ x, c' (y x) = c x) :
    ∀ (p : Common.Prog Q R α) (n : ℕ), Law.Calls c p n → Law.Calls c' (renamed y φ f p) n := by
  intro p
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n hp b hb => ih b n (hp b hb)
  | ask x k ih => exact fun n hp => ⟨h x ▸ hp.1, fun r => h x ▸ ih (φ x r) _ (hp.2 _)⟩
theorem bounds_renamed {o : Q → Bool} {o' : Q' → Bool} (h : ∀ x, o' (y x) = o x) {A : I → Common.Prog Q R α} {v : Common.Gains} {M : ℕ}
    (hv : v.Bounds o A) (hM : Common.Sends o A M) : v.Bounds o' fun i => renamed y φ f (A i) := by
  have pr : (through (I := I) y φ f).Profile o o' id := fun x s hx =>
    ⟨.ask (.inl (y x)) fun r => .ret (φ x r), rfl, fun _ => ⟨(h x).trans hx, le_rfl, fun _ => trivial⟩⟩
  have ow := Hop.Pass.owns _ _ _ _ _ _ _ _ (through (I := I) y φ f) o (onBelow o') A M hM
  have st : (through (I := I) y φ f).Steps o (onBelow o') (fun _ => True) 0 :=
    ⟨fun _ => trivial, fun x s hx _ => ⟨by show (o' (y x)).toNat ≤ 0; simp [h x, Bool.eq_false_iff.2 hx], fun _ => trivial⟩,
      fun _ _ _ => trivial⟩
  have b := (Hop.tools.passes _ _ _ _ _ _ _ _ (through (I := I) y φ f) o o' id pr).1 ⟨()⟩ A v 0
    (by simpa using ow.1 _ _ st) hv
  rw [through_run] at b
  exact b
end

theorem renamed_id {Q : Type} {R : Q → Type} (f : α → β) (p : Common.Prog Q R α) : renamed id (fun _ r => r) f p = f <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem reading_eq (A : Attacker G (Forgery G)) : reading A = fun i => renamed id (fun _ r => r) Forgery.read (A i) :=
  funext fun i => (renamed_id _ _).symm
theorem bounds_reading {A : Attacker G (Forgery G)} {v : Common.Gains} {M : ℕ} (hv : v.Bounds Move.isOra A)
    (hM : Common.Sends Move.isOra A M) : v.Bounds Move.isOra (reading A) := by
  rw [reading_eq]; exact bounds_renamed _ _ _ (fun _ => rfl) hv hM
theorem calls_reading {A : Attacker G (Forgery G)} {c : Move G → Bool} {n : ℕ} (h : ∀ i, Law.Calls c (A i) n) (i : Party G → Bytes) :
    Law.Calls c (reading A i) n := by
  rw [reading_eq]; exact calls_renamed _ _ _ (fun _ => rfl) _ n (h i)

/-! ## The chance on code -/
theorem upperE_le {f u : Drawn → ℝ≥0∞} (hu : Measurable u) (h : ∀ d, f d ≤ u d) : upperE f ≤ ∫⁻ d, u d ∂Drawn.dist :=
  iInf_le_of_le u (iInf_le_of_le hu (iInf_le_of_le h le_rfl))
theorem upperE_le_one {f : Drawn → ℝ≥0∞} (h : ∀ d, f d ≤ 1) : upperE f ≤ 1 := by
  have : IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  exact (upperE_le measurable_const h).trans_eq (by simp)
theorem distOn_map {Q σ : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) (f : α → β) (p : Common.Prog Q R α) (s : σ) :
    distOn ans (f <$> p) s = (distOn ans p s).map fun e => (f e.1, e.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun e : α × σ => (f e.1, e.2)) (a, s)).symm
  | draw q k ih =>
    show q.bind (fun b => distOn ans (f <$> k b) s) = (q.bind fun b => distOn ans (k b) s).map _
    simp only [ih, PMF.map_bind]
  | ask x k ih =>
    show (ans x s).bind (fun r => distOn ans (f <$> k r.1) r.2) = ((ans x s).bind fun r => distOn ans (k r.1) r.2).map _
    simp only [ih, PMF.map_bind]
/-- A verdict that implies another at the mapped output is no likelier than that one for the attacker with its output mapped. -/
theorem chance_map_le (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (f : α → β) {win : (g : Tables) → α → World P g → Prop}
    {win' : (g : Tables) → β → World P g → Prop} (h : ∀ g a w, win g a w → win' g (f a) w) (A : Attacker G α) :
    chance k N P r win A ≤ chance k N P r win' fun pk => f <$> A pk := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (upperE_le_one fun d => outer_le_one _ _))
    (upperE_mono fun d => ?_)
  simp only [play, distOn_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine ENNReal.tsum_le_tsum fun s => ?_
  gcongr
  exact fun e he => he.imp_right (h _ _ _)

/-- The point of H at the commitment hash of a named signature. -/
def ballAt : Named G → Point
  | .inl (.forged _ _ _ σ) => .inl (.h σ.ct)
  | _ => .inl (.h [])
/-- The output names a commitment hash of 48 bytes whose 256 bytes of H do not serve SampleInBall. -/
def Long (g : Tables) (o : Named G) : Prop := g.pt (ballAt o) ∈ rareH (ballAt o)

/-- A loss by the standard's verifier is a loss by the game's verifier, unless SampleInBall reads past 256 bytes. -/
theorem lost_read {P : Program G} (k : Kit G) (g : Tables) (o : Forgery G) (w : World P g) (h : Defeated k g o w) :
    LostPlain k g o.read w ∨ Long g o.read := by
  rcases h with ⟨r, ⟨hr, ha⟩, h⟩ | h
  · obtain ⟨hc, hl, hv⟩ := accepts_verifies g r _ _ _ ha
    by_cases short : Short (g.ora (.h (decoded o.signature).ct))
    · refine .inr ?_
      show _ ∈ (if (decoded o.signature).ct.length = 48 then {o | Short o} else ∅ : Set Common.Out)
      rw [if_pos hl]; exact short
    · rcases h with h | h
      · exact .inl (.inr (.inl ⟨r, hr, hv short, _, _, hc, rfl, h⟩))
      · exact .inl (.inr (.inr ⟨r, hr, hv short, h⟩))
  · exact .inl (.inl (.inl (.inr h)))
theorem stock_le (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (A : Attacker G (Forgery G)) :
    chance k N P r (Defeated k) A ≤ chance k N P r (fun g o w => LostPlain k g o w ∨ Long g o) (reading A) :=
  chance_map_le k N P r Forgery.read (fun g o w => lost_read k g o w) A

/-- A fed game whose event also holds where the output meets E. -/
def widened (B : Fed G α) (E : Tables → α → Prop) : Fed G α := { B with won := fun g a t => B.won g a t ∨ E g a }
theorem keeps_widened {k : Kit G} {N : ℕ} {P : Program G} {r : Rest} {M : ℕ} {B : Fed G α}
    {win : (g : Tables) → α → World P g → Prop} (E : Tables → α → Prop) (hK : Keeps k N P r M B win) :
    Keeps k N P r M (widened B E) fun g a w => win g a w ∨ E g a := fun d =>
  let ⟨Rel, h0, h1, h2, h3⟩ := hK d
  ⟨Rel, h0, h1, h2, fun a n w t hist ht hw => hw.imp_left (h3 a n w t hist ht)⟩

set_option maxHeartbeats 1000000 in
/-- The transfer to the game for a verdict widened by Long, which costs longBall. -/
theorem transfer_long (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (L : PlainRelay G (Named G) (OnBytes.End G))
    (out : OnBytes.End G → Approvals.D G (Bool × Win)) {win : (g : Tables) → Named G → World P g → Prop} (hp : L.Passes) (M : ℕ)
    (hK : Keeps k N P r M (besideFedCombined k L out) win) (hC : (besideProgCombined k L out).SourcedCounted)
    (A : Attacker G (Named G)) (v : Common.Gains) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) :
    chance k N P r (fun g o w => win g o w ∨ Long g o) A ≤
      Common.Game.chance ((Approvals.approvalLayer k out).comp (OnBytes.game k 0)) (L.layer.run A) + (stops v M + clashes k + longBall v M) := by
  have hP : (besideProgCombined k L out).Counted := let ⟨_, Inv, h, _⟩ := hC; ⟨Inv, h⟩
  obtain ⟨F, hFm, hF, hFi⟩ := named_le k (besideProgCombined k L out) hP ballAt r A v M hv hM rareH ballChance ballChance_nonneg okH
  let W (d : Drawn) : ℝ≥0∞ := Common.fixed (tabOf k L out (OnBytes.lost 0) (Tables.of k r d)) (playOne k L out A) true
  have hWm : Measurable W := measurable_beside k L out (OnBytes.lost 0) r _
  have hW : ∫⁻ d, W d ∂Drawn.dist = ENNReal.ofReal (Common.Game.chance ((Approvals.approvalLayer k out).comp (OnBytes.game k 0)) (L.layer.run A)) := by
    rw [← besideCombined_chance, Hop.tools.plays.2]
    change _ = ENNReal.ofReal ((lazy (beside k L out (OnBytes.lost 0)).ν (playOne k L out A) fun _ => none) true).toReal
    rw [lazy_beside k L out (OnBytes.lost 0) r]
    refine (ENNReal.ofReal_toReal ?_).symm
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ d, W d ∂Drawn.dist ≤ ∫⁻ _, 1 ∂Drawn.dist := lintegral_mono fun d => PMF.coe_le_one _ _
      _ = 1 := by simp only [lintegral_const, one_mul, Drawn.dist]; exact measure_univ
  have hFt : ∫⁻ d, F d ∂Drawn.dist ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFi
  have c0 : 0 ≤ Common.Game.chance ((Approvals.approvalLayer k out).comp (OnBytes.game k 0)) (L.layer.run A) := ENNReal.toReal_nonneg
  have t := transfer_of (keeps_widened Long hK) A hM (fun d => W d + F d) (hWm.add hFm) (fun d => ?_)
    (Common.Game.chance ((Approvals.approvalLayer k out).comp (OnBytes.game k 0)) (L.layer.run A) + (∫⁻ d, F d ∂Drawn.dist).toReal)
    (stops v M + clashes k) (add_nonneg c0 ENNReal.toReal_nonneg)
    (by rw [lintegral_add_left hWm, hW, ENNReal.ofReal_add c0 ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hFt])
    (add_nonneg (stops_nonneg v M) (clashes_nonneg k)) (stop_boundSC k (besideProgCombined k L out) hC r A v M hv hM)
  · have l : (∫⁻ d, F d ∂Drawn.dist).toReal ≤ longBall v M :=
      ENNReal.toReal_le_of_le_ofReal (le_max_left _ _) (hFi.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    linarith
  · refine le_trans ?_ (add_le_add (besideFedCombined_chance k L out hp (Tables.of k r d) A) (hF d))
    refine le_trans (measure_mono ?_) (measure_union_le (μ := ((besideFedCombined k L out).play k (Tables.of k r d) A).toOuterMeasure) _ _)
    intro e he
    refine he.imp_right fun h => ?_
    have h' : (Tables.of k r d).pt (ballAt e.1) ∈ rareH (ballAt e.1) := h
    rw [pt_of] at h'
    exact h'

/-- The chance of the game's event at level 0, for the attacker A behind the relay. -/
def behind (k : Kit G) (N : ℕ) (A : Attacker G (Named G)) : ℝ :=
  Common.Game.chance ((Approvals.approvalLayer k (outEnd (G := G))).comp (OnBytes.game k 0)) ((relay k N (finEnd (G := G))).run A)
/-- On the translated Signer, a loss by the standard's verifier is at most as likely as the game's event behind the relay,
plus the stops, the clashes and longBall. -/
theorem transfer_stock (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (k : Kit G) (ok : k.Ok) (tk : k.Takes) (N : ℕ) (r : Rest)
    (A : Attacker G (Forgery G)) (v : Common.Gains) (M : ℕ) (hR : Reach k M) (hv : v.Bounds Move.isOra A)
    (hM : Common.Sends Move.isOra A M) :
    chance k N (signerProgram (G := G) E) r (Defeated k) A ≤ behind k N (reading A) + (stops v M + clashes k + longBall v M) :=
  (stock_le k N _ r A).trans (transfer_long k N (signerProgram E) r (relayPlain k N finEnd) outEnd (relayPlain_passes k N _) M
    (keeps_plain k N hw E hE laws ok tk r M hR) (besideProgCombined_sc k _ outEnd (beside_sourced k ok N)) (reading A) v
    (bounds_reading hv hM) (calls_reading hM))

/-- The whole game behind the relay is within the game's bound, for an attacker with the gains of a quantum one. -/
theorem whole_mixed {k : Kit G} {N M q d h : ℕ} {A : Attacker G (Named G)} (ok : k.Ok) (caps : OnBytes.Caps k (sent M))
    (hv0 : (Mix.mixed q d h).Bounds Move.isOra A) (hq : q ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h + own M ≤ 2 ^ 180)
    (hs : Common.Sends Move.isOra A M) {Y Z : ℝ} (hS : Solved k N A Y Z) :
    (OnBytes.whole k 0).chance (OnBytes.met k 0 (adversary k N A)) ≤ OnBytes.bound q d (h + own M) G.maxKeys 0 Y Z := by
  obtain ⟨ho, hsent⟩ := (relay_costs_combined k N).2 A M hs
  have hv1 := (Hop.tools.passes _ _ _ _ _ _ _ _ (relay k N (finCombined (G := G))) Move.isOra Approvals.isOra id
    (relay_forwards k N _)).1 ⟨{ pk := fun _ => [] }⟩ A _ (own M) ho hv0
  have hv2 := (Hop.tools.passes _ _ _ _ _ _ _ _ (noAct (G := G) OnBytes.Aim) Approvals.isOra OnBytes.Play.isOra id
    (noAct_profile _)).1 ⟨()⟩ _ _ 0 (noAct_own _ _ hsent) hv1
  rw [OnBytes.mixed_under, OnBytes.mixed_under] at hv2
  refine (OnBytes.Wide.whole_le OnBytes.met_holds OnBytes.watched (OnBytes.low_zero OnBytes.lowKeys) ok caps hv2 (noAct_sends _ _ hsent)
    (OnBytes.fine_mixed (s := 0) hq hd hh (Nat.zero_le _))
    (fun s t l => by
      rw [OnBytes.mixed_under, OnBytes.mixed_under]
      simpa [Nat.add_assoc] using OnBytes.fine_mixed (s := 0 + s + t) hq hd hh (by omega)) hS.1 hS.2).trans_eq ?_
  simp

theorem behind_mixed {k : Kit G} {N M q d h : ℕ} {A : Attacker G (Named G)} (ok : k.Ok) (caps : OnBytes.Caps k (sent M))
    (hv : (Mix.mixed q d h).Bounds Move.isOra A) (hq : q ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h + own M ≤ 2 ^ 180)
    (hs : Sends Move.isOra A M) {Y Z : ℝ} (hS : Solved k N A Y Z) :
    behind k N A ≤ OnBytes.bound q d (h + own M : ℕ) G.maxKeys 0 Y Z := by
  have w := whole_mixed ok caps hv hq hd hh hs hS
  push_cast at w ⊢
  exact (gate_one_le_whole_adversary k N A).trans w
theorem behind_counted {k : Kit G} {N M h : ℕ} {A : Attacker G (Named G)} (ok : k.Ok) (caps : OnBytes.Caps k (sent M))
    (hA : ∀ i, Law.Calls Move.isOra (A i) h) (hh : h + own M ≤ 2 ^ 180) (hs : Sends Move.isOra A M) {Y Z : ℝ}
    (hS : Solved k N A Y Z) : behind k N A ≤ OnBytes.bound (0 : ℕ) (0 : ℕ) (h + own M : ℕ) G.maxKeys 0 Y Z := by
  have w := whole_adversary_counted (N := N) ok caps hA hh hs hS.1 hS.2
  push_cast at w ⊢
  exact (gate_one_le_whole_adversary k N A).trans w

/-- The conclusion of transfer_stock, for a program P. -/
def Transfers (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → k.Takes → ∀ (r : Rest)
  (A : Attacker G (Forgery G)) (v : Common.Gains) (M : ℕ), Reach k M → v.Bounds Move.isOra A → Common.Sends Move.isOra A M →
    chance k N (P G) r (Defeated k) A ≤ behind k N (reading A) + (stops v M + clashes k + longBall v M)
theorem onCode_of {N : ℕ} {P : (G : Setup) → Program G} (t : Transfers N P) : OnCode N P :=
  fun _ k M ok tk caps reach r _ _ =>
    ⟨fun A q d h hA hq hd hh hs hS => have hv := Mix.claim _ _ _ _ _ A q d h hA
      (t _ k ok tk r _ _ M reach hv hs).trans
        (add_le_add_left (behind_mixed ok caps (bounds_reading hv hs) hq hd hh (calls_reading hs) hS) _),
    fun A h hA hh hs hS => (t _ k ok tk r A _ M reach ((Hop.tools.meets _ _ _ _ _).1 A h hA) hs).trans
      (add_le_add_left (behind_counted ok caps (calls_reading hA) hh (calls_reading hs) hS) _)⟩
theorem onCode (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) : OnCode N fun G => signerProgram (G := G) E :=
  onCode_of fun _ k ok tk => transfer_stock hw E hE laws k ok tk N
end Refine.MoulinMajorityFull.Stock
