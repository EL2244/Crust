import Refine.GraupelReshare.Proof.GameLink
import Refine.GraupelReshare.Proof.GameWin
import Refine.Graupel.Proof.Game
/-! # The bound carries to the code -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function MeasureTheory
namespace Deployment
variable (D : Deployment) (W : Tables)
open Refine.Graupel.Deployment (fixed_map')
/-- The relay makes at most one move of the same kind for each move. -/
theorem host_calls (o : Bool → Bool) (x : D.Moves) (w : D.Record) :
    (D.host x w).Calls (fun y => o (Move.isOracle y)) (1 * (o (Move.isOracle x)).toNat) := by
  cases x with
  | oracle z => exact calls_map_call _ _ _ _ (by simp [Move.isOracle])
  | corrupt i => exact calls_pure _ _ _
  | ideal _ y => exact y.elim
  | step i r x =>
    rw [host_act]
    split
    exacts [calls_pure _ _ _, calls_pure _ _ _, calls_map_call _ _ _ _ (by simp [Move.isOracle])]
theorem fixed_via {Q Z α : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (f : (x : Q) → Prog Z V (R x))
    (a : (x : Q) → R x) (hf : ∀ x, Common.fixed g (f x) = .pure (a x)) (p : Prog Q R α) :
    Common.fixed g (p.via f) = Common.fixed a p := by
  induction p with
  | ret _ => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih =>
    show Common.fixed g ((f x).bind fun y => (k y).via f) = _
    rw [Common.Threshold.Witness.fixed_bind', hf, PMF.pure_bind]; exact ih _
/-- What the set-up gives: key pairs of ML-KEM, a table on the matrix of its seed, and the first cores. -/
theorem setup_of {d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared} (hd : d ∈ (Common.fixed W D.model.setup).support) :
    d.1.1.A = W.signing (.expandA d.1.1.ρ) ∧ ∃ x, ∀ s, (d.2.1 s).1 = cores (kem := D.M.kem) D.F d.1.2 d.1.1 x s ∧
      (d.2.1 s).2.2 = d.1.2 ∧ d.1.2 s = D.M.ek (d.2.1 s).2.1.dk := by
  have e : D.model.setup = (rings D.L D.M.kem).via (·.elim) >>= fun k => (dealt D.L).via (fun z => call (Sum.inl z)) >>= fun t =>
      pure ((t.1, k.1), fun s => (cores (kem := D.M.kem) D.F k.1 t.1 t.2 s, k.2 s, k.1), ()) := rfl
  rw [e] at hd
  obtain ⟨k, hk, hd⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((Common.Threshold.Witness.fixed_bind W _ _) ▸ hd :)
  obtain ⟨t, ht, hd⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((Common.Threshold.Witness.fixed_bind W _ _) ▸ hd :)
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hd
  rw [fixed_via W _ (fun x => x.elim) (fun x => x.elim)] at hk
  rw [fixed_via W _ W.signing fun _ => rfl] at ht
  simp only [rings, Common.Threshold.Witness.fixed_bind, PMF.mem_support_bind_iff] at hk
  obtain ⟨ks, hks, _, -, _, -, hk⟩ := hk
  rw [fixed_pure, PMF.support_pure, Set.mem_singleton_iff] at hk
  subst hk
  simp only [dealt, keyGen, Common.Threshold.Witness.fixed_bind, PMF.mem_support_bind_iff] at ht
  obtain ⟨κ, ⟨ρ, _, seed, _, A', hA, h2⟩, _, _, ht⟩ := ht
  iterate 9 obtain ⟨_, _, h2⟩ := h2
  rw [fixed_pure, PMF.support_pure, Set.mem_singleton_iff] at h2 ht
  rw [show Common.fixed W.signing (call (Oracle.expandA ρ) : Prog Oracle Oracle.Ans _) = PMF.pure (W.signing (.expandA ρ)) from rfl,
    PMF.support_pure, Set.mem_singleton_iff] at hA
  subst ht h2 hA
  have each' {α : Type} (P : α → Prop) : ∀ (n : ℕ) (f : Fin n → Common.Closed α) (y : Fin n → α),
      (∀ i, ∀ a ∈ (Common.fixed (fun x => x.elim) (f i)).support, P a) →
      y ∈ (Common.fixed (fun x => x.elim) (each n f)).support → ∀ i, P (y i) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ i => i.elim0
    | succ n ih =>
      intro f y hf hy
      simp only [each, Common.Threshold.Witness.fixed_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨a, ha, b, hb, hy⟩ := hy
      rw [fixed_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Fin.cases (hf 0 a ha) (ih _ b (fun i => hf i.succ) hb)
  refine ⟨rfl, _, fun s => ⟨rfl, rfl, ?_⟩⟩
  refine each' (fun row : Fin 128 → Capsule × Host => ∀ i, (row i).1 = D.M.ek (row i).2) _ _ _ (fun _ row hrow =>
    each' (fun a : Capsule × Host => a.1 = D.M.ek a.2) _ _ _ (fun _ a ha => ?_) hrow) hks s.1 s.2
  have : a ∈ (((unif Host).map fun s => (D.M.ek s, s)).bind PMF.pure).support := ha
  rw [PMF.bind_pure, PMF.support_map] at this
  obtain ⟨_, -, rfl⟩ := this
  rfl
/-- The relay's first record. -/
def first (C : Finset (Seat D.L)) (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) : D.Record :=
  ⟨d.1, [], fun r => ⟨fun i => (if (r, i) ∈ C then some (d.2.1 (r, i)) else none).isSome, [], fun _ _ => .idle, fun _ _ => none,
    if r = 0 then D.file (D.names d.1.2 0) 0 d.1.1 else []⟩, fun _ => 0, fun _ _ => none⟩
theorem seat_first {d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared} (hd : d ∈ (Common.fixed W D.model.setup).support)
    (C : Finset (Seat D.L)) (s : Seat D.L) (st : ℕ → Prop) : D.SeatRel W s (D.machine (d.2.1 s)) (d.2.1 s) (D.first C d) st := by
  obtain ⟨hA, x, hx⟩ := D.setup_of W hd
  obtain ⟨hc, he, hk⟩ := hx s
  obtain ⟨r, i⟩ := s
  generalize d.2.1 (r, i) = u at hc he hk
  obtain ⟨c, g, ek⟩ := u
  dsimp only at hc he hk
  subst hc he
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, hk⟩, fun s => ⟨_, (hx s).2.2⟩, hA, ?_, rfl, ?_, fun h => ?_, fun u hu => ?_,
    fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => trivial, fun _ _ => ⟨rfl, rfl⟩⟩
  · by_cases h : r = 0 <;> simp [machine, cores, h, first]
  · by_cases h : r = 0
    · subst h; rfl
    · simp only [first, signer, if_neg h]
  · have h0 : r ≠ 0 := fun e => by simp [cores, e] at h
    simp [machine, cores, h0, first]
  · obtain rfl : r = 0 := by_contra fun e => by simp [cores, e] at hu
    obtain rfl := Option.some.inj hu
    have hm : D.machine (cores (kem := D.M.kem) D.F d.1.2 d.1.1 x (0, i), g, d.1.2) = ⟨⟨if i.val < D.L.n 0 then
        some (D.store (D.names d.1.2 0) ⟨i, D.L.t 0, D.L.n 0, d.1.1, D.F.hash (.inl (.sharing d.1.1.toPublished (D.L.t 0) (D.L.n 0))),
          x i, g.held⟩) else none, d.1.1, D.F.hash (.inl (.sharing d.1.1.toPublished (D.L.t 0) (D.L.n 0))), fun _ => .idle,
        fun _ => none⟩, g.dk, g.hk, d.1.2, 0, fun _ => .idle⟩ := rfl
    rw [hm]
    refine ⟨rfl, rfl, fun e => (e rfl).elim, ⟨rfl, ⟨rfl, rfl, hA⟩, ⟨fun hi => ⟨_, if_pos hi, ?_⟩, fun hi => if_neg (not_lt.2 hi)⟩,
      rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => trivial, fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
      fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ h => (by cases h), fun _ _ _ h => by cases h⟩, fun k hk => ?_⟩
    · exact (D.signer W d.1.2 0).stored W.signing _ rfl rfl hi hA rfl
    · dsimp only at hk
      split at hk
      · obtain rfl := Option.some.inj hk
        exact ⟨(D.registered _ _).1, (D.registered _ _).2.1⟩
      · cases hk
/-- The first states of the two games. -/
theorem link_first {d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared} (hd : d ∈ (Common.fixed W D.model.setup).support) (C : Finset (Seat D.L)) :
    D.Link W ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2.1 i), ()⟩ (D.first C d)
      ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ := by
  refine ⟨rfl, fun i => ?_, fun i => ?_, ?_, ?_, ?_, fun i r => ?_, fun i r c h => ?_, fun i r c h => ?_, fun i r y => ?_,
    fun i r y h => ?_, fun i _ => D.seat_first W hd C i _, fun i r o y h => by simp at h, fun i r v y h => by simp at h,
    fun i r o y v y' h => by simp at h⟩
  · by_cases h : i ∈ C <;> simp [Log.Corrupt, first, Record.corrupt, h]
  · by_cases h : i ∈ C <;> simp [Log.Corrupt, first, Record.corrupt, h]
  · simp [commandsOf, first]
  · simp [Capped, first]
  · simp [commandsOf]
  · simp [Log.Started]
  · simp [Log.Started] at h
  · simp [Log.Started] at h
  · simp [Log.Noted]
  · simp [Log.Noted] at h
/-- **At a fixed table** the forgery on the crate's calls is no likelier than the relayed one on the model's steps. -/
theorem forge_le (h : Parties) (hR : Participants) (moment : Moment) (C : Finset (Seat D.L)) (A : D.Attacker) :
    D.forgeAt moment C A W ≤ D.rules.adv (.fixed W) C (Reshare.goal (kem := D.M.kem) D.F moment) (D.relay A) := by
  unfold forgeAt Model.adv Env.Pr
  simp only []
  rw [Env.law_fixed, Env.law_fixed]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [← mean_ind_true, ← mean_ind_true]
  suffices c : Coupled (fun a b : Prop => a → b) 1 0 (Common.fixed W ((D.modelWith (D.step W)).game C
      (D.goal (D.step W) moment) fun v => (A v).via (D.pass (D.step W))))
      (Common.fixed W (D.rules.game C (Reshare.goal (kem := D.M.kem) D.F moment) (D.relay A))) by
    simpa using c (fun a => ind a) (fun b => ind b) (fun a => ind_le_one a) fun a b r => by
      by_cases ha : a
      · simp [ind, ha, r ha]
      · simp [ind, ha]
  let vC (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) : D.τ.Pub × (Seat D.L → Option D.Machine) :=
    (d.1, fun i => if i ∈ C then some (D.machine (d.2.1 i)) else none)
  let serveC (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) := ((A (vC d)).via (D.pass (D.step W))).serve
    (D.modelWith (D.step W)).answer ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2.1 i), ()⟩
  let serveM (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) := (D.relay A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve
    D.rules.answer ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
  have eC : Common.fixed W ((D.modelWith (D.step W)).game C (D.goal (D.step W) moment)
      fun v => (A v).via (D.pass (D.step W))) = (Common.fixed W D.model.setup).bind fun d =>
        (Common.fixed W (serveC d)).bind fun r => Common.fixed W ((D.goal (D.step W) moment) r.1 r.2) := by
    simp only [Model.game, Model.play, Common.Threshold.Witness.fixed_bind, fixed_map', PMF.bind_map, PMF.bind_bind]
    rfl
  have eM : Common.fixed W (D.rules.game C (Reshare.goal (kem := D.M.kem) D.F moment) (D.relay A)) =
      (Common.fixed W D.model.setup).bind fun d =>
        (Common.fixed W (serveM d)).bind fun r => Common.fixed W ((Reshare.goal (kem := D.M.kem) D.F moment) r.1 r.2) := by
    simp only [Model.game, Model.play, Common.Threshold.Witness.fixed_bind, PMF.bind_bind]
    rfl
  rw [eC, eM]
  suffices H : ∀ d ∈ (Common.fixed W D.model.setup).support, Coupled (fun a b : Prop => a → b) 1 0
      ((Common.fixed W (serveC d)).bind fun r => Common.fixed W ((D.goal (D.step W) moment) r.1 r.2))
      ((Common.fixed W (serveM d)).bind fun r => Common.fixed W ((Reshare.goal (kem := D.M.kem) D.F moment) r.1 r.2)) by
    have := (Coupled.refl_support (Common.fixed W D.model.setup)).bind (Rel₂ := fun a b : Prop => a → b)
      (k₂ := 1) (ε₂ := 0)
      (f := fun d => (Common.fixed W (serveC d)).bind fun r => Common.fixed W ((D.goal (D.step W) moment) r.1 r.2))
      (f' := fun d => (Common.fixed W (serveM d)).bind fun r => Common.fixed W ((Reshare.goal (kem := D.M.kem) D.F moment) r.1 r.2))
      fun d d' hdd => hdd.1 ▸ H d hdd.2
    simpa using this
  intro d hd
  have hserve : Coupled (fun r r' => r.1 = r'.1 ∧ ∃ w, D.Link W r.2 w r'.2) 1 0
      (Common.fixed W (serveC d)) (Common.fixed W (serveM d)) := by
    have eCs : Common.fixed W (serveC d) = lawWith (D.hostC W) (A (vC d))
        ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2.1 i), ()⟩ := by
      simp only [serveC, serve_via]; exact fixed_serve W _ _ _
    have eMs : Common.fixed W (serveM d) = (lawWith (D.hostM W) (A (vC d))
        (D.first C d,
          ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩)).map fun r => (r.1, r.2.2) := by
      simp only [serveM, relay, serve_map, serve_serve_pair]
      rw [fixed_map', fixed_map', fixed_serve, PMF.map_comp]
      congr 2
      refine congrArg A (Prod.ext rfl (funext fun i => ?_))
      show Option.map _ (if i ∈ C then _ else _) = if i ∈ C then _ else _
      by_cases hi : i ∈ C
      · rw [if_pos hi, if_pos hi]; rfl
      · rw [if_neg hi, if_neg hi]; rfl
    rw [eCs, eMs, ← PMF.map_id (lawWith (D.hostC W) _ _)]
    refine Coupled.map ((D.run_coupled W h hR _ _ _ _ (D.link_first W hd C)).mono (fun a b x => ?_) le_rfl le_rfl)
    obtain ⟨x1, _, x2⟩ := x
    exact ⟨x1, _, x2⟩
  have := hserve.bind (Rel₂ := fun a b : Prop => a → b) (k₂ := 1) (ε₂ := 0)
    (f := fun r => Common.fixed W ((D.goal (D.step W) moment) r.1 r.2))
    (f' := fun r => Common.fixed W ((Reshare.goal (kem := D.M.kem) D.F moment) r.1 r.2)) fun r r' hr => by
    obtain ⟨e1, w, hl⟩ := hr
    simp only [e1]
    exact D.win_coupled W moment r'.1 r.2 w r'.2 hl
  simpa using this
end Deployment

instance (z : Oracles) : Fintype z.Ans := by cases z <;> dsimp only [Oracles.Ans, Two] <;> infer_instance
instance (z : Oracles) : MeasurableSingletonClass z.Ans := ⟨fun _ => trivial⟩
theorem carried_of (h : Parties) (hR : Participants) : Carried := by
  intro D moment C A
  refine ⟨fun W => D.forge_le W h hR moment C A, Refine.Tables.measurable_pr _, Refine.Tables.integral_pr Oracles.dist _,
    fun n hA v => ?_, fun m hA v => ?_⟩
  · exact Prog.Calls.map (by simpa using Prog.Calls.serve (D.host_calls id) (hA _) _)
  · exact Prog.Calls.map (by simpa using Prog.Calls.serve (D.host_calls (!·)) (hA _) _)
end Refine.GraupelReshare
