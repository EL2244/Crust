import ExactSeeds.SlotSpecified.Witness.WinsRun
import ExactSeeds.Specified.Witness.WinsSetup
import ExactSeeds.SlotBatch.Proof.Prep.All
/-! # The forger wins after a deal and after an honest run of the set-up -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Has)
open SeedEngine.Specified (Dealing dealtFresh dealing Suffices)
open SeedEngine.Specified.Witness
open SeedEngine.Setup.Setting (Serves Look Wire Hedging Derive reorder hedged unhedged layer onBytes)
open SeedEngine.Setup.Witness.Passing (sending shown look_still stored_agree sending_kept le_wired sending_calls)
open SeedEngine.Setup.Witness.Served (le_hedged)
open SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Stored SeedEngine.Setup.Proof.Net
open SeedEngine.Setup.Proof.Feed (value)
open Prep.Key.Design (program)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} (T : Serves S.E Z.top.short P)
  (F : P.Dg → Z.top.short.Fn) (z : S.E.H → P.Dg → Z.Y₀.Beside) (H : Bytes → Out) {p : S.E.Plan} {wrap t η} {τ : P.Terms}
  {run : P.H → P.Id} (cap : ℕ) (strong : Bool) (r : Ready Z p wrap t η) (steady : Steady F p.prog t) (fit : T.fits τ) {δ : ℝ} (pos : 0 ≤ δ)
  (small : (2 * p.calls : ℕ) * (p.prog.nodeChance + .ofReal η) ≤ .ofReal δ)
/-- The run makes no message of a class that its first part does not make. -/
theorem keyed_calls {B β : Type} {RB : B → Type} {pre : Prog B RB β} {run : S.E.H → P.Id} (sh : p.prog.Shape S.X) {o : B → Bool}
    (h : pre.Calls o 0) : (keyed H ∅ cap strong T F (forger z H p wrap pre run)).Calls (Sum.elim o fun _ => false) 0 := by
  rw [keyed, above_eq]
  refine calls_aside ((inner_calls T F o false (n := 0) ?_ _).of_le (by rintro ((_ | _) | _) h <;> exact h))
  refine (whole_count (n := 1 * 0) (a := 0) sh (.via (fun c => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h) (fun _ _ => rfl) fun c => ?_).mono
    (by simp)
  cases c <;> first | trivial | exact .call_zero rfl _ | skip
  exact via_none (k := fun w => call (R := Above.Ans RB) (.inr (.hash w))) (fun w => .call_zero rfl _) _
include r steady fit pos small
theorem dealer_wins (D : Dealing P) (inj : Set.InjOn run ↑(P.holders τ \ P.corrupt)) :
    1 - δ ≤ onDealer H ∅ cap strong T F D (forger z H p wrap (dealOut D τ run) fun j => run (T.same j)) := by
  rw [onDealer, dealtFresh, ← sub_sub_cancel 1 (Env.Pr _ _), ← Env.pr_not]
  refine sub_le_sub_left (Env.pr_le_ofReal _ pos (le_trans ?_ small)) _
  rw [Env.law_true]
  refine (mean_pure ..).trans_le ?_
  show mean (lawWith (ro (Dealing.Hash.law D)) _ fun _ => none) (fun r : Prop × Tab (Dealing.Hash.Ans D) => ind r.1) ≤ _
  rw [mean_lawWith_map, dealing, mean_lawWith_map, mean_lawWith_serve]
  exact wins_above T F r steady (dealt_stored T F D _ _ _ fit inj _)
theorem kem_wins (ok : P.Ok) {W : P.Wiring} (D : Hedging W) (c₀ : W.κ.CT) (inj : Set.InjOn run (P.holders τ)) :
    1 - Fintype.card P.Slot * W.κ.failure - δ - Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh ≤ onKem H ∅ cap strong T F D
      (forger z H p wrap ((sending τ run c₀).via fun c => .ask (.inl c) .ret) fun j => run (T.same j)) := by
  obtain ⟨y, -, good⟩ := r.order
  have hon := r.honest
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have hon' : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    exact notMem_empty l (hon ▸ (T.corrupt l).1 c)
  rw [onKem]
  refine le_trans (sub_le_sub_right (le_wired pos fun s hash right => le_trans ?_ small) _) (le_hedged D _
    (Freshly.reorder_calls D (o := Sum.isRight) ?_ (fun _ => rfl) (fun _ => rfl) fun _ => rfl))
  swap
  · refine keyed_calls T F z H cap strong good.shape ?_
    exact via_none (fun c => by exact ⟨Nat.zero_le _, fun _ => trivial⟩) _
  let K := Common.under (ev s hash) (layer (onBytes fun k => (s.keys k).1))
  let K' := fun c u => lawWith (Common.under K (keeps (Derive.law D))) (reorder D c) u
  have low (c : Wire W) (Tb u) : K' (.inl (.inl c)) (Tb, u) = (K (.inl c) u).map fun r => (r.1, Tb, r.2) :=
    (lawWith_one ..).trans (under_keeps_inl ..)
  have look (Tb u) (c : P.Look) : K' (.inr c) (Tb, u) = .pure (shown W u.2 c, Tb, u) :=
    (lawWith_one ..).trans ((under_keeps_inl ..).trans ((congrArg _ (look_still s hash _ u c)).trans (PMF.pure_map ..)))
  rw [unhedged, aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via]
  refine wins_above (h := K') (known := fun _ => Classical.arbitrary _) T F r steady fun r hr => ?_
  have e : lawWith K' (((sending τ run c₀).via fun c => .ask (.inl c) .ret).via fun c => .ask (.inl c) .ret)
      (fun _ => none, fun _ => none, SeedEngine.Setup.Proof.blank P P.K) = (lawWith K ((sending τ run c₀).via fun c => .ask (.inl c) .ret)
        (fun _ => none, SeedEngine.Setup.Proof.blank P P.K)).map fun r => (r.1, fun _ => none, r.2) := by
    rw [via_via, lawWith_via, lawWith_via]
    exact (lawWith_abs (fun u => (fun _ => none, u)) (fun c u => by
      rw [lawWith_one]; exact ((lawWith_one ..).trans (low c _ u)).symm) _ _).symm
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ hr)
  obtain ⟨y, st⟩ := sending_kept c₀ hash _ ok hon' inj right r' hr'
  refine ⟨shown W r'.2.2, P.hashName (naming τ y), fun l => if c : ∃ j, Has j (Z.top.short.keyOf l) then
      value T F (shown W r'.2.2) c.choose (run (T.same c.choose)) l else Classical.arbitrary _, look _ r'.2,
    fun j _ => ⟨_, by simp only [SeedEngine.Setup.Witness.Passing.shown, st _ (mem j)]; rfl, rfl, fit, rfl⟩,
    fun j _ w has => ?_, fun j hj => absurd (hon ▸ hj) (notMem_empty j)⟩
  have c : ∃ j, Has j (Z.top.short.keyOf (.inl w)) := ⟨j, has⟩
  simp only [dif_pos c]
  exact stored_agree hash T F ok fit st (.inl w) _ _ has c.choose_spec
omit r steady fit pos small

/-- The forger calls a class of messages of the set-up as often as its first part does. -/
theorem forger_setup {B β : Type} {RB : B → Type} {pre : Prog B RB β} {run : S.E.H → P.Id} (sh : p.prog.Shape S.X) {o : B → Bool} {n : ℕ}
    (h : pre.Calls o n) {o' : Act Z P B → Bool} (e : ∀ c, o' (.setup (.inl c)) = o c) (rest : ∀ c, o' c → ∃ x, c = .setup x) :
    (forger z H p wrap pre run).Calls o' n := by
  have no (c : Act Z P B) (k : ∀ x, c ≠ .setup x) : o' c = false := by
    by_contra a
    obtain ⟨_, b⟩ := rest c (by simpa using a)
    exact k _ b
  have first : (pre.via fun c => call (R := Act.Ans RB) (.setup (.inl c))).Calls o' (1 * n) :=
    .via (fun c => (Prog.Calls.call _).mono (by rw [e, one_mul])) h
  exact (forger_calls sh first (fun _ _ => no _ nofun)
    (lift_zero (fun _ => no _ nofun) (fun _ _ => no _ nofun) (fun _ _ => no _ nofun) (fun _ _ _ => no _ nofun) (fun _ _ _ => no _ nofun)
      fun _ _ _ => no _ nofun)).mono (by simp)

/-- A plan for key generation that fits gives streams on which the run passes with a short key. -/
theorem exists_ready {e k} (f : S.Fits e ∅ k) {y : S.K.Order} (ey : p.prog = program y)
    (one : ∀ x w, S.X.parse x = some w → w.prog = p.prog) (fits : p.Fits S.X) (lasting : ∀ s l, p.lasting s l = none)
    (sizes : S.K.c = 6308 ∧ S.K.g = 630) (wraps : Wraps p wrap (filling Z.fill₀)) (enough : Suffices S.X η) (few : 0 < Γ.approvers) :
    ∃ t, Ready Z p wrap t η := by
  obtain ⟨-, get, sh, sep, all, -⟩ := f.programs _ _ (fits.parse p.salt fun _ _ => rfl)
  dsimp only at get sh sep all
  have hon : S.E.corrupt = ∅ := f.sets.2.1.trans (map_empty _)
  have full : ∃ ξ : KeyBatch.Residues S.K.c S.K.g, (ExactSeeds.Proof.KeyBatch.earlyBy ξ).Full := by
    rw [sizes.1, sizes.2]
    obtain ⟨x, -, true, key⟩ := ExactSeeds.Joined.Witness.Keygen.exists_full S.K.expandA
    exact ⟨x.ξ, ExactSeeds.Proof.KeyBatch.early_eq true ▸ by_contra fun c => key (if_neg c)⟩
  obtain ⟨ξ, full⟩ := full
  have hg := ey ▸ Prep.Proof.keyComputed _ _ f.design _ _ get sh
  obtain ⟨κ, -⟩ := (S.π.link.rest (program y)).support_nonempty
  let t₀ : S.E.Sets → S.E.Stream := Classical.arbitrary _
  let t := SeedEngine.Setting.pick (S.π.link.build (program y) (SeedEngine.Setting.known t₀) ξ κ) t₀
  have built : t S.E.plus = S.π.link.build (program y) (SeedEngine.Setting.known t) ξ κ :=
    (ExactSeeds.Prep.Proof.Sim.pick_plus ..).trans (by rw [ExactSeeds.Prep.Proof.Sim.known_pick])
  have no (a) : ¬ p.Refused t a := fun h => Prep.Key.Honest.refused f.design (ey ▸ sh) hg ey built h full
  refine ⟨t, hon, f.design.setting, ⟨y, ey, ey ▸ Prep.Proof.keyMatched _ f.design _ y (ey ▸ sh) (ey ▸ sep)⟩,
    one, fits, lasting, all ▸ mem_univ _, wraps, enough, fun a => ⟨no a, fun rid out pass => ?_⟩, few⟩
  have lead : p.Honest p.lead := ⟨all ▸ mem_univ _, hon ▸ notMem_empty _⟩
  obtain ⟨_, rho, s, _, s₁, s₂, -, res⟩ := Prep.Key.Honest.keyed hg ey built pass (no a)
  obtain ⟨o, ho, -, shows, -⟩ := res _ lead
  obtain ⟨follows, -, d, pts, -, outs⟩ := pass
  obtain rfl := Option.some.inj ((outs _ lead).symm.trans ho)
  have shown : S.K.decode (p.prog.showing p.lead (p.prog.run (p.hand t) p.priv (p.prog.inView a) p.prog.span) fun x => some (a x)) =
      S.K.decode a := by
    rw [SeedEngine.Proof.Honest.run_span sh follows, ey, Prep.Key.Honest.inView_eq, Prep.Key.Honest.showing_eq]
    rfl
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj shows
  dsimp only at e₁ e₂
  rw [shown] at e₁ e₂
  exact ⟨s, ⟨s₁, s₂⟩, by rw [e₁, e₂]⟩
end ExactSeeds.SlotBatch.Joined.Specified.Witness
