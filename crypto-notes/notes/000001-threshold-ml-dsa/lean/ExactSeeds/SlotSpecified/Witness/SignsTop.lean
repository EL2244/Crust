import ExactSeeds.SlotSpecified.Witness.SignsCounts
import ExactSeeds.SlotSpecified.Witness.WinsSetup
import ExactSeeds.Joined.Proof.TransferRawTables
/-! # The two phases put together, on functions that ignore their keys -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Has)
open SeedEngine.Specified (Dealing dealtFresh dealing Sizes Lots above)
open SeedEngine.Specified.Witness
open SeedEngine.Setup.Setting (Serves Look Wire Hedging Derive reorder hedged unhedged layer onBytes setName)
open SeedEngine.Setup.Witness.Passing (sending shown look_still sending_kept le_wired sending_calls)
open SeedEngine.Setup.Witness.Served (le_hedged)
open SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Stored SeedEngine.Setup.Proof.Net
open SeedEngine.Setup.Proof.Feed (value peer_mk)
open Joined.Proof.Keys (truePoints)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out}
/-- Under a stored key that is not odd, the session fails with chance at most 1 - c and the price of reading. -/
theorem under_le (hT : ToTyped) (hA : AsSession) (hC : ToCell) {sz : Sizes} (fits : Z.Fits S.K.expandA ∅ sz) {rid rho s named k b n}
    {x : (S.J (S.K.expandA rho)).Session} (X : x.Fits ∅ k) (β) (same : ∀ Q Q', (Z.low _).read Q = (Z.low (S.K.expandA rho)).read Q')
    (fill : ∀ Q j r sent e m, (S.J (S.K.expandA rho)).X.read Q r e = some m → (∀ w, Q.when w = r → Q.owner w = some j → m w = sent w) →
      Z.fill _ Q j r sent e = e) (hb : ∑ k, (Z.Y (S.K.expandA rho)).first.count k ≤ b)
    (calls : ∀ pk, (x.sign H pk).Calls (fun _ => true) n) {c η : ℝ}
    (cost : reading Z (S.K.expandA rho) sz (even ((1 + b) * n)) 0 ≤ η)
    (rate : ∀ t u, c ≤ Setup.Session.delivers { x with table := t, streams := u, key := named } H ∅ (rho, S.K.expandA rho) s) :
    mean (unif (Proof.Told Z (S.K.expandA rho))) (fun r => storeFails H (rid, rho, image (S.K.expandA rho) s) r
      (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s named) (raised H β x ((rho, S.K.expandA rho), image (S.K.expandA rho) s))) ≤
      .ofReal (1 - c) + .ofReal η := by
  refine (hC Γ G S Z H rid rho s named _).trans (mean_le _ fun told _ => ?_)
  refine (hT Γ G S Z H sz rho s _ _ 0 fits (handed_tally (raised_calls hb (calls _)) raised_clock told named)).trans
    (add_le_add (mean_le _ fun w _ => ?_) (ENNReal.ofReal_le_ofReal cost))
  obtain ⟨t, u, le⟩ := hA Γ G S Z H rho s k sz.k x β told named w.1 w.2 (fits.batches _).1 X same fill
  exact le.trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left (rate t u) _))

/-- Answers under all keys. -/
abbrev Rows (Z : Paging S) := (kid : S.Kid) → Proof.Told Z (mat kid)
/-- The answers v in key generation, and r under keys. -/
def joinedUp (v : Z.top.short.Streams) (r : Rows Z) : Z.top.short.Streams
  | .inl u => v (.inl u)
  | .inr (_, x) => (Fin.elim0, r x.1 x.2)
theorem made_joined (p wrap) (v : Z.top.short.Streams) (r : Rows Z) (z) : madeLaw p wrap (joinedUp v r) z = madeLaw p wrap v z := by
  have : stepOn (joinedUp v r) z = stepOn v z := by
    funext c x
    cases c <;> first | rfl | exact congrArg (Prog.via · _) (funext fun | .inl _ => rfl | .inr _ => rfl)
  simp only [madeLaw, this]
/-- Some answers under keys are as good as the mean. -/
theorem exists_rows (μ : PMF (S.Kid × S.Memory)) (f : (a : S.Kid × S.Memory) → Proof.Told Z (mat a.1) → ℝ≥0∞) :
    ∃ r : Rows Z, mean μ (fun a => f a (r a.1)) ≤ mean μ fun a => mean (unif _) (f a) := by
  have one (a : S.Kid × S.Memory) : mean (unif (Rows Z)) (fun r => f a (r a.1)) = mean (unif _) (f a) :=
    (ExactSeeds.Joined.Proof.Transfer.Raw.mean_pick (Y := Unit) (V := fun kid : S.Kid => Proof.Told Z (mat kid)) (V' := fun _ => Proof.Told Z (mat a.1))
      (ι := fun _ => a.1) (fun _ _ _ => rfl) (fun _ => .refl _) (fun w => f a (w ())) _ _ inferInstance inferInstance).trans
      (mean_unif_congr (Equiv.funUnique Unit _) (f a))
  obtain ⟨r, -, least⟩ := exists_min_image univ (fun r : Rows Z => mean μ fun a => f a (r a.1)) univ_nonempty
  refine ⟨r, (le_mean (unif (Rows Z)) fun r' _ => least r' (mem_univ _)).trans ?_⟩
  rw [mean_comm]
  exact mean_mono _ fun a _ => (one a).le

variable {P : SeedEngine.Setup.Setting} (T : Serves S.E Z.top.short P) (v : Z.top.short.Streams)
/-- The function under pair keys that gives the answers v. -/
def paired : P.K → P.Known := fun _ => fun
  | (_, _, .inl _) => (0 : P.K)
  | (_, _, .inr y) => if h : ∃ l, T.label l = y then h.choose_spec ▸ (T.answer h.choose).symm (v h.choose) else (P.out' y).some
theorem paired_at (k n a l) : T.answer l (paired T v k (n, a, .inr (T.label l))) = v l := by
  have h : ∃ l', T.label l' = T.label l := ⟨l, rfl⟩
  have e (l' : Z.top.short.Label) (q : T.label l' = T.label l) : T.answer l (q ▸ (T.answer l').symm (v l')) = v l := by
    obtain rfl := T.label.injective q
    exact Equiv.apply_symm_apply ..
  simp only [paired, dif_pos h]
  exact e _ _
variable {τ : P.Terms} {run : P.H → P.Id} (fit : T.fits τ) (hon : S.E.corrupt = ∅)
include fit hon
theorem dealt_holds (D : Dealing P) (hD : ∀ k y, D.F k y = paired T v k (y.1.1, y.1.2, .inr y.2)) {Q σ : Type} {R : Q → Type}
    (h : (c : Q) → σ → PMF (R c × σ)) (make hash) (inj : Injective run) (u : σ) :
    ∀ r ∈ (lawWith (dealer D h make hash) ((dealOut D τ run).via fun c => .ask (.inl c) .ret) ((0, fun _ => .unused), u)).support,
      Holds T (fun _ _ => v) v (fun j => run (T.same j)) (dealer D h make hash) r.2 := fun r hr => by
  obtain ⟨n, k, -, st⟩ := dealOut_stores D h make hash inj.injOn u r hr
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have st' (j) := st _ (mem_sdiff.2 ⟨mem j, fun c => notMem_empty j (hon ▸ (T.corrupt j).1 c)⟩)
  refine ⟨SeedEngine.Specified.shows D r.2.1.2, n, fun c => PMF.pure_map .., fun j => ⟨_, by simp only [SeedEngine.Specified.shows, st' j]; rfl, rfl, fit, rfl⟩,
    fun j l has => ?_⟩
  unfold value
  generalize Z.top.short.keyOf l = a at has
  rcases a with U | a | U
  · simp only [SeedEngine.Specified.shows, st' j, Option.elim]
  · obtain ⟨i, rfl⟩ := Sym2.mem_iff_exists.1 has.1
    have ne : i ≠ j := fun e => has.2 (by simp [e])
    dsimp only
    rw [peer_mk]
    simp only [SeedEngine.Specified.shows, st' j, if_pos (mem_erase.2 ⟨T.same.injective.ne ne, mem i⟩), Option.map_some, Option.getD_some, hD]
    exact paired_at ..
  · simp only [dif_pos has.2, SeedEngine.Specified.shows, st' j, Option.elim]
theorem stored_holds {W : P.Wiring} (hW : W.F = paired T v) {y o} {s : P.State P.K}
    (st : ∀ j ∈ P.holders τ, s (run j) = .stored (takenAt (bytes W) (naming τ y) o j)) (j l) (has : Has j (Z.top.short.keyOf l)) :
    value T (fun _ _ => v) (shown W s) j (run (T.same j)) l = v l := by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  unfold value
  generalize Z.top.short.keyOf l = a at has
  rcases a with U | a | U
  · simp only [SeedEngine.Setup.Witness.Passing.shown, st _ (mem _), Option.elim]
  · obtain ⟨i, rfl⟩ := Sym2.mem_iff_exists.1 has.1
    have ne : i ≠ j := fun e => has.2 (by simp [e])
    dsimp only
    rw [peer_mk]
    simp only [SeedEngine.Setup.Witness.Passing.shown, st _ (mem _)]
    rw [if_pos (show T.same i ∈ SeedEngine.Setup.Setting.Live.peers _ from mem_erase.2 ⟨T.same.injective.ne ne, mem i⟩), hW]
    exact paired_at ..
  · simp only [dif_pos has.2, SeedEngine.Setup.Witness.Passing.shown, st _ (mem _), Option.elim]

variable {p : S.E.Plan} {wrap z} {K : (kid : S.Kid) → Prog (Under Z (mat kid)) Under.Ans (Bytes × Sig)} {msg : Bytes}
omit fit hon in
/-- The run makes no message of a class that its first part does not make. -/
theorem run_calls {B β : Type} {RB : B → Type} {pre : Prog B RB β} {run : S.E.H → P.Id} (sh : p.prog.Shape S.X) {o : B → Bool}
    (h : pre.Calls o 0) {φ} : (above T S.X (filling Z.fill₀) (fun _ _ => v) (tested H ∅ φ (leads p wrap z pre run K))).Calls
      (Sum.elim o fun _ => false) 0 := by
  rw [above_eq]
  refine calls_aside ((inner_calls T _ o false (n := 0) ?_ _).of_le (by rintro ((_ | _) | _) h <;> exact h))
  refine (tested_looks (Sum.elim o fun _ => false) ((leads_calls (H := H) (a := 0) (c := 0) ?_ fun _ => .none _ 0).mono
    le_rfl)).of_le (by rintro ((_ | _) | c) h <;> first | exact h | (cases c <;> cases h))
  refine forger_setup _ H sh h (fun _ => rfl) ?_
  intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
variable {δ : ℝ} (pos : 0 ≤ δ)
  (inj : Injective run)
  (small : ∀ (B β σ : Type) (RB : B → Type) (pre : Prog B RB β) (h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)) u₀,
    (∀ r ∈ (lawWith h (pre.via fun c => .ask (.inl c) .ret) u₀).support, Holds T (fun _ _ => v) v (fun j => run (T.same j)) h r.2) →
    mean (lawWith h (above T S.X (filling Z.fill₀) (fun _ _ => v) (tested H ∅ (Answered H ∅ msg)
      (leads p wrap z pre (fun j => run (T.same j)) K))) u₀) (fun r => ind ¬ r.1) ≤ .ofReal δ)
include pos inj small
theorem dealer_signs (D : Dealing P) (hD : ∀ k y, D.F k y = paired T v k (y.1.1, y.1.2, .inr y.2)) :
    1 - δ ≤ dealtChance H ∅ (Answered H ∅ msg) T (fun _ _ => v) D (leads p wrap z (dealOut D τ run) (fun j => run (T.same j)) K) := by
  rw [dealtChance, dealtFresh, ← sub_sub_cancel 1 (Env.Pr _ _), ← Env.pr_not]
  refine sub_le_sub_left (Env.pr_le_ofReal _ pos ?_) _
  rw [Env.law_true]
  refine (mean_pure ..).trans_le ?_
  show mean (lawWith (ro (Dealing.Hash.law D)) _ fun _ => none) (fun r : Prop × Tab (Dealing.Hash.Ans D) => ind r.1) ≤ _
  rw [mean_lawWith_map, dealing, mean_lawWith_map, mean_lawWith_serve]
  exact small _ _ _ _ _ _ _ (dealt_holds T v fit hon D hD _ _ _ inj _)
theorem kem_signs (ok : P.Ok) (sh : p.prog.Shape S.X) {W : P.Wiring} (D : Hedging W) (hW : W.F = paired T v) (c₀ : W.κ.CT) :
    1 - Fintype.card P.Slot * W.κ.failure - δ - Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh ≤
      kemChance H ∅ (Answered H ∅ msg) T (fun _ _ => v) D
        (leads p wrap z ((sending τ run c₀).via fun c => .ask (.inl c) .ret) (fun j => run (T.same j)) K) := by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have hon' : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    exact notMem_empty l (hon ▸ (T.corrupt l).1 c)
  rw [kemChance]
  refine le_trans (sub_le_sub_right (le_wired pos fun s hash right => ?_) _) (le_hedged D _
    (Freshly.reorder_calls D (o := Sum.isRight) ?_ (fun _ => rfl) (fun _ => rfl) fun _ => rfl))
  swap
  · exact run_calls T v sh (via_none (fun c => by exact ⟨Nat.zero_le _, fun _ => trivial⟩) _)
  let K₀ := Common.under (ev s hash) (layer (onBytes fun k => (s.keys k).1))
  let K' := fun c u => lawWith (Common.under K₀ (keeps (Derive.law D))) (reorder D c) u
  have low (c : Wire W) (Tb u) : K' (.inl (.inl c)) (Tb, u) = (K₀ (.inl c) u).map fun r => (r.1, Tb, r.2) :=
    (lawWith_one ..).trans (under_keeps_inl ..)
  have look (Tb u) (c : P.Look) : K' (.inr c) (Tb, u) = .pure (shown W u.2 c, Tb, u) :=
    (lawWith_one ..).trans ((under_keeps_inl ..).trans ((congrArg _ (look_still s hash _ u c)).trans (PMF.pure_map ..)))
  rw [unhedged, aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via]
  refine small _ _ _ _ _ K' _ fun r hr => ?_
  have e : lawWith K' (((sending τ run c₀).via fun c => .ask (.inl c) .ret).via fun c => .ask (.inl c) .ret)
      (fun _ => none, fun _ => none, SeedEngine.Setup.Proof.blank P P.K) = (lawWith K₀ ((sending τ run c₀).via fun c => .ask (.inl c) .ret)
        (fun _ => none, SeedEngine.Setup.Proof.blank P P.K)).map fun r => (r.1, fun _ => none, r.2) := by
    rw [via_via, lawWith_via, lawWith_via]
    exact (lawWith_abs (fun u => (fun _ => none, u)) (fun c u => by
      rw [lawWith_one]; exact ((lawWith_one ..).trans (low c _ u)).symm) _ _).symm
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ hr)
  obtain ⟨y, st⟩ := sending_kept c₀ hash _ ok hon' inj.injOn right r' hr'
  exact ⟨shown W r'.2.2, P.hashName (naming τ y), look _ r'.2,
    fun j => ⟨_, by simp only [SeedEngine.Setup.Witness.Passing.shown, st _ (mem j)]; rfl, rfl, fit, rfl⟩,
    fun j l has => stored_holds T v fit hon hW st j l has⟩
omit pos inj small fit hon

/-- **A signature on each set-up with one name of a run for each holder.** -/
theorem signed_of (hT : ToTyped) (hA : AsSession) (hC : ToCell) (hM : Makes) (hS : Splits) (ok : P.Ok) (ids : Fintype.card P.Id = Γ.N)
    (all : Fintype.card P.H = Γ.N) (fit : T.fits τ) (inj : Injective run) {sz : Sizes} (fits : Z.Fits S.K.expandA ∅ sz) {t η}
    (r : Ready Z p wrap t η) (steady : Steady (D := Unit) (fun _ _ => v) p.prog t) (outs : ∃ r x, p.prog.out r x ≠ none) (z : S.E.H → Z.Y₀.Beside) {b n k : ℕ}
    (pages : ∑ k, Z.Y₀.first.count k ≤ b) (few : (1 + b) * p.calls ≤ 2 ^ 64)
    (small : (2 * p.calls : ℕ) * (p.prog.nodeChance + .ofReal η) ≤ .ofReal (1 / 2 ^ 190))
    (x : (A : Mat) → Bytes → (S.J A).Session) (tells : ∀ A m, (x A m).msg = m) (X : ∀ A m, (x A m).Fits ∅ k)
    (β : (A : Mat) → G.H → (Z.Y A).Beside) (same : ∀ A Q Q', (Z.low A).read Q = (Z.low A).read Q')
    (fill : ∀ A Q j r sent e m, (S.J A).X.read Q r e = some m → (∀ w, Q.when w = r → Q.owner w = some j → m w = sent w) →
      Z.fill A Q j r sent e = e) (hb : ∀ A, ∑ k, (Z.Y A).first.count k ≤ b)
    (calls : ∀ H A m pk, ((x A m).sign H pk).Calls (fun _ => true) n) (most : (1 + b) * n ≤ 2 ^ 64)
    (cost : ∀ A, reading Z A sz (even ((1 + b) * n)) 0 ≤ 1 / 2 ^ 127)
    (rate : ∀ H m rid rho s t u y, size s.1 ≤ 4 → size s.2 ≤ 4 → ¬ Odd (S := S) H (rid, rho, image (S.K.expandA rho) s) m →
      0.132 ≤ Setup.Session.delivers { x (S.K.expandA rho) m with table := t, streams := u, key := y } H ∅ (rho, S.K.expandA rho) s) :
    Z.Signed P := by
  refine ⟨T, v, fun H msg => ?_⟩
  obtain ⟨_, -, good⟩ := r.order
  let K (kid : S.Kid) := raised H (β _) (x (mat kid) msg) kid.pk
  let f (a : S.Kid × S.Memory) (w : Proof.Told Z (mat a.1)) : ℝ≥0∞ := if Gave a then (if Odd H a.1 msg then 0 else
    storeFails H a.1 w (fun i => (a.2.keys i a.1).getD 0) (K a.1)) else 1
  obtain ⟨w, le⟩ := exists_rows (madeLaw p wrap v z) f
  have mean_f : mean (madeLaw p wrap v z) (fun a => mean (unif _) (f a)) ≤ .ofReal (7 / 8) := by
    refine (mean_mono _ (g' := fun a => ind (¬ Gave a) + (.ofReal (1 - 0.132) + .ofReal (1 / 2 ^ 127))) fun a _ => ?_).trans ?_
    · by_cases g : Gave a
      · by_cases o : Odd H a.1 msg
        · exact (mean_le _ fun _ _ => by simp only [f, if_pos g, if_pos o]; rfl).trans zero_le
        simp only [f, if_pos g, if_neg o]
        obtain ⟨⟨rid, rho, t'⟩, m⟩ := a
        obtain ⟨s, named, h₁, h₂, e, keys⟩ := g
        obtain rfl : t' = image (S.K.expandA rho) s := e
        rw [show (fun i => (m.keys i (rid, rho, image (S.K.expandA rho) s)).getD 0) = _ from funext fun i => by rw [keys i]]
        exact (under_le hT hA hC fits (X _ msg) (β _) (same _) (fill _) (hb _) (calls H _ msg) (cost _)
          fun t u => rate H msg rid rho s t u named h₁ h₂ o).trans le_add_self
      · exact (mean_le _ fun _ _ => by simp only [f, if_neg g]; rfl).trans (le_add_right (ind_pos g).ge)
    rw [mean_add_const]
    refine (add_le_add ((hM Γ G S Z p wrap t η sz.k v z r fits.keys.1 steady outs).trans small) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have fails (B β σ : Type) (RB : B → Type) (pre : Prog B RB β) (h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)) (u₀)
      (st : ∀ r ∈ (lawWith h (pre.via fun c => .ask (.inl c) .ret) u₀).support,
        Holds T (fun _ _ => joinedUp v w) (joinedUp v w) (fun j => run (T.same j)) h r.2) :=
    (hS Γ G S Z H P B β σ RB T _ _ p wrap z pre _ K msg h u₀ sz fits r.lasting
      (fun kid => SeedEngine.Keyed.Proof.Ends.map _ fun _ => tells ..) st).trans ((made_joined p wrap v w z ▸ le).trans mean_f)
  have keeps {B β : Type} {RB : B → Type} (pre : Prog B RB β) : Keeps (leads p wrap z pre (fun j => run (T.same j)) K) (Specified.small 1) smallUnder 0 :=
    leads_keeps (H := H) (forger_keeps good.shape pages le_rfl) few most (fun _ => raised_calls (hb _) (calls ..)) fun _ => raised_clock
  refine ⟨fun _ _ => joinedUp v w, paired T (joinedUp v w), fun _ _ _ => rfl, fun D hD => ⟨_, keeps (dealOut D τ run), ?_⟩, fun W D hW => ?_⟩
  · exact le_trans (by norm_num) (dealer_signs T _ fit r.honest (by norm_num) inj fails D hD)
  obtain ⟨k₀, -⟩ := W.κ.keygen.support_nonempty
  obtain ⟨c₀, -⟩ := (W.κ.encaps k₀.1).support_nonempty
  refine ⟨_, keeps _, le_trans ?_ (kem_signs T _ fit r.honest (by norm_num) inj fails ok good.shape D hW c₀.1)⟩
  have e : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
  have c : Fintype.card P.Slot ≤ Γ.N * Γ.N := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul ids.le ((Fintype.card_subtype_le _).trans_eq all)
  have c' : (Fintype.card P.Slot : ℝ) ≤ Γ.N * Γ.N := by exact_mod_cast c
  have := mul_le_mul_of_nonneg_right c' e
  rw [← ids] at this ⊢
  linarith
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
