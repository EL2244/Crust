import Graupel.Keygen.Whole.Witness.SignsRun
import Graupel.Keygen.Whole.Proof.Facts
import Graupel.Keygen.Whole.Proof.Start.Coin
import Graupel.Adaptive.Keys.Proof.Ranged
import Graupel.Proof.Games.Eng.Num
import Graupel.Proof.Top.LiveTop
/-! # Key generation: the stored key signs, proved -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Common.Threshold Graupel.Proof
open Graupel.Control (Sure May Plays Conf sure_bind sure_map sure_serve_bind sure_all sure_skip sure_each_eq sure_ask sure_pure chance_pos)
open Graupel.Live (Record Lucky Told Failed dealtBy named random_le fixed_le fixed_one fixed_zero firstRounds lastRound delivered)
open Graupel.Reshare.Control (tame_first tame_last)
open _root_.Graupel.Keygen.Whole.Control
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi Tamper.Short
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {w : Held}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z} {t : Task} {I : Finset Attempt} {msg : Bytes}
set_option maxRecDepth 100000

theorem tied : Tied := fun T N C loads _ F A test => by
  unfold Host.trial
  refine congrArg _ (bind_congr fun d => bind_congr fun y => congrArg (fun a => _ <$> (A y.1).serve a _) ?_)
  funext x u
  cases x <;> rfl
theorem fitting : Fitting := fun _ _ _ _ _ _ _ _ _ ⟨⟨test, key, Γ, v, _, _, near, short⟩, shares, _⟩ stored =>
  ⟨_, ⟨Γ, v, rfl⟩, test, key, near.trans (by norm_num), short, stored, fun l k => (shares l k).imp fun _ h =>
    ⟨h.1, h.2.1, fun i m => h.2.2 i (image_subset_image (fun j u => mem_filter.2 (stored j u)) m)⟩⟩

/-! ## The first rounds, and the last -/
theorem sure_luckyFor {g : (z : Oracle) → z.Ans} (P r) (c : Conf F T N) (a) :
    Sure g (luckyFor T N F t P r c a) (· ↔ ∃ κ, P κ ∧ Lucky F g κ t r c a) := by
  unfold luckyFor
  split
  · rename_i wt k ct ch v' e e'
    refine Sure.next (sure_each_eq fun _ => sure_ask _) (sure_pure.2 ⟨fun ⟨κ, p, u⟩ => ⟨κ, p, _, e, _, e', u⟩, ?_⟩)
    rintro ⟨κ, p, y, m, v, m', u⟩
    cases e.symm.trans m
    cases e'.symm.trans m'
    exact ⟨κ, p, u⟩
  · rename_i no
    exact ⟨False.elim, fun ⟨_, _, ⟨wt, k, ct, c⟩, m, v, m', _⟩ => no wt k ct c v m m'⟩
theorem sure_luck (P r) (c : Conf F T N) : Sure g (onOracle ((fun ok => ∃ a, ok a) <$> each 56 (luckyFor T N F t P r c)))
    (· ↔ ∃ a κ, P κ ∧ Lucky F (fun z => g (.inl z)) κ t r c a) :=
  Sure.via (g := fun z => g (.inl z)) (fun _ => rfl) (sure_map.2 ((Graupel.Control.sure_each fun a => sure_luckyFor P r c a).mono fun _ u => exists_congr u))
/-- After the first rounds, the signers stand as the parties of a dealer with the keys k. -/
def Begun (g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z) (t : Task) (I : Finset Attempt) (msg : Bytes) (k : Keys) (r : Record)
    (u : Control.Stage T N C loads F) : Prop := (∀ j ∈ t.signers, u.2.1.round j = 32) ∧ ∃ hd a K,
  let D := dealtBy (named F hd) T N k a K
  Failed (fun z => g (.inl z)) D t u.2.2.1 ∨ ∃ view kept, Told F T N (fun z => g (.inl z)) (C := C) D t I msg r u.2.2.1 view kept
theorem sure_begun {u : Control.Stage T N C loads F} {κ k} (few : #C < T) (many : T ≤ #t.signers) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
    (fresh : Fresh u) (h : Serves T N C F κ u.2.1 u.2.2.1 t.signers k) :
    Sure g ((onward T N F (firstRounds F T N u.2.2.1.log.pub.pk t I msg)).serve (replies T N C loads F w) u) fun r =>
      ∀ k', Serves T N C F κ u.2.1 u.2.2.1 t.signers k' → Begun g t I msg k' r.1 r.2 := by
  obtain ⟨a, poly⟩ := one_polynomial (by omega) h.shares
  obtain ⟨Γ, v, rfl⟩ := h.keys
  let D := dealtBy (named F (u.2.1.stored.getD 0).1) T N ⟨u.2.2.1.log.pub, κ.s, Γ, κ.g, (κ.sk, v), κ.ok⟩ a (pairs C u.2.1)
  have near : Near t.signers (D.start F C) u := by
    refine ⟨congrArg (Log.mk _) fresh.events.symm, fun j m => ⟨?_, (h.stored j m).2⟩⟩
    obtain ⟨-, y, x, -, pub, e⟩ := fresh.stored j (h.stored j m).1 (h.stored j m).2
    have share := poly j m
    rw [e] at share ⊢
    rw [← pub, show x = _ from share]
    rfl
  refine (plays_onward (tame_first ..) near (Live.plays_first D few many (fun j m => mem_honest.1 (h.stored j m).1) any has)).mono ?_
  rintro ⟨r, u'⟩ ⟨c, ⟨log, same⟩, z⟩ k' h'
  obtain ⟨Γ', v', rfl⟩ := h'.keys
  refine ⟨fun j m => (same j m).2, _, a, pairs C u.2.1, z.imp (fun f => ⟨f.1, fun j m => (same j m).1 ▸ f.2 j m⟩) fun ⟨view, kept, z⟩ =>
    ⟨view, kept, log ▸ z.shape, fun j m => (same j m).1 ▸ z.secrets j m, fun j m => (same j m).1 ▸ z.alive j m,
      fun j m => (same j m).1 ▸ z.run j m, z.values, z.out, z.made⟩⟩
theorem exact_served {κ s c S k} (m : κ ∈ Made.law.support) (h : Serves T N C F κ s c S k) (right : E.Right k)
    (light : ∀ j, ∑ i, k.g j i ^ 2 ≤ 729) : Two.Up.Setup.Exact (Graupel.setup E T N C) k.below := by
  obtain ⟨Γ, v, rfl⟩ := h.keys
  have short := h.short
  unfold Tamper.Short at short
  obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, ok, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, lock, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, key, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact Tamper.exact_short ⟨Plan.Wit.given_mem h.tested key, lock, ok⟩ short.2.2.2.1 light
    (fun r => Adaptive.After.centred_short (short.2.2.2.2.2 r)) (fun j => ⟨(right.promises j).cert, (right.promises j).const⟩)
    (right.products_of rfl rfl)
theorem sure_ended {κ s c k r a} {u : Control.Stage T N C loads F} (most : N ≤ 128) (few : #C < T) (many : T ≤ #t.signers) (alike : E.Alike)
    (m : κ ∈ Made.law.support) (h : Serves T N C F κ s c t.signers k) (right : E.Right k) (light : ∀ j, ∑ i, k.g j i ^ 2 ≤ 729)
    (begun : Begun g t I msg k r u) (luck : Lucky F (fun z => g (.inl z)) k t r u.2.2.1 a) :
    Sure g ((onward T N F (lastRound F T N c.log.pub.pk t r)).serve (replies T N C loads F w) u >>= fun z =>
      onOracle (delivered F T N msg z.1 z.2.2.2.1)) id := by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  obtain ⟨round, hd, b, K, failed | ⟨view, kept, told⟩⟩ := begun
  · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
    obtain ⟨_, run, -⟩ := (live j₀ m₀).2
    cases run.symm.trans (failed.2 j₀ m₀).2.1
  have exact := exact_served m h right light
  obtain ⟨Γ, v, rfl⟩ := h.keys
  refine sure_bind.2 ((plays_onward (tame_last ..) ⟨rfl, fun j m => ⟨rfl, round j m⟩⟩ (Live.plays_last' told few most many
    (fun j m => mem_honest.1 (h.stored j m).1) exact alike h.right luck)).mono ?_)
  rintro ⟨σ, u'⟩ ⟨c', near, z⟩
  refine Sure.via (g := fun z => g (.inl z)) (fun _ => rfl) ?_
  unfold delivered at z ⊢
  rwa [← near.1]

/-! ## The claim -/
instance (z : Oracle ⊕ Stream) : Countable (Two Oracle.Ans Stream.Ans z) := by
  rcases z with z | z
  · exact inferInstanceAs (Countable z.Ans)
  · cases z <;> infer_instance
theorem fresh_first (f x K) : Fresh (C := C) (loads := loads) (false, Early.opening f x K, firstConfig T N C F, []) :=
  ⟨rfl, fun _ _ => rfl, fun _ h => absurd rfl h, fun _ _ h => absurd (show 21 = 32 from h) (by decide)⟩
theorem sure_started {A : Player T N F PK} (few : #C < T) (many : T ≤ #t.signers) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
    (calm : Law.Calls (isStep T N F) A 0) : Sure g (started T N C loads F A t I msg) fun y => y.1.made ∈ Made.law.support ∧
      ∀ k, y.2.1.1 = y.2.1.2.2.2.1.log.pub.pk → Serves T N C F y.1.made y.2.1.2.2.1 y.2.1.2.2.2.1 t.signers k →
        Begun g t I msg k y.2.2.1 y.2.2.2 := by
  refine fun d hd f _ x _ K _ => Sure.bind (p := A.serve (replies T N C loads F d.whole) _) (fresh_serve (fresh_first f x K) calm) ?_
  rintro ⟨pk, u⟩ fresh
  refine sure_map.2 ?_
  by_cases fits : pk = u.2.2.1.log.pub.pk ∧ ∃ k, Serves T N C F d.made u.2.1 u.2.2.1 t.signers k
  · obtain ⟨rfl, k, h⟩ := fits
    exact (sure_begun few many any has fresh h).mono fun _ z => ⟨Trials.made_mem hd, fun k' _ => z k'⟩
  · exact sure_all _ fun _ => ⟨Trials.made_mem hd, fun k e h => (fits ⟨e, k, h⟩).elim⟩
theorem signs : Signs := fun T N C loads E F A t I msg most few many any has alike calm => by
  have one : luck T N C loads F A t I msg ≤ delivery T N C loads F A t I msg + (Env.random (host T N C loads F).ν).Pr
      (started T N C loads F A t I msg >>= fun _ => pure False) := by
    refine random_le (V := Two Oracle.Ans Stream.Ans) _ fun g => fixed_le ((sure_started few many any has calm).mono ?_)
    rintro ⟨d, ⟨pk, u⟩, r, u'⟩ ⟨m, begun⟩
    dsimp only at m begun ⊢
    by_cases lucky : ∃ a k, (pk = u.2.2.1.log.pub.pk ∧ Serves T N C F d.made u.2.1 u.2.2.1 t.signers k ∧ E.Right k ∧
      ∀ j, ∑ i, k.g j i ^ 2 ≤ 729) ∧ Lucky F (fun z => g (.inl z)) k t r u'.2.2.1 a
    · obtain ⟨a, k, ⟨rfl, h, right, light⟩, lucky⟩ := lucky
      exact ((PMF.coe_le_one ..).trans_eq (fixed_one (sure_ended most few many alike m h right light (begun k rfl h) lucky)).symm).trans
        le_self_add
    · exact (fixed_zero ((sure_luck ..).mono fun _ e v => lucky (e.1 v))).trans_le zero_le
  exact one.trans_eq ((congrArg _ (Graupel.Control.chance_zero (V := Two Oracle.Ans Stream.Ans) _ fun g => sure_skip fun _ => id)).trans
    (add_zero _))

theorem nu_all : (host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
theorem bind_prop {α : Type} (p : PMF α) (f : α → PMF Prop) : p.bind f True = mean p fun a => f a True := PMF.bind_apply ..

/-! ## The price of the evaluator's errors -/
section
open scoped ENNReal
/-- Some halves c0, Γ and seed values pass the tests, and the evaluator is wrong. -/
def Wrong (E : Evaluator) (ρ seed : Key) (A : Mat) (a : rowsSk.R) (a' : rowsOk.R) (s : Pair) (D : Fin 5 → LockSecret) (sk : Parts)
    (ok : Coefficients) : Prop := ∃ b : IdealKeygen.Bodies, ∃ Γ v,
  let k : Keys := ⟨⟨⟨ρ, image A s, seed, b.1, b.2⟩, A, a, a'⟩, s, Γ, D, (sk, v), ok⟩
  ∑ i, (Γ i - gammaCentre s i) ^ 2 ≤ 12230 ^ 2 ∧ Tamper.Short k ∧ ¬ E.Right k
theorem right_seeded (blind : IdealKeygen.Blind E) {k : Keys} (s) (h : E.Right k) :
    E.Right { k with table := IdealKeygen.seeded s k.table } := by
  obtain ⟨eval, rest⟩ := blind s k.table
  refine ⟨fun α j => ?_, fun α j c i => ?_, fun α j c v' i l => ?_⟩ <;> dsimp only [Evaluator.lockInput]
  · rw [eval]; exact h.nonce α j
  · rw [eval, (rest i).1, (rest i).2.1]; exact h.test α j c i
  · rw [eval, (rest i).1, (rest i).2.1, (rest i).2.2]; exact h.product α j c v' i l
theorem Wrong.seed (blind : IdealKeygen.Blind E) {ρ seed A a a' s D sk ok} (seed') (h : Wrong E ρ seed A a a' s D sk ok) :
    Wrong E ρ seed' A a a' s D sk ok := by
  obtain ⟨b, Γ, v, near, short, bad⟩ := h
  refine ⟨b, Γ, v, near, ?_, fun r => bad (right_seeded blind seed r)⟩
  unfold Tamper.Short at short ⊢
  exact short
/-- The chance of this event for given ρ and s. -/
def wrongAt (E : Evaluator) (s : Pair) (ρ : Key) : ℝ≥0∞ := mean (unif Mat) fun A => mean (unif rowsSk.R) fun a => mean (unif rowsOk.R) fun a' =>
  mean Lock.secrets fun D => mean (partsOf sparseTernary) fun sk => mean (coefficientsOf ternary) fun ok => ind (Wrong E ρ 0 A a a' s D sk ok)
theorem wrong_dealt {ε} (blind : IdealKeygen.Blind E) (h : IdealKeygen.Correct E ε) :
    (mean testedKey fun s => mean (unif Key) (wrongAt E s)) ≤ .ofReal ε := by
  refine le_trans ?_ ((mean_ind ..).trans_le h)
  unfold keyGenDist keyGen
  rw [mean_comm, lazy_sample, mean_bind]
  refine mean_mono _ fun ρ _ => ?_
  rw [lazy_sample, mean_bind]
  refine le_mean _ fun seed _ => ?_
  refine le_of_le_of_eq ?_ (congrArg (mean · _) (lazy_three Oracle.dist (x := .expandA ρ) (y := .halvesSk seed) (z := .halvesOk seed) _
    nofun nofun nofun)).symm
  unfold wrongAt
  rw [mean_comm, mean_bind]
  refine mean_mono _ fun A _ => ?_
  rw [mean_comm, mean_bind]
  refine mean_mono _ fun a _ => ?_
  rw [mean_comm, mean_bind]
  refine mean_mono _ fun a' _ => ?_
  simp only [lazy_sample, lazy_pure, mean_bind, mean_pure, skSecrets, mean_bind', mean_pure']
  refine mean_mono _ fun s _ => le_mean _ fun Γ _ => mean_mono _ fun D _ => mean_mono _ fun sk _ => le_mean _ fun v _ =>
    mean_mono _ fun ok _ => le_mean _ fun b _ => le_mean _ fun b' _ => ind_mono fun w => w.seed blind seed
theorem tested_le (φ : Pair → ℝ≥0∞) : (mean Stock.key fun s => ind (KeyTest s) * φ s) ≤ mean testedKey φ := by
  refine ENNReal.tsum_le_tsum fun s => ?_
  dsimp only
  by_cases test : KeyTest s
  swap; · rw [ind_neg test, zero_mul, mul_zero]; exact zero_le
  by_cases m : s ∈ Stock.key.support
  swap; · rw [not_not.1 m, zero_mul]; exact zero_le
  rw [ind_pos test, one_mul, testedKey, Common.given_apply (test := KeyTest) (event_ne_zero_iff.2 ⟨s, test, m⟩), if_pos test]
  exact mul_le_mul_left (le_mul_of_one_le_right' (ENNReal.one_le_inv.2 (event_le_one ..))) _
/-- The lock secrets are heavy, or the key passes its test and the evaluator is wrong. -/
def Bad (E : Evaluator) (d : Drawn) (A : Mat) (a : rowsSk.R) (a' : rowsOk.R) : Prop := (¬ ∀ j, ∑ i, d.made.g j i ^ 2 ≤ 729) ∨
  KeyTest d.made.s ∧ Wrong E ((d.coin 0).bytes 10) ((d.coin 0).bytes 12) A a a' d.made.s d.made.g d.made.sk d.made.ok
def looked (E : Evaluator) (d : Drawn) : Code Prop := call (Sum.inl (Oracle.expandA ((d.coin 0).bytes 10))) >>= fun A =>
  call (Sum.inl (Oracle.halvesSk ((d.coin 0).bytes 12))) >>= fun a => call (Sum.inl (Oracle.halvesOk ((d.coin 0).bytes 12))) >>= fun a' =>
    pure (Bad E d A a a')
theorem reorder {α β γ δ ε ζ η θ : Type} (a : PMF α) (b : PMF β) (c : PMF γ) (d : PMF δ) (e : PMF ε) (f : PMF ζ) (g : PMF η) (h : PMF θ)
    (u : δ → ℝ≥0∞) (φ : α → β → γ → δ → ε → ζ → η → θ → ℝ≥0∞) :
    (mean a fun a => mean b fun b => mean c fun c => mean d fun d => mean e fun e => u d * mean f fun f => mean g fun g => mean h fun h =>
      φ a b c d e f g h) = mean d fun d => u d * mean e fun e => mean f fun f => mean g fun g => mean h fun h => mean c fun c =>
        mean a fun a => mean b fun b => φ a b c d e f g h := by
  simp only [← mean_mul]
  simp only [mean_comm _ c]
  simp only [mean_comm _ h]
  simp only [mean_comm _ g]
  simp only [mean_comm _ f]
  simp only [mean_comm _ e]
  simp only [mean_comm _ d]
theorem bad_rare {ε} (pos : 0 ≤ ε) (blind : IdealKeygen.Blind E) (h : IdealKeygen.Correct E ε) :
    (Env.random dist).Pr (sample Drawn.law >>= looked E) ≤ (1 + 2 ^ (-182 : ℝ)) * ε + 2 ^ (-195 : ℝ) := by
  have one (d : Drawn) : lazy dist (looked E d) (fun _ => none) True ≤ ind (¬ ∀ j, ∑ i, d.made.g j i ^ 2 ≤ 729) + ind (KeyTest d.made.s) *
      mean (unif Mat) fun A => mean (unif rowsSk.R) fun a => mean (unif rowsOk.R) fun a' =>
        ind (Wrong E ((d.coin 0).bytes 10) 0 A a a' d.made.s d.made.g d.made.sk d.made.ok) := by
    refine ((mean_ind_true _).symm.trans (congrArg (mean · _) (lazy_three dist (x := .inl (.expandA _)) (y := .inl (.halvesSk _))
      (z := .inl (.halvesOk _)) _ nofun nofun nofun))).trans_le ?_
    rw [← mean_mul, add_comm, ← mean_add_const, mean_bind]
    refine mean_mono _ fun A _ => ?_
    rw [← mean_mul, ← mean_add_const, mean_bind]
    refine mean_mono _ fun a _ => ?_
    rw [← mean_mul, ← mean_add_const, mean_bind]
    refine mean_mono _ fun a' _ => ?_
    rw [lazy_pure, mean_pure, ← ind_and, add_comm]
    exact (ind_mono (Or.imp_right (And.imp_right (Wrong.seed blind 0)))).trans (ind_or_le ..)
  have coin (φ : Key → ℝ≥0∞) : (mean (unif (Fin 4 → Coin)) fun ω => φ ((ω 0).bytes 10)) ≤ .ofReal (1 + 2 ^ (-182 : ℝ)) * mean (unif Key) φ := by
    refine le_trans (le_of_eq ?_) ((mean_map (unif Coin) (·.bytes 10) φ).symm.trans_le (mean_law_le Start.mass_le φ))
    rw [← mean_unif_congr (Fin.consEquiv fun _ => Coin), mean_unif_prod]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, mean_const]
  rw [Env.Pr, Out.law_random, lazy_sample]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((bind_prop ..).trans_le (mean_mono _ fun d _ => one d)).trans ?_)
  rw [mean_add, add_comm, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine add_le_add ?_ (le_trans (le_of_eq ?_) Two.Actual.lanes_long)
  · refine le_trans ?_ (mul_le_mul_right ((tested_le _).trans (wrong_dealt blind h)) _)
    simp only [Drawn.law, Made.law, mean_bind', mean_pure', mean_const]
    rw [reorder, ← mean_mul]
    exact mean_mono _ fun s _ => (mul_le_mul_right (coin (wrongAt E s)) _).trans_eq (mul_left_comm ..)
  · simp only [Drawn.law, Made.law, mean_bind', mean_pure', mean_const]
    exact mean_ind ..
end
variable (loads t I msg) in
/-- The run after the engine's draw. -/
def tail (A : Player T N F PK) (d : Drawn) : Code (Drawn × (PK × Control.Stage T N C loads F) × Record × Control.Stage T N C loads F) := do
  let y ← (host T N C loads F).init
  let r ← A.serve (replies T N C loads F d.whole) (false, y.2)
  (d, r, ·) <$> (onward T N F (firstRounds F T N r.1 t I msg)).serve (replies T N C loads F d.whole) r.2
theorem priced : Priced := fun T N C loads E F A t I msg ε most few many any has alike calm pos blind right => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  have one : hope T N C loads F A t I msg ≤ luck T N C loads F A t I msg + (Env.random dist).Pr (sample Drawn.law >>= looked E) := by
    rw [← nu_all (T := T) (N := N) (C := C) (loads := loads) (F := F)]
    refine random_le (V := Two Oracle.Ans Stream.Ans) _ fun g => ?_
    refine fixed_le (p := sample Drawn.law) (f := fun d => tail (C := C) loads t I msg A d >>= _) (f' := fun d => tail (C := C) loads t I msg A d >>= _)
      (sure_all _ fun d => ?_)
    by_cases bad : Bad E d (g (.inl (.expandA ((d.coin 0).bytes 10)))) (g (.inl (.halvesSk ((d.coin 0).bytes 12))))
      (g (.inl (.halvesOk ((d.coin 0).bytes 12))))
    · exact ((PMF.coe_le_one ..).trans_eq (fixed_one (p := looked E d) bad).symm).trans le_add_self
    refine le_trans ((fixed_le (f'' := fun _ => pure False) (Sure.mono (P := fun y => y.1 = d ∧ Read g y.2.1.2) ?_ ?_)).trans_eq
      ((congrArg _ (fixed_zero (sure_skip fun _ => id))).trans (add_zero _))) le_self_add
    · exact fun f _ x _ K _ => Sure.bind (p := A.serve (replies T N C loads F d.whole) _) (read_serve ⟨fun _ n => absurd (show 24 ≤ 21 from n)
        (by decide), fun _ n => absurd (show 21 = 32 from n) (by decide)⟩ calm) fun _ r => sure_map.2 (sure_all _ fun _ => ⟨rfl, r⟩)
    rintro ⟨d', ⟨pk, u⟩, r, u'⟩ ⟨same, read⟩
    obtain rfl : d = d' := same.symm
    dsimp only at read ⊢
    by_cases lucky : ∃ a k, (pk = u.2.2.1.log.pub.pk ∧ Serves T N C F d.made u.2.1 u.2.2.1 t.signers k ∧
      k.table.ρ = (d.coin 0).bytes 10 ∧ k.table.seed = (d.coin 0).bytes 12) ∧ Lucky F (fun z => g (.inl z)) k t r u'.2.2.1 a
    swap; · exact (fixed_zero ((sure_luck ..).mono fun _ e v => lucky (e.1 v))).trans_le zero_le
    obtain ⟨a, k, ⟨e, h, eρ, es⟩, lucky⟩ := lucky
    refine ((PMF.coe_le_one ..).trans_eq (fixed_one ((sure_luck ..).mono fun _ iff => iff.2 ⟨a, k, ⟨e, h, ?_⟩, lucky⟩)).symm).trans le_self_add
    obtain ⟨light, good⟩ := not_or.1 bad
    obtain ⟨eA, ea, ea'⟩ := read.2 j₀ (h.stored j₀ m₀).2
    obtain ⟨test, key, near, short⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨h.tested, h.right, h.near, h.short⟩
    obtain ⟨Γ, y, rfl⟩ := h.keys
    refine ⟨by_contra fun n => good ⟨test, ?_⟩, not_not.1 light⟩
    generalize u.2.2.1.log.pub = T at *
    obtain ⟨⟨ρ, t, seed, b, b'⟩, A, a, a'⟩ := T
    dsimp only at *
    subst eρ es key
    rw [← eA, ← ea, ← ea']
    exact ⟨(b, b'), Γ, y, near, short, n⟩
  linarith [signs T N C loads E F A t I msg most few many any has alike calm, bad_rare pos blind right]

/-! ## An example -/
section
open Rates Games.Engine
theorem table_mem {k : ℕ} (h : k ≤ 34) : (k : ℤ) ∈ (tableDraw 13.2 155 16).support := by
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · exact zero_table _ _ _
  have count : 0 < tableCount 13.2 155 16 k := by
    have mass : gaussMass 13.2 155 ≤ 2.5067 * 13.2 := Z_le (by norm_num)
    have one := one_le_Z (s := 13.2) (K := 155)
    have e : Real.exp 4 ≤ 3 ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 4
    have weight : (1 : ℝ) / 3 ^ 4 ≤ gaussWeight 13.2 k := by
      have : (k : ℝ) ^ 2 ≤ 34 ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2
      refine ((one_div_le_one_div_of_le (Real.exp_pos _) e).trans_eq (by rw [one_div, ← Real.exp_neg])).trans (Real.exp_le_exp.2 ?_)
      rw [le_div_iff₀ (by norm_num)]; linarith
    refine Nat.floor_pos.2 ((one_le_div (by linarith)).2 (mass.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left weight (by positivity)))))
  have size : Games.Engine.sizeOf 13.2 155 16 (tableEntry 13.2 155 16 (k + 1)) = k := by
    refine (congrArg card (Finset.ext fun j => ?_)).trans ((Nat.card_Icc 1 k).trans rfl)
    rw [mem_filter, mem_Icc, mem_Icc]
    refine ⟨fun u => ⟨u.1.1, by_contra fun n => u.2.not_ge (c_anti (by omega))⟩, fun u => ⟨⟨u.1, by omega⟩, ?_⟩⟩
    have a := c_anti (s := 13.2) (K := 155) (n := 16) u.2
    have b := c_succ (s := 13.2) (K := 155) (n := 16) (show k ≤ 155 by omega)
    omega
  rw [PMF.mem_support_iff, draw_apply, Ne, ENNReal.ofReal_eq_zero, not_le]
  refine div_pos (Nat.cast_pos.2 (card_pos.2 ⟨2 * tableEntry 13.2 155 16 (k + 1), mem_filter.2 ⟨mem_range.2 (Live.entry_lt _ _ _ (by omega)), ?_⟩⟩))
    (by positivity)
  rw [Games.Engine.signed, if_neg (by omega), Nat.mul_div_cancel_left _ two_pos, size]
theorem chain_mem {x : ℤ} (low : 0 ≤ x) (high : x < 769) : x ∈ (chain 2 [22, 8]).support := by
  have a := table_mem (k := (x % 22).toNat) (by omega)
  have b := table_mem (k := (x / 22).toNat) (by omega)
  refine mem_bind (mem_bind (mem_bind (mem_bind (mem_pure 0) (mem_bind a (mem_pure _))) (mem_bind (zero_table _ _ _) (mem_pure _)))
    (mem_bind b (mem_pure _))) (mem_bind (zero_table _ _ _) ((PMF.mem_support_pure_iff ..).2 ?_))
  simp only [chainWeight]
  omega
/-- A draw with the errors e and nothing else. -/
def erring (e : Errors) : Draw := { still with e }
theorem erring_mem {e : Errors} (h : ∀ g, e g ∈ (partsOf (errorDraw g)).support) : erring e ∈ Draw.law.support := by
  have c {ι : Type} [Fintype ι] (i named) : (0 : ι → ℤ) ∈ (indep fun _ => chain i named).support := mem_indep fun _ => zero_chain _ _
  refine mem_bind (c _ _) (mem_bind (c _ _) (mem_bind (mem_indep fun i => ?_) (mem_bind (c _ _) (mem_bind (c _ _) (mem_bind (c _ _)
    (mem_bind (mem_indep h) (mem_pure _)))))))
  unfold maskChain; dsimp only; split_ifs <;> exact zero_chain _ _
theorem sizes_erring {κ : Made} (small : ∀ p, 2 * |κ.value p| < Checks.P') (e : Party → Errors) (ω A y φ) :
    Sizes T N C κ (fun i => erring (e i)) ⟨ω, A, y, 0, 0, φ⟩ := by
  have projected (i) : (erring (e i)).projected 0 = 0 :=
    funext fun _ => (image_zero _ _).trans (funext fun _ => sum_eq_zero fun _ _ => mul_zero _)
  have := sizes T N C small ω A y φ
  unfold Sizes at this ⊢
  simp only [projected, still_projected] at this ⊢
  exact this
/-- Errors that are 0 but on the seed rows, where they give the seed of the example. -/
theorem seed_errors : ∃ e : Errors, (∀ g, e g ∈ (partsOf (errorDraw g)).support) ∧ seedOf (0, e.seeds) = Live.seed ∧
    ∀ g : Group, ∑ a, ∑ k, e g a k ^ 2 ≤ if g.Seed then 2665511 ^ 2 else 42193 ^ 2 := by
  obtain ⟨v, hv⟩ := Rows.slots_held.2.2.1 0 Live.seed
  have char : ((769 : ℤ) : FieldP2) = 0 := QuadraticAlgebra.ext
    ((QuadraticAlgebra.re_intCast _).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 dvd_rfl)) (QuadraticAlgebra.im_intCast _)
  have slot (j t) (w : Parts) : slotValue j t (fun a k => w a k % 769) = slotValue j t w := by
    simp only [slotValue, partsValue, zsmul_eq_mul, Int.emod_def, Int.cast_sub, Int.cast_mul, char, zero_mul, sub_zero]
  have range (x : ℤ) : 0 ≤ x % 769 ∧ x % 769 < 769 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  refine ⟨fun g a k => if g.Seed then v (.ofNat 3 (g.number - 51)) a k % 769 else 0, fun g => mem_each fun a => mem_each fun k => ?_,
    Eq.trans (funext₃ fun b r a => congrArg FieldP2.toSlot (Eq.trans (congrArg _ ?_) (slot _ _ (v b)))) hv, fun g => ?_⟩
  · unfold errorDraw
    dsimp only
    split_ifs
    exacts [chain_mem (range _).1 (range _).2, zero_table _ _ _]
  · obtain ⟨i, hi, kind, number⟩ := Groups.exists_seed b
    simp only [Errors.seeds, hi, Option.elim_some, if_pos ((Groups.seed_sk i).2 ⟨b, kind⟩), number, Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self]
  · by_cases s : g.Seed
    · simp only [if_pos s]
      refine (sum_le_card_nsmul _ _ (15360 * 769 ^ 2) fun i _ => (sum_le_card_nsmul _ _ (769 ^ 2) fun k _ => ?_).trans (by simp)).trans (by simp)
      exact pow_le_pow_left₀ (range _).1 (range _).2.le 2
    · simp only [if_neg s, zero_pow two_ne_zero, sum_const_zero]
      positivity
end
theorem signed_once : Signed := by
  obtain ⟨o, ho⟩ := Sign.cok_chal.1
  obtain ⟨e, mem, seeded, small⟩ := seed_errors
  let F := Live.silentPrimitives Live.inClear
  refine ⟨Live.inClear, F, fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, ?_, Live.inClear_alike,
    fun T N C t I msg room most few inside many good any has => ?_⟩
  · refine le_trans (MeasureTheory.measure_mono (t := (fun κ : Keys => κ.table.ρ) ⁻¹' {0}) fun κ ⟨_, _, _, _, _, bad⟩ => by_contra fun ne =>
      bad ⟨fun _ _ p => (ne p.1).elim, fun _ _ _ _ p => (ne p.1).elim, fun _ _ _ _ _ _ p => (ne p.1).elim⟩) ?_
    rw [← PMF.toOuterMeasure_map_apply, Live.rho_law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
      Real.rpow_neg zero_le_two, ENNReal.ofReal_inv_of_pos (by positivity), show (256 : ℝ) = (256 : ℕ) by norm_num, Real.rpow_natCast,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show 256 ^ 32 = 2 ^ 256 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat]
  intro A
  have fit : Fit T N C := ⟨room, most, few, inside⟩
  have calm : Law.Calls (isStep T N F) A 0 :=
    (Rates.relay_calls C (c := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) _).map.law
  obtain ⟨u, hu⟩ : (uploaders T N C).Nonempty := by
    by_contra n
    have sub : range T ⊆ C.image Fin.val := fun k hk => by_contra fun hc => n ⟨⟨k, ((mem_range.1 hk).trans_le room).trans_le most⟩,
      mem_uploaders.2 ⟨mem_honest.2 ⟨(mem_range.1 hk).trans_le room, fun m => hc (mem_image_of_mem _ m)⟩, mem_range.1 hk⟩⟩
    have := (card_le_card sub).trans card_image_le
    rw [card_range] at this
    omega
  let g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z
    | .inl z => Live.answers o z | .inr (.projection _) | .inr (.claims _) | .inr (.forms _) => 0
  have full (z) : g z ∈ ((host T N C (fun _ => True) F).ν z).support := by
    rcases z with z | _ | _ | _
    · exact Graupel.Control.law_full (Live.answers o) z
    all_goals exact PMF.mem_support_uniformOfFintype _
  let d : Drawn := ⟨Rates.withKey 0, 0, 0, 0, 0⟩
  let f (i : Party) : Draw := erring (if i = u then e else 0)
  let P : Public := ⟨0, 0, (Live.answers o (.halvesSk (Coin.bytes 0 12)), Live.answers o (.halvesOk (Coin.bytes 0 12))), 0, 0, 0⟩
  let ρ := plain d f 0 0 P 0 fun _ J => J
  have zero : (∀ i, |(0 : Pair).1 i| ≤ 4) ∧ ∀ i, |(0 : Pair).2 i| ≤ 4 := ⟨fun _ => by simp, fun _ => by simp⟩
  have sizes : Sizes T N C d.made f P := sizes_erring (Rates.withKey_small zero) ..
  have auto (k) : d.made.value (.auto k) = 0 := by simp [d, Made.value, correlation, Rates.withKey, polyMul, part]
  have bit : d.made.bit = 1 := funext fun b => if_pos (by
    have : d.made.tested b = 0 := by
      unfold Made.tested
      simp only [d, Rates.withKey_square, auto, zero_pow two_ne_zero, sum_const_zero, mul_zero, add_zero]
      fin_cases b <;> rfl
    rw [this, Int.cast_zero, ZMod.val_zero]; exact Nat.zero_le _)
  have table := Path.table_eq (ρ := ρ) sizes
  have errors : (ρ.seen T N C).e = e := (sum_ite_eq' ..).trans (if_pos hu)
  have gamma : (ρ.seen T N C).gamma = 0 := by
    have a : (ρ.joint T N C).gamma = 0 := Path.joint_gamma.trans (sum_eq_zero fun _ _ => funext fun k => Rates.still_own (.gamma k))
    have b : autoOf (d.made.value - (ρ.joint T N C).mask) = 0 := funext fun k =>
      (Path.seen_opened (ρ := ρ) (.auto k)).trans ((congrArg₂ (· - ·) (auto k) (sum_eq_zero fun _ _ => rfl)).trans (sub_zero _))
    show (ρ.joint T N C).gamma + nearGamma (autoOf (d.made.value - (ρ.joint T N C).mask)) = 0
    rw [a, b]
    exact funext fun k => by simp [nearGamma]
  let k : Keys := ⟨(ρ.v31 T N C).table, 0, 0, 0, (0, e.seeds), 0⟩
  have key : k.table.t = image k.table.A 0 := (t_true (ρ := ρ) sizes).trans (add_zero _)
  have short : Tamper.Short k := by
    refine TrueUpload.short_of d.made _ 0 e ?_ small
    rw [show (ρ.v31 T N C).table = _ from table, Path.phi_told, Path.phi_told]
    show phi d.made.value P.table (ρ.seen T N C).gamma (ρ.seen T N C).e.seeds + (ρ.seen T N C).e.rows - _ = _
    have split := Read.phi_add P.table d.made.value 0 0 0 0 e.seeds
    rw [add_zero, add_zero, zero_add] at split
    rw [gamma, errors, split, add_assoc, add_sub_cancel_left]
  have eρ : k.table.ρ = 0 := funext fun i => by show Coin.bytes 0 10 i = 0; simp [Coin.bytes]
  have right : Live.inClear.Right k := Live.inClear_right seeded rfl rfl
  obtain ⟨a, inside⟩ := any
  have path {q : Drawn × (PK × Control.Stage T N C (fun _ => True) F) × Record × Control.Stage T N C (fun _ => True) F → Code Prop}
      (last : ∀ u r u', Serves T N C F d.made u.2.1 u.2.2.1 t.signers k → Begun g t I msg k r u' →
        Lucky F (Live.answers o) k t r u'.2.2.1 a → Sure g (q (d, (u.2.2.1.log.pub.pk, u), r, u')) id) :
      May g (started T N C (fun _ => True) F A t I msg >>= q) id := by
    have same : replies T N C (fun _ => True) F d.whole = answers T N C F (own T N C) d.whole :=
      funext fun x => funext fun ⟨_, _, _, _⟩ => by rcases x with (x | z | ⟨i, r⟩) | σ <;> rfl
    have run := (same ▸ sure_own (g := g) (F := F) (x := 0) (K := 0) fit rfl sizes ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ bit).and
      (fresh_serve (fresh_first f 0 0) (Rates.relay_calls C (c := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
        (fun _ => le_rfl) honestly).law)
    refine ⟨d, Rates.mem_bind (Rates.withKey_mem zero) (Rates.mem_bind (Rates.mem_unif 0) (Rates.mem_bind (Rates.mem_unif 0)
      (Rates.mem_bind (Rates.mem_unif 0) (Rates.mem_bind (Rates.mem_unif 0) (Rates.mem_pure _))))), f, Rates.mem_indep fun i => ?_,
      0, Rates.mem_unif _, 0, Rates.mem_unif _, Sure.may (sure_bind.2 (sure_bind.2 (sure_pure.2 (sure_bind.2 (sure_serve_bind.2 (run.mono ?_))))))⟩
    · refine erring_mem fun g => ?_
      split_ifs
      · exact mem g
      · refine Rates.zero_parts ?_
        unfold errorDraw; split_ifs
        exacts [Rates.zero_chain _ _, Rates.zero_table _ _ _]
    rintro ⟨v, u⟩ ⟨⟨rfl, -, log, -, all⟩, fresh⟩
    have pub : u.2.2.1.log.pub = k.table := congrArg Log.pub log
    have serves : Serves T N C F d.made u.2.1 u.2.2.1 t.signers k := ⟨⟨0, e.seeds, by rw [pub]; rfl⟩, (by show KeyTest 0; simp [KeyTest, sideSum, correlation, polyMul, part]), pub ▸ key,
      (by simp [k, Plan.Wit.centre_zero]), short,
      fun j m => ⟨good j m, (all j (good j m)).1⟩, fun l c => (Path.true_shares (ρ := ρ) fit (Path.opened_ok (ρ := ρ) sizes) rfl
        (fun j m => (all j m).2) l c).imp fun _ h => ⟨h.1, h.2.1, fun i m => h.2.2 i (image_subset_image good m)⟩⟩
    refine sure_pure.2 (sure_map.2 ?_)
    show Sure g ((onward T N F (firstRounds F T N k.table.pk t I msg)).serve _ u) fun r => Sure g (q (d, (k.table.pk, u), r)) id
    rw [← pub]
    refine (sure_begun few many ⟨a, inside⟩ has fresh serves).mono fun ⟨r, u'⟩ z => last u r u' serves (z k serves) ?_
    obtain ⟨-, hd, b, K, ⟨⟨id, fails⟩, -⟩ | ⟨view, kept, told⟩⟩ := z k serves
    · exact (fails ⟨eρ, rfl⟩).elim
    obtain ⟨blk, s, -, ⟨id, eb⟩, made, picks⟩ := told.made a inside
    obtain ⟨y, pick⟩ : ∃ y, r.picks a = some y := by
      refine Option.isSome_iff_exists.1 ?_
      rw [show r.picks a = _ from picks, Option.isSome_map, Live.offsetOf, Option.isSome_map]
      exact Live.firstGood_some (ho ▸ Sign.cok_chal : GoodChallenge (sampleInBall o))
    obtain ⟨v', value⟩ : ∃ v', r.values a = some v' := ⟨_, by rw [told.values a, pick, Option.map_some]⟩
    obtain ⟨ks, hk⟩ : ∃ ks : Party → Graupel.Kept _, ∀ j ∈ t.signers, kept j a = some (ks j) ∧
        (ks j).block = Live.inClear.eval k.table Live.streams := ⟨_, fun j m => ⟨made j m, eb⟩⟩
    obtain ⟨formed, -⟩ := told.scene' (v' := v') (α := Live.streams) many (fun j m => mem_honest.1 (good j m)) pick hk
    refine ⟨y, pick, v', value, ks, Live.streams, view, fun j m => ⟨(hk j m).2, _, told.run j m, ?_⟩, ?_⟩
    · dsimp only
      rw [(hk j m).1, pick]; rfl
    generalize hs : Live.sceneOf .. = s at formed ⊢
    have hκ : s.κ = k := by rw [← hs]; rfl
    have hα : s.α = Live.streams := by rw [← hs]; rfl
    obtain ⟨b, K, p⟩ := formed.secrets
    refine ⟨?_, Live.quiet s, Live.fits (T := T) (N := N) { s with p := fun j => { s.p j with handle := 0 } } ⟨⟨b, K, fun j m =>
      congrArg (fun p : Secrets => { p with handle := 0 }) (p j m)⟩, formed.many, formed.inside, formed.wide, formed.w⟩
      (fun k m => by simp [Live.inClear]) (fun _ _ => rfl) (by rw [hκ]; rfl) ?_ (by rw [hκ])⟩
    · rw [Live.Scene.Accepted, hκ, hα, show seedOf k.sk = _ from seeded, Live.generate_eq]
      exact Live.accepts_plain ..
    · show s.κ.table.t = 0
      rw [hκ]
      exact key.trans ((congrArg₂ (· + ·) (Live.app_zero _) Live.modq_zero).trans (add_zero _))
  have light (j) : ∑ i, k.g j i ^ 2 ≤ 729 := by simp [k]
  exact ⟨calm, chance_pos _ full (path fun _ _ _ h _ l => (sure_luck ..).mono fun _ u => u.2 ⟨a, k, ⟨rfl, h, right, light⟩, l⟩),
    chance_pos _ full (path fun _ _ _ h _ l => (sure_luck ..).mono fun _ u => u.2 ⟨a, k, ⟨rfl, h, rfl, rfl⟩, l⟩),
    chance_pos _ full (path fun _ _ _ h b l => sure_ended most few many Live.inClear_alike (Rates.withKey_mem zero) h right light b l)⟩
theorem _root_.Graupel.Keygen.Whole.Control.signing : Signing := ⟨tied, fitting, signs, priced, signed_once⟩
end Graupel.Keygen.Whole.Relay
