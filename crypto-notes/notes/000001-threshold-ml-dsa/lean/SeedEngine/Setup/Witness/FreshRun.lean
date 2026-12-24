import SeedEngine.Setup.Main
import SeedEngine.Setup.Witness.Served
import SeedEngine.Setup.Witness.PassesAtSize
import SeedEngine.Witness.PackedHonest
/-! # The claim from fresh bytes to the engine has instances at the sizes of `AtSize`

The set-up is that of the designs, on a toy KEM that hides nothing. So the terms of the solvers may be large, and the instances show only that the
premises hold together and that an honest run within the caps passes. -/
noncomputable section
namespace SeedEngine.Setup.Witness.Served
open Finset Classical Common Function
open _root_.SeedEngine.Setup.Setting
open SeedEngine.Setting (Counts hiddenKeys perKey)
open SeedEngine.Witness (Close)
open Keyed.Witness (bitKeying bits_meet)
open GyreHelped.Links (Key Digest)

/-- Among at most 32 holders a step reads at most `2³⁸` streams under hidden keys. -/
theorem perStep_le (E : SeedEngine.Setting) [E.Chosen] (h : Fintype.card E.H ≤ 32) : E.perStep ≤ 2 ^ 38 := by
  have a : #{B ∈ E.family | Disjoint B E.corrupt} ≤ 2 ^ 32 :=
    (card_le_univ _).trans (Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos h))
  have b : (Fintype.card E.H - #E.corrupt).choose 2 ≤ 32 ^ 2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
  have c := Keyed.termCount E {E.plus}
  rw [card_singleton] at c
  refine (sum_le_card_nsmul _ _ 33 fun a _ => ?_).trans ?_
  · unfold perKey; split <;> omega
  · rw [smul_eq_mul]; omega

variable {E : SeedEngine.Setting} [E.Chosen] (e : E.H ↪ Fin 32) (n : ℕ) (h₁ h₂ h₃)

/-- A set-up of the designs among 32 parties with `n` runs, for streams of bits and terms that list keys of the toy KEM. -/
abbrev bitSetup : Setting := setup (N := 29) e (bitKeying E) n Key h₁ h₂ h₃

variable (F₀ : Key → (bitSetup e n h₁ h₂ h₃).Known)

/-- The toy KEM, with the keys that the terms list. -/
@[reducible] def listed : (bitSetup e n h₁ h₂ h₃).Wiring := ⟨toyKem, Prod.snd, F₀⟩

/-- Salts and coins from 64 fresh bytes. -/
@[reducible] def fresh : Hedging (listed e n h₁ h₂ h₃ F₀) where
  Seed := Key
  Coins := Key
  Fresh := Digest
  gen k := (k, k)
  enc (e : Key) (s : Key) := ((s + e : Key), s)
  keygen := rfl
  encaps _ := rfl

/-- The environments of this set-up and the engine. -/
abbrev Outside := Joint (bitKeying E) (bitSetup e n h₁ h₂ h₃)
  (Wire (listed e n h₁ h₂ h₃ F₀) ⊕ Derive (fresh e n h₁ h₂ h₃ F₀)) (Two Wire.Ans (Derive.Ans (fresh e n h₁ h₂ h₃ F₀)))

/-- The calls of the hashes for pair keys, salts and coins. -/
abbrev hashes {K : E.Keying} {P : Setting} {W : P.Wiring} {D : Hedging W} : ((Wire W ⊕ Derive D) ⊕ P.Look) ⊕ Top K P → Bool
  | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true
  | _ => false

/-- The premises of `FreshAtSize` on types, sizes and rules hold on this set-up. So its bound holds for each environment within the caps,
with at most `2¹²⁸` calls in which a party reads streams. -/
def Bounded (X : E.Profile) (T : Serves E (bitKeying E) (bitSetup e n h₁ h₂ h₃)) (F : Digest → (bitKeying E).Fn)
    (M : E.Program → E.Matching) : Prop :=
  let P := bitSetup e n h₁ h₂ h₃
  let D := fresh e n h₁ h₂ h₃ F₀
  (P.Ok ∧ E.Sized 256 ∧ E.Rings 256 X.used ∧ Premises (bitKeying E) X {E.plus} M (q ^ 11) 1 1 (1 / 2 ^ 300) ∧
    Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧ Fintype.card P.Id ≤ 2 ^ 64 ∧ Fintype.card P.H ≤ 32 ∧
    (listed e n h₁ h₂ h₃ F₀).κ.failure ≤ 1 / 2 ^ 174 ∧ Fintype.card D.Fresh = 2 ^ 512 ∧
    ∀ m ≤ 2 ^ 128, E.perStep * (m : ℕ) * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 129) ∧
  ∀ (A : Outside e n h₁ h₂ h₃ F₀ Prop) (N : Counts) (m : ℕ), Setting.Counted A N m → N.Capped X → m ≤ 2 ^ 128 → A.Calls hashes (2 ^ 128) →
    let A' := (above T X F A).via (reorder D)
    Setting.hedged D A' < goal T X F (freshOpens D) (freshSimulator D) {E.plus} M A + wiredTerms (unhedged D A') +
      |setTerms T X F (freshOpens D) (freshSimulator D) {E.plus} A| + 1 / 2 ^ 119 + n / 2 ^ 169

set_option exponentiation.threshold 600 in
/-- **All premises of the claim together.** Take an engine and a profile at the sizes of `AtSize`, and the set-up of the designs among 32
parties with at most `2⁶⁴` runs, any hashes, any functions under the keys, streams of bits, a toy KEM and 64 fresh bytes. -/
theorem bounded {X : E.Profile} (h : Close X) (hn : n ≤ 2 ^ 64) (T F) : ∃ M, Bounded e n h₁ h₂ h₃ F₀ X T F M := by
  obtain ⟨ok, s, r, M, hM, -⟩ := h
  have d : Fintype.card Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have pre : Premises (bitKeying E) X {E.plus} M (q ^ 11) 1 1 (1 / 2 ^ 300) :=
    ⟨ok, hM, by norm_num [q], SeedEngine.Proof.least s r, .inl rfl, (bits_meet ..).1, mem_singleton_self _,
      fun U hU => by rw [mem_singleton.1 hU]; exact ok.within⟩
  have cost (m : ℕ) (hm : m ≤ 2 ^ 128) : E.perStep * m * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 129 := by
    have a : (E.perStep : ℝ) ≤ 2 ^ 38 :=
      (Nat.cast_le.2 (perStep_le E ((Fintype.card_le_of_embedding e).trans_eq (Fintype.card_fin _)))).trans_eq (by norm_num)
    have b : (m : ℝ) ≤ 2 ^ 128 := (Nat.cast_le.2 hm).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul a b m.cast_nonneg (by norm_num)) (by norm_num)).trans (by norm_num)
  refine ⟨M, ⟨designs_ok, s, r, pre, designs_sizes.1, designs_sizes.2, (Fintype.card_fin n).trans_le hn, (Fintype.card_fin _).le,
    toy_failure.trans_le (by positivity), d, cost⟩, fun A N m count cap hm calls => ?_⟩
  have := freshAtSize E _ _ designs_ok T X F {E.plus} M 256 (1 / 2 ^ 300) s r pre designs_sizes.1 designs_sizes.2
    ((Fintype.card_fin n).trans_le hn) (Fintype.card_fin _).le _ (fresh e n h₁ h₂ h₃ F₀)
    (toy_failure.trans_le (by positivity)) d A N m count cap (cost m hm) calls
  rwa [show Fintype.card (bitSetup e n h₁ h₂ h₃).Id = n from Fintype.card_fin n] at this

/-! ## An honest run from fresh bytes on -/
section Run
open Passing Proof Proof.Stored Proof.Net Serving
variable {K : E.Keying} {P : Setting} {W : P.Wiring} (D : Hedging W)

theorem wired_not (A : Network W Prop) : wired (Not <$> A) = 1 - wired A := by
  unfold wired
  rw [← Env.pr_not]
  simp only [client, aside, serve_map, via_map, Functor.map_map, _root_.map_bind]

theorem hedged_not (A : Caller D Prop) : Setting.hedged D (Not <$> A) = 1 - Setting.hedged D A := by
  unfold Setting.hedged
  rw [← Env.pr_not]
  simp only [serve_map, Functor.map_map, _root_.map_bind]

/-- An event is as likely with derived salts and coins, but for two runs that draw the same bytes, if the environment does not call these hashes. -/
theorem le_hedged (A : Caller D Prop) (h : A.Calls Sum.isRight 0) :
    wired (unhedged D A) - Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh ≤ Setting.hedged D A := by
  have a := Setup.hedged P W D (Not <$> A) 0 h.map
  have e : unhedged D (Not <$> A) = Not <$> unhedged D A := by simp only [unhedged, aside, serve_map, Functor.map_map]
  rw [e, wired_not, hedged_not, Nat.cast_zero, zero_add] at a
  linarith

variable (X : E.Profile) (τ : P.Terms) (run : P.H → P.Id) (c₀ : W.κ.CT) (T : Serves E K P) (i : E.H) (p : E.Plan)

/-- The whole run: an honest coordinator relays a set-up, party `i` is asked for a salt, all holders admit their runs, and the batch of the plan
runs. The event is that the early request is refused and that all targets get a result. -/
def freshRun : Joint K P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop := do
  ((sending τ run c₀).via fun c => .ask (.inl c) .ret).via fun c => .ask (.inl (.inl c)) .ret
  admitting X (fun j => run (T.same j)) i p

variable {X τ run c₀ T i p}

/-- The run keeps to the counts of its batch with one more call, has one name, and calls none of the hashes of the set-up. -/
theorem fresh_counted (hP : p.prog.Shape X) :
    Setting.Counted (freshRun D X τ run c₀ T i p) ⟨p.calls + 1, p.calls + 1, p.calls + 1, p.calls + 1, 1⟩ (p.calls + 1) ∧
      (freshRun D X τ run c₀ T i p).Calls hashes 0 := by
  have pre (o : E.Call → Bool) : (((sending τ run c₀).via fun c => .ask (.inl c) .ret).via fun c => .ask (.inl (.inl c)) .ret :
      Joint K P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Unit).Calls (Top.mark o) 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero rfl _) (.none _ 0)
  have all (o : E.Call → Bool) : (freshRun D X τ run c₀ T i p).Calls (Top.mark o) (p.calls + 1) := by
    refine .bind_le (b := 1 + (0 + 1 * p.calls)) (pre o) (fun _ => .bind (.call_one _) fun _ =>
      .bind (admit_calls (fun _ _ => rfl) _ _) fun _ => .map (.via (o := o) (fun c => ?_) (SeedEngine.Proof.Honest.run_calls hP))) (by omega)
    rw [one_mul]
    exact .call _
  have ho : ∀ c r, (Top.taken (K := K) (P := P) (B := Wire W ⊕ Derive D) (RB := Two Wire.Ans (Derive.Ans D)) c r).isSome →
      Top.mark SeedEngine.Setting.Call.starts c := by
    rintro (c | c | _ | _) r h
    · cases h
    · cases c <;> first | rfl | exact absurd h (by simp [Top.taken, SeedEngine.Setting.Call.taken])
    all_goals cases h
  refine ⟨⟨⟨all _, all _, all _, all _, ?_⟩, all _⟩, ?_⟩
  · refine .bind ho (pre _) fun _ => .bind ho (.call_zero rfl _) fun _ => .bind ho (admit_calls (fun _ _ => rfl) _ _) fun _ => ?_
    refine Proof.Gated.few_map _ (Keyed.Proof.few_via (fun c => .inr ?_) SeedEngine.Proof.Honest.run_names)
    exact ⟨.inr (.run c), id, rfl, fun _ => rfl⟩
  · rw [freshRun, via_via]
    refine .bind_le (a := 1 * 0) (b := 0 + (0 + 0 * 0)) (.via (fun c => ?_) sending_calls) (fun _ => .bind (.call_zero rfl _) fun _ =>
      .bind (admit_calls (fun _ _ => rfl) _ _) fun _ => .map (.via (o := fun _ => false) (fun c => .call_zero rfl _) (.none _ 0))) le_rfl
    cases c <;> exact ⟨le_rfl, fun _ => trivial⟩

/-- **An honest batch passes in the real world, from fresh bytes on.** The premises are those of `Passing.wired_passes`, and two runs that draw
the same bytes add a term. -/
theorem fresh_passes (F : P.Dg → K.Fn) (hon : E.corrupt = ∅) (ok : E.Ok) (ok' : P.Ok) (hX : X.Shaped) (N : E.Matching)
    (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a) (Q : E.Program) (hQ : K.Alike X Q) (fit : T.fits τ)
    (inj : Set.InjOn run (P.holders τ)) {δ : ℝ} (pos : 0 ≤ δ) (node : p.prog.nodeChance ≤ .ofReal δ) :
    1 - Fintype.card P.Slot * W.κ.failure - δ - Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh ≤
      Setting.hedged D ((above T X F (freshRun D X τ run c₀ T i p)).via (reorder D)) := by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have hon' : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    exact notMem_empty l (hon ▸ (T.corrupt l).1 c)
  refine le_trans (sub_le_sub_right (le_wired pos fun z hash right => le_trans ?_ node) _) (le_hedged D _
    (Freshly.reorder_calls D (Gated.above_low T F X Sum.isRight ((fresh_counted D good.shape).2.of_le
      (by rintro (((_ | _) | _) | _) h <;> first | rfl | cases h))) (fun _ => rfl) (fun _ => rfl) fun _ => rfl))
  let H := Common.under (ev z hash) (layer (onBytes fun k => (z.keys k).1))
  let H' := fun c s => lawWith (Common.under H (keeps (Derive.law D))) (reorder D c) s
  have low (c : Wire W) (Tb u) : H' (.inl (.inl c)) (Tb, u) = (H (.inl c) u).map fun r => (r.1, Tb, r.2) :=
    (lawWith_one ..).trans (under_keeps_inl ..)
  have look (Tb u) (c : P.Look) : H' (.inr c) (Tb, u) = .pure (Passing.shown W u.2 c, Tb, u) :=
    (lawWith_one ..).trans ((under_keeps_inl ..).trans ((congrArg _ (look_still z hash _ u c)).trans (PMF.pure_map ..)))
  rw [unhedged, aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via, above, aside, mean_lawWith_map, mean_lawWith_serve,
    mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  refine (mean_lawWith_seq ..).trans_le ((congrArg (mean · _) (host_messages T F H' _ _ _ _ _)).trans_le ?_)
  refine (mean_map ..).trans_le (mean_le _ fun r hr => ?_)
  have e : lawWith H' (((sending τ run c₀).via fun c => .ask (.inl c) .ret).via fun c => .ask (.inl c) .ret)
      (fun _ => none, fun _ => none, blank P P.K) = (lawWith H ((sending τ run c₀).via fun c => .ask (.inl c) .ret)
        (fun _ => none, blank P P.K)).map fun r => (r.1, fun _ => none, r.2) := by
    rw [via_via, lawWith_via, lawWith_via]
    exact (lawWith_abs (fun u => (fun _ => none, u)) (fun c u => by
      rw [lawWith_one]; exact ((lawWith_one ..).trans (low c _ u)).symm) _ _).symm
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ hr)
  obtain ⟨y, st⟩ := sending_kept c₀ hash _ ok' hon' inj right r' hr'
  exact batch_above T F _ (look _ r'.2) hon ok hX N p good fits no Q hQ (n := P.hashName (naming τ y))
    (fun j => ⟨_, by simp only [Passing.shown, st _ (mem j)]; rfl, rfl, fit, rfl⟩) (stored_agree hash T F ok' fit st) i _
end Run

/-- The set-up meets the premise on families and serves the engine, terms fit for each list of KEM keys, and the bound holds for each
environment within the caps. The honest run of the plan lies within them, and if all holders are honest it passes but for `2⁻²⁴²`. -/
def Instance (X : E.Profile) (p : E.Plan) : Prop := ∀ n ≤ 2 ^ 64, ∀ h₁ h₂ h₃ F₀ F,
  let D := fresh e n h₁ h₂ h₃ F₀
  (bitSetup e n h₁ h₂ h₃).Ok ∧ ∃ (T : Serves E (bitKeying E) (bitSetup e n h₁ h₂ h₃)) (M : _), (∀ ek, ∃ τ, T.fits (τ, ek)) ∧
    Bounded e n h₁ h₂ h₃ F₀ X T F M ∧ ∃ (N : Counts) (m : ℕ), N.Capped X ∧ m ≤ 2 ^ 128 ∧ ∀ τ run c₀ i,
      Setting.Counted (freshRun D X τ run c₀ T i p) N m ∧ (freshRun D X τ run c₀ T i p).Calls hashes 0 ∧
      (E.corrupt = ∅ → T.fits τ → Set.InjOn run (Set.range e) →
        1 - 1 / 2 ^ 242 ≤ Setting.hedged D ((above T X F (freshRun D X τ run c₀ T i p)).via (reorder D)))

set_option exponentiation.threshold 600 in
theorem instance_of {X : E.Profile} (h : Close X) {A : Finset (Finset E.H)} (hA : Anchored A) (many : 2 * E.f + 1 ≤ Fintype.card E.H)
    (full : ∀ O ∈ A, O.Nonempty) (deep : parts E.deep ≤ 55) (width : X.width ≤ 2 ^ 32) {p : E.Plan} (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (node : p.prog.nodeChance ≤ .ofReal (1 / 2 ^ 243)) (calls : p.calls ≤ 2 ^ 64) :
    Instance e X p := fun n hn h₁ h₂ h₃ F₀ F => by
  have k : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have d : Fintype.card Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have few := (Fintype.card_le_of_embedding e).trans_eq (Fintype.card_fin _)
  obtain ⟨ok, T, same, fit, -⟩ := designs_serve (N := 29) e n Key h₁ h₂ h₃ (K := bitKeying E) hA (Fintype.equivFinOfCardEq k) h.1.one
    many full
  obtain ⟨M, b⟩ := bounded e n h₁ h₂ h₃ F₀ h hn T F
  obtain ⟨ok', -, -, M', hM, -⟩ := h
  have good := (hM.good _ _ (fits.parse p.salt fun _ _ => rfl)).1
  have cap : Counts.Capped ⟨p.calls + 1, p.calls + 1, p.calls + 1, p.calls + 1, 1⟩ X := by
    have c : p.calls + 1 ≤ 2 ^ 80 := (Nat.succ_le_succ calls).trans (by norm_num)
    refine ⟨?_, by norm_num, c, c.trans (by norm_num), width⟩
    exact (add_le_add c (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ few) deep) 2) c)).trans (by norm_num)
  refine ⟨ok, T, M, fit, b, _, p.calls + 1, cap, (Nat.succ_le_succ calls).trans (by norm_num), fun τ run c₀ i =>
    ⟨(fresh_counted _ good.shape).1, (fresh_counted _ good.shape).2, fun hon f inj => ?_⟩⟩
  have inj : Set.InjOn run ((bitSetup e n h₁ h₂ h₃).holders τ) := by rwa [T.all τ f, coe_map, coe_univ, Set.image_univ, same]
  have alike : (bitKeying E).Alike X p.prog := fun _ _ _ => rfl
  have w := fresh_passes (fresh e n h₁ h₂ h₃ F₀) (c₀ := c₀) (i := i) F hon ok' ok (Keyed.Proof.shaped_of_ok hM) _ good fits no p.prog
    alike f inj (by norm_num) node
  refine le_trans ?_ w
  have a : (n : ℝ) ≤ 2 ^ 64 := (Nat.cast_le.2 hn).trans_eq (by norm_num)
  have b : (n : ℝ) * n / 2 ^ 512 ≤ 2 ^ 64 * 2 ^ 64 / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul a a n.cast_nonneg (by norm_num)) (by norm_num)
  have c : (1 : ℝ) / 2 ^ 243 + 2 ^ 64 * 2 ^ 64 / 2 ^ 512 ≤ 1 / 2 ^ 242 := by norm_num
  have d' : (Fintype.card (fresh e n h₁ h₂ h₃ F₀).Fresh : ℝ) = 2 ^ 512 := (congrArg Nat.cast d).trans (by norm_num)
  rw [show (listed e n h₁ h₂ h₃ F₀).κ.failure = 0 from toy_failure, d',
    show Fintype.card (bitSetup e n h₁ h₂ h₃).Id = n from Fintype.card_fin n, mul_zero]
  linarith only [b, c]

omit [E.Chosen] in
theorem calls_le (p : E.Plan) (a : ∀ s, IsEmpty (E.Las s)) (b : Fintype.card E.H ≤ 32) (c : Fintype.card E.Place ≤ 2 ^ 14)
    (d : parts E.deep ≤ 55) (top : ∀ c, (p.prog.blocks c).length ≤ 6) (l : p.prog.span ≤ 2) : p.calls ≤ 2 ^ 64 := by
  have h : p.prog.height ≤ 6 := Finset.sup_le fun c _ => top c
  have last : p.prog.last ≤ 9 := by
    refine max_le ?_ (by omega)
    unfold SeedEngine.Setting.Program.closing
    unfold SeedEngine.Setting.Program.span at l
    split_ifs <;> omega
  have none : Fintype.card ((s : E.S) × E.Las s) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun x => (a x.1).false x.2⟩
  unfold SeedEngine.Setting.Plan.calls
  dsimp only
  rw [none]
  calc _ ≤ 2 + 0 + 32 * (4 + 2 ^ 14) + (9 + 1) * ((32 + 1) * (2 + 32 * 55)) := by gcongr
    _ ≤ _ := by norm_num

/-- **An instance with no covers:** a program with eleven kept products of residues, for each degree and corrupt set among at most 32
holders, who are the first parties. -/
theorem group_instance (Z : SeedEngine.Witness.Sizes) (h : Z.N ≤ 32) :
    Instance (Fin.castLEEmb h) (Passing.rules Z) (Passing.plan Z) := by
  obtain ⟨-, M, hM⟩ := SeedEngine.Witness.Group.group_ok Z
  have shape := (hM.good 0 _ rfl).1.shape
  have deep : parts 10 ≤ 55 := by decide
  exact instance_of _ (A := ∅) (SeedEngine.Witness.more_close Z).2.2.2.1.1 (fun _ => by simp) (Z.many.trans_eq (Fintype.card_fin _).symm)
    nofun deep (Z.few.trans (by norm_num)) (Passing.plan_fits Z) (Passing.not_refused Z) (Passing.node_le shape)
    (calls_le _ (fun _ => inferInstanceAs (IsEmpty Empty)) ((Fintype.card_fin _).trans_le h)
      ((Fintype.card_fin 11).trans_le (by norm_num)) deep (fun c => (shape.blocks c).1) one_le_two)

/-- **An instance with slots:** a packed program, with keys for covers from the anchors of the specification. -/
theorem slotted_instance (S : Slotted) (known) :
    Instance (Fin.castLEEmb (S.few.trans (Nat.le_succ 31))) S.wide.profile (S.wide.plan known) := by
  have two := S.two; have cap := S.cap; have many := S.many
  have deep : parts 0 ≤ 55 := by decide
  refine instance_of _ S.spare.2 S.anchored (le_of_le_of_eq (by show 2 * S.f + 1 ≤ S.N; omega) (Fintype.card_fin _).symm)
    (fun O h => card_pos.1 ?_) deep (show 256 ≤ 2 ^ 32 by norm_num) (S.wide.plan_fits known) ?_
    (S.wide.nodeChance_le.trans ?_) (calls_le _ (fun _ => inferInstanceAs (IsEmpty Empty))
      ((Fintype.card_fin _).trans_le (S.few.trans (Nat.le_succ 31))) (S.wide.card_place.trans (by norm_num)) deep
      (fun _ => Nat.le_succ 5) le_rfl)
  · have := (mem_anchors.1 h).1
    omega
  · rintro t a (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
    exacts [k trivial, S.wide.unlinked k]
  · rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two (by norm_num)) _

/-- **These sizes occur:** 25 holders with `f = 12`, and 10 holders with `f = 3` and four slots, each with any number of corrupt holders up
to `f`. -/
theorem sizes_occur : (∀ c ≤ 12, ∃ Z : SeedEngine.Witness.Sizes, Z.N = 25 ∧ Z.f = 12 ∧ #Z.corrupt = c) ∧
    ∀ c ≤ 3, ∃ S : Slotted, S.N = 10 ∧ S.f = 3 ∧ S.κ = 4 ∧ #S.corrupt = c := by
  refine ⟨fun c h => ?_, fun c h => ?_⟩
  · obtain ⟨C, a, b⟩ := exists_subset_card_eq (s := Iio (12 : Fin 25)) (h.trans_eq (by simp))
    exact ⟨⟨25, 12, by norm_num, le_rfl, by norm_num, C, ⟨Iio 12, by simp⟩, a⟩, rfl, rfl, b⟩
  · obtain ⟨C, a, b⟩ := exists_subset_card_eq (s := Iio (3 : Fin 10)) (h.trans_eq (by simp))
    exact ⟨⟨10, 3, 4, by norm_num, le_rfl, by norm_num, by norm_num, C, ⟨Iio 3, by simp⟩, a⟩, rfl, rfl, rfl, b⟩

end SeedEngine.Setup.Witness.Served
