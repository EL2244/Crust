import MoulinUnaided.Proof.Controls.ForgedTwice
import Common.Tools.ChallengeLaw
/-! # The broken schemes lose, the scheme does not, and the events are not rare -/
noncomputable section
namespace MoulinUnaided.Controls.Forged
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open IdealSigner (Oracle)
open Rates (Inner kept_of test_chance filter_chance slack)
open scoped ENNReal

variable {keeps : Bool} {e : Fetched → Fetched} {g : Table} {s : Pair} {msg : Bytes}
abbrev pairs (s : Pair) : PMF (Keying × Batch) := (law₀ s).bind fun x => (Batch.law .small).map (x, ·)
theorem mean_pairs (φ : Keying × Batch → ℝ≥0∞) : mean (pairs s) φ = mean (law₀ s) fun x => mean (Batch.law .small) fun β => φ (x, β) := by
  simp only [pairs, mean_bind, mean_map]
theorem leaves : Leaves (edit true true) := fun _ => ⟨rfl, rfl, rfl⟩
theorem stored {x} (hs : s ∈ Stock.key.support) (hx : x ∈ (law₀ s).support) (K : Kept (testBits s) (maskedImage (A0 g x) s x.κ)) (h : Short x) :
    Stores true true g s x := stores (msg := []) (x' := x) (b := default) hs hx ⟨K, h⟩
theorem weak {z B k x m} (R : Before s 0 z) (H : Holder m 0 0 k x 0) :
    Mixes (Run0 (edit true true) g 0 (m.step 0 2 (.inl (cmd₂ 0 0))) (z.1.name caps bad 2 (bat 0 0 k) named0, z.2) B) (Batch.law .small) fun β r =>
      ∃ z', True ∧ r = (((none, []), bm true true 0 0 k β m []), z', (B.act bad 0 (.send (Place.at ⟨2, bat 0 0 k, none, []⟩)
        (Field.load.of (x.M + 0 + 0 - β.M) + Field.dw.of (dwOf g k β)))).2) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := R.key
  exact (start₂ B good0 two_pos R H).mono fun _ _ _ ⟨z, _, h⟩ => ⟨z, trivial, h⟩
theorem load_of (a : Auth) (d) : (Field.load.of a + Field.dw.of d) .load = a := by
  rw [Pi.add_apply, Field.of_self, show Field.dw.of d .load = 0 from Pi.single_eq_of_ne (by decide) _, add_zero]
theorem dw_of (a : Auth) (d) : (Field.load.of a + Field.dw.of d) .dw = d := by
  rw [Pi.add_apply, Field.of_self, show Field.load.of a .dw = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]

/-! ## Two requests -/
def Exposed (g : Table) (s : Pair) (x : Keying) : Prop := Kept (testBits s) (maskedImage (A0 g x) s x.κ) ∧ Short x ∧
  ∃ a ∈ pickAt g (key g s x) [] (unpack 0), ∃ b ∈ pickAt g (key g s x) [0] (unpack 0), a.c ≠ b.c
theorem pick_sum {k msg w p} (h : pickAt g k msg w = some p) : ∑ j, |p.c j| ≤ 49 := by
  obtain ⟨j, -, -, hc⟩ := pick_spec (g := g) (A := g (.expandA k.1)) (p := p) (by
    rw [← h]; simp only [pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]; rfl)
  rw [hc]; exact sampleInBall_sum _
attribute [local irreducible] pickAt in
theorem mix_twice (hs : s ∈ Stock.key.support) (h₀ : msg ≠ []) (h₁ : msg ≠ [0]) :
    Mix g (pairs s) (twice msg) (start (keeps := keeps) (e := edit true true) s) fun ω o c =>
      (keeps = true → o = none) ∧ (keeps = false → Exposed g s ω.1 → wins g o c = 1) := by
  refine Mix.bind ((mix_keygen leaves (at_start s)).mono fun x hx o c ⟨e, m, B, z, F, R, I, A⟩ => ⟨_, e, ?_⟩)
  by_cases ok : Stores true true g s x
  swap
  · rw [if_neg ok] at A
    exact Must.mix ((must_unheld A.2 (F.mono (by decide)) A.1).stop fun _ _ _ _ => ⟨fun _ => rfl, fun _ E => absurd (stored hs hx E.1 E.2.1) ok⟩)
  rw [if_pos ok] at A
  obtain ⟨H, A⟩ := A
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  refine Mix.must ((mix_opening A (F.mono (by decide)) (weak R H)).mono ?_)
  rintro β - _ c ⟨rfl, B, z, F, A⟩
  have e₁ : x.M + 0 + 0 - β.M = loadOf x.M 0 β := by simp [loadOf, lie_zero]
  simp only [Option.elim_some, load_of, dw_of, e₁]
  refine (yields_vow A (owns₂ good0 _ _) F rfl rfl (b₁ ..) (b₂ _)).bind ?_
  rintro _ ⟨B, l, p, F, A⟩
  have lc : loadCheck true x.M 0 β = 0 := hM ▸ loadCheck_true β
  refine (yields_go (o := none) (l := []) (m' := { lm true true g 0 0 (key g s x) x.M 0 β m with spent := m.spent }) (z' := z) (B' := seen B _) A .inr
    ((seen_of ⟨l, p.2 lc⟩).2 ▸ b₃ z B (seen_of ⟨l, p.2 lc⟩).1)).bind fun c A => ?_
  generalize hm : ({ lm true true g 0 0 (key g s x) x.M 0 β m with spent := m.spent } : Machine) = m₂ at A
  have R₂ : Ready (key g s x) (loadOf x.M 0 β) (dwOf g (key g s x) β) m₂ :=
    hm ▸ ⟨loaded_2 (cov := true) (chk := true) (m := m), (congrArg (·.pub 0) (got_2 (cov := true) (chk := true) (m := m) (β := β)) :)⟩
  have free (msg') : (seen B (Place.at ⟨2, bat 0 0 (key g s x), none, [yL g (key g s x) x.M 0 β]⟩)).sent
      (last (key g s x) (loadOf x.M 0 β) (dwOf g (key g s x) β) msg').at 0 = none := (F (last _ _ _ msg').at (by simp [rankOf, Place.at]) 0).1
  have sq (c) : reply₄ m₂ c = embed (((m₂.got 2 false).lifted true .small 0).1 + scale c (modq x.wide.1 + modq (dqOf 0 (conv x).1) + modq (dqOf 0 (conv x).1))) +
      ((m₂.got 2 false).batch.2.2 0).1.cover 0 := by
    have a : (2 : Fq) • m₂.sq 0 = modq x.wide.1 + modq (dqOf 0 (conv x).1) + modq (dqOf 0 (conv x).1) := by
      rw [← hm]; exact (H.m1 (cov := true) (chk := true) (β := β) two_pos).sq
    have b : (m₂.got 2 false).pads.2 = 0 := hm ▸ (congrArg (·.pads.2) (got_2 (cov := true) (chk := true) (m := m) (β := β)) :)
    simp only [reply₄, a, b, add_zero]
  intro r hr
  rw [law_bind] at hr
  obtain ⟨⟨o, c₃⟩, h₃, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e₃, A₃⟩ := must_answer (n := 3) (msg := []) A R₂ (by simp [begun]) (free _) (fun _ => by rw [← hm]; simp [I.spent]) _ h₃
  cases o with
  | none =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨fun _ => rfl, fun _ ⟨_, _, a, ha, _⟩ => by rw [ha] at e₃; cases e₃⟩
  | some o =>
    obtain ⟨B₃, sp, hsp, A₃, F₃⟩ := A₃ nofun
    have free' := (F₃ [0] nofun).trans (free _)
    cases keeps with
    | true =>
      refine ⟨fun _ => ?_, nofun⟩
      exact (yields_refused (n := 4) A₃ (by simp [begun]) free' hsp (by
        rw [← hm]; simp [Machine.set, lm, m1, fetched, I.runs])).stop (P := fun o _ => o = none) (fun _ _ => rfl) r hr
    | false =>
      refine ⟨nofun, fun _ ⟨K, sh, a, ha, b, hb, ab⟩ => ?_⟩
      rw [ha] at e₃; cases e₃
      refine Yields.bind (P := fun o c => wins g o c = 1) (a := (b.c, reply₄ m₂ b.c)) (Must.mono (must_answer (n := 4) (msg := [0]) A₃ ⟨R₂.1, R₂.2⟩
        (by simp [begun]) free' nofun) fun o c h => ⟨by rw [h.1, hb]; rfl, h.2 (by rw [h.1, hb]; nofun)⟩) ?_ r hr
      rintro c₄ ⟨B₄, sp', -, A₄, -⟩
      have ks : modq x.wide.1 + modq (dqOf 0 (conv x).1) + modq (dqOf 0 (conv x).1) = modq s.1 + modq (dqOf 0 (conv x).1) := by
        rw [dq_eq (Stock.key_short hs).1 (by rw [hM]; exact add_zero _) sh, modq_sub]; abel
      simp only [sq, ks, solves ab (pick_sum ha) (pick_sum hb) (Stock.key_short hs).1]
      refine Must.mono (yields_finish _ _) ?_
      rintro o c' ⟨ho, hc⟩
      rw [ho, show c' = c₄ from hc, if_pos (Stock.key_short hs).1]
      refine A₄.wins hs K (by simp [begun]) (by simp) (by simp [begun]) fun j n r h => ?_
      simp only [begun, List.mem_cons, Prod.mk.injEq, Command.sign.injEq, reduceCtorEq, and_false, List.not_mem_nil, or_false] at h
      rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩; exacts [h₁.symm, h₀.symm]
attribute [local irreducible] Core.pickOn in
theorem exposed_eq : fixed g exposed True = mean Stock.key fun s => mean (law₀ s) fun x => ind (Exposed g s x) := by
  rw [← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => (mean_bind ..).trans (mean_congr _ fun x _ => ?_))
  refine Eq.trans (congrArg (mean · ind) (Hop.fixed_eval g (p := call (Oracle.expandA x.sd.rho) >>= _) ?nd)) ?_
  case nd => exact Hop.noDraw_bind (fun _ => trivial) fun A => Hop.noDraw_bind (noDraw_pickOn ..) fun _ =>
    Hop.noDraw_bind (noDraw_pickOn ..) fun _ => Hop.noDraw_pure _
  rw [Hop.eval_bind, Hop.eval_call, Hop.eval_bind, Hop.eval_bind, Hop.eval_pure]
  exact mean_pure ..
theorem forged_eq (p) : forged keeps (edited caps e) p = (Env.random Oracle.law).Pr (played keeps p) := by unfold forged played Model.adv; rfl
theorem Mix.lower {Ω} {μ : PMF Ω} {p} {c : Cfg keeps e} {E : Ω → Prop} (h : Mix g μ p c fun ω o c => E ω → wins g o c = 1) :
    mean μ (fun ω => ind (E ω)) ≤ mean (law g p c) fun r => wins g r.1 r.2 := Mixes.le_mean (Mixes.mono h fun _ _ _ => le_of_ind)
theorem Mix.upper {Ω} {μ : PMF Ω} {p} {c : Cfg keeps e} {E : Ω → Prop} (h : Mix g μ p c fun ω o _ => ¬ E ω → o = none) :
    (mean (law g p c) fun r => wins g r.1 r.2) ≤ mean μ fun ω => ind (E ω) := Mixes.mean_le (Mixes.mono h fun ω _ r h => by
  by_cases x : E ω
  · exact (PMF.coe_le_one ..).trans (ind_pos x).ge
  · rw [show r.1 = none from h x]; exact wins_none.trans_le zero_le)
theorem spentNeeded : SpentNeeded := fun msg h₀ h₁ => by
  rw [ideal_eq, forged_eq, forged_eq]
  refine ⟨(random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul]), le_antisymm ((random_le_const (ε := 0) (by simp) fun g => ?_).trans_eq rfl)
    ENNReal.toReal_nonneg⟩
  · rw [Nat.cast_one, one_mul, exposed_eq, game_eq]
    refine mean_mono _ fun s hs => le_trans ?_ (Mix.lower (E := fun ω : Keying × Batch => Exposed g s ω.1)
      ((mix_twice hs h₀ h₁).mono fun _ _ _ _ h => h.2 rfl))
    simp only [mean_pairs, mean_const, le_refl]
  · rw [game_eq]
    exact mean_le _ fun s hs => (Mix.upper (E := fun _ : Keying × Batch => False) ((mix_twice hs h₀ h₁).mono fun _ _ _ _ h _ => h.1 rfl)).trans_eq
      (by simp only [ind_false, mean_const])

/-! ## Known masks -/
theorem mix_reading (he : Leaves e) (hs : s ∈ Stock.key.support) (v : Keying → Batch → Val) (m' : Keying → Machine → Batch → Machine)
    (h : ∀ x m z B, Before s 0 z → Holder m 0 0 (key g s x) x 0 → Mixes (Run0 e g 0 (m.step 0 2 (.inl (cmd₂ 0 0)))
      (z.1.name caps bad 2 (bat 0 0 (key g s x)) named0, z.2) B) (Batch.law .small) fun β r => ∃ z', True ∧
        r = (((none, []), m' x m β), z', (B.act bad 0 (.send (Place.at ⟨2, bat 0 0 (key g s x), none, []⟩) (v x β))).2)) :
    Mix g (pairs s) (reading msg) (start (keeps := true) (e := e) s) fun ω o c => (¬ size (v ω.1 ω.2 .load).1.pair.1 ≤ 4 → o = none) ∧
      (Kept (testBits s) (maskedImage (A0 g ω.1) s ω.1.κ) ∧ Short ω.1 → (v ω.1 ω.2 .load).1.pair = s → wins g o c = 1) := by
  refine Mix.bind ((mix_keygen he (at_start s)).mono fun x hx o c ⟨e, m, B, z, F, R, I, A⟩ => ⟨_, e, ?_⟩)
  by_cases ok : Stores true true g s x
  swap
  · rw [if_neg ok] at A
    exact Must.mix ((must_unheld A.2 (F.mono (by decide)) A.1).stop fun _ _ _ _ => ⟨fun _ => rfl, fun E => absurd (stored hs hx E.1 E.2) ok⟩)
  rw [if_pos ok] at A
  refine Mix.must ((mix_opening A.2 (F.mono (by decide)) (h x m z B R A.1)).mono ?_)
  rintro β - _ c ⟨rfl, B, z, F, A⟩
  simp only [Option.elim_some]
  refine Must.mono (yields_finish _ _) ?_
  rintro o c' ⟨ho, hc⟩
  refine ⟨fun h => ho.trans (if_neg h), fun K h => ?_⟩
  rw [ho, show c' = c from hc, h, if_pos (Stock.key_short hs).1]
  exact A.wins hs K.1 (by simp) (by simp) (by simp) (by simp)
theorem start_known {z B k x m} (R : Before s 0 z) (H : Holder m 0 0 k x 0) :
    Mixes (Run0 knownMask g 0 (m.step 0 2 (.inl (cmd₂ 0 0))) (z.1.name caps bad 2 (bat 0 0 k) named0, z.2) B) (Batch.law .small) fun β r =>
      ∃ z', True ∧ r = (((none, []), (fetched m 2 false (knownMask (raw β))).set 2 (Run.batch 2 (bat 0 0 k) 0 ⟨k, com 0⟩ [])), z',
        (B.act bad 0 (.send (Place.at ⟨2, bat 0 0 k, none, []⟩) ((knownMask (raw β)).batch.first (x.M + 0 + 0)
          fun a => packed (g (.expandA k.1)) ((knownMask (raw β)).lifted true .small a)))).2) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := R.key
  have nm : b.name caps bad 2 (bat 0 0 k) named0 = _ := R.name good0 two_pos
  obtain ⟨n, e, e'⟩ := H.stored
  have d (β : Batch) (u) : deliver bad (bat 0 0 k) named0 ⟨0, β.total ρ₀, 0, fun a => (β.tries a).e⟩ u 0 = raw β := by
    rw [deliver_lead good0 rfl]; simp only [deliver, Task.receivers, Option.elim]; split_ifs <;> rfl
  simp only [Machine.step, Machine.start, e, Option.elim]
  refine mixes_fetch (Q := fun _ _ => True) ?_ (nm ▸ R.drawn 2 two_pos) rfl (fun _ _ _ => trivial) fun β _ u z => ?_
  · rw [nm]; simpa [Prep.may, Task.S, good0.hon] using R.fetched 0 2 false two_pos
  · rw [d]
    have H' : Holder (fetched m 2 false (knownMask (raw β))) 0 0 k x 0 := ⟨n, e, by simpa [fetched_got] using e'⟩
    refine (run_ora ..).trans (run_send _ ?_ _)
    simp only [fetched_got, and_self, if_true, first_i, show (bat 0 0 k).size = .small from rfl]
    rw [show (bat 0 0 k).weight Fp 0 = 2 from lagrange_two Fp, H'.sh]
theorem short_rare (K : Auth) : mean (Batch.law .small) (fun β => ind (size (K - β.M).1.pair.1 ≤ 4)) ≤ 1 / 2 ^ 1000 := by
  simp only [Batch.law, mean_bind', mean_pure']
  let ext (u : Vec 5 Fp) : KeyVec := fun j => group (m := 2944) (fun i => if h : i.val < 1280 then u ⟨i, h⟩ else 0) j
  have s1 (u) : (ext u).s1 = u := funext fun k => by
    rw [KeyVec.s1, KeyVec.values, ungroup_group (by norm_num)]; exact dif_pos k.2
  refine mean_le _ fun β _ => (mean_unif_shift (fun u : Vec 5 Fp => (((ext u, 0, 0) : Auth), (0 : Fin 982 → F),
    (0 : Slot → (Fin 768 → Fp) × Keys AttemptRow))) _).trans_le (mean_le _ fun w _ => ?_)
  let a := (K - w.1).1.s1
  refine le_trans (mean_mono _ fun u _ => ind_mono (p' := ∀ k, u k ∈ (Icc (-4 : ℤ) 4).image fun j : ℤ => a k - (j : Fp)) fun h k => ?_)
    (mean_box (fun k => (Icc (-4 : ℤ) 4).image fun j : ℤ => a k - (j : Fp)) (a := 9) (fun k => card_image_le.trans (by simp))
      (by rw [ZMod.card]; decide) (by decide))
  have e : a = (K - (w.1 + (ext u, 0, 0))).1.s1 + u := by
    conv_rhs => rw [← s1 u]
    rw [← KeyVec.s1_add, s1]; exact congrArg KeyVec.s1 (by simp only [Prod.fst_sub, Prod.fst_add]; abel)
  exact mem_image.2 ⟨_, mem_Icc.2 (abs_le.1 (size_le_iff_abs.1 h k)), by rw [e]; simp [KeyVec.pair]⟩
theorem maskNeeded : MaskNeeded := fun msg => by
  rw [ideal_eq, forged_eq, forged_eq]
  refine ⟨(random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul]), (random_le_const (ε := 1 / 2 ^ 1000) (by simp) fun g => ?_).trans_eq (by simp)⟩
  · rw [Nat.cast_one, one_mul, trial_eq, game_eq]
    refine mean_mono _ fun s hs => le_trans ?_ (Mix.lower (E := fun ω : Keying × Batch => Kept (testBits s) (maskedImage (A0 g ω.1) s ω.1.κ) ∧ Short ω.1)
      ((mix_reading (e := knownMask) (fun _ => ⟨rfl, rfl, rfl⟩) hs (fun x β => (knownMask (raw β)).batch.first (x.M + 0 + 0)
          fun a => packed (g (.expandA (key g s x).1)) ((knownMask (raw β)).lifted true .small a)) (fun x m β => (fetched m 2 false (knownMask (raw β))).set 2
          (Run.batch 2 (bat 0 0 (key g s x)) 0 ⟨key g s x, com 0⟩ [])) fun _ _ _ _ => start_known).mono fun ω hω _ _ h K => h.2 K ?_))
    · simp only [mean_pairs, mean_const, Trial.Keeps, tr, le_refl]
    · obtain ⟨x, hx, hω⟩ := (PMF.mem_support_bind_iff ..).1 hω
      obtain ⟨β, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hω
      obtain ⟨χ, hM⟩ := mem_law₀ hx
      rw [BatchShare.first, load_of, hM]
      exact (congrArg KeyVec.pair (by simp [knownMask, authOf])).trans (pair_keyVec (Stock.key_short hs))
  · rw [game_eq]
    refine mean_le _ fun s hs => (Mix.upper (E := fun ω : Keying × Batch => size (ω.1.M + 0 + 0 - ω.2.M).1.pair.1 ≤ 4)
      ((mix_reading leaves hs (fun x β => Field.load.of (x.M + 0 + 0 - β.M) + Field.dw.of (dwOf g (key g s x) β))
        (fun x m β => bm true true 0 0 (key g s x) β m []) fun _ _ _ _ => weak).mono fun ω _ _ _ h x => h.1 (by rwa [load_of]))).trans ?_
    rw [mean_pairs]; exact mean_le _ fun x _ => short_rare (x.M + 0 + 0)

/-! ## Two different challenges -/
/-- The challenges for the best offset on both messages pass the filter and differ. -/
def two (rho : Rho) (enc pt : Mat → Bytes) (ok : Prop) : Prog Oracle Oracle.Answer Prop := do
  let A ← call (Oracle.expandA rho)
  let tr := take 64 (← call (Oracle.hash (enc A)))
  let mu := take 64 (← call (Oracle.hash (tr ++ [])))
  let o ← call (Oracle.hash (take 48 (← call (Oracle.hash (mu ++ pt A)))))
  let mu' := take 64 (← call (Oracle.hash (tr ++ [0])))
  let o' ← call (Oracle.hash (take 48 (← call (Oracle.hash (mu' ++ pt A)))))
  pure (ok ∧ Moulin.Filter (sampleInBall o) ∧ Moulin.Filter (sampleInBall o') ∧ sampleInBall o' ≠ sampleInBall o)
def both (s : Pair) (x : Keying) := two x.sd.rho (fun A => let k := keyOf x.sd (maskedImage A s x.κ); PK.encode ⟨k.1, A, k.2⟩)
  fun A => w1Encode (bucket (offsetBy A (unpack 0) (ranked A (unpack 0) 0)))
abbrev Tb := (z : Oracle) → Option z.Answer
def Un (T : Tb) (S : Bytes → Prop) : Prop := ∀ y, S y → T (.hash y) = none
section
variable {z : Oracle} {k : z.Answer → Prog Oracle Oracle.Answer Prop} {T : Tb} {S S' : Bytes → Prop} {n m : ℕ}
theorem Un.put (h : Un T S) (i : ∀ y, S' y → S y ∧ .hash y ≠ z) (v) : Un (update T z (some v)) S' := fun y hy =>
  (update_of_ne (i y hy).2 ..).trans (h y (i y hy).1)
theorem lazy_any (hT : Un T S) (i : ∀ y, S' y → S y ∧ .hash y ≠ z) (h : ∀ v T', Un T' S' → 1 ≤ n * mean (lazy Oracle.law (k v) T') ind) :
    1 ≤ n * mean (lazy Oracle.law (.ask z k) T) ind := by
  unfold lazy; split
  · exact h _ _ fun y hy => hT y (i y hy).1
  · rw [mean_bind, ← mean_mul]; exact le_mean _ fun v _ => h v _ (hT.put i v)
end
theorem lazy_new {y : Bytes} {k : Out → Prog Oracle Oracle.Answer Prop} {T : Tb} {S : Bytes → Prop} {n m : ℕ} {E : Out → Prop} (hT : Un T S) (hy : S y)
    (hE : 1 ≤ n * mean (unif Out) fun v => ind (E v)) (h : ∀ v T', E v → Un T' (fun y' => S y' ∧ y' ≠ y) → 1 ≤ m * mean (lazy Oracle.law (k v) T') ind) :
    1 ≤ (n * m : ℕ) * mean (lazy Oracle.law (.ask (Oracle.hash y) k) T) ind := by
  unfold lazy
  rw [hT y hy, mean_bind]
  exact hE.trans (step (chain fun v _ => ind_le fun e => h v _ e (hT.put (S' := fun y' => S y' ∧ y' ≠ y) (fun y' p => ⟨p.1, fun e => p.2 (Oracle.hash.inj e)⟩) v)))
theorem other_bytes {m : ℕ} (h : 1 ≤ m) (h' : m ≤ 256) (y : Bytes) : 1 ≤ (2 : ℕ) * mean (unif Out) fun v => ind (take m v ≠ y) := by
  refine half_of (le_trans (mean_mono _ fun _ _ => ind_mono fun e => not_not.1 e) ((mean_take_set m h' {y} 1 (by simp)).trans ?_))
  rw [Nat.cast_one]; exact ENNReal.div_le_div_left ((pow_one 2).ge.trans (pow_le_pow_right₀ one_le_two (by omega))) _
theorem other_challenge (c) : 1 ≤ (19 : ℕ) * mean (unif Out) fun o => ind (Moulin.Filter (sampleInBall o) ∧ sampleInBall o ≠ c) := by
  refine slack (n := 18) (by decide) filter_chance ((mean_ind_mono _ (E' := fun o => (Moulin.Filter (sampleInBall o) ∧ sampleInBall o ≠ c) ∨ sampleInBall o = c)
    fun o _ h => (Classical.em _).symm.imp_left (And.intro h.2)).trans ((mean_ind_or_le ..).trans (add_le_add le_rfl ?_)))
  rw [← ballLaw_apply]
  refine (ballLaw_le c).trans (le_trans ?_ (Rates.small_pow (n := 10) le_rfl))
  have (n : ℕ) (h : 11 ≤ n) : (1 : ℝ≥0∞) / 2 ^ n ≤ 1 / 2 ^ 11 := ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two h) _
  refine (add_le_add (this _ (by decide)) (this _ (by decide))).trans_eq ?_
  rw [← two_mul, pow_succ', ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
attribute [local irreducible] sampleInBall take Moulin.Filter in
theorem two_chance {rho enc pt} (he : ∀ A, (enc A).length = 1952) (hp : ∀ A, (pt A).length = 768) (ok) :
    ind ok ≤ (18 * (2 * (2 * (19 * 1))) : ℕ) * mean (lazy Oracle.law (two rho enc pt ok) fun _ => none) ind := by
  let S (y : Bytes) := y.length = 48 ∨ y.length = 65 ∨ y.length = 832
  have ne {y y' : Bytes} (h' : ¬ S y') (h : S y) : S y ∧ Oracle.hash y ≠ .hash y' := ⟨h, fun e => h' (Oracle.hash.inj e ▸ h)⟩
  refine ind_le fun k => lazy_any (S := S) (S' := S) (fun _ _ => rfl) (fun _ h => ⟨h, nofun⟩) fun A T hT =>
    lazy_any hT (fun _ => ne (by simp [S, he])) fun tr T hT => lazy_any hT (fun _ => ne (by simp [S, length_take64])) fun mu T hT =>
    lazy_any (S' := fun y => S y ∧ y ≠ take 64 mu ++ pt A) hT (fun _ h => ⟨h.1, fun e => h.2 (Oracle.hash.inj e)⟩) fun h T hT =>
    lazy_new hT ⟨.inl (length_take48 _), fun e => ?_⟩ filter_chance fun o T ho hT =>
    lazy_new hT ⟨⟨.inr (.inl (by simp [length_take64])), fun e => ?_⟩, fun e => ?_⟩ (other_bytes (m := 64) (by decide) (by decide) (take 64 mu)) fun mu' T hmu hT =>
    lazy_new hT ⟨⟨⟨.inr (.inr (by simp [hp, length_take64])), fun e => hmu (List.append_cancel_right e)⟩, fun e => ?_⟩, fun e => ?_⟩
      (other_bytes (m := 48) (by decide) (by decide) (take 48 h)) fun h' T hh hT =>
    lazy_new hT ⟨⟨⟨⟨.inl (length_take48 _), fun e => ?_⟩, hh⟩, fun e => ?_⟩, fun e => ?_⟩ (other_challenge (sampleInBall o)) fun o' T ho' _ => ?_
  any_goals (have := congrArg List.length e; simp [hp, length_take48, length_take64] at this)
  rw [Nat.cast_one, one_mul]
  exact ((mean_pure ..).trans (ind_pos ⟨k, ho.2, ho'⟩)).ge
attribute [local irreducible] ranked hashPoint sampleInBall take Moulin.Filter in
theorem pick_best {k : Key} {msg w} (h : Moulin.Filter (sampleInBall (g (.hash (take 48 (g (.hash (hashPoint (g (.expandA k.1))
      (take 64 (g (.hash (take 64 (g (.hash (PK.encode ⟨k.1, g (.expandA k.1), k.2⟩))) ++ msg)))) w 0)))))))) :
    ∃ p ∈ pickAt g k msg w, p.c = sampleInBall (g (.hash (take 48 (g (.hash (hashPoint (g (.expandA k.1))
      (take 64 (g (.hash (take 64 (g (.hash (PK.encode ⟨k.1, g (.expandA k.1), k.2⟩))) ++ msg)))) w 0)))))) := by
  simp only [pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]
  rw [pick, Hop.eval_bind, Hop.eval_bind, Hop.eval_pure, Hop.eval_each, Hop.eval_each, firstPassing, List.finRange_succ, List.find?_cons_of_pos]
  · exact ⟨_, rfl, rfl⟩
  · exact decide_eq_true h
def bothRun : Prog Oracle Oracle.Answer Prop := do
  let s ← sample Stock.key; let x ← sample (law₀ s); both s x (KeyTest s ∧ Inner x.κ ∧ Short x)
attribute [local irreducible] pickAt in
theorem often : Often := by
  constructor
  · have a : 1 ≤ (7 * (2048 * 2 * (18 * (2 * (2 * (19 * 1))))) : ℕ) * (Env.random Oracle.law).Pr bothRun := by
      have : (1 : ℝ≥0∞) ≤ (7 * (2048 * 2 * (18 * (2 * (2 * (19 * 1))))) : ℕ) * lazy Oracle.law bothRun (fun _ => none) True := by
        rw [← mean_ind_true]
        refine le_trans (test_chance.trans (step (chain fun s _ => ind_le fun t => (keying_chance (authOf s <$> unif F)).2.trans
          (step (le_trans (chain fun x _ => ?_) (mul_le_mul_right (mean_bind ..).ge _)))))) (mul_le_mul_right (mean_bind ..).ge _)
        exact (ind_mono fun k => And.intro t k).trans (two_chance (fun _ => PK.length_encode _) (fun _ => length_w1Encode _) _)
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)) this
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Env.law_random] at this
    have b := random_le (p := bothRun) (q := exposed) 1 fun g => by
      rw [Nat.cast_one, one_mul, exposed_eq, ← mean_ind_true]
      refine (mean_bind ..).trans_le (mean_mono _ fun s hs => (mean_bind ..).trans_le (mean_mono _ fun x _ => ?_))
      have n : NoDraw (both s x (KeyTest s ∧ Inner x.κ ∧ Short x)) := fun _ _ _ _ _ _ _ _ => trivial
      refine (congrArg (mean · ind) (Hop.fixed_eval g n)).trans_le ((mean_pure ..).trans_le (ind_mono fun ⟨⟨t, k, sh⟩, f, f', ne⟩ => ?_))
      obtain ⟨p, hp, e⟩ := pick_best (k := key g s x) (msg := []) f
      obtain ⟨p', hp', e'⟩ := pick_best (k := key g s x) (msg := [0]) f'
      exact ⟨kept_of hs t k, sh, p, hp, p', hp', by rw [e, e']; exact ne.symm⟩
    rw [Nat.cast_one, one_mul] at b
    exact of_one_le (le_of_eq rfl) (a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))) (by decide) ENNReal.toReal_nonneg
  · refine often_moves.trans ((random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul]; rfl))
    rw [Nat.cast_one, one_mul, trial_eq, trial_eq]
    exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono And.left
end MoulinUnaided.Controls.Forged
