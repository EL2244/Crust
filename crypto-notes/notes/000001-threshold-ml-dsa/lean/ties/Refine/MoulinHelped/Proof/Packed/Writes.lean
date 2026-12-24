import Refine.MoulinHelped.Proof.Batch.Writes
import Refine.MoulinHelped.Proof.Packed.Claims
import Refine.MoulinHelped.Proof.Packed.Signs
import Refine.MoulinHelped.Proof.Packed.Take
open Refine.Moulin Moulin Moulin.Proof.Nonce MoulinHelped MoulinHelped.Packed
/-! # The relations that rounds 5 to 11 write beside the coins -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Eng (RelationsIs Writing Pending PsAre)
open Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {t : MoulinHelped.Task G} {v : Bool → ℕ → Fp} {seen : List OpenedRelation} {p : packed.Packed}

/-- Claims of at most sixteen products each. -/
def Light (l : List Pending) : Prop := ∀ x ∈ l, x.pairs.length ≤ 16
theorem Light.nil : Light [] := fun _ h => nomatch h
theorem Light.append {l l'} (h : Light l) (h' : Light l') : Light (l ++ l') := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)
theorem Light.map {α : Type} (l : List α) {f : α → Pending} (h : ∀ a, (f a).pairs.length ≤ 16) : Light (l.map f) := fun x hx => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact h a
theorem zero_held : FpOk field.Fp.ZERO ∧ fpOf field.Fp.ZERO = (0 : Affine) v := zero_fp
theorem range_snoc {α : Type} (f : ℕ → α) (n : ℕ) : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by simp [List.range_succ]

theorem sizes (h : LayoutIs p.l t) : 0 < attemptGroups t ∧ attemptGroups t ≤ 16 ∧ 0 < polysPerUnit t ∧ polysPerUnit t ≤ 256 ∧ polysPerVector t ≤ 2 ^ 17 ∧ t.attempts ≤ 32 ∧
    t.slots ≤ 63 ∧ Usize.max = 2 ^ 64 - 1 := by
  have z := (sized h.ok).units; have s := h.small; have k := h.facts.K32
  refine ⟨z.2.2.1, z.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, s.2.1, ?_, k, (sized h.ok).sizes.2.2.1, h.max⟩
  have := s.2.1; unfold polysPerVector; nlinarith
theorem block_spec (h : LayoutIs p.l t) (n e q : Usize) (he : e.val < n.val) (hn : n.val ≤ 32) (hq : q.val < polysPerVector t) :
    packed.Packed.in_block p n e q ⦃ r => r.val = inBlock t n.val e.val q.val ⦄ := by
  obtain ⟨-, -, c0, c1, b1, -, -, m⟩ := sizes h
  have pv := paley_val; have hc := h.c
  have lt := h.facts.inBlock_lt he hq
  have : n.val * polysPerVector t ≤ 32 * 2 ^ 17 := Nat.mul_le_mul hn b1
  unfold inBlock at lt ⊢
  unfold packed.Packed.in_block
  step as ⟨b, eb⟩
  rw [pv, hc] at eb
  step as ⟨i, ei⟩
  have : n.val * i.val ≤ 32 * 2 ^ 17 := Nat.mul_le_mul hn (by rw [ei]; exact (Nat.div_le_self ..).trans (by omega))
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
  have : b.val * i2.val ≤ 32 * 2 ^ 17 := by rw [e2, e1, ei, eb]; omega
  step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
  have : i4.val ≤ 2 ^ 17 := by rw [e4]; exact (Nat.mod_le ..).trans (by omega)
  step as ⟨r, er⟩
  rw [er, e3, e4, e2, e1, ei, eb]

/-- Round 11: the bits and the values of each candidate, with no mask. -/
theorem results_spec (h : LayoutIs p.l t) (hc : CoinsIs (fun x : Affine => x v) p.coins (attemptGroups t) (coinBit t) (coinsAt t 5).1 (coinsAt t 5).2 (2 * attemptGroups t))
    (hr : RelationsIs p.work.relations v seen [] false) (ro : Roomy seen) : packed.Packed.results p ⦃ p' => ∃ r c,
      p' = { p with work := { p.work with relations := r }, coins := c } ∧
      RelationsIs r v seen ((claimsAt t 11).map fun x => ⟨x.pairs, x.v, 0⟩) false ⦄ := by
  obtain ⟨t0, t1, -, -, -, -, -, m⟩ := sizes h
  have hg := h.groups; have E := evals_at v
  have long : ∀ l ∈ (coinsAt t 5).1, 0 < l.length := coins_long le_rfl
  let f (k : ℕ) : Pending := ⟨[], lessAt t (15 * (k / 2) + 13 + k % 2), 0⟩
  let g (k j : ℕ) : Pending := ⟨[], tiedOf (coinBit t) (lessAt t) (hotAt t) k j, 0⟩
  let upTo (k j : ℕ) : List Pending := ((List.range (2 * attemptGroups t)).map f ++ (List.range k).flatMap fun k => (List.range 121).map (g k)) ++ (List.range j).map (g k)
  have light (k j) : Light (upTo k j) := ((Light.map _ fun _ => Nat.zero_le _).append fun x hx => by
    obtain ⟨a, -, hx⟩ := List.mem_flatMap.1 hx; exact Light.map _ (fun _ => Nat.zero_le _) x hx).append (Light.map _ fun _ => Nat.zero_le _)
  have len (k j) : (upTo k j).length = 2 * attemptGroups t + 121 * k + j := by
    simp only [upTo, List.length_append, List.length_map, List.length_range]
    rw [length_flatMap_same (m := 121) fun _ _ => by simp]
  unfold packed.Packed.results packed.Packed.results_loop0 packed.Packed.results_loop1
  step as ⟨i, ei⟩
  refine spec_bind (span_loop _ (fun k w => ∃ r, w = { p.work with relations := r } ∧ RelationsIs r v seen ((List.range k).map f) false)
    (fun w => ∃ r, w = { p.work with relations := r } ∧ RelationsIs r v seen (upTo 0 0) false) _ _ _ (by simp) ⟨_, rfl, hr⟩
    (fun k it it' w _ hk e ⟨r, ew, I⟩ => ?_) fun it it' w e ⟨r, ew, I⟩ => ?_) fun w ⟨r, ew, I⟩ => ?_
  · unfold packed.Packed.results_loop0.body
    simp only [e, bind_tc_ok, ew]
    refine spec_bind (in_range_spec hc long (coins_count 5) k (by omega)) fun y hy => spec_bind (Eng.close_spec I hy zero_held
      (ro.room (Light.map _ fun _ => Nat.zero_le _) (by simp; omega) (by simp))) fun r' h' => (spec_ok _).2 ⟨_, rfl, r', rfl, range_snoc f _ ▸ h'⟩
  · unfold packed.Packed.results_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r, ew, by simpa [upTo, ei, hg] using I⟩
  step as ⟨i1, e1⟩
  refine spec_bind (span_loop _ (fun k w => ∃ r, w = { p.work with relations := r } ∧ RelationsIs r v seen (upTo k 0) false)
    (fun w => ∃ r, w = { p.work with relations := r } ∧ RelationsIs r v seen (upTo (2 * attemptGroups t) 0) false) _ _ _ (by simp) ⟨r, ew, I⟩
    (fun k it it' w _ hk e ⟨r, ew, I⟩ => ?_) fun it it' w e ⟨r, ew, I⟩ => ?_) fun w ⟨r, ew, I⟩ => ?_
  · unfold packed.Packed.results_loop1.body packed.Packed.results_loop1_loop0
    simp only [e, bind_tc_ok]
    refine spec_bind (tied_spec E hc long (coins_count 5) k (by omega)) fun y hy => ?_
    refine spec_bind (Pₘ := fun n : Usize => n.val = 121) (by unfold coins.TIED dist.CELLS; step*) fun n hn => ?_
    refine spec_bind (span_loop _ (fun j w => ∃ r, w = { p.work with relations := r } ∧ RelationsIs r v seen (upTo k j) false)
      (fun w => ∃ r, w = { p.work with relations := r } ∧ RelationsIs r v seen (upTo (k + 1) 0) false) _ _ _ (by simp) ⟨r, ew, I⟩
      (fun j it it' w _ hj e ⟨r, ew, I⟩ => ?_) fun it it' w e ⟨r, ew, I⟩ => ?_) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
    · unfold packed.Packed.results_loop1_loop0.body
      simp only [e, bind_tc_ok, Moulin.secret_deref, ew]
      refine spec_bind (fps_vec hy j (by omega)) fun z hz => spec_bind (Eng.close_spec I hz zero_held
        (ro.room (light _ _) (by rw [len]; omega) (by simp))) fun r' h' => (spec_ok _).2 ⟨_, rfl, r', rfl, ?_⟩
      show RelationsIs r' v seen (_ ++ (List.range (j.val + 1)).map _) false
      rw [range_snoc, ← List.append_assoc]; exact h'
    · unfold packed.Packed.results_loop1_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, r, ew, by simpa [upTo, hn, List.range_succ (n := k.val)] using I⟩
  · unfold packed.Packed.results_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r, ew, by rwa [e1, hg] at I⟩
  refine spec_bind (Pₘ := fun _ => True) ?_ fun c _ => (spec_ok _).2 ⟨r, c, by rw [ew], ?_⟩
  · simp [coins.Coins.Insts.CoreDefaultDefault.default, coins.Comparisons.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
  · rw [claims_last t0]
    simpa [upTo, endClaims, claimList, List.map_flatMap, Function.comp_def, f, g] using I

/-- Round 6: the mixed values, and the products that give the nonces. -/
theorem nonces_spec (h : LayoutIs p.l t) (r₃ : Broadcast G) (given : Slice U64) {n : ℕ} (hn : polysPerVector t ≤ n)
    (hg : Fps given.val n fun e => Packed.given t false 5 e v) (hp : Fps p.work.plain.val (count t false).1 (v false))
    (hm : p.mixed.val = []) (hs : Fps p.sums.val (3 * polysPerVector t) fun e => Packed.out t 4 e v)
    (hr : RelationsIs p.work.relations v seen [] false) (ro : Roomy seen) : packed.Packed.impl.nonces p given ⦃ p' => ∃ r s m,
      p' = { p with work := { p.work with relations := r }, sums := s, mixed := m } ∧
      Fps (show alloc.vec.Vec U64 from m).val (polysPerVector t) (fun e => mixed t e v) ∧ RelationsIs r v seen (leads t r₃ 6) false ⦄ := by
  obtain ⟨-, -, c0, c1, b1, k32, -, mx⟩ := sizes h
  have hb := h.b; have hc := h.c; have pv := paley_val; have E := evals_at v
  let sumTo (q x : ℕ) : Affine := ∑ e ∈ range x, (Pal (q / polysPerUnit t % 44) e : Fp) •
    mixed t (polysPerUnit t * (q / polysPerUnit t - q / polysPerUnit t % 44 + e) + q % polysPerUnit t)
  let f (q : ℕ) : Pending := ⟨[(Packed.out t 4 (inBlock t 3 2 q), sumTo q 44)], 0, 0⟩
  unfold packed.Packed.impl.nonces packed.Packed.impl.nonces_loop0 packed.Packed.impl.nonces_loop1
  refine spec_bind (span_loop _ (fun k (s : alloc.vec.Vec U64) => Fps s.val k fun e => mixed t e v)
    (fun z : coins.Work × alloc.vec.Vec U64 => z.1 = p.work ∧ Fps z.2.val (polysPerVector t) fun e => mixed t e v) _ _ _ (by simp) (hm ▸ Fps.nil _)
    (fun k it it' s _ hk e I => ?_) fun it it' s e I => ?_) fun ⟨w, m⟩ ⟨ew, hM⟩ => ?_
  · unfold packed.Packed.impl.nonces_loop0.body
    simp only [e, bind_tc_ok, Moulin.secret_deref]
    have lt := h.facts.mixAt_lt (show k.val < polysPerVector t by omega)
    refine spec_bind (h.mix_at_spec k (by omega)) fun a ea => spec_bind (fps_vec hp a (by rw [ea]; unfold count; simp; omega)) fun x hx =>
      spec_bind (fps_slice hg k (by omega)) fun y hy => spec_bind (Circ.add_spec _ _ _ _ hx hy) fun z hz =>
      spec_bind (secret_push _ s z (by rw [I.1]; omega)) fun s' es => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [es]; rw [ea] at hz; exact I.push hz
  · unfold packed.Packed.impl.nonces_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hb ▸ I⟩
  dsimp only at ew hM ⊢
  subst ew
  refine spec_bind (span_loop _ (fun k w => ∃ r, w = { p.work with relations := r } ∧ RelationsIs r v seen ((List.range k).map f) false)
    (fun w => ∃ r, w = { p.work with relations := r } ∧ RelationsIs r v seen ((List.range (polysPerVector t)).map f) false) _ _ _ (by simp) ⟨_, rfl, hr⟩
    (fun q it it' w _ hq e ⟨r, ew, I⟩ => ?_) fun it it' w e ⟨r, ew, I⟩ => ?_) fun w ⟨r, ew, I⟩ => ?_
  · have hq : q.val < polysPerVector t := by omega
    unfold packed.Packed.impl.nonces_loop1.body packed.Packed.impl.nonces_loop1_loop0
    simp only [e, bind_tc_ok, Moulin.secret_deref, ew]
    step as ⟨u, eu⟩
    rw [hc] at eu
    have hu : u.val < 11 * t.attempts := by rw [eu, Nat.div_lt_iff_lt_mul c0]; unfold polysPerVector at hq; nlinarith
    obtain ⟨K, hK⟩ := h.facts.Kdvd
    refine spec_bind (span_loop _ (fun x (s : U64) => Fp1 s (sumTo q.val x v)) (fun s : U64 => Fp1 s (sumTo q.val 44 v)) _ _ _ (by simp)
      zero_held (fun x it it' s _ hx e J => ?_) fun it it' s e J => ?_) fun s J => ?_
    · have hx : x.val < 44 := pv ▸ hx
      unfold packed.Packed.impl.nonces_loop1_loop0.body
      simp only [e, bind_tc_ok, Moulin.secret_deref]
      step as ⟨i1, e1⟩
      rw [pv] at e1
      step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
      have l3 : i3.val + 1 ≤ 11 * t.attempts := by omega
      have l4 : polysPerUnit t * (i3.val + 1) ≤ polysPerVector t := (Nat.mul_le_mul_left _ l3).trans_eq (by unfold polysPerVector; ring)
      have l5 : p.l.c.val * i3.val ≤ polysPerVector t := by rw [hc]; nlinarith
      step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
      rw [hc] at e4 e5
      have l6 : i5.val < polysPerUnit t := e5 ▸ Nat.mod_lt _ c0
      step as ⟨i6, e6⟩
      refine spec_bind (fps_vec hM i6 (by nlinarith)) fun y hy => spec_bind table_spec fun a ha => ?_
      step as ⟨i7, e7⟩
      rw [pv] at e7
      step as ⟨a1, ea1⟩; step as ⟨i8, e8⟩
      have sgn : i8.val = Pal (u.val % 44) x.val := by
        have := (ha i7.val (by omega)).2 x.val hx
        rw [e8, ea1, ← e7]; simpa [List.getElem?_eq_getElem (show i7.val < a.val.length by simp; omega), hx] using this
      have nx : sumTo q.val (x.val + 1) v = sumTo q.val x.val v + (Pal (u.val % 44) x.val : Fp) * mixed t i6.val v := by
        simp only [sumTo, sum_range_succ, ← eu]; rw [e6, e4, e5, e3, e2, e1]; rfl
      have ab := Mixer.pal_abs (u.val % 44) x.val
      split
      · rename_i one
        refine spec_bind (Circ.add_spec _ _ _ _ J hy) fun z hz => (spec_ok _).2 ⟨_, rfl, fp1_congr hz ?_⟩
        rw [nx, ← sgn, one]; simp
      · rename_i one
        have : Pal (u.val % 44) x.val = -1 := by
          have : i8.val ≠ 1 := fun e => one (IScalar.eq_of_val_eq e)
          rcases (abs_eq (by norm_num)).1 ab with a | a <;> omega
        refine spec_bind (Circ.sub_spec _ _ _ _ J hy) fun z hz => (spec_ok _).2 ⟨_, rfl, fp1_congr hz ?_⟩
        rw [nx, this]; simp [sub_eq_add_neg]
    · unfold packed.Packed.impl.nonces_loop1_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, pv ▸ J⟩
    have lt := h.facts.inBlock_lt (show 2 < 3 by omega) hq
    have light : Light ((List.range q.val).map f) := Light.map _ fun _ => by simp [f]
    refine spec_bind (block_spec (p := { p with work := { p.work with relations := r }, mixed := m }) h 3#usize 2#usize q (by simp) (by simp) hq) fun a ea =>
      spec_bind (fps_vec hs a (by rw [ea]; exact lt)) fun x hx => spec_bind (Eng.product_spec I hx J (by simp)
        (ro.room light (by simp; omega) (by simp))) fun r1 h1 => spec_bind (Eng.close_spec h1 zero_held zero_held
        (ro.room light (by simp; omega) (by simp))) fun r2 h2 => (spec_ok _).2 ⟨_, rfl, r2, rfl, ?_⟩
    rw [range_snoc]; rw [ea] at h2; exact h2
  · unfold packed.Packed.impl.nonces_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r, ew, hb ▸ I⟩
  simp only [packed.none, Moulin.secret_new, bind_tc_ok]
  refine (spec_ok _).2 ⟨r, _, m, by rw [ew], hM, ?_⟩
  simpa [leads, leading, Packed.ahead, Function.comp_def, f, sumTo] using I

/-- The kept points of the nonce of an attempt. -/
theorem nonce_spec (h : LayoutIs p.l t) (hk : p.kept.val ≠ []) {r₃ : Broadcast G}
    (hn : Fps p.nonces.val (t.slots * polysPerVector t) fun e => nonceSlot t r₃ (e % polysPerVector t) (e / polysPerVector t) v) (i : Usize) (hi : i.val < t.attempts) :
    packed.Packed.nonce p i ⦃ o => Fps (show alloc.vec.Vec U64 from o).val 2816 fun g => nonceCoeffs t r₃ i.val g v ⦄ := by
  obtain ⟨-, -, c0, c1, b1, k32, k63, mx⟩ := sizes h
  have hb := h.b; have cd := Key.coords; have ck := (sized h.ok).units.1
  unfold packed.Packed.nonce packed.Packed.nonce_loop
  simp only [packed.none, Moulin.secret_new, bind_tc_ok, holds_eq, decide_eq_true hk, if_true]
  refine span_loop _ (fun g (s : alloc.vec.Vec U64) => Fps s.val g fun g => nonceCoeffs t r₃ i.val g v) _ _ _ _ (by simp) (Fps.nil _)
    (fun g it it' s _ hg e I => ?_) fun it it' s e I => ?_
  · have hg : g.val < 2816 := cd ▸ hg
    unfold packed.Packed.nonce_loop.body
    simp only [e, bind_tc_ok, Moulin.secret_deref]
    refine spec_bind (h.coordinate_spec i g (by omega) (by omega)) fun a ea => ?_
    step as ⟨q, eq⟩; step as ⟨s', es⟩
    have e0 : q.val = polysPerUnit t * (11 * i.val + g.val / 256) + g.val % 256 % polysPerUnit t := by
      have := congrArg (·[0]?) ea; rw [eq]; simpa [nats] using this
    have e1 : s'.val = g.val % 256 / polysPerUnit t := by
      have := congrArg (·[1]?) ea; rw [es]; simpa [nats] using this
    have lq : q.val < polysPerVector t := by
      have := Nat.mod_lt (g.val % 256) c0
      have : polysPerUnit t * (11 * i.val + g.val / 256 + 1) ≤ polysPerUnit t * (11 * t.attempts) := Nat.mul_le_mul_left _ (by omega)
      unfold polysPerVector; nlinarith
    have ls : s'.val < t.slots := by rw [e1, Nat.div_lt_iff_lt_mul c0]; nlinarith [Nat.mod_lt g.val (show 0 < 256 by omega)]
    have l1 : polysPerVector t * (s'.val + 1) ≤ t.slots * polysPerVector t := by nlinarith
    have l2 : t.slots * polysPerVector t ≤ 63 * 2 ^ 17 := Nat.mul_le_mul k63 b1
    have l3 : p.l.b.val * s'.val ≤ t.slots * polysPerVector t := by rw [hb]; nlinarith
    step as ⟨i1, e2⟩; step as ⟨i2, e3⟩
    rw [hb] at e2
    refine spec_bind (fps_vec hn i2 (by nlinarith)) fun x hx => spec_bind (secret_push _ s x (by rw [I.1]; omega)) fun s1 e4 =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e4]; refine I.push (fp1_congr hx ?_)
    rw [e3, e2, Nat.mul_add_mod, Nat.mod_eq_of_lt lq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lq, add_zero, e0, e1, nonceCoeffs, below, if_pos hg]
  · unfold packed.Packed.nonce_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, cd ▸ I⟩

/-- The products of slot q of a correlation. -/
theorem correlation_spec {r : relations.Relations} {wait} (hr : RelationsIs r v seen wait false) (ro : Roomy seen) (hw : Light wait)
    (hl : wait.length ≤ 2 ^ 24) {ps : params.Params} {k} (hp : ClassReads ps k) {nonce mask : Slice U64} {y z : ℕ → Affine}
    (hn : Fps nonce.val (256 * 11) fun g => slot (fun e => y e v) (g / 256) (g % 256))
    (hm : Fps mask.val (256 * 11) fun g => slot (fun e => z e v) (g / 256) (g % 256)) (q : Usize) (hq : q.val < 256) :
    plain.correlation r ps nonce mask q ⦃ r' => Writing r' v seen wait
      ((List.range 11).map fun b => (scaleOf k.row b • slot y b q.val, slot z b (255 - q.val))) false ⦄ := by
  have E := evals_at v; have nv := Key.n_val'
  let pr (b : ℕ) : Affine × Affine := (scaleOf k.row b • slot y b q.val, slot z b (255 - q.val))
  unfold plain.correlation plain.correlation_loop
  refine span_loop _ (fun b r => Writing r v seen wait ((List.range b).map pr) false) _ _ _ _ (by simp) hr
    (fun b it it' r _ hb en J => ?_) fun it it' r en J => ?_
  · have hb : b.val < 11 := Key.polys_val ▸ hb
    unfold plain.correlation_loop.body
    simp only [en, bind_tc_ok]
    refine spec_bind (scale_reads hp b) fun sc hsc => spec_bind (from_p sc hsc) fun f hf => ?_
    step as ⟨u1, g1⟩; step as ⟨u2, g2⟩
    rw [nv] at g1
    refine spec_bind (fps_slice hn u2 (by omega)) fun f1 hf1 => spec_bind (Circ.mul_spec _ _ _ _ hf hf1) fun f2 hf2 => ?_
    step as ⟨u3, g3⟩; step as ⟨u4, g4⟩; step as ⟨u5, g5⟩; step as ⟨u6, g6⟩
    rw [nv] at g3 g4
    refine spec_bind (fps_slice hm u6 (by omega)) fun f3 hf3 => ?_
    refine spec_bind (Eng.product_spec J (p := (pr b.val).1) (q := (pr b.val).2) (fp1_congr hf2 ?_) (fp1_congr hf3 ?_) (by simp; omega)
      (ro.room hw hl (by simp; omega))) fun r' hr' => (spec_ok _).2 ⟨_, rfl, range_snoc pr _ ▸ hr'⟩
    · refine Eq.trans ?_ ((E.smul _ _).trans (congrArg _ (E.slot _ _ _))).symm
      rw [show u2.val / 256 = b.val by omega, show u2.val % 256 = q.val by omega]
      congr 1
      rw [scaleOf]; split_ifs <;> simp
    · refine Eq.trans ?_ (E.slot _ _ _).symm
      rw [show u6.val / 256 = b.val by omega, show u6.val % 256 = 255 - q.val by omega]
  · unfold plain.correlation_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Key.polys_val ▸ J⟩
theorem slot_congr {f g : ℕ → Fp} (h : ∀ e < 256 * 11, f e = g e) {l : List U64} (hl : Fps l (256 * 11) f) : Fps l (256 * 11) g := hl.congr h

/-- Round 7 at a holder: the nonces as kept points, and their correlations with the mask of the key. -/
theorem correlate_spec (h : LayoutIs p.l t) {r₃ : Broadcast G} (e : prepare.Early) (d : wire.Landed) (ha : e.task.attempts.val = t.attempts)
    (hp : ClassReads e.params (G.params t.committee)) (hl : LayoutIs.Lives t r₃ e.audit.live.val)
    (hk : Fps p.kept.val (count t true).1 (v true)) (hn : p.nonces.val = []) (hr : RelationsIs p.second v [] [] false)
    (ht : ∀ s : Slice U64, Fps s.val (t.slots * polysPerVector t) 0 → packed.take field.Fp.Insts.Moulin_coreFieldScalar e.ch p.l d 6#usize 1#usize s ⦃ r =>
      Fps r.val (t.slots * polysPerVector t) fun x => v true ((count t true).1 + x) ⦄) :
    packed.Packed.correlate p e d ⦃ p' => ∃ g s r, p' = { p with given_kept := g, nonces := s, second := r } ∧
      Fps (show alloc.vec.Vec U64 from g).val (t.slots * polysPerVector t) (fun x => v true ((count t true).1 + x)) ∧
      Fps (show alloc.vec.Vec U64 from s).val (t.slots * polysPerVector t) (fun x => nonceSlot t r₃ (x % polysPerVector t) (x / polysPerVector t) v) ∧
      RelationsIs r v [] (waitKept t r₃) false ⦄ := by
  obtain ⟨-, t16, c0, c1, b1, k32, k63, mx⟩ := sizes h
  have hb := h.b; have hkk := h.k; have cd := Key.coords; have nv := Key.n_val'; have F := h.facts
  have l2 : t.slots * polysPerVector t ≤ 63 * 2 ^ 17 := Nat.mul_le_mul k63 b1
  have b0 : 0 < polysPerVector t := by have := F.K4; unfold polysPerVector; positivity
  have cnt : rest t true + 2816 + 256 * t.attempts ≤ (count t true).1 ∧ (count t true).1 ≤ 2 ^ 21 :=
    ⟨by simp only [count, if_true]; omega, (sized h.ok).counts.2.1⟩
  have ne : p.kept.val ≠ [] := List.ne_nil_of_length_pos (by rw [hk.1]; omega)
  let f (n : ℕ) : Pending := ⟨(List.range 11).map fun b => (scaleOf t.row b • slot (nonceCoeffs t r₃ (n / 256)) b (n % 256),
    slot (keptValue t) b (255 - n % 256)), 0, keptValue t (2816 + n)⟩
  have light (n) : Light ((List.range n).map f) := Light.map _ fun _ => by simp [f]
  unfold packed.Packed.correlate packed.Packed.correlate_loop0 packed.Packed.correlate_loop1
  refine spec_bind (h.rest_spec true) fun first ef => ?_
  have l3 : p.l.k.val * p.l.b.val = t.slots * polysPerVector t := by rw [hkk, hb]
  step as ⟨i, ei⟩
  refine spec_bind (zeros_p i) fun z ez => ?_
  simp only [Moulin.secret_deref, Moulin.secret_new, Moulin.secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (ht _ (show Fps z.val _ _ from ez.cast (ei.trans l3))) fun g hg => ?_
  step as ⟨i1, e1⟩
  refine spec_bind (span_loop _ (fun n (s : alloc.vec.Vec U64) => Fps s.val n fun x => nonceSlot t r₃ (x % polysPerVector t) (x / polysPerVector t) v)
    (fun s : alloc.vec.Vec U64 => Fps s.val (t.slots * polysPerVector t) fun x => nonceSlot t r₃ (x % polysPerVector t) (x / polysPerVector t) v) _ _ _ (by simp) (hn ▸ Fps.nil _)
    (fun n it it' s _ hn en I => ?_) fun it it' s en I => ?_) fun s hs => ?_
  · unfold packed.Packed.correlate_loop0.body
    simp only [en, bind_tc_ok, Moulin.secret_deref]
    step as ⟨a, ea⟩; step as ⟨q, eq⟩
    rw [hb] at ea eq
    have lq : q.val < polysPerVector t := eq ▸ Nat.mod_lt _ b0
    have la : a.val < t.slots := by rw [ea, Nat.div_lt_iff_lt_mul b0]; omega
    have lt := F.tiedOf6 r₃ q.val
    have lc : 11 * polysPerUnit t * t.candidates ≤ 11 * 256 * 40 := Nat.mul_le_mul (by omega) (sized h.ok).units.2.2.2.2.2.2
    refine spec_bind (h.tied_of_spec (r := r₃) _ 6#usize q (fun _ => ⟨by rw [deref_val]; exact hl, lq⟩) fun c => absurd rfl c) fun j ej => ?_
    refine spec_bind (h.tie_at_spec j a (by rw [ej]; exact lt.trans_le (by omega)) (by omega)) fun j' ej' => ?_
    have l4 := F.tieAt_lt (n := j.val) (by rw [ej]; exact lt.trans_le (Nat.le_add_right ..)) la
    refine spec_bind (fps_vec hk j' (by omega)) fun x hx => ?_
    have l5 : t.slots * (q.val + 1) ≤ t.slots * polysPerVector t := Nat.mul_le_mul_left _ lq
    have l6 : p.l.k.val * q.val ≤ t.slots * polysPerVector t := by rw [hkk]; exact Nat.mul_le_mul_left _ lq.le
    step as ⟨u, eu⟩; step as ⟨u1, eu1⟩
    rw [hkk] at eu
    refine spec_bind (fps_vec (v := ⟨g⟩) hg u1 (by rw [mul_add_one] at l5; omega)) fun y hy => spec_bind (Circ.add_spec _ _ _ _ hx hy) fun w hw =>
      spec_bind (secret_push _ s w (by rw [I.1]; omega)) fun s1 e4 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e4]; refine I.push (fp1_congr hw ?_)
    rw [← ea, ← eq, ej', ej, eu1, eu, nonceSlot, given, show place t true 6 = (count t true).1 by simp [place, gives, sum_range_succ]]
    rfl
  · unfold packed.Packed.correlate_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l3 ▸ e1 ▸ I⟩
  step as ⟨i2, e2⟩
  refine spec_bind (fps_vec_range hk first i2 (256 * 11) (by omega) (by omega)) fun s5 h5 => spec_bind (fp_to_vec s5) fun v4 h4 => ?_
  refine spec_bind (forward_each_spec _ (256 * 11) _ (show Fps v4.val _ _ from h4 ▸ h5)) fun s7 h7 => ?_
  have m7 : Fps s7.val (256 * 11) fun g => slot (fun x => keptValue t x v) (g / 256) (g % 256) := by rw [ef] at h7; exact Plain.slots_at h7
  refine spec_bind (span_loop _ (fun n r => RelationsIs r v [] ((List.range (256 * n)).map f) false)
    (fun r => RelationsIs r v [] ((List.range (256 * t.attempts)).map f) false) _ _ _ (by simp) hr
    (fun n it it' r _ hn en I => ?_) fun it it' r en I => ?_) fun r I => (spec_ok _).2 ⟨_, _, _, rfl, hg, hs, ?_⟩
  · unfold packed.Packed.correlate_loop1.body packed.Packed.correlate_loop1_loop0
    simp only [en, bind_tc_ok, Moulin.secret_deref_mut, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (nonce_spec (p := { p with given_kept := ⟨g⟩, nonces := s, second := r }) h ne hs n (by omega)) fun o ho => ?_
    refine spec_bind (forward_each_spec _ (256 * 11) _ ho) fun o' ho' => ?_
    refine spec_bind (span_loop _ (fun x r => RelationsIs r v [] ((List.range (256 * n.val + x)).map f) false)
      (fun r => RelationsIs r v [] ((List.range (256 * (n.val + 1))).map f) false) _ _ _ (by simp) I
      (fun x it it' r _ hx en J => ?_) fun it it' r en J => ?_) fun r J => (spec_ok _).2 ⟨_, rfl, J⟩
    · have hx : x.val < 256 := nv ▸ hx
      unfold packed.Packed.correlate_loop1_loop0.body
      simp only [en, bind_tc_ok, Moulin.secret_deref]
      refine spec_bind (correlation_spec J .nil (light _) (by simp; omega) hp (y := nonceCoeffs t r₃ n.val) (z := keptValue t)
        (by rw [deref_val]; exact Plain.slots_at ho') (by rw [deref_val]; exact m7) x hx) fun r1 h1 => ?_
      step as ⟨u1, g1⟩; step as ⟨u2, g2⟩; step as ⟨u3, g3⟩; step as ⟨u4, g4⟩
      rw [nv] at g2
      refine spec_bind (fps_vec hk u4 (by omega)) fun y hy => spec_bind (Eng.close_spec h1 zero_held (mh := keptValue t (2816 + (256 * n.val + x.val)))
        (fp1_congr hy (congrArg (v true) (by omega))) (Roomy.nil.room (light _) (by simp; omega) (by simp))) fun r2 h2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [← add_assoc, range_snoc]
      simp only [f, show (256 * n.val + x.val) / 256 = n.val by omega, show (256 * n.val + x.val) % 256 = x.val by omega]
      exact h2
    · unfold packed.Packed.correlate_loop1_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [nv] at J; exact J⟩
  · unfold packed.Packed.correlate_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ha ▸ I⟩
  · have : waitKept t r₃ = (List.range (256 * t.attempts)).map f := List.ext_getElem (by simp [waitKept, crossRelations]) fun j _ _ => by simp [waitKept, crossRelations, f]
    exact this ▸ I

/-- The parts of the state, as the loop of round 5 carries them. -/
abbrev partsOf (q : packed.Packed) := (q.l, q.work, q.given, q.kept, q.kept_q, q.given_kept, q.covers, q.sums, q.mixed, q.coins, q.nonces, q.tied,
  q.second, q.correlations, q.images, q.outputs, q.sigma, q.parts, q.folded, q.z, q.h, q.fits)
/-- Round 5: the sums of signs, the bits of the coins, and each coordinate before mixing. -/
theorem unmixed_spec (S : Signed p t v) (r₃ : Broadcast G) (out : Slice U64) (ho : Fps out.val (3 * polysPerVector t + 764 * attemptGroups t) fun e => Packed.out t 4 e v)
    (hr : RelationsIs p.work.relations v seen [] false) (ro : Roomy seen) : packed.Packed.unmixed p out ⦃ p' => ∃ r s c,
      p' = { p with work := { p.work with relations := r }, sums := s, coins := c } ∧
      Fps (show alloc.vec.Vec U64 from s).val (3 * polysPerVector t) (fun e => Packed.out t 4 e v) ∧
      CoinsIs (fun x : Affine => x v) c (attemptGroups t) (coinBit t) [] 0 0 ∧ RelationsIs r v seen (leads t r₃ 5) false ⦄ := by
  have h := S.layout
  obtain ⟨-, t16, c0, c1, b1, k32, -, mx⟩ := sizes h
  have hb := h.b; have lo := ho.1
  let f (q : ℕ) : Pending := ⟨signs t Nonce.M q ++ [(Packed.out t 4 (inBlock t 3 0 q), Packed.out t 4 (inBlock t 3 1 q))], 0, 0⟩
  unfold packed.Packed.unmixed packed.Packed.unmixed_loop
  step as ⟨i, ei⟩; step as ⟨s, es, _⟩
  refine spec_bind (fp_to_vec s) fun s1 e1 => ?_
  simp only [Moulin.secret_new, bind_tc_ok]
  step as ⟨i1, ei1⟩; step as ⟨s2, es2, _⟩
  refine spec_bind (fp_to_vec s2) fun s3 e3 => ?_
  have h1 : Fps s1.val (3 * polysPerVector t) fun e => Packed.out t 4 e v := by
    rw [e1, es, ei, hb]; simpa [List.slice] using ho.take (Nat.le_add_right ..)
  have h3 : Fps s3.val (764 * attemptGroups t) fun n => coinBit t (n / 764) (n % 764) v := by
    rw [e3, es2, ei1, hb]
    exact ((ho.drop (3 * polysPerVector t)).cast (by omega)).congr fun n _ => by rw [coinBit, add_assoc, Nat.div_add_mod]
  refine spec_bind (coins_new (a := fun x : Affine => x v) (M := 0) s3 (by omega) h3) fun c hc => ?_
  let p0 : packed.Packed := { p with sums := s1, coins := c }
  refine spec_bind (span_loop _ (fun k st => ∃ r, st = partsOf (written p0 r) ∧ RelationsIs r v seen ((List.range k).map f) false)
    (fun st => ∃ r, st = partsOf (written p0 r) ∧ RelationsIs r v seen ((List.range (polysPerVector t)).map f) false) _ _ _ (by simp) ⟨_, rfl, hr⟩
    (fun q it it' w _ hq e ⟨r, ew, I⟩ => ?_) fun it it' w e ⟨r, ew, I⟩ => ?_) fun w ⟨r, ew, I⟩ => ?_
  · have hq : q.val < polysPerVector t := by omega
    have light : Light ((List.range q.val).map f) := Light.map _ fun _ => by simp [f, signs]
    subst ew
    unfold packed.Packed.unmixed_loop.body
    simp only [e, bind_tc_ok, Moulin.secret_deref]
    have room := ro.room light (by simp; omega) (cur := List.replicate 16 (0, 0)) (by simp)
    refine spec_bind (signs_spec (p := written p0 r) ⟨h, S.plain, S.given⟩ I _ weights_m q hq (by simp)
      (by simp only [List.length_append, List.length_replicate, List.length_nil] at room ⊢; omega)) ?_
    rintro _ ⟨r1, rfl, h1'⟩
    refine spec_bind (block_spec (p := written p0 r1) h 3#usize 0#usize q (by simp) (by simp) hq) fun a ea =>
      spec_bind (fps_vec h1 a (by rw [ea]; exact h.facts.inBlock_lt (show 0 < 3 by omega) hq)) fun x hx =>
      spec_bind (block_spec (p := written p0 r1) h 3#usize 1#usize q (by simp) (by simp) hq) fun a' ea' =>
      spec_bind (fps_vec h1 a' (by rw [ea']; exact h.facts.inBlock_lt (show 1 < 3 by omega) hq)) fun y hy =>
      spec_bind (Eng.product_spec h1' hx hy (by simp [signs]) (ro.room light (by simp; omega) (by simp [signs]))) fun r2 h2 =>
      spec_bind (Eng.close_spec h2 zero_held zero_held (ro.room light (by simp; omega) (by simp [signs]))) fun r3 h3 =>
      (spec_ok _).2 ⟨_, rfl, r3, rfl, ?_⟩
    rw [range_snoc]; rw [ea, ea'] at h3; exact h3
  · subst ew
    unfold packed.Packed.unmixed_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r, rfl, hb ▸ I⟩
  subst ew
  refine (spec_ok _).2 ⟨r, s1, c, rfl, h1, hc, ?_⟩
  simpa [leads, leading, Packed.ahead, Function.comp_def, f] using I

end Refine.Helped.Packed
