import Refine.MoulinHelped.Proof.Batch.Steps
open Common Moulin MoulinHelped
/-! # Rounds 5 to 10 of a plain batch -/
noncomputable section
namespace Refine.Helped.Plain
open Rust hiding le span_loop slice_eq array_eq Span nextOf
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : Setup} {X : Tables} {role : Role} {CA : engine.Engine → Here G → ℕ → CheckRest G → Prop} {K : ℕ}
  {t : MoulinHelped.Task G} {i : Party G} {o : PartyState G} {e : prepare.Early} {p : plain.Plain} {d : wire.Landed}

section model
variable (hK : 4 ≤ K ∧ K ≤ 32 ∧ K % 4 = 0) {row : Row} {sg : ℕ → Affine} {lv : ℕ → ℕ} {D : Data} {a : Bool → ℕ} {y : Broadcast G}
include hK
theorem made_at (z : List (Fp × Affine)) {n : ℕ} (hn : n < 2816 * K) :
    heldBy (K / 4) 11264 (z.take (leadCount 0 * K)) (n / 11264) (n % 11264) = heldOf z n := by
  rw [heldBy, if_pos (by omega), heldOf_piece _ _ _ _ (Nat.mod_lt _ (by omega)), Nat.div_add_mod, heldOf_take _ (leadCount 0 * K) _ hn]
theorem shown_at (z : List (Fp × Affine)) {n : ℕ} (hn : n < 2816 * K) :
    shownIn (shownBy (K / 4) 11264 (z.take (leadCount 1 * K))) (n / 2816) (n % 2816) = shownOf z n := by
  rw [shownIn, below, if_pos (Nat.mod_lt _ (by omega)), after, shownBy, if_pos (by omega), shownOf_piece _ _ _ _ (by omega),
    show 11264 * (n / 2816 / 4) + (2816 * (n / 2816 % 4) + n % 2816) = n by omega, shownOf_take _ (leadCount 1 * K) _ hn]
theorem nonce_at (hL : Segs K 1 D.L) {n : ℕ} (hn : n < 2816 * K) : let z := resultsOf (claimsAt row sg K lv D 1) a y
    heldOf z n + nonceMask K lv n = nonceOf (cell true) lv (nextData sg K D 1 z).y (n / 2816) (n % 2816) := by
  intro z
  have ll := lead_length row sg lv D hK 1
  have lc := (claim_counts row sg lv D hK (s := 1) (by omega) fun _ => hL).1
  have lt : n < (claimsAt row sg K lv D 1).length := by rw [lc]; show n < 3168 * K; omega
  have e : (nextData sg K D 1 z).y = shownBy (K / 4) 11264 (z.take (leadCount 1 * K)) := rfl
  rw [nonceOf, below, if_pos (Nat.mod_lt _ (by omega)), e, shown_at hK z hn, heldOf_results _ _ _ lt, shownOf_results _ _ _ lt, claimsAt,
    maskAt_left _ _ _ (by rw [ll]; exact hn), maskAt_same (l := leadAt row sg K lv D 1) (m := none) (fun c hc => (all_of_lists (w := 1) (fun _ => rfl) c hc).1) _ (by rw [ll]; exact hn),
    nonceMask, if_pos (by omega), blockCx, show 4 * (n / 11264) + n % 11264 / 2816 = n / 2816 by omega, show n % 11264 % 2816 = n % 2816 by omega]
  simp only [Option.elim, zero_add, add_comm]
theorem corr_at (hL : Segs K 2 D.L) (ha : a true = 5632 * K + 2816) {τ k : ℕ} (hτ : τ < K) (hk : k < 256) :
    (nextData sg K D 2 (resultsOf (claimsAt row sg K lv D 2) a y)).u τ k =
      cell true (5632 * K + 2816 + (256 * τ + k)) + (y.sum (256 * τ + k)).1 • (1 : Affine) := by
  have ll := lead_length row sg lv D hK 2
  have lc := (claim_counts row sg lv D hK (s := 2) (by omega) fun _ => hL).1
  have hn : 256 * τ + k < leadCount 2 * K := by show _ < 256 * K; omega
  show heldBy K 256 (List.take (leadCount 2 * K) _) τ k = _
  rw [heldBy, if_pos hτ, heldOf_piece _ _ _ _ hk, heldOf_take _ _ _ hn, heldOf_results _ _ _ (by rw [lc]; show _ < 629 * K; omega), claimsAt,
    maskAt_left _ _ _ (by rw [ll]; exact hn), maskAt_same (l := leadAt row sg K lv D 2) (m := some true)
      (fun c hc => (all_of_lists (w := 11) (fun _ => by simp [corrPairs]) c hc).1) _ (by rw [ll]; exact hn), Option.elim, ha]
theorem added_zero {s n : ℕ} (hn : leadCount s * K ≤ n) : addedAt K lv s n = 0 := by
  unfold addedAt; split
  · next e => subst e; exact if_neg (by have : 2816 * K ≤ n := hn; omega)
  · rfl
end model

/-- A dealer takes the results z of step s, and writes the claims of the next step. out holds its points of the results. -/
theorem dealer_writes (hp : IsPlain t K) (hd : Deals role t i) {r₃ : Broadcast G} (hA : AuditIs e.audit t r₃) (ha : e.task.attempts.val = K)
    (hc : ClassReads e.params (G.params t.committee)) {s : ℕ} (h5 : s ≤ 5) (step lead : Usize) (es : step.val = s) (el : lead.val = leadCount s * K)
    {D a seen} (hn : Counts K s D a seen) (y : Broadcast G) (out : alloc.vec.Vec U64) :
    let c := claimsAt t.row (signOf r₃) K (candidateOf t r₃) D s; let z := resultsOf c a y; let D' := nextData (signOf r₃) K D s z
    let ev (x : Affine) := x (ptsOf t i o); let seen' := seen ++ (lessMasks c a).zip (shownBySum c.length y)
    Fps out.val c.length (fun j => ev (heldOf z j + addedAt K (candidateOf t r₃) s j)) → CoinsAt p ev (signOf r₃) K D s →
    EngineAt role p.engine t i o seen' (assign c a).2 [] 0 [] false →
    (do let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U64) out { start := lead }
        let c ← coins.Coins.land p.coins step s1
        let self2 ← if step = 0#usize then do
            let s2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) out { «end» := lead }
            plain.Plain.impl.nonces { p with coins := c } e s2
          else if step = 1#usize then do
            let s2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) out { «end» := lead }
            plain.Plain.correlate { p with coins := c } e s2
          else ok { p with coins := c }
        if step < 5#usize then do
          let i3 ← step + 1#usize
          let w ← coins.Coins.open self2.coins i3 self2.engine.work
          ok { self2 with engine := { self2.engine with work := w } }
        else plain.Plain.tie self2 e.task.attempts) ⦃ p' => (∃ g cn sn, p' = { p with engine := g, coins := cn, signs := sn }) ∧
      EngineAt role p'.engine t i o seen' (assign c a).2 (claimsAt t.row (signOf r₃) K (candidateOf t r₃) D' (s + 1)) (addedAt K (candidateOf t r₃) (s + 1)) [] false ∧
      CoinsAt p' ev (signOf r₃) K D' (s + 1) ⦄ := by
  intro c z D' ev seen' ho hcn hg
  have E : Evals ev := evals_at _
  have sz := hp.size
  obtain ⟨c1, c2⟩ := hp.counts
  have c2' : (t.plan.count t true).1 = 6130 * K + 2824 + t.macCount.1 := by rw [c2]
  have lc : c.length = (leadCount s + coinCount s) * K := (claim_counts _ _ _ D sz (by omega) hn.segs).1
  have lz : z.length = c.length := resultsOf_length ..
  have nx : Counts K (s + 1) D' (assign c a).2 seen' := counts_next sz hn h5 _ _ _ z y
  have sgs := nx.segs (by omega)
  rw [Nat.add_mul] at lc
  refine spec_bind (vec_from out lead (by rw [ho.1]; omega)) fun s1 hs1 => ?_
  have p1 : Fps s1.val (coinCount s * K) fun n => ev (heldOf (z.drop (leadCount s * K)) n) := by
    rw [hs1, el]; exact ((ho.drop _).cast (by omega)).congr fun n _ => by rw [added_zero sz (by omega), add_zero, heldOf_drop]
  refine spec_bind (Pₘ := fun cn => CoinsIs ev cn K (coinBits (signOf r₃) K) D'.L D'.M (2 * K)) ?_ fun cn hcn' => ?_
  · unfold CoinsAt at hcn
    by_cases s0 : s = 0
    · rw [if_pos s0] at hcn; obtain ⟨⟨M, hM⟩, -⟩ := hcn
      obtain rfl : step = 0#usize := UScalar.eq_of_val_eq (es.trans s0)
      subst s0
      exact coins_land_first E _ hM s1 (p1.congr fun n hn => by
        have hn : n < 320 * K := hn
        show _ = ev (pairsOf _ _ _ _)
        rw [pairsOf, if_pos (by omega), heldOf_piece _ _ _ _ (Nat.mod_lt _ (by omega)), Nat.div_add_mod])
    · rw [if_neg s0] at hcn
      have lm : (z.drop (leadCount s * K)).length = (midClaims K step.val D.L D.M).length := by
        have := coin_length (signOf r₃) D (s := s) (by omega) hn.segs
        rw [coinAt, if_neg s0, if_neg (by omega)] at this
        rw [es, this, List.length_drop]; omega
      refine spec_mono (coins_land_mid E (hcn h5) step (by omega) s1 _ lm (p1.cast (by rw [List.length_drop]; omega))) fun cn h => ?_
      simp only [D', nextData, if_neg s0]; rw [← es]; rw [← es] at h; exact h
  refine spec_bind (Pₘ := fun p2 => ∃ g sn, p2 = { p with engine := g, coins := cn, signs := sn } ∧ EngineAt role g t i o seen' (assign c a).2
    (leadAt t.row (signOf r₃) K (candidateOf t r₃) D' (s + 1)) (addedAt K (candidateOf t r₃) (s + 1)) [] false) ?_ fun p2 ⟨g, sn, e2, h2⟩ => ?_
  · split
    · next q =>
      obtain rfl : s = 0 := by rw [← es, q]; rfl
      refine spec_bind (vec_to out lead (by rw [ho.1]; omega)) fun s2 hs2 => ?_
      refine spec_mono (nonces_writes hd sz.2.1 (signOf r₃) (p := { p with coins := cn }) (hg.fresh _) ((if_pos rfl).mp hcn).2 e (hp.live_lt hA) (by omega)
        s2 D'.made ?_) fun p' ⟨g, sn, q, h⟩ => ⟨g, sn, q, h⟩
      have l0 : leadCount 0 * K = 2816 * K := rfl
      rw [hs2, el]; exact ((ho.take (by omega)).cast (by omega)).congr fun n hn => by
        rw [show addedAt K (candidateOf t r₃) 0 n = 0 from rfl, add_zero, ← made_at sz z (by omega)]; rfl
    · next q0 =>
      split
      · next q =>
        obtain rfl : s = 1 := by rw [← es, q]; rfl
        have l1 : leadCount 1 * K = 2816 * K := rfl
        have k1 := nx.kept
        refine spec_bind (vec_to out lead (by rw [ho.1]; omega)) fun s2 hs2 => ?_
        refine spec_mono (correlate_writes hd sz.2.1 (p := { p with coins := cn }) hg (fun _ => rfl) e ha hc (by omega) (by simp at k1; omega)
          s2 (live := candidateOf t r₃) (y := D'.y) ?_) fun p' ⟨g, q, h⟩ => ⟨g, p.signs, q, h⟩
        rw [hs2, el]; exact ((ho.take (by omega)).cast l1).congr fun n hn' => congrArg ev (nonce_at sz (hn.segs le_rfl) hn')
      · next q1 =>
        have : 2 ≤ s := by
          by_contra c
          rcases (by omega : s = 0 ∨ s = 1) with z | z
          · exact q0 (UScalar.eq_of_val_eq (es.trans z))
          · exact q1 (UScalar.eq_of_val_eq (es.trans z))
        obtain ⟨s, rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
        exact (spec_ok _).2 ⟨_, _, rfl, hg.fresh _⟩
  subst e2
  have ll := lead_length t.row (signOf r₃) (candidateOf t r₃) D' sz (s + 1)
  have cl := coin_length (signOf r₃) D' (s := s + 1) (by omega) nx.segs
  have mk := (lead_counts t.row (signOf r₃) (candidateOf t r₃) D' sz (s + 1)).2.1
  split
  · next q =>
    have q : s < 5 := es ▸ q
    step as ⟨i3, h3⟩
    have em : coinAt (signOf r₃) K D' (s + 1) = midClaims K i3.val D'.L D'.M := by rw [coinAt, if_neg (by omega), if_neg (by omega), h3, es]
    have b1 : (leadCount (s + 1) + coinCount (s + 1)) * K ≤ 3200 * K := Nat.mul_le_mul_right _ (by interval_cases s <;> decide)
    have b2 : (62716 + plainBefore (s + 1) + coinCount (s + 1)) * K ≤ 66697 * K := Nat.mul_le_mul_right _ (by interval_cases s <;> decide)
    have := nx.plain
    rw [Nat.add_mul] at b1 b2
    refine spec_bind (coins_open_mid (engine_timing (a := (assign c a).2) (μ := addedAt K (candidateOf t r₃) (s + 1)) hd g _
      (cap := coinCount (s + 1) * K) (by omega) (by rw [mk]; simp; omega) fun n hn => added_zero sz (ll ▸ hn)) hcn' i3 (by omega) (l := [])
      (by simpa using h2) (by rw [← em, cl]; simp)) fun w hw => (spec_ok _).2 ⟨⟨_, _, _, rfl⟩, ?_, (if_neg (by omega)).mpr fun _ => hcn'⟩
    rw [claimsAt, em]; simpa using hw
  · next q =>
    obtain rfl : s = 5 := by have : ¬ step.val < 5 := q; omega
    have k1 := nx.kept
    refine spec_mono (tie_writes hd sz.2.1 (p := { p with engine := g, coins := cn, signs := sn }) h2 (fun _ => rfl) hcn' sgs.pos sgs.length
      (by simp at k1; omega) _ ha) fun p' ⟨g', cn', q, h⟩ => ?_
    subst q
    exact ⟨⟨_, _, _, rfl⟩, h, (if_neg (by omega)).mpr fun c => absurd c (by omega)⟩
variable {H H' : Here G} {x : Cut G} {common : Bytes} (hp : IsPlain H'.l.task K) (hT : Took X H x common H') (he : EarlyIs X role e H')
include hp hT he
theorem sum_field {s : ℕ} (hs : s ≤ 6) : (H'.l.task.rounds.getD (3 + s) [])[0]? = some (.sum H'.l.task.dealers [(false, (leadCount s + coinCount s) * K)]) ∧
    (s ≠ 0 → H'.l.task.rounds.getD (3 + s) [] = [.sum H'.l.task.dealers [(false, (leadCount s + coinCount s) * K)]]) := by
  rw [hp.rounds]; interval_cases s <;> exact ⟨rfl, fun h => by first | rfl | exact absurd rfl h⟩
theorem opened_spec (hl : LandedIs role H.l d x common) {s : ℕ} (hs : s ≤ 6) (hn : H.l.n = 3 + s) :
    wire.Landed.values field.Fp.Insts.Moulin_coreFieldScalar d 0#usize 0#usize ⦃ v =>
      Fps v.val ((leadCount s + coinCount s) * K) fun j => ((H.landingAt X x common).r.sum j).1 ⦄ :=
  spec_mono (hl.values_sum side_p (n := 0#usize) (v := 0#usize) (by rw [fields_before hT he, hn]; exact (sum_field hp hT he hs).1) rfl
    (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common) fun v hv => (holdsIn_p.1 hv).fps.congr fun n _ => by
      simp [MoulinMajority.skip, Form.span, Here.landingAt]
theorem Showing.took {s D a seen} (h : Showing role p H K s D a seen) (hn : H.l.n = 3 + s) :
    H'.reply 3 = H.reply 3 ∧ EngineAt role p.engine H'.l.task H'.l.party H'.own seen a
      (claimsAt H'.l.task.row (signOf (H'.reply 3)) K (candidateOf H'.l.task (H'.reply 3)) D s) (addedAt K (candidateOf H'.l.task (H'.reply 3)) s) [] true ∧
    Told p K D (H'.reply 4).word s ∧ (Deals role H'.l.task H'.l.party → CoinsAt p (fun x => x (ptsOf H'.l.task H'.l.party H'.own)) (signOf (H'.reply 3)) K D s) := by
  have ow := own_took hT (hT.t ▸ hp.k) (by omega) (by omega)
  have rp := (reply_took hT he.early.2.2.2).1
  have r3 := rp 3 (by omega) (by omega)
  have pt : ptsOf H.l.task H.l.party H'.own = ptsOf H.l.task H.l.party H.own := by unfold ptsOf; rw [points_congr _ _ _ ow.1 ow.2]
  rw [r3, hT.t, hT.party, pt]
  exact ⟨rfl, h.engine.congr ow.1 ow.2, ⟨fun c => rp 4 (by omega) (by omega) ▸ h.told.images c, h.told.nonces, h.told.correlations, h.told.blank⟩, h.coins⟩
/-- Rounds 5 to 10. -/
theorem show_step (hl : LandedIs role H.l d x common) {s D a seen} (h5 : s ≤ 5) (hn : H.l.n = 3 + s) (h : Showing role p H K s D a seen) (lst) :
    plain.Plain.step (X := X.ext) p e d ⦃ Goes X role (At role CA K H'.l.task) plain.Plain.impl.outputs H'
      (afterShows H'.l.task H'.l.party (H'.reply 3) (claimsAt H'.l.task.row (signOf (H'.reply 3)) K (candidateOf H'.l.task (H'.reply 3)) D s)
        (restAt H'.l.task.row (signOf (H'.reply 3)) K (candidateOf H'.l.task (H'.reply 3)) D s) a seen (5 + s) (H.landingAt X x common).r lst) ⦄ := by
  have n1 : H'.l.n = 4 + s := by rw [hT.n, hn]; omega
  have sz := hp.size; have at' : e.task.attempts.val = K := he.task.attempts.trans hp.attempts; have cd := coords; have nv := Key.n_val'
  have rd := round_at he
  obtain ⟨-, h1, h2, h3⟩ := h.took hp hT he hn
  have op := opened_spec hp hT he hl (by omega) hn
  have r4 : s = 0 → H'.reply 4 = (H.landingAt X x common).r := fun z => by have := (reply_took hT he.early.2.2.2).2; rwa [hn, z] at this
  have im : s = 0 → wire.Landed.values field.Fq.Insts.Moulin_coreFieldScalar d 3#usize 0#usize ⦃ v => HoldsQ v.val (1536 * K) (H'.reply 4).word ⦄ :=
    fun z => spec_mono (hl.values_word (b := true) side_q (n := 3#usize) (m := 1536 * K) (by rw [fields_before hT he, hn, z, hp.rounds]; rfl)
      (H.linkAt X x common) { pk := fun _ => [] } (H.auditAt X x) common) fun v hv => by rw [r4 z]; exact holdsIn_q.1 hv
  generalize (H.landingAt X x common).r = y at *
  obtain ⟨hA, -⟩ := he.audit (by omega)
  generalize er : H'.reply 3 = r₃ at *
  have cn := h.counts
  have lc := (claim_counts H'.l.task.row (signOf r₃) (candidateOf H'.l.task r₃) D sz (s := s) (by omega) cn.segs).1
  have nx := counts_next sz cn h5 H'.l.task.row (signOf r₃) (candidateOf H'.l.task r₃) (resultsOf (claimsAt H'.l.task.row (signOf r₃) K (candidateOf H'.l.task r₃) D s) a y) y
  have ca := fun L => corr_at sz (row := H'.l.task.row) (sg := signOf r₃) (lv := candidateOf H'.l.task r₃) (D := D) (a := a) (y := y) L
  rw [afterShows, restAt, if_pos (by omega), shows_send _ _ _ (unrolls_at _ _ _ _ sz (by omega) nx.segs)]
  obtain ⟨c, ec⟩ : ∃ c, c = claimsAt H'.l.task.row (signOf r₃) K (candidateOf H'.l.task r₃) D s := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, z = resultsOf c a y := ⟨_, rfl⟩
  rw [← ec] at h1 lc nx ⊢; rw [← ez] at nx ⊢
  have sh : ∀ n < c.length, shownOf z n = (y.sum n).1 := fun n hn => ez ▸ shownOf_results c a y hn
  have e1 : plain.Plain.step (X := X.ext) p e d = (do let (m, p1) ← plain.Plain.program (X := X.ext) p e d; ok (.Ok (some m), p1)) := by
    unfold plain.Plain.step
    have : ∀ n, e.ch.round.val = n → 5 ≤ n → n ≤ 10 → (5#usize ≤ e.ch.round ∧ e.ch.round ≤ 10#usize) := fun n a b c => by
      constructor <;> scalar_tac
    have b := this _ rd (by omega) (by omega)
    split <;> first | omega | rw [if_pos b.1, if_pos b.2]
  rw [e1]
  unfold plain.Plain.program
  simp only [bind_assoc_eq]
  step as ⟨step, hs⟩
  have es : step.val = s := by omega
  refine spec_bind op fun opened ho => spec_bind (steps_spec hp hT he step (by omega)) fun i1 g1 => ?_
  have b1 : (leadCount s + coinCount s) * K ≤ 3200 * K := Nat.mul_le_mul_right _ (by interval_cases s <;> decide)
  have lo := ho.1
  rw [Nat.add_mul] at b1 lo
  rw [es] at g1
  have : i1.val * e.task.attempts.val = coinCount s * K := by rw [g1, at']
  step as ⟨i2, g2⟩; step as ⟨lead, gl⟩
  have el : lead.val = leadCount s * K := by rw [gl]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
  have sn := cn.seen.1
  have b2 : (62716 + 3200 * s) * K ≤ (62716 + 3200 * 5) * 32 := Nat.mul_le_mul (by omega) sz.2.1
  refine spec_bind (h1.land _ y (by rw [deref_val, lc]; exact ho) (by rw [lc, Nat.add_mul]; omega)) fun ⟨out, g⟩ ⟨q1, q2⟩ => ?_
  simp only [Std.uncurry_apply_pair, bind_assoc_eq]
  let D' := nextData (signOf r₃) K D s z
  refine spec_bind (Pₘ := fun w => w.1 = g ∧ Told { p with images := w.2.1, nonces := w.2.2.1, correlations := w.2.2.2 } K D' (H'.reply 4).word (s + 1))
    ?_ fun ⟨g', v, v1, v2⟩ ⟨eg, tl⟩ => ?_
  · split
    · next q =>
      obtain rfl : s = 0 := by rw [← es, q]; rfl
      exact spec_bind (im rfl) fun v hv => (spec_ok _).2 ⟨rfl, fun _ => hv, by omega, by omega, h2.blank⟩
    · next q0 =>
      have s0 : s ≠ 0 := fun z => q0 (UScalar.eq_of_val_eq (es.trans z))
      split
      · next q =>
        obtain rfl : s = 1 := by rw [← es, q]; rfl
        have l1 : leadCount 1 * K = 2816 * K := rfl
        simp only [bind_assoc_eq, bind_tc_ok, Std.uncurry_apply_pair]
        refine spec_bind (vec_to opened lead (by omega)) fun s1 hs1 => spec_bind (fp_to_vec s1) fun v5 hv5 =>
          (spec_ok _).2 ⟨rfl, fun _ => h2.images le_rfl, fun _ => ?_, by omega, h2.blank⟩
        show Fps v5.val _ _
        rw [hv5, hs1, el]
        exact ((ho.take (by rw [Nat.add_mul]; omega)).cast l1).congr fun n hn => ((shown_at sz z hn).trans (sh n (by rw [lc, Nat.add_mul]; omega))).symm
      · next q1 =>
        have s1 : s ≠ 1 := fun z => q1 (UScalar.eq_of_val_eq (es.trans z))
        have ey : D'.y = D.y := if_neg s1
        simp only [bind_assoc_eq, bind_tc_ok, Std.uncurry_apply_pair]
        refine spec_bind (Pₘ := fun v5 : alloc.vec.Vec U64 => ∃ cor, Fps v5.val (256 * K) cor ∧ ∀ τ < K, ∀ k < 256,
          D'.u τ k = cell true (5632 * K + 2816 + (256 * τ + k)) + cor (256 * τ + k) • (1 : Affine)) ?_ fun v5 hv5 =>
          (spec_ok _).2 ⟨rfl, fun _ => h2.images (by omega), fun _ => ey ▸ h2.nonces (by omega), fun _ => hv5, h2.blank⟩
        split
        · next q =>
          obtain rfl : s = 2 := by rw [← es, q]; rfl
          have l1 : leadCount 2 * K = 256 * K := rfl
          refine spec_bind (vec_to opened lead (by omega)) fun s1 hs1 => spec_mono (fp_to_vec s1) fun v5 hv5 =>
            ⟨_, by rw [hv5, hs1, el]; exact (ho.take (by rw [Nat.add_mul]; omega)).cast l1, fun τ hτ k hk => ?_⟩
          simp only [D', ez, ec]; exact ca (cn.segs (by omega)) (by simpa using cn.kept) hτ hk
        · next q2 =>
          have s2 : s ≠ 2 := fun z => q2 (UScalar.eq_of_val_eq (es.trans z))
          have eu : D'.u = D.u := if_neg s2
          exact (spec_ok _).2 (eu ▸ h2.correlations (by omega))
  dsimp only at eg tl; subst eg
  simp only [Std.uncurry_apply_pair, bind_assoc_eq]
  refine spec_bind q2.deals_in fun b hb => ?_
  let c' := claimsAt H'.l.task.row (signOf r₃) K (candidateOf H'.l.task r₃) D' (s + 1)
  let seen' := seen ++ (lessMasks c a).zip (shownBySum c.length y)
  refine spec_bind (Pₘ := fun p1 => Told p1 K D' (H'.reply 4).word (s + 1) ∧ EngineAt role p1.engine H'.l.task H'.l.party H'.own seen' (assign c a).2 c'
      (addedAt K (candidateOf H'.l.task r₃) (s + 1)) [] false ∧
      (Deals role H'.l.task H'.l.party → CoinsAt p1 (fun x => x (ptsOf H'.l.task H'.l.party H'.own)) (signOf r₃) K D' (s + 1))) ?_ fun p1 ⟨t1, t2, t3⟩ => ?_
  · rw [hb]
    by_cases dl : Deals role H'.l.task H'.l.party
    · rw [if_pos (by simpa using dl)]
      rw [if_pos dl] at q1
      simp only [Moulin.secret_deref, bind_tc_ok]
      subst ec ez
      refine spec_mono (dealer_writes (p := { p with engine := g', images := v, nonces := v1, correlations := v2 }) hp dl hA at' he.params h5 step lead es el cn y out q1 (h3 dl) q2)
        fun p' ⟨⟨g2, c2, s2, q⟩, u1, u2⟩ => ⟨?_, u1, fun _ => u2⟩
      subst q; exact ⟨tl.images, tl.nonces, tl.correlations, tl.blank⟩
    · rw [if_neg (by simpa using dl)]
      exact (spec_ok _).2 ⟨⟨tl.images, tl.nonces, tl.correlations, tl.blank⟩, q2.idly dl _ _ _ _, fun c => absurd c dl⟩
  refine spec_bind (steps_spec hp hT he 1#usize (by simp)) fun j3 k3 => ?_
  have k3' : j3.val = 352 := k3
  step as ⟨j4, k4⟩
  refine spec_bind (steps_spec hp hT he 2#usize (by simp)) fun j5 k5 => ?_
  have k5' : j5.val = 373 := k5
  step as ⟨j6, k6⟩
  refine spec_bind (steps_spec hp hT he 3#usize (by simp)) fun j7 k7 => spec_bind (steps_spec hp hT he 4#usize (by simp)) fun j8 k8 =>
    spec_bind (steps_spec hp hT he 5#usize (by simp)) fun j9 k9 => ?_
  step as ⟨j10, k10⟩; step as ⟨j11, k11⟩; step as ⟨j12, k12⟩; step as ⟨count, kc⟩
  have ect : count.val = leadCount (s + 1) + coinCount (s + 1) := by
    rw [kc]; simp only [es]
    interval_cases s <;> simp only [Array.make] <;> first | exact k7 | exact k8 | exact k9 | (show _ = 3168; simp; omega) | (show _ = 629; simp; omega) | (show _ = 244; simp; omega)
  have lc' : c'.length = (leadCount (s + 1) + coinCount (s + 1)) * K := (claim_counts _ _ _ D' sz (by omega) nx.segs).1
  have b3 : leadCount (s + 1) + coinCount (s + 1) ≤ 3200 := by interval_cases s <;> decide
  have b4 := Nat.mul_le_mul b3 sz.2.1
  have : count.val * e.task.attempts.val ≤ 3200 * 32 := by rw [ect, at']; exact b4
  step as ⟨i13, g13⟩
  refine spec_bind (EngineAt.open_spec he.ch (fun _ => he.named (by omega)) hp.kind (by omega) t2 i13 (by rw [g13, ect, at', lc']) (by omega))
    fun ⟨m, e3⟩ ⟨h4, h5⟩ => ?_
  let S := showSent H'.l.task H'.l.party (5 + s) c' (assign c a).2 fun _ => {}
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := sent_l H' (s := S) rfl
  have fl : H'.l.fields = [.sum H'.l.task.dealers [(false, c'.length)]] := by
    rw [fields_at he, n1, show 4 + s = 3 + (s + 1) by omega, lc']; exact (sum_field hp hT he (by omega)).2 (by omega)
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  refine (spec_ok _).2 (goes_send rfl ?_ rfl (not_last he hp (by omega) rfl) (fun _ => back_of_quiet X rfl) (by simp [fl, isTagged]) ⟨a1, ?_⟩)
  · rw [program_fields (by omega), fl]; exact h5 (H'.sent' S) (S.body H'.own) a1 a2 (by rw [rd, n1, show 4 + s + 1 = 5 + s by omega]; rfl)
  · have := Phase.shows (role := role) (CA := CA) (K := K) (p := { p1 with engine := e3 }) (H := H'.sent' S) (s + 1) D' (assign c a).2 seen'
      (by omega) (by rw [a3, n1]; omega) ⟨by rw [a9, er]; exact h4, by rw [a9]; exact ⟨t1.images, t1.nonces, t1.correlations, t1.blank⟩,
        by rw [a9, er]; exact t3, nx⟩
    rw [a9, er] at this; exact this
end Refine.Helped.Plain
