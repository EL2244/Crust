import Selection.Proof.Mqom.Clash
import Selection.Proof.Mqom.Resources
/-! The ideal-cipher bound for correlated trees. -/
namespace Selection.Mqom
open Faest Faest.Enum
open Faest.Prog hiding pure bind
open Ratio (Meets pr_eq)
variable {P : Params} (f : Fns P)

/-- The coins of a session of the ideal world. -/
abbrev Ω (P : Params) := Vector (BitVec 256) 1 × Indices P × Draw P

def chOf (ω : Ω P) : Option (scheme P).Ch := ev f (sampleChallenge ω.1[0])
def seenAt (ω : Ω P) : Seen P := seenOf (pick (chOf f ω) ω.2.1) ω.2.2
def hyb (pk : PK P) (w : Vector K 2) (ω : Ω P) := (transcripts P).hybrid pk w (chOf f ω) (seenAt f ω)
def simView (pk : PK P) (ω : Ω P) : (scheme P).Row × (scheme P).Triple :=
  let v := seenAt f ω
  (ω.1, simOut f pk (chOf f ω) v.1.i v.1.salt v.1.z v.1.c v.2.1 v.2.2)
def nodeLog (s : Session P) : Log :=
  (Vector.ofFn fun e : Fin P.tau =>
    ev f (logged (leavesWith s.salt e s.i[e].toNat s.z[e] ⟨0, s.c[e], 0, 0⟩))).toList.flatMap (·.2)

theorem exl_bits (n g) : ex f (logged (bits n)) g = avg fun a => g (a, []) := ex_bits (F := f) n fun a => g (a, [])
theorem exl_block (g) : ex f (logged block) g = avg fun a => g (a, []) := ex_block (F := f) fun a => g (a, [])

theorem exl_session (pk w g) : ex f (logged ((transcripts P).idealSession pk w)) g = avg fun ω : Ω P =>
    g (((ω.1, ev f (hyb f pk w ω)), seenAt f ω), lg f (hyb f pk w ω) ++ lg f (sampleChallenge ω.1[0])) := by
  rw [Transcripts.idealSession, exl_bind, exl_vec f (exl_bits f 256), avg_prod]
  refine avg_congr fun R => ?_
  rw [exl_bind, exl_det f ((scheme P).sel_det _), exl_bind, exl_coins, expect_seen, avg_prod]
  refine avg_congr fun j => avg_congr fun d => ?_
  rw [exl_bind, exl_det f (det_triple (det_preWith ..))]
  refine congrArg g ?_
  simp only [Vector.map_id', List.flatMap_eq_nil_iff.2 fun _ _ => rfl, List.append_nil, List.nil_append]
  rfl

theorem exl_gen (g) : ex f (logged gen) g =
    avg fun w => avg fun seed => g ((ev f (publicKey w seed), w), lg f (equations seed)) := by
  rw [gen, exl_bind, exl_vec f (exl_block f)]
  refine avg_congr fun w => ?_
  rw [exl_bind, exl_bits]
  refine avg_congr fun seed => ?_
  rw [exl_bind, exl_det f (det_publicKey ..)]
  refine congrArg g ?_
  simp [publicKey, lg_bind, List.flatMap_eq_nil_iff.2, -bind_eq, -bind_pure_comp]

theorem ex_simSession (pk g) : ex f (simSession pk) g =
    avg fun ω : Ω P => g (simView f pk ω, (seenAt f ω).1, nodeLog f (seenAt f ω).1) := by
  rw [simSession, ex_bind, ex_vec (ex_bits _), avg_prod]
  refine avg_congr fun R => ?_
  rw [ex_bind, ex_det ((scheme P).sel_det _)]
  have h {α β : Type} (c : Prop) [Decidable c] (p q : Prog (O P) α) (k : α → Prog (O P) β) (hp : Deterministic p)
      (hq : Deterministic q) (g) :
      ex f (if c then p >>= k else q >>= k) g = ex f (k (if c then ev f p else ev f q)) g := by
    split <;> rw [ex_bind, ex_det ‹_›]
  simp only [ex_bind, ex_indices, ex_block, ex_vec (ex_vec ex_block _), ex_vec (ex_blockPair _), ex_vec ex_block,
    ex_det (det_recompute ..), h _ _ _ _ (det_released ..) (det_pure _), ex_pure,
    ex_det (det_tabulate fun _ => det_logged (det_leavesWith ..)), ev_tabulate, avg_prod (α := Indices P),
    avg_prod (α := K), avg_prod (α := Paths P), avg_prod (α := Vector (K × K) P.tau), avg_prod (α := Blocks P)]
  rfl

/-- The calls that the reduction lists. -/
def listed (pk : PK P) (ss : List (Session P)) (ofD : Log) : Log :=
  (lg f (equations pk.seed) ++ ss.flatMap (nodeLog f) ++ ofD).filter (!·.key.msb)

def wins (ν : Nat) (pk : PK P) (δ : K) (ss : List (Session P)) (ofD : Log) : Prop :=
  δ ∈ (listed f pk ss ofD).flatMap (guesses ν ss)

theorem ex_candidates (ν qp) (D : (scheme P).Distinguisher) (pk δ) :
    ex f (candidates ν qp D pk) (fun gs => ind (δ ∈ gs)) = avg fun v : Vector (Ω P) qp =>
      ex f (logged (D pk (v.toList.map (simView f pk)))) fun r => ind (wins f ν pk δ (v.toList.map (seenAt f · |>.1)) r.2) := by
  rw [candidates, ex_bind, exl_det f (det_equations _), ex_bind, ex_vec_map (ex_simSession f pk)]
  refine avg_congr fun v => ?_
  simp only [ex_bind, ex_pure, Vector.toList_map, List.map_map, List.flatMap_map, wins, listed]
  rfl

/-- From streams to masked values and free coefficients. -/
def respond (pk : PK P) (w : Vector K 2) (ω : Ω P) : Ω P :=
  let v := seenAt f ω
  (ω.1, ω.2.1, v.1.salt, v.1.z, v.1.c, answers f pk w v.1.salt v.1.i v.1.z v.1.c v.2)

theorem respond_inj (pk w) (a b : Ω P) (h : respond f pk w a = respond f pk w b) : a = b := by
  obtain ⟨R, j, salt, z, c, θ⟩ := a
  obtain ⟨R', j', salt', z', c', θ'⟩ := b
  simp only [respond, seenAt, seenOf, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, h⟩ := h
  rw [answers_inj _ _ _ _ _ _ _ _ _ h]

theorem simView_respond {pk w} (hk : KeyPair f pk w) (ω) :
    simView f pk (respond f pk w ω) = (ω.1, ev f (hyb f pk w ω)) := by
  refine Prod.ext rfl ?_
  have hi : ∀ c, chOf f ω = some c → c.2 = (seenAt f ω).1.i := fun c h => by simp [seenAt, seenOf, pick, h]
  show simOut f pk (chOf f ω) (seenAt f ω).1.i (seenAt f ω).1.salt (seenAt f ω).1.z (seenAt f ω).1.c _ _ = _
  simp only [simOut, seenAt, seenOf, respond, cut_answers, snd_answers, ev_recompute, evalLines_linesWith _ _ _ _ hk, hyb, triple,
    ev_bind, ev_pure, ev_preWith] at hi ⊢
  congr 2
  generalize chOf f ω = ch at hi
  cases ch with
  | none => rfl
  | some ch => exact (release_forestWith ..).symm

theorem pgow_reduction (ν qp) (D : (scheme P).Distinguisher) :
    (scheme P).probOthers f (pgowGame (reduction ν qp D)) = avg fun w => avg fun seed => avg fun v : Vector (Ω P) qp =>
      ex f (logged (D (ev f (publicKey w seed)) (v.toList.map fun ω => (ω.1, ev f (hyb f (ev f (publicKey w seed)) w ω)))))
        fun r => ind (wins f ν (ev f (publicKey w seed)) w[0] (v.toList.map (seenAt f · |>.1)) r.2) := by
  refine (pgow_of_list f _).trans ((ex_gen f _).trans (avg_congr fun w => avg_congr fun seed => ?_))
  have hk := keyPair_gen f w seed
  generalize ev f (publicKey w seed) = pk at hk
  rw [ex_candidates, ← avg_inj (fun v : Vector (Ω P) qp => v.map (respond f pk w))]
  · refine avg_congr fun v => ?_
    simp only [Vector.toList_map, List.map_map, Function.comp_def, simView_respond f hk]
    rfl
  · intro a b h
    ext j hj : 1
    exact respond_inj f pk w _ _ (by simpa using congrArg (·[j]) h)

theorem counted_lg {α : Type} {p : Prog (O P) α} {n} (h : Calls p n) : counted (lg f p) ≤ n := All.ev (all_logged h)

theorem length_listed (pk ss ofD) :
    (listed f pk ss ofD).length ≤ counted ofD + genCalls P + ss.length * nodeCalls P := by
  have h1 := counted_lg f (calls_equations pk.seed)
  have h2 := counted_flatMap ss (nodeLog f) (n := nodeCalls P) fun s _ => by
    refine Nat.le_trans (counted_flatMap _ _ (n := 6 * 2 ^ P.ell - 2) fun a ha => ?_) (by simp [nodeCalls])
    simp only [Vector.toList_ofFn, List.mem_ofFn] at ha
    obtain ⟨e, rfl⟩ := ha
    exact counted_lg f (calls_leavesWith ..)
  show counted _ ≤ _
  simp only [counted_append]; omega

theorem mem_listed {qp} (pk w) (v : Vector (Ω P) qp) (ofD : Log) {q} (hm : q.key.msb = false)
    (h : q ∈ ofD ++ v.toList.reverse.flatMap (fun ω => lg f (hyb f pk w ω) ++ lg f (sampleChallenge ω.1[0])) ++
      lg f (equations pk.seed)) : q ∈ listed f pk (v.toList.map (seenAt f · |>.1)) ofD := by
  simp only [listed, List.mem_filter, List.mem_append, hm, Bool.not_false, and_true, List.mem_flatMap,
    List.mem_reverse, List.mem_map] at h ⊢
  rcases h with (h | ⟨ω, hω, h | h⟩) | h
  · exact .inr h
  · simp only [hyb, triple, lg_bind, lg_pure, List.nil_append] at h
    rcases mem_lg_preWith f h with h | ⟨e, h⟩
    · exact .inl (.inl h)
    · refine .inl (.inr ⟨_, ⟨ω, hω, rfl⟩, List.mem_flatMap.2 ⟨_, ?_, h⟩⟩)
      simp only [Vector.toList_ofFn, List.mem_ofFn]; exact ⟨e, rfl⟩
  · have := counted_lg f (calls_search (P := P) ω.1[0] (2 ^ 32))
    have h' := List.length_pos_of_mem ((List.mem_filter (p := (!·.key.msb))).2 ⟨h, by simp [hm]⟩)
    exact absurd (Nat.lt_of_lt_of_le h' this) (Nat.lt_irrefl _)
  · exact .inl (.inl h)

theorem meets_cover (T : Transcripts (scheme P) 128 128) (pk w vs) (hT : ∀ v β, ∀ c ∈ T.hidden pk w v β, c.key.msb = false)
    {Q Q' : Log} (hQ : ∀ q ∈ Q, q.key.msb = false → q ∈ Q') :
    pr (T.allHidden pk w vs) (Meets · Q) ≤
      lsum Q' fun q => lsum vs fun v => pr (T.further v) fun b => Meets (T.hidden pk w v b) [q] := by
  have hall : All (fun H => ∀ c ∈ H, c.key.msb = false) (T.allHidden pk w vs) := by
    refine (all_mapList (P := fun H : Log => ∀ c ∈ H, c.key.msb = false) fun v _ => all_skip (hT v)).bind
      fun Hs h c hc => ?_
    obtain ⟨H, hH, hc⟩ := List.mem_flatten.1 hc
    exact h.2 H hH c hc
  exact Rat.le_trans (expect_mono_on hall fun H hH => ind_mono fun ⟨c, hc, q, hq, h⟩ =>
    ⟨c, hc, q, hQ q hq ((clash_iff.1 h).1 ▸ hH c hc), h⟩) (Ratio.pr_allHidden_meets T pk w vs Q')

theorem lsum_label_le {ν : Nat} {vs : List (Seen P)} (hc : ¬Crowded ν (vs.map (·.1))) (k) {ε : Rat} (h0 : 0 ≤ ε) :
    lsum vs (fun v => ind ((label v.1.salt.val == label k) = true) * ε) ≤ ν * ε := by
  rw [lsum_mul_right, lsum_ind_eq_countP]
  refine Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.le_of_not_lt fun h => hc ⟨label k, ?_⟩)) h0
  rwa [List.countP_map]

theorem msb_hid {δ} {v : Seen P} {β} : ∀ c ∈ hid δ v β, c.key.msb = false := fun c hc => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
  exact msb_key _ ha

theorem one_div_pow (m ν : Nat) : ((1 : Rat) / 2 ^ m) ^ ν = 1 / 2 ^ (m * ν) := by
  induction ν with
  | zero => simp; grind
  | succ ν ih =>
    have : (2 : Rat) ^ (m * (ν + 1)) = 2 ^ (m * ν) * 2 ^ m := by
      exact_mod_cast congrArg (Nat.cast : Nat → Rat) (by rw [Nat.mul_succ, Nat.pow_add] : 2 ^ (m * (ν + 1)) = _)
    rw [Rat.pow_succ, ih, this]; grind

variable (H : Hashes P) (E : Cipher 128 128)

theorem innerProb_le (qp : Nat) :
    Ratio.innerProb (transcripts P) (cipherIn H) E qp ≤ qp ^ 2 * (P.tau * (P.ell + 4)) / 2 ^ 240 := by
  have h := Ratio.innerProb_le (transcripts P) (cipherIn H) E (a := 0) (b := P.tau * (P.ell + 4) * (2 / 2 ^ 240))
    (fun pk w ch _ => ?_) (fun pk w ch ch' _ => ?_) qp
  · have := Rat.mul_le_mul_of_nonneg_right (Ratio.choose_two_le qp)
      (show (0 : Rat) ≤ P.tau * (P.ell + 4) * (2 / 2 ^ 240) by cases P <;> decide +kernel)
    grind
  · simp only [pr_eq, expect_bind, Ratio.hiddenAt, expect_pure]
    refine expect_le _ fun v => expect_le _ fun β => ?_
    rw [hid_eq, ind_false fun h => Ratio.clashes_nil_iff.1 h (pairwise_hid ..)]; exact Rat.le_refl
  · simp only [pr_eq, expect_bind, Ratio.hiddenAt, expect_pure]
    refine expect_le _ fun v => expect_le _ fun β => ?_
    refine Rat.le_trans (expect_mono _ fun v' => by rw [expect_further v']; exact Rat.le_refl) ?_
    rw [expect_seen]
    exact avg_le fun j => related_le w[0] _ (v, β)

theorem run_le (ν qp q : Nat) {D : (scheme P).Distinguisher} (hD : Budget D qp q)
    (Φ : (PK P × Vector K 2 × List (Seen P)) × Log → Rat) {c : Rat} (h0 : 0 ≤ c)
    (h1 : ∀ r, Φ r ≤ 1) (h : ∀ pk w vs Q ofD, vs.length = qp → counted ofD ≤ q →
      (∀ x ∈ Q, x.key.msb = false → x ∈ listed ((cipherIn H).fns E) pk (vs.map (·.1)) ofD) → ¬Crowded ν (vs.map (·.1)) →
      ¬wins ((cipherIn H).fns E) ν pk w[0] (vs.map (·.1)) ofD → Φ ((pk, w, vs), Q) ≤ c) :
    (Ratio.idealRun (transcripts P) (cipherIn H) E qp D).expect Φ ≤ choose qp (ν + 1) / 2 ^ (112 * ν) +
      ((scheme P).probOthers ((cipherIn H).fns E) (pgowGame (reduction ν qp D)) + c) := by
  let f : Fns P := (cipherIn H).fns E
  have hrun (G) : (Ratio.idealRun (transcripts P) (cipherIn H) E qp D).expect G =
      avg fun w => avg fun seed => avg fun v : Vector (Ω P) qp =>
        ex f (logged (D (ev f (publicKey w seed)) (v.toList.map fun ω => (ω.1, ev f (hyb f (ev f (publicKey w seed)) w ω)))))
          fun r => G ((ev f (publicKey w seed), w, v.toList.map (seenAt f)), r.2 ++ v.toList.reverse.flatMap
            (fun ω => lg f (hyb f (ev f (publicKey w seed)) w ω) ++ lg f (sampleChallenge ω.1[0])) ++
            lg f (equations seed)) := by
    show ex f (logged _) G = _
    rw [Transcripts.idealWorld, exl_bind, exl_gen]
    refine avg_congr fun w => avg_congr fun seed => ?_
    rw [exl_bind, exl_vec f (exl_session f _ w)]
    refine avg_congr fun v => ?_
    simp only [exl_bind, Vector.toList_map, List.map_map, Function.comp_def, logged_pure, ex_pure, List.nil_append]
  have hc := Ratio.pr_sharedValue (transcripts P) (cipherIn H) E (fun v => label v.1.salt.val) (δ := 1 / 2 ^ 112)
    (by decide +kernel) (fun ch a => by
      rw [pr_eq, expect_seen]
      refine avg_le fun j => ?_
      rw [show (avg fun d : Draw P => ind (label (seenOf (pick ch j) d).1.salt.val = a)) = _ from
        (reg_label.comp Reg.fst).ind_eq a, card_bitVec]
      decide +kernel) qp D ν
  rw [one_div_pow, pr_eq, hrun] at hc
  rw [hrun, pgow_reduction]
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (by rw [Rat.div_def] at hc ⊢; rw [Rat.one_mul] at hc; exact hc))
  rw [← avg_const (α := Vector K 2) c, ← avg_add, ← avg_add]
  refine avg_mono fun w => ?_
  rw [← avg_const (α := BitVec 256) c, ← avg_add, ← avg_add]
  refine avg_mono fun seed => ?_
  have : Nonempty (Vector (Ω P) qp) :=
    ⟨.replicate _ (.replicate _ 0, .replicate _ 0, 0, .replicate _ (.replicate _ 0), .replicate _ (0, 0),
      .replicate _ 0, .replicate _ 0)⟩
  rw [← avg_const (α := Vector (Ω P) qp) c, ← avg_add, ← avg_add]
  refine avg_mono fun v => ?_
  have hs : (ev f (publicKey w seed)).seed = seed := by simp [publicKey]
  generalize ev f (publicKey w seed) = pk at hs
  subst hs
  have add {α : Type} (p : Prog (O P) α) (g g') : ex f p g + ex f p g' = ex f p fun a => g a + g' a :=
    (expect_add ..).symm
  rw [← ex_const (F := f) (logged (D pk _)) c, add, add]
  refine ex_mono_on (all_logged (hD _ _ (by simp))) fun r hr => ?_
  have h2 := h pk w (v.toList.map (seenAt f)) _ r.2 (by simp) hr fun q hq hm => by
    rw [List.map_map]; exact mem_listed f pk w v r.2 hm hq
  have h4 : (∃ a, ν < (v.toList.map (seenAt f)).countP fun x => decide (label x.1.salt.val = a)) ↔
      Crowded ν ((v.toList.map (seenAt f)).map (·.1)) :=
    (exists_congr fun a => by rw [List.countP_map (f := fun x : Seen P => x.1)]; rfl)
  rw [ind_congr h4]
  simp only [List.map_map, Function.comp_def] at h2 ⊢
  generalize Crowded _ _ = A, wins _ _ _ _ _ _ = B at h2 ⊢
  have := ind_nonneg A
  have := ind_nonneg B
  by_cases hA : A
  · rw [ind_true hA]; exact Rat.le_trans (h1 _) (by grind)
  by_cases hB : B
  · rw [ind_true hB]; exact Rat.le_trans (h1 _) (by grind)
  exact Rat.le_trans (h2 hA hB) (by grind)

theorem scaled_nonneg (a b : Nat) : (0 : Rat) ≤ a * b / 2 ^ 128 :=
  Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (by decide +kernel)

theorem logProb_le (ν qp q : Nat) {D : (scheme P).Distinguisher} (hD : Budget D qp q) :
    Ratio.logProb (transcripts P) (cipherIn H) E qp D ≤ choose qp (ν + 1) / 2 ^ (112 * ν) +
      ((scheme P).probOthers ((cipherIn H).fns E) (pgowGame (reduction ν qp D)) +
        ν * (q + genCalls P + qp * nodeCalls P : Nat) / 2 ^ 128) := by
  refine run_le H E ν qp q hD (fun r => pr ((transcripts P).allHidden r.1.1 r.1.2.1 r.1.2.2) (Meets · r.2))
    (scaled_nonneg ..) (fun _ => expect_le _ fun _ => ind_le_one _) fun pk w vs Q ofD hl hq hQ hc hw =>
      Rat.le_trans (meets_cover (transcripts P) pk w vs (fun v β => msb_hid (δ := w[0]) (v := v) (β := β)) hQ) ?_
  refine Rat.le_trans (lsum_le_length_mul (c := ν * (1 / 2 ^ 128)) fun x hx => ?_) ?_
  · refine Rat.le_trans (lsum_mono fun v hv => ?_) (lsum_label_le hc x.key (by decide +kernel))
    rw [pr_eq, expect_further]
    exact meets_le w[0] hc (List.mem_map_of_mem hv) fun h => hw (List.mem_flatMap.2 ⟨x, hx, h⟩)
  · have h2 := length_listed ((cipherIn H).fns E) pk (vs.map (·.1)) ofD
    rw [List.length_map, hl] at h2
    have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2
      (Nat.le_trans h2 (show _ ≤ q + genCalls P + qp * nodeCalls P by omega))) (Rat.natCast_nonneg (a := ν))
    grind

theorem add_le {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
theorem reorder (a b c d : Rat) : a + (b + (c + d)) ≤ c + (d + b + a) := by grind

theorem absorb (a : Rat) {b c d e f : Rat} (h : b + c + d ≤ e + f) : a + b + c + d ≤ a + e + f := by grind

theorem idealBound : IdealBound := by
  intro P H ν qp q D hD qE bound
  have h := Ratio.hiddenCalls _ _ _ _ _ _ (fit H) qp D
  have : (icm fun E => (transcripts P).clashProb (cipherIn H) E qp D) ≤ bound := by
    refine Rat.le_trans (expect_mono _ (g := fun E =>
      (scheme P).probOthers ((cipherIn H).fns E) (pgowGame (reduction ν qp D)) + (ν * qE / 2 ^ 128 +
        choose qp (ν + 1) / 2 ^ (112 * ν) + qp ^ 2 * (P.tau * (P.ell + 4)) / 2 ^ 240)) fun E => ?_) ?_
    · have h1 := Ratio.clashProb_le (transcripts P) (cipherIn H) E qp D
      have h2 := innerProb_le H E qp
      have h3 := logProb_le H E ν qp q hD
      exact Rat.le_trans h1 (Rat.le_trans (add_le h2 h3) (reorder ..))
    · rw [expect_add, expect_const, ← Rat.add_assoc, ← Rat.add_assoc]
      exact Rat.le_refl
  exact ⟨Rat.le_trans h.1 this, Rat.le_trans h.2 this⟩

theorem powers_le (qp : Nat) (hq : qp ≤ 2 ^ 64) : (choose qp 5 : Rat) ≤ qp ^ 5 / (120 : Nat) ∧
    (qp : Rat) ^ (4 + 1) ≤ qp * (2 ^ 64) ^ 4 ∧ (qp : Rat) ^ (1 + 1) ≤ qp * (2 ^ 64) ^ 1 := by
  have h0 : (0 : Rat) ≤ qp := Rat.natCast_nonneg
  have h1 : (qp : Rat) ≤ 2 ^ 64 := by exact_mod_cast hq
  have h2 : (qp : Rat) * qp ≤ qp * 2 ^ 64 := Rat.mul_le_mul_of_nonneg_left h1 h0
  have h3 (k : Nat) : (qp : Rat) ^ (k + 1) ≤ qp * (2 ^ 64) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := Rat.mul_le_mul_of_nonneg_right ih h0
      have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.pow_nonneg (a := 2 ^ 64) (n := k) (by decide +kernel))
      rw [Rat.pow_succ, Rat.pow_succ (2 ^ 64)]; grind
  exact ⟨Ratio.choose_le qp 5, h3 4, h3 1⟩

theorem fast_numbers (qp q' : Nat) (hq : qp ≤ 2 ^ 64) :
    ((4 : Nat) * (q' + qp * 26078 : Nat) / 2 ^ 128 + choose qp (4 + 1) / 2 ^ (112 * 4) +
      qp ^ 2 * ((17 : Nat) * ((8 : Nat) + 4)) / 2 ^ 240 : Rat) ≤ 4 * q' / 2 ^ 128 + qp / 2 ^ 111 := by
  have ⟨h4, h5, h6⟩ := powers_le qp hq
  generalize (qp : Rat) ^ 5 = x at *
  generalize (qp : Rat) ^ 2 = y at *
  push_cast at *
  set_option exponentiation.threshold 500 in grind

attribute [local irreducible] reduction advPgow advZkIdeal Budget in
theorem idealBoundFast : IdealBoundFast := by
  intro H qp q D hD hq q'
  have e : nodeCalls .fast = 26078 := by decide
  have h1 := (idealBound .fast H 4 qp q D hD).1
  have h2 := fun pk => (reductionCalls _ 4 qp q D pk hD).1
  have h3 := fast_numbers qp q' hq
  simp only [e, show genCalls .fast = 4288 from rfl, Params.tau, Params.ell] at h1 h2
  refine ⟨Rat.le_trans h1 (absorb _ h3), fun pk => (h2 pk).mono ?_⟩
  simp only [q']; omega

end Selection.Mqom
