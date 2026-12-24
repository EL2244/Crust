import Faest.Proof.IdealMuRun
import Faest.Proof.IdealSwap
import Faest.Proof.IdealMult
import Faest.Proof.IdealBad
import Faest.Proof.LevelsBase
/-! A2 in the ideal-cipher model. -/
namespace Faest.Ideal.Mu
open Prog hiding pure bind
open Ctx SimBad Link
variable {C : Ctx}

def points (iv : Block) (sets : List (List (Nat × Nat))) : List (List Block) :=
  sets.map (·.map fun tj => ivAdd iv tj.1 tj.2)

def game (C : Ctx) : Oracle C C.MuSig
  | .ro q => (ask (S := C.O) q).bind fun a => .pure (.pure a)
  | .new mu sets => (bits 128).bind fun ivpre => (C.hash .H4 (C.zH4 ivpre mu) 128).bind fun iv =>
      .pure ((body C.P.lam (points iv sets)).bind fun bl => .pure (ivpre, bl))

theorem expect_mapList_congr {α β : Type} {p p' : α → Prog Sig.empty β} (h : ∀ a f, (p a).expect f = (p' a).expect f)
    (l : List α) (f) : (mapList p l).expect f = (mapList p' l).expect f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [mapList, expect_bind, ih, h]

theorem mapList_map {S : Sig} {α β γ : Type} (f : β → Prog S γ) (e : α → β) (l : List α) :
    mapList f (l.map e) = mapList (fun a => f (e a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, mapList, ih]

/-- An oracle that answers each set by `F` is the game with answers `ans`. -/
theorem wp_oracle (ans : Answers C) (E) (mu sets) {F : Block → List (Nat × Nat) → Prog C.O (List Block)}
    {G : Block → List (Nat × Nat) → Prog Sig.empty (List Block)} (hF : ∀ iv s, F iv s = (G iv s).embed)
    (h : ∀ iv s f, (G iv s).expect f = avg fun k => (ans E (k, s.map fun tj => ivAdd iv tj.1 tj.2)).expect f) (c f) :
    wp ((bits 128).bind fun ivpre => (C.hash .H4 (C.zH4 ivpre mu) 128).bind fun iv =>
      (mapList (F iv) sets).bind fun bl => .pure (ivpre, bl)) c f = wp (oracle (game C) ans E (.new mu sets)) c f := by
  simp only [oracle, game, bind_assoc', pure_bind', wp_bind]
  congr 1; funext p; congr 1; funext r
  rw [pi_mapList_embed (G := G r.1) fun s _ => hF _ s, wp_embed, wp_embed, lift_bind, expect_bind, body, lift_mapList,
    points, mapList_map]
  refine expect_mapList_congr (fun s f => ?_) _ _
  rw [h, lift_bind, expect_bind, lift_bits, expect_bits]
  exact avg_congr fun k => by rw [lift_ask (S := ChalSig C.P.lam) (ans E) (k, _)]

theorem wp_ro (ans : Answers C) (E) (q c f) : wp (ask (S := C.O) q) c f = wp (oracle (game C) ans E (.ro q)) c f := by
  simp only [oracle, game, bind_assoc', pure_bind']
  exact congrArg (wp · c f) (bind_pure' _).symm

theorem real_eq (B : C.Adv C.MuSig Bool) :
    C.icmProb B C.muReal = avg fun Hf => pWith (real (hOf (game C) Hf)) B [] := by
  rw [← link_real]
  refine icmProb_congr (fun E q c f => ?_) B
  cases q with
  | ro q => exact wp_ro _ E q c f
  | new mu sets =>
    exact wp_oracle realAns E mu sets (F := fun iv s => (C.withE E).encSet iv s)
      (G := fun iv s => (C.withE E).encSet iv s) (fun _ _ => rfl)
      (fun iv s f => by simp [encSet, expect_bind, expect_bits, realAns, Function.comp_def]) c f

theorem perm_eq (B : C.Adv C.MuSig Bool) :
    C.icmProb B (fun _ => C.muPerm) = avg fun Hf => pWith (fun _ => plain (hOf (game C) Hf) drawPerm) B [] := by
  rw [← link_plain]
  refine icmProb_congr (fun E q c f => ?_) B
  cases q with
  | ro q => exact wp_ro _ E q c f
  | new mu sets =>
    exact wp_oracle (fun _ c => drawPerm c.2) E mu sets (fun _ _ => rfl)
      (fun iv s f => by dsimp only; rw [avg_const, drawPerm, mapList_map]) c f

theorem unif_eq (B : C.Adv C.MuSig Bool) :
    C.icmProb B (fun _ => C.muOracle false) = avg fun Hf => pWith (fun _ => plain (hOf (game C) Hf) drawUnif) B [] := by
  rw [← link_plain]
  refine icmProb_congr (fun E q c f => ?_) B
  cases q with
  | ro q => exact wp_ro _ E q c f
  | new mu sets =>
    exact wp_oracle (fun _ c => drawUnif c.2) E mu sets (F := fun _ s => unifSet s) (G := fun _ s => unifSet s)
      (fun _ s => (lift_unifSet _ s).symm) (fun iv s f => by dsimp only; rw [avg_const, drawUnif, mapList_map, unifSet]) c f

def wrong (C : Ctx) (n b : Nat) (q : MuQ C) : Bool := C.badNew n q || C.longNew b q

theorem atMost_or {S : Sig} {α} {P Q : S.Q → Bool} {p : Prog S α} (h : p.AtMost P 0) (h' : p.AtMost Q 0) :
    p.AtMost (fun q => P q || Q q) 0 := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i) (h' i)
  | query q k ih =>
    rw [atMost_query] at h h' ⊢
    refine ⟨fun e => ?_, fun r => ?_⟩
    · rcases Bool.or_eq_true _ _ ▸ e with e | e
      · exact h.1 e
      · exact h'.1 e
    · have a := h.2 r; have b := h'.2 r
      simp only [Nat.zero_sub, ite_self] at a b ⊢; exact ih r a b

theorem atMost_imp {S : Sig} {α} {P Q : S.Q → Bool} (hPQ : ∀ q, Q q → P q) {p : Prog S α} (h : p.AtMost P 0) :
    p.AtMost Q 0 := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih =>
    rw [atMost_query] at h ⊢
    refine ⟨fun e => h.1 (hPQ q e), fun r => ?_⟩
    have a := h.2 r
    simp only [Nat.zero_sub, ite_self] at a ⊢; exact ih r a

theorem asks_wrong {B : C.Adv C.MuSig Bool} {n b} (h : B.Asks (C.badNew n) 0) (h' : B.Asks (C.longNew b) 0) :
    B.Asks (wrong C n b) 0 := atMost_imp (fun q => by cases q <;> simp [wrong]) (atMost_or h h')

structure Allowed (C : Ctx) (n b : Nat) (sets : List (List (Nat × Nat))) : Prop where
  num : sets.length ≤ C.P.tau
  each : ∀ s ∈ sets, s.length ≤ n
  total : sets.flatten.length ≤ b
  nodup : ∀ iv, (points iv sets).flatten.Nodup

theorem points_flatten (iv sets) : (points iv sets).flatten = sets.flatten.map fun tj => ivAdd iv tj.1 tj.2 := by
  rw [points, List.map_flatten]

theorem allowed {n b mu sets} (h : wrong C n b (.new mu sets) = false) : Allowed C n b sets := by
  simp only [wrong, badNew, longNew, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, decide_eq_false_iff_not, Nat.not_lt] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h5, fun iv => ?_⟩
  rw [points_flatten]
  refine List.pairwise_map.2 (h3.imp_of_mem fun ha hb ne e => ne ?_)
  have := pi_ivAdd_inj iv (h4 _ ha).1 (h4 _ ha).2 (h4 _ hb).1 (h4 _ hb).2 e
  exact Prod.ext this.1 this.2

variable {Hf : D4 C → C.Ans} {c : Cache C.P.M} {D : Draw}

theorem call_ro (q) : call (hOf (game C) Hf) D (.ro q) c = (eager Hf q c).bind fun r => .pure (r, []) := by
  rw [call_hOf]
  simp only [game, simulate_bind, bind_assoc', simulate_pure, pure_bind']
  rw [simulate_ask (S := C.O)]

theorem call_new (h : Inv Hf c) (mu sets) : ∃ next : Block → Cache C.P.M, (∀ p, Inv Hf (next p)) ∧
    call (hOf (game C) Hf) D (.new mu sets) c = (bits 128).bind fun p =>
      (draws C.P.lam D (points ((Hf (p, mu)).setWidth 128) sets)).bind fun r => .pure (((p, r.1), next p), r.2) := by
  obtain ⟨next, hn⟩ := Classical.axiomOfChoice fun p => hash_eager h p mu
  refine ⟨next, fun p => (hn p).1, ?_⟩
  rw [call_hOf]
  simp only [game, simulate_bind, simulate_bits, bind_assoc', simulate_pure, pure_bind']
  congr 1; funext p
  rw [(hn p).2]
  simp only [pure_bind', body_simulate, bind_assoc', List.append_nil]

theorem flat_ins {cs : List (Chal C.P.lam)} {l : List (List Block)} (h : cs.map (·.ins) = l.reverse) :
    (cs.flatMap (·.ins)).Perm l.flatten := by
  rw [List.flatMap_def, h]; exact (List.reverse_perm l).flatten

theorem sized (n b : Nat) : Sized (hOf (game C) Hf) (Inv Hf) (wrong C n b) C.isNew C.P.tau b n where
  small q s hq _ := by
    refine atMost_hOf Hf ?_ s
    cases q with
    | ro q => exact all_bind.2 (all_of_forall (fun _ => trivial) _)
    | new mu sets =>
      have h := allowed hq
      refine all_bind.2 (all_of_forall (fun p => all_bind.2 (all_of_forall (fun iv => ?_) _)) _)
      refine (body_small fun k xs hx => ?_).map _
      have h1 : xs.Nodup := (h.nodup iv).sublist (List.sublist_flatten_of_mem hx)
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      simp [h1, h.each s hs]
  all D q s hq hs := by
    cases q with
    | ro q =>
      rw [call_ro]
      have := all_eager hs (ask (S := C.O) q)
      rw [simulate_ask] at this
      exact this.bind fun r hr => ⟨hr, List.nodup_nil, Nat.le_refl _, Nat.zero_le _⟩
    | new mu sets =>
      have h := allowed hq
      obtain ⟨next, hn, e⟩ := call_new (D := D) hs mu sets
      rw [e]
      refine all_bind.2 (all_of_forall (fun p => (draws_ins _).bind fun r hr => ?_) _)
      have hp := flat_ins hr
      have hl := congrArg List.length hr
      simp only [List.length_map, List.length_reverse, points] at hl
      exact ⟨hn p, hp.nodup_iff.2 (h.nodup _), hl ▸ h.num, by
        rw [hp.length_eq, points_flatten, List.length_map]; exact h.total⟩

theorem spread {K : Nat} (hK : ¬FatK K Hf) (n b : Nat) :
    Spread (hOf (game C) Hf) D (Inv Hf) (wrong C n b) (b * (K / 2 ^ 128)) := fun q s hq hs x => by
  have k0 : (0 : Rat) ≤ K / 2 ^ 128 := nd_nonneg _ _
  cases q with
  | ro q =>
    rw [call_ro, expect_bind]
    exact expect_le _ fun r => ind_le_of (Rat.mul_nonneg Levels.nn k0) fun h => nomatch h
  | new mu sets =>
    obtain ⟨next, -, e⟩ := call_new (D := D) hs mu sets
    rw [e, expect_bind, expect_bits]
    refine Rat.le_trans (avg_mono fun p => ?_) (Rat.le_trans (avg_mem_inputs hK mu sets.flatten x)
      (Rat.mul_le_mul_of_nonneg_right (Levels.cast (allowed hq).total) k0))
    rw [expect_bind]
    exact expect_le_on (draws_ins _) fun r hr => ind_mono fun hx => points_flatten _ _ ▸ (flat_ins hr).mem_iff.1 hx

theorem hidden (n b : Nat) : Hidden (hOf (game C) Hf) D (Inv Hf) (wrong C n b) b where
  key q s _ hs g _ := by
    cases q with
    | ro q => rw [call_ro, expect_bind, expect_bind]; exact Rat.le_refl
    | new mu sets =>
      obtain ⟨next, -, e⟩ := call_new (D := D) hs mu sets
      rw [e]
      simp only [expect_bind, expect_pure]
      refine expect_mono _ fun p => ?_
      rw [draws_key _ fun bl => g ((p, bl), next p)]; exact Rat.le_refl
  pair q s hq hs := by
    have b0 : (0 : Rat) ≤ b := Levels.nn
    have k0 := od_nonneg C.P.lam
    have e0 (x : Rat) : x / 2 ^ C.P.lam = x * (1 / 2 ^ C.P.lam) := by simp [Rat.div_def]
    rw [e0]
    cases q with
    | ro q =>
      rw [call_ro, expect_bind]
      have := Rat.mul_nonneg b0 b0
      exact expect_le _ fun r => Rat.mul_nonneg (by grind) k0
    | new mu sets =>
      obtain ⟨next, -, e⟩ := call_new (D := D) hs mu sets
      rw [e]
      simp only [expect_bind, expect_pure]
      refine expect_le _ fun p => Rat.le_trans (draws_pair _) (Rat.mul_le_mul_of_nonneg_right ?_ k0)
      rw [points_flatten, List.length_map]
      have := Levels.cast (Nat.mul_le_mul (allowed hq).total (allowed hq).total)
      push_cast at this; grind

variable {B : C.Adv C.MuSig Bool} {p qs n b K : Nat}

theorem bad_le (hK : ¬FatK K Hf) (h2 : 2 ≤ K) (hp : B.Calls p) (hq : B.Asks C.isNew qs) (hB : B.Asks (wrong C n b) 0) :
    eWorld (hOf (game C) Hf) drawPerm B [] (fun _ t cs => ind (Bad t cs)) ≤ C.epsHidden K C.P.tau b qs p := by
  have h2' : 2 * b / 2 ^ 128 ≤ (b : Rat) * (K / 2 ^ 128) := by
    have := Levels.div (Levels.two 128) (Levels.cast (Nat.mul_le_mul_right b h2))
    push_cast at this; grind
  have h1 := bad_bound drawPerm_ok (sized n b) (spread hK n b) h2' (hidden n b) hB hq hp (inv_nil Hf)
  have h3 := chosen_bound drawPerm_ok (sized n b) (spread hK n b) h2' hB hq hp (inv_nil Hf)
  refine Rat.le_trans h1 (Levels.div (Levels.two _) ?_)
  rw [show (K : Rat) * qs * b / 2 ^ 128 = qs * (b * (K / 2 ^ 128)) by grind]
  grind

theorem eps_nn (K ν b qs p : Nat) : 0 ≤ C.epsHidden K ν b qs p := by
  unfold epsHidden
  have h1 : (0 : Rat) ≤ K * qs * b / 2 ^ 128 := by have := nd_nonneg (K * qs * b) 128; push_cast at this; exact this
  have h2 : (0 : Rat) ≤ 2 * ν * qs / 2 ^ 128 := by have := nd_nonneg (2 * ν * qs) 128; push_cast at this; exact this
  generalize (K : Rat) * qs * b / 2 ^ 128 = θ at *
  generalize 2 * (ν : Rat) * qs / 2 ^ 128 = x at *
  have h3 : (0 : Rat) ≤ qs * b := Rat.mul_nonneg Levels.nn Levels.nn
  have h4 := Rat.mul_nonneg h3 h1
  have h5 := Rat.mul_nonneg h3 (Rat.pow_nonneg (n := 2) h1)
  have h6 := Rat.mul_nonneg (@Levels.nn p) (show 0 ≤ 1 + min 1 (qs * b * θ) + qs * b * θ ^ 2 + θ + x by grind)
  have := Levels.div (Levels.two C.P.lam) (Rat.add_nonneg h6 h4)
  simpa [Rat.div_def] using this

theorem general (hP : ParamsOK C.P) (h2 : 2 ≤ K) (hp : B.Calls p) (hq : B.Asks C.isNew qs) (hB : B.Asks (wrong C n b) 0) :
    let ε := C.epsHidden K C.P.tau b qs p + C.deltaK K
    C.icmProb B C.muReal - C.icmProb B (fun _ => C.muPerm) ≤ ε ∧
    C.icmProb B (fun _ => C.muPerm) - C.icmProb B C.muReal ≤ ε ∧ (qs * b * n < 2 ^ 128 →
      C.icmProb B (fun _ => C.muPerm) ≤ gammaHidden b n qs * C.icmProb B fun _ => C.muOracle false) := by
  rw [real_eq, perm_eq, unif_eq]
  have e0 := eps_nn (C := C) K C.P.tau b qs p
  refine ⟨?_, ?_, fun hn => ?_⟩
  · have := avg_split hP K (f := fun Hf => pWith (real (hOf (game C) Hf)) B [])
      (g := fun Hf => pWith (fun _ => plain (hOf (game C) Hf) drawPerm) B [] + C.epsHidden K C.P.tau b qs p)
      (fun _ => pWith_le_one ..) (fun _ => Rat.add_nonneg (pWith_nonneg ..) e0) fun Hf hK => by
        refine Rat.le_trans (real_le (sized n b) hB (inv_nil Hf)) ?_
        rw [plain_eq]
        exact Rat.le_trans (by rw [eWorld, expect_add]; exact Rat.le_refl)
          (Levels.add Rat.le_refl (bad_le hK h2 hp hq hB))
    rw [avg_add, avg_const] at this; grind
  · have := avg_split hP K (f := fun Hf => pWith (fun _ => plain (hOf (game C) Hf) drawPerm) B [])
      (g := fun Hf => pWith (real (hOf (game C) Hf)) B [] + C.epsHidden K C.P.tau b qs p)
      (fun _ => pWith_le_one ..) (fun _ => Rat.add_nonneg (pWith_nonneg ..) e0) fun Hf hK =>
        Rat.le_trans (perm_le (sized n b) hB (inv_nil Hf)) (Levels.add Rat.le_refl (bad_le hK h2 hp hq hB))
    rw [avg_add, avg_const] at this; grind
  · rw [← avg_mul_left]
    refine avg_mono fun Hf => ?_
    rw [plain_eq, plain_eq]
    exact perm_le_unif (sized n b) hB hq (inv_nil Hf) hn fun _ _ _ => ind_nonneg _

/-- `ε` from its coefficients at the largest number of calls. -/
theorem eps_le {ν Q : Nat} {x y : Rat} (hq : qs ≤ Q)
    (hx : 2 + Q * b * (K * Q * b / 2 ^ 128) ^ 2 + K * Q * b / 2 ^ 128 + 2 * ν * Q / 2 ^ 128 ≤ x)
    (hy : Q * b * (K * Q * b / 2 ^ 128) ≤ y) : C.epsHidden K ν b qs p ≤ (x * p + y) / 2 ^ C.P.lam := by
  refine Levels.div (Levels.two _) ?_
  have h0 : (0 : Rat) ≤ K * qs * b / 2 ^ 128 := by have := nd_nonneg (K * qs * b) 128; push_cast at this; exact this
  have h1 : (K : Rat) * qs * b / 2 ^ 128 ≤ K * Q * b / 2 ^ 128 := by
    have := nd_le (Nat.mul_le_mul_right b (Nat.mul_le_mul_left K hq)) 128; push_cast at this; exact this
  have h2 : 2 * (ν : Rat) * qs / 2 ^ 128 ≤ 2 * ν * Q / 2 ^ 128 := by
    have := nd_le (Nat.mul_le_mul_left (2 * ν) hq) 128; push_cast at this; exact this
  have h3 : (qs : Rat) * b ≤ Q * b := by
    have := Levels.cast (Nat.mul_le_mul_right b hq); push_cast at this; exact this
  have h4 : (0 : Rat) ≤ qs * b := Rat.mul_nonneg Levels.nn Levels.nn
  generalize (K : Rat) * qs * b / 2 ^ 128 = θ at *
  generalize (K : Rat) * Q * b / 2 ^ 128 = θ' at *
  generalize 2 * (ν : Rat) * qs / 2 ^ 128 = u at *
  generalize 2 * (ν : Rat) * Q / 2 ^ 128 = u' at *
  generalize (qs : Rat) * b = v at *
  generalize (Q : Rat) * b = v' at *
  have a1 : v * θ ≤ v' * θ' := Rat.le_trans (Levels.mul h4 h1) (Rat.mul_le_mul_of_nonneg_right h3 (by grind))
  have a2 : v * θ * θ ≤ v' * θ' * θ' :=
    Rat.le_trans (Levels.mul (Rat.mul_nonneg h4 h0) h1) (Rat.mul_le_mul_of_nonneg_right a1 (by grind))
  have := Levels.mul (@Levels.nn p) (show 1 + min 1 (v * θ) + v * θ ^ 2 + θ + u ≤ x by grind)
  grind

theorem gamma_le {Q : Nat} (hq : qs ≤ Q) (h : Q * b * n < 2 ^ 128) : gammaHidden b n qs ≤ gammaHidden b n Q := by
  have h1 := nd_le (Nat.mul_le_mul_right n (Nat.mul_le_mul_right b hq)) 128
  have h2 := nd_le (show Q * b * n + 1 ≤ 2 ^ 128 from h) 128
  rw [show ((2 ^ 128 : Nat) : Rat) / 2 ^ 128 = 1 by decide +kernel, Rat.natCast_add] at h2
  refine Levels.div2 (by decide) Rat.le_refl ?_ (by grind)
  grind

theorem asks_blocks (h : B.Asks (C.badNew n) 0) (h' : B.Asks (C.longNew b) 0) : B.Asks (wrong C b b) 0 := by
  refine atMost_imp (fun q => ?_) (asks_wrong h h')
  rcases q with (q | ⟨mu, sets⟩) | q
  · simp [wrong, badNew, longNew]
  · intro hw
    refine Decidable.byContradiction fun hb => ?_
    have hb : wrong C n b (.new mu sets) = false := Bool.eq_false_iff.2 hb
    simp only [wrong, badNew, longNew, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true] at hb
    obtain ⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩ := hb
    have h2 : ∀ s ∈ sets, s.length ≤ b := fun s hs => by
      have := (List.sublist_flatten_of_mem hs).length_le; omega
    refine Bool.eq_false_iff.1 ?_ hw
    simp only [Sum.elim_inl, wrong, badNew, longNew, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · simp

def Numbers (C : Ctx) : Prop :=
  let b := C.P.tau * C.muBlocks
  let Q := 2 ^ 64
  let θ : Rat := C.P.lam * (Q : Nat) * b / 2 ^ 128
  2 + (Q : Nat) * b * θ ^ 2 + θ + 2 * C.P.tau * (Q : Nat) / 2 ^ 128 ≤ 2.0001 ∧ (Q : Nat) * b * θ ≤ 2 ^ 30 ∧
    Q * b * b < 2 ^ 128 ∧ gammaHidden b b Q ≤ 1 + 1 / 2 ^ 10 ∧ C.deltaK C.P.lam ≤ 1 / 2 ^ C.P.lam

instance (C) : Decidable (Numbers C) := by unfold Numbers; infer_instance

theorem numbers (s T b) : Numbers (faest s T b) := by
  show Numbers (faest s (Levels.T0 _) false)
  clear T; cases s <;> decide +kernel

end Faest.Ideal.Mu

namespace Faest
open Ideal Mu

theorem idealMU : IdealMU := by
  intro s T w B p qs n hp hq hn
  have hP : Ctx.ParamsOK (faest s T w).P := s.paramsOK
  refine ⟨fun b K hb h2 => general hP h2 hp hq (asks_wrong hn hb), fun h64 hm => ?_⟩
  obtain ⟨n1, n2, n3, n4, n5⟩ := numbers s T w
  generalize faest s T w = C at *
  obtain ⟨g1, g2, g3⟩ := general hP (K := C.P.lam) (by have := hP.lam_ge; omega) hp hq (asks_blocks hn hm)
  have e : C.epsHidden C.P.lam C.P.tau (C.P.tau * C.muBlocks) qs p + C.deltaK C.P.lam ≤ C.ideal.mu p := by
    refine Rat.le_trans (Levels.add (eps_le h64 n1 n2) n5) ?_
    show _ ≤ (2.0001 * p + 2 ^ 30 + 1) / (2 : Rat) ^ C.P.lam
    generalize (2 : Rat) ^ C.P.lam = N
    simp only [Rat.div_def]; grind
  have u : 0 ≤ C.icmProb B fun _ => C.muOracle false := by
    rw [unif_eq]; exact avg_nonneg fun _ => Link.pWith_nonneg ..
  have := Rat.le_trans (g3 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)) n3))
    (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (gamma_le h64 n3) n4) u)
  exact ⟨Rat.le_trans g1 e, Rat.le_trans g2 e, by grind⟩

end Faest
