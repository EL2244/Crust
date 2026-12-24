import Selection.Proof.Mqom.Guess
import Selection.Proof.Mqom.Grinding
import Selection.Proof.Mqom.Whole
import Selection.Proof.Mqom.Correct
import Selection.Proof.Search
import Selection.Proof.Uniform.Main
import Selection.Spec.Mqom.Meaning
/-! The games and budgets for correlated trees. -/
namespace Selection.Mqom
open Faest Faest.Enum Ratio
open Faest.Prog hiding pure bind
variable {P : Params} {α : Type}

theorem functionsMean : FunctionsMean := fun _ _ _ k u _ _ hE =>
  ⟨congrArg (fun x => Prog.pure (GF.mk x)) (hE k.val u.val).1, rfl⟩

/-! Adaptive guesses -/

theorem step_le {W : K → Rat} {W' : K → Rat} {g : K} {n : Nat} (hn : 1 ≤ n) (h1 : ∀ δ, W δ ≤ 1) (h0 : ∀ δ, 0 ≤ W' δ)
    (h : ∀ δ, δ ≠ g → W δ = W' δ) (ih : avg W' ≤ (n - 1 : Nat) / 2 ^ 128) : avg W ≤ n / 2 ^ 128 := by
  have : avg W ≤ avg fun δ => ind (δ = g) + W' δ := avg_mono fun δ => by
    by_cases e : δ = g
    · have := h1 δ; have := h0 δ; rw [ind_true e]; grind
    · rw [ind_false e, h δ e, Rat.zero_add]; exact Rat.le_refl
  rw [avg_add, avg_ind_eq, card_gf] at this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at ih
  push_cast at this ⊢
  grind

theorem zero_le_div (n : Nat) : (0 : Rat) ≤ n / 2 ^ 128 := by
  have : (0 : Rat) ≤ n := Rat.natCast_nonneg
  grind

theorem unif_le {m : Nat} (W : K → Fin (m + 1) → Rat) {c : Rat} (h : ∀ i, avg (W · i) ≤ c) :
    avg (fun δ => (Prog.unif m .pure).expect (W δ)) ≤ c := by
  rw [← expect_avg_comm (f := fun i δ => W δ i)]
  exact expect_le _ h

theorem pgow_alone (f : Fns P) (A : Prog (GuessSig P) α) (n : Nat) (h : A.AtMost GuessQ.isGuess n) :
    avg (fun δ => ex f (A.simulate (pgowOracles δ) false) fun r => ind (r.2 = true)) ≤ n / 2 ^ 128 := by
  induction A generalizing n with
  | pure a => exact avg_le fun _ => Rat.le_trans (le_of_eq' (ind_false nofun)) (zero_le_div n)
  | unif m k ih =>
    refine Rat.le_trans (le_of_eq' (avg_congr fun δ => ?_))
      (unif_le (fun δ i => ex f ((k i).simulate (pgowOracles δ) false) fun r => ind (r.2 = true)) fun i => by have := ih i n (h i); exact this)
    rfl
  | query q k ih =>
    cases q with
    | fn q => exact ih (f q) n (h _)
    | guess g =>
      refine step_le (g := g) h.1 (fun δ => expect_le _ fun _ => ind_le_one _) (fun δ => expect_nonneg _ fun _ => ind_nonneg _)
        (fun δ e => ?_) (ih false _ (h.2 _))
      show ex f ((k (g == δ)).simulate _ (false || g == δ)) _ = _
      rw [show (g == δ) = false by simpa using Ne.symm e]; rfl

theorem uniform_alone (H : Hashes P) (B : Prog (UniformSig P) α) (n : Nat) (h : B.AtMost UniformQ.isGuess n) (u : K) :
    avg (fun δ => (B.simulate (uniformOracles H (unpack #v[δ, u])) false).expect fun r => ind (r.2 = true)) ≤
      n / 2 ^ 128 := by
  induction B generalizing n with
  | pure a => exact avg_le fun _ => Rat.le_trans (le_of_eq' (ind_false nofun)) (zero_le_div n)
  | unif m k ih =>
    refine Rat.le_trans (le_of_eq' (avg_congr fun δ => ?_))
      (unif_le (fun δ i => ((k i).simulate (uniformOracles H (unpack #v[δ, u])) false).expect fun r => ind (r.2 = true))
        fun i => by have := ih i n (h i); exact this)
    rfl
  | query q k ih =>
    cases q with
    | hash t x => exact ih _ n (h _)
    | guess g =>
      refine step_le (g := g) h.1 (fun δ => expect_le _ fun _ => ind_le_one _) (fun δ => expect_nonneg _ fun _ => ind_nonneg _)
        (fun δ e => ?_) (ih false _ (h.2 _))
      show ((k (g == (unpack #v[δ, u]).head)).simulate _ (false || g == (unpack #v[δ, u]).head)).expect _ = _
      rw [(Uniform.pointUniform P).2, show (g == #v[δ, u][0]) = false by simpa using Ne.symm e]; rfl

theorem avg_two [Enum α] (g : Vector α 2 → Rat) : avg g = avg fun u => avg fun δ => g #v[δ, u] := by
  refine (avg_vec_succ (m := 1) g).trans (((avg_vec_succ (m := 0) _).trans (avg_vec_zero _)).trans ?_)
  exact avg_comm fun δ u => g #v[δ, u]

theorem guessesAlone : GuessesAlone := by
  refine fun P H Q => ⟨fun A hA => ?_, fun B hB => ?_⟩
  · rw [advPgow, icm]
    refine expect_le _ fun E => ?_
    show ex _ _ _ ≤ _
    simp only [pgowGame, ex_bind, ex_gen, ex_pure, avg_const, ind_bool]
    have h := pgow_alone ((cipherIn H).fns E) A Q hA
    rw [← avg_vec_entry (0 : Fin 2)] at h
    exact h
  · simp only [advPgowUniform, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure, expect_const,
      Uniform.expect_point Uniform.pointUniform]
    rw [avg_two]
    exact avg_le fun u => uniform_alone H B Q hB u

theorem solverWins : SolverWins := by
  intro P H solve values h
  refine (congrArg icm (funext fun E => ?_)).trans (expect_const _ _)
  show ex _ _ _ = _
  simp only [mqGame, ex_bind, ex_gen, ex_pure, ex_det (det_equations _), ex_det (det_publicKey ..)]
  refine (avg_congr fun w => (avg_congr fun seed => ite_eq_left ?_).trans (avg_const 1)).trans (avg_const 1)
  simp only [publicKey, ev_bind, ev_pure, beq_iff_eq]
  exact h _ w

/-! Grinding -/

theorem two_keys {κ n : Nat} {k₀ k₁ : BitVec κ} (hk : k₀ ≠ k₁) (x₀ x₁) (g : BitVec n → BitVec n → Rat) :
    icm (fun E => g (E.enc k₀ x₀) (E.enc k₁ x₁)) = avg fun a => avg fun b => g a b := by
  have all {k x} {t : List (Selection.Call κ n)} (h : ∀ e ∈ t, e.key ≠ k) : free (.enc k x) t = blocks n :=
    List.filter_eq_self.2 fun a _ => by simpa [CipherQ.excludes] using fun e he e' => absurd e' (h e he)
  have hp := perm_elems (nodup_blocks n) mem_blocks
  have hN : (0 : Rat) < card (BitVec n) := card_pos'
  have h0 := icm_split (t := []) (q := .enc k₀ x₀) rfl fun a E => g a (E.enc k₁ x₁)
  have e0 (E : Cipher κ n) : ind (E.Holds []) = 1 := ind_true nofun
  simp only [e0, Rat.one_mul] at h0
  refine h0.trans ?_
  rw [all (t := []) nofun, lsum_perm hp, avg, ← lsum_div]
  refine lsum_congr fun a _ => ?_
  have w0 := wt_free (t := []) (q := .enc k₀ x₀) rfl (a := a) (all (t := []) nofun ▸ mem_blocks a)
  have ht : ∀ e ∈ [(CipherQ.enc k₀ x₀).call a], e.key ≠ k₁ := by simpa [CipherQ.call]
  have new : [(CipherQ.enc k₀ x₀).call a].findSome? (CipherQ.enc k₁ x₁).known = none := by
    simp [CipherQ.call, CipherQ.known, hk]
  refine (icm_split new fun b _ => g a b).trans ?_
  rw [all ht, lsum_perm hp, avg, ← lsum_div, ← lsum_div]
  refine lsum_congr fun b _ => ?_
  have w1 := wt_free new (a := b) (all ht ▸ mem_blocks b)
  rw [all ht, hp.length_eq] at w1
  rw [all (t := []) nofun, hp.length_eq, wt_nil, w1] at w0
  rw [icm, expect_mul_right]
  change wt _ * _ = _
  change 1 = (card (BitVec n) : Rat) * (card (BitVec n) * _) at w0
  grind

theorem keys_differ (x y : BitVec 126) : 0b10#2 ++ x ≠ 0b11#2 ++ y := fun e => by
  have := congrArg (fun y : BitVec (2 + 126) => y.extractLsb' 126 2) e
  simp only [BitVec.extractLsb'_append_eq_left] at this; cases this

theorem grindingShare : GrindingShare := by
  intro P H id nonce
  let x : BitVec 448 := H .xof5 (toBits id)
  have h := two_keys (keys_differ (x.extractLsb' 192 126) (x.extractLsb' 320 126)) (nonce ++ x.extractLsb' 0 96)
    (nonce ++ x.extractLsb' 96 96) fun a b : BitVec 128 => ind ((a ^^^ b).extractLsb' 0 (P.w - 1) = 0)
  rw [avg_congr fun a => ((Reg.extract 0 (P.w - 1) (by cases P <;> decide)).comp (Reg.xor_left a)).ind_eq 0, avg_const,
    card_bitVec] at h
  refine Eq.trans (congrArg icm (funext fun E => ?_)) (h.trans (by push_cast; rfl))
  show ex _ _ _ = _
  rw [ex_bind, ex_det (det_deriveChallenge _ _), ex_pure, ind_bool]
  simp only [deriveChallenge, ev_bind]
  split
  · exact ind_congr ⟨fun _ => ‹_›, fun _ => rfl⟩
  · exact ind_congr ⟨nofun, fun h => absurd h ‹_›⟩

theorem derive_before (f : Fns P) {id n m} (hn : n ≤ 2 ^ 32) (h : (ev f (search id n)).all (m ≤ ·.1.toNat)) :
    ∀ j < n, 2 ^ 32 - 1 - j < m → ev f (deriveChallenge id (.ofNat 32 (2 ^ 32 - 1 - j))) = none := by
  induction n with
  | zero => nofun
  | succ n ih =>
    simp only [search, ev_bind] at h
    intro j hj hm
    split at h
    · simp only [ev_pure, Option.all_some, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega
    · by_cases e : j = n
      · subst e; assumption
      · exact ih (by omega) h j (by omega) hm

theorem search_long (H : Hashes P) (id : BitVec 256) (n k : Nat) (hk : 2 ^ P.w * k ≤ 2 ^ 32) (hn : n = 2 ^ 32) :
    icm (fun E => ind ((ev ((cipherIn H).fns E) (search id n)).all (2 ^ P.w * k ≤ ·.1.toNat))) ≤ 1 / 2 ^ k := by
  have hw : P.w - 1 = 7 ∨ P.w - 1 = 8 ∨ P.w - 1 = 17 := by cases P <;> decide
  rw [show P.w = P.w - 1 + 1 by omega] at hk
  rw [show 2 ^ P.w = 2 ^ (P.w - 1 + 1) by congr 1; omega]
  let x : BitVec 448 := H .xof5 (toBits id)
  let J := (List.range (2 ^ (P.w - 1 + 1) * k)).map (BitVec.ofNat 32)
  have h := misses_le (P.w - 1) (0b10#2 ++ x.extractLsb' 192 126) (0b11#2 ++ x.extractLsb' 320 126)
    (x.extractLsb' 0 96) (x.extractLsb' 96 96) hw (keys_differ _ _) (J := J)
    (List.pairwise_map.2 (List.nodup_range.imp_of_mem fun ha hb hn e => by
      have := congrArg BitVec.toNat e
      simp only [List.mem_range, BitVec.toNat_ofNat] at ha hb this; omega)) [] nofun
    (by simp only [J, List.length_map, List.length_range, List.length_nil]; omega)
  rw [wt_nil, Rat.one_mul, List.length_map, List.length_range] at h
  refine Rat.le_trans (icm_mono fun E => ?_) (Rat.le_trans h (pow_half hw k))
  rw [ind_true (show E.Holds [] from nofun), Rat.one_mul]
  refine ind_mono fun hs j hj hz => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hj
  rw [List.mem_range] at hm
  have := derive_before _ (by omega) hs (2 ^ 32 - 1 - m) (by omega) (by omega)
  rw [show 2 ^ 32 - 1 - (2 ^ 32 - 1 - m) = m by omega] at this
  simp only [deriveChallenge, ev_bind] at this
  split at this
  · cases this
  · exact ‹¬_› hz

theorem selWork : SelWork := by
  intro P H R k hk
  refine Rat.le_trans (icm_mono fun E => ?_) (search_long H R[0] (2 ^ 32) k hk rfl)
  show ex _ _ _ ≤ _
  rw [ex_bind, ex_det ((scheme P).sel_det _), ex_pure, ind_bool]
  exact ind_mono fun h => h

theorem signs : Signs := fun P H => by
  refine Scheme.rarelyFails (δ := 1 / 2 ^ 4096) (correct P) (fun R => ?_) (by cases P <;> decide +kernel)
  have := search_fails H R[0] (2 ^ 32) 4096 (by cases P <;> decide) (Nat.le_refl _)
  rw [icm] at this
  rw [bind_eq, expect_bind]
  refine Rat.le_trans (expect_mono _ fun E => ?_) this
  rw [pure_eq, expect_pure, Scheme.fails_eq]
  exact ind_mono fun h => h

theorem refusals : Refusals := by
  intro P F pk μ
  refine ⟨rfl, fun σ hi => ?_⟩
  have hi : ev (othersOf F) (deriveChallenge σ.id σ.nonce) = none := (yields_iff (f := othersOf F) (det_deriveChallenge _ _)).1 hi
  show ex F _ _ = _
  rw [ex_det (det_check ..), Scheme.check, ev_lift]
  generalize hG : (fun q => ev F _) = G
  have h1 : ev G ((deriveChallenge σ.id σ.nonce).lift fun q => ask (S := VerSig (O P) 2 256 1 256) (.other q)) = none := by
    rw [ev_lift, ← hG]; exact hi
  have : ev G (verify pk (some σ)) = false := by rw [verify, ev_bind, h1]; rfl
  exact ite_eq_right (by rw [show ev G ((scheme P).verify pk μ (some σ)) = false from this]; nofun)

attribute [local irreducible] sampleChallenge in
theorem forgerCalls : ForgerCalls := by
  intro P s A q qc qp pk S hA hc
  refine ⟨(Single.hashCalls S sim A q qp hA pk).1, ?_⟩
  have := (Single.otherCalls S sim A pk Call.counts qc qp hc (hA pk).2).1 0 (genCalls P + 2 * nodeCalls P)
    (fun R => show Calls (sampleChallenge R[0]) 0 by unfold sampleChallenge; exact calls_search ..) fun ch => ?_
  · rwa [Nat.zero_add] at this
  refine Calls.skip (by cases ch; exact calls_vec (atMost_bits _ _) _; trivial) fun i => calls_block.skip fun _ =>
    (calls_vec (calls_vec calls_block _) _).skip fun _ =>
    (calls_vec (calls_block.skip fun _ => calls_block.last) _).skip fun _ => (calls_vec calls_block _).skip fun _ =>
    (calls_vec calls_block _).skip fun _ =>
    AtMost.mono (n := genCalls P + nodeCalls P + nodeCalls P) (Calls.seq (calls_recompute _ _ _ _ _ _ _) fun _ => ?_) (by omega)
  dsimp only
  split
  · exact (calls_released ..).last
  · trivial

end Selection.Mqom
