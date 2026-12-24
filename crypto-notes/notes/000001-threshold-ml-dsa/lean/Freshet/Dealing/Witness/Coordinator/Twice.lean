import Freshet.Dealing.Witness.TwoSessions
import Freshet.Dealing.Witness.Coordinator.Claims
/-! # Two sessions on one view: proofs -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function
open ShortLived.Witness (zeroAt accepts_zero)

variable {G : Setting} {κ κ' : Fin G.U} {π : Plan G} {entries : Entries G} {v v' n n' : Fin G.V} {w1 w1' : Vec 6 (ZMod 16)}
  {M M' : Bytes} {who : Fin G.D ↪ Party G} {bad : G.Γ.Sig}

/-! ## Counts -/
theorem twice_le {o : Move G → Bool} {a b : ℕ} (hm : Mark o a b) (i : (Rho × Mat) × Keys G) :
    (twice κ' v' M' κ π entries v M who bad i).Calls o ((2 * G.K * G.D + G.N + 10) * a + 2 * G.N * (G.N + G.K + 8) * b) := by
  unfold twice
  exact Prog.Calls.mono ((prepare_le hm _ _ _).bind fun _ => (votes_le hm _ _ _).bind fun _ =>
    coordinator_le hm _ _ _ _ _ _ _ _) (le_of_eq (by ring))
theorem twice_hash : ∀ i, (twice κ' v' M' κ π entries v M who bad i).Calls Move.isHash (2 * G.K * G.D + G.N + 10) :=
  fun i => (twice_le markHash i).mono (by omega)
theorem twice_other : ∀ i, (twice κ' v' M' κ π entries v M who bad i).Calls (fun x => !Move.isHash x)
    (2 * G.N * (G.N + G.K + 8)) := fun i => (twice_le markOther i).mono (by omega)

/-! ## The end of a run -/
/-- What the run of `coordinator` in session `κ` leaves, from a state `b` of the other sessions. -/
structure Ended (g : Oracles G) (κ : Fin G.U) (π : Plan G) (entries : Entries G) (v : Fin G.V) (M : Bytes) (n : Fin G.V)
    (w1 : Vec 6 (ZMod 16)) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig) (b : State G) (e : Ending G) : Prop where
  out : ∃ (k : Party G → G.Γ.PK × G.Γ.SK) (σ : Party G → Option G.Γ.Sig),
    (∀ i, k i ∈ (fixed (fun x => g (.h x)) G.Γ.keygen).support) ∧ e.pub = (fun i => (k i).1) ∧
    e.F = ⟨pkAt g e.a κ π v, List.ofFn (tabAt g e.a κ π entries) ++ G.terms κ (keyOf v), who, fun n => (σ (who n)).getD bad, M,
      saltAt g e.a κ π entries v M, sigAt g e.a κ π entries v M n w1⟩ ∧
    ∀ l ∉ G.C, σ l ∈ (fixed (fun x => g (.h x)) (G.Γ.sign (k l).2 (G.str e.F.pk e.F.terms))).support
  was : Was κ (· ∉ G.C) (P7 g e.a κ π entries v M) e.s b
  vouched : ∀ l ∉ G.C, (l, G.str e.F.pk e.F.terms) ∈ e.s.vouched
  ok : e.ok ∈ (fixed g (passes e.a e.pub e.F)).support
theorem once_ends (hG : G.Valid) (ho : Outline π) (he : π.Entries entries) (hv : entries v = some (n, w1))
    (hM : G.view M = G.global κ v) (g : Oracles G) {e : Ending G}
    (h : e ∈ (fixed g (game (coordinator κ π entries v M who bad))).support) :
    Ended g κ π entries v M n w1 who bad .empty e :=
  let ⟨k, σ, h1, h2, h3, h4, h5, h6, h7⟩ := coordinator_ends hG ho he hv hM g h
  ⟨⟨k, σ, h1, h2, h3, h4⟩, h5, h6, h7⟩
theorem twice_ends (hG : G.Valid) (hκ : κ ≠ κ') (ho : Outline π) (he : π.Entries entries) (hv : entries v = some (n, w1))
    (hv' : entries v' = some (n', w1')) (hM : G.view M = G.global κ v) (hM' : G.view M' = G.global κ' v') (g : Oracles G)
    {e : Ending G} (h : e ∈ (fixed g (game (twice κ' v' M' κ π entries v M who bad))).support) :
    ∃ b, Was κ' (· ∉ G.C) (P7 g e.a κ' π entries v' M') b ∧ Ended g κ π entries v M n w1 who bad b e := by
  obtain ⟨k, hk, hpub, hr, hok⟩ := mem_game h
  obtain ⟨t1, q1, i1⟩ := prepare_leads g e.a κ' entries hG ho he
  obtain ⟨b, q2, i2⟩ := votes_leads g e.a κ' hG ho hv' hM' i1
  obtain ⟨s1, r1, h1⟩ := prepare_from (b₀ := b) g e.a κ entries hG ho he
    ⟨⟨i2.away κ hκ, fun l _ => i2.other κ hκ l, fun _ _ _ => rfl, fun _ _ => rfl⟩, i2.quiet⟩
  obtain ⟨s2, r2, h2⟩ := votes_leads g e.a κ hG ho hv hM h1
  obtain rfl : w1 = ((entries v).map Prod.snd).getD 0 := by rw [hv]; rfl
  have hh := thru_still fun i => (k i).2
  unfold twice at hr
  rw [q1.run_bind hh, q2.run_bind hh] at hr
  unfold coordinator at hr
  rw [r1.run_bind hh] at hr
  dsimp only at hr
  rw [r2.run_bind hh] at hr
  replace hr := ((assemble_leads g e.a κ (n := n) s2).run_bind hh _ ()) ▸ hr
  obtain ⟨σ, e1, -, e3, -, e5, e6⟩ := supp_vouches (P := P7 g e.a κ π entries v M) (fun l => ⟨rfl, rfl⟩) h2.toWas rfl bad hh
    (fun l σ => σ ∈ (fixed (fun x => g (.h x)) (G.Γ.sign (k l).2 _)).support) (fun _ _ => True)
    (fun l _ u _ r hr => ⟨mem_still hr, trivial⟩) (fun _ _ _ _ => trivial) () trivial _ _ hr
  dsimp only at e1 e5 e6
  exact ⟨b, i2.toWas, ⟨k, σ, hk, hpub, e1, by rw [e1]; exact e3⟩, e5, by rw [e1]; exact e6, hok⟩

section Ended
variable {g : Oracles G} {b : State G} {e : Ending G}
theorem Ended.block (h : Ended g κ π entries v M n w1 who bad b e) : e.F.M = M := by
  obtain ⟨_, _, -, -, e1, -⟩ := h.out; rw [e1]
theorem Ended.voted (h : Ended g κ π entries v M n w1 who bad b e) {l : Party G} (hl : l ∉ G.C) :
    (e.s.proc κ l).v3 v = some M := by rw [h.was.proc l hl]; exact update_self (f := fun _ => none) ..
theorem Ended.before (h : Ended g κ π entries v M n w1 who bad b e) (hκ : κ ≠ κ')
    (hb : Was κ' (· ∉ G.C) (P7 g e.a κ' π entries v' M') b) {l : Party G} (hl : l ∉ G.C) :
    (e.s.proc κ' l).v3 v' = some M' := by
  rw [h.was.other κ' hκ.symm, hb.proc l hl]; exact update_self (f := fun _ => none) ..
theorem Ended.no_forgery (hG : G.Valid) (hM : G.view M = G.global κ v) (h : Ended g κ π entries v M n w1 who bad b e) :
    ¬ e.Forged := fun c => by
  have sub : G.Cᶜ ⊆ e.s.finalizers e.a e.F.pk e.F.M := fun l hl => by
    obtain ⟨_, _, -, -, e1, -⟩ := h.out
    have hl := mem_compl.1 hl
    simp only [State.finalizers, mem_filter, mem_univ, true_and]
    exact ⟨hl, κ, v, keyAt g e.a κ π (keyOf v), by rw [h.block, hM], by rw [h.was.proc l hl]; rfl, by rw [e1]; rfl,
      by rw [h.block]; exact h.voted hl⟩
  have h1 := (card_le_card sub).trans_lt c.2
  rw [card_honest hG] at h1
  omega
/-- The run ends with consent, if each other session with a key has voted on the same block. -/
theorem Ended.consented (hG : G.Valid) (hM : G.view M = G.global κ v) (h : Ended g κ π entries v M n w1 who bad b e)
    (hb : ∀ τ ≠ κ, (∀ l, b.proc τ l = .empty) ∨ ∃ u, G.view M = G.global τ u ∧ ∀ l ∉ G.C, (b.proc τ l).v3 u = some M) :
    e.Consented := by
  have all : ∀ τ u, (∀ l ∉ G.C, (e.s.proc τ l).v3 u = some M) →
      G.N - 2 * G.f ≤ #{l | l ∉ G.C ∧ (e.s.proc τ l).v3 u = some e.F.M} := fun τ u c => by
    refine le_trans ?_ (card_le_card (s := G.Cᶜ) fun l hl => mem_filter.2 ⟨mem_univ _, mem_compl.1 hl, ?_⟩)
    · rw [card_honest hG]; omega
    · rw [h.block]; exact c l (mem_compl.1 hl)
  rcases hs : served e.a e.s e.F with _ | τ
  · obtain ⟨m, hm⟩ := hG.some_honest e.F.who.injective
    obtain ⟨_, _, -, -, e1, -⟩ := h.out
    refine absurd (decide_eq_true ⟨m, hm, keyOf v, keyAt g e.a κ π (keyOf v), tabAt g e.a κ π entries, ?_, ?_⟩)
      (List.find?_eq_none.1 hs κ (List.mem_finRange κ))
    · rw [h.was.proc _ hm]; rfl
    · rw [e1]; rfl
  have hτ : Serves e.a e.s e.F τ := by
    have := List.find?_some hs
    exact of_decide_eq_true this
  by_cases c : τ = κ
  · subst c; exact ⟨τ, hs, v, by rw [h.block, hM], all τ v fun l hl => h.voted hl⟩
  rcases hb τ c with e0 | ⟨u, hu, e0⟩
  · obtain ⟨m, -, k, t, -, hk, -⟩ := hτ
    rw [h.was.other τ c, e0] at hk
    cases hk
  · exact ⟨τ, hs, u, by rw [h.block, hu], all τ u fun l hl => by rw [h.was.other τ c]; exact e0 l hl⟩
/-- With lots that are 0, the output passes. -/
theorem Ended.passed (hG : G.Fit) (h0 : G.share = .pure 0) (h1 : G.nonce = .pure 0) (ho : Outline π) (hs : Correct G.Γ)
    (hA : Answers G.Γ) (hc : ∀ tab : Dig, G.covers (List.ofFn tab ++ G.terms κ (keyOf v)) (G.view M))
    (h : Ended g κ π entries v M n 0 who bad b e) : e.Passed := by
  obtain ⟨k, σ, hk, hpub, e1, e2⟩ := h.out
  have hl : ∀ x, lotAt g κ x = 0 := fun x => lot_zero hG.1 g x (by rw [h0, h1, ite_self])
  have hpk : pkAt g e.a κ π v = PK.of e.a 0 := congrArg (PK.of e.a) (key_zero hG.1 h0 ho g e.a _)
  obtain ⟨m, hm⟩ := hG.1.some_honest e.F.who.injective
  refine ⟨passes_ok h.ok (fun i hi => ?_) ?_ ?_ ?_, m, hm, h.vouched _ hm⟩
  · have hwho : e.F.who = who := by rw [e1]
    have hvo : e.F.vouches i = (σ (who i)).getD bad := by rw [e1]
    rw [hwho] at hi ⊢
    obtain ⟨s, hs'⟩ := Option.ne_none_iff_exists'.1 fun e0 : σ (who i) = none => hA _ _ _ (e0 ▸ e2 _ hi)
    rw [hvo, hs', hpub]
    exact hs _ _ (hk _) _ s (hs' ▸ e2 _ hi)
  · rw [e1]
    have hz : zAt g e.a κ π entries v M n 0 = 0 := by
      rw [z_eq g e.a κ hG.1 hG.2.1 ho]
      simp only [hl, Prod.fst_zero, sum_const_zero, rot, scale_zero, add_zero, modq_zero]
    have hsig : sigAt g e.a κ π entries v M n 0 =
        zeroAt (fun x => g (.h x)) e.a (Core.formatted (saltAt g e.a κ π entries v M) M) := by
      rw [sigAt, hz, ctAt, hpk, zeroAt]
      refine congrArg _ (funext fun i => decide_eq_false fun c => c ?_)
      exact (highBits_form _ i).trans (congrFun (ShortLived.Witness.w1At_zero e.a [] _) i)
    dsimp only
    rw [hsig, hpk]
    exact accepts_zero (fun _ => rfl) _ _
  · rw [e1]; exact hc _
  · rw [e1]; rfl
end Ended

/-! ## The claims -/
theorem two_sessions : TwoSessions := by
  intro G hG κ κ' π entries v v' M M' who bad hκ ho he hv hv' hM hM'
  obtain ⟨⟨n, w1⟩, hv⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨⟨n', w1'⟩, hv'⟩ := Option.isSome_iff_exists.1 hv'
  refine ⟨twice_hash, twice_other, sure_of fun g e h => ?_⟩
  obtain ⟨b, hb, h⟩ := twice_ends hG hκ ho he hv hv' hM hM' g h
  exact ⟨h.block, fun l hl => ⟨h.voted hl, h.before hκ hb hl⟩, h.no_forgery hG hM⟩
theorem twice_consented (hG : G.Valid) (hκ : κ ≠ κ') (ho : Outline π) (he : π.Entries entries) (hv : (entries v).isSome)
    (hv' : (entries v').isSome) (hM : G.view M = G.global κ v) (hM' : G.view M = G.global κ' v') :
    chance (twice κ' v' M κ π entries v M who bad) Ending.Consented = 1 := by
  obtain ⟨⟨n, w1⟩, hv⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨⟨n', w1'⟩, hv'⟩ := Option.isSome_iff_exists.1 hv'
  refine sure_of fun g e h => ?_
  obtain ⟨b, hb, h⟩ := twice_ends hG hκ ho he hv hv' hM hM' g h
  refine h.consented hG hM fun τ _ => ?_
  by_cases c : τ = κ'
  · subst c
    exact .inr ⟨v', hM', fun l hl => by rw [hb.proc l hl]; exact update_self (f := fun _ => none) ..⟩
  · exact .inl (hb.other τ c)
theorem votes_lose (hc : VotesCarry) : VotesLose := by
  intro G hG κ π entries v M who bad ho he hv hM
  refine ⟨?_, fun κ' v' hκ hv' hM' => ?_⟩
  · obtain ⟨⟨n, w1⟩, hv⟩ := Option.isSome_iff_exists.1 hv
    have h1 : chance (coordinator κ π entries v M who bad) Ending.Consented = 1 := sure_of fun g e h =>
      (once_ends hG.1 ho he hv hM g h).consented hG.1 hM fun _ _ => .inl fun _ => rfl
    have h2 := hc G hG _ _ _ (coordinator_hash κ π entries v M who bad) (coordinator_other κ π entries v M who bad)
    rw [h1] at h2
    exact ⟨h1, by linarith⟩
  · have h1 := twice_consented (who := who) (bad := bad) hG.1 hκ ho he hv hv' hM hM'
    have h2 := hc G hG (twice κ' v' M κ π entries v M who bad) _ _ twice_hash twice_other
    rw [h1] at h2
    exact ⟨h1, by linarith⟩

theorem zeroTwo_valid : zeroTwo.Valid := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11⟩ :=
    design_valid (U := 2) (K := 1) (pre := []) (first := fun _ => 0) le_rfl
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun a => ?_, a11⟩
  show (unif RangeKeys.Sampler.Blocks).map (fun _ => (0 : Pair)) = if a.val < keyLots 1 then PMF.pure 0 else PMF.pure 0
  rw [ite_self]; exact map_zero_blocks
theorem zeroTwo_fit : zeroTwo.Fit := by
  obtain ⟨-, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c, d⟩ := (joined_fit 2 1 [] (fun _ => 0) le_rfl).1
  exact ⟨zeroTwo_valid, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c, d⟩
theorem zeroTwo_loss : lossDeal zeroTwo (2 * zeroTwo.K * zeroTwo.D + zeroTwo.N + 10 +
    2 * zeroTwo.N * (zeroTwo.N + zeroTwo.K + 8) * zeroTwo.perMove) ≤ 1 / 2 ^ 200 := by
  have hc : Nat.choose (25 - 8) (8 + 2) = 19448 := by norm_num [Nat.choose]
  have hf : zeroTwo.f = 8 := design_f (U := 2) (K := 1) (pre := []) (first := fun _ => 0)
  have hD : zeroTwo.D = 9 := design_D (U := 2) (K := 1) (pre := []) (first := fun _ => 0)
  have hL : zeroTwo.Λ = 433 := rfl
  have hV : zeroTwo.V = 1 * 1024 := rfl
  have hr : zeroTwo.reps = 16 := rfl
  have hU : zeroTwo.U = 2 := rfl
  have hK : zeroTwo.K = 1 := rfl
  have hN : zeroTwo.N = 25 := rfl
  have hq : (Common.q : ℝ) = 8380417 := by norm_num [Common.q]
  unfold lossDeal Setting.perMove
  rw [hV, hD, hf, hN, hL, hr, hU, hK, hc, hq]
  norm_num
/-- The run of two sessions in `zeroTwo`, under any values of the oracles. -/
theorem zeroTwo_run : ∃ (π : Plan zeroTwo) (ent : Entries zeroTwo) (v : Fin zeroTwo.V) (who : Fin zeroTwo.D ↪ Party zeroTwo),
    Outline π ∧ π.Entries ent ∧ ent v = some (v, 0) ∧
    (∃ M M', M ≠ M' ∧ ∀ κ, zeroTwo.view M = zeroTwo.global κ v ∧ zeroTwo.view M' = zeroTwo.global κ v) ∧
    ∀ κ κ' M M', κ ≠ κ' → zeroTwo.view M = zeroTwo.global κ v → zeroTwo.view M' = zeroTwo.global κ' v →
      ∀ g, ∀ e ∈ (fixed g (game (twice κ' v M' κ π ent v M who none))).support, e.Passed ∧ e.F.M = M ∧
        ∀ l ∉ zeroTwo.C, (e.s.proc κ l).v3 v = some M ∧ (e.s.proc κ' l).v3 v = some M' := by
  obtain ⟨π, ho, hsz⟩ := outline_of zeroTwo zeroTwo_valid (show 1 ≤ keyLots 1 by decide) (show 1 ≤ keptLots 1 by decide)
    (show keyLots 1 + keptLots 1 ≤ keyLots 1 + keptLots 1 + 48 by omega)
  let v : Fin zeroTwo.V := ⟨0, show 0 < 1 * 1024 by norm_num⟩
  have hg : ∀ κ, zeroTwo.global κ v = 0 := fun _ => by
    show 0 * _ + 0 = 0
    rw [Nat.zero_mul]
  obtain ⟨who⟩ : Nonempty (Fin zeroTwo.D ↪ Party zeroTwo) := ⟨firstNine (U := 2) (K := 1) (pre := []) (first := fun _ => 0)⟩
  have hview : ∀ M, zeroTwo.view M = numOf (M.take 8).reverse := fun _ => rfl
  have h1 : zeroTwo.view (M0 ++ [0]) = 0 := by rw [hview]; decide
  have he := entries_first π hsz (0 : Vec 6 (ZMod 16))
  generalize hent : (fun u : Fin zeroTwo.V => if u.val = 0 then some (u, (0 : Vec 6 (ZMod 16))) else none) = ent at he
  have hv : ent v = some (v, 0) := by rw [← hent]; rfl
  refine ⟨π, ent, v, who, ho, he, hv, ⟨M0, M0 ++ [0], by decide, fun κ => ⟨numOf_M0.trans (hg κ).symm, h1.trans (hg κ).symm⟩⟩,
    fun κ κ' M M' hκ hM hM' g e h => ?_⟩
  have cov : ∀ tab : Dig, zeroTwo.covers (List.ofFn tab ++ zeroTwo.terms κ (keyOf v)) (zeroTwo.view M) := fun tab => by
    have hk : (keyOf v).val < 1 := (keyOf v).isLt
    rw [hM, hg]
    show 0 / row8.L = numOf ((List.ofFn tab ++ bytesOf (0 + (keyOf v).val)).drop 64)
    rw [List.drop_left' List.length_ofFn, numOf_bytesOf, Nat.zero_div]
    omega
  obtain ⟨b, hb, h⟩ := twice_ends zeroTwo_valid hκ ho he hv hv hM hM' g h
  exact ⟨h.passed zeroTwo_fit rfl rfl ho preimage_correct preimage_answers cov, h.block,
    fun l hl => ⟨h.voted hl, h.before hκ hb hl⟩⟩
theorem shared_view (hc : VotesCarry) (hp : PassCarries) : SharedView := by
  obtain ⟨π, ent, v, who, ho, he, hv, blocks, ends⟩ := zeroTwo_run
  have hf : zeroTwo.f = 8 := design_f (U := 2) (K := 1) (pre := []) (first := fun _ => 0)
  refine ⟨zeroTwo_fit, ?_, π, ent, v, who, none, blocks, fun κ κ' M M' hκ hM hM' => ?_⟩
  · rw [card_honest zeroTwo_valid, hf]; rfl
  have loss := zeroTwo_loss
  refine ⟨sure_of (ends κ κ' M M' hκ hM hM'), ?_, fun e => ?_⟩
  · have h1 : chance (twice κ' v M' κ π ent v M who none) Ending.Passed = 1 := sure_of fun g e h =>
      (ends κ κ' M M' hκ hM hM' g e h).1
    have h2 := hp zeroTwo zeroTwo_fit (twice κ' v M' κ π ent v M who none) _ _ twice_hash twice_other
    rw [h1] at h2
    linarith
  · subst e
    exact (((votes_lose hc zeroTwo zeroTwo_fit κ π ent v M' who none ho he (by rw [hv]; rfl) hM).2 κ' v hκ
      (by rw [hv]; rfl) hM').2).trans loss
end Freshet.Dealing.Witness.Coordinator
