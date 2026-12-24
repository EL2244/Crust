import Selection.Spec.ThresholdToy
import Selection.Proof.Compose.Main
import Selection.Proof.Threshold.Checks
import Selection.Proof.Single.All
/-! The protocol for the small scheme, and a forger that guesses a MAC. -/
namespace Selection.Protocol
open Faest Selection.Thr Scheme
open Faest.Prog hiding pure bind
variable {G : Protocol} {α : Type}

theorem ex_of_all {O : Sig} (H) {P : α → Prop} {p : Prog O α} (h : All P p) {U c} (e : ∀ a, P a → U a = c) : ex H p U = c := by
  induction p with
  | pure a => exact e a h
  | unif n k ih => rw [ex_unif, avg_congr fun i => ih i (h i), avg_const]
  | query q k ih => exact ih _ (h _)

/-- If the digests do not collide on the messages that occur, the finder fails. -/
theorem no_collision (hG : G.Valid) (F) {good : Bits → Prop} {A : G.Forger}
    (h : All (fun o => ∀ m ∈ o.2.1.1 :: o.2.2.hashed, good m) (G.play A))
    (inj : ∀ pk m m', good m → good m' → muOf F m = muOf F m' ∨ digestOf F pk m = digestOf F pk m' → m = m') :
    G.S.probWith F (G.crGame (G.collisionFinder A)) = 0 := by
  have both (pk l f) := ex_val F (det_mapList (fun m => det_bind (det_others (hG.mu_det m)) fun μ =>
    det_bind (det_others (hG.digest_det pk m)) (f := fun Y => .pure (m, μ, Y)) fun _ => trivial) l) f
  simp only [probWith_eq, crGame, collisionFinder, withRandom, bind_eq, pure_eq, ex_bind, ex_pure, both, val_mapList, val_bind,
    val_pure, ex_mu F hG, ex_digest F hG]
  refine ex_of_all F (h.simulate _ _) fun r hr => ind_false ?_
  simp only [List.map_map, Function.comp_def]
  generalize hf : Option.or _ _ = hit
  have found := (either_key (muOf F) (digestOf F r.1.1) _ hf).2
  cases hit with
  | none => simp
  | some x =>
    obtain ⟨ma, mb, ne, e⟩ := found x.1 x.2 rfl
    exact absurd (inj _ _ _ (hr _ ma) (hr _ mb) e) ne

def msgOf : Call G → Option Bits
  | .sign msg | .round1 _ _ _ msg _ | .round2 _ _ msg .. => some msg
  | _ => none

theorem hashed_step {good : Bits → Prop} (pk w) (q : Call G) (hq : ∀ m, msgOf q = some m → good m) (s : State G)
    (hs : ∀ m ∈ s.hashed, good m) : All (fun r => ∀ m ∈ r.2.hashed, good m) (G.oracles pk w q s) := by
  cases q <;> simp only [oracles, bind_eq, pure_eq]
  case fn => exact fun _ => hs
  all_goals repeat' first
    | exact hs
    | exact List.forall_mem_cons.2 ⟨hq _ rfl, hs⟩
    | (with_reducible refine all_then fun _ => ?_)
    | split

theorem hashed_run {good : Bits → Prop} {bad : Call G → Bool} (hb : ∀ q m, bad q = false → msgOf q = some m → good m)
    (pk w) {B : Prog G.Api α} (hB : B.AtMost bad 0) (s : State G) (hs : ∀ m ∈ s.hashed, good m) :
    All (fun r => ∀ m ∈ r.2.hashed, good m) (B.simulate (G.oracles pk w) s) := by
  induction B generalizing s with
  | pure a => exact hs
  | unif n k ih => exact fun i => ih i (hB i) s hs
  | query q k ih =>
    obtain ⟨h1, h2⟩ := atMost_query.1 hB
    simp only [Nat.zero_sub, ite_self] at h2
    rw [simulate_query]
    exact (hashed_step pk w q (fun m => hb q m (Bool.eq_false_iff.2 fun e => absurd (h1 e) (by omega))) s hs).bind
      fun r hr => ih r.1 (h2 _) _ hr

theorem toy_valid (h kb) : (toy h kb).Valid :=
  ((Sanity.instanceHolds (Toy.scheme 128 h 2 0 0) (fun m => pure m) (toy h kb).digest kb rfl (fun _ => trivial)
    fun _ _ => trivial).1 3 2 [2] (by decide) rfl).1

theorem halves {m m' : Bits} (h : m.length = 256) (h' : m'.length = 256) (a : ofBits 128 m = ofBits 128 m')
    (b : ofBits 128 (m.drop 128) = ofBits 128 (m'.drop 128)) : m = m' := by
  rw [← List.take_append_drop 128 m, ← List.take_append_drop 128 m', ← toBits_ofBits_take (by omega), a,
    toBits_ofBits_take (by omega), ← toBits_ofBits (n := 128) (l := m.drop 128) (by simp [h]), b,
    toBits_ofBits (by simp [h'])]

theorem toyThreshold : ToyThreshold := by
  intro h kb hh G B q A hA hq hO hL
  have hG : G.Valid := toy_valid h kb
  have cr (F) : G.S.probWith F (G.crGame (G.collisionFinder A)) = 0 := by
    refine no_collision hG F (good := (·.length = 256)) (all_then fun kp => ?_) fun pk m m' a b e => ?_
    · simp only [A, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind']
      refine (hashed_run (bad := Call.otherLength) (fun q m a b => ?_) _ _ hL {} nofun).bind fun r hr =>
        List.forall_mem_cons.2 ⟨by simp [toBits], hr⟩
      cases q <;> cases b <;> simpa [Call.otherLength] using a
    · rcases e with e | e
      · exact e
      · have e : (#v[⟨ofBits 128 m⟩, ⟨ofBits 128 (m.drop 128)⟩] : Vector (GF 128) 2) =
          #v[⟨ofBits 128 m'⟩, ⟨ofBits 128 (m'.drop 128)⟩] := e
        simp at e
        exact halves a b e.1 e.2
  have a (o) := Transfer.transfer (S := G.S) (f := o) [(1, G.withRandom (G.experiment A)), (-1, G.S.preGame (G.reduction A))]
    (ε := (q.round2 : Rat) / 2 ^ 128) fun F => by
      have := random_bound hG (Nat.lt_succ_self 1) F fun pk => (hA pk).2.2.2.2
      rw [cr] at this
      simp only [lsum_cons, lsum_nil]
      grind
  have other : Bounded (fun x : G.S.Query => !x.isHash) A { q with fn := 0 } := fun pk => ⟨AtMost.map hO _, (hA pk).2⟩
  have chal (pub a μ) : (G.S.challenge pub a μ).AtMost (fun x : G.S.Query => !x.isHash) 0 := fun _ => trivial
  have b := Single.toyHidden h hh (G.reduction A) (q.fn + 1) (fun pk =>
    ⟨(reductionHashCalls G A q hA pk).mono (by show _ + (0 + 1) * _ ≤ _; omega),
      ((reductionCalls G _ A _ _ (Bounded.none hA) hold_none).1 pk).1.mono hq⟩)
    (cost_iff.1 (Cost.weaken ((reduction_cost (mu := 0) (d := 0) (en := 0) other (fun _ => trivial) (fun _ _ => trivial) chal
      (fun _ _ _ _ _ => trivial) 0 ()).le (by simp)) fun x => by cases x <;> exact Nat.le_refl _))
  have c := avg_le_add (ε := (q.round2 : Rat) / 2 ^ 128)
    (f := fun t => G.S.probROM (Single.affine t) (G.withRandom (G.experiment A)))
    (g := fun t => G.S.probROM (Single.affine t) (G.S.preGame (G.reduction A))) fun t => by
      have := a (Single.affine t)
      simp only [lsum_cons, lsum_nil] at this
      grind
  rw [Single.mean_eq] at b ⊢
  rw [Rat.natCast_add] at b
  grind

theorem toyCorrect : ToyCorrect := fun h kb w E => ⟨toy_valid h kb, fun _ _ _ _ _ _ _ e => by simp [Call.otherLength, e], fun F hF msg => by
  have := Single.fix_signer_wins (lam := 128) (h := h) (k := 2) (d := 0) (γ := 0) hF msg
  have e : Sanity.correct (toy h kb) msg = (Toy.signer msg ()).bind fun o => (Toy.scheme 128 h 2 0 0).check () o.1 o.2 := by
    simp only [Sanity.correct, Toy.signer, sign, bind_eq, pure_eq, bind_assoc', pure_bind', others, lift_pure]
  rw [probWith_eq, e]
  exact (expect_congr_on this fun _ => ind_true).trans (expect_const _ _)⟩

theorem ex_smul {O : Sig} (H) (p : Prog O α) (c : Rat) (U) : (ex H p fun a => c * U a) = c * ex H p U := expect_mul_left ..

theorem guessedMacWins : GuessedMacWins := by
  intro G hG ht hc hk F name i msg default hd A
  have hw : Sid.wellFormed (G := G) ⟨name, [i]⟩ = true := by simp [Sid.wellFormed, ht]
  have zero (pk μ) (b : Bool → Bool) (hb : b false = false) : ex F (G.S.check pk μ default) (fun ok => ind (b ok = true)) = 0 := by
    refine Rat.le_antisymm ?_ ?_
    · rw [← hd pk μ, probWith_eq]
      exact ex_mono _ _ fun ok => ind_mono fun e => by cases ok; exact hb.symm.trans e; rfl
    · rw [← ex_const F (G.S.check pk μ default) 0]
      exact ex_mono _ _ fun _ => ind_nonneg _
  refine ⟨?_, ?_, no_collision hG F (good := (· = msg)) (all_then fun kp => ?_) fun _ _ _ a b _ => a.trans b.symm⟩
  · have loc {β} (pk w) (p : Prog G.S.All β) (s) := sim_locally (h := G.oracles pk w) (fun _ _ => rfl) p s
    simp only [probWith_eq, ex_withRandom, experiment, play, A, macGuesser, bind_eq, pure_eq, X_bind, X_pure,
      X_call F passes_ideal, simulate_query, oracles, hw, hc, List.lookup_nil, Option.isSome_none, Bool.false_eq_true,
      not_true_eq_false, or_self, ite_false, List.not_mem_nil, not_false_eq_true, decide_true, List.filter_cons_of_pos,
      List.filter_nil, expandAll, X_query, idealPrf, ex_bind, ex_pure, ex_lazily F samples_coins, once, maskedShares, share_eq,
      X_samples _ _ (((Faest.Thr.samples_random _).vec _).vec _), List.lookup_cons_self, List.mem_singleton, ex_digest F hG]
    rw [ex_correct hG, Rat.div_def, Rat.mul_comm, ← ex_smul]
    refine congrArg _ (funext fun kp => ?_)
    refine (avg_congr (g := fun b : Coins G => ind (0 = G.mac b zeros (digestOf F kp.1 msg)) * ex F (G.sign kp.1 kp.2 msg)
      fun x => ex F (G.S.check kp.1 (muOf F msg) x) fun b => ind (b = true)) fun b => ?_).trans ?_
    · rw [ex_sign hG, ← ex_smul]
      refine congrArg _ (funext fun ⟨pub, a, x⟩ => (avg_congr fun _ => (avg_congr fun r => ?_).trans (avg_const _)).trans
        (avg_const _))
      obtain rfl : a = zeros := vext fun j => absurd j.isLt (by omega)
      have e : G.shareOf x r i = x := vext fun c => by
        rw [shareOf, get_ofFn, show GF.sumOver _ = _ from Faest.Thr.Shamir.sumL_zero fun d _ => absurd d.isLt (by omega), GF.add_zero]
      have lin (ch) : List.zipWith (· + ·) (G.S.phi ch (plus x b.p)) (G.S.phi ch b.p) = G.S.phi ch x := by
        simp only [phi_eq, List.zipWith_map, List.zipWith_self, (linear_ip _).plus, add_twice]
      simp only [Fin.getElem_fin, Vector.getElem_set_self, List.map_cons, List.map_nil, Sanity.entry, List.idxOf_cons_self,
        List.getD_cons_zero, e]
      by_cases m : 0 = G.mac b zeros (digestOf F kp.1 msg)
      · rw [ite_eq_right (not_not_intro m), ind_true m, Rat.one_mul]
        simp only [X_bind, X_pure, X_call F passes_ideal, ex_mu F hG, ex_challenge, Sanity.locally, simulate_bind, loc,
          simulate_pure, lin, ex_fin]
        exact congrArg _ (funext fun σ => ex_wins hG rfl rfl rfl _)
      · rw [ite_eq_left m, ind_false m, Rat.zero_mul]
        simp only [X_pure, simulate_pure]
        exact (ex_wins hG rfl rfl rfl _).trans (zero _ _ id rfl)
    · rw [avg_mul_right, ← avg_bij mkCoins mkCoins_inj mkCoins_surj]
      simp only [avg_prod, mkCoins, mac, avg_const]
      rw [avg_congr fun δ => (avg_congr fun β => ?_).trans (avg_ind_eq (ip δ ((zeros : G.S.Hidden) ++ digestOf F kp.1 msg))), avg_const]
      · simp [Rat.div_def]
      · exact congrArg ind (propext (eq_comm.trans GF.add_eq_zero_iff))
  · have still {β} {p : (S : Sig) → Prog S β} [Enum β] (hp : Faest.Thr.Samples p) {γ} {k : β → Prog G.TicketApi γ} {t P}
        (h : ∀ x, All P ((k x).simulate G.inner t)) : All P (((p _).bind k).simulate G.inner t) := by
      rw [simulate_bind, hp.simulate, bind_assoc']; exact all_then h
    have e1 (pk sid given s) : All (·.2.issued = []) ((G.outer pk (.presign sid given) s).simulate G.inner {}) := by
      simp only [outer, maskedShares, share_eq, bind_eq, pure_eq, bind_assoc', pure_bind']
      split
      · rfl
      · exact fun _ => still (samples_coins.vec _) fun _ => still (((Faest.Thr.samples_random _).vec _).vec _) fun _ =>
          still (((Faest.Thr.samples_random _).vec _).vec _) fun _ => rfl
    have e2 (pk sid a m s) {t : Inner G} (h : t.issued = []) :
        All (·.1.1 = none) ((G.outer pk (.round2 sid i msg a m) s).simulate G.inner t) := by
      simp only [outer, bind_eq, pure_eq]
      split
      · rfl
      split
      · rfl
      rw [simulate_bind, sim_inner, bind_assoc']
      refine all_then fun _ => ?_
      simp only [pure_bind', simulate_query, inner, h, List.lookup_nil, Option.bind_none, pure_eq]
      rfl
    have out (pk) : All (·.2 = default) (G.reduction A pk) := by
      refine All.bind (P := fun r : ((Bits × G.S.Signature) × Outer G) × Inner G => r.1.1.2 = default) ?_
        fun _ h => all_then fun _ => h
      simp only [A, macGuesser, simulate_query, simulate_bind]
      refine (e1 ..).bind fun ⟨⟨r, s⟩, t⟩ h => ?_
      cases r with
      | none => rfl
      | some b =>
        simp only [simulate_query, simulate_bind]
        refine (e2 _ _ _ _ _ h).bind fun ⟨⟨r, s⟩, t⟩ h => ?_
        cases h; rfl
    simp only [probWith_eq, preGame, bind_eq, pure_eq, ex_bind, ex_pure]
    rw [← ex_const F (G.S.others G.S.gen) 0]
    refine congrArg _ (funext fun kp => ex_of_all F ((out kp.1).simulate _ _) fun r h => ?_)
    rw [h]
    exact zero _ _ (· && _) rfl
  · refine All.bind (p := (A kp.1).simulate _ _) (P := fun r => r.1.1 = msg ∧ ∀ m ∈ r.2.hashed, m = msg) (All.and ?_ ?_)
      fun r hr => List.forall_mem_cons.2 hr
    · refine All.simulate (P := fun o : Bits × G.S.Signature => o.1 = msg) ?_ _ _
      intro r
      cases r with
      | none => rfl
      | some b =>
        intro r
        cases r with
        | none => rfl
        | some y => exact all_then fun _ => all_then fun _ => all_then fun _ => rfl
    · refine hashed_run (bad := fun q => (msgOf q).any (· != msg)) (fun q m a b => by simpa [b] using a) _ _ ?_ {} nofun
      have loc {β} (p : Prog G.S.All β) : (Sanity.locally G p).AtMost (fun q => (msgOf q).any (· != msg)) 0 :=
        atMost_lift_zero (S := G.S.All) (g := fun q => ask (S := G.Api) (.fn q))
          (fun q => Count.query0 (k := .pure) rfl fun _ => trivial) _
      refine Count.query0 rfl fun r => ?_
      cases r with
      | none => trivial
      | some b =>
        refine Count.query0 (by simp [msgOf]) fun r => ?_
        cases r with
        | none => trivial
        | some y => exact Count.bind0 (loc _) fun _ => Count.bind0 (loc _) fun _ => (loc _).map _

theorem guessedMacInstance : GuessedMacInstance := fun h w =>
  ⟨⟨(toy_valid h 0).1, (toy_valid h 0).2, fun i j _ => Subsingleton.elim (α := Fin 1) i j,
    fun _ => (by decide : (1 : GF 128) ≠ 0), fun _ => trivial, fun _ _ => trivial⟩, fun F hF => ⟨fun _ μ => by
      rw [probWith_eq]
      refine (congrArg (expect · _) (Single.fix_check (lam := 128) (h := h) (k := 0) (d := 0) (γ := 0) F μ 1 #v[] 0)).trans
        (ind_false fun e => ?_)
      rw [hF] at e
      exact absurd (of_decide_eq_true e) (by decide : (0 : GF 128) ≠ 1), fun msg => by
    have := Single.fix_signer_wins (lam := 128) (h := h) (k := 0) (d := 0) (γ := 0) hF msg
    rw [probWith_eq]
    refine Eq.trans ?_ ((expect_congr_on this fun _ => ind_true).trans (expect_const _ _))
    simp only [Sanity.correct, Toy.signer, sign, bind_eq, pure_eq, bind_assoc', pure_bind', others, lift_pure]
    rfl⟩⟩

end Selection.Protocol
