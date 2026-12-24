import Sylvanite.Witness.MoreSimGames
import Sylvanite.Witness.ClientFinal
import Sylvanite.Proof.Math.Final.LawsLast
/-!
Exact simulation fails for clients that accept a shifted reply, and every simulation fails for clients that lose request
privacy.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open ENNReal

namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme
open _root_.Sylvanite.Comp hiding pure
variable {S : Suite} {Z : Seeding S} {W : S.Codec} {Q : Type} {R : Q → Type} {Leak : Type}

open Classical in
/-- Output `i` is the hash of the shifted symbol, which is not the value of Evaluate. -/
noncomputable def seesShift (eo : S.H.Out → Final.Bytes) (tag : S.H.Tag) (xs : S.Inputs)
    (δ : Fin S.P.nMain → S.P.F) (i : Fin S.P.nMain) (sk : S.ServerKey) (y : List Final.Bytes) :
    S.M Bool := do
  let b ← distinct tag xs δ i sk
  let some h := S.H.toH (← hash (.ht sk.kid tag)) | pure false
  let x ← point sk.kid tag (xs i)
  let a ← hash (.h2 sk.kid tag (xs i) (δ i * S.P.chi (S.P.tagKey sk.coins.k h + x)))
  pure (b && decide (y[i.val]? = some (eo a)))

theorem seesShift_ne {H : ∀ q, S.R q} {eo : S.H.Out → Final.Bytes} (heo : Function.Injective eo)
    (h0 : ∀ o, eo o ≠ []) {tag xs δ i sk y} (e : true ∈ ((seesShift eo tag xs δ i sk y).eval H).support) :
    ∃ a, y[i.val]? = some a ∧ ∀ o, (S.direct sk tag (xs i)).val H = some o → (o.map eo).getD [] ≠ a := by
  obtain ⟨b, eb⟩ := val_distinct H tag xs δ i sk
  simp only [seesShift, eval_bind, eval_of_val eb, PMF.pure_bind, eval_hash] at e
  split at e
  swap; · simp at e
  rename_i h hh
  simp only [eval_bind, eval_point, eval_hash, PMF.pure_bind, pure_def, eval_pure,
    PMF.mem_support_pure_iff, Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨rfl, e⟩ := e
  refine ⟨_, e, fun o ho => ?_⟩
  have hf : (forFin fun j => S.H.toX <$> hash (.h1 sk.kid tag (xs j))).val H =
      some fun j => S.H.toX (H (.inl (.h1 sk.kid tag (xs j)))) := val_forFin fun j => by simp
  simp only [distinct, val_bind, val_hash, Option.bind_some, hh, hf, pure_def, val_pure,
    Option.some.injEq, decide_eq_true_eq] at eb
  simp only [Suite.direct, prf, val_bind, val_hash, Option.bind_some, hh] at ho
  split_ifs at ho
  · obtain rfl := Option.some.inj ho
    exact (h0 _).symm
  · obtain rfl := Option.some.inj ho
    exact fun c => (of_decide_eq_true (Option.some.inj eb)).2 (heo c).symm

section
variable {T : ∀ q, Z.R q} {C : Scheme Q R Leak} {H : ∀ q, R q} {eo : S.H.Out → Final.Bytes} {D fin}
  {g : ∀ q, Comp Q R (Z.R q)} (hg : ∀ q, (g q).eval H = PMF.pure (T q))
  (hZ : Z.Supported) (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax)
  (hreq : Function.Injective W.req) (heo : Function.Injective eo) (h0 : ∀ o, eo o ≠ [])
  {tag : S.H.Tag} {δ : Fin S.P.nMain → S.P.F} {i : Fin S.P.nMain}
  {Γ : Type} [Fintype Γ] [Nonempty Γ] {pat : Γ → Fin S.P.nGrp → S.P.F}
  {gen : Z.M (Option S.ServerKey)} (hgen : ∀ sk, some sk ∈ (gen.eval T).support → Made T id sk)
include hg hZ hN hB hreq heo h0 hgen

/-- **Exact simulation fails**: real clients output the hash of a shifted symbol with probability at least `1 / |Γ|` times
that of a complete session in which `distinct` holds, and simulated clients never do. -/
theorem exactSim_won (L : Runs Z W C H T eo S.checkKey D fin) {fits} (ha : Accepts fin δ fits)
    (hpat : ∀ t, ∃ g, fits (Z.sel t) (pat g))
    (hfn : ∀ sk ref x, Made T id sk →
      (S.checkKey sk.pk sk.π).val (induced T) = some (some ⟨sk.kid, sk.full⟩) →
      (∃ l ck, (l, some ck) ∈ ((C.validate (W.pk (sk.pk, sk.π)) none).eval H).support) →
      ∃ o, (S.direct sk tag x).val (induced T) = some o ∧
      (C.fn (W.pk (sk.pk, sk.π)) ref (W.tag tag) (W.input x)).eval H = PMF.pure (o.map eo))
    {X : C.ClientSim} (hX : X.Names H) (xs : S.Inputs) :
    let mk := (publish Z W gen).subst g
    let reply := guessing fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g
    let judge := fun sk y => (Z.lift (seesShift eo tag xs δ i sk y)).subst g
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (C.completes mk (W.tag tag) [W.inputs xs]
        fun sk => (Z.lift (distinct tag xs δ i sk)).subst g).eval H true
      ≤ (C.simExp mk (W.tag tag) (W.inputs xs) reply judge).eval H true ∧
    true ∉ (((C.simulated X true).simExp mk (W.tag tag) (W.inputs xs) reply judge).eval H).support := by
  intro mk reply judge
  refine ⟨simExp_ge fun sk pk ck l req s hk hb ho => ?_, simExp_exact hX i fun sk pk ck y hk hj => ?_⟩
  · obtain ⟨-, -, r, h, x, t, γ, rfl, hh, hx, hγ, hd, hs⟩ := session_facts hg hZ hN hB hgen L hk hb
    rw [eval_subst_of _ _ _ hg, eval_lift] at ho
    obtain ⟨hz, hne⟩ := of_distinct ho hh hx
    obtain ⟨b, hb⟩ := hpat t
    obtain ⟨o, e1, e2⟩ := ha sk.kid tag xs r.ct (Z.sel t) _ _ x γ hb hz hγ (induced T)
    refine ⟨b, fun resp hr res hres => ?_⟩
    obtain rfl := mem_cheat hg hreq (by rw [hd]; exact e1) hr
    refine ⟨_, L.finalize _ _ _ _ hs e2 _ hres, ?_⟩
    obtain ⟨b₀, e₀⟩ := val_distinct (induced T) tag xs δ i sk
    obtain rfl : true = b₀ := by simpa [eval_of_val e₀] using ho
    rw [eval_subst_of _ _ _ hg, eval_lift]
    simp [seesShift, eval_of_val e₀, hh, eval_point, ← (hx i).1]
  · obtain ⟨h1, l', h2⟩ := mem_loaded hk
    rw [eval_subst_of _ _ _ hg] at h1
    obtain ⟨h3, rfl⟩ := mem_publish h1
    have m := hgen _ h3
    rw [eval_subst_of _ _ _ hg, eval_lift] at hj
    obtain ⟨a, ha, hn⟩ := seesShift_ne heo h0 hj
    refine ⟨a, ha, fun x hx v hv => ?_⟩
    obtain rfl : W.input (xs i) = x := by simpa [Codec.inputs] using hx
    obtain ⟨o, e, e'⟩ := hfn sk (C.cref ck) (xs i) m
      (m.checkKey (L.validate _ _ _ _ h2) ▸ L.validate _ _ _ _ h2) ⟨_, _, h2⟩
    rw [e', PMF.mem_support_pure_iff] at hv
    exact hv ▸ hn o e
end

theorem qb_seesShift (eo tag xs δ i sk y) :
    (Z.lift (seesShift eo tag xs δ i sk y)).QBound (3 * (S.P.nMain + 6)) := by
  refine BW.qb_lift (.bind' (n := S.P.nMain + 3) (m := 3) ?_ (fun _ => ?_) (by omega))
  · refine .bind' (m := S.P.nMain + 2) (Cost.ask _) (fun _ => ?_) (by omega)
    dsimp only; split
    · exact .bind (BW.qb_forFin fun _ => (Cost.ask _).map _) fun _ =>
        .bind' (Cost.ask _) (fun _ => .bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1)) (Nat.le_refl 2)
    · exact .pure _ _
  · refine .bind' (m := 2) (Cost.ask _) (fun _ => ?_) le_rfl
    split
    · exact .bind' ((Cost.ask _).map _) (fun _ => .bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1))
        (Nat.le_refl 2)
    · exact .pure _ _

section
open Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec}
  {Good : P.PkWit → Prop} {β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R}

variable (W Good β) in
/-- For clients that finish with `fin` there is a deviation `δ` at output `i` such that servers with `Few` calls tell them
from every exact simulation that names the function of the key, with advantage at least `c` times the probability of a
complete session in which `distinct` holds. -/
def ExactLost
    (fin : (C.suite N).ClientState → (C.suite N).Response → (C.suite N).M (Option (C.suite N).Outputs))
    (c : ℝ≥0∞) : Prop :=
  let S := scheme W (changed W (C.suite N).checkKey fin id) Good β
  ∃ (δ : Fin P.nMain → P.F) (i : Fin P.nMain), δ i ≠ 1 ∧
  ∀ (M : Model _ _) good, M.Lifts good → ∀ (lim : ℕ∞) tag xs, lim ≠ 0 →
    ∃ A : Env M ℕ Bool, Few A ∧ ∀ X : S.ClientSim, (∀ H, X.Names H) →
      c * M.run (Model.hon (S.completes (oneKey W β) (W.tag tag) [W.inputs xs]
        fun sk => ((C.seeding N).lift (distinct tag xs δ i sk)).subst β.read)) true
        ≤ S.simAdv X true lim A

/-- Simulators that name the function of the key exist, whatever Finalize is. -/
theorem exists_names (T : Setting C N) (fin) : ∃ X : (scheme T.W
    (changed T.W (C.suite N).checkKey fin id) T.Good T.β).ClientSim, ∀ H, X.Names H := by
  let X := T.X₀.lower T.β.lower
  refine ⟨⟨X.St, X.Dev, X.start, X.finish, X.one, X.fn⟩, fun H =>
    ⟨(T.scheme_names H).det, fun pk r l ck h => (T.scheme_names H).full pk r l ck ?_⟩⟩
  have e : (changed T.W (C.suite N).checkKey fin id).validate = (attempts T.W).validate :=
    (congrArg Parties.validate (changed_id T.W) :)
  change _ ∈ (((expect r <$> liftR ((changed T.W (C.suite N).checkKey fin id).validate pk)).subst
    T.β.lower).eval H).support at h
  rwa [e] at h

/-- One of two servers with `Few` calls tells the clients from any simulation,
exact or not: their advantages add up to at least the probability that `done` returns `true`. -/
def SimLost (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ)
    (done : Comp Final.Bytes (RB Final.Bytes Block) Bool) : Prop :=
  ∀ (M : Model _ _) good, M.Lifts good → ∃ A₀ A₁ : Env M ℕ Bool,
    Few A₀ ∧ Few A₁ ∧ ∀ (X : S.ClientSim) exact lim,
      M.run (Model.hon done) true ≤ S.simAdv X exact lim A₀ + S.simAdv X exact lim A₁

theorem simLost_of {S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ} {done} {K : Type}
    {mk : Comp Final.Bytes (RB Final.Bytes Block) (Option (K × Final.Bytes))} {t x₀ x₁ judge a b}
    (hx : SameLengths x₀ x₁) (hm : mk.QBound a) (hj : ∀ k r, (judge k r).QBound b) (hab : a + b ≤ 2 ^ 76)
    (h : ∀ (M : Model _ _) good, M.Lifts good →
      M.run (Model.hon done) true ≤ S.privAdv (atkLook (M := M) mk t x₀ x₁ judge)) : SimLost S done :=
  fun M good hM => ⟨_, _, ⟨(hashes_simLook hm hj).mono hab, calls_simLook ..⟩,
    ⟨(hashes_simLook hm hj).mono hab, calls_simLook ..⟩,
    fun X e lim => (h M good hM).trans (privAdv_le_simAdv S X e lim mk t hx judge)⟩

variable (F : Facts W Good) (hs : Small W β)
include F hs

theorem exactLost {fin} {δ : Fin P.nMain → P.F} {i} (hi : δ i ≠ 1) {fits}
    (ha : Accepts (S := C.suite N) fin δ fits) {Γ : Type} [Fintype Γ] [Nonempty Γ]
    {pat : Γ → Fin P.nGrp → P.F} (hpat : ∀ t, ∃ g, fits ((C.seeding N).sel t) (pat g)) {c}
    (hc : c = (Fintype.card Γ : ℝ≥0∞)⁻¹) : ExactLost W Good β fin c := by
  subst hc
  have ⟨_, _, hB⟩ := F.bounded
  refine ⟨δ, i, hi, fun M good hM lim tag xs hl => ⟨_, ?_, fun X hX => le_simAdv hM (by simp) hl fun O _ =>
    exactSim_won (β.eval_read O) F.sup F.noWrap hB F.req encD_injective
      (fun o e => absurd ((length_encD o).symm.trans (congrArg List.length e)) (by decide)) (made_fullKey F)
      (runs F β O id fun _ _ _ => isSome_checkKey F ..) ha hpat
      (fun sk ref x m hv ⟨_, _, h⟩ => fn_direct F β O _ tag sk ref x m hv (short_of_validate F β O h))
      (hX O) xs⟩⟩
  refine ⟨(hashes_simAnswer (qb_read β hs.card (c := publish _ W (fullKey _)) (hs.full.map _)) (qb_guessing fun _ _ _ => qb_read β hs.card (qb_cheat ..))
    fun _ _ => qb_read β hs.card (qb_seesShift ..)).mono ?_, calls_simAnswer ..⟩
  have := hs.main
  change _ + (_ + _ * (3 * (P.nMain + 6))) ≤ _
  omega

/-- The real Finalize. -/
theorem exactLost_root (i) (hl : 1 < P.l) {Γ : Type} [Fintype Γ] [Nonempty Γ] {guess : Γ → _}
    (hc : Covers (C.seeding N) i guess) {c} (e : c = (Fintype.card Γ : ℝ≥0∞)⁻¹) :
    ExactLost W Good β (C.suite N).finalize c := by
  obtain ⟨u, hu, h1⟩ := exists_root P hl
  exact exactLost F hs (δ := devAt i u) (i := i)
    (fun e => h1 ((devAt_self (P := P) i u).symm.trans e)) (accepts_finalize (devAt_pow i hu))
    (pat := fun g => P.fold (shifts (devAt i u) (guess g)))
    (fun t => (hc u t).imp fun g e => congrArg P.fold e) e

/-- A client that ignores the check value. -/
theorem exactLost_noCheck (hl : 1 < P.l) : ExactLost W Good β finalizeNoCheck 1 := by
  obtain ⟨u, hu, h1⟩ := exists_root P hl
  exact exactLost F hs (δ := fun _ => u) (i := ⟨0, C.hmain⟩) h1 (accepts_noCheck fun _ => hu)
    (Γ := Unit) (pat := fun _ => 1) (fun _ => ⟨(), trivial⟩) (by simp)

variable (tag : (C.suite N).H.Tag) {x₀ x₁ : (C.suite N).Inputs}
  (hx : SameLengths (W.inputs x₀) (W.inputs x₁))
include hx

/-- Clients that use a constant for the key id. -/
theorem simLost_unbound (i κ) :
    let S := scheme W (changed W (checkUnbound κ) (C.suite N).finalize id) Good β
    SimLost S (S.completes ((aimed _ W κ tag (x₁ i)).subst β.read) (W.tag tag) [W.inputs x₁]
      fun _ => ((C.seeding N).lift (apart κ tag (x₀ i) (x₁ i))).subst β.read) :=
  simLost_of hx (qb_read β hs.card (qb_aimed hs.key ..))
    (fun _ _ => qb_read β hs.card (BW.qb_lift (qb_seesZero ..))) (by norm_num)
    fun _ _ hM => priv_witness_unbound F β hM tag i hx κ

/-- Clients that check no key proof, under matrices `mat` for which a ciphertext fixes the point of slot `i`. -/
theorem simLost_unchecked {i mat} (hf : Fixes (S := C.suite N) mat i) :
    let S := scheme W (changed W (checkNothing (S := C.suite N)) (C.suite N).finalize id) Good β
    SimLost S (S.completes ((asClient _ W checkNothing (swapped _ mat)).subst β.read)
      (W.tag tag) [W.inputs x₁]
      fun ck => ((C.seeding N).lift (apart ck.kid tag (x₀ i) (x₁ i))).subst β.read) :=
  simLost_of hx (qb_read β hs.card (qb_asClient (hs.full.map _) qb_checkNothing))
    (fun _ _ => qb_read β hs.card (BW.qb_lift (qb_possible ..))) (by
      have := hs.main
      change _ + _ * (3 * (1 + (P.nMain + 2))) ≤ _
      omega)
    fun _ _ hM => priv_witness_unchecked F β hM tag i hx hf

open Classical in
/-- Clients whose `rnd` is a constant. -/
theorem simLost_replay (r₀) :
    let S := scheme W (changed W (C.suite N).checkKey (C.suite N).finalize fun _ => r₀) Good β
    SimLost S (S.completes ((asClient _ W (C.suite N).checkKey (Option.map (fun k => (k.pk, k.π)) <$>
        fullKey _)).subst β.read) (W.tag tag) [W.inputs x₁] fun ck => (do
      let a ← replay _ W r₀ tag ck x₀
      let b ← replay _ W r₀ tag ck x₁
      pure (decide (a ≠ b))).subst β.read) :=
  simLost_of hx (qb_read β hs.card (qb_asClient (hs.full.map _) hs.check))
    (fun _ _ => qb_read β hs.card ((hs.blind ..).map _)) (by norm_num)
    fun _ _ hM => priv_witness_replay F β hM tag hx r₀ _
end

end Sylvanite.Witness
