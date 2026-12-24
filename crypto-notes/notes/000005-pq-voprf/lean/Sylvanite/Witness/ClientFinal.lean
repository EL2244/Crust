import Sylvanite.Witness.ClientWins
import Sylvanite.Witness.ClientAlgebra
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Protocol.WireTheorems
import Sylvanite.Spec.Lemmas.Math.Protocol.KeySuites
import Sylvanite.Proof.Math.Protocol.KeyUnique
import Sylvanite.Proof.Math.Protocol.Bytes.WirePrf
import Sylvanite.Proof.Impl.NizkLinkCodec
import Sylvanite.Proof.Math.Live.EndEq
/-!
Attacks on the client games: against the real Finalize by guessing which check slots repeat an output, against clients
that skip the check value or the test `y ^ l = 1`, and against clients that use a constant key id, check no key proof or
use a constant `rnd`. Each wins with a probability bounded from below, and with few queries.
-/
set_option linter.unusedSectionVars false
open ENNReal

namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Bridge
open _root_.Sylvanite.Comp hiding pure
open Function (partialInv Injective)
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)

/-- The parties of the final games with validation `val`, Finalize `fin`, and `ρ rnd` for `rnd`. -/
noncomputable def changed (val : PubKey C.hashes → N.pk.Proof → (C.suite N).M (Option (C.suite N).ClientKey))
    (fin : (C.suite N).ClientState → (C.suite N).Response → (C.suite N).M (Option (C.suite N).Outputs))
    (ρ : Digest → Digest) : Parties C N ℕ :=
  { attempts W with
    validate := fun b => (0, ·) <$> match partialInv W.pk (Final.cut b) with
      | some k => (C.seeding N).lift (val k.1 k.2)
      | none => pure none
    finalize := fun st b => (0, ·) <$> match partialInv W.resp b with
      | some r => (C.seeding N).lift (fin st r)
      | none => pure none
    blind := fun ck t xs rnd => (C.seeding N).wBlind W ck t xs (ρ rnd) }

/-- With nothing changed these are the parties of the claims. -/
theorem changed_id : changed W (C.suite N).checkKey (C.suite N).finalize id = attempts W := by
  simp only [changed, attempts]
  congr 1
  · funext b; unfold wValidate; cases partialInv W.pk (Final.cut b) <;> rfl
  · funext st b; unfold wFinalize; cases partialInv W.resp b <;> rfl

/-- What the witnesses use of a suite. -/
structure Facts (Good : P.PkWit → Prop) : Prop where
  sup : (C.seeding N).Supported
  noWrap : P.NoWrap
  bounded : ∃ w b, (C.suite N).Bounded w b
  ok : W.Ok
  pk : Injective W.pk
  pk0 : ∀ k, W.pk k ≠ []
  req : Injective W.req
  resp : Injective W.resp
  prove : ∀ H st K w m r, ((N.proveCl st K w m r).val H).isSome
  verify : ∀ H st A π, ((N.pk.verify st A π).val H).isSome
  key : (C.suite N).KeyDetermined Good
  yields : (C.seeding N).YieldsPk
  complete : (C.suite N).pk.Complete (C.suite N).HonPk
  short : ∀ H pk A w m π pk', some π ∈ ((N.pk.prove pk A w m).eval H).support →
    Final.cut (W.pk (pk', π)) = W.pk (pk', π)

variable {W} {Good : P.PkWit → Prop} (F : Facts W Good)
  (β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R) (O : Final.Bytes → Block)

theorem isSome_firstSome {Q T α : Type} {R : Q → Type} {H : ∀ q : Q, R q} {c : T → Comp Q R (Option α)}
    (h : ∀ t, ((c t).val H).isSome) (ts) : ((firstSome c ts).val H).isSome := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨_ | a, e⟩ := Option.isSome_iff_exists.1 (h t)
    · rwa [val_firstSome_none e]
    · rw [val_firstSome_some e]; rfl

theorem eval_up {α} (c : (C.seeding N).M α) :
    ((liftR c : Comp (TQ C N) (TR C N) α).subst β.lower).eval (R := RB Final.Bytes Block) O = c.eval (β.typedFn O) := by
  rw [liftR, subst_subst]
  exact eval_subst_of _ _ _ (fun q => by rw [subst_ask]; exact β.eval_read O q) c

include F

theorem facts_fullKey {T sk} (h : some sk ∈ ((fullKey (C.seeding N)).eval T).support) :
    KeyFacts (induced T) sk := by
  simp only [fullKey, eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, h, ⟨_, _⟩, rfl, rfl⟩ := h
  exact facts_keyGen F.yields h

theorem made_fullKey {T} (sk) (h : some sk ∈ ((fullKey (C.seeding N)).eval T).support) : Made T id sk :=
  have k := facts_fullKey F h
  ⟨k.hA, k.cert, k.K2, k.mat, k.kid, _, rfl⟩

theorem isSome_blind (T ck t xs r) : (((C.seeding N).blind ck t xs r).val T).isSome := by
  rw [Seeding.blind, val_map, val_blindN]
  generalize List.ofFn _ = ts
  simp only [blindOn, val_bind, val_hash, Option.bind_some]
  split
  · have hx : (forFin fun i => (C.suite N).H.toX <$> hash (.h1 ck.kid t (xs i))).val (induced T)
        = some fun i => (C.suite N).H.toX (induced T (.inl (.h1 ck.kid t (xs i)))) :=
      val_forFin fun i => by simp
    simp only [val_bind, hx, Option.bind_some]
    split_ifs
    · rfl
    rw [val_liftCl, val_firstSomeN_snd]
    refine isSome_firstSome (fun u => ?_) ts
    simp only [Seeding.blindAttempt]
    split
    · split
      · rename_i c _ _ r' _
        obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (F.prove (fun q => induced T (.inr (.inl q)))
          ⟨ck.kid, t, _, c.ct ck.K⟩ ck.K c.wit c.mask r')
        rw [val_bind]
        erw [e]
        rcases o with _ | π
        · rfl
        · erw [Option.bind_some]; dsimp only; split_ifs <;> rfl
      · rfl
    · rfl
  · rfl

theorem isSome_checkKey (H pk π) : (((C.suite N).checkKey pk π).val H).isSome := by
  simp only [checkKey, val_bind, val_hash, Option.bind_some]
  split
  · rename_i A _
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (F.verify (fun q => H (.inr (.inr q))) pk A π)
    rw [checkKeyWith, val_bind, val_liftPk]
    erw [e]
    cases b <;> rfl
  · rfl

theorem inputs_inj : Injective W.inputs := fun _ _ e =>
  funext fun i => F.ok.input (congrFun (List.ofFn_injective e) i)

theorem short_of_validate {val fin ρ k l ck} (h : (l, some ck) ∈
    (((scheme W (changed W val fin ρ) Good β).validate (W.pk k) none).eval O).support) :
    Final.cut (W.pk k) = W.pk k := by
  unfold Final.cut; split_ifs with e
  · rfl
  have e0 : partialInv W.pk [] = none := dif_neg fun ⟨k, e⟩ => F.pk0 k e
  have : ((expect none <$> liftR ((changed W val fin ρ).validate (W.pk k))).subst β.lower).eval O
      = PMF.pure (0, none) := by
    simp only [subst_map, eval_map, eval_up, changed, Final.cut, e, if_false, e0, pure_def, eval_pure, PMF.pure_map]
    rfl
  cases (PMF.mem_support_pure_iff ..).1 (this ▸ h :)

/-- The scheme with changed parties runs them. -/
noncomputable def runs {val fin} (ρ) (hv : ∀ pk π H, ((val pk π).val H).isSome) :
    Runs (C.seeding N) W (scheme W (changed W val fin ρ) Good β) O (β.typedFn O) encD val
      (Set.range ρ) fin where
  key := id
  Holds s st := s = some st
  validate pk π l ck h := by
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (hv pk π (induced (β.typedFn O)))
    have : ((expect none <$> liftR ((changed W val fin ρ).validate (W.pk (pk, π)))).subst β.lower).eval O
        = PMF.pure (0, o) := by
      simp only [subst_map, eval_map, eval_up, changed, short_of_validate F β O h, Function.partialInv_left F.pk, eval_lift,
        eval_of_val e, PMF.pure_map, expect]
      cases o <;> rfl
    have h := (PMF.mem_support_pure_iff ..).1 (this ▸ h :)
    exact e.trans (congrArg some (congrArg Prod.snd h).symm)
  blind ck t xs l req s h := by
    revert l req s h
    change ∀ (l : ℕ) (req : Final.Bytes) (s : Option (C.suite N).ClientState), (l, some (req, s)) ∈
      (((Comp.coin (PMF.uniformOfFintype Digest) >>= fun rnd =>
      Prod.map id (Option.map (Prod.map id some)) <$>
        liftR ((C.seeding N).wBlind W ck (W.tag t) (W.inputs xs) (ρ rnd))).subst β.lower).eval O).support → _
    intro l req s h
    simp only [subst_bind, subst_coin, eval_bind, eval_coin, subst_map, eval_map, eval_up, wBlind,
      Function.partialInv_left F.ok.tag, Function.partialInv_left (inputs_inj F),
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨rnd, -, _, ⟨o, ho, rfl⟩, h⟩ := h
    obtain ⟨o', e⟩ := Option.isSome_iff_exists.1 (isSome_blind F (β.typedFn O) ck t xs (ρ rnd))
    have : o.2 ∈ (((C.seeding N).blind ck t xs (ρ rnd)).eval (β.typedFn O)).support := by
      unfold Seeding.blind; rw [eval_map]; exact (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩
    rw [eval_of_val e, PMF.mem_support_pure_iff] at this
    subst this
    obtain ⟨n, _ | ⟨r, st⟩⟩ := o
    · simp at h
    · simp at h
      exact ⟨_, ⟨rnd, rfl⟩, r, st, e, h.2.1.symm, h.2.2.symm⟩
  finalize := by
    rintro _ st r o rfl e res h
    have : (((fun o => ((o.1, o.2.map fun y => List.ofFn fun i => encD (y i)),
        (none : Option (C.suite N).ClientState))) <$>
        liftR ((changed W val fin ρ).finalize st (W.resp r))).subst β.lower).eval O
        = PMF.pure ((0, o.map fun y => List.ofFn fun i => encD (y i)), none) := by
      simp only [subst_map, eval_map, eval_up, changed, Function.partialInv_left F.resp, eval_lift,
        eval_of_val e, PMF.pure_map]
    exact congrArg (·.1.2) ((PMF.mem_support_pure_iff ..).1 (this ▸ h :))

/-- For a generated key the reference function is Evaluate. -/
theorem fn_direct {Leak} (Y : Parties C N Leak) (tag) (sk : (C.suite N).ServerKey) (ref x) (m : Made (β.typedFn O) id sk)
    (hv : ((C.suite N).checkKey sk.pk sk.π).val (induced (β.typedFn O)) = some (some ⟨sk.kid, sk.full⟩))
    (hl : Final.cut (W.pk (sk.pk, sk.π)) = W.pk (sk.pk, sk.π)) :
    ∃ o, ((C.suite N).direct sk tag x).val (induced (β.typedFn O)) = some o ∧
      ((scheme W Y Good β).fn (W.pk (sk.pk, sk.π)) ref (W.tag tag) (W.input x)).eval O
        = PMF.pure (o.map encD) := by
  change ∃ o, _ ∧ ((liftR _ : Comp (TQ C N) (TR C N) _).subst β.lower).eval O = _
  simp only [eval_up, eval_bind, hl, wValidate, Function.partialInv_left F.pk, eval_lift, eval_of_val hv,
    PMF.pure_bind, keyFn, Function.partialInv_left F.ok.tag, Function.partialInv_left F.ok.input,
    eval_hash, Suite.direct, prf, val_bind, val_hash, Option.bind_some]
  rw [F.key.keyOf m.cert m.K2 m.mat]
  rcases (C.suite N).H.toH _ with _ | h
  · exact ⟨none, rfl, rfl⟩
  · simp only [val_bind, eval_bind, val_hash, eval_hash, Option.bind_some, PMF.pure_bind]
    split_ifs with a b b
    · exact ⟨none, rfl, rfl⟩
    · exact absurd a b
    · exact absurd b a
    · exact ⟨some _, rfl, by rw [one_mul]; exact eval_of_val rfl⟩

/-! ### The witnesses, in any model that averages over hash functions -/
variable {M : Model Final.Bytes (RB Final.Bytes Block)} {good} (hM : M.Lifts good)
  (tag : (C.suite N).H.Tag) (i : Fin P.nMain)
include hM

section
variable {fin} {δ : Fin P.nMain → P.F} {fits} (ha : Accepts (S := C.suite N) fin δ fits)
  {Γ : Type} [Fintype Γ] [Nonempty Γ] {pat : Γ → Fin P.nGrp → P.F}
  (hpat : ∀ t, ∃ g, fits ((C.seeding N).sel t) (pat g))
include ha hpat

/-- A server with an honest key makes a client accept a wrong output. -/
theorem verif_witness {lim : ℕ∞} (hl : lim ≠ 0) (xs) :
    let S := scheme W (changed W (C.suite N).checkKey fin id) Good β
    let mk := (publish _ W (fullKey _)).subst β.read
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * M.run (Model.hon (S.completes mk (W.tag tag) [W.inputs xs]
        fun sk => ((C.seeding N).lift (distinct tag xs δ i sk)).subst β.read)) true
      ≤ S.verifAdv lim (answer (M := M) mk (W.tag tag) (W.inputs xs)
        (guessing fun sk req b => (cheat _ W tag δ (pat b) sk req).subst β.read)) :=
  have ⟨_, _, hB⟩ := F.bounded
  le_verifAdv hM (by simp) hl fun O _ => verif_won (β.eval_read O) F.sup F.noWrap hB F.req encD_injective (made_fullKey F)
    (runs F β O id fun _ _ _ => isSome_checkKey F ..) ha hpat
    (fun sk ref x m hv ⟨_, _, h⟩ => fn_direct F β O _ tag sk ref x m hv (short_of_validate F β O h)) xs

/-- A server with an honest key links outputs to requests by the same deviation. -/
theorem popriv2_witness (h1 : Accepts (S := C.suite N) fin 1 fun _ p => p = 1) (hu : Unblinds fin)
    {lim : ℕ∞} (hl : 2 ≤ lim) {x₀ x₁} (hx : SameLengths (W.inputs x₀) (W.inputs x₁)) :
    let S := scheme W (changed W (C.suite N).checkKey fin id) Good β
    let mk := (publish _ W (fullKey _)).subst β.read
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * M.run (Model.hon (S.completes mk (W.tag tag) [W.inputs x₁, W.inputs x₀]
        fun sk => ((C.seeding N).lift
          (every [distinct tag x₀ δ i sk, distinct tag x₁ δ i sk])).subst β.read)) true
      ≤ S.popriv2Adv lim (answerPair (M := M) mk (W.tag tag) (W.inputs x₀) (W.inputs x₁)
        (guessing fun sk req b => (cheat _ W tag δ (pat b) sk req).subst β.read)
        (fun sk req => (cheat _ W tag 1 1 sk req).subst β.read)
        fun sk y => ((C.seeding N).lift (unshifted encD tag x₀ δ i sk y)).subst β.read) :=
  have ⟨_, _, hB⟩ := F.bounded
  le_popriv2Adv hM (by simp) hl hx fun O _ => popriv2_won (β.eval_read O) F.sup F.noWrap hB F.req
    encD_injective (made_fullKey F) (runs F β O id fun _ _ _ => isSome_checkKey F ..) ha h1 hu hpat x₀ x₁
end

variable {x₀ x₁ : (C.suite N).Inputs} (hx : SameLengths (W.inputs x₀) (W.inputs x₁))
include hx

/-- Clients that hash a constant in place of the key id. -/
theorem priv_witness_unbound (κ) :
    let S := scheme W (changed W (checkUnbound κ) (C.suite N).finalize id) Good β
    let mk := (aimed _ W κ tag (x₁ i)).subst β.read
    M.run (Model.hon (S.completes mk (W.tag tag) [W.inputs x₁]
        fun _ => ((C.seeding N).lift (apart κ tag (x₀ i) (x₁ i))).subst β.read)) true
      ≤ S.privAdv (atkLook (M := M) mk (W.tag tag) (W.inputs x₀) (W.inputs x₁) fun sk req =>
        ((C.seeding N).lift (seesZero W κ tag (x₀ i) (x₁ i) i sk req)).subst β.read) :=
  have ⟨_, _, hB⟩ := F.bounded
  le_privAdv hM hx fun O _ => priv_won_unbound (β.eval_read O) F.sup F.req F.noWrap hB
    (runs F β O id fun pk π H => by
      unfold checkUnbound; rw [val_map, Option.isSome_map]; exact isSome_checkKey F ..)

/-- Clients that do not check the key proof, under matrices `mat` for which a ciphertext fixes the point of slot `i`. -/
theorem priv_witness_unchecked {mat} (hf : Fixes (S := C.suite N) mat i) :
    let S := scheme W (changed W (checkNothing (S := C.suite N)) (C.suite N).finalize id) Good β
    let mk := (asClient _ W checkNothing (swapped _ mat)).subst β.read
    M.run (Model.hon (S.completes mk (W.tag tag) [W.inputs x₁]
        fun ck => ((C.seeding N).lift (apart ck.kid tag (x₀ i) (x₁ i))).subst β.read)) true
      ≤ S.privAdv (atkLook (M := M) mk (W.tag tag) (W.inputs x₀) (W.inputs x₁) fun ck req =>
        ((C.seeding N).lift (possible W tag x₀ x₁ i ck req)).subst β.read) :=
  le_privAdv hM hx fun O _ => priv_won_unchecked (β.eval_read O) F.sup F.req hf (fun _ => mat_swapped)
    (runs F β O id fun pk π H => by
      simp only [checkNothing, val_bind, val_hash, Option.bind_some]; split <;> rfl)

open Classical in
omit i in
/-- Clients whose `rnd` is the constant `r₀`, under any key that `gen` makes. -/
theorem priv_witness_replay (r₀ gen) :
    let S := scheme W (changed W (C.suite N).checkKey (C.suite N).finalize fun _ => r₀) Good β
    let mk := (asClient _ W (C.suite N).checkKey gen).subst β.read
    M.run (Model.hon (S.completes mk (W.tag tag) [W.inputs x₁] fun ck => (do
        let a ← replay _ W r₀ tag ck x₀
        let b ← replay _ W r₀ tag ck x₁
        pure (decide (a ≠ b))).subst β.read)) true
      ≤ S.privAdv (atkLook (M := M) mk (W.tag tag) (W.inputs x₀) (W.inputs x₁) fun ck req =>
        ((fun a => decide (a ≠ some req)) <$> replay _ W r₀ tag ck x₀).subst β.read) :=
  le_privAdv hM hx fun O _ => priv_won_replay (β.eval_read O) (fun _ _ => isSome_blind F ..) gen
    (by rintro _ ⟨_, rfl⟩; rfl) (runs F β O (fun _ => r₀) fun _ _ _ => isSome_checkKey F ..)

end Sylvanite.Witness

/-! ### The attackers make few queries -/
namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Bridge
open _root_.Sylvanite.Comp hiding pure
variable {S : Suite} {Z : Seeding S} {W : S.Codec}

theorem qb_read {Bq A Q α : Type} {R : Q → Type} [Nonempty A] (β : Bridge Bq A Q R) {w n : ℕ}
    (hw : ∀ q, Fintype.card (β.I q) ≤ w) {c : Comp Q R α} (h : c.QBound n) :
    (c.subst β.read).QBound (w * n) := by
  refine Cost.subst (fun q => Cost.map ?_ _) (h.smul w)
  have : ∀ l, (β.readList q l).QBound l.length := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons i l ih => exact .query' (fun _ => ih.map _) (by simp [add_comm])
  exact (this _).mono (by simpa using hw q)

theorem qb_attempt {Dcl Dpk ε cpk cvk} (hZ : Z.Faithful Dcl Dpk ε) (hK : S.pk.Costs cpk cvk) (f) :
    (publish Z W (attempt Z f)).QBound (3 * (cpk + 2)) := by
  refine Cost.map (.sample _ _ _ fun t => BW.qb_lift ?_) _
  refine .bind' (m := cpk + 1) (Cost.ask _) (fun r => ?_) (by omega)
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind (Watch.qb_pk ((hZ.pk .. ▸ hK.prove ..).of_sample _)) fun π => ?_
        split
        exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem qb_fullKey {Dcl Dpk ε cpk cvk} (hZ : Z.Faithful Dcl Dpk ε) (hK : S.pk.Costs cpk cvk) :
    (fullKey Z).QBound (S.P.keyTries * (3 * cpk + 8)) :=
  .sample _ _ _ fun _ => (BW.qb_keyGen hZ hK _).map _

theorem qb_cheat (tag δ pat sk req) : (cheat Z W tag δ pat sk req).QBound 3 := by
  unfold cheat; split
  · refine Cost.map (BW.qb_lift (n := 1) ?_) _
    unfold shifted; dsimp only; split_ifs
    exacts [.pure _ _, .bind' (Cost.ask _) (fun _ => .pure _ 0) le_rfl]
  · exact .pure _ _

theorem qb_unshifted (eo tag x₀ δ i sk y) :
    (Z.lift (unshifted eo tag x₀ δ i sk y)).QBound (3 * (S.P.nMain + 6)) := by
  refine BW.qb_lift (.bind' (n := S.P.nMain + 3) (m := 3) ?_ (fun _ => .bind' (n := 3) ?_ (fun _ => .pure _ 0) le_rfl) (by omega))
  · refine .bind' (m := S.P.nMain + 2) (Cost.ask _) (fun _ => ?_) (by omega)
    dsimp only; split
    · exact .bind (BW.qb_forFin fun _ => (Cost.ask _).map _) fun _ =>
        .bind' (Cost.ask _) (fun _ => .bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1)) (Nat.le_refl 2)
    · exact .pure _ _
  · refine .bind' (m := 2) (Cost.ask _) (fun _ => ?_) le_rfl
    dsimp only; split
    · refine .bind' (m := 1) (Cost.ask _) (fun _ => ?_) le_rfl
      split_ifs
      exacts [.pure _ _, (Cost.ask _).map _]
    · exact .pure _ _

theorem qb_apart (κ tag x₀ x₁) : (apart (S := S) κ tag x₀ x₁).QBound 2 :=
  .bind' ((Cost.ask _).map _) (fun _ => .bind' ((Cost.ask _).map _) (fun _ => .pure _ 0) (Nat.le_refl 1))
    (Nat.le_refl 2)

theorem qb_aimed {n} (h : ∀ f, (publish Z W (attempt Z f)).QBound n) (κ tag x) :
    (aimed Z W κ tag x).QBound (3 + (3 + n)) := by
  refine .bind (BW.qb_lift (n := 1) (Cost.ask _)) fun _ => ?_
  split
  exacts [.bind (BW.qb_lift (n := 1) ((Cost.ask _).map _)) fun _ => h _, .pure _ _]

theorem qb_seesZero (κ tag x₀ x₁ i sk req) : (seesZero W κ tag x₀ x₁ i sk req).QBound 2 := by
  unfold seesZero; split
  exacts [(qb_apart ..).map _, .pure _ _]

theorem qb_possible (tag x₀ x₁ i ck req) : (possible W tag x₀ x₁ i ck req).QBound (1 + (S.P.nMain + 2)) := by
  unfold possible; split
  · refine .bind (Cost.ask _) fun _ => ?_
    split
    · exact .bind (BW.qb_forFin fun _ => (Cost.ask _).map _) fun _ => (qb_apart ..).map _
    · exact .pure _ _
  · exact .pure _ _

theorem qb_asClient {val gen a b} (hg : gen.QBound a) (hv : ∀ pk π, (val pk π).QBound b) :
    (asClient Z W val gen).QBound (a + 3 * b) := by
  refine .bind hg fun o => ?_
  split
  exacts [(BW.qb_lift (hv ..)).map _, .pure _ _]

theorem qb_checkNothing (pk π) : (checkNothing (S := S) pk π).QBound 2 := by
  refine .bind' (m := 1) (Cost.ask _) (fun _ => ?_) le_rfl
  split
  exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]

theorem qb_checkKey {cpk cvk} (hK : S.pk.Costs cpk cvk) (pk π) : (S.checkKey pk π).QBound (cvk + 2) := by
  refine .bind' (m := cvk + 1) (Cost.ask _) (fun r => ?_) (by omega)
  split
  · refine .bind (Watch.qb_pk (hK.verify ..)) fun b => ?_
    split_ifs
    exacts [.bind' (Cost.ask _) (fun _ => .pure _ 0) (Nat.le_refl 1), .pure _ _]
  · exact .pure _ _

theorem qb_replay {Dcl Dpk ε cp cv} (hZ : Z.Faithful Dcl Dpk ε) (hC : S.cl.Costs cp cv) (r tag ck xs) :
    (replay Z W r tag ck xs).QBound
      (1 + 2 * S.P.blindTries + 3 * (1 + S.P.nMain + S.P.blindTries * cp)) := by
  refine Cost.map (Cost.map (.bind ?_ fun ts => BW.qb_lift ?_) _) _
  · refine .bind' (m := S.P.blindTries + S.P.blindTries) (Cost.ask _) (fun _ => ?_) (by omega)
    exact .bind (BW.qb_forFin fun _ => Cost.ask _) fun _ => BW.qb_forFin fun _ => Cost.ask _
  refine .bind' (m := S.P.nMain + S.P.blindTries * cp) (Cost.ask _) (fun r => ?_) (by omega)
  split
  swap; · exact .pure _ _
  refine .bind (BW.qb_forFin fun i => (Cost.ask (w := fun _ => 1) _).map _) fun r => ?_
  split_ifs
  · exact .pure _ _
  refine Watch.qb_cl ((BW.qb_firstSome (m := cp) (fun t => ?_) _).2.mono (by simp))
  unfold Seeding.blindAttempt
  dsimp only
  split
  swap; · exact .pure _ _
  split
  swap; · exact .pure _ _
  refine .bind (m := 0) ((hZ.cl .. ▸ hC.prove ..).of_sample _) fun π => ?_
  split
  · split_ifs <;> exact .pure _ _
  · exact .pure _ _

theorem qb_guessing {Q K Γ : Type} {R : Q → Type} [Fintype Γ] [Nonempty Γ] {rep : K → Final.Bytes → Γ → Comp Q R Final.Bytes}
    {n} (h : ∀ k r g, (rep k r g).QBound n) (k r) : (guessing rep k r).QBound n :=
  .sample _ _ _ fun _ => h ..

theorem card_bridge {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P} (h : C.Fits) (f : Consts.ProofFits c k) {w : ℕ}
    (hw : P.n * P.n * C.B ≤ w ∧ P.e * 64 + 1 ≤ w ∧ 1 + (5 + (P.e + 1 + 2)) * C.B ≤ w ∧
      (1 + (P.G + (P.G * (P.e + 1) + (P.G + (P.G + 3))))) * C.B ≤ w ∧ 2 * c.B ≤ w ∧ 2 * k.B ≤ w) (q) :
    Fintype.card ((Consts.bridge h (Consts.proofBytes h f)).I q) ≤ w := by
  obtain ⟨a, b, d, e, g, j⟩ := hw
  have one : Fintype.card Unit ≤ w := by simp; omega
  rcases q with (q | (q | q) | q | q) | q
  · cases q
    · exact (Fintype.card_congr (Equiv.refl ((Fin P.n × Fin P.n) × Fin C.B))).trans_le (by simpa using a)
    · exact (Fintype.card_congr (Equiv.refl Unit)).trans_le one
    · exact (Fintype.card_congr (Equiv.refl Unit)).trans_le one
    · exact (Fintype.card_congr (Equiv.refl (Option (Fin P.e × Fin 64)))).trans_le (by simpa using b)
    · exact (Fintype.card_congr (Equiv.refl Unit)).trans_le one
    · exact (Fintype.card_congr (Equiv.refl Unit)).trans_le one
  · exact (Fintype.card_congr (Equiv.refl Unit)).trans_le one
  · exact (Fintype.card_congr (Equiv.refl (Fin 2 × Fin c.B))).trans_le (by simpa using g)
  · exact (Fintype.card_congr (Equiv.refl Unit)).trans_le one
  · exact (Fintype.card_congr (Equiv.refl (Fin 2 × Fin k.B))).trans_le (by simpa using j)
  · cases q
    case ktape => exact (Fintype.card_congr (Equiv.refl (Unit ⊕ Consts.KeyId P × Fin C.B))).trans_le (by simpa using d)
    case btape => exact (Fintype.card_congr (Equiv.refl (Consts.BlindId P × Fin C.B))).trans_le (by simpa using e)
    all_goals exact (Fintype.card_congr (Equiv.refl Unit)).trans_le one

end Sylvanite.Witness

namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Bridge
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec) (Good : P.PkWit → Prop)
  (β : Bridge Final.Bytes Block (C.seeding N).Q (C.seeding N).R)

/-- KeyGen, read from strings. -/
noncomputable abbrev oneKey := (publish _ W (fullKey (C.seeding N))).subst β.read

/-- For clients that finish with `fin` there is a deviation `δ` at output `i` such that servers with
`Few` calls have, in the verifiability game and in POPRIV2 at any limit of at least 2, an advantage of at least `c` times
the probability that KeyGen and Blind succeed, Evaluate is defined, and H2 separates the right value from the shifted
one. -/
def ShiftWins (fin : (C.suite N).ClientState → (C.suite N).Response → (C.suite N).M (Option (C.suite N).Outputs))
    (c : ℝ≥0∞) : Prop :=
  let S := scheme W (changed W (C.suite N).checkKey fin id) Good β
  ∃ (δ : Fin P.nMain → P.F) (i : Fin P.nMain), δ i ≠ 1 ∧
  ∀ (M : Model _ _) good, M.Lifts good → ∀ (lim : ℕ∞) tag x₀ x₁, 2 ≤ lim →
    (∃ A : Env M ℕ Unit, Few A ∧
      c * M.run (Model.hon (S.completes (oneKey W β) (W.tag tag) [W.inputs x₀]
        fun sk => ((C.seeding N).lift (distinct tag x₀ δ i sk)).subst β.read)) true ≤ S.verifAdv lim A) ∧
    (SameLengths (W.inputs x₀) (W.inputs x₁) → ∃ A, Few A ∧
      c * M.run (Model.hon (S.completes (oneKey W β) (W.tag tag) [W.inputs x₁, W.inputs x₀]
        fun sk => ((C.seeding N).lift (every [distinct tag x₀ δ i sk, distinct tag x₁ δ i sk])).subst
          β.read)) true ≤ S.popriv2Adv (M := M) lim A)

/-- A typed query reads at most `2 ^ 32` strings. A KeyGen attempt makes at most `2 ^ 36` typed queries, KeyGen `2 ^ 43`,
the check of a key `2 ^ 12` and Blind `2 ^ 40`. A request has at most `2 ^ 10` inputs. -/
structure Small : Prop where
  card : ∀ q, Fintype.card (β.I q) ≤ 2 ^ 32
  key : ∀ f, (publish _ W (attempt (C.seeding N) f)).QBound (2 ^ 36)
  full : (fullKey (C.seeding N)).QBound (2 ^ 43)
  main : P.nMain ≤ 2 ^ 10
  check : ∀ pk π, ((C.suite N).checkKey pk π).QBound (2 ^ 12)
  blind : ∀ r t ck xs, (replay (C.seeding N) W r t ck xs).QBound (2 ^ 40)

/-- A server with `Few` calls has an advantage against request privacy of at least the probability that `done` returns
`true`. -/
def PrivLost (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ)
    (done : Comp Final.Bytes (RB Final.Bytes Block) Bool) : Prop :=
  ∀ (M : Model _ _) good, M.Lifts good →
    ∃ A, Few A ∧ M.run (Model.hon done) true ≤ S.privAdv (M := M) A

variable {W Good β}

theorem ShiftWins.mono {fin c c'} (h : ShiftWins W Good β fin c) (e : c' = c) : ShiftWins W Good β fin c' := e ▸ h

theorem shiftWins (F : Facts W Good) (hs : Small W β) {fin} {δ : Fin P.nMain → P.F} {i} (hi : δ i ≠ 1) {fits}
    (ha : Accepts (S := C.suite N) fin δ fits) (h1 : Accepts (S := C.suite N) fin 1 fun _ p => p = 1)
    (hu : Unblinds fin) {Γ : Type} [Fintype Γ] [Nonempty Γ] {pat : Γ → Fin P.nGrp → P.F}
    (hpat : ∀ t, ∃ g, fits ((C.seeding N).sel t) (pat g)) :
    ShiftWins W Good β fin (Fintype.card Γ : ℝ≥0∞)⁻¹ := by
  have hk := qb_read β hs.card (c := publish _ W (fullKey _)) (hs.full.map _)
  have hc := fun tag δ pat sk req => qb_read β hs.card (qb_cheat (Z := C.seeding N) (W := W) tag δ pat sk req)
  refine ⟨δ, i, hi, fun M good hM lim tag x₀ x₁ hl => ⟨⟨_, ?_,
    verif_witness F β hM tag i ha hpat (fun e => by simp [e] at hl) x₀⟩, fun hx => ⟨_, ?_,
    popriv2_witness F β hM tag i ha hpat h1 hu hl hx⟩⟩⟩
  · exact ⟨(hashes_answer hk (qb_guessing fun _ _ _ => hc ..)).mono (by norm_num), calls_answer ..⟩
  · refine ⟨(hashes_answerPair hk (qb_guessing fun _ _ _ => hc ..) (fun _ _ => hc ..)
      fun _ _ => qb_read β hs.card (qb_unshifted ..)).mono ?_, calls_answerPair ..⟩
    have := hs.main
    change _ + (_ + (_ + _ * (3 * (P.nMain + 6)))) ≤ _
    omega

theorem Accepts.one {S : Suite} {fin} (h : Accepts (S := S) fin 1 fun sel p => p = pattern sel 1) :
    Accepts fin 1 fun _ p => p = 1 := by simpa only [pattern_one] using h

theorem devAt_self (i : Fin P.nMain) (u : P.F) : devAt i u i = u := by simp [devAt]

theorem devAt_pow (i : Fin P.nMain) {u : P.F} (hu : u ^ P.l = 1) (j) : devAt i u j ^ P.l = 1 := by
  by_cases e : j = i <;> simp [devAt, e, hu]

/-- The real Finalize: guess which check slots repeat output `i`. -/
theorem shiftWins_root (F : Facts W Good) (hs : Small W β) (i) (hl : 1 < P.l) {Γ : Type} [Fintype Γ]
    [Nonempty Γ] {guess : Γ → _} (hc : Covers (C.seeding N) i guess) :
    ShiftWins W Good β (C.suite N).finalize (Fintype.card Γ : ℝ≥0∞)⁻¹ := by
  obtain ⟨u, hu, h1⟩ := exists_root P hl
  exact shiftWins F hs (δ := devAt i u) (i := i) (fun e => h1 ((devAt_self (P := P) i u).symm.trans e))
    (accepts_finalize (devAt_pow i hu)) (accepts_finalize fun _ => one_pow _).one unblinds_finalize
    (pat := fun g => P.fold (shifts (devAt i u) (guess g))) fun t => (hc u t).imp fun g e => congrArg P.fold e

/-- A client that ignores the check value leaves nothing to guess. -/
theorem shiftWins_noCheck (F : Facts W Good) (hs : Small W β) (hl : 1 < P.l) :
    ShiftWins W Good β finalizeNoCheck 1 := by
  obtain ⟨u, hu, h1⟩ := exists_root P hl
  exact (shiftWins F hs (δ := fun _ => u) (i := ⟨0, C.hmain⟩) h1 (accepts_noCheck fun _ => hu)
    (fun a b c d e f g h i _ => accepts_noCheck (fun _ => one_pow _) a b c d e f g h i trivial)
    unblinds_noCheck (Γ := Unit) (pat := fun _ => 1) fun _ => ⟨(), trivial⟩).mono (by simp)

/-- A client that skips the test `y ^ l = 1` leaves one sign to guess for each group of check slots. -/
theorem shiftWins_noRoot (F : Facts W Good) (hs : Small W β) (h0 : P.nChk ≠ 0) (h : (-1 : P.F) ≠ 1) :
    ShiftWins W Good β finalizeNoRoot (2 ^ P.nGrp)⁻¹ :=
  (shiftWins F hs (δ := fun _ => -1) (i := ⟨0, C.hmain⟩) h (accepts_noRoot h0 _) (accepts_noRoot h0 _).one
    unblinds_noRoot (Γ := Fin P.nGrp → Bool) (pat := fun g γ => if g γ then -1 else 1)
    fun t => (fold_neg_one P _).imp fun _ e => e.symm).mono (by simp)

section
variable (F : Facts W Good) (hs : Small W β) (tag : (C.suite N).H.Tag) {x₀ x₁ : (C.suite N).Inputs}
  (hx : SameLengths (W.inputs x₀) (W.inputs x₁))
include F hs hx

/-- Clients that use a constant for the key id: a key with `k = -x₁ i` is made, is accepted, Blind
returns, and the two inputs have different points. -/
theorem privLost_unbound (i κ) :
    let S := scheme W (changed W (checkUnbound κ) (C.suite N).finalize id) Good β
    PrivLost S (S.completes ((aimed _ W κ tag (x₁ i)).subst β.read) (W.tag tag) [W.inputs x₁]
      fun _ => ((C.seeding N).lift (apart κ tag (x₀ i) (x₁ i))).subst β.read) := fun M good hM =>
  ⟨_, ⟨(hashes_look (qb_read β hs.card (qb_aimed hs.key ..))
    fun _ _ => qb_read β hs.card (BW.qb_lift (qb_seesZero ..))).mono (by norm_num), calls_look ..⟩,
    priv_witness_unbound F β hM tag i hx κ⟩

/-- Clients that check no key proof: a key with matrices `mat` that fix the point of slot `i` is made and accepted, Blind
returns, and the two inputs have different points. -/
theorem privLost_unchecked {i mat} (hf : Fixes (S := C.suite N) mat i) :
    let S := scheme W (changed W (checkNothing (S := C.suite N)) (C.suite N).finalize id) Good β
    PrivLost S (S.completes ((asClient _ W checkNothing (swapped _ mat)).subst β.read)
      (W.tag tag) [W.inputs x₁]
      fun ck => ((C.seeding N).lift (apart ck.kid tag (x₀ i) (x₁ i))).subst β.read) := fun M good hM =>
  ⟨_, ⟨(hashes_look (qb_read β hs.card (qb_asClient (hs.full.map _) qb_checkNothing))
    fun _ _ => qb_read β hs.card (BW.qb_lift (qb_possible ..))).mono (by
      have := hs.main
      change _ + _ * (3 * (1 + (P.nMain + 2))) ≤ _
      omega), calls_look ..⟩,
    priv_witness_unchecked F β hM tag i hx hf⟩

open Classical in
/-- Clients whose `rnd` is a constant, under an honest key, if the two requests differ. -/
theorem privLost_replay (r₀) :
    let S := scheme W (changed W (C.suite N).checkKey (C.suite N).finalize fun _ => r₀) Good β
    PrivLost S (S.completes ((asClient _ W (C.suite N).checkKey (Option.map (fun k => (k.pk, k.π)) <$>
        fullKey _)).subst β.read) (W.tag tag) [W.inputs x₁] fun ck => (do
      let a ← replay _ W r₀ tag ck x₀
      let b ← replay _ W r₀ tag ck x₁
      pure (decide (a ≠ b))).subst β.read) := fun M good hM =>
  ⟨_, ⟨(hashes_look (qb_read β hs.card (qb_asClient (hs.full.map _) hs.check))
    fun _ _ => qb_read β hs.card ((hs.blind ..).map _)).mono (by norm_num), calls_look ..⟩,
    priv_witness_replay F β hM tag hx r₀ _⟩
end

end Sylvanite.Witness
