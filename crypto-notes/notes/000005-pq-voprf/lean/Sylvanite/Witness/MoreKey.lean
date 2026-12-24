import Meta.Num
import Sylvanite.Witness.MoreKeyGame
import Sylvanite.Witness.ClientFinal
import Sylvanite.Proof.Math.Final.Fresh
import Sylvanite.Proof.Math.Final.LawsCost
/-! Each clause of the key game is needed: with one check removed from the client, the game is won. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme Final.Model Bridge Privacy
open _root_.Sylvanite.Comp hiding pure
open Function (partialInv)
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The key, as the parties `Y` validate it, has a witness. -/
noncomputable def hasWitness {Leak} (Y : Parties C N Leak) (Good : P.PkWit → Prop) (pk _ref : Final.Bytes) :
    Comp (TQ C N) (TR C N) Bool := liftR do
  let some ck := (← Y.validate pk).2 | pure false
  pure (by classical exact decide (∃ w : P.PkWit, w.Encrypts ck.K ∧ Good w))

/-- For the real parties this is the judge of the claims. -/
theorem hasWitness_attempts (W : (C.suite N).Codec) (Good) :
    hasWitness (attempts W) Good = goodKey W Good := by
  funext pk r
  simp only [hasWitness, goodKey, attempts, bind_map_left]
  congr 2

variable (T : Setting C N)

noncomputable abbrev real := scheme T.W (attempts T.W) T.Good T.β

/-- Clients that check no key proof. -/
noncomputable abbrev unproved := changed T.W (checkNothing (S := C.suite N)) (C.suite N).finalize id

/-- Clients that use a constant for the key id. -/
noncomputable abbrev unbound (κ : Digest) := changed T.W (checkUnbound (S := C.suite N) κ) (C.suite N).finalize id

/-- The loader of short keys takes the id from the reference and does not compare it. -/
noncomputable def trusting : Scheme Final.Bytes (RB Final.Bytes Block) ℕ :=
  ({ T.sch with
    stored := fun sh ref => Prod.map id (Option.map fun k =>
      ⟨(partialInv (kref C) ref).getD k.kid, k.K⟩) <$> liftR ((attempts T.W).load sh) } :
    Scheme (TQ C N) (TR C N) ℕ).lower T.β.lower

/-- Validation ignores the expected reference. -/
noncomputable def unpinned : Scheme Final.Bytes (RB Final.Bytes Block) ℕ :=
  { real T with validate := fun pk _ => (real T).validate pk none }

/-- An attacker with at most `2 ^ 74` hash calls, two loads and no session wins with probability at least `p`. -/
def KeyLost (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ)
    (good : Final.Bytes → Final.Bytes → Comp Final.Bytes (RB Final.Bytes Block) Bool) (p : ℝ≥0∞) : Prop :=
  ∃ A : Env (Final.rom Final.Bytes (RB Final.Bytes Block)) ℕ Unit, Model.Hashes A (2 ^ 74) ∧
    Calls A Cli.wLoad 2 ∧ (Calls A Cli.wStart 0 ∧ Calls A Cli.wFinish 0) ∧ p ≤ S.keyAdv good A

/-- The four weakened clients lose. The last three lose whatever the judge of keys, by the binding,
short-form and reference clauses. -/
structure KeyClauses (p : ℝ≥0∞) : Prop where
  proof : KeyLost (scheme T.W (unproved T) T.Good T.β)
    (fun pk r => (hasWitness (unproved T) T.Good pk r).subst T.β.lower) p
  id : ∀ κ good, KeyLost (scheme T.W (unbound T κ) T.Good T.β) good p
  short : ∀ good, KeyLost (trusting T) good p
  pin : ∀ good, KeyLost (unpinned T) good p

variable {T} {O : Final.Bytes → Block}

theorem may_lower {α} {c : Comp (TQ C N) (TR C N) α} {a} :
    May O (c.subst T.β.lower) a ↔ May (T.ext O) c a := by rw [May, T.eval_subst_lower]

theorem of_freshKey {k} (h : May O (real T).freshKey (some k)) :
    ∃ s a, ((C.seeding N).keyGen s).val (zf (T.ext O)) = some (some (a, k.1.1)) ∧
      k.2 = T.W.pk (k.1.1.pk, k.1.1.π) := by
  obtain ⟨⟨l, _⟩, h, rfl⟩ := may_map h
  obtain ⟨s, -, h⟩ := may_bind h
  exact Setting.of_keyGen T.plain_attempts (may_lower.1 h)

theorem party_changed {H val fin ρ k o} (hc : Final.cut (T.W.pk k) = T.W.pk k)
    (e : (val k.1 k.2).val (induced H) = some o) :
    Gives H ((changed T.W val fin ρ).validate (T.W.pk k)) (0, o) := by
  simp only [Gives, changed, eval_map, hc, Function.partialInv_left T.pk_inj, eval_induced]
  erw [eval_of_val e, PMF.pure_map]

/-- Validation by changed parties of a key that is not cut. -/
theorem validate_changed {val fin ρ k o} (hc : Final.cut (T.W.pk k) = T.W.pk k)
    (e : (val k.1 k.2).val (induced (zf (T.ext O))) = some o) :
    Gives O ((scheme T.W (changed T.W val fin ρ) T.Good T.β).validate (T.W.pk k) none) (0, o) := by
  refine (T.eval_subst_lower ..).trans ?_
  change (expect none <$> liftR ((changed T.W val fin ρ).validate (T.W.pk k))).eval (T.ext O) = _
  rw [eval_map, eval_zf, party_changed hc e, PMF.pure_map]
  cases o <;> rfl

theorem kref_inj : Function.Injective (kref C) := fun _ _ e => encD_injective (List.cons.inj e).2

/-- The short form of a key whose seed expands is loaded, under the id of the key and the digest that it holds. -/
theorem short_loads {pk : PubKey C.hashes} {A} (d : Digest)
    (hA : C.toA (induced (zf (T.ext O)) (.inl (.expA pk.seed))) = some A) :
    (loadShort C N (C.encPk pk (List.ofFn d))).eval (zf (T.ext O)) =
      (((C.seeding N).kidFrom pk d).eval (zf (T.ext O))).map fun kid => some ⟨kid, ⟨pk.mat, A⟩⟩ := by
  have e : partialInv (fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2)) (C.encPk pk (List.ofFn d)) = some (pk, d) :=
    Function.partialInv_left (f := fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
      (fun a b e => by
        have := Prod.mk.inj (Setting.encPk_inj T.fits.q (a₁ := (a.1, _)) (a₂ := (b.1, _)) e)
        exact Prod.ext this.1 (List.ofFn_injective this.2)) (_, _)
  simp only [loadShort, e, eval_bind, eval_induced, eval_hash, PMF.pure_bind, hA]
  rfl

section
variable (hL : T.Lens) {s a} {sk : (C.suite N).ServerKey}
  (hk : ((C.seeding N).keyGen s).val (zf (T.ext O)) = some (some (a, sk)))
include hL hk

theorem cut_other (pk) : Final.cut (T.W.pk (pk, sk.π)) = T.W.pk (pk, sk.π) := by
  have h := hL.pk _ _ _ _ hk
  have e : (T.W.pk (pk, sk.π)).length = (T.W.pk (sk.pk, sk.π)).length := by
    simp only [Setting.W, Consts.codec, Consts.encPk, List.length_append, Hash.length_bytes,
      C.length_bodyWords pk sk.pk]
  unfold Final.cut at h ⊢
  rw [e]
  split_ifs at h ⊢
  exacts [rfl, absurd h.symm (List.cons_ne_nil _ _)]

theorem checkKey_fresh : ((C.suite N).checkKey sk.pk sk.π).val (induced (zf (T.ext O))) =
    some (some ⟨sk.kid, sk.full⟩) :=
  (val_lift ..).symm.trans <| Seeding.checkKey_keyGen T.supported T.completePk T.costPk.det hk

theorem validate_fresh : Gives O ((real T).validate (T.W.pk (sk.pk, sk.π)) none)
    (0, some ⟨sk.kid, sk.full⟩) := by
  have := validate_changed (k := (sk.pk, sk.π)) (fin := (C.suite N).finalize) (ρ := id)
    (cut_other hL hk _) (checkKey_fresh hL hk)
  rwa [changed_id] at this
end

theorem calls_loader {Q R K} {M : Model Q R} {gen : Comp Q R (Option K)} {f : K → List Load}
    (h : ∀ k, (f k).length ≤ 2) : Calls (keyLoader (M := M) (Leak := ℕ) gen f) Cli.wLoad 2 ∧
      Calls (keyLoader (M := M) (Leak := ℕ) gen f) Cli.wStart 0 ∧
      Calls (keyLoader (M := M) (Leak := ℕ) gen f) Cli.wFinish 0 := by
  have : ∀ ls, Calls (loadAll (M := M) (Leak := ℕ) ls) Cli.wLoad ls.length ∧
      Calls (loadAll (M := M) (Leak := ℕ) ls) Cli.wStart 0 ∧
      Calls (loadAll (M := M) (Leak := ℕ) ls) Cli.wFinish 0 := fun ls => by
    induction ls with
    | nil => exact ⟨.pure _ _ _, .pure _ _ _, .pure _ _ _⟩
    | cons l ls ih => exact ⟨((Calls.call _ _).bind fun _ => ih.1).mono (by simp [Cli.wLoad, add_comm]),
        (Calls.call _ _).bind fun _ => ih.2.1, (Calls.call _ _).bind fun _ => ih.2.2⟩
  refine ⟨((Calls.alone _ _).bind (m := 2) fun k => (this _).1.mono ?_ :), (Calls.alone _ _).bind fun _ => (this _).2.1,
    (Calls.alone _ _).bind fun _ => (this _).2.2⟩
  cases k
  exacts [by simp, h _]

theorem qb_lower {w n : ℕ} (hw : ∀ q, Fintype.card (T.β.I q) ≤ w) (h1 : 1 ≤ w) {α}
    {c : Comp (TQ C N) (TR C N) α} (h : c.QBound n) : (c.subst T.β.lower).QBound (w * n) := by
  refine Cost.subst (fun q => ?_) (h.smul w)
  rcases q with b | q
  · exact (Cost.ask _).mono (by simpa using h1)
  · exact (subst_ask T.β.read q ▸ qb_read T.β hw (Cost.ask (w := fun _ => 1) q) :)

theorem keyClauses (hL : T.Lens) (ht : P.keyTries = 256) (hw : ∀ q, Fintype.card (T.β.I q) ≤ 2 ^ 32)
    (hc : ∀ s, (T.sch.keyGen s).QBound (2 ^ 41)) {mat : P.PubMat}
    (hm : ∀ A, ¬ ∃ w : P.PkWit, w.Encrypts ⟨mat, A⟩ ∧ T.Good w) {t xs ε}
    (he : Pr (out (unif _) (Live.once (real T) t xs) []) (· = false) ≤ ε) :
    KeyClauses T (1 - (2 * ε + 1 / 2 ^ num(digestBits - 23))) := by
  have h1 : Pr ((Final.rom Final.Bytes (RB Final.Bytes Block)).run (hon (real T).freshKey)) (· = none) ≤ ε :=
    (Pointwise.rom.pr_le (c' := hon (Live.once (real T) t xs)) (E' := (· = false)) (ε := 0)
      fun H _ _ _ _ => by simpa only [at_run_hon, add_zero] using freshKey_le _ H t xs).trans
      (by rwa [rom_hon, add_zero])
  have h2 : Pr ((Final.rom Final.Bytes (RB Final.Bytes Block)).run (hon (real T).freshKey)) (· = none) ≤ 2 * ε + 1 / 2 ^ num(digestBits - 23) :=
    h1.trans (le_add_right (le_mul_of_one_le_left' one_le_two))
  have hf : (real T).FreshCore (Final.rom Final.Bytes (RB Final.Bytes Block)) (1 / 2 ^ num(digestBits - 23)) := by
    have := T.freshCore_closed ht _ (attempts_keyGen T.W)
    rw [FreshCore, romT_run, flat_hon] at this
    rw [FreshCore, rom_hon]
    refine le_trans (le_of_eq ?_) this
    simp only [subst_bind, subst_coin]; rfl
  have q1 : (real T).freshKey.QBound (2 ^ 73) :=
    Cost.map (.sample _ _ _ fun s => qb_lower hw (by norm_num) (hc s)) _
  have q2 : (real T).twoKeys.QBound (2 ^ 74) :=
    (q1.bind fun _ => q1.bind fun _ => .pure _ 0).mono (by norm_num)
  have q3 := q1.mono (show 2 ^ 73 ≤ 2 ^ 74 by norm_num)
  refine ⟨⟨keyLoader (real T).freshKey fun k => [.full (T.W.pk (⟨k.1.1.pk.seed, mat⟩, k.1.1.π)) none],
      hashes_loader q3 _, (calls_loader fun _ => by simp).1, (calls_loader fun _ => by simp).2,
      le_keyAdv _ Pointwise.rom h2 fun O k hk => ?_⟩,
    fun κ _ => ⟨keyLoader (real T).twoKeys fun k => [.full k.1.2 none, .full k.2.2 none],
      hashes_loader q2 _, (calls_loader fun _ => by simp).1, (calls_loader fun _ => by simp).2,
      le_keyAdv _ Pointwise.rom (twoKeys_le _ Pointwise.rom h1 hf) fun O k hk => ?_⟩,
    fun _ => ⟨keyLoader (real T).freshKey fun k => [.full k.2 none,
        .short (C.encPk ⟨k.1.1.pk.seed, mat⟩ (List.ofFn k.1.1.kid)) (kref C k.1.1.kid)],
      hashes_loader q3 _, (calls_loader fun _ => by simp).1, (calls_loader fun _ => by simp).2,
      le_keyAdv _ Pointwise.rom h2 fun O k hk => ?_⟩,
    fun _ => ⟨keyLoader (real T).freshKey fun k => [.full k.2 (some [])],
      hashes_loader q3 _, (calls_loader fun _ => by simp).1, (calls_loader fun _ => by simp).2,
      le_keyAdv _ Pointwise.rom h2 fun O k hk => ?_⟩⟩
  · obtain ⟨σ, a, g, -⟩ := of_freshKey hk
    generalize k.1.1 = sk at g ⊢
    have f := Seeding.keyFacts T.supported g
    obtain ⟨κ, v⟩ : ∃ κ, (checkNothing (S := C.suite N) ⟨sk.pk.seed, mat⟩ sk.π).val
        (induced (zf (T.ext O))) = some (some ⟨κ, ⟨mat, sk.A⟩⟩) := by
      simp only [checkNothing, val_bind, val_hash, Option.bind_some, f.hA]; exact ⟨_, rfl⟩
    refine lost_good (validate_changed (k := (_, _)) (cut_other hL g _) v) fun hb => ?_
    obtain ⟨o, ho, hb⟩ := may_bind (may_liftR (may_lower.1 hb))
    obtain rfl := may_eq ho (party_changed (k := (_, _)) (cut_other hL g _) v)
    classical exact hm _ (of_decide_eq_true (may_pure hb).symm)
  · obtain ⟨ha, hb, hr⟩ := may_twoKeys _ hk
    obtain ⟨σ, a, g, p⟩ := of_freshKey ha
    obtain ⟨σ', a', g', p'⟩ := of_freshKey hb
    have v := fun {σ a sk} (g : ((C.seeding N).keyGen σ).val (zf (T.ext O)) = some (some (a, sk))) =>
      validate_changed (O := O) (val := checkUnbound (S := C.suite N) κ) (k := (sk.pk, sk.π))
        (fin := (C.suite N).finalize) (ρ := id) (o := some ⟨κ, sk.full⟩) (cut_other hL g _)
        ((val_map ..).trans (congrArg _ (checkKey_fresh hL g)))
    rw [p, p']
    refine lost_id (v g) (v g') rfl fun e => hr ?_
    obtain ⟨e1, e2⟩ := Prod.mk.inj (T.pk_inj e)
    exact congrArg (kref C) (((Seeding.keyFacts T.supported g).kid.trans (by rw [e1, e2])).trans
      (Seeding.keyFacts T.supported g').kid.symm)
  · obtain ⟨σ, a, g, p⟩ := of_freshKey hk
    rw [p]
    generalize k.1.1 = sk at g ⊢
    have f := Seeding.keyFacts T.supported g
    have e2 : partialInv (fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
        (C.encPk ⟨sk.pk.seed, mat⟩ (List.ofFn sk.kid)) = some (⟨sk.pk.seed, mat⟩, sk.kid) :=
      Function.partialInv_left (f := fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
        (fun a b e => by
          have := Prod.mk.inj (Setting.encPk_inj T.fits.q (a₁ := (a.1, _)) (a₂ := (b.1, _)) e)
          exact Prod.ext this.1 (List.ofFn_injective this.2)) (_, _)
    obtain ⟨κ, u⟩ : ∃ κ, Gives (zf (T.ext O)) (loadShort C N (C.encPk ⟨sk.pk.seed, mat⟩ (List.ofFn sk.kid)))
        (some ⟨κ, ⟨mat, sk.A⟩⟩) := by
      have hA : C.toA (induced (zf (T.ext O)) (.inl (.expA sk.pk.seed))) = some sk.A := f.hA
      simp only [Gives, loadShort, e2, eval_bind, eval_induced, eval_hash, PMF.pure_bind, hA]
      exact ⟨_, by simp [kidFrom, extra]; rfl⟩
    refine lost_short (S := trusting T) (ck' := ⟨sk.kid, ⟨mat, sk.A⟩⟩) (l' := 0) (validate_fresh hL g)
      ((T.eval_subst_lower ..).trans ?_) rfl fun hb => ?_
    · change (Prod.map id (Option.map fun k : (C.suite N).ClientKey =>
        (⟨(partialInv (kref C) (kref C sk.kid)).getD k.kid, k.K⟩ : (C.suite N).ClientKey)) <$>
        liftR ((0, ·) <$> loadShort C N _)).eval (T.ext O) = _
      rw [eval_map, eval_zf, eval_map, u, PMF.pure_map, PMF.pure_map]
      erw [Function.partialInv_left kref_inj]
      rfl
    replace hb : May _ (T.sch.shorten _) _ := may_lower.1 hb
    have e1 : partialInv (fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2)
        (Final.cut (T.W.pk (sk.pk, sk.π))) = some (sk.pk, T.E.w sk.π) := by
      rw [cut_other hL g]; exact Function.partialInv_left (Setting.encPk_inj T.fits.q) (_, _)
    simp only [Final.typed, e1] at hb
    obtain ⟨x, -, hb⟩ := may_bind hb
    split at hb
    swap; · cases may_pure hb
    obtain ⟨d, -, e⟩ := may_map hb
    have : sk.pk.mat = mat := congrArg (·.1.mat)
      (Setting.encPk_inj T.fits.q (a₁ := (_, _)) (a₂ := (_, _)) (Option.some.inj e))
    exact hm sk.A ⟨_, by rw [← this, f.mat]; exact encrypts_pub _ _, T.determined.cert _ f.cert⟩
  · obtain ⟨σ, a, g, p⟩ := of_freshKey hk
    rw [p]
    exact lost_pin (S := unpinned T) (validate_fresh hL g) rfl (List.cons_ne_nil _ _).symm

end Sylvanite.Witness
