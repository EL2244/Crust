import Sylvanite.Witness.ClientGames
import Sylvanite.Witness.ClientAttacks
import Sylvanite.Spec.WireGames
/-! The attacks win against any clients that run Blind and the given validation and Finalize. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open ENNReal

namespace Sylvanite.Witness
open Params Suite Seeding Final Final.Scheme
open _root_.Sylvanite.Comp hiding pure
open Function (partialInv)
variable {S : Suite} (Z : Seeding S) (W : S.Codec) {Q : Type} {R : Q → Type} {Leak : Type}

/-- Under the hash function `H`, whose typed values are `T`, the clients of `C` validate with `val`,
run Blind on randomness from `D` and finish with `fin`. Leakage is ignored. -/
structure Runs (C : Scheme Q R Leak) (H : ∀ q, R q) (T : ∀ q, Z.R q) (eo : S.H.Out → Final.Bytes)
    (val : PubKey S.H → S.pk.Proof → S.M (Option S.ClientKey)) (D : Set Z.Sd)
    (fin : S.ClientState → S.Response → S.M (Option S.Outputs)) where
  key : C.CK → S.ClientKey
  Holds : C.St → S.ClientState → Prop
  validate : ∀ pk π l ck, (l, some ck) ∈ ((C.validate (W.pk (pk, π)) none).eval H).support →
    (val pk π).val (induced T) = some (some (key ck))
  blind : ∀ ck t xs l req s, (l, some (req, s)) ∈ ((C.blind ck (W.tag t) (W.inputs xs)).eval H).support →
    ∃ rnd ∈ D, ∃ r st, (Z.blind (key ck) t xs rnd).val T = some (some (r, st)) ∧ req = W.req r ∧ Holds s st
  finalize : ∀ s st r o, Holds s st → (fin st r).val (induced T) = some o →
    ∀ res ∈ ((C.finalize s (W.resp r)).eval H).support, res.1.2 = o.map fun y => List.ofFn fun i => eo (y i)

open Classical in
/-- One KeyGen attempt on a uniform tape, with the secrets changed by `f`. -/
noncomputable def attempt (f : S.P.KeyCoins → S.P.KeyCoins) : Z.M (Option S.ServerKey) := do
  let t ← Comp.coin (PMF.uniformOfFintype Z.KT)
  Z.lift (({ Z with keyCoins := fun t => f (Z.keyCoins t) } : Seeding S).keyAttempt t)

/-- KeyGen on a fresh seed. -/
noncomputable def fullKey : Z.M (Option S.ServerKey) :=
  Comp.coin (PMF.uniformOfFintype Z.Sd) >>= fun s => Option.map Prod.snd <$> Z.keyGen s

/-- With the encoded public key. -/
noncomputable def publish (c : Z.M (Option S.ServerKey)) : Z.M (Option (S.ServerKey × Final.Bytes)) :=
  Option.map (fun sk => (sk, W.pk (sk.pk, sk.π))) <$> c

variable {Z} in
structure Made (T : ∀ q, Z.R q) (f : S.P.KeyCoins → S.P.KeyCoins) (sk : S.ServerKey) : Prop where
  hA : S.H.toA (induced T (.inl (.expA sk.pk.seed))) = some sk.A
  cert : S.cert sk.coins.wit
  K2 : sk.coins.K2
  mat : sk.pk.mat = sk.coins.pub sk.A
  kid : sk.kid = induced T (.inl (.kid sk.pk sk.π))
  coins : ∃ c, sk.coins = f c

variable {Z W} {T : ∀ q, Z.R q}

theorem eval_lift {α} (c : S.M α) : (Z.lift c).eval T = c.eval (induced T) :=
  eval_subst_of _ _ _ (fun q => eval_of_val (val_base T q)) c

theorem made {f sk} (h : some sk ∈ ((attempt Z f).eval T).support) : Made T f sk := by
  simp only [attempt, eval_bind, eval_coin, eval_lift, PMF.mem_support_bind_iff, Seeding.keyAttempt,
    eval_hash, PMF.pure_bind] at h
  obtain ⟨t, -, h⟩ := h
  split at h
  · rename_i A hA
    split_ifs at h with hc
    · split at h
      · simp only [eval_bind, eval_liftPk, PMF.mem_support_bind_iff] at h
        obtain ⟨_ | π, -, h⟩ := h
        · simp at h
        · simp at h
          subst h
          exact ⟨hA, hc.1, hc.2, rfl, rfl, _, rfl⟩
      · simp at h
    · simp at h
  · simp at h

theorem Made.full {f sk} (h : Made T f sk) : sk.full = ⟨sk.coins.pub sk.A, sk.A⟩ := by
  rw [ServerKey.full, h.mat]

theorem Made.checkKey {f sk ck} (h : Made T f sk)
    (e : (S.checkKey sk.pk sk.π).val (induced T) = some (some ck)) : ck = ⟨sk.kid, sk.full⟩ := by
  simp only [Suite.checkKey, checkKeyWith, val_bind, val_hash, Option.bind_some, h.hA,
    Option.bind_eq_some_iff] at e
  obtain ⟨_ | _, -, e⟩ := e
  · simp at e
  · simp at e; rw [← e, h.kid]; rfl

theorem mem_publish {c : Z.M (Option S.ServerKey)} {sk pk}
    (h : some (sk, pk) ∈ ((publish Z W c).eval T).support) :
    some sk ∈ (c.eval T).support ∧ pk = W.pk (sk.pk, sk.π) := by
  simp only [publish, eval_map, PMF.mem_support_map_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, h, _, rfl, rfl, rfl⟩ := h
  exact ⟨h, rfl⟩

/-! ### Wrong answers -/

open Classical in
/-- The tag has a value, the tag key plus the point of each input is not zero, and the shifted value at `xs i` has another
hash than the right one. -/
noncomputable def distinct (tag : S.H.Tag) (xs : S.Inputs) (δ : Fin S.P.nMain → S.P.F) (i : Fin S.P.nMain)
    (sk : S.ServerKey) : S.M Bool := do
  let some h := S.H.toH (← hash (.ht sk.kid tag)) | pure false
  let x ← forFin fun j => S.H.toX <$> hash (.h1 sk.kid tag (xs j))
  let F := S.P.chi (S.P.tagKey sk.coins.k h + x i)
  let a ← hash (.h2 sk.kid tag (xs i) (δ i * F))
  let b ← hash (.h2 sk.kid tag (xs i) F)
  pure (decide ((∀ j, S.P.tagKey sk.coins.k h + x j ≠ 0) ∧ a ≠ b))

theorem of_distinct {H : ∀ q, S.R q} {tag xs δ i sk h} {x : Fin S.P.nMain → S.P.F}
    (e : true ∈ ((distinct tag xs δ i sk).eval H).support)
    (hh : S.H.toH (H (.inl (.ht sk.kid tag))) = some h)
    (hx : ∀ j, x j = S.H.toX (H (.inl (.h1 sk.kid tag (xs j)))) ∧ x j ≠ 0) :
    (∀ j, x j ≠ 0 ∧ S.P.tagKey sk.coins.k h + x j ≠ 0) ∧
    (H (.inl (.h2 sk.kid tag (xs i) (δ i * S.P.chi (S.P.tagKey sk.coins.k h + x i)))) : S.H.Out) ≠
      H (.inl (.h2 sk.kid tag (xs i) (S.P.chi (S.P.tagKey sk.coins.k h + x i)))) := by
  have hf : (forFin fun j => S.H.toX <$> hash (.h1 sk.kid tag (xs j))).eval H = PMF.pure x :=
    eval_forFin fun j => by simp [PMF.pure_map, (hx j).1]
  simp only [distinct, eval_bind, eval_hash, PMF.pure_bind, hh, hf, pure_def, eval_pure,
    PMF.mem_support_pure_iff, true_eq_decide_iff] at e
  exact ⟨fun j => ⟨(hx j).2, e.1 j⟩, e.2⟩

theorem val_distinct (H : ∀ q, S.R q) (tag xs δ i sk) : ∃ b, (distinct tag xs δ i sk).val H = some b := by
  have hf : (forFin fun j => S.H.toX <$> hash (.h1 sk.kid tag (xs j))).val H =
      some fun j => S.H.toX (H (.inl (.h1 sk.kid tag (xs j)))) := val_forFin fun j => by simp
  simp only [distinct, val_bind, val_hash, Option.bind_some]
  split
  · simp only [val_bind, hf, val_hash, Option.bind_some]; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem val_direct {H : ∀ q, S.R q} {sk : S.ServerKey} {tag inp h x}
    (hh : S.H.toH (H (.inl (.ht sk.kid tag))) = some h) (e : x = S.H.toX (H (.inl (.h1 sk.kid tag inp))))
    (hx : x ≠ 0 ∧ S.P.tagKey sk.coins.k h + x ≠ 0) : (S.direct sk tag inp).val H =
      some (some (H (.inl (.h2 sk.kid tag inp (S.P.chi (S.P.tagKey sk.coins.k h + x)))))) := by
  simp only [Suite.direct, prf, val_bind, val_hash, Option.bind_some, hh, ← e, hx.1, hx.2, or_self, if_false,
    val_map, Option.map_some]
  rw [e]

variable (Z W) in
/-- The shifted reply on strings. -/
noncomputable def cheat (tag : S.H.Tag) (δ : Fin S.P.nMain → S.P.F) (pat : Fin S.P.nGrp → S.P.F)
    (sk : S.ServerKey) (req : Final.Bytes) : Z.M Final.Bytes :=
  match partialInv W.req req with
  | some r => W.resp <$> Z.lift (shifted sk.kid tag r.ct (decrypt sk.coins.S r.ct) δ pat)
  | none => pure []

/-- `fin` accepts the shift by `δ` if the bet fits the selector. -/
def Accepts (fin : S.ClientState → S.Response → S.M (Option S.Outputs)) (δ : Fin S.P.nMain → S.P.F)
    (fits : (Fin S.P.nChk → Option (Fin S.P.nMain)) → (Fin S.P.nGrp → S.P.F) → Prop) : Prop :=
  ∀ kid tag inputs ct sel pat k (x : Fin S.P.nMain → S.P.F) γ, fits sel pat →
    (∀ i, x i ≠ 0 ∧ k + x i ≠ 0) → (∀ j, γ j ≠ 0) → ∀ H,
    ∃ r, (shifted kid tag ct (slotVals k x sel γ) δ pat).val H = some r ∧
      (fin ⟨kid, tag, inputs, ct, sel, S.blindOf (S.slotX x sel) γ⟩ r).val H =
        some (some fun i => H (.inl (.h2 kid tag (inputs i) (δ i * S.P.chi (k + x i)))))

/-- Finalize that ignores the check value. -/
noncomputable def finalizeNoCheck (st : S.ClientState) (r : S.Response) : S.M (Option S.Outputs) :=
  if ∃ i, r.y i ^ S.P.l ≠ 1 then pure none else
  some <$> forFin fun i => hash (.h2 st.kid st.tag (st.inputs i) (S.unblind st r.y i))

/-- `fin` tosses no coin, and its outputs are the hashes of the unblinded values. -/
def Unblinds (fin : S.ClientState → S.Response → S.M (Option S.Outputs)) : Prop :=
  ∀ st r H, ∃ o, (fin st r).val H = some o ∧
    ∀ y ∈ o, y = fun i => H (.inl (.h2 st.kid st.tag (st.inputs i) (S.unblind st r.y i)))

theorem accepts_finalize {δ} (h : ∀ i, δ i ^ S.P.l = 1) :
    Accepts S.finalize δ fun sel p => p = pattern sel δ :=
  fun _ _ _ _ _ _ _ _ _ e hx hγ H => e ▸ finalize_shifted hx hγ H h

theorem accepts_noRoot (h : S.P.nChk ≠ 0) (δ) :
    Accepts (S := S) finalizeNoRoot δ fun sel p => p = pattern sel δ :=
  fun _ _ _ _ _ _ _ _ _ e hx hγ H => e ▸ finalizeNoRoot_shifted hx hγ H h

theorem val_outs (H : ∀ q, S.R q) (st : S.ClientState) (y) :
    (forFin fun i => hash (.h2 st.kid st.tag (st.inputs i) (S.unblind st y i))).val H =
      some fun i => H (.inl (.h2 st.kid st.tag (st.inputs i) (S.unblind st y i))) :=
  val_forFin fun _ => rfl

theorem unblinds_noCheck : Unblinds (S := S) finalizeNoCheck := fun st r H => by
  unfold finalizeNoCheck; split_ifs
  · exact ⟨none, rfl, by simp⟩
  · exact ⟨some _, by rw [val_map, val_outs]; rfl, by simp⟩

theorem unblinds_noRoot : Unblinds (S := S) finalizeNoRoot := fun st r H => by
  simp only [finalizeNoRoot, val_bind, val_hash, Option.bind_some]; split_ifs
  · exact ⟨some _, by rw [val_map, val_outs]; rfl, by simp⟩
  · exact ⟨none, rfl, by simp⟩

theorem unblinds_finalize : Unblinds S.finalize := fun st r H => by
  have hf := val_forFin (H := H) (c := fun i => hash (.h2 st.kid st.tag (st.inputs i) (S.unblind st r.y i)))
    (v := fun i => H (.inl (.h2 st.kid st.tag (st.inputs i) (S.unblind st r.y i)))) fun _ => rfl
  have : ∃ b, (S.accept st r).val H = some b := by
    unfold accept; split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨_ | _, hb⟩ := this
  · exact ⟨none, by simp [Suite.finalize, hb], by simp⟩
  · exact ⟨some _, by simp only [Suite.finalize, val_bind, hb, Option.bind_some, if_true, val_map, hf]; rfl, by simp⟩

theorem val_shifted (H : ∀ q, S.R q) (kid tag ct z δ pat) : ∃ hc, (shifted kid tag ct z δ pat).val H =
    some ⟨fun i => δ i * S.P.chi (z (S.P.main i)), hc⟩ := by
  unfold shifted; dsimp only; split_ifs <;> exact ⟨_, rfl⟩

theorem accepts_noCheck {δ} (h : ∀ i, δ i ^ S.P.l = 1) :
    Accepts (S := S) finalizeNoCheck δ fun _ _ => True := fun kid tag inputs ct sel pat k x γ _ hx hγ H => by
  obtain ⟨hc, e⟩ := val_shifted H kid tag ct (slotVals k x sel γ) δ pat
  refine ⟨_, e, ?_⟩
  rw [finalizeNoCheck, if_neg, val_map, val_outs, unblind_shifted hx hγ]; · rfl
  simp only [not_exists, not_not, mul_pow, h, one_mul]
  exact fun i => S.P.chi_pow_l (by simp [slotVals_main i (hx i).1, hγ, (hx i).1, (hx i).2])

theorem pattern_one (sel) : pattern (S := S) sel 1 = 1 := by
  funext γ
  simp only [pattern, fold, Pi.one_apply]
  refine Finset.prod_eq_one fun j _ => ?_
  cases sel j <;> simp

theorem every_false {H : ∀ q, R q} {l : List (Comp Q R Bool)} (h : ∀ c ∈ l, ∃ b, c.eval H = PMF.pure b)
    (h0 : ∃ c ∈ l, c.eval H = PMF.pure false) : (every l).eval H = PMF.pure false := by
  have : ∀ l : List (Comp Q R Bool), (∀ c ∈ l, ∃ b, c.eval H = PMF.pure b) → ∃ b, (every l).eval H = PMF.pure b ∧
      ((∃ c ∈ l, c.eval H = PMF.pure false) → b = false) := by
    intro l h
    induction l with
    | nil => exact ⟨true, rfl, by simp⟩
    | cons c l ih =>
      obtain ⟨b, hb⟩ := h c (by simp)
      obtain ⟨b', hb', e⟩ := ih fun c hc => h c (by simp [hc])
      refine ⟨b && b', by simp [every, hb, hb'], ?_⟩
      rintro ⟨c', hc', e'⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · have : b = false := by
          have := congrArg (fun p : PMF Bool => p.support) (hb.symm.trans e')
          simpa using this
        simp [this]
      · simp [e ⟨_, hc', e'⟩]
  obtain ⟨b, hb, e⟩ := this l h
  rw [hb, e h0]

section
variable {C : Scheme Q R Leak} {H : ∀ q, R q} {eo : S.H.Out → Final.Bytes} {D fin}
  {g : ∀ q, Comp Q R (Z.R q)} (hg : ∀ q, (g q).eval H = PMF.pure (T q))
  (hZ : Z.Supported) (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax)
  (hreq : Function.Injective W.req) (heo : Function.Injective eo)
  {tag : S.H.Tag} {δ : Fin S.P.nMain → S.P.F} {i : Fin S.P.nMain}
  {Γ : Type} [Fintype Γ] [Nonempty Γ] {pat : Γ → Fin S.P.nGrp → S.P.F}
  {gen : Z.M (Option S.ServerKey)} (hgen : ∀ sk, some sk ∈ (gen.eval T).support → Made T id sk)
include hg hZ hN hB hreq

omit hZ hN hB in
theorem mem_cheat {pat sk} {r : S.Request} {o b}
    (e : (shifted sk.kid tag r.ct (decrypt sk.coins.S r.ct) δ pat).val (induced T) = some o)
    (h : b ∈ (((cheat Z W tag δ pat sk (W.req r)).subst g).eval H).support) : b = W.resp o := by
  rw [eval_subst_of _ _ _ hg, cheat, Function.partialInv_left hreq] at h
  simpa [eval_lift, eval_of_val e, PMF.pure_map] using h

include hgen
omit hreq in
/-- A session under a generated key. -/
theorem session_facts (L : Runs Z W C H T eo S.checkKey D fin) {sk pk ck l req s xs}
    (hk : some (sk, pk, ck) ∈ ((C.loaded ((publish Z W gen).subst g)).eval H).support)
    (hb : (l, some (req, s)) ∈ ((C.blind ck (W.tag tag) (W.inputs xs)).eval H).support) :
    (Made T id sk ∧ (S.checkKey sk.pk sk.π).val (induced T) = some (some ⟨sk.kid, sk.full⟩)) ∧
      pk = W.pk (sk.pk, sk.π) ∧ ∃ r h x t γ, req = W.req r ∧
      S.H.toH (induced T (.inl (.ht sk.kid tag))) = some h ∧
      (∀ i, x i = S.H.toX (induced T (.inl (.h1 sk.kid tag (xs i)))) ∧ x i ≠ 0) ∧ (∀ j, γ j ≠ 0) ∧
      decrypt sk.coins.S r.ct = slotVals (S.P.tagKey sk.coins.k h) x (Z.sel t) γ ∧
      L.Holds s ⟨sk.kid, tag, xs, r.ct, Z.sel t, S.blindOf (S.slotX x (Z.sel t)) γ⟩ := by
  obtain ⟨h1, l', h2⟩ := mem_loaded hk
  rw [eval_subst_of _ _ _ hg] at h1
  obtain ⟨h3, rfl⟩ := mem_publish h1
  have m := hgen _ h3
  obtain ⟨rnd, -, r, st, e, rfl, hs⟩ := L.blind _ _ _ _ _ _ hb
  rw [m.checkKey (L.validate _ _ _ _ h2), m.full] at e
  obtain ⟨t, ht⟩ := sel_mem e
  obtain ⟨h, x, sel, γ, a, b, c, d, rfl⟩ := request_facts hZ hN hB m.K2 e
  obtain rfl : sel = Z.sel t := ht
  exact ⟨⟨m, m.checkKey (L.validate _ _ _ _ h2) ▸ L.validate _ _ _ _ h2⟩, rfl, r, h, x, t, γ, rfl, a, b, c, d, hs⟩

include heo in
/-- **The verifiability game is won** with probability at least `1 / |Γ|` times that of a complete session in which
`distinct` holds, if some guess in `Γ` names the factors in the check values. -/
theorem verif_won (L : Runs Z W C H T eo S.checkKey D fin) {fits} (ha : Accepts fin δ fits)
    (hpat : ∀ t, ∃ g, fits (Z.sel t) (pat g))
    (hfn : ∀ sk ref x, Made T id sk →
      (S.checkKey sk.pk sk.π).val (induced T) = some (some ⟨sk.kid, sk.full⟩) →
      (∃ l ck, (l, some ck) ∈ ((C.validate (W.pk (sk.pk, sk.π)) none).eval H).support) → ∃ o, (S.direct sk tag x).val (induced T) = some o ∧
      (C.fn (W.pk (sk.pk, sk.π)) ref (W.tag tag) (W.input x)).eval H = PMF.pure (o.map eo))
    (xs : S.Inputs) :
    let mk := (publish Z W gen).subst g
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (C.completes mk (W.tag tag) [W.inputs xs]
        fun sk => (Z.lift (distinct tag xs δ i sk)).subst g).eval H true
      ≤ (C.answerExp mk (W.tag tag) (W.inputs xs)
        (guessing fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g)).eval H false := by
  intro mk
  refine answerExp_ge fun sk pk ck l req s hk hb ho => ?_
  obtain ⟨m, rfl, r, h, x, t, γ, rfl, hh, hx, hγ, hd, hs⟩ := session_facts hg hZ hN hB hgen L hk hb
  have hv := (mem_loaded hk).2.imp fun l h => Exists.intro (p := fun ck =>
    (l, some ck) ∈ ((C.validate (W.pk (sk.pk, sk.π)) none).eval H).support) ck h
  rw [eval_subst_of _ _ _ hg, eval_lift] at ho
  obtain ⟨hz, hne⟩ := of_distinct ho hh hx
  obtain ⟨b, hb⟩ := hpat t
  obtain ⟨o, e1, e2⟩ := ha sk.kid tag xs r.ct (Z.sel t) _ _ x γ hb hz hγ (induced T)
  refine ⟨b, fun resp hr res hres => ?_⟩
  obtain rfl := mem_cheat hg hreq (by rw [hd]; exact e1) hr
  refine ⟨_, L.finalize _ _ _ _ hs e2 _ hres, ?_⟩
  simp only [agrees, List.lookup_cons_self, Codec.inputs, List.length_ofFn, ne_eq, not_true, if_false]
  refine every_false ?_ ⟨_, List.mem_map_of_mem (a := (W.input (xs i), _)) (List.mem_iff_getElem.2
    ⟨i, by simp, by simp; rfl⟩), ?_⟩
  · simp only [List.forall_mem_map]
    rintro ⟨a, y⟩ hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.of_mem_zip hm).1
    obtain ⟨o, -, e⟩ := hfn sk (C.cref ck) (xs j) m.1 m.2 hv
    exact ⟨_, by rw [eval_map, e, PMF.pure_map]⟩
  · obtain ⟨o, e', e⟩ := hfn sk (C.cref ck) (xs i) m.1 m.2 hv
    rw [val_direct hh (hx i).1 (hz i)] at e'
    obtain rfl := Option.some.inj e'
    rw [eval_map, e, PMF.pure_map]
    simp [heo.eq_iff, hne.symm]

omit hgen in
open Classical in
/-- The output for `x₀ i` is right, and would not be had its session been shifted. -/
noncomputable def unshifted (eo : S.H.Out → Final.Bytes) (tag : S.H.Tag) (x₀ : S.Inputs)
    (δ : Fin S.P.nMain → S.P.F) (i : Fin S.P.nMain) (sk : S.ServerKey)
    (y : List Final.Bytes × List Final.Bytes) : S.M Bool := do
  let b ← distinct tag x₀ δ i sk
  let o ← S.direct sk tag (x₀ i)
  pure (b && decide (y.1[i.val]? = o.map eo))

include heo in
/-- **POPRIV2 is won** with probability at least `1 / |Γ|` times that of two complete sessions in which `distinct` holds:
the first session is shifted, and the outputs show whose it was. -/
theorem popriv2_won (L : Runs Z W C H T eo S.checkKey D fin) {fits} (ha : Accepts fin δ fits)
    (h1 : Accepts fin 1 fun _ p => p = 1) (hu : Unblinds fin) (hpat : ∀ t, ∃ g, fits (Z.sel t) (pat g))
    (x₀ x₁ : S.Inputs) :
    let mk := (publish Z W gen).subst g
    let G := C.pairExp mk (W.tag tag) (W.inputs x₀) (W.inputs x₁)
      (guessing fun sk req b => (cheat Z W tag δ (pat b) sk req).subst g)
      (fun sk req => (cheat Z W tag 1 1 sk req).subst g)
      fun sk y => (Z.lift (unshifted eo tag x₀ δ i sk y)).subst g
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (C.completes mk (W.tag tag) [W.inputs x₁, W.inputs x₀]
        fun sk => (Z.lift (every [distinct tag x₀ δ i sk, distinct tag x₁ δ i sk])).subst g).eval H true
      ≤ (G true).eval H true ∧ true ∉ ((G false).eval H).support := by
  intro mk G
  refine ⟨pairExp_ge fun sk pk ck l req s l' req' s' hk hb hb' ho => ?_,
    pairExp_false fun sk pk ck l req s y y' hk hb resp hr res hres hy hj => ?_⟩
  · obtain ⟨m, -, r, h, x, t, γ, rfl, hh, hx, hγ, hd, hs⟩ := session_facts hg hZ hN hB hgen L hk hb
    obtain ⟨-, -, r', h', x', t', γ', rfl, hh', hx', hγ', hd', hs'⟩ := session_facts hg hZ hN hB hgen L hk hb'
    obtain rfl := Option.some.inj (hh.symm.trans hh')
    rw [eval_subst_of _ _ _ hg, eval_lift] at ho
    obtain ⟨b₀, e₀⟩ := val_distinct (induced T) tag x₀ δ i sk
    obtain ⟨b₁, e₁⟩ := val_distinct (induced T) tag x₁ δ i sk
    simp [every, eval_of_val e₀, eval_of_val e₁] at ho
    obtain ⟨rfl, rfl⟩ := ho
    obtain ⟨hz, -⟩ := of_distinct (by simp [eval_of_val e₁]) hh hx (δ := δ) (i := i)
    obtain ⟨hz', -⟩ := of_distinct (by simp [eval_of_val e₀]) hh hx' (δ := δ) (i := i)
    obtain ⟨b, hb⟩ := hpat t
    obtain ⟨o, a1, a2⟩ := ha sk.kid tag x₁ r.ct (Z.sel t) _ _ x γ hb hz hγ (induced T)
    obtain ⟨o', a1', a2'⟩ := h1 sk.kid tag x₀ r'.ct (Z.sel t') _ _ x' γ' rfl hz' hγ' (induced T)
    refine ⟨b, fun resp hr resp' hr' res hres res' hres' => ?_⟩
    obtain rfl := mem_cheat hg hreq (by rw [hd]; exact a1) hr
    obtain rfl := mem_cheat hg hreq (by rw [hd']; exact a1') hr'
    refine ⟨_, _, L.finalize _ _ _ _ hs a2 _ hres, L.finalize _ _ _ _ hs' a2' _ hres', ?_⟩
    rw [eval_subst_of _ _ _ hg, eval_lift]
    simp [unshifted, eval_of_val e₀, eval_of_val (val_direct hh (hx' i).1 (hz' i))]
    exact congrArg _ (decide_eq_true (by rw [one_mul]))
  · obtain ⟨m, -, r, h, x, t, γ, rfl, hh, hx, hγ, hd, hs⟩ := session_facts hg hZ hN hB hgen L hk hb
    simp only [guessing, eval_bind, eval_coin, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr
    obtain ⟨hc, e⟩ := val_shifted (induced T) sk.kid tag r.ct (decrypt sk.coins.S r.ct) δ (pat b)
    obtain rfl := mem_cheat hg hreq e hr
    obtain ⟨o, e1, e2⟩ := hu _ _ (induced T)
    have := (L.finalize _ _ _ _ hs e1 _ hres).symm.trans hy
    obtain ⟨out, rfl, rfl⟩ := Option.map_eq_some_iff.1 this
    obtain ⟨b₀, e₀⟩ := val_distinct (induced T) tag x₀ δ i sk
    rw [eval_subst_of _ _ _ hg, eval_lift] at hj
    simp only [unshifted, eval_bind, eval_of_val e₀, PMF.pure_bind, PMF.mem_support_bind_iff, pure_def,
      eval_pure, PMF.mem_support_pure_iff, Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨o, ho, rfl, hj⟩ := hj
    obtain ⟨hz, hne⟩ := of_distinct (by simp [eval_of_val e₀]) hh hx (δ := δ) (i := i)
    rw [eval_of_val (val_direct hh (hx i).1 (hz i)), PMF.mem_support_pure_iff] at ho
    subst ho
    rw [e2 out rfl, hd, unblind_shifted hz hγ] at hj
    simp [heo.eq_iff, hne] at hj
end

/-! ### Request privacy -/

/-- The point of an input under key id `κ`. -/
noncomputable def point (κ : S.H.Kid) (tag : S.H.Tag) (x : S.H.Input) : S.M S.P.F :=
  S.H.toX <$> hash (.h1 κ tag x)

theorem eval_point (H : ∀ q, S.R q) (κ tag x) :
    (point κ tag x).eval H = PMF.pure (S.H.toX (H (.inl (.h1 κ tag x)))) := by
  simp [point, PMF.pure_map]

open Classical in
/-- The two inputs have different points. -/
noncomputable def apart (κ : S.H.Kid) (tag : S.H.Tag) (x₀ x₁ : S.H.Input) : S.M Bool := do
  let a ← point κ tag x₀
  let b ← point κ tag x₁
  pure (decide (a ≠ b))

theorem eval_apart (H : ∀ q, S.R q) (κ tag x₀ x₁) : (apart κ tag x₀ x₁).eval H = PMF.pure
    (decide (S.H.toX (H (.inl (.h1 κ tag x₀))) ≠ S.H.toX (H (.inl (.h1 κ tag x₁))))) := by
  simp only [apart, eval_bind, eval_point, PMF.pure_bind]; congr

/-- Validation after which the client uses the constant `κ` wherever it should use the key id. -/
noncomputable def checkUnbound (κ : S.H.Kid) (pk : PubKey S.H) (π : S.pk.Proof) :
    S.M (Option S.ClientKey) := Option.map (fun ck => ⟨κ, ck.K⟩) <$> S.checkKey pk π

/-- Sets `k₀` so that the key for tag value `h` is `-a`. -/
def withKey (h : Fin S.P.e → S.P.F) (a : S.P.F) (c : S.P.KeyCoins) : S.P.KeyCoins :=
  { c with k := Fin.cons (-a - h ⬝ᵥ Fin.tail c.k) (Fin.tail c.k) }

variable (Z W) in
/-- A key whose tag key is `-x`. -/
noncomputable def aimed (κ : S.H.Kid) (tag : S.H.Tag) (x : S.H.Input) :
    Z.M (Option (S.ServerKey × Final.Bytes)) := do
  let some h := S.H.toH (← Z.lift (hash (.ht κ tag))) | pure none
  let a ← Z.lift (point κ tag x)
  publish Z W (attempt Z (withKey h a))

open Classical in
variable (W) in
/-- The two inputs have different points, and slot `i` of the request decrypts to zero. -/
noncomputable def seesZero (κ : S.H.Kid) (tag : S.H.Tag) (x₀ x₁ : S.H.Input) (i : Fin S.P.nMain)
    (sk : S.ServerKey) (req : Final.Bytes) : S.M Bool :=
  match partialInv W.req req with
  | some r => (· && decide (decrypt sk.coins.S r.ct (S.P.main i) = 0)) <$> apart κ tag x₀ x₁
  | none => pure false

/-- Validation without the proof check. -/
noncomputable def checkNothing (pk : PubKey S.H) (π : S.pk.Proof) : S.M (Option S.ClientKey) := do
  let some A := S.H.toA (← hash (.expA pk.seed)) | pure none
  let kid ← hash (.kid pk π)
  pure (some ⟨kid, ⟨pk.mat, A⟩⟩)

variable (Z W) in
/-- Publishes a key, and keeps it as the client will hold it. -/
noncomputable def asClient (val : PubKey S.H → S.pk.Proof → S.M (Option S.ClientKey))
    (gen : Z.M (Option (PubKey S.H × S.pk.Proof))) : Z.M (Option (S.ClientKey × Final.Bytes)) := do
  let some k ← gen | pure none
  Option.map (·, W.pk k) <$> Z.lift (val k.1 k.2)

open Classical in
variable (W) in
/-- The inputs at `i` have different points, and the ciphertext is one that Blind can make on `x₁`. -/
noncomputable def possible (tag : S.H.Tag) (x₀ x₁ : S.Inputs) (i : Fin S.P.nMain) (ck : S.ClientKey)
    (req : Final.Bytes) : S.M Bool := do
  let some r := partialInv W.req req | pure false
  let some h := S.H.toH (← hash (.ht ck.kid tag)) | pure false
  let x ← forFin fun j => point ck.kid tag (x₁ j)
  (· && decide (∃ sel c, some c ∈ (S.encCoins h (S.slotX x sel)).support ∧ c.ct ck.K = r.ct)) <$>
    apart ck.kid tag (x₀ i) (x₁ i)

/-- Under public matrices `mat` a ciphertext fixes the point of slot `i`. -/
def Fixes (mat : S.P.PubMat) (i : Fin S.P.nMain) : Prop :=
  ∀ A h xs xs' (c c' : S.Enc) x x', some c ∈ (S.encCoins h xs).support →
    some c' ∈ (S.encCoins h xs').support → c.ct ⟨mat, A⟩ = c'.ct ⟨mat, A⟩ →
    xs (S.P.main i) = some x → xs' (S.P.main i) = some x' → x = x'

variable (Z) in
/-- An honest key with its matrices replaced by `mat`. -/
noncomputable def swapped (mat : S.P.PubMat) : Z.M (Option (PubKey S.H × S.pk.Proof)) :=
  Option.map (fun sk => (⟨sk.pk.seed, mat⟩, sk.π)) <$> fullKey Z

theorem mat_swapped {mat k} (h : some k ∈ ((swapped Z mat).eval T).support) : k.1.mat = mat := by
  simp only [swapped, eval_map, PMF.mem_support_map_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h; rfl

variable (Z W) in
/-- The request that Blind makes with randomness `r₀`. -/
noncomputable def replay (r₀ : Z.Sd) (tag : S.H.Tag) (ck : S.ClientKey) (xs : S.Inputs) :
    Z.M (Option Final.Bytes) := Option.map (fun o => W.req o.1) <$> Z.blind ck tag xs r₀

section
variable {C : Scheme Q R Leak} {H : ∀ q, R q} {eo : S.H.Out → Final.Bytes} {D fin val}
  {g : ∀ q, Comp Q R (Z.R q)} (hg : ∀ q, (g q).eval H = PMF.pure (T q))
  (hZ : Z.Supported) (hreq : Function.Injective W.req) {tag : S.H.Tag} {i : Fin S.P.nMain}
  {x₀ x₁ : S.Inputs}
include hg

include hZ hreq in
/-- **Request privacy is lost when the key id is not bound**: the server picks `k = -x`. -/
theorem priv_won_unbound (hN : S.P.NoWrap) {wMax βMax : ℕ} (hB : S.Bounded wMax βMax) {κ}
    (L : Runs Z W C H T eo (checkUnbound κ) D fin) :
    let mk := (aimed Z W κ tag (x₁ i)).subst g
    let G := fun xs => C.lookExp mk (W.tag tag) (W.inputs xs)
      fun sk req => (Z.lift (seesZero W κ tag (x₀ i) (x₁ i) i sk req)).subst g
    (C.completes mk (W.tag tag) [W.inputs x₁]
        fun _ => (Z.lift (apart κ tag (x₀ i) (x₁ i))).subst g).eval H true
      ≤ (G x₁).eval H true ∧ true ∉ ((G x₀).eval H).support := by
  intro mk G
  have key : ∀ {sk pk ck l req s xs}, some (sk, pk, ck) ∈ ((C.loaded mk).eval H).support →
      (l, some (req, s)) ∈ ((C.blind ck (W.tag tag) (W.inputs xs)).eval H).support →
      ∃ r, req = W.req r ∧ (decrypt sk.coins.S r.ct (S.P.main i) = 0 ↔
        S.H.toX (induced T (.inl (.h1 κ tag (xs i)))) = S.H.toX (induced T (.inl (.h1 κ tag (x₁ i))))) := by
    intro sk pk ck l req s xs hk hb
    obtain ⟨h1, l', h2⟩ := mem_loaded hk
    rw [eval_subst_of _ _ _ hg, aimed, eval_bind, eval_lift, eval_hash, PMF.pure_bind] at h1
    split at h1
    swap; · simp at h1
    rename_i h₀ hh₀
    rw [eval_bind, eval_lift, eval_point, PMF.pure_bind] at h1
    obtain ⟨h3, rfl⟩ := mem_publish h1
    have m := made h3
    have hv := L.validate _ _ _ _ h2
    simp only [checkUnbound, val_map, Option.map_eq_some_iff] at hv
    obtain ⟨_, hv, ck', rfl, hck⟩ := hv
    obtain ⟨rnd, -, r, st, e, rfl, -⟩ := L.blind _ _ _ _ _ _ hb
    rw [← hck, m.checkKey hv, m.full] at e
    obtain ⟨h, -, -, -, hh, -⟩ := request_facts hZ hN hB m.K2 e
    refine ⟨r, rfl, (decrypt_eq_zero_iff hZ hN hB m.K2 e hh i).trans ?_⟩
    obtain ⟨c, hc⟩ := m.coins
    obtain rfl := Option.some.inj (hh₀.symm.trans hh)
    simp [hc, withKey, tagKey, mult, dotProduct, Fin.sum_univ_succ, neg_add_eq_zero]
    exact eq_comm
  refine ⟨lookExp_ge fun sk pk ck l req s hk hb ho => ?_,
    lookExp_false fun sk pk ck l req s hk hb ho => ?_⟩
  all_goals
    obtain ⟨r, rfl, e⟩ := key hk hb
    simp only [eval_subst_of _ _ _ hg, eval_lift, seesZero, Function.partialInv_left hreq, eval_map,
      eval_apart, PMF.pure_map, PMF.mem_support_pure_iff, e] at ho ⊢
  · simp [← ho]
  · simp at ho

theorem mem_asClient (L : Runs Z W C H T eo val D fin) {gen ck' pk ck}
    (hk : some (ck', pk, ck) ∈ ((C.loaded ((asClient Z W val gen).subst g)).eval H).support) :
    ck' = L.key ck ∧ ∃ k, some k ∈ (gen.eval T).support ∧
      (val k.1 k.2).val (induced T) = some (some ck') := by
  obtain ⟨h1, l', h2⟩ := mem_loaded hk
  simp only [eval_subst_of _ _ _ hg, asClient, eval_bind, PMF.mem_support_bind_iff] at h1
  obtain ⟨_ | k, h3, h1⟩ := h1
  · simp at h1
  simp only [eval_map, eval_lift, PMF.mem_support_map_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
  obtain ⟨_, h1, _, rfl, rfl, rfl⟩ := h1
  have hv := L.validate k.1 k.2 _ _ h2
  rw [eval_of_val hv, PMF.mem_support_pure_iff] at h1
  cases h1
  exact ⟨rfl, k, h3, hv⟩

include hZ hreq in
/-- **Request privacy is lost when the key proof is not checked**: the server publishes matrices under which a ciphertext
fixes the point of slot `i`. -/
theorem priv_won_unchecked {mat} (hf : Fixes mat i) {gen : Z.M (Option (PubKey S.H × S.pk.Proof))}
    (hmat : ∀ k, some k ∈ (gen.eval T).support → k.1.mat = mat)
    (L : Runs Z W C H T eo checkNothing D fin) :
    let mk := (asClient Z W checkNothing gen).subst g
    let G := fun xs => C.lookExp mk (W.tag tag) (W.inputs xs)
      fun ck req => (Z.lift (possible W tag x₀ x₁ i ck req)).subst g
    (C.completes mk (W.tag tag) [W.inputs x₁]
        fun ck => (Z.lift (apart ck.kid tag (x₀ i) (x₁ i))).subst g).eval H true
      ≤ (G x₁).eval H true ∧ true ∉ ((G x₀).eval H).support := by
  intro mk G
  refine ⟨lookExp_ge fun ck' pk ck l req s hk hb ho => ?_,
    lookExp_false fun ck' pk ck l req s hk hb ho => ?_⟩
  all_goals
    obtain ⟨rfl, k, hgen, hv⟩ := mem_asClient hg L hk
    obtain ⟨rnd, -, r, st, e, rfl, -⟩ := L.blind _ _ _ _ _ _ hb
    obtain ⟨h, x, sel, c, hh, hx', hc, hct, -⟩ := Seeding.blindFacts hZ e
    have hp : (forFin fun j => point (L.key ck).kid tag (x₁ j)).eval (induced T) = PMF.pure
        fun j => S.H.toX (induced T (.inl (.h1 (L.key ck).kid tag (x₁ j)))) :=
      eval_forFin fun j => eval_point ..
    simp only [eval_subst_of _ _ _ hg, eval_lift, possible, Function.partialInv_left hreq, eval_map,
      eval_bind, eval_hash, PMF.pure_bind, hh, hp,
      eval_apart, PMF.pure_map, PMF.mem_support_pure_iff] at ho ⊢
  · rw [← ho, Bool.true_and, @decide_eq_true _ (_)
      ⟨sel, c, by rw [← funext fun j => (hx' j).1]; exact hc, hct.symm⟩]
  · simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨hne, sel', c', hc', e'⟩ := ho
    have hm : (L.key ck).K.toPubMat = mat := by
      rw [← hmat _ hgen]
      simp only [checkNothing, val_bind, val_hash, Option.bind_some] at hv
      split at hv
      · simp at hv; rw [← hv]
      · simp at hv
    subst hm
    exact hne ((hx' i).1.symm.trans (hf (L.key ck).K.A h _ _ c c' _ _ hc hc' (hct.symm.trans e'.symm)
      (by simp [slotX]) (by simp [slotX])))

open Classical in
/-- **Request privacy is lost when `rnd` is known**: the server runs Blind itself. -/
theorem priv_won_replay {r₀} (hd : ∀ ck xs, ((Z.blind ck tag xs r₀).val T).isSome) (gen)
    (hD : ∀ r ∈ D, r = r₀) (L : Runs Z W C H T eo val D fin) :
    let mk := (asClient Z W val gen).subst g
    let G := fun xs => C.lookExp mk (W.tag tag) (W.inputs xs)
      fun ck req => ((fun a => decide (a ≠ some req)) <$> replay Z W r₀ tag ck x₀).subst g
    (C.completes mk (W.tag tag) [W.inputs x₁] fun ck => (do
        let a ← replay Z W r₀ tag ck x₀
        let b ← replay Z W r₀ tag ck x₁
        pure (decide (a ≠ b))).subst g).eval H true
      ≤ (G x₁).eval H true ∧ true ∉ ((G x₀).eval H).support := by
  intro mk G
  refine ⟨lookExp_ge fun ck' pk ck l req s hk hb ho => ?_,
    lookExp_false fun ck' pk ck l req s hk hb ho => ?_⟩
  all_goals
    obtain ⟨rfl, -⟩ := mem_asClient hg L hk
    obtain ⟨rnd, hr, r, st, e, rfl, -⟩ := L.blind _ _ _ _ _ _ hb
    obtain rfl := hD _ hr
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hd (L.key ck) x₀)
    simp only [eval_subst_of _ _ _ hg, replay, eval_bind, eval_map, eval_of_val e, eval_of_val ha,
      PMF.pure_map, PMF.pure_bind, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho ⊢
    rw [ho]; rfl
  · simp [eval_subst_of _ _ _ hg, replay, eval_of_val e, PMF.pure_map] at ho
end

end Sylvanite.Witness
