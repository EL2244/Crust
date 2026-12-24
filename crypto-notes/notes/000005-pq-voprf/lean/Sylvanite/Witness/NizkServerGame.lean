import Meta.Num
import Sylvanite.Witness.NizkServerForge
import Sylvanite.Witness.NizkServerProber
import Sylvanite.Witness.ServerLive
import Sylvanite.Witness.MoreKey
import Sylvanite.Proof.Math.Live.End
/-! The one-more game of Spec/Final/Server.lean for servers that run another verifier. -/
set_option linter.unusedSectionVars false
open ENNReal Function
namespace Sylvanite.Witness.Cheat
open Params Suite Seeding Final Final.Scheme Final.Model Bridge Privacy Consts _root_.Sylvanite.Witness.Live
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- Verifiers and forgers for the client proof of a suite. -/
abbrev VerifierOf (S : Suite) := S.P.FullKey → ClSt S.H → S.cl.Proof → Comp S.cl.Q S.cl.R Bool
abbrev ForgerOf (S : Suite) := S.P.FullKey → ClSt S.H → Comp S.cl.Q S.cl.R (Option S.cl.Proof)

/-- `Forges`, under every key and for every statement, with fewer than `2^33` hash calls. -/
structure ForgesAll {S : Suite} (V : VerifierOf S) (ok : S.cl.Proof → Prop) (G : ForgerOf S)
    (ε : ℝ≥0∞) : Prop where
  accepts : ∀ key st H π, May H (G key st) (some π) → Gives H (V key st π) true ∧ ok π
  fails : ∀ key st (L : S.cl.L), L.length ≤ 2 ^ 42 →
    Pr ((G key st).run S.cl.ro L) (fun o => o.1 = none) ≤ ε
  cost : ∀ key st, (G key st).QBound (2 ^ 33 - 2)

/-- `Suite.evaluate` with the verifier `V`. -/
noncomputable def evaluateWith (V : VerifierOf (C.suite N)) (sk : (C.suite N).ServerKey)
    (tag : (C.suite N).H.Tag) (req : (C.suite N).Request) :
    (C.suite N).M (Option (C.suite N).Response) := do
  let some h := (C.suite N).H.toH (← hash (S := C.suite N) (.ht sk.kid tag)) | pure none
  if ← liftCl (S := C.suite N) (V sk.full ⟨sk.kid, tag, h, req.ct⟩ req.π) then
    some <$> (C.suite N).respond sk.kid tag req.ct (decrypt sk.coins.S req.ct)
  else pure none

/-- How a server reads requests, and how proofs with the property `ok` are written for it. -/
structure Format (C : Consts P) (N : Proofs P C.hashes) (ok : (C.suite N).cl.Proof → Prop) where
  dec : Final.Bytes → Option (C.suite N).Request
  enc : P.Ct → (C.suite N).cl.Proof → Final.Bytes
  dec_enc : ∀ ct π, ok π → dec (enc ct π) = some ⟨ct, π⟩
  take : ∀ ct π, (enc ct π).take (8 * P.ctWords) = ct.enc

variable (T : Setting C N)

/-- The parties of the specification, with a server that reads requests with `dec` and runs `V`. -/
noncomputable def serverWith (dec : Final.Bytes → Option (C.suite N).Request) (V : VerifierOf (C.suite N)) :
    Parties C N ℕ :=
  { attempts T.W with
    blindEval := fun sk info req => (0, ·) <$> match partialInv T.W.tag info, dec req with
      | some t, some r => Option.map T.W.resp <$> (C.seeding N).lift (evaluateWith V sk t r)
      | _, _ => pure none }

/-- The parser of the specification. -/
noncomputable def usualDec (b : Final.Bytes) : Option (C.suite N).Request :=
  partialInv T.W.req (Final.cut b)

/-- With the parser and the verifier of the specification, nothing is changed. -/
theorem serverWith_real :
    serverWith T (usualDec T) (fun key st => (C.suite N).cl.verify st key) = attempts T.W := by
  have e : evaluateWith (fun key st => (C.suite N).cl.verify st key) = (C.suite N).evaluate := by
    funext sk t r
    unfold evaluateWith Suite.evaluate
    congr 1; funext o
    cases (C.suite N).H.toH o <;> rfl
  simp only [serverWith, attempts, e]
  congr 1; funext sk t r
  unfold wEvaluate usualDec
  cases partialInv T.W.tag t <;> cases partialInv T.W.req (Final.cut r) <;> rfl

/-- Completes the ciphertext `r` with a proof from `G`; `none` if `G` fails. -/
noncomputable def attach (enc : P.Ct → (C.suite N).cl.Proof → Final.Bytes) (G : ForgerOf (C.suite N))
    (t pk ref r : Final.Bytes) : (C.suite N).M (Option Final.Bytes) :=
  match partialInv T.W.pk pk, partialInv (kref C) ref, partialInv T.W.tag t, partialInv Ct.enc r with
  | some key, some kid, some tag, some ct => do
    let some A := (C.suite N).H.toA (← hash (S := C.suite N) (.expA key.1.seed)) | pure (some r)
    let some h := (C.suite N).H.toH (← hash (S := C.suite N) (.ht kid tag)) | pure (some r)
    Option.map (enc ct) <$> liftCl (S := C.suite N) (G ⟨key.1.mat, A⟩ ⟨kid, tag, h, ct⟩)
  | _, _, _, _ => pure (some r)

noncomputable def attachB (enc : P.Ct → (C.suite N).cl.Proof → Final.Bytes) (G : ForgerOf (C.suite N))
    (t pk ref r : Final.Bytes) :
    Comp Final.Bytes (RB Final.Bytes Block) (Option Final.Bytes) :=
  (liftR ((C.seeding N).lift (attach T enc G t pk ref r))).subst T.β.lower

variable {T} {V : VerifierOf (C.suite N)} {G : ForgerOf (C.suite N)} {ok : (C.suite N).cl.Proof → Prop} {ε : ℝ≥0∞}
  (φ : Format C N ok)

theorem attach_fails (hG : ForgesAll V ok G ε) (t pk ref r)
    (L : (C.suite N).Logs) (hL : L.2.1.length ≤ 2 ^ 42) :
    Pr ((attach T φ.enc G t pk ref r).run (C.suite N).rom L) (fun o => o.1 = none) ≤ ε := by
  unfold attach
  split
  swap; · exact (pr_eq_zero (by simp)).le.trans zero_le
  rw [run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun o ho => ?_
  split
  swap; · exact (pr_eq_zero (by simp)).le.trans zero_le
  rw [run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun o' ho' => ?_
  split
  swap; · exact (pr_eq_zero (by simp)).le.trans zero_le
  rw [run_map, run_liftCl_rom, Pr_map, Pr_map]
  simp only [Option.map_eq_none_iff]
  exact hG.fails _ _ _ (by rwa [(mem_hash ho').2, (mem_hash ho).2])

theorem attach_cost {w : (C.suite N).Q → ℕ} {n} (hw : ∀ q, w (.inr (.inl q)) ≤ 1)
    (h1 : ∀ s, w (.inl (.expA s)) ≤ 1) (h2 : ∀ a b, w (.inl (.ht a b)) ≤ 1) {enc}
    (hG : ∀ key st, (G key st).QBound n) (t pk ref r) : (attach T enc G t pk ref r).Cost w (2 + n) := by
  unfold attach
  split
  swap; · exact .pure _ _
  refine Cost.bind' (n := 1) (m := 1 + n) ((Cost.ask _).mono (h1 _)) (fun _ => ?_) (by omega)
  split
  swap; · exact .pure _ _
  refine Cost.bind (n := 1) ((Cost.ask _).mono (h2 ..)) fun _ => ?_
  split
  swap; · exact .pure _ _
  exact Cost.map (Cost.subst (fun q => (Cost.ask _).mono (hw q)) (hG _ _)) _

theorem attach_quiet {enc} (t pk ref r) : (attach T enc G t pk ref r).Cost wKid 0 := by
  unfold attach
  split
  swap; · exact .pure _ _
  refine Cost.bind0 (Cost.ask _) fun _ => ?_
  split
  swap; · exact .pure _ _
  refine Cost.bind0 (Cost.ask _) fun _ => ?_
  split
  swap; · exact .pure _ _
  exact Cost.map (Cost.subst (fun q => Cost.ask (Sum.inr (Sum.inl q))) (Cost.zero _)) _

theorem misses_le (hG : ForgesAll V ok G ε)
    (hc : ∀ s, (T.sch.keyGen s).QBound (2 ^ 41)) (t r) :
    Pr (out (unif _) (misses (withParties T (noProof T.W)) (attachB T φ.enc G t) r) []) (· = true) ≤ ε := by
  let X : Comp (TQ C _) (TR C _) _ := Prod.snd <$> (coin T.sch.seed >>= T.sch.keyGen)
  have hX : X.QBound (2 ^ 41) := Cost.map (.sample _ _ _ hc) _
  have e : misses (withParties T (noProof T.W)) (attachB T φ.enc G t) r = (X >>= fun o =>
      liftR (o.elim (pure false) fun o => Option.isNone <$> (C.seeding N).lift
        (attach T φ.enc G t o.2 (T.sch.ref o.1) r))).subst T.β.lower := by
    simp only [misses, Prober.fresh, X, subst_bind, subst_map, subst_coin, _root_.map_bind]
    congr 1; funext o
    rcases o with _ | o
    · rfl
    · exact ((congrArg _ (subst_map ..)).trans (subst_map ..)).symm
  rw [e, out, T.β.law, sim_bind]
  simp only [liftR_raise]
  rw [show ∀ p : PMF ((Bool × T.β.Tab) × _), p.map (fun o => o.1.1) = (p.map Prod.fst).map Prod.fst
    from fun p => (PMF.map_comp ..).symm, run_rom, Pr_map, Pr_map, run_bind, pr_bind_ex]
  refine ex_le_of_le _ fun o ho => ?_
  have hs := Small.run (n := 0) (T.β.raise_qbound hX _) ⟨le_rfl, le_rfl, le_rfl⟩ o ho
  rcases o with ⟨⟨_ | a, tb⟩, s⟩
  · exact (pr_eq_zero (by simp)).le.trans zero_le
  simp only [Option.elim_some, run_map, Pr_map, run_lift_quiet (attach_quiet ..),
    Option.isNone_iff_eq_none]
  exact attach_fails φ hG _ _ _ _ _ (hs.2.1.trans (by norm_num))

theorem attach_answers (hG : ForgesAll V ok G ε) (t) (O sk pk)
    (hk : May O (Prober.fresh (withParties T (noProof T.W))) (some (sk, pk))) (ct : P.Ct) (r')
    (h : May O (attachB T φ.enc G t pk ((withParties T (noProof T.W)).ref sk) ct.enc) (some r')) :
    r'.take (8 * P.ctWords) = ct.enc.take (8 * P.ctWords) ∧
    (Prod.snd <$> (withParties T (serverWith T φ.dec V)).blindEval sk t r').eval O =
      (Prod.snd <$> (withParties T (noProof T.W)).blindEval sk t ct.enc).eval O := by
  obtain ⟨σ, a, g, p⟩ := of_freshKey (T := T) (k := (sk, pk)) (by
    simp only [freshKey, _root_.map_bind]; exact hk)
  obtain ⟨sk, b⟩ := sk
  dsimp only at g p
  subst p
  have f := Seeding.keyFacts T.supported g
  have tk : ct.enc.take (8 * P.ctWords) = ct.enc := List.take_of_length_le ct.length_enc.le
  replace h := may_liftR (may_lower.1 h)
  have e1 : ∀ b, (Prod.snd <$> (withParties T (serverWith T φ.dec V)).blindEval (sk, b) t r').eval O =
      (Prod.snd <$> (serverWith T φ.dec V).blindEval sk t r').eval (zf (T.ext O)) := fun b => by
    rw [eval_map, eval_map]; exact congrArg _ ((T.eval_subst_lower ..).trans (eval_zf ..))
  have e2 : ∀ b, (Prod.snd <$> (withParties T (noProof T.W)).blindEval (sk, b) t ct.enc).eval O =
      (Prod.snd <$> (noProof T.W).blindEval sk t ct.enc).eval (zf (T.ext O)) := fun b => by
    rw [eval_map, eval_map]; exact congrArg _ ((T.eval_subst_lower ..).trans (eval_zf ..))
  rw [e1, e2]
  generalize zf (T.ext O) = H at *
  clear e1 e2 hk
  simp only [serverWith, noProof, tk]
  erw [partialInv_left Ct.enc_injective ct]
  rw [May, eval_induced, attach] at h
  erw [partialInv_left T.pk_inj, partialInv_left kref_inj, partialInv_left Ct.enc_injective] at h
  rcases ht : partialInv T.W.tag t with _ | tag <;> simp only [ht] at h ⊢
  · cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨tk, rfl⟩
  have hA := f.hA
  simp only [eval_bind, eval_hash, PMF.pure_bind, hA] at h
  rcases hh : (C.suite N).H.toH (induced H (.inl (.ht sk.kid tag))) with _ | hv <;> simp only [hh] at h
  · cases (PMF.mem_support_pure_iff ..).1 h
    refine ⟨tk, ?_⟩
    cases φ.dec ct.enc <;>
      simp only [eval_map, eval_induced, evaluateWith, evaluateNoProof, eval_bind, eval_hash,
        PMF.pure_bind, hh, pure_def, eval_pure, PMF.pure_map]
    all_goals rfl
  obtain ⟨_ | π, hπ, e⟩ := may_map h <;> cases e
  obtain ⟨h1, h2⟩ := hG.accepts _ _ _ π (by simpa only [May, eval_liftCl] using hπ)
  refine ⟨φ.take .., ?_⟩
  simp only [φ.dec_enc ct π h2, eval_map, eval_induced, evaluateWith, evaluateNoProof, eval_bind,
    eval_hash, PMF.pure_bind, hh, eval_liftCl, PMF.map_comp]
  erw [h1, PMF.pure_bind, if_pos rfl, eval_map, PMF.map_comp]
  rfl

/-- The probes of the attack on a server without proofs pass, each with its forged proof. -/
theorem forged_ge (hG : ForgesAll V ok G ε)
    (hc : ∀ s, (T.sch.keyGen s).QBound (2 ^ 41)) (A : Probe P) {t F xs δ}
    (h₀ : 1 - δ ≤ (withParties T (noProof T.W)).omuAdv
      (Prober.prober (withParties T (noProof T.W)) Rom t (probeReqs A) F xs)) :
    let S := withParties T (serverWith T φ.dec V)
    1 - (δ + (probeReqs A).length * ε) ≤
      S.omuAdv (dressed S Rom t (attachB T φ.enc G t) (probeReqs A) F xs) :=
  dressed_ge (S := withParties T (noProof T.W))
    (B := (withParties T (serverWith T φ.dec V)).blindEval) (fun O sk pk hk r hr r' h => by
    simp only [probeReqs, flat3, List.mem_flatMap, List.mem_ofFn] at hr
    obtain ⟨a, -, r, -, i, rfl⟩ := hr
    exact attach_answers φ hG t O sk pk hk _ r' h) (fun r _ => misses_le φ hG hc t r) h₀

theorem attachB_cost (hw : ∀ q, Fintype.card (T.β.I q) ≤ 2 ^ 32) {enc}
    (hG : ∀ key st, (G key st).QBound (2 ^ 33 - 2)) (t pk ref r) :
    (attachB T enc G t pk ref r).QBound (2 ^ 65) := by
  refine (qb_lower (n := 2 ^ 33) hw (by norm_num) (Cost.liftR ?_)).mono (by norm_num)
  let w : (C.suite N).Q → ℕ := fun q => 1 + 2 * wKid q
  refine Cost.subst (w := w) (fun q => ?_)
    (attach_cost (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) hG ..)
  rcases q with (_ | _ | _ | _ | _ | _) | q
  case inl.kid =>
    exact .bind' (n := 1) (m := 2) (Cost.ask _) (fun _ =>
      .bind' (n := 1) (m := 1) (Cost.ask _) (fun _ => Cost.ask _) le_rfl) le_rfl
  all_goals exact Cost.ask _

open Nizk
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (T : Setting C (proofs C.hashes c k)) (hW : T.W = C.wire c k) (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)

include h f s in
theorem words_le {π : ClProof c} (e : Sendable (C.clCodec c) c.l c.logN π) :
    ((C.clCodec c).words π).length ≤ 2 ^ 16 := by
  have h1 := (cl_sizes h s).words (clCodec_ok h f) e.1
  have h2 := e.2
  have h3 := s.cl
  change _ ≤ num(digestWords + 1) + (c.μ + 3) * _ + _ + _ at h1
  omega

/-- Requests as in SPEC 9.4. -/
noncomputable def usual : Format C (proofs C.hashes c k) (Sendable (C.clCodec c) c.l c.logN) where
  dec := usualDec T
  enc ct π := T.W.req ⟨ct, π⟩
  dec_enc ct π e := by
    have := words_le h f s e
    have := s.ct
    rw [usualDec, cut_of_lt (by rw [hW, len_wire_req]; dsimp only; omega), partialInv_left T.req_inj]
  take ct π := List.take_left' ct.length_enc

/-- The ciphertext, `z` at the full width of `c.bits` bits for each entry, and the usual words of the rest of the proof. -/
noncomputable def wideEnc (C : Consts P) (x : P.Ct × (Fin (c.J₀ + c.J₁) → ZMod P.q) × ClProof c) :
    Final.Bytes :=
  x.1.enc ++ Hash.bytes (packF c.bits (List.ofFn x.2.1) ++ (C.clCodec c).words x.2.2)

include h f in
theorem wideEnc_inj : Injective (wideEnc (c := c) C) := by
  rintro ⟨a, z, π⟩ ⟨a', z', π'⟩ e
  obtain ⟨e1, e2⟩ := List.append_inj e (a.length_enc.trans a'.length_enc.symm)
  obtain ⟨e3, e4⟩ := List.append_inj (Hash.bytes_injective e2) (by simp [len_packF])
  exact Prod.ext (Ct.enc_injective e1) (Prod.ext
    ((parses_secF f.qc _).inj rfl (congrArg some e3.symm)) ((clCodec_ok h f).words_inj e4))

/-- Requests that carry `z` in full. If the packing of SPEC 6.4 is kept, it bounds the entries of
`z` and the probes of the attack do not pass. -/
noncomputable def wide (hz : packedWords c.bits (c.J₀ + c.J₁) ≤ 2 ^ 10) :
    Format C (proofs C.hashes c k) (SendableWide C) where
  dec b := (partialInv (wideEnc C) (Final.cut b)).map fun x => ⟨x.1, withZ x.2.1 x.2.2⟩
  enc ct π := wideEnc C (ct, TailA.getZ π.msgs, withZ 0 π)
  dec_enc ct π e := by
    have := words_le h f s e.1
    have := s.ct
    rw [cut_of_lt (by simp [wideEnc, Ct.length_enc, len_packF]; omega),
      partialInv_left (wideEnc_inj h f), Option.map_some, e.2]
  take ct π := List.take_left' ct.length_enc

/-- `clReal` is the verifier of the specification. -/
theorem clReal_eq : clReal C c = fun key st => (C.full c k).cl.verify st key := rfl

open Classical in
theorem forgesAll {V : ClVerifier C c} {ok G ε} (e : ∀ key st, Forges (V key) ok (G key st) st (2 ^ 42) ε)
    (hq : ∀ key st, (G key st).QBound (2 ^ 33 - 2)) :
    ForgesAll (S := C.full c k) V ok G ε :=
  ⟨fun key st => (e key st).accepts, fun key st L hL =>
    (congrArg (fun h => Pr ((G key st).run h L) fun o => o.1 = none)
      (congrArg (@ro _ _ · _) (Subsingleton.elim ..))).trans_le ((e key st).fails L hL), hq⟩

end Sylvanite.Witness.Cheat
