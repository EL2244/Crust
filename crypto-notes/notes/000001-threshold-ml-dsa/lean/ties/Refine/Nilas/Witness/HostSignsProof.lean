import Refine.Nilas.Witness.HostSignsRun
import Refine.Nilas.Witness.HostSignsKeys
import Refine.Nilas.Witness.HostProof
import Refine.Nilas.Proof.Stock.Join
import Refine.Nilas.Proof.Signs.Real
import Refine.Nilas.Proof.All
import Fips204.Witness.Positive
import Nilas.Proof.UFew
/-! # The proof that an honest run through the host signs with positive chance -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function MeasureTheory ShortLived.Witness
open Fips204 (verifyInternal keyGenInternal signInternal ml65 ml87 xofOf encodeSig)
set_option maxRecDepth 10000

theorem coupled_back {α β : Type} {R : α → β → Prop} {p : PMF α} {q : PMF β} (c : Coupled R 1 0 p q) {P : α → Prop}
    {Q : β → Prop} (h : ∀ x y, R x y → Q y → P x) : mean q (fun y => ind (Q y)) ≤ mean p fun x => ind (P x) := by
  have both {γ : Type} (r : PMF γ) (S : γ → Prop) : (mean r fun x => ind (S x)) + (mean r fun x => ind (¬ S x)) = 1 := by
    rw [← mean_add, mean_congr r (g' := fun _ => 1) fun x _ => by by_cases e : S x <;> simp [e], mean_const]
  have := c (fun x => ind (¬ P x)) (fun y => ind (¬ Q y)) (fun _ => ind_le_one _) fun x y r => ind_mono fun n e => n (h x y r e)
  rw [one_mul, add_zero] at this
  refine (ENNReal.add_le_add_iff_right (a := mean q fun y => ind (¬ Q y)) (((mean_le _ fun _ _ => ind_le_one _).trans_lt
    ENNReal.one_lt_top).ne)).1 ((both q Q).trans_le ((both p P).ge.trans (add_le_add_right this _)))

variable {Y : Setting} {G : Stream} {Λ : Layout} (S : Stock Y G Λ) (g : Y.Table) (a : Rho × Mat) (z z' : Bytes)
  (d : Ends) (t : NotesE) (m : Nilas.State Y.P Y.I)
abbrev vouchFor (h : Dig) : Nilas.Vouch := ⟨h, [1, 2], PK.of a d.1, ⟨0, 0, []⟩⟩
/-- What the end of a run in the model's game must show. -/
def Shows (h : Dig) (b₁ b₂ b₃ : Prop) : Prop := (Mldsa.Filled (Mldsa.par Y.ids) z ∧ b₁) ∧ (Mldsa.Filled (Mldsa.par Y.ids) z' ∧ b₂) ∧ b₃ ∧ z ≠ z' ∧ m.corrupt = [] ∧
  m.log = [(1, vouchFor a d h, Nilas.formatted [] []), (0, vouchFor a d h, Nilas.formatted [] [])] ∧
  ∀ ℓ < 2, ∃ n ∈ t.runs ℓ, ∃ x ∈ m.runs ℓ, n.stage = 2 ∧ x.answered = 1
def test : Nilas.Code Bytes Y.row.b Prop := do
  let h ← Nilas.G (.list ⟨2, 2, 0, [z, z']⟩)
  let v := Nilas.formatted Nilas.vouchContext (vouchFor a d h).bytes
  let b₁ ← Nilas.onH Y.P Y.I ((programs (S.G' a) Λ (Mldsa.par Y.ids)).verify z v d.2.1)
  let b₂ ← Nilas.onH Y.P Y.I ((programs (S.G' a) Λ (Mldsa.par Y.ids)).verify z' v d.2.2.1)
  let b₃ ← Nilas.onH Y.P Y.I ((programs (S.G' a) Λ ml65).verify (PK.of a d.1).encode (Nilas.formatted [] []) (encodeSig d.2.2.2))
  pure (Shows a z z' d t m h b₁ b₂ b₃)
def Passes : Prop := let X := xofOf (Λ.long fun x => g (.h x)) (S.G' a); let h := g (.list ⟨2, 2, 0, [z, z']⟩)
  let v := Nilas.formatted Nilas.vouchContext (vouchFor a d h).bytes
  Shows a z z' d t m h (verifyInternal (Mldsa.par Y.ids) X Mldsa.used z v d.2.1 = some true)
    (verifyInternal (Mldsa.par Y.ids) X Mldsa.used z' v d.2.2.1 = some true)
    (verifyInternal ml65 X Mldsa.used (PK.of a d.1).encode (Nilas.formatted [] []) (encodeSig d.2.2.2) = some true)
theorem fb {α β : Type} (p : Nilas.Code Bytes Y.row.b α) (f : α → Nilas.Code Bytes Y.row.b β) :
    Common.fixed g (p >>= f) = (Common.fixed g p).bind fun x => Common.fixed g (f x) := fixed_bind g p f
theorem fixed_test : Common.fixed g (test S a z z' d t m) = PMF.pure (Passes S g a z z' d t m) := by
  have v (p pk M σ) := (fixed_onH g _).trans ((programs_standard (S.G' a) Λ p _).2.2 pk M σ)
  refine (fb g _ _).trans ((PMF.pure_bind ..).trans ?_)
  rw [fb, v, PMF.pure_bind, fb, v, PMF.pure_bind, fb, v, PMF.pure_bind]
  rfl

theorem set_of (h : Y.ids ≠ .MlDsa44) : Y.set = 65 ∨ Y.set = 87 := by
  unfold Setting.set; cases e : Y.ids
  exacts [absurd e h, .inl rfl, .inr rfl]
theorem lens_of (h : Y.ids ≠ .MlDsa44) : (Mldsa.par Y.ids).pkLen = (if Y.set = 65 then 1952 else 2592) ∧
    (Mldsa.par Y.ids).sigLen = sigLen Y.set := by
  unfold Setting.set; revert h; cases Y.ids
  exacts [fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩]

variable {S g a z z' d t m}
theorem answered_of {O ps s} (r : Rel O ps s t m) (h : ∀ ℓ < 2, ∃ n ∈ t.runs ℓ, ∃ x ∈ m.runs ℓ, n.stage = 2 ∧ x.answered = 1) :
    Answered s := fun ℓ hℓ => by
  obtain ⟨n, hn, x, hx, two, one⟩ := h ℓ hℓ
  have := r.runs ℓ
  rw [show t.runs ℓ = _ from hn, show m.runs ℓ = _ from hx] at this
  rcases e : s.runs ℓ with _ | u <;> rw [e] at this
  · exact this.elim
  have st := this.2.2.2.2.2.1
  refine ⟨u, rfl, ?_⟩
  rcases e' : u.stage with y | y | y | _ <;> rw [e'] at st
  exacts [by have := st.1; omega, by have := st.1; omega, by
    obtain ⟨-, ⟨_, _, -, -, -, -, -, h, -⟩, -⟩ := st; exact ⟨y, rfl, h.trans one⟩, by have : n.stage = 3 := st; omega]
/-- The crate's verifier takes what the test passes, and it is no win. -/
theorem signed_of (hT : Y.T = 2) (hi : Y.ids ≠ .MlDsa44) (h : Passes S g a z z' d t m) {ps s} (r : Rel (S.O g a) ps s t m)
    (hp : ps.map Party.key = [z, z']) : @Signed Y (S.X (S.O g a)) (output Y (a, [z, z']) d) s := by
  obtain ⟨v₁, v₂, v₃, ne, hc, hl, done⟩ := h
  replace done := answered_of r done
  obtain ⟨t, w₁, w₂, σ⟩ := d
  let _ : nilas.Ext := S.X (S.O g a)
  have hX := (S.runs g a).1
  have st := S.standard g a
  have big := Witness.max_ge
  have hs := set_of hi
  have lz := (len_of_verify v₁.2).trans (lens_of hi).1
  have lz' := (len_of_verify v₂.2).trans (lens_of hi).1
  have l₁ : w₁.length = sigLen Y.set := (Signs.sig_length v₁.2).trans (lens_of hi).2
  have l₂ : w₂.length = sigLen Y.set := (Signs.sig_length v₂.2).trans (lens_of hi).2
  have l₃ : (encodeSig σ).length = 3309 := Signs.sig_length v₃
  obtain ⟨⟨wf, nd⟩, eL⟩ := two_facts hs lz lz' ne
  have sl : sigLen Y.set ≤ 4627 := by unfold sigLen; split <;> omega
  have len : (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a t).encode ++ (terms Witness.plainTerms).bytes ++
      [w₁, w₂].flatten).length ≤ 2 ^ 30 := by
    simp only [List.length_append, Signs.le_len, Signs.byteList_length, encode_len, Witness.plain_bytes, List.length_replicate,
      List.flatten_cons, List.flatten_nil, List.length_cons, List.length_nil, l₁, l₂]; omega
  obtain ⟨rv, ev, hv⟩ := spec_imp_exists (holds_of_decode hX (slice (encodeList Y.set ⟨2, 2, 0, [z, z']⟩)))
  rcases rv with v | _
  swap; · exact absurd wf hv
  have hv := hv.2
  rw [eL] at hv nd
  have eh : bytes v.hash.val = List.ofFn (g (.list ⟨2, 2, 0, [z, z']⟩)) := by
    rw [← S.tables g a (.list ⟨2, 2, 0, [z, z']⟩) ⟨by simp [Nilas.Committee.Ok], by simp [lz, lz']⟩,
      ← ofFn_fix 64 (bytes v.hash.val) (by rw [bytes_length]; exact v.hash.property)]
    exact Eq.trans hv.2.2.2.2.2.2.2.2
      ((ofFn_fix_le 64 _ (by simp [first])).trans (List.take_of_length_le (by simp [first]))).symm
  have text : bytes v.hash.val ++ Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a t).encode ++ (terms Witness.plainTerms).bytes =
      (vouchFor a (t, w₁, w₂, σ) (g (.list ⟨2, 2, 0, [z, z']⟩))).bytes := by rw [eh, Witness.terms_plain]; rfl
  obtain ⟨k, ek, k2, k3, k4⟩ := Signs.check_takes hX hv nd (S := [1, 2]) (vs := [w₁, w₂]) (bytes_slice len) rfl ⟨by simp, by simp⟩
    (by rw [Witness.terms_plain]; exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩) (encode_len _) rfl
    (fun σ h => by rcases List.mem_pair.1 h with rfl | rfl <;> assumption) fun j p σ c1 c2 => by
      rcases j with _ | _ | j
      · cases c1; cases c2; exact ⟨z, rfl, by rw [text]; exact (st.verify ..).2 v₁⟩
      · cases c1; cases c2; exact ⟨z', rfl, by rw [text]; exact (st.verify ..).2 v₂⟩
      · cases c1
  rw [show [1, 2].length = 2 from rfl] at ek
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (verifiesSignature _ _ k 0#u64 (slice []) (slice []) (slice (encodeSig σ)) hX)
  have k5 := k4.trans Witness.terms_plain
  obtain rfl : b = true := hb.2 ⟨⟨(congrArg (·.notBefore) k5).le, Nat.zero_le _⟩, by rw [← bytes_length, slice_nil]; simp, by
    rw [k3, slice_nil, bytes_slice (l₃.le.trans (by decide))]; exact (st.stock ..).2 v₃⟩
  have a1 := congrArg List.length k2
  simp only [nats_length, List.length_cons, List.length_nil] at a1
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (statement_spec v k.signers.deref k.pk.deref k.terms (by
    have a2 := congrArg List.length k3
    have a3 := congrArg (·.free.length) k5
    simp only [bytes_length, encode_len, terms, List.length_nil] at a2 a3
    simp only [deref_val]; omega))
  rw [deref_val, deref_val, a1, ← byteList_of_nats k.signers.val, k2, k3, k4] at hu
  replace hu := hu.trans text
  have e : verdict (output Y (a, [z, z']) (t, w₁, w₂, σ)) = some (some ([1, 2], bytes u.val)) := by
    simp only [verdict, output, value_ok ev, value_ok ek, Option.bind_some, List.mapM_cons, List.mapM_nil, value_ok eb,
      value_ok eu, Option.map_some, Option.pure_def, Option.bind_eq_bind, List.all_cons, List.all_nil, id, Bool.and_true, if_true, k2]
  have log := r.log
  rw [hl] at log
  refine ⟨r.sound, r.corrupt.trans hc, by rw [log]; rfl, done, ⟨_, e⟩, ?_⟩
  rintro (w | ⟨-, w⟩)
  · rw [r.sound] at w; cases w
  rw [e] at w
  simp only [output, eL] at w
  obtain ⟨-, -, -, w | ⟨-, w⟩ | ⟨j, -, p, x, hx, -, -, w⟩⟩ := w
  · exact w ⟨hT.symm, by simp, by simp⟩
  · refine w ⟨(terms Witness.plainTerms, 17), ?_, by rw [Witness.terms_plain]; exact ⟨le_rfl, le_rfl⟩⟩
    rw [bytes_slice len, hT, List.append_assoc, List.drop_left' (by
      simp only [List.length_append, Signs.le_len, Signs.byteList_length, encode_len]; rfl)]
    exact Witness.termsOf_plain _
  · have lp : p < 2 := by
      have := congrArg List.length hp
      rw [List.length_map] at this
      exact (List.getElem?_eq_some_iff.1 (r.parties ▸ hx)).1.trans_eq this
    rw [log, hu, slice_nil] at w
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals simp at w

/-! ## The run as one program on the tables -/
variable (S)
def keptOf (c : Coins × Dig) (k : Option (Bytes × Bytes)) : Bytes × Kept := ((k.map (·.1)).getD [], ⟨c.1, k.map (·.2), c.2⟩)
variable (more : Rho × Mat → Bytes → Bytes → Ends → Nilas.Code Bytes Y.row.b Prop)
def played (a : Rho × Mat) (keys : List (Bytes × Kept)) (z z' : Bytes) : Nilas.Code Bytes Y.row.b Prop := do
  let r ← (((session Y (a, [z, z'])).serve early ⟨[], fun _ => none, 0, []⟩).serve (Nilas.host Y.P Y.I a)
    ⟨keys, [], fun _ => none, 0, []⟩).via (Nilas.signing Y.P Y.I keys)
  let b ← test S a z z' r.1.1 r.1.2 r.2
  let c ← more a z z' r.1.1
  pure (b ∧ c ∧ Live r.1.1)
def twoCoins : Nilas.Code Bytes Y.row.b (Fin 2 → Coins × Dig) :=
  each 2 fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
def whole : Nilas.Code Bytes Y.row.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let c ← twoCoins
  let k₀ ← Nilas.onH Y.P Y.I (Y.K.keygen (c 0).1)
  let k₁ ← Nilas.onH Y.P Y.I (Y.K.keygen (c 1).1)
  if ∀ k ∈ [k₀, k₁], ∃ x ∈ k, fix 32 x.1 ≠ a.1 then
    played S more a [keptOf (c 0) k₀, keptOf (c 1) k₁] (keptOf (c 0) k₀).1 (keptOf (c 1) k₁).1 else pure False

/-- The chance of the program is a lower bound on each value that is 1 where the tests pass. -/
theorem whole_le (ok : Y.Ok) (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) (g : Y.Table) {M : Rho × Mat → Bytes → Bytes → Ends → Prop}
    (hM : ∀ a z z' d, Common.fixed g (more a z z' d) = PMF.pure (M a z z' d)) (Good' : Rho × Mat → List Party → Ends × State → Prop)
    (h : ∀ a ps z z' d m s t, Passes S g a z z' d t m → M a z z' d ∧ Live d → Rel (S.O g a) ps s t m → ps.map Party.key = [z, z'] →
      Good' a ps (d, s)) : Common.fixed g (whole S more) True ≤ mean (unif (Rho × Mat)) fun a => mean (Common.fixed g twoCoins) fun c =>
      ((List.ofFn c).mapM (@enrol (S.X (S.O g a)) Y.ids)).elim 0 fun ps => mean (Common.fixed g ((session Y (a, ps.map Party.key)).serve
        (host S.X (S.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩)) fun u => ind (Good' a ps u) := by
  let C := S.calls hK
  have made (seed) : Common.fixed g (Nilas.onH Y.P Y.I (Y.K.keygen seed)) = PMF.pure (madeOf C g seed) :=
    (C.keys g seed).choose_spec.choose_spec.1
  rw [← mean_ind_true, whole, fb, fixed_sample, mean_bind]
  refine mean_mono _ fun a _ => ?_
  rw [fb, mean_bind]
  refine mean_mono _ fun c _ => ?_
  rw [fb, made, PMF.pure_bind, fb, made, PMF.pure_bind]
  split
  swap; · exact (show mean (PMF.pure False) ind = 0 by simp).trans_le zero_le
  next far =>
  have apart (seed) (h : ∃ x ∈ madeOf C g seed, fix 32 x.1 ≠ a.1) : rhoOf C g seed ≠ a.1 := by
    obtain ⟨x, hx, ne⟩ := h
    have := (((C.keys g seed).choose_spec.choose_spec.2 (fun i => rhoOf C g seed i + 1, 0) fun e => by
      simpa [rhoOf] using congrFun e 0).2 x hx).1
    exact fun e => ne (this.trans e)
  obtain ⟨ps, e, k, good⟩ := enrol_all C g a claim [c 0, c 1] fun x hx => by
    rcases List.mem_pair.1 hx with rfl | rfl <;> exact apart _ (far _ (by simp))
  have pk : ps.map Party.key = [(keptOf (c 0) (madeOf C g (c 0).1)).1, (keptOf (c 1) (madeOf C g (c 1).1)).1] :=
    (List.map_map (g := Prod.fst) (f := fun x : Party => (x.key, x.kept))).symm.trans (congrArg (List.map Prod.fst) k)
  rw [show List.ofFn c = [c 0, c 1] from by simp, show [c 0, c 1].mapM (@enrol (S.X (S.O g a)) Y.ids) = some ps from e,
    Option.elim_some, pk, played, fb,
    show [keptOf (c 0) (madeOf C g (c 0).1), keptOf (c 1) (madeOf C g (c 1).1)] = keysOf ps from k.symm, mean_bind]
  simp only [fb, fixed_test, hM, PMF.pure_bind, show ∀ x : Prop, Common.fixed g (pure x : Nilas.Code Bytes Y.row.b Prop) =
    PMF.pure x from fun _ => rfl, mean_pure]
  exact coupled_back (run_follows C g a ps (fun x => follows claim _ C g a ps x ok good) _
    ⟨ps, [], fun _ => none, 0, [], false, []⟩ ⟨[], fun _ => none, 0, []⟩ ⟨keysOf ps, [], fun _ => none, 0, []⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩) fun u v r w =>
      h a ps _ _ u.1 v.2 u.2 _ (r.1 ▸ w.1) (r.1 ▸ w.2) r.2 pk
theorem signing_ge (hT : Y.T = 2) (ok : Y.Ok) (hi : Y.ids ≠ .MlDsa44) (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) (g : Y.Table) :
    Common.fixed g (whole S fun _ _ _ _ => pure True) True ≤ Common.fixed g (signing S.toOutside g) True := by
  refine (whole_le S _ ok hK g (fun _ _ _ _ => rfl) (fun a ps u => @Signed Y (S.X (S.O g a)) (output Y (a, ps.map Party.key) u.1) u.2 ∧ Live u.1)
    fun a ps z z' d m s t w l r e => by rw [e]; exact ⟨signed_of hT hi w r e, l.2⟩).trans (le_of_eq ?_)
  rw [← mean_ind_true, signing, fb, fixed_sample, mean_bind]
  refine mean_congr _ fun a _ => ?_
  rw [fb, mean_bind]
  refine mean_congr _ fun c _ => ?_
  cases (List.ofFn c).mapM (@enrol (S.X (S.O g a)) Y.ids) with
  | none => exact (show mean (PMF.pure False) ind = 0 by simp).symm
  | some ps =>
    dsimp only
    rw [Option.elim_some, fb, mean_bind]
    exact mean_congr _ fun u _ => (mean_pure _ _).symm

/-! ## A path that passes -/
theorem takes {g : Y.Table} {a : Rho × Mat} {t ctx M} {σ : Sig} (v : Fips204.Derived.Valid σ)
    (acc : Common.fixed g (accepts Nilas.hashH 55 (PK.of a t) (Nilas.formatted ctx M) σ) = PMF.pure True)
    (ball : (Fips204.sampleInBall ml65 (xofOf (Λ.long fun x => g (.h x)) (S.G' a)) Mldsa.used σ.ct).isSome) :
    verifyInternal ml65 (xofOf (Λ.long fun x => g (.h x)) (S.G' a)) Mldsa.used (PK.of a t).encode
      (Nilas.formatted ctx M) (encodeSig σ) = some true := by
  obtain ⟨A, hA, eA⟩ := (S.setAt a).1
  have l := encode_len (PK.of a t)
  obtain ⟨e1, e2⟩ := PK.encode_inj (Fips204.encode_toPK l A)
  have key : Fips204.toPK (PK.of a t).encode A = PK.of a t := by
    have ext : ∀ k k' : PK, k.rho = k'.rho → k.A = k'.A → k.t1 = k'.t1 → k = k' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ a b c => by
      cases a; cases b; cases c; rfl
    exact ext _ _ e1 eA e2
  obtain ⟨s1, d⟩ := Fips204.Derived.decode_of_valid v
  rw [accepts_hashed g _ (fun x hx => out_long _ (S.G' a) hx) _ _ _ _ (v.1.le.trans (by decide))] at acc
  refine (Fips204.agrees _ _ _ _ _ A (by decide) l ?_ (by rw [d]; exact ball)).2 ⟨s1, _, _, _, d, ?_⟩
  · rw [← Fips204.rho_toPK l A, key, ← Fips204.expandA_congr (X := ⟨fun _ _ => 0, S.G' a⟩)
      (X' := xofOf (Λ.long fun x => g (.h x)) (S.G' a)) rfl]
    exact hA
  · rw [key, Fips204.toSig, Fips204.Derived.toVec_ofVec, Fips204.Derived.toVec_ofVec, modq_centred]; exact acc
theorem one_kept {α β : Type} [Fintype α] (f : α → β) : 1 ∈ (keeping f).support :=
  (PMF.mem_support_uniformOfFinset_iff _ _).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩)
theorem back_of_coupled {α β : Type} {R : α → β → Prop} {p : PMF α} {q : PMF β} (c : Coupled R 1 0 p q) {y : β}
    (hy : y ∈ q.support) : ∃ x ∈ p.support, R x y := by
  by_contra h
  have := coupled_back c (P := fun x => R x y) (Q := (· = y)) fun x y' r e => e ▸ r
  rw [mean_congr p (g' := fun _ => 0) (fun x hx => by rw [eq_false fun r => h ⟨x, hx, r⟩, ind_false]), mean_const] at this
  refine hy (le_zero_iff.1 (le_trans ?_ this))
  exact le_trans (by simp) (ENNReal.le_tsum (f := fun u => q u * ind (u = y)) y)

/-! ## Fixed tables -/
theorem row_facts (hT : Y.T = 2) (ok : Y.Ok) : 1 ≤ Y.zBits ∧ 0 < Y.P.cap ∧ 2402 ≤ Y.P.B ∧ Y.row.b ≤ 16 := by
  obtain ⟨T, r, K, ids⟩ := Y
  obtain rfl : T = 2 := hT
  obtain rfl : ShortLived.rows[0] = r := Option.some.inj ok
  exact (by decide : 1 ≤ 18 ∧ 0 < ShortLived.rows[0].cap ∧ 2402 ≤ ShortLived.rows[0].B ∧ ShortLived.rows[0].b ≤ 16)
theorem one_party (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) {g a c x i} (e : @enrol (S.X (S.O g a)) Y.ids c = some x) (hi : x.id = some i)
    (ne : fix 32 (bytes i.public.val) ≠ a.1) : (i.set = Y.ids ∧ fix 32 (bytes i.public.val) ≠ a.1 ∧ ∀ m rnd,
      Common.fixed g (Nilas.onH Y.P Y.I (Y.K.sign (bytes i.secret.val) m rnd)) =
        PMF.pure ((S.O g a).sign Y.set (bytes i.secret.val) m rnd)) ∧ (bytes i.public.val).length = (Mldsa.par Y.ids).pkLen ∧
      ∀ m rnd σ, (S.O g a).sign Y.set (bytes i.secret.val) m rnd = some σ → Mldsa.Filled (Mldsa.par Y.ids) (bytes i.public.val) ∧ verifyInternal (Mldsa.par Y.ids)
        (xofOf (Λ.long fun x => g (.h x)) (S.G' a)) Mldsa.used (bytes i.public.val) m σ = some true := by
  have st := S.standard g a
  obtain ⟨r, er, h1, h2⟩ := spec_imp_exists (from_seed_spec (S.runs g a).1 Y.ids (arr 32#usize c.1))
  unfold enrol at e
  rw [value_ok er, Option.map_some] at e
  obtain rfl : r = some i := (congrArg Party.id (Option.some.inj e)).trans hi
  obtain ⟨c1, c2⟩ := Fips204.correct _ (stock_par Y.ids) (xofOf (Λ.long fun x => g (.h x)) (S.G' a)) Mldsa.used
    (bytes i.public.val) (bytes i.secret.val)
  obtain ⟨made, full⟩ := Option.filter_eq_some_iff.1 ((st.keygen ..).symm.trans h1.symm)
  obtain ⟨l1, l2, paired⟩ := c1 _ made
  have lr : (Fips204.skDecode (Mldsa.par Y.ids) (bytes i.secret.val)).rho.length = 32 := by
    rw [Fips204.skDecode_form]; exact (seed_part (l2 ▸ (lens_par Y.ids).2)).1
  have far : fix 32 (Fips204.skDecode (Mldsa.par Y.ids) (bytes i.secret.val)).rho ≠ a.1 := by
    obtain ⟨A, -, -, -, -, epk, -⟩ := paired
    refine fun c => ne ?_
    rw [epk, Fips204.pkEncode_form, ← ofFn_fix 32 _ lr, fix_append, c]
  refine ⟨⟨h2 i rfl, ne, fun m rnd => ?_⟩, l1, fun m rnd σ h => ?_⟩
  · rw [fixed_onH, (hK _).2.1, Setting.set, st.sign, if_pos l2]
    exact congrArg _ (sign_seed (expandA_apart (S.setAt a).2 _ lr far)).symm
  · rw [Setting.set, st.sign, if_pos l2] at h
    exact ⟨of_decide_eq_true full, (c2 l2 paired m _ [] [] σ).2.1 h⟩
theorem drew_of {g : Y.Table} {a L l w σ₁ σ₂ v O ps s} (h : EndShows g a L l w σ₁ σ₂ v) (e : w.salt = 0 ∧ w.salt' = 0)
    (k : ∀ i < 2, (l i).2 ∈ (keeping Y.shareFrom).support ∧ (l (i + 2)).2 ∈ (keeping Y.nonceFrom).support)
    (r : Rel O ps s v.1.2 v.2) : Drew Y w s := ⟨e.1, e.2, fun ℓ hℓ => by
  obtain ⟨n, hn, x, hx, -, ⟨e1, y, hy, e2⟩, d1, d2⟩ := h.2.2.2.2.2 ℓ hℓ
  have := r.runs ℓ
  rw [show v.1.2.runs ℓ = _ from hn, show v.2.runs ℓ = _ from hx] at this
  rcases e : s.runs ℓ with _ | u <;> rw [e] at this
  · exact this.elim
  obtain ⟨-, -, tie, r1, -, r2⟩ := this.2.2.2.1.2
  refine ⟨u, rfl, _, (congrFun (congrArg Prod.snd tie) 0).trans d2, ?_, ?_⟩
  · rw [show u.share = _ from (congrArg Prod.fst tie).trans d1]
    exact (mem_keeping _ (k ℓ hℓ).1 _).trans (invFun_eq (e1 ▸ r1))
  · exact (mem_keeping _ (k ℓ hℓ).2 _).trans (invFun_eq (e2 ▸ r2 y hy))⟩
/-- What the run on the code inherits from the ends in the model's game. -/
theorem paths (hT : Y.T = 2) (ok : Y.Ok) (hi : Y.ids ≠ .MlDsa44) (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) {g a ps}
    (en : Enrolled S.toOutside g a ps) : let i := (a, ps.map Party.key)
    let run := Common.fixed g ((session Y i).serve (host S.X (S.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩)
    (∀ r ∈ run.support, EachPath S g a ps r.1 r.2 (∃ z z' t m, ps.map Party.key = [z, z'] ∧ Passes S g a z z' r.1 t m ∧
      Rel (S.O g a) ps r.2 t m)) ∧ Reached S g a ps ((·.2) '' run.support) ∧ CanBeCalm g a ps := by
  obtain ⟨⟨c₀, c₁, e⟩, nd, far⟩ := en
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨x₀, e₀, _, ⟨x₁, e₁, _, rfl, rfl⟩, rfl⟩ := e
  obtain ⟨i₀, h₀⟩ := Option.isSome_iff_exists.1 (far x₀ (by simp)).1
  obtain ⟨i₁, h₁⟩ := Option.isSome_iff_exists.1 (far x₁ (by simp)).1
  have k₀ : x₀.key = bytes i₀.public.val := by rw [Party.key, h₀]; rfl
  have k₁ : x₁.key = bytes i₁.public.val := by rw [Party.key, h₁]; rfl
  obtain ⟨g₀, l₀, v₀⟩ := one_party S hK e₀ h₀ (k₀ ▸ (far x₀ (by simp)).2)
  obtain ⟨g₁, l₁, v₁⟩ := one_party S hK e₁ h₁ (k₁ ▸ (far x₁ (by simp)).2)
  have good : Good (S.calls hK) g a [x₀, x₁] := fun x hx i hi => by
    rcases List.mem_pair.1 hx with rfl | rfl
    · obtain rfl : i₀ = i := Option.some.inj (h₀.symm.trans hi); exact g₀
    · obtain rfl : i₁ = i := Option.some.inj (h₁.symm.trans hi); exact g₁
  have ne : x₀.key ≠ x₁.key := by simpa using nd
  obtain ⟨r1, r2, r3, r4⟩ := row_facts hT ok
  obtain ⟨F, iff, shown⟩ := session_ends g a r1 hT (set_of hi) r2 r3 r4 (k₀ ▸ l₀.trans (lens_of hi).1) (k₁ ▸ l₁.trans (lens_of hi).1) ne
    x₀.kept x₁.kept
  have tie := run_follows (S.calls hK) g a _ (fun x => follows claim _ (S.calls hK) g a _ x ok good) (session Y (a, [x₀.key, x₁.key]))
    ⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩ ⟨[], fun _ => none, 0, []⟩ ⟨keysOf [x₀, x₁], [], fun _ => none, 0, []⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩
  have signs {p x} {i : certificate.Identity} (hx : [x₀, x₁][p]? = some x) (h : x.id = some i) (m σ) : σ ∈ (Common.fixed g ((Nilas.signBy Y.P Y.I p m).via
      (Nilas.signing Y.P Y.I [(x₀.key, x₀.kept), (x₁.key, x₁.kept)]))).support ↔
      ∃ n, ((S.O g a).sign Y.set (bytes i.secret.val) m n).map (List.ofFn n ++ ·) = σ := by
    refine (congrArg (σ ∈ PMF.support ·) (fixed_signBy (S.calls hK) g a _ good hx m)).to_iff.trans ((PMF.mem_support_map_iff ..).trans ?_)
    rw [h]; exact ⟨fun ⟨n, _, e⟩ => ⟨n, e⟩, fun ⟨n, e⟩ => ⟨n, PMF.mem_support_uniformOfFintype _, e⟩⟩
  have by₀ := signs (p := 0) rfl h₀
  have by₁ := signs (p := 1) rfl h₁
  refine ⟨fun r hr => ?_, fun w e e' hw => ?_, fun w h =>
    have c := calm_at g a ⟨2, 2, 0, [x₀.key, x₁.key]⟩ ok hT w h; ⟨fun i => (c.1 i).1, _, fun i => (c.1 i).2, c.2⟩⟩
  · obtain ⟨v, hv, er, rel⟩ := mem_of_coupled tie hr
    obtain ⟨a₀, s₁, u₁, p₀, a₁, s₂, u₂, p₁, σ₁, q₁, σ₂, q₂, a₂, y₁, o₁, p₂, a₃, y₂, o₂, p₃, ev⟩ := (iff v).1 hv
    let l : ℕ → LotE := fun i => [a₀, a₁, a₂, a₃].getD i a₀
    have kept : ∀ i < 2, (l i).2 ∈ (keeping Y.shareFrom).support ∧ (l (i + 2)).2 ∈ (keeping Y.nonceFrom).support := fun i h => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [⟨p₀.1, p₂.1⟩, ⟨p₁.1, p₃.1⟩]
    let w₀ : Nilas.Network.Draws := ⟨fun i => if i = 1 then s₁ else s₂, fun i => if i = 1 then u₁ else u₂, 0,
      fun i => if i = 1 then y₁ else y₂, fun i => if i = 1 then o₁ else o₂, 0⟩
    have sh₀ : EndShows g a _ l w₀ σ₁ σ₂ v := ev ▸ shown l w₀ σ₁ σ₂ rfl rfl
    have drew₀ := drew_of sh₀ ⟨rfl, rfl⟩ kept rel
    have done : ∀ ℓ < 2, ∃ n ∈ v.1.2.runs ℓ, ∃ x ∈ v.2.runs ℓ, n.stage = 2 ∧ x.answered = 1 := fun ℓ h =>
      let ⟨n, hn, x, hx, c, _⟩ := sh₀.2.2.2.2.2 ℓ h; ⟨n, hn, x, hx, c⟩
    refine ⟨rel.sound, answered_of rel done, ⟨w₀, drew₀⟩, fun w dw => ?_⟩
    have same : ∀ ℓ < 2, (w₀.s (ℓ + 1), w₀.op (ℓ + 1)) = (w.s (ℓ + 1), w.op (ℓ + 1)) ∧
        (w₀.y (ℓ + 1), w₀.op' (ℓ + 1)) = (w.y (ℓ + 1), w.op' (ℓ + 1)) := fun ℓ h => by
      obtain ⟨u, hu, e, he, b1, b2⟩ := drew₀.2.2 ℓ h
      obtain ⟨u', hu', e', he', b3, b4⟩ := dw.2.2 ℓ h
      obtain rfl : u = u' := Option.some.inj (hu.symm.trans hu')
      obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
      exact ⟨b1.symm.trans b3, b2.symm.trans b4⟩
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ : (s₁ = w.s 1 ∧ u₁ = w.op 1) ∧ y₁ = w.y 1 ∧ o₁ = w.op' 1 :=
      ⟨Prod.mk.inj (same 0 two_pos).1, Prod.mk.inj (same 0 two_pos).2⟩
    obtain ⟨⟨b5, b6⟩, b7, b8⟩ : (s₂ = w.s 2 ∧ u₂ = w.op 2) ∧ y₂ = w.y 2 ∧ o₂ = w.op' 2 :=
      ⟨Prod.mk.inj (same 1 one_lt_two).1, Prod.mk.inj (same 1 one_lt_two).2⟩
    rw [b1, b2, b3, b4, b5, b6, b7, b8] at ev
    rw [b1, b2, b5, b6] at q₁ q₂
    have sh : EndShows g a _ l w σ₁ σ₂ v := ev ▸ shown l w σ₁ σ₂ dw.1 dw.2.1
    obtain ⟨⟨f1, f2, f3, f4⟩, f5, f6, f7, f8, -⟩ := sh
    rw [er]
    refine ⟨f2, fun calm => ⟨(f5 calm).1, fun two ball => ⟨_, _, _, _, rfl, ?_, rel⟩⟩⟩
    have st : statementOf g a ⟨2, 2, 0, [x₀.key, x₁.key]⟩ (w.s 1) (w.op 1) (w.s 2) (w.op 2) =
        vouchFor a v.1.1 (g (.list ⟨2, 2, 0, [x₀.key, x₁.key]⟩)) := congrArg (Nilas.Vouch.mk _ _ · _) (f1.trans f2.symm)
    rw [rel.coins, f6] at two
    rw [st] at q₁ q₂ f8
    obtain ⟨n₁, q₁⟩ := (by₀ _ _).1 q₁
    obtain ⟨n₂, q₂⟩ := (by₁ _ _).1 q₂
    rcases σ₁ with _ | σ₁ <;> rcases σ₂ with _ | σ₂ <;> try cases two
    obtain ⟨τ₁, u₁, rfl⟩ := Option.map_eq_some_iff.1 q₁
    obtain ⟨τ₂, u₂', rfl⟩ := Option.map_eq_some_iff.1 q₂
    refine ⟨?_, ?_, takes S (f5 calm).2.1 (f2 ▸ (f5 calm).2.2) ball, ne, f7, f8, done⟩
    · rw [f3.trans (List.drop_left' List.length_ofFn)]; have := v₀ _ _ _ u₁; rwa [← k₀] at this
    · rw [f4.trans (List.drop_left' List.length_ofFn)]; have := v₁ _ _ _ u₂'; rwa [← k₁] at this
  · have pick (i : certificate.Identity) (m) : ∃ rnd, (∃ rnd, ((S.O g a).sign Y.set (bytes i.secret.val) m rnd).isSome) →
        ((S.O g a).sign Y.set (bytes i.secret.val) m rnd).isSome := by
      by_cases c : ∃ rnd, ((S.O g a).sign Y.set (bytes i.secret.val) m rnd).isSome
      exacts [⟨c.choose, fun _ => c.choose_spec⟩, ⟨0, fun h => absurd h c⟩]
    let M := Nilas.formatted Nilas.vouchContext (statementOf g a ⟨2, 2, 0, [x₀.key, x₁.key]⟩ (w.s 1) (w.op 1) (w.s 2) (w.op 2)).bytes
    obtain ⟨n₀, c₀⟩ := pick i₀ M
    obtain ⟨n₁, c₁⟩ := pick i₁ M
    have sh := shown (fun _ => (0, 1)) w (((S.O g a).sign Y.set (bytes i₀.secret.val) M n₀).map (List.ofFn n₀ ++ ·))
      (((S.O g a).sign Y.set (bytes i₁.secret.val) M n₁).map (List.ofFn n₁ ++ ·)) e e'
    obtain ⟨r, hr, -, rel⟩ := back_of_coupled tie ((iff _).2 ⟨(0, 1), _, w.op 1, ⟨one_kept _, (hw 1 (by simp)).1⟩, (0, 1), _, w.op 2,
      ⟨one_kept _, (hw 2 (by simp)).1⟩, _, (by₀ M _).2 ⟨n₀, rfl⟩,
      _, (by₁ M _).2 ⟨n₁, rfl⟩, (0, 1), _, w.op' 1,
      ⟨one_kept _, (hw 1 (by simp)).2⟩, (0, 1), _, w.op' 2, ⟨one_kept _, (hw 2 (by simp)).2⟩, rfl⟩)
    refine ⟨r.2, ⟨r, hr, rfl⟩, drew_of sh ⟨e, e'⟩ (fun _ _ => ⟨one_kept _, one_kept _⟩) rel, fun vo => ?_⟩
    have eM : M = Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨g (.list ⟨2, 2, 0, [x₀.key, x₁.key]⟩), [1, 2],
        (worth g a [x₀, x₁] w).pk, ⟨0, 0, []⟩⟩) :=
      congrArg (fun k => Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes
        ⟨g (.list ⟨2, 2, 0, [x₀.key, x₁.key]⟩), [1, 2], k, ⟨0, 0, []⟩⟩)) sh.1.1
    obtain ⟨τ₀, t₀⟩ := Option.isSome_iff_exists.1 (c₀ (eM ▸ vo x₀ (by simp) i₀ h₀))
    obtain ⟨τ₁, t₁⟩ := Option.isSome_iff_exists.1 (c₁ (eM ▸ vo x₁ (by simp) i₁ h₁))
    rw [rel.coins, sh.2.2.1, t₀, t₁]; rfl
theorem EachPath.imp {g : Y.Table} {a ps d s} {P P' : Prop} (h : EachPath S g a ps d s P) (i : P → P') : EachPath S g a ps d s P' :=
  ⟨h.1, h.2.1, h.2.2.1, fun w dw => ⟨(h.2.2.2 w dw).1, fun c => ⟨((h.2.2.2 w dw).2 c).1, fun x y => i (((h.2.2.2 w dw).2 c).2 x y)⟩⟩⟩

theorem third (ρ₁ ρ₂ : Rho) : ∃ ρ : Rho, ρ₁ ≠ ρ ∧ ρ₂ ≠ ρ := by
  obtain ⟨x, h1, h2⟩ : ∃ x : Fin 256, ρ₁ 0 ≠ x ∧ ρ₂ 0 ≠ x := by
    generalize ρ₁ 0 = u, ρ₂ 0 = v
    by_cases a : u ≠ 0 ∧ v ≠ 0; · exact ⟨0, a⟩
    by_cases b : u ≠ 1 ∧ v ≠ 1; · exact ⟨1, b⟩
    exact ⟨2, by rintro rfl; simp_all, by rintro rfl; simp_all⟩
  exact ⟨fun _ => x, fun e => h1 (congrFun e 0), fun e => h2 (congrFun e 0)⟩

/-- The table with h for H and zeros at all other points. -/
def calm (Y : Setting) (h : Bytes → Out) : Y.Table
  | .h x => h x | .list _ => 0 | .share .. => (0, 0) | .key .. => 0 | .turn _ => 0 | .nonce .. => (0, 0) | .spin .. => 0
/-- The first share is 1 in its first place, and the first nonce cancels the shift. -/
def lively : Nilas.Network.Draws := ⟨fun i => if i = 1 then (Nilas.unit 0, 0) else 0, 0, 0, 0, 0, 0⟩
theorem last_ball : sampleInBall (fun i => Quietly.pat i) 255 = 1 ∨ sampleInBall (fun i => Quietly.pat i) 255 = -1 := by decide +kernel
theorem live_one : high (Nilas.turned 0 [image (fun _ _ _ => 8192) (lively.s 1), image (fun _ _ _ => 8192) (lively.s 2)]) 0 = 1 := by
  have two (u v : Vec 6 Fq) : Nilas.turned 0 [u, v] = u + v := by simp [Nilas.turned, Nilas.turn, List.zipIdx, rot_zero]
  rw [two, show lively.s 2 = 0 from rfl, image_zero, add_zero, show lively.s 1 = (Nilas.unit 0, 0) from rfl, image, Nilas.app_unit,
    modq_zero, add_zero, Fin.val_zero, Nat.cast_zero, rot_zero]
  decide +kernel
theorem live_key : high (Nilas.turned 0 [image (fun _ _ _ => 8192) (lively.s 1), image (fun _ _ _ => 8192) (lively.s 2)]) ≠ 0 :=
  fun c => absurd (live_one.symm.trans (congrFun c 0)) (by decide)
theorem live_response (κ : Fin 16) : modq ((Nilas.responses 0 0 (sampleInBall fun i => Quietly.pat i) [1, 2] lively.s
    fun i => if i = 1 then Nilas.Network.cancel 0 else 0).sum + Nilas.unit κ) ≠ 0 := fun e => by
  have off (k : Fin 16) : Nilas.unit k 255 = 0 := if_neg fun c => by
    have := congrArg Fin.val c
    rw [finProdFinEquiv_apply_val] at this
    have := k.isLt
    simp at *; omega
  have one (c : Fin 256 → ℤ) : scale c (Nilas.unit 0) 255 = c 255 := by
    rw [scale, ringMul, Finset.sum_eq_single 0 (fun j _ ne => by
      exact mul_eq_zero_of_right _ (if_neg fun c => ne (Prod.mk.inj (finProdFinEquiv.injective c)).2)) (by simp)]
    exact mul_one _
  have := congrFun e 255
  simp only [modq, Nilas.responses, Nilas.response, Nilas.turn, lively, Nilas.Network.cancel, List.zipIdx, List.map, List.sum_cons,
    List.sum_nil, Pi.add_apply, Pi.zero_apply, Pi.neg_apply, if_true, OfNat.ofNat_ne_one, if_false, Prod.fst_zero, neg_zero, rot_zero,
    scale_zero, off, one, add_zero, zero_add] at this
  rcases last_ball with c | c <;> rw [c] at this <;> exact absurd this (by decide)

theorem whole_reached (row K s) (ok : (⟨2, row, K, s⟩ : Setting).Ok) (hi : s ≠ .MlDsa44) (hK : K.Standard G Λ (Mldsa.par s))
    (hG : Expands G (Mldsa.par s)) (S : Stock ⟨2, row, K, s⟩ G Λ) (more)
    (hm : ∀ g : Setting.Table ⟨2, row, K, s⟩, (∀ a ct, ct.length = 48 → (Fips204.sampleInBall ml65 (xofOf (Λ.long fun x => g (.h x))
      (S.G' a)) Mldsa.used ct).isSome) → ∀ a z z' d, high d.1 0 = 1 → True ∈ (Common.fixed g (more a z z' d)).support) :
    ∃ g, True ∈ (Common.fixed g (whole S more)).support := by
  obtain ⟨ρ₁, ρ₂, ne, hA⟩ := hG
  obtain ⟨ρ, n1, n2⟩ := third ρ₁ ρ₂
  let Y : Setting := ⟨2, row, K, s⟩
  let p := Mldsa.par s
  have hp : p = ml65 ∨ p = ml87 := by
    unfold p; revert hi; cases s
    exacts [fun h => absurd rfl h, fun _ => .inl rfl, fun _ => .inr rfl]
  let T := Quietly.table p ρ₁ ρ₂
  let h := Λ.blocks T
  let a : Rho × Mat := (ρ, fun _ _ _ => 8192)
  have hT : Λ.long h = T := long_blocks Λ T
  obtain ⟨k1, k2, k3⟩ := hK h
  rw [hT] at k1 k2 k3
  let seed : ℕ → Coins := fun j _ => if j = 0 then 0 else 1
  let rho : ℕ → Rho := fun j => if j = 0 then ρ₁ else ρ₂
  have keys (j : ℕ) : ∃ pk sk, keyGenInternal p (xofOf T G) Mldsa.used (List.ofFn (seed j)) = some (pk, sk) ∧ fix 32 pk = rho j ∧
      Mldsa.Filled p pk ∧ ∀ M, ∃ σ, signInternal p (xofOf T G) Mldsa.used sk M (List.ofFn (0 : Coins)) = some σ ∧
        verifyInternal p (xofOf T (S.G' a)) Mldsa.used pk M σ = some true := by
    obtain ⟨A, ends, full⟩ := hA (rho j) (by unfold rho; split <;> simp)
    obtain ⟨sk, e⟩ := Quietly.keyGen_ones hp (ρ₁ := ρ₁) (ρ₂ := ρ₂) (seed j) (rho j) (by
      unfold seed rho; split <;> simp) ends
    obtain ⟨c1, c2⟩ := Fips204.correct p (stock_par s) (xofOf T G) Mldsa.used _ _
    obtain ⟨m1, m2, paired⟩ := c1 _ e
    have fx : fix 32 (keyOfOnes p (rho j) A) = rho j := by rw [keyOfOnes, Fips204.pkEncode_form]; exact fix_append _ _
    obtain ⟨q1, q2⟩ := seed_part (x := keyOfOnes p (rho j) A) (m1 ▸ (lens_par s).1)
    rw [show Fips204.part (keyOfOnes p (rho j) A) 0 32 = (Fips204.pkDecode p (keyOfOnes p (rho j) A)).1 by rw [Fips204.pkDecode_form]] at q1 q2
    refine ⟨_, _, e, fx, full, fun M => ?_⟩
    obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (Quietly.sign_any hp m2 paired M 0)
    refine ⟨σ, eσ, (verify_seed ?_).trans ((c2 m2 paired _ _ [] [] σ).2.1 eσ)⟩
    refine expandA_apart (S.setAt a).2 _ q1 ((q2.trans fx).trans_ne ?_)
    unfold rho; split <;> assumption
  choose pk sk e1 e2 full σ e4 e5 using keys
  have e3 (j) := (full j).1
  have far : pk 0 ≠ pk 1 := fun c => ne ((e2 0).symm.trans ((congrArg (fix 32) c).trans (e2 1)))
  have lens := (lens_of (Y := Y) hi).1
  refine ⟨calm Y h, ?_⟩
  have mem {α β : Type} {p : Nilas.Code Bytes Y.row.b α} {f : α → Nilas.Code Bytes Y.row.b β} {x y}
      (hx : x ∈ (Common.fixed (calm Y h) p).support) (hy : y ∈ (Common.fixed (calm Y h) (f x)).support) :
      y ∈ (Common.fixed (calm Y h) (p >>= f)).support := by
    rw [fb]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, hy⟩
  have made (j) : some (pk j, sk j) ∈ (Common.fixed (calm Y h) (Nilas.onH Y.P Y.I (K.keygen (seed j)))).support := by
    rw [fixed_onH, show (fun x => calm Y h (.h x)) = h from rfl, k1, e1, screened, Option.filter_some, if_pos (decide_eq_true (full j))]
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  refine mem (x := a) (by rw [fixed_sample]; exact PMF.mem_support_uniformOfFintype _) (mem (x := fun j : Fin 2 => ((seed j, 0) : Coins × Dig)) ?_
    (mem (made 0) (mem (made 1) ?_)))
  · rw [twoCoins, fixed_each, PMF.mem_support_iff, each_apply]
    refine Finset.prod_ne_zero_iff.2 fun j _ => (PMF.mem_support_iff _ _).1 (mem (x := seed j) ?_ (mem (x := 0) ?_ ?_))
    · rw [fixed_sample]; exact PMF.mem_support_uniformOfFintype _
    · rw [fixed_sample]; exact PMF.mem_support_uniformOfFintype _
    · exact (PMF.mem_support_pure_iff _ _).2 rfl
  rw [if_pos fun k hk => by
    rcases List.mem_pair.1 hk with rfl | rfl
    exacts [⟨_, rfl, (e2 0).trans_ne n1⟩, ⟨_, rfl, (e2 1).trans_ne n2⟩]]
  obtain ⟨r1, r2, r3, r4⟩ := row_facts (Y := Y) rfl ok
  obtain ⟨F, iff, shown⟩ := session_ends (Y := Y) (calm Y h) a r1 rfl (set_of hi) r2 r3 r4 ((e3 0).trans lens) ((e3 1).trans lens) far
    ⟨seed 0, some (sk 0), 0⟩ ⟨seed 1, some (sk 1), 0⟩
  obtain ⟨sup, quiet⟩ := calm_at (Y := Y) (calm Y h) a ⟨2, 2, 0, [pk 0, pk 1]⟩ ok rfl lively fun i => by
    unfold lively; dsimp only; split
    exacts [⟨Nilas.Network.size_unit 0, by simp [size_zero]⟩, by simp [size_zero]]
  let w : Nilas.Network.Draws := { lively with y := fun i => if i = 1 then Nilas.Network.cancel 0 else 0 }
  let st := statementOf (Y := Y) (calm Y h) a ⟨2, 2, 0, [pk 0, pk 1]⟩ (w.s 1) (w.op 1) (w.s 2) (w.op 2)
  let M := Nilas.formatted Nilas.vouchContext st.bytes
  have signs (j) (hj : j < 2) : some (List.ofFn (0 : Coins) ++ σ j M) ∈ (Common.fixed (calm Y h) ((Nilas.signBy Y.P Y.I j M).via
      (Nilas.signing Y.P Y.I [(pk 0, ⟨seed 0, some (sk 0), 0⟩), (pk 1, ⟨seed 1, some (sk 1), 0⟩)]))).support := by
    have one (j) : some (List.ofFn (0 : Coins) ++ σ j M) ∈ (Common.fixed (calm Y h) (Nilas.onH Y.P Y.I
        (K.signer List.ofFn ⟨seed j, some (sk j), 0⟩ M))).support := by
      rw [fixed_onH, show (fun x => calm Y h (.h x)) = h from rfl]
      refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
      show _ ∈ (Common.fixed h (Prog.bind (K.sign (sk j) _ 0) _)).support
      rw [fixed_bind, k2, e4, PMF.pure_bind]; exact (PMF.mem_support_pure_iff _ _).2 rfl
    show _ ∈ (Common.fixed (calm Y h) (Prog.bind (Nilas.signing Y.P Y.I _ (.inr (j, _))) .ret)).support
    rw [fixed_bind]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, one _, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  have sh := shown (fun _ => (0, 1)) w (some (List.ofFn (0 : Coins) ++ σ 0 M)) (some (List.ofFn (0 : Coins) ++ σ 1 M)) rfl rfl
  have hv := (iff _).2 ⟨(0, 1), _, w.op 1, ⟨one_kept _, (sup 1).1⟩, (0, 1), _, w.op 2, ⟨one_kept _, (sup 2).1⟩, _, signs 0 two_pos, _,
    signs 1 one_lt_two, (0, 1), _, w.op' 1, ⟨one_kept _, (sup 1).2⟩, (0, 1), _, w.op' 2, ⟨one_kept _, (sup 2).2⟩, rfl⟩
  change F (0, 1) (w.s 1) (w.op 1) (0, 1) (w.s 2) (w.op 2) _ _ (0, 1) (w.y 1) (w.op' 1) (0, 1) (w.y 2) (w.op' 2) ∈ _ at hv
  generalize F .. = v at sh hv
  obtain ⟨⟨f1, f2, f3, f4⟩, f5, -, f7, f8, f9⟩ := sh
  obtain ⟨g1, g2, g3⟩ := f5 quiet
  have ball (a ct) (l : ct.length = 48) : (Fips204.sampleInBall ml65 (xofOf (Λ.long fun x => calm Y h (.h x)) (S.G' a))
      Mldsa.used ct).isSome := by
    rw [show (Λ.long fun x => calm Y h (.h x)) = T from hT]; exact Quietly.ball_ends (.inl l) ml65 (.inl rfl)
  have est : st = vouchFor a v.1.1 (calm Y h (.list ⟨2, 2, 0, [pk 0, pk 1]⟩)) := congrArg (Nilas.Vouch.mk _ _ · _) (f1.trans f2.symm)
  have back (x : Bytes) : got (vouched (some (List.ofFn (0 : Coins) ++ x))) = x := List.drop_left' List.length_ofFn
  have fine (j) : verifyInternal p (xofOf (Λ.long h) (S.G' a)) Mldsa.used (pk j) (Nilas.formatted Nilas.vouchContext
      (vouchFor a v.1.1 (calm Y h (.list ⟨2, 2, 0, [pk 0, pk 1]⟩))).bytes) (σ j M) = some true := by rw [← est, hT]; exact e5 j M
  refine mem hv (mem (x := True) ?_ (mem (hm _ ball _ _ _ _ ((congrFun (congrArg PK.t1 (f2.trans f1.symm)) 0).trans live_one)) ((PMF.mem_support_pure_iff _ _).2 (eq_true ⟨trivial, trivial, ?_, ?_⟩).symm)))
  · rw [fixed_test, PMF.mem_support_pure_iff]
    refine (eq_true ⟨?_, ?_, takes S g2 (f2 ▸ g3) (ball _ _ g2.1), far, f7, est ▸ f8, fun ℓ hℓ =>
      let ⟨n, hn, x, hx, c, _⟩ := f9 ℓ hℓ; ⟨n, hn, x, hx, c⟩⟩).symm
    · rw [f3.trans (back _)]; exact ⟨full 0, fine 0⟩
    · rw [f4.trans (back _)]; exact ⟨full 1, fine 1⟩
  · exact (congrArg PK.t1 (f2.trans f1.symm)).trans_ne live_key
  · have out (x : Bytes) (l : x.length = 48) : h x = fun i : Fin 256 => Quietly.pat i := by
      rw [← out_long h G (x := x) (.inl (by omega)), hT]
      funext i
      have := i.isLt
      show (if c : i.val < 1024 then T x ⟨i.val, c⟩ else 0) = _
      rw [dif_pos (by omega)]
      exact (if_neg (by omega)).trans (if_neg (by omega))
    rw [g1]
    unfold Nilas.Network.values
    dsimp only
    rw [show ∀ x, Nilas.hashOf (calm Y h) (take 48 x) = fun i : Fin 256 => Quietly.pat i from fun x => out _ (by
      simp only [take, List.length_take, List.length_ofFn]; rfl)]
    exact live_response _

theorem hostSigns : HostSigns := by
  refine ⟨⟨fun _ => triples (.replicate 256 8192), fun p hp => ⟨0, 1, fun e => by simpa using congrFun e 0, fun ρ _ => ?_⟩⟩,
    fun row K s G Λ ok hi hK S => ⟨fun g a ps en => ?_, fun hG => ?_⟩⟩
  · exact ⟨.replicate _ (.replicate _ (.replicate 256 8192)), (Fips204.every_eq_some _ _).2 fun r =>
      (Fips204.every_eq_some _ _).2 fun c => by rw [rej_triples rfl]; simp, Quietly.ones_filled (by simpa using hp) ρ⟩
  · obtain ⟨h1, h2⟩ := paths S rfl ok hi hK en
    exact ⟨fun r hr => (h1 r hr).imp S fun ⟨z, z', t, m, e, p, rel⟩ => by rw [e]; exact signed_of rfl hi p rel e, h2⟩
  obtain ⟨g, hg⟩ := whole_reached row K s ok hi hK hG S (fun _ _ _ _ => pure True) fun _ _ _ _ _ _ _ =>
    (PMF.mem_support_pure_iff _ _).2 rfl
  let _ : ∀ z : Nilas.Point Bytes row.b, MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Nilas.Point Bytes row.b, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z : Nilas.Point Bytes row.b, Countable z.Ans := fun z => by cases z <;> infer_instance
  refine lt_of_lt_of_le ?_ (lintegral_mono fun g => (mean_ind_true _).le.trans (signing_ge S rfl ok hi hK g))
  refine lt_of_lt_of_le ?_ (Common.drawn _ _ _ Nilas.Point.law (whole S fun _ _ _ _ => pure True) ind).le
  refine lt_of_lt_of_le ?_ (mean_ind_true _).ge
  exact pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 (Fips204.Witness.support_lazy _ g
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ e => by cases e) hg))
end Refine.Nilas.Code
