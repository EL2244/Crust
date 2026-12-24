import Refine.Nilas.Witness.OwnSet
import Refine.Nilas.Witness.SeededProof
import Refine.Nilas.Witness.LeakProof
/-! # The proof of the wins with identity keys of ML-DSA-65 -/
noncomputable section
namespace Refine.Nilas.Code.Own
open Common Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nilas Classical MeasureTheory ShortLived.Witness Function
set_option maxRecDepth 10000
variable (row : ShortLived.Row)
abbrev owned : Setting := ⟨2, row, laxOwn, .MlDsa65⟩
def answers (g : (owned row).Table) (a : Rho × Mat) : Answers where
  h x := g (.h x)
  mat _ := a.2
  keygen _ _ := some (zeroKey 0, [])
  sign _ _ _ _ := some (.replicate 3309 0)
  verify s pk m σ := decide (s = 65 ∨ s = 0 → σ.length = 3309 ∧ (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome ∧
    Common.fixed g (accepts Nilas.hashH 55 (keyOf (fun _ => a.2) pk) m (sigOf σ)) = PMF.pure True)
def ownCalls : Calls (owned row) where
  toOutside := outsideWith _ (answers row) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => by
    have := Witness.max_ge
    refine ⟨fun _ _ k h => ?_, fun _ _ _ _ σ h => ?_⟩
    · obtain rfl := Option.some.inj h; simp only [zeroKey, encode_len, List.length_nil]; omega
    · obtain rfl := Option.some.inj h; simp only [List.length_replicate]; omega
  mat a _ := a.2
  own _ := rfl
  keys _ _ := ⟨fix 32 (zeroKey 0), _, rfl, fun _ _ => ⟨rfl, fun x hx => by
    obtain rfl := Option.some.inj hx; exact ⟨rfl, fun _ _ => rfl⟩⟩⟩
  vouch _ _ _ _ _ _ _ := rfl
  stock _ _ _ _ _ _ _ v := of_decide_eq_true v (.inr rfl)
  wider _ _ _ _ _ v := decide_eq_true fun _ => of_decide_eq_true v (.inl rfl)
theorem own_verify (g a s pk m σ) : ((ownCalls row).O g a).verify s pk m σ = true ↔ (s = 65 ∨ s = 0 → σ.length = 3309 ∧
    (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome ∧
    Common.fixed g (accepts Nilas.hashH 55 (keyOf (fun _ => a.2) pk) m (sigOf σ)) = PMF.pure True) := by
  simp only [ownCalls, outsideWith, oraclesWith, answers, decide_eq_true_eq]
/-- Under a key of vector 0, with any seed, the crate's call of Verify takes the signature that three hash calls give. -/
theorem takes (g : (owned row).Table) (a : Rho × Mat) (ρ : Rho) (m : Bytes) {s : ℕ} :
    (Fips204.encodeSig (zeroAt (fun y => g (.h y)) (ρ, a.2) m)).length = 3309 ∧
    ((ownCalls row).O g a).verify s (PK.of (ρ, a.2) 0).encode m (Fips204.encodeSig (zeroAt (fun y => g (.h y)) (ρ, a.2) m)) = true := by
  obtain ⟨s1, s2, s3⟩ := sig_zero (ct := (zeroAt (fun y => g (.h y)) (ρ, a.2) m).ct)
    (by rw [zeroAt, take, List.length_take, List.length_ofFn]; rfl)
  have acc := accepts_zero (g := g) (hash := Nilas.hashH) (fun _ => rfl) (ρ, a.2) m
  have eta : (⟨_, 0, fun _ => false⟩ : Sig) = zeroAt (fun y => g (.h y)) (ρ, a.2) m := rfl
  rw [show (⟨(zeroAt (fun y => g (.h y)) (ρ, a.2) m).ct, 0, fun _ => false⟩ : Sig) = _ from eta] at s1 s2 s3
  refine ⟨s1, ?_⟩
  rw [own_verify, keyOf_zero (ρ, a.2), s3]
  exact fun _ => ⟨s1, s2, acc⟩
def pairOf0 : Nilas.Committee Bytes := ⟨2, 2, 0, [zeroKey 0, zeroKey 1]⟩
def ownList : Bytes := encodeList 65 pairOf0
def ownCert (p σ₁ σ₂ : Bytes) : Bytes := 2 :: 1 :: 2 :: (p ++ (.replicate 17 0 ++ (σ₁ ++ σ₂)))
def vm (h : Dig) (a : Rho × Mat) : Bytes :=
  Nilas.formatted Nilas.vouchContext (List.ofFn h ++ Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a 0).encode ++ (⟨0, 0, []⟩ : Nilas.Terms).bytes)
def output (a : Rho × Mat) (s₁ s₂ s : Sig) : Output :=
  ⟨slice ownList, slice (ownCert (PK.of a 0).encode (Fips204.encodeSig s₁) (Fips204.encodeSig s₂)), 0#u64, slice [], slice [],
    [slice (Fips204.encodeSig s)]⟩
/-- The forger, on any way to call the oracles. -/
def forge {Q : Type} {R : Q → Type} (look : (z : Nilas.Point Bytes row.b) → Prog Q R z.Ans) (a : Rho × Mat) : Prog Q R Output := do
  let h ← look (.list pairOf0)
  let s₁ ← zeroSig (fun x => look (.h x)) ((fun _ => 0 : Rho), a.2) (vm h a)
  let s₂ ← zeroSig (fun x => look (.h x)) ((fun _ => 1 : Rho), a.2) (vm h a)
  pure (output a s₁ s₂ (← zeroSig (fun x => look (.h x)) a (Nilas.formatted [] [])))
theorem keys_ne : zeroKey 0 ≠ zeroKey 1 := fun c => by
  have := (PK.encode_inj c).1
  exact absurd (congrFun this 0) (by decide)
theorem l_ok : pairOf0.Ok := ⟨le_rfl, le_rfl, by decide, Nat.two_pow_pos 64, rfl⟩
theorem l_len : ∀ k ∈ pairOf0.keys, k.length = if 65 = 65 then 1952 else 2592 := fun k hk => by
  simp only [pairOf0, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> exact encode_len _
theorem the_list : ownList.length = 11 + 2 * 1952 ∧ ListGood ownList ∧ listOf ownList = (pairOf0, 65) := by
  obtain ⟨l, wf, e⟩ := Witness.listOf_encode (L := pairOf0) (.inl rfl) l_ok l_len
  refine ⟨l, ⟨wf, ?_⟩, e⟩
  rw [ownList, e]
  simpa [pairOf0] using keys_ne

theorem cert_facts {p σ₁ σ₂ : Bytes} (lp : p.length = 1952) (l1 : σ₁.length = 3309) (l2 : σ₂.length = 3309) :
    let c := ownCert p σ₁ σ₂
    c.length = 8590 ∧ (c.getD 0 0).val = 2 ∧ (c.getD 1971 0).val = 0 ∧ ((c.drop 1).take 2).map Fin.val = [1, 2] ∧
    (c.drop 3).take 1952 = p ∧ number ((c.drop 1955).take 8) = 0 ∧ number ((c.drop 1963).take 8) = 0 ∧
    (c.drop 1972).take 3309 = σ₁ ∧ (c.drop 5281).take 3309 = σ₂ := by
  intro c
  have d3 : c.drop 3 = p ++ (.replicate 17 0 ++ (σ₁ ++ σ₂)) := rfl
  have d (k : ℕ) : c.drop (3 + (1952 + k)) = (List.replicate 17 0 ++ (σ₁ ++ σ₂)).drop k := by
    rw [← List.drop_drop, d3, ← List.drop_drop, List.drop_left' lp]
  have e (k : ℕ) : c.drop (3 + (1952 + (17 + k))) = (σ₁ ++ σ₂).drop k := by
    rw [d, ← List.drop_drop, List.drop_left' List.length_replicate]
  have zero (n : ℕ) : number (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, number_cons, ih]; rfl
  refine ⟨?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [c, ownCert, List.length_cons, List.length_append, lp, l1, l2, List.length_replicate]
  · rw [Witness.getD_drop, show 1971 = 3 + (1952 + 16) from rfl, d]; rfl
  · rw [d3, List.take_left' lp]
  · rw [show 1955 = 3 + (1952 + 0) from rfl, d, List.drop_zero, List.take_append_of_le_length (by simp), List.take_replicate]; exact zero _
  · rw [show 1963 = 3 + (1952 + 8) from rfl, d, List.drop_append_of_le_length (by simp), List.drop_replicate,
      List.take_append_of_le_length (by simp), List.take_replicate]; exact zero _
  · rw [show 1972 = 3 + (1952 + (17 + 0)) from rfl, e, List.drop_zero, List.take_left' l1]
  · rw [show 5281 = 3 + (1952 + (17 + 3309)) from rfl, e, List.drop_left' l1, List.take_of_length_le l2.le]
variable {row} (g : (owned row).Table) (a : Rho × Mat)
abbrev won : Output := output a (zeroAt (fun y => g (.h y)) ((fun _ => 0 : Rho), a.2) (vm (g (.list pairOf0)) a))
  (zeroAt (fun y => g (.h y)) ((fun _ => 1 : Rho), a.2) (vm (g (.list pairOf0)) a)) (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] []))
theorem own_verdict : ∃ st, @verdict ((ownCalls row).X ((ownCalls row).O g a)) (won g a) = some (some ([1, 2], st)) := by
  let _ : nilas.Ext := (ownCalls row).X ((ownCalls row).O g a)
  have hX := ((ownCalls row).runs g a).1
  have big := Witness.max_ge
  obtain ⟨ll, ⟨wf, nd⟩, eL⟩ := the_list
  have el := slice_bytes (x := ownList) (by omega)
  obtain ⟨a1, v1⟩ := takes row g a ((fun _ => 0 : Rho)) (vm (g (.list pairOf0)) a) (s := 65)
  obtain ⟨a2, v2⟩ := takes row g a ((fun _ => 1 : Rho)) (vm (g (.list pairOf0)) a) (s := 65)
  obtain ⟨a3, v3⟩ := takes row g a a.1 (Nilas.formatted [] []) (s := 0)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := cert_facts (encode_len (PK.of a 0)) a1 a2
  generalize hσ1 : Fips204.encodeSig (zeroAt (fun y => g (.h y)) ((fun _ => 0 : Rho), a.2) (vm (g (.list pairOf0)) a)) = σ1 at *
  generalize hσ2 : Fips204.encodeSig (zeroAt (fun y => g (.h y)) ((fun _ => 1 : Rho), a.2) (vm (g (.list pairOf0)) a)) = σ2 at *
  generalize hc : ownCert (PK.of a 0).encode σ1 σ2 = c at *
  have ec := slice_bytes (x := c) (by omega)
  have lc' : (slice c).val.length = 8590 := by rw [← bytes_length, ec, f1]
  obtain ⟨rv, ev, hv⟩ := spec_imp_exists (holds_of_decode hX (slice ownList))
  rw [el] at hv
  rcases rv with v | _
  swap; · exact absurd wf hv
  have hv2 := hv.2
  rw [eL] at hv2 nd
  have hh : List.ofFn (fixed 64 v.hash.val) = List.ofFn (g (.list pairOf0)) := by
    rw [hv2.2.2.2.2.2.2.2.2, ← (ownCalls row).tables g a (.list pairOf0) ⟨l_ok, l_len⟩]
    exact (ofFn_fix _ _ (first_length _ _)).symm
  obtain ⟨rc, erc, post⟩ := spec_imp_exists (checks _ _ _ _ v (slice c) hX hv2 (by omega))
  rw [if_neg (not_not.2 nd)] at post
  have lt : pairOf0.t = 2 := rfl
  have ln : pairOf0.n = 2 := rfl
  have sl : sigLen 65 = 3309 := rfl
  simp only [ec, lt, ln, sl, hh, Nat.reduceAdd, f1, f2, f3, f4, f5, f6, f7, Nat.add_zero, Nat.sub_self, List.take_zero] at post
  have rising : Rising 2 [1, 2] := ⟨by simp, by simp⟩
  rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (not_not.2 rising),
    if_neg (not_not.2 ⟨le_rfl, Nat.zero_le _, by simp⟩), if_neg (by
      rintro ⟨j, hj, c'⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [show 1972 + 3309 * 0 = 1972 from rfl, f8] at c'
        exact Bool.noConfusion (v1.symm.trans c')
      · rw [show 1972 + 3309 * 1 = 5281 from rfl, f9] at c'
        exact Bool.noConfusion (v2.symm.trans c'))] at post
  obtain ⟨k, rfl, -, k2, k3, k4⟩ := post
  have e0 := slice_bytes (x := []) (by simp)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (verifiesSignature _ _ k 0#u64 (slice []) (slice [])
    (slice (Fips204.encodeSig (zeroAt (fun y => g (.h y)) a (Nilas.formatted [] [])))) hX)
  obtain rfl : b = true := hb.2 ⟨⟨(congrArg (·.notBefore) k4).le, Nat.zero_le _⟩, by rw [← bytes_length, e0]; simp, by
    rw [k3, e0, slice_bytes (a3.le.trans (by decide))]
    exact v3⟩
  obtain ⟨st, est, -⟩ := spec_imp_exists (statement_spec v k.signers.deref k.pk.deref k.terms (by
    have a1 := congrArg List.length k2
    have a2 := congrArg List.length k3
    have a3 := congrArg (·.free.length) k4
    simp only [nats_length, List.length_cons, List.length_nil, bytes_length, encode_len, terms] at a1 a2 a3
    simp only [deref_val]; omega))
  refine ⟨bytes st.val, ?_⟩
  simp only [verdict, won, output, hσ1, hσ2, hc, value_ok ev, value_ok erc, Option.bind_some, List.mapM_cons, List.mapM_nil, value_ok eb,
    value_ok est, Option.map_some, Option.pure_def, Option.bind_eq_bind, List.all_cons, List.all_nil, id, Bool.and_true, if_true, k2]

theorem own_wins (s : State) (x : Party) (h0 : s.parties[0]? = some x) (hc : 0 ∉ s.corrupt) (hl : s.log = []) (hx : x.key = zeroKey 0) :
    @wins (owned row) ((ownCalls row).X ((ownCalls row).O g a)) (won g a) s := by
  obtain ⟨st, e⟩ := own_verdict g a
  have big := Witness.max_ge
  obtain ⟨ll, -, eL⟩ := the_list
  obtain ⟨a1, -⟩ := takes row g a (fun _ => 0) (vm (g (.list pairOf0)) a) (s := 0)
  obtain ⟨a2, -⟩ := takes row g a (fun _ => 1) (vm (g (.list pairOf0)) a) (s := 0)
  have f1 := (cert_facts (encode_len (PK.of a 0)) a1 a2).1
  have lc' : (won g a).cert.val.length = 8590 := by
    rw [← bytes_length]; show (bytes (slice _).val).length = _; rw [slice_bytes (by omega), f1]
  refine .inr ⟨by unfold Code.Short; omega, ?_⟩
  rw [e]
  simp only [won, output, slice_bytes (x := ownList) (by omega), eL]
  refine ⟨rfl, rfl, by simp, .inr (.inr ⟨1, by simp, 0, x, h0, hc, ?_, by simp [hl]⟩)⟩
  rw [hx]; rfl
theorem own_enrol (c : Coins × Dig) : ∃ id, @enrol ((ownCalls row).X ((ownCalls row).O g a)) .MlDsa65 c = some ⟨c.1, c.2, some id⟩ ∧
    bytes id.public.val = zeroKey 0 := by
  obtain ⟨r, er, hr, -⟩ := spec_imp_exists (from_seed_spec ((ownCalls row).runs g a).1 .MlDsa65 (arr 32#usize c.1))
  obtain ⟨i, rfl, hi⟩ := Option.map_eq_some_iff.1 hr
  exact ⟨i, congrArg (Option.map _) (value_ok er), congrArg Prod.fst hi⟩
theorem own_few : (won g a).Few 1 := fun _ k => by
  obtain ⟨ll, good, -⟩ := the_list
  have big := Witness.max_ge
  simp only [won, output, slice_bytes (x := ownList) (by omega)]
  exact List.nodup_iff_count_le_one.1 good.2 k
/-- Party 1 makes an Offer, its run leaks, and the forger names party 0. -/
def beside (row : ShortLived.Row) : Leaky.Adversary (owned row) := fun i => do
  let _ ← Leaky.act (.offer 1 (slice ownList) 1#u8); let _ ← Leaky.leak 0
  forge row (fun z => Leaky.act (Y := owned row) (.point z)) i.1
open Leaky in
theorem beside_run (ok : (owned row).Ok) (c₀ c₁ : Coins × Dig) : let X := (ownCalls row).X ((ownCalls row).O g a)
    ∃ ps, [c₀, c₁].mapM (@enrol X .MlDsa65) = some ps ∧ Ends (ownCalls row).toOutside g a (beside row (a, ps.map Party.key))
      (⟨ps, [], fun _ => none, 0, [], false, []⟩, []) fun o s => (s.2 = [0] ∧ s.1.broke = false ∧ s.1.corrupt = [] ∧
        ∃ v, @verdict X o = some (some v)) ∧ ∀ whole, @wins (owned row) X o (@tested X whole o s) := by
  intro X
  obtain ⟨i₀, e₀, k₀⟩ := own_enrol g a c₀
  obtain ⟨i₁, e₁, k₁⟩ := own_enrol g a c₁
  refine ⟨[⟨c₀.1, c₀.2, some i₀⟩, ⟨c₁.1, c₁.2, some i₁⟩], by simp only [X, List.mapM_cons, e₀, e₁]; rfl, ?_⟩
  obtain ⟨ll, good, eL⟩ := the_list
  have el := slice_bytes (x := ownList) (by omega)
  refine ends_offer ok 1 1 rfl rfl List.not_mem_nil (by
    rw [Listed, el, eL]; exact ⟨good, rfl, rfl, congrArg some k₁.symm⟩) rfl fun D _ r at₁ _ => ?_
  refine ends_leak (r := r) rfl (ends_look (.list _) ?_)
  iterate 3 refine ends_sig _ _ ?_
  obtain ⟨st, e⟩ := own_verdict g a
  refine ends_pure ⟨⟨rfl, rfl, rfl, _, e⟩, fun whole => ?_⟩
  have p1 : r.p = 1 := at₁.1
  have far {s : Leaky.State} (hs : ∀ ℓ ∈ s.2, ∀ u ∈ s.1.runs ℓ, u.p = 1) (hc : s.1.corrupt = []) (o) : 0 ∉ (@tested X whole o s).corrupt := by
    unfold tested
    split
    · simp only [touched, hc, List.append_nil, List.mem_filterMap, Option.map_eq_some_iff]
      rintro ⟨ℓ, m, u, hu, c⟩
      cases (hs ℓ m u hu).symm.trans c
    · split
      · simp only [exposed, hc, List.append_nil, List.mem_filterMap, Option.map_eq_some_iff, Option.filter_eq_some_iff]
        rintro ⟨ℓ, m, u, ⟨hu, -⟩, c⟩
        cases (hs ℓ m u hu).symm.trans c
      · rw [hc]; exact List.not_mem_nil
  have keep {s : Leaky.State} (o) : (@tested X whole o s).parties = s.1.parties ∧ (@tested X whole o s).log = s.1.log := by
    unfold tested; split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  refine own_wins g a _ ⟨c₀.1, c₀.2, some i₀⟩ (by rw [(keep _).1]; rfl) (far (fun ℓ m u hu => ?_) rfl _) (by rw [(keep _).2]) k₀
  obtain rfl := List.mem_singleton.1 m
  cases hu
  exact p1
end Own

open Own Common Aeneas Aeneas.Std Rust nilas Classical MeasureTheory in
theorem winsAtOwnSet : WinsAtOwnSet := fun row ok => by
  have all (g : (owned row).Table) {α : Type} (p : Nilas.Code Bytes row.b α) (k : α → Nilas.Code Bytes row.b Prop)
      (h : ∀ x ∈ (Common.fixed g p).support, Common.fixed g (k x) = PMF.pure True) : Common.fixed g (p >>= k) = PMF.pure True := by
    rw [ShortLived.Witness.fixed_bind, Common.bind_congr_support _ h, PMF.bind_const]
  let _ : ∀ z : Nilas.Point Bytes row.b, MeasurableSpace z.Ans := fun _ => ⊤
  let _ : ∀ c : Seeded.Cell, MeasurableSpace c.Ans := fun _ => ⊤
  have one (p : (owned row).Table → Nilas.Code Bytes row.b Prop) (h : ∀ g, Common.fixed g (p g) = PMF.pure True) :
      ∫⁻ g, Common.fixed g (p g) True ∂Measure.infinitePi (fun z => (Nilas.Point.law z).toMeasure) = 1 := by
    simp only [h, PMF.pure_apply_self, lintegral_const, measure_univ, mul_one]
  refine ⟨ownCalls row, fun g a _ => Witness.calls_run _ ?_, fun g a c => ?_,
    ⟨fun i => forge row (fun z => call (R := Move.Reply (Y := owned row)) (Move.point z)) i.1, fun i => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨fun i => forge row (fun z => call (R := Seeded.Move.Reply (Y := owned row)) (.code (.point z))) i.1, fun i => ⟨?_, ?_, ?_⟩,
      fun i => ?_, fun weak => ⟨?_, ?_⟩⟩,
    ⟨beside row, fun i => ⟨?_, ?_, ?_⟩, fun i => ?_, fun whole => ?_, fun g a c₀ c₁ =>
      (beside_run g a ok c₀ c₁).imp fun ps h => ⟨h.1, fun r hr => (h.2 r hr).1⟩⟩⟩
  · have := Witness.max_ge
    refine ⟨fun _ _ k h => ?_, fun _ _ _ _ σ h => ?_⟩
    · obtain rfl := Option.some.inj h; simp only [zeroKey, encode_len, List.length_nil]; omega
    · obtain rfl := Option.some.inj h; simp only [List.length_replicate]; omega
  · obtain ⟨_, e, -⟩ := own_enrol g a c
    exact e ▸ rfl
  iterate 3 repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ => le_rfl
  · refine one _ fun g => all g _ _ fun a _ => all g _ _ fun coins _ => ?_
    obtain ⟨i, ex, hx⟩ := own_enrol g a (coins 0)
    rw [List.ofFn_succ, List.ofFn_zero, List.mapM_cons, ex]
    exact congrArg PMF.pure (eq_true (own_wins g a _ _ rfl nofun rfl hx))
  · refine one _ fun g => all g _ _ fun a _ => all g _ _ fun coins _ => ?_
    obtain ⟨i, ex, hx⟩ := own_enrol g a (coins 0)
    rw [List.ofFn_succ, List.ofFn_zero, List.mapM_cons, ex]
    exact congrArg PMF.pure (eq_true (.inr ⟨own_few g a, own_wins g a _ _ rfl nofun rfl hx⟩))
  · intro g a keys s r hr
    obtain rfl : r = (won g a, s) := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, (own_verdict g a).elim fun _ e => ⟨_, e⟩⟩
  iterate 2 repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ => le_rfl
  · repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · have sure (g : (owned row).Table) (u : (c : Seeded.Cell) → c.Ans) : Common.fixed g (Seeded.game weak u (ownCalls row).toOutside g 1
        fun i => forge row (fun z => call (R := Seeded.Move.Reply (Y := owned row)) (.code (.point z))) i.1) = PMF.pure True := by
      refine all g _ _ fun a _ => all g _ _ fun seeds _ => ?_
      obtain ⟨i, ex, hx⟩ := own_enrol g a (seeds 0, if weak then u (.inr (0 : Fin 1).val) else 0)
      rw [List.ofFn_succ, List.ofFn_zero, List.mapM_cons, ex]
      exact congrArg PMF.pure (eq_true (own_wins g a _ _ rfl nofun rfl hx))
    rw [Seeded.chance]
    simp only [sure, PMF.pure_apply_self, lintegral_const, measure_univ, mul_one]
  · intro g u a keys s r hr
    obtain rfl : r = (won g a, s) := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨rfl, (own_verdict g a).elim fun _ e => ⟨_, e⟩⟩
  iterate 2 repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · repeat first | exact le_rfl | intro _
  · repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · refine one (fun g => Leaky.game whole (ownCalls row).toOutside g 2 (beside row)) fun g => all g _ _ fun a _ => all g _ _ fun coins _ => ?_
    obtain ⟨ps, ex, h⟩ := beside_run g a ok (coins 0) (coins 1)
    rw [show List.ofFn coins = [coins 0, coins 1] from by simp [List.ofFn_succ], ex]
    exact all g _ _ fun r hr => congrArg PMF.pure (eq_true ((h r hr).2 whole))
end Refine.Nilas.Code
