import Refine.NilasRoot.Witness.Control
/-!
# Controls: a credential with no signature

`BareExactly` says when a plain credential wins with no signature: its key is not the root's, the root's signature verifies on its string,
and the passes for that string are not enough. So an honest credential is no win after its last date, and the vouches play no part. The controls use the
roots and the identity keys of `Witness/Control.lean`.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Classical
open Refine.Nilas Refine.Nilas.Code ShortLived.Witness
open _root_.NilasRoot (Root sharedH certContext)

/-- With no signature, no failed call and proper passes, the time, the context, the message, the list and the certificate are not read. -/
def BareExactly : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) (root : Root (sharedH.sum Z₀)) (C : Calls Y) (F : Face Y root)
  (t : Tables Y Z₀) (a : Rho × Mat) (o : Output F.Aux) (s : State root), o.x509 = none → o.sigs = [] → ¬ s.leaf.broke = true →
  (¬ ∃ u ∈ s.passes, ¬ u.Proper) → let K := F.pk t o.aux s.held; let c := bytes o.cred.val
  wins F C.toOutside t a o s ↔ Short o.cred ∧ (c.drop 64).take 1952 ≠ K.encode ∧ ∃ τ ∈ termsOf (c.drop 2016),
    let m := Nilas.formatted certContext (c.take (2016 + τ.2))
    (C.O t.nilas (K.rho, K.A)).verify 65 K.encode m (c.drop (2016 + τ.2)) = true ∧ F.guarded t o.aux m s.held ∧
      Uncertified F o s m (c.drop (2016 + τ.2))
/-- An adversary that shows no signature wins at most as often as the root is forged, beside the term for the seed. -/
def BareBound : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) [∀ z, Countable (Z₀.V z)] (root : Root (sharedH.sum Z₀))
  (F : Face Y root) (C : Calls Y) (W : Tester C.toOutside) (n : ℕ) (A : Adversary F), Y.Ok → (∀ k m σ, NoDraw (Y.K.verify k m σ)) →
  (∀ i, Leaves (·.sigs = []) (A i)) →
  chance F C.toOutside n A ≤ ENNReal.ofReal ((join F n).rootTerm (toJoin F W C.mat A)) + n / 2 ^ 256
def bare (T : ℕ) (row : ShortLived.Row) (now : U64) : Adversary (face False T row) := fun i => do
  let σ ← zeroSig (hashed False T row) (0, 0) (Nilas.formatted certContext (stringOf 0 (away i.2.1)))
  pure { shown [] [] 0 (away i.2.1) σ σ with sigs := [], now := now }
/-- Under the root that binds nothing, an adversary with three calls of `H`, no move and no signature wins for sure, at any time. -/
def BareWins : Prop := ∀ T row now, Counted (bare T row now) 3 0 0 0 ∧
  chance (face False T row) (laxCalls T row).toOutside 1 (bare T row now) = 1
/-- A string with dates from 1 to 0. -/
def backwards (a : Rho × Mat) : Bytes := List.replicate 64 0 ++ (PK.of (away a) 0).encode ++ ([1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 9 0)
/-- Under the same root, a credential whose dates are out of order wins alone. -/
def BackwardsWins : Prop := ∀ T row (t : Tables (laxly T row) none₀) a (s : State (signer False)), ¬ s.leaf.broke = true → s.passes = [] →
  let σ := zeroAt (H₀ t) (0, 0) (Nilas.formatted certContext (backwards a))
  let o : Output Unit := ⟨(), slice (backwards a ++ Fips204.encodeSig σ), none, 0#u64, slice [], slice [], [], slice [], slice []⟩
  wins (face False T row) (laxCalls T row).toOutside t a o s ∧
    ∃ τ ∈ termsOf ((bytes o.cred.val).drop 2016), τ.1.notAfter < τ.1.notBefore
/-- **A limit.** Under the ideal root, the adversary that takes false vouches through an approver wins for sure with one signature, and
with chance at most `2^-256` once it drops the signature. -/
def FalseVouches : Prop := ∀ T row, 2 ≤ T → T ≤ 128 → (laxly T row).Ok → let A := asking True T row
  chance (face True T row) (laxCalls T row).toOutside 1 A = 1 ∧
    chance (face True T row) (laxCalls T row).toOutside 1 (fun i => ({ · with sigs := [] }) <$> A i) ≤ 1 / 2 ^ 256

set_option maxRecDepth 10000
theorem never_unapproved {Y : Setting} {Z₀} {root : Root (sharedH.sum Z₀)} (F : Face Y root) (o : Output F.Aux) (s m h r) (hs : o.sigs = []) : ¬ Unapproved F o s m h r := by
  rintro ⟨-, y, -, -, -, -, j, -, p, z, -, -, -, c⟩
  simp [hs] at c
theorem bareExactly : BareExactly := by
  intro Y Z₀ root C F t a o s hx hs nb pr K c
  have big := usize_big
  have big2 := Nilas.Witness.max_ge
  obtain ⟨hstr, -, hchk⟩ := (refines.2 (C.O t.nilas (K.rho, K.A))).2.1
  have key : Short o.cred → ∀ pub : Slice U8, bytes pub.val = K.encode →
      verdict (C.X (C.O t.nilas (K.rho, K.A))) (C.X (C.O t.nilas a)) pub o =
        some ((termsOf (c.drop 2016)).bind fun τ => if (c.drop 64).take 1952 ≠ K.encode ∧ (C.O t.nilas (K.rho, K.A)).verify 65 K.encode
          (Nilas.formatted certContext (c.take (2016 + τ.2))) (c.drop (2016 + τ.2)) = true then some (c.take (2016 + τ.2)) else none) := by
    intro hsh pub epub
    obtain ⟨rc, ec, hc⟩ := WP.spec_imp_exists (hchk { toExt := C.X (C.O t.nilas (K.rho, K.A)) } .MlDsa65 pub o.cred
      (C.runs t.nilas _).1 (by unfold Nilas.Code.Short at hsh; omega))
    simp only [verdict, value_ok ec, Option.bind_some, hs, List.mapM_nil]
    change (match termsOf (c.drop 2016) with | none => _ | some (τ, n) => _) at hc
    rcases hτ : termsOf (c.drop 2016) with _ | ⟨τ, e⟩ <;> simp only [hτ] at hc
    · subst hc; rfl
    split_ifs at hc with own hv
    · subst hc
      rw [Option.bind_some, if_neg fun w => w.1 (by rw [← epub]; exact own)]
    swap
    · subst hc
      rw [Option.bind_some, if_neg fun w => hv (by rw [epub]; exact w.2)]
    obtain ⟨k, rfl, -, k1, k2, k3, k4⟩ := hc
    obtain ⟨st, est, hst⟩ := WP.spec_imp_exists (hstr k (by
      have l1 := congrArg List.length k2
      have l2 := congrArg (fun τ => τ.free.length) k3
      have := free_le hτ
      simp only [terms, bytes_length, List.length_take] at l1 l2
      omega))
    obtain ⟨room, eτ, ee⟩ : termsEnd c 2016 ≤ c.length ∧ τ = termsAt c 2016 ∧ e = termsEnd c 2016 - 2016 := by
      have := NilasRoot.termsOf_drop c 2016
      rw [hτ] at this
      split at this <;> cases this
      exact ⟨by omega, rfl, rfl⟩
    have low : 2016 + 17 ≤ termsEnd c 2016 := Nat.le_add_right _ _
    have eu : bytes st.val = c.take (2016 + e) := by
      rw [hst, k1, k2, k3, eτ, termsAt_bytes c 2016 room, ← ee, show 2016 + e = 64 + (1952 + e) by omega, List.take_add,
        List.take_add, List.drop_drop, List.append_assoc]
    rw [Option.bind_some, if_pos (by rw [← epub]; exact ⟨own, hv⟩)]
    simp only [Option.pure_def, Option.bind_some, value_ok est, Option.map_some, List.all_nil, if_true, eu]
  have len : ∀ τ ∈ termsOf (c.drop 2016), (c.take (2016 + τ.2)).length = 2016 + τ.2 := fun τ hτ => by
    have h := Option.mem_def.1 hτ
    unfold termsOf at h
    split at h <;> cases h
    rename_i h
    simp only [List.length_drop, List.length_take] at h ⊢
    omega
  unfold wins
  simp only [hx, nb, pr, false_or, Bool.false_eq_true]
  refine and_congr_right fun hsh => ⟨?_, ?_⟩
  · rintro ⟨pub, epub, w⟩
    erw [key hsh pub epub] at w
    rcases hτ : termsOf (c.drop 2016) with _ | τ <;> simp only [hτ, Option.bind_some, Option.bind_none] at w
    split_ifs at w with hv
    swap; · exact w.elim
    refine ⟨hv.1, τ, rfl, hv.2, ?_⟩
    obtain ⟨-, w | ⟨w, -⟩ | ⟨g, w | w⟩⟩ := w
    · exact absurd (List.take_prefix ..) w
    · exact absurd hs w
    · rw [len τ hτ] at w; exact ⟨g, w⟩
    · exact absurd w (never_unapproved F o s _ _ _ hs)
  · rintro ⟨own, τ, hτ, hv, g, w⟩
    have e : bytes (slice K.encode).val = K.encode := slice_bytes (by rw [PK.length_encode]; omega)
    refine ⟨slice K.encode, e, ?_⟩
    erw [key hsh _ e]
    rw [Option.mem_def.1 hτ, Option.bind_some, if_pos ⟨own, hv⟩]
    refine ⟨by simp [hs], .inr (.inr ⟨g, .inl ?_⟩)⟩
    rw [len τ hτ]; exact w
theorem nilas_nil {P : Nilas.Params} {I : SigScheme Bytes fun _ => Out} {n : ℕ} {B : Nilas.Adversary P I}
    (out : ∀ i, Leaves (fun o => o.sigs.length ≤ 0) (B i)) : Nilas.chance P I n B = 0 := by
  rw [Nilas.chance, lazy_none, ENNReal.toReal_zero]
  refine skip _ fun a => skip _ fun ks => next (_root_.NilasRoot.leaves_via (leaves_out _ (out _) _) _) fun r e => ?_
  exact skip _ fun v => skip _ fun _ => skip _ fun _ ⟨_, _, _, _, _, _, _, c⟩ => by omega
theorem bareBound : BareBound := by
  intro Y Z₀ _ root F C W n A ok nd l
  obtain ⟨h₁, h₂, -⟩ := carried Y Z₀ root F C W n A ok nd
  have join (j) : Leaves (fun o => o.1.signed.sigs.length ≤ 0) (toJoin (n := n) F W C.mat A j) := by
    refine Nilas.Code.leaves_serve _ _ (fun r e => ?_) _ (l j) _
    show (List.map _ r.1.sigs).length ≤ 0
    rw [e]; exact le_rfl
  have z : Nilas.chance Y.P Y.I n (toNilas F W C.mat n A) = 0 := nilas_nil fun i => by
    rw [asNilas_eq]
    exact _root_.NilasRoot.leaves_map (_root_.NilasRoot.leaves_via (leaves_layer
      (P' := fun o : _root_.NilasRoot.Vouched Y.I × _root_.NilasRoot.Signed => o.2.sigs.length ≤ 0) (lay F n) join (fun _ _ e => e) i) _)
  erw [z, add_zero] at h₂
  exact h₁.trans (add_le_add_left (ENNReal.ofReal_le_ofReal h₂) _)
theorem verdict_bare {Aux : Type} {R X pub} {o : Output Aux} {u} (h : verdict R X pub o = some (some u)) (now) :
    verdict R X pub { o with sigs := [], now := now } = some (some u) := by
  unfold verdict at h ⊢
  obtain ⟨r, e, h⟩ := Option.bind_eq_some_iff.1 h
  rw [e]
  cases r with
  | Err _ => cases h
  | Ok k =>
    obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, e, h⟩ := Option.map_eq_some_iff.1 h
    split_ifs at h
    simp only [Option.bind_some, List.mapM_nil, Option.pure_def, e, Option.map_some, List.all_nil, if_true, h]
theorem bare_shown (a σ σ' σ'' now) : { shown [] [] 0 a σ σ' with sigs := [], now := now } = { shown [] [] 0 a σ σ'' with sigs := [], now := now } :=
  Eq.trans (b := ⟨(), slice (stringOf 0 a ++ Fips204.encodeSig σ), none, now, slice [], slice [], [], slice [], slice []⟩) rfl rfl
theorem bare_run {T row} (t : Tables (laxly T row) none₀) (now O) (i : Input (signer False)) (s : State (signer False)) :
    let σ := zeroAt (H₀ t) (0, 0) (Nilas.formatted certContext (stringOf 0 (away i.2.1)))
    Common.fixed t ((bare T row now i).serve (host (face False T row) (laxCalls T row).toOutside O i) s) =
      PMF.pure ({ shown [] [] 0 (away i.2.1) σ σ with sigs := [], now := now }, s) := rfl
theorem bareWins : BareWins := fun T row now => by
  refine ⟨fun _ => ⟨?_, ?_, ?_, fun _ _ _ => le_rfl⟩, sure fun t a x _ => ⟨_, _, (bare_run t now _ ((), a, [x.key]) _).trans
    (congrArg (fun o => PMF.pure (o, _)) (bare_shown _ _ _ (zeroAt (H₀ t) (away a) (Nilas.formatted [] [])) now)), ?_⟩⟩
  iterate 3 exact ⟨y rfl, fun _ => ⟨y rfl, fun _ => ⟨y rfl, fun _ => trivial⟩⟩⟩
  obtain w | ⟨_, w, -⟩ | ⟨short, -⟩ := shown_wins (b := False) (T := T) (row := row) t a [] [] 0
    ⟨⟨[x], [], fun _ => none, 0, [], false, []⟩, [], []⟩ False.elim (.inl rfl)
  · cases w
  · cases w
  refine .inr (.inr ⟨short, slice (PK.of (0, 0) 0).encode, slice_bytes (by
    have := Nilas.Witness.max_ge; rw [encode_len]; omega), ?_⟩)
  erw [verdict_bare (shown_verdict t a [] [] 0) now]
  exact ⟨List.nodup_nil, .inr (.inr ⟨False.elim, .inl fun c => c rfl⟩)⟩
theorem backwardsWins : BackwardsWins := by
  intro T row t a s nb hp σ o
  have big := Nilas.Witness.max_ge
  obtain ⟨r1, r2⟩ := zero_passes t (0, 0) (Nilas.formatted certContext (backwards a))
  replace r1 : (Fips204.encodeSig σ).length = 3309 := r1
  have l : (backwards a).length = 2033 := by simp [backwards, encode_len]
  have ec : bytes o.cred.val = backwards a ++ Fips204.encodeSig σ := slice_bytes (by rw [List.length_append]; omega)
  have d : (backwards a ++ Fips204.encodeSig σ).drop 2016 = ([1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 9 0) ++ Fips204.encodeSig σ := by
    rw [backwards, List.append_assoc]; exact List.drop_left' (by simp [encode_len])
  have τ : termsOf ((bytes o.cred.val).drop 2016) = some (⟨number [1, 0, 0, 0, 0, 0, 0, 0], number (List.replicate 8 0), []⟩, 17) := by
    rw [ec, d]; unfold termsOf; rw [if_pos (by simp)]; rfl
  refine ⟨(bareExactly _ _ _ (laxCalls T row) (face False T row) t a o s rfl rfl nb (by simp [hp])).2 ⟨?_, ?_, _, τ, ?_, False.elim, ?_⟩, _, τ, by decide⟩
  · show 2 * o.cred.val.length ≤ _
    rw [← bytes_length, ec, List.length_append]; omega
  · rw [ec, backwards, List.append_assoc, List.append_assoc, List.drop_left' List.length_replicate, List.take_left' (encode_len _)]
    exact away_ne a
  · rw [ec]; erw [List.take_left' l, List.drop_left' l]; exact r2
  · exact fun c => c (by rw [hp]; rfl)
theorem falseVouches : FalseVouches := by
  intro T row h₂ h₁₂₈ ok A
  have : ∀ z, Countable (none₀.V z) := fun z => z.elim
  have b := bareBound _ _ _ (face True T row) (laxCalls T row) (tester T row) 1 (fun i => ({ · with sigs := [] }) <$> A i) ok
    (fun _ _ _ => trivial) fun i => _root_.NilasRoot.leaves_all _ fun _ => rfl
  rw [_root_.NilasRoot.Join.rootTerm, ideal_zero, ENNReal.ofReal_zero, zero_add, Nat.cast_one] at b
  exact ⟨asking_sure h₂ h₁₂₈, b⟩
end Refine.NilasRoot.Code
