import Refine.Rime.Statement.Standard
import Refine.Rime.Proof.Judged
import Fips204.Proof.Canonical
/-! # A forgery at Verify of FIPS 204 is a win of the model's judge -/
noncomputable section
namespace Rime.Tie.Standard
variable [Form]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical MeasureTheory Common Fips204 Refine.Mldsa Shared.Games

theorem rej_le (X : Xof) {b : Fips204.Bound} (hb : b.ntt ≤ 448) (y : Bytes) {a : Rq} (e : rejNTTPoly X b y = some a) :
    Vector.ofFn (Wide.rej (Encoding.Stream.cut (X.G y) 0 1344)) = a := by
  set x : Wide.Stream := Encoding.Stream.cut (X.G y) 0 1344
  let f (t : ℕ) := coeffFromThreeBytes (X.G y (3 * t)) (X.G y (3 * t + 1)) (X.G y (3 * t + 2))
  have one (j : Fin 448) : f j = if Wide.triple x j < q then some (Wide.triple x j : Fq) else none := by
    have b (e : Fin 3) : Wide.byte x j e = (X.G y (3 * j + e)).val := by simp [Wide.byte, x, Encoding.Stream.cut]
    have := (X.G y (3 * j + 2)).isLt
    have t : Wide.triple x j = 2 ^ 16 * (if (X.G y (3 * j + 2)).val > 127 then (X.G y (3 * j + 2)).val - 128 else (X.G y (3 * j + 2)).val) +
        2 ^ 8 * (X.G y (3 * j + 1)).val + (X.G y (3 * j)).val := by
      rw [Wide.triple, b, b, b]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]; split_ifs <;> omega
    rw [t]; exact Fips204.coeffFromThreeBytes_form ..
  have all : (List.range 448).filterMap f = (Wide.taken x).map fun j => (Wide.triple x j : Fq) := by
    rw [← List.map_coe_finRange_eq_range, List.filterMap_map, Wide.taken]
    simp only [Function.comp_def, one]
    induction List.finRange 448 with
    | nil => rfl
    | cons j l ih => by_cases c : Wide.triple x j < q <;> simp [List.filterMap_cons, List.filter_cons, c, ih]
  have := first256_prefix (l' := (List.range 448).filterMap f)
    ((List.prefix_iff_eq_take.2 (by rw [List.length_range, List.take_range, Nat.min_eq_left hb]) :
      List.range b.ntt <+: List.range 448).filterMap f) e
  rw [all, first256] at this
  (rewrite [Wide.rej_fun]; beta_reduce)
  generalize Wide.taken x = L at this
  split at this
  · rename_i l
    rw [← Option.some.inj this]
    refine congrArg Vector.ofFn (funext fun k => ?_)
    have hk : k.val < L.length := by have := k.isLt; simp only [List.length_map] at l; omega
    simp [List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD]
  · cases this
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) {b : Fips204.Bound}
theorem matrix_le (hb : b.ntt ≤ 448) (rho : Key) {B : Vector (Vector Rq 5) 6} (e : Fips204.expandA ml65 (xof O) b rho.bytes = some B) :
    toMat B = O.matrix rho := by
  funext r s k
  have := rej_le (xof O) hb _ ((every_eq_some _ _).1 ((every_eq_some _ _).1 e r) s)
  have b : rho.bytes ++ integerToBytes s 1 ++ integerToBytes r 1 = spotBytes (rho, r, s) := by
    simp [spotBytes, integerToBytes]
  rw [b] at this
  rw [toMat, ← this, ← Transform.ntt_intt, Fips204.intt_ntt]
  exact Vector.getElem_ofFn ..
theorem judged_le (h₁ : b.ball ≤ 256) (h₂ : b.ntt ≤ 448) (g : Group (G φ κ)) (ctx msg sig : Bytes) (hA : g.A = O.matrix g.rho)
    (acc : Fips204.verify ml65 (xof O) b g.pk.encode msg sig ctx = some (some true)) :
    ctx.length < 256 ∧ (value (oracle O) () (pointOf hf g.pk (format ctx msg) sig)).isSome := by
  rw [Fips204.verify] at acc
  split at acc
  · cases acc
  rename_i hc
  rw [show integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ msg = format ctx msg by simp [integerToBytes, format]] at acc
  have acc : verifyInternal ml65 (xof O) b g.pk.encode (format ctx msg) sig = some true := by simpa using acc
  obtain ⟨B, hB⟩ : ∃ B, Fips204.expandA ml65 (xof O) b (pkDecode ml65 g.pk.encode).1 = some B := by
    by_contra n
    have := Option.eq_none_iff_forall_ne_some.2 (not_exists.1 n)
    unfold verifyInternal Fips204.verifyMu at acc; simp only [this] at acc; revert acc; split_ifs <;> (try split) <;> simp
  have hs : (Fips204.sampleInBall ml65 (xof O) b (sigDecode ml65 sig).1).isSome := by
    by_contra n
    have := Option.not_isSome_iff_eq_none.1 n
    unfold verifyInternal Fips204.verifyMu at acc; simp only [this, hB] at acc; revert acc; split_ifs <;> (try split) <;> simp
  obtain ⟨l, ct, z, h, e, a⟩ := (Fips204.agrees (xof O) b _ _ sig B h₁ g.pk.length_encode hB hs).1 acc
  have rho : (pkDecode ml65 g.pk.encode).1 = g.rho.bytes := by
    have := (PK.encode_inj (encode_toPK g.pk.length_encode B)).1
    rw [← rho_toPK g.pk.length_encode B]; exact congrArg (fun x : Key => x.bytes) this
  rw [Combine.toPK_encode g.pk ((matrix_le O h₂ _ (rho ▸ hB)).trans hA.symm), still_law (xof O).out () _ (by
    simp only [Common.accepts, Common.verify, recompute, digest]; exact fun _ _ _ _ => trivial)] at a
  have a := (PMF.mem_support_pure_iff ..).1 (a ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨by omega, ?_⟩
  simp only [Common.accepts, Common.verify, recompute, digest, value_bind, value_pure, value_call] at a
  simp only [pointOf, strong_decode l e, Option.elim_some, Common.verify, recompute, digest, value_bind, value_pure, Combine.value_hash]
  rw [if_pos (of_eq_true a).1]; rfl
theorem check_matrix {p r} {g : Group (G φ κ)} (e : run O () (check p r) = some g) : g.A = O.matrix g.rho := by
  simp only [check, run_bind, run_H, run_expandA, run_pure, Option.bind_some, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, _, -, e⟩ := e
  cases e; rfl
theorem final_of_forged (h₁ : b.ball ≤ 256) (h₂ : b.ntt ≤ 448) {k least weak f s} (h : Forged b O k least weak f s) :
    value (oracle O) () (Model.final k least weak (f, 0) s) = true := by
  obtain ⟨p, hp, g, hg, v, new, within⟩ := h
  obtain ⟨c, a⟩ := judged_le O h₁ h₂ g _ _ _ (check_matrix O hg) v
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 a
  have hg : value (oracle O) () (check p f.recoveryData).run = some g := hg
  have hy' : value (oracle O) () (pointOf (fun y => call (Ora.f y)) g.pk (format f.ctx f.msg) f.sig) = some y := hy
  rw [Model.final, Option.mem_def.1 hp]
  simp only [Option.elim_some, value_bind, hg, hy', value_pure, decide_eq_true_eq]
  refine ⟨c, ⟨y, rfl, ?_⟩, within, Nat.zero_le _⟩
  cases weak
  · exact new y hy
  · exact new
theorem check_rho {p r} {g : Group (G φ κ)} (e : run O () (check p r) = some g) : g.rho = r.publicValues.rho := by
  simp only [check, run_bind, run_H, run_expandA, run_pure, Option.bind_some, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, _, -, e⟩ := e
  cases e; rfl
omit [Form] in
theorem fips_decode {sig σ} (e : Strong.sigDecode sig = some σ) :
    sig.length = 3309 ∧ ∃ ct z h, sigDecode ml65 sig = (ct, z, some h) := by
  rw [Strong.sigDecode_form] at e
  split at e
  swap; · cases e
  rename_i l
  obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.1 e
  have m : 32 * (1 + bitlen (ml65.gamma1 - 1)) = 640 := by decide +kernel
  have p : Fips204.part sig (ml65.lambda / 4 + 32 * (1 + bitlen (ml65.gamma1 - 1)) * ml65.l) (ml65.omega + ml65.k) = sig.drop 3248 := by
    rw [m]; exact List.take_of_length_le (by show (sig.drop 3248).length ≤ 61; simp [l])
  have H : Hinted ml65 (sig.drop 3248) := by
    by_contra n
    refine absurd hu ?_
    rw [show Strong.unpackH true true (sig.drop 3248) = none from if_neg fun c => n ⟨c.1, c.2.1 rfl, c.2.2 rfl⟩]; nofun
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 fun n => (hintBitUnpack_eq_none _).1 n H
  exact ⟨l, _, _, h, by simp only [sigDecode, p, hh]; rfl⟩
theorem pinned : Pinned := by
  intro b h₁ h₂ φ ρ κ O k least weak f s w hB hs
  rw [Model.final] at w
  cases hp : s.description with
  | none => rw [hp] at w; cases w
  | some p =>
  cases hg : run O () (check p f.recoveryData) with
  | none =>
    have hg' : value (oracle O) () (check p f.recoveryData).run = none := hg
    simp [hp, hg'] at w
  | some g =>
  have hg' : value (oracle O) () (check p f.recoveryData).run = some g := hg
  simp only [hp, Option.elim_some, value_bind, hg', value_pure, decide_eq_true_eq] at w
  obtain ⟨c, ⟨y, hy, new⟩, within, -⟩ := w
  have hy : value (oracle O) () (pointOf hf g.pk (format f.ctx f.msg) f.sig) = some y := hy
  refine ⟨p, hp, g, hg, ?_, ?_, within⟩
  · obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hB
    have rho : (pkDecode ml65 g.pk.encode).1 = g.rho.bytes := by
      have := (PK.encode_inj (encode_toPK g.pk.length_encode B)).1
      rw [← rho_toPK g.pk.length_encode B]; exact congrArg (fun x : Key => x.bytes) this
    rw [← check_rho O hg] at hB
    cases d : Strong.sigDecode f.sig with
    | none => simp [pointOf, d] at hy
    | some σ =>
    obtain ⟨l, ct, z, h, e⟩ := fips_decode d
    rw [Fips204.verify, if_neg (by omega),
      show integerToBytes 0 1 ++ integerToBytes f.ctx.length 1 ++ f.ctx ++ f.msg = format f.ctx f.msg by simp [integerToBytes, format]]
    refine congrArg (some <$> ·) ((Fips204.agrees (xof O) b _ _ f.sig B h₁ g.pk.length_encode (rho ▸ hB) hs).2 ⟨l, ct, z, h, e, ?_⟩)
    rw [Combine.toPK_encode g.pk ((matrix_le O h₂ _ hB).trans (check_matrix O hg).symm), still_law (xof O).out () _ (by
      simp only [Common.accepts, Common.verify, recompute, digest]; exact fun _ _ _ _ => trivial)]
    refine congrArg PMF.pure (eq_true ?_)
    simp only [pointOf, strong_decode l e, Option.elim_some, Common.verify, recompute, digest, value_bind, value_pure, Combine.value_hash,
      Option.ite_none_right_eq_some] at hy
    simp only [Common.accepts, Common.verify, recompute, digest, value_bind, value_pure, value_call]
    exact ⟨hy.1, (weight_toVec h).trans_le (sigEncode_sigDecode (.inr (.inl rfl)) l e).2⟩
  · cases weak
    · intro y' e; rw [hy] at e; cases e; exact new
    · exact new
omit [Form] in
theorem map_true_mono {α : Type} (p : PMF α) {f g : α → Bool} (h : ∀ a, f a = true → g a = true) : p.map f true ≤ p.map g true := by
  simp only [PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases e : f a = true
  · simp [e, h a e]
  · simp [e]
omit [Form] in
theorem lawWith_map {Q α β σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (f : α → β) :
    ∀ (p : Prog Q R α) (s : σ), lawWith h (f <$> p) s = (lawWith h p s).map fun z => (f z.1, z.2)
  | .ret a, s => (PMF.pure_map (fun z : α × σ => (f z.1, z.2)) (a, s)).symm
  | .draw q k, s => by
    show q.bind _ = (q.bind _).map _
    rw [PMF.map_bind]; exact congrArg _ (funext fun x => lawWith_map h f (k x) s)
  | .ask x k, s => by
    show (h x s).bind _ = ((h x s).bind _).map _
    rw [PMF.map_bind]; exact congrArg _ (funext fun r => lawWith_map h f (k r.1) r.2)
theorem wins_le (h₁ : b.ball ≤ 256) (h₂ : b.ntt ≤ 448) (code : Tables φ κ → rime.Ext) (k least weak A) (g : Tables φ κ) :
    wins b code k least weak A g ≤ Tie.wins code k least weak (fun vk => (·, 0) <$> A vk) g := by
  simp only [wins, Tie.wins, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun seed => mul_le_mul_right ?_ _
  cases returned (identities (κ := κ) (X := code g) seed) with
  | none => exact le_rfl
  | some vk =>
    simp only [Option.elim_some]
    split
    · exact le_rfl
    · rw [lawWith_map, PMF.map_comp]
      refine map_true_mono _ fun z e => ?_
      simp only [Function.comp, Bool.or_eq_true, decide_eq_true_eq] at e ⊢
      exact e.imp_right (final_of_forged g.oracles h₁ h₂)
theorem below : Below := by
  intro b h₁ h₂ φ ρ κ code k least weak A
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    (le_iInf fun u => le_iInf fun m => le_iInf fun w => iInf_le_of_le u (iInf_le_of_le m (iInf_le_of_le
      (fun g => (wins_le h₁ h₂ code k least weak A g).trans (w g)) le_rfl)))
  refine iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le (fun g => PMF.coe_le_one _ _) ?_))
  simp
theorem bounded (h : Tie.Bounded) : Bounded := fun b h₁ h₂ φ ρ hρ κ code hc U i k pre weak w cap A qH qM calls sends δ d up =>
  have u := (h φ ρ hρ κ code hc U i k pre weak w cap A qH qM calls sends).1 δ d up
  ⟨(below b h₁ h₂ φ κ code k True weak A).trans u.1, (below b h₁ h₂ φ κ code k False weak A).trans u.2⟩
end Rime.Tie.Standard
