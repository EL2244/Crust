import Sylvanite.Witness.NizkForge
/-!
Forgers for the client proof, under every key and for every statement: against the verifier without
the last sumcheck equation, without the comparison of the root, and without the test on `z`.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Witness.Cheat
open Nizk Privacy Final Params

section
variable {St Wit Coins Msg Part Leaf X : Type} {P : Iop St Wit Coins Msg Part Leaf X}

theorem opens_of_complete {Rel st w} (h : P.Complete Rel) (hw : Rel st w)
    (hp : ∀ x S, P.pos x = some S → ∀ i ∈ S, i < 2 ^ P.logN) (m gr) :
    Opens (withMsg P m) P.msg gr st w :=
  fun c xs hx hok x S _ hS i hi => (h st w c xs hw hx hok).2 i (hp x S hS i hi)

variable (P) in
theorem passes_noFinal (m st w) : Passes (noFinal P) m P.grind st w :=
  ⟨fun _ h => h, fun _ _ _ _ => rfl⟩
end

section TailA
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [DecidableEq F] [DecidableEq K] [Inhabited X] [Fintype X] {m k l η e nz g : ℕ}
  {T : TailA F K St X m k l η e nz}
  [DecidableEq (Q St (TailA.Msg F K (k + l) η nz) (Leaf F (TailA.Row m e) η) Digest)]
  {φΓ φγ δr φp : ℝ≥0∞} (wf : T.Wf g) (f : Fail T φΓ φγ δr φp)

variable (T) in
/-- `slackA` from a table of `n` entries. -/
noncomputable def slackAt (n : ℕ) (φΓ φγ δr φp : ℝ≥0∞) : ℝ≥0∞ :=
  (φΓ + φγ + T.μ * (δr + 2 / Fintype.card K))
    + (Pr (U X) (fun x => T.grind x = false) ^ T.maxNonce + φp)
    + (n + 1 : ℕ) * (((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card Digest : ℝ≥0∞)⁻¹)

include wf f in
theorem failsA {fin msg st W} (hz : ∀ c x y, T.front.zok st (TailA.getZ
      [msg st W c [x], msg st W c [x, y]]) = true) {n} (L) (hL : L.length ≤ n) :
    Pr ((forger (aim { T.iop with final := fin } msg T.grind) st W).run (ro (unif _)) L)
      (fun o => o.1 = none) ≤ slackAt T n φΓ φγ δr φp := by
  have : Inhabited (TailA.Msg F K (k + l) η nz) := ⟨.z 0⟩
  have : Inhabited F := ⟨0⟩
  let φ : ℕ → ℝ≥0∞
    | 0 => φΓ
    | 1 => 0
    | 2 => φγ
    | _ => δr + 2 / Fintype.card K
  refine (aim_fails (V := { T.iop with final := fin }) (φ := φ) (TailA.hvzk wf f.hr).fresh
    (fun c xs _ => ?_) f.hp L hL).trans (le_of_eq ?_)
  · match xs with
    | [] => exact (Pr_isSome_false _).trans_le f.hΓ
    | [x] => exact (Pr_eq_zero _ fun y h => by cases (hz c x y).symm.trans h).le
    | [_, _] => exact (Pr_isSome_false _).trans_le f.hγ
    | a :: b :: d :: ys =>
      refine (Pr_mono' _ (F := fun x => T.decr x = none ∨ ∃ c, T.decr x = some c ∧ (c = 0 ∨ c = 1))
        fun x hx => ?_).trans ((Pr_or _ _ _).trans (add_le_add f.hr
          ((wf.ur.pr_le _).trans ((Pr_or _ _ _).trans ?_))))
      · simp only [TailA.iop, TailA.ok, List.getLastD_concat] at hx
        rw [if_neg (by simp), if_neg (by simp), if_neg (by simp)] at hx
        cases h : T.decr x with
        | none => exact .inl rfl
        | some c => exact .inr ⟨c, rfl, by rw [h] at hx; simp at hx; tauto⟩
      · rw [Pr_U_eq, Pr_U_eq, ← two_mul, div_eq_mul_inv]
  · change ∑ i ∈ Finset.range (T.μ + 3), φ i + _ + _ = _
    simp only [Finset.sum_range_succ', φ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, slackAt]
    simp only [add_zero]
    congr 2; ring

omit [DecidableEq (Q St (TailA.Msg F K (k + l) η nz) (Leaf F (TailA.Row m e) η) Digest)] in
include wf in
theorem zero_passes (st W) : Passes (noFinal T.iop) (zeroProj T).msg T.grind st W ∧
    Opens (noFinal T.iop) (zeroProj T).msg T.grind st W := by
  refine ⟨passes_noFinal T.iop _ _ _, ?_⟩
  rw [noFinal_zeroProj]
  have wf₀ : (zeroProj T).Wf g := { wf with }
  exact opens_of_complete (noFinal_complete ((zeroProj T).complete wf₀)) trivial
    (fun x S h => (wf₀.pos.shape x S h).2.2) _ _

include wf f in
theorem noNorm_fails {st W n} (L) (hL : L.length ≤ n) :
    Pr ((forger (aim (noNorm T).iop T.msg T.grind) st W).run (ro (unif _)) L)
      (fun o => o.1 = none) ≤ slackAt T n φΓ φγ δr φp := by
  have wf₀ : (noNorm T).Wf g := { wf with }
  have f₀ : Fail (noNorm T) φΓ φγ δr φp := { f with }
  exact failsA (T := noNorm T) (fin := (noNorm T).final) wf₀ f₀ (fun _ _ _ => rfl) L hL

end TailA

variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] [Fintype K] {C : Consts P}
  {c : ClientCfg P K}
open Classical

abbrev ClMsg (c : ClientCfg P K) := TailA.Msg (ZMod P.q) K (c.k + c.l) c.η (c.J₀ + c.J₁)
abbrev ClPart (c : ClientCfg P K) := Fin c.nr ⊕ Fin c.e → ZMod P.q
abbrev ClLeaf (c : ClientCfg P K) := Leaf (ZMod P.q) (TailA.Row c.nr c.e) c.η
abbrev ClProof (c : ClientCfg P K) := Proof (ClMsg c) (ClPart c) Digest
/-- Verifiers and forgers of the client proof, for each key. -/
abbrev ClVerifier (C : Consts P) (c : ClientCfg P K) :=
  P.FullKey → Verifier (ClSt C.hashes) (ClMsg c) (ClPart c) (ClLeaf c) (Raw c.B)
abbrev ClForger (C : Consts P) (c : ClientCfg P K) := P.FullKey → ClSt C.hashes →
  Comp (Q (ClSt C.hashes) (ClMsg c) (ClLeaf c) Digest)
    (Ans (ClSt C.hashes) (ClMsg c) (ClLeaf c) Digest (Raw c.B)) (Option (ClProof c))

variable (C c)
noncomputable def clReal : ClVerifier C c := fun key => whole (under c C.hashes key).iop
noncomputable def clNoFinal : ClVerifier C c := fun key => whole (noFinal (under c C.hashes key).iop)
/-- The leaves that the verifier derives are compared with the commitment only through the root, so
this verifier also lacks the check of the opened columns. -/
noncomputable def clNoRoot : ClVerifier C c := fun key => rootless (under c C.hashes key).iop
/-- Neither the norm nor the width of `z` is tested. -/
noncomputable def clNoZ : ClVerifier C c := fun key => whole (noNorm (under c C.hashes key)).iop

/-- Sends `z = 0`. -/
noncomputable def forgeFinal : ClForger C c := fun key st =>
  forger (aim (noFinal (under c C.hashes key).iop) (zeroProj (under c C.hashes key)).msg
    (under c C.hashes key).grind) st 0
/-- Picks the masks after it has seen the challenge of the projection, so that `z = 0`. -/
noncomputable def forgeRoot : ClForger C c := fun key st =>
  forger (aim (under c C.hashes key).iop
    (fun st _ r xs => (under c C.hashes key).msg st (cancel key st (xs.getD 1 default)) r xs)
    (under c C.hashes key).grind) st 0
/-- The honest prover on the zero table. -/
noncomputable def forgeZ : ClForger C c := fun key st =>
  forger (aim (noNorm (under c C.hashes key)).iop (under c C.hashes key).msg
    (under c C.hashes key).grind) st 0

variable {C c}

/-- The proof with `z` as its second message. -/
def withZ (z : Fin (c.J₀ + c.J₁) → ZMod P.q) (π : ClProof c) : ClProof c :=
  { π with msgs := π.msgs.set 1 (.z z) }

/-- The proof can be sent in two parts: `z`, and the rest. -/
def SendableWide (C : Consts P) (π : ClProof c) : Prop :=
  Sendable (C.clCodec c) c.l c.logN (withZ 0 π) ∧ withZ (TailA.getZ π.msgs) (withZ 0 π) = π

omit [Fintype K] in
theorem encZ_zero : (encZ c.zb₀ c.zb₁ (0 : Fin (c.J₀ + c.J₁) → ZMod P.q)).isSome := by
  rw [encZ, if_pos ⟨fun _ => by simp, fun _ => by simp⟩]; rfl

omit [Fintype K] in
theorem enc_msg (T : TailA (ZMod P.q) K (ClSt C.hashes) (Raw c.B) c.nr c.k c.l c.η c.e (c.J₀ + c.J₁))
    (hμ : T.μ = c.μ) (st W r) (xs : List (Raw c.B)) (i) (hx : xs.length = i + 1) (hi : i < c.μ + 3) :
    if i = 1 then T.msg st W r xs = .z (T.front.proj st (xs.getD 1 default) W)
    else ((C.clCodec c).msg i (T.msg st W r xs)).isSome := by
  change if _ then _ else (TailA.encMsg c.basis c.bits c.μ c.zb₀ c.zb₁ i _).isSome = true
  simp only [TailA.msg, hx, hμ]
  split_ifs with h1 h0 h2 h0 h2 h3 <;> first | rfl | omega | (simp [TailA.encMsg]; omega)

variable (ok : c.Ok) (s : Small c)
include ok s

set_option exponentiation.threshold 500 in
theorem slackAt_le (key) : slackAt (under c C.hashes key) (2 ^ 42)
    ((c.η * (c.nr + c.e + c.e) : ℕ) * (2 ^ 256)⁻¹) ((c.e * (c.J₀ + c.J₁) : ℕ) * (2 ^ 256)⁻¹)
    (c.e * (2 ^ 256)⁻¹) (c.l * ((c.l : ℝ≥0∞) / 2 ^ c.logN) ^ 256) ≤ (2 ^ 189)⁻¹ := by
  have h := le_self_add.trans (slack_le (H := C.hashes) ok s key)
  obtain ⟨ψ, a, zk, -, num⟩ := s.num
  rw [slackAt, ClientCfg.card_digest, ZMod.card]
  refine (add_le_add h (mul_le_mul' le_rfl (add_le_add num.fresh_le le_rfl))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  norm_num

theorem forges_final (key st) : Forges (clNoFinal C c key) (Sendable (C.clCodec c) c.l c.logN)
    (forgeFinal C c key st) st (2 ^ 42) (2 ^ 189)⁻¹ where
  accepts H π e := by
    have wf := under_wf (H := C.hashes) ok key
    refine ⟨(aim_sound (zero_passes wf st 0).1 (wf.pos.opens ok.l_pos) e).2 (zero_passes wf st 0).2,
      aim_sendable (c := C.clCodec c) rfl le_rfl (fun x S h => (wf.pos.shape x S h).1)
        (fun st W r xs i hx hi _ => ?_) e⟩
    have := enc_msg (zeroProj (under c C.hashes key)) rfl st W r xs i hx hi
    split_ifs at this with h
    · subst h; rw [this, zeroProj_proj]; exact encZ_zero
    · exact this
  fails L hL := (failsA (under_wf ok key) (under_fail ok key) (fun r x y => by
    have := enc_msg (zeroProj (under c C.hashes key)) rfl st 0 r [x, y] 1 rfl (by omega)
    rw [if_pos rfl, zeroProj_proj] at this
    rw [this]; exact zok_zero ..) L hL).trans (slackAt_le ok s key)

theorem forges_root (key st) : Forges (clNoRoot C c key) (Sendable (C.clCodec c) c.l c.logN)
    (forgeRoot C c key st) st (2 ^ 42) (2 ^ 189)⁻¹ where
  accepts H π e := by
    have wf := under_wf (H := C.hashes) ok key
    refine ⟨(aim_sound ⟨fun _ h => h, fun r xs hx hok =>
        pick_final wf (cancel key st) st 0 r xs _ rfl hx hok⟩ (wf.pos.opens ok.l_pos) e).1,
      aim_sendable (c := C.clCodec c) rfl le_rfl (fun x S h => (wf.pos.shape x S h).1)
        (fun st W r xs i hx hi _ => ?_) e⟩
    have := enc_msg (under c C.hashes key) rfl st (cancel key st (xs.getD 1 default)) r xs i hx hi
    split_ifs at this with h
    · subst h; rw [this, proj_cancel]; exact encZ_zero
    · exact this
  fails L hL := (failsA (fin := (under c C.hashes key).final) (under_wf ok key) (under_fail ok key)
    (fun r x y => by
      have := enc_msg (under c C.hashes key) rfl st (cancel key st y) r [x, y] 1 rfl (by omega)
      rw [if_pos rfl] at this
      change (under c C.hashes key).front.zok st (TailA.getZ
        [_, (under c C.hashes key).msg st (cancel key st y) r [x, y]]) = true
      rw [this]
      exact (congrArg _ (proj_cancel key st y)).trans (zok_zero ..)) L hL).trans (slackAt_le ok s key)

theorem forges_z (key st) : Forges (clNoZ C c key) (SendableWide C)
    (forgeZ C c key st) st (2 ^ 42) (2 ^ 189)⁻¹ where
  accepts H π e := by
    have wf := under_wf (H := C.hashes) ok key
    have wf' : (noNorm (under c C.hashes key)).Wf c.g := { wf with }
    have hc := (noNorm (under c C.hashes key)).complete wf'
    refine ⟨(aim_sound ⟨fun _ h => h, fun r xs hx hok => (hc st 0 r xs trivial hx hok).1⟩
      (wf.pos.opens ok.l_pos) e).2 fun r xs hx hok x S _ hS i hi =>
        (hc st 0 r xs trivial hx hok).2 i ((wf.pos.shape x S hS).2.2 i hi), ?_⟩
    let wide := { C.clCodec c with msg := fun i (a : ClMsg c) => if i = 1 then
      (match a with | TailA.Msg.z _ => some [] | _ => none) else (C.clCodec c).msg i a }
    obtain ⟨w, hs⟩ := aim_sendable (c := wide) rfl le_rfl (fun x S h => (wf.pos.shape x S h).1)
      (fun st W r xs i hx hi _ => by
        have := enc_msg (under c C.hashes key) rfl st W r xs i hx hi
        simp only [wide]
        split_ifs at this ⊢
        · rw [this]; rfl
        · exact this) e
    have hl : 1 < π.msgs.length := by rw [w.len]; change 1 < c.μ + 3; omega
    have h1 := w.msg 1 _ (List.getElem?_eq_getElem hl)
    obtain ⟨z, hz⟩ : ∃ z, π.msgs[1] = .z z := by
      simp only [wide, if_true] at h1
      split at h1
      exacts [⟨_, ‹_›⟩, nomatch h1]
    refine ⟨⟨⟨by simpa [withZ] using w.len, fun i a h => ?_, w.nonce, w.parts⟩, hs⟩, ?_⟩
    · by_cases hi : i = 1
      · subst hi
        simp only [withZ, List.getElem?_set_self hl, Option.some.injEq] at h
        subst h; exact encZ_zero
      · simp only [withZ, List.getElem?_set_ne (Ne.symm hi)] at h
        simpa only [wide, if_neg hi] using w.msg i a h
    · simp only [withZ, List.set_set, TailA.getZ, List.getElem?_eq_getElem hl, hz]
      rw [← hz, List.set_getElem_self]
  fails L hL := (noNorm_fails (under_wf ok key) (under_fail ok key) L hL).trans (slackAt_le ok s key)

end Sylvanite.Witness.Cheat
