import LowerBounds.Aggregate.Quantum.Witness.Points
import Quantum.Witness.GroverTop
/-! # One call in superposition checks two signers

A toy signer takes its nonce for its value `w` and signs with `(w, H(μ, w))`. The aggregate lists both signatures. The verifier
runs Deutsch's algorithm on the two bits that say whether a listed hash value is wrong, and accepts if their sum is 0. It
accepts each honest run, and the framing party wins only if the hash answers alike under two digests. So all premises of
`Size` hold with one call for two named signers, and the classical claim `T ≤ QV` fails for calls in superposition. The
call adds a bit that is computed from the answer, which takes two calls of the usual kind. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum.Witness
open Classical Function Finset _root_.Quantum _root_.Quantum.Wit
open _root_.Quantum.Textbook (pr)
variable {W C M : Type}

/-- The nonce is the value, and each attempt passes. -/
def toy : Signer Unit Unit W W C (W × C) :=
  ⟨id, fun _ y => y, fun _ y c => some (y, c), fun _ s => s.1, Prod.snd, by rintro _ y c s ⟨⟩; exact ⟨rfl, rfl⟩⟩
/-- Two signers, whose digests are their messages. -/
def pair (msg : Fin 2 → M) : Scheme Unit W C (W × C) M M 2 where
  Ω := Unit
  St := Unit
  Pub := Unit
  R := Unit
  key _ _ := ()
  digest _ _ m := m
  msg _ := msg
  setup _ := .ret ()
  shown := id
  agg _ _ _ := .ret []
  ver _ _ := .ret false
  named _ _ := ∅
variable [Nonempty W] [Nonempty C] (msg : Fin 2 → M) (enc : (Fin 2 → W × C) → List Bool)
/-- The bit that says whether the answer `c` differs from the listed hash value. -/
def wrong (s : W × C) (c : C) : ZMod 2 := if c = s.2 then 0 else 1
/-- The listed signatures. -/
def listed (σ : Fin 2 → Option (W × C)) (j : Fin 2) : W × C := (σ j).getD (Classical.arbitrary _)
/-- The aggregator lists the signatures, and the verifier makes one call. -/
def oneCall : Parties (M × W) (fun _ => C) (pair (W := W) (C := C) msg).Ω (Fin 2 → Option (W × C)) 2 where
  St := Unit
  Pub := Unit
  S := one 2
  S' := bare
  start := Wit.first 2
  start' _ := 1
  setup _ := .ret ()
  shown := id
  agg _ σ := .ret (enc (listed σ))
  ver _ a := .layer {0} (fun x => .ask (msg x, (invFun enc a x).1) fun c => .ret (wrong (invFun enc a x) c))
    (.act 1 signs fun i => .ret (decide (i = 0)))
  named _ _ := univ

variable {enc} (he : Injective enc)
include he
theorem run_oneCall (H H' : M × W → C) (σ) : (oneCall msg enc).run H H' () σ = .pure ⟨enc (listed σ), univ,
    decide (wrong (listed σ 0) (H (msg 0, (listed σ 0).1)) + wrong (listed σ 1) (H (msg 1, (listed σ 1).1)) = 0)⟩ := by
  refine (PMF.pure_bind _ _).trans ((val_every (S := one 2) (Common.fixed H) H (fun _ => True) (fun _ _ _ => rfl)
    (fun x => (msg x, (invFun enc (enc (listed σ)) x).1)) (fun x c => wrong (invFun enc (enc (listed σ)) x) c) (fun _ => trivial) _).trans ?_)
  rw [leftInverse_invFun he]
  show (born signs (shift (S := one 2) {0} _ (Wit.first 2))).bind (fun i => PMF.pure (⟨_, univ, decide (i = 0)⟩ : Outcome 2)) = _
  rw [born_signs, PMF.pure_bind]
  rcases bit (wrong (listed σ 0) (H (msg 0, (listed σ 0).1)) + wrong (listed σ 1) (H (msg 1, (listed σ 1).1))) with h | h <;> simp [h]

variable [Fintype W] [Fintype C] [Fintype M] [Nonempty M]
omit he [Nonempty W] [Nonempty C] [Fintype W] [Fintype C] [Fintype M] [Nonempty M] in
theorem sigs_eq (z : Coins (pair (W := W) (C := C) msg).Ω (M × W) C (pair (W := W) (C := C) msg).R W M 2 1) :
    (pair msg).sigs toy z = fun j => some (z.ys j 0, z.H (msg j, z.ys j 0)) := rfl
omit he [Fintype W] [Fintype C] [Fintype M] [Nonempty M] in
theorem frames_eq (z : Coins (pair (W := W) (C := C) msg).Ω (M × W) C (pair (W := W) (C := C) msg).R W M 2 1) (j) :
    frames toy (pair msg) (oneCall msg enc) id j z = pr ((oneCall msg enc).run z.H (update z.H (msg j, z.ys j 0) (z.H (z.f, z.ys j 0))) ()
      (update (fun j => some (z.ys j 0, z.H (msg j, z.ys j 0))) j (some (z.ys j 0, z.H (z.f, z.ys j 0)))))
      fun o => z.f ≠ msg j ∧ o.accepted = true ∧ j ∈ o.named := rfl

/-- All premises of `Size` hold with `Q = q = d = 1`, `h = 0` and `T = 2`. -/
theorem premises (hm : Injective msg) {len : ℕ} (hl : ∀ s, (enc s).length ≤ len) :
    (oneCall msg enc).Counts 1 1 1 0 ∧ Sound toy (pair msg) (oneCall msg enc) id 1 2 len 0 (1 / Fintype.card C) ∧
      (pair (W := W) (C := C) msg).Digests id 0 (1 / Fintype.card M) ∧ (pair (W := W) (C := C) msg).Spread toy (1 / Fintype.card W) 0 ∧
      (pair (W := W) (C := C) msg).Returns toy 1 (1 / Fintype.card W) 0 := by
  refine ⟨⟨⟨mass_first (by norm_num), mass_bare⟩, ⟨le_rfl, fun _ a => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩,
    (card_singleton _).le, le_rfl, signs_keeps.trans (one_any _ _), fun _ => trivial⟩⟩, 0, 0, le_rfl,
    fun _ => ⟨0, 0, le_rfl, trivial⟩, fun _ _ => ⟨0, 0, le_rfl, trivial⟩⟩, ⟨?_, fun j => ?_⟩, ⟨?_, fun j g => ?_⟩, fun j => ?_, fun j => ?_⟩
  · refine ((sub_zero 1).trans (Ex_const 1).symm).trans_le (Ex_mono fun z => ?_)
    refine le_trans ?_ ((congrArg (pr · _) (run_oneCall msg he z.H z.H _)).trans (pr_pure _ _)).ge
    refine (if_pos ⟨?_, fun _ _ => rfl, hl _, le_rfl⟩).ge
    simp [wrong, listed, sigs_eq]
  · let l : Lens (Coins (pair (W := W) (C := C) msg).Ω (M × W) C (pair (W := W) (C := C) msg).R W M 2 1) C :=
      ⟨fun z => z.H (msg j, z.ys j 0), fun z c => { z with H := update z.H (msg j, z.ys j 0) c }, by simp, by simp, by simp⟩
    have h1 : (Pr fun z : Coins (pair (W := W) (C := C) msg).Ω (M × W) C (pair (W := W) (C := C) msg).R W M 2 1 =>
        z.f ≠ msg j ∧ z.H (msg j, z.ys j 0) = z.H (z.f, z.ys j 0)) ≤ 1 / Fintype.card C :=
      l.Pr_le fun z => Pr_le_inv fun a b ha hb => by
        simp only [l, update_self] at ha hb
        rw [update_of_ne (by simpa using ha.1)] at ha hb
        rw [ha.2, hb.2]
    refine le_trans ?_ h1
    rw [Pr_eq_Ex]
    refine Ex_mono fun z => ?_
    rw [frames_eq, run_oneCall msg he, pr_pure]
    split_ifs with a b
    · exact le_rfl
    · refine (b ⟨a.1, ?_⟩).elim
      have := a.2.1
      by_contra ne
      fin_cases j <;> simp_all [wrong, listed]
    exacts [zero_le_one, le_rfl]
  · exact (Pr_mono (F := fun _ => False) fun _ h => h hm).trans Pr_false.le
  · exact ((Lens.snd (X := (pair (W := W) (C := C) msg).Ω)).Pr_get (· = g ())).trans_le (Pr_le_inv fun a b ha hb => ha.trans hb.symm)
  · exact (Pr_mono (F := fun _ => False) fun p h => absurd (Pr_le_inv fun _ _ ha hb => ha.trans hb.symm) (not_le.2 h)).trans Pr_false.le
  · refine (Pr_mono (F := fun _ => False) fun p ⟨s, _, h⟩ => absurd ?_ (not_le.2 h)).trans Pr_false.le
    refine (Pr_le_inv fun a b ⟨_, ha, ha'⟩ ⟨_, hb, hb'⟩ => funext fun i => ?_).trans (by simp)
    cases ha; cases hb
    rw [Subsingleton.elim i 0]; exact ha'.trans hb'.symm

omit he [Nonempty W] [Nonempty C] [Fintype W] [Fintype C] [Fintype M] [Nonempty M] in
/-- **Witness and control.** With values and messages of 32 bits and hash values of 16 bits, the premises of `Size` hold with
`p ≥ 1/2` and 96 bits, where the bound asks for 56. The verifier makes one call for two named signers, so the
conclusion of the classical bound fails. -/
theorem two_with_one_call (msg : Fin 2 → Fin (2 ^ 32)) (hm : Injective msg) : ∃ enc : (Fin 2 → Fin (2 ^ 32) × Fin (2 ^ 16)) → List Bool,
    (oneCall msg enc).Counts 1 1 1 0 ∧ Sound toy (pair msg) (oneCall msg enc) id 1 2 96 0 (1 / 2 ^ 16) ∧
    (pair (W := Fin (2 ^ 32)) (C := Fin (2 ^ 16)) msg).Digests id 0 (1 / 2 ^ 32) ∧
    (pair (W := Fin (2 ^ 32)) (C := Fin (2 ^ 16)) msg).Spread toy (1 / 2 ^ 32) 0 ∧
    (pair (W := Fin (2 ^ 32)) (C := Fin (2 ^ 16)) msg).Returns toy 1 (1 / 2 ^ 32) 0 ∧
    (1 : ℝ) / 2 ≤ 1 - 4 * 0 - 0 - 2 * (4 * (1 / 2 ^ 16) + 1 * 0 + 0 + 2 * (1 / 2 ^ 32) + 8 * 1 * √(1 * (1 / 2 ^ 32) + 1 / 2 ^ 32)) ∧
    Long 2 (16 * 1 * 1 + 4 * 0) 96 (Real.logb 2 (1 / (1 / 2 ^ 32))) (1 / 2) ∧ ¬ Long 2 (1 + 0) 96 (Real.logb 2 (1 / (1 / 2 ^ 32))) (1 / 2) := by
  let e : (Fin 2 → Fin (2 ^ 32) × Fin (2 ^ 16)) ≃ (Fin 96 → Bool) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; norm_num)
  have := premises msg (enc := fun s => List.ofFn (e s)) (fun _ _ h => e.injective (List.ofFn_injective h)) hm
    (len := 96) fun _ => List.length_ofFn.le
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this
  have r : √(1 * (1 / 2 ^ 32) + 1 / 2 ^ 32) ≤ 1 / 2 ^ 15 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have key := size_holds toy (pair msg) _ id 1 2 1 1 1 0 96 _ _ _ _ _ _ _ _ two_pos (by positivity) (by positivity) this.1 this.2.1
    this.2.2.1 this.2.2.2.1 this.2.2.2.2
  simp only [Nat.cast_one, Nat.cast_ofNat] at key
  exact ⟨_, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, by linarith,
    MLDSA.Long.mono (key (by linarith)).1 one_half_pos (by linarith), fun h => absurd h.1 (by norm_num)⟩
end LowerBounds.Aggregate.Quantum.Witness
