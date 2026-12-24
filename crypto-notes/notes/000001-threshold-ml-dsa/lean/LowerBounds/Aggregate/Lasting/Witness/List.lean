import LowerBounds.Aggregate.Lasting.Main
import LowerBounds.Aggregate.Lasting.Witness.Limits
import LowerBounds.Aggregate.Lasting.Witness.Clash
import LowerBounds.Aggregate.History.Witness
/-! # The plain list of deterministic votes after a history

Set-up runs any program within the limits of `Limits.lean` and returns the list. The plain list of deterministic signatures on
these messages meets all premises of `Size65Lasting`, for up to 1,024 signers with a cap of 1,000 attempts or more, and for
framing messages from any family that the list names. `Signing.lean` gives such histories. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 2000
set_option exponentiation.threshold 7000

namespace Alg3
variable {X C U B V Y O : Type}
/-- A program on the challenge hash alone, among programs with three oracles. -/
def raise : Alg X C O → Alg3 X C U B V Y O
  | .ret o => .ret o
  | .ask _ x k => .hash x fun c => raise (k c)
theorem raise_spec (H : X → C) (T : (U → B) × (V → Y)) (p : Alg X C O) :
    (raise p).eval H T = p.run H ∧ (raise p).reads H T = [] ∧ asked H ((raise p).fix T id) = asked H p := by
  induction p with
  | ret o => exact ⟨rfl, rfl, rfl⟩
  | ask _ x k ih => exact ⟨(ih _).1, (ih _).2.1, congrArg (x :: ·) (ih _).2.2⟩
end Alg3

namespace MLDSA
variable {N L : ℕ} {M Ω₀ X : Type} [Fintype M] [Nonempty M] [Fintype Ω₀] [Nonempty Ω₀]
  (hist : World N M × Ω₀ → Past N L (Fin N → M))

/-- The stock verifier on each signature, as a program on the challenge hash. -/
def checkAll (p : Fin N → Pub) (mu : Fin N → Dig) (a : List Bool) : Alg (Dig × W1) Seed Bool :=
  (verifyAll (L := 0) p mu a).fix (fun _ => 0, fun _ => 0) id

/-- The plain list of deterministic signatures, on the messages that the history picks. -/
def voted : LastingDesign M N L where
  Ω := Tables M × Ω₀
  St := ((Fin N → Pub) × (Fin N → Dig)) × (Fin N → M)
  Pub := Unit
  R := Unit
  key ω := (World.of ω.1 ω.2.1).key
  rnd _ _ := 0
  digest ω := (World.of ω.1 ω.2.1).digest
  setup ω := (hist (World.of ω.1 ω.2.1, ω.2.2)).map fun i =>
    ((fun j => ((World.of ω.1 ω.2.1).key j).pub, fun j => (World.of ω.1 ω.2.1).digest j (i j)), i)
  list st := st.2
  shown _ := ()
  agg _ _ σ := .ret (sendAll σ)
  ver st a := .raise (checkAll st.1.1 st.1.2 a)
  named _ _ := univ

omit [Nonempty M] in
theorem voted_stock : StockLasting (voted hist) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl⟩

variable (z : (voted hist).Game Rho)
/-- All signers sign their messages. -/
def AllVote : Prop := ∀ j, ((voted hist).scheme.sigOn signer z j ((voted hist).mu z j)).isSome
/-- The signature on the picked message fits the hash under the listed digest. -/
def FitsVote (pick : Rho → M) (j : Fin N) : Prop :=
  ∃ s, (voted hist).scheme.sigOn signer z j ((voted hist).digest z.ω.1 j (pick z.f)) = some s ∧
    z.H ((voted hist).mu z j, point ((voted hist).key z.ω.1 j).pub s) = s.ct

theorem voted_ver (a : List Bool) : (voted hist).scheme.ver ((voted hist).scheme.st z) a =
    (Alg3.raise (checkAll (fun j => ((voted hist).key z.ω.1 j).pub) ((voted hist).mu z) a)).fix z.ω.2.hashes id := by
  have e : (voted hist).scheme.st z = (_, z.ω.2) := (Alg3.run_fix ..).trans (congrArg (·, z.ω.2) (Alg3.map_spec _ id ..).1)
  have e2 : (voted hist).mu z = fun j => (voted hist).digest z.ω.1 j (((voted hist).scheme.st z).1.2 j) := rfl
  rw [e2, e]
  rfl

theorem voted_run (a : List Bool) : ((voted hist).scheme.ver ((voted hist).scheme.st z) a).run z.H = true ↔
    ∃ s, readAll a = some s ∧ ∀ j, (s j).Short ∧
      z.H ((voted hist).mu z j, point ((voted hist).key z.ω.1 j).pub (s j)) = (s j).ct := by
  rw [voted_ver, Alg3.run_fix, id, (Alg3.raise_spec ..).1, checkAll, Alg3.run_fix, id, verifyAll_iff]

theorem voted_succeeds {Q : ℕ} (hQ : ∀ ω H T, (asked H ((hist ω).fix T id)).length ≤ Q) (h : AllVote hist z) :
    ((voted hist).scheme.listed ((voted hist).after z)).Succeeds signer N (Q + N) N (8 * 3309 * N) z := by
  choose s hs using fun j => Option.isSome_iff_exists.1 (h j)
  have e : ((voted hist).scheme.listed ((voted hist).after z)).sigs signer z = fun j => some (s j) := funext hs
  have v : ∀ σ, (((voted hist).scheme.listed ((voted hist).after z)).vq z σ).length ≤ N := fun σ =>
    (congrArg (fun p => (asked z.H p).length) (voted_ver hist z _)).trans_le
      ((congrArg List.length (Alg3.raise_spec ..).2.2).trans_le (verifyAll_calls ..).2)
  refine ⟨⟨fun j _ => h j, ?_⟩, ?_, v _, List.length_ofFn.le, (card_fin N).ge⟩
  · rw [e]
    exact (voted_run hist z _).2
      ⟨s, readAll_some fun j => short_of_sign (hs j), fun j => ⟨short_of_sign (hs j), hash_at (hs j)⟩⟩
  · refine List.length_append.trans_le (add_le_add ((congrArg List.length (List.append_nil _)).trans_le ?_) (v _))
    exact (congrArg List.length (Alg3.map_spec ..).2.2).trans_le (hQ ..)

theorem voted_framed {pick : Rho → M} {j : Fin N} (d)
    (h : ((voted hist).scheme.listed ((voted hist).after z)).Framed signer pick j ((voted hist).derive z d)) :
    FitsVote hist ((voted hist).derive z d) pick j := by
  obtain ⟨s, h1, -, h3, -⟩ := h
  obtain ⟨s', e, g⟩ := (voted_run hist ((voted hist).derive z d) _).1 h3
  have g' := (g j).2
  rw [readAll_sendAll e] at g'
  dsimp only at g'
  rw [update_self, Option.elim_some, read_write (short_of_sign h1)] at g'
  exact ⟨s, h1, g'⟩

omit [Nonempty M] in
theorem voted_reads (ω T H H' r σ) : (voted hist).allReads ω T H H' r σ = ((voted hist).setup ω).reads H T := by
  have e : ∀ st a, ((voted hist).ver st a).reads H T.hashes = [] := fun st a => (Alg3.raise_spec ..).2.1
  simp only [Lasting.allReads, e]
  exact List.append_nil _

theorem Pr_old {trail} {Q R n : ℕ} (h : Within hist trail Q R n) (hN : N ≤ 2 ^ 10) (hn : n ≤ 2 ^ 64) :
    Pr ((voted hist).Old (F := Rho)) ≤ 1 / 2 ^ 200 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hN
  have k1 : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  let l : Lens ((voted hist).Game Rho) (World N M) := Coins.world.comp (lastingWorld (voted hist) (Equiv.refl _))
  let m₀ := Classical.arbitrary M
  have one : (Pr fun w : World N M => ∃ x ∈ (univ : Finset (Fin N × Fin N)), x.1 ≠ x.2 ∧ w.digest x.1 m₀ = w.digest x.2 m₀) ≤
      1 / 2 ^ 201 := by
    refine (Pr_exists _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ) / 2 ^ 255) fun x _ => ?_).trans ?_)
    · by_cases h : x.1 = x.2
      · exact (Pr_mono (F := fun _ => False) fun ω hω => hω.1 h).trans (Pr_false.trans_le (by positivity))
      · exact (Pr_mono fun ω hω => hω.2).trans (Pr_same h _ _)
    · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity)).trans (by norm_num)
  let met : (voted hist).Game Rho → List (Dig × M) := fun z => asked (l.get z).mu (trail (l.get z, z.ω.1.2.2) z.H z.ω.2)
  have two : (Pr fun z => (met z).length ≤ n ∧ Clash (l.get z).mu ∅ (met z)) ≤ 1 / 2 ^ 201 :=
    (l.comp World.muAll).Pr_le fun z => by
      have e : ∀ mu, met ((l.comp World.muAll).set z mu) = asked mu (trail (l.get z, z.ω.1.2.2) z.H z.ω.2) := fun mu =>
        congrArg (asked mu) (congrFun₂ (h.blind (l.get z) z.ω.1.2.2 mu) z.H z.ω.2)
      refine (Pr_mono_inst (Pr_clash (trail (l.get z, z.ω.1.2.2) z.H z.ω.2) n) fun mu c => by
        rw [e] at c; exact c).trans ?_
      rw [card_Dig]
      exact (div_le_div_of_nonneg_right (mul_le_mul k1 k1 (by positivity) (by positivity)) (by positivity)).trans
        (by norm_num)
  refine (Pr_mono fun z hz => ?_).trans ((Pr_or _ _).trans ((add_le_add ((l.Pr_get _).trans_le one) two).trans (by norm_num)))
  have ev : (voted hist).after z = (hist (l.get z, z.ω.1.2.2)).eval z.H z.ω.2 := by
    have e : (voted hist).scheme.st z = (_, z.ω.2) := (Alg3.run_fix ..).trans (congrArg (·, z.ω.2) (Alg3.map_spec _ id ..).1)
    rw [Lasting.after, e]
    rfl
  have mu : ∀ j, (voted hist).mu z j = (l.get z).mu ((l.get z).place j ((hist (l.get z, z.ω.1.2.2)).eval z.H z.ω.2 j)) :=
    fun j => by rw [← ev]; rfl
  have ls := h.listed (l.get z, z.ω.1.2.2) z.H z.ω.2
  have sh := h.short (l.get z, z.ω.1.2.2) z.H z.ω.2
  rcases hz with c | ⟨j, hj⟩
  · obtain ⟨i, j, h1, h2⟩ := not_injective_iff.1 c
    by_cases e : (l.get z).tr ((l.get z).pk i) = (l.get z).tr ((l.get z).pk j)
    · exact .inl ⟨(i, j), mem_univ _, h2, congrArg (fun t => (l.get z).mu (t, m₀)) e⟩
    · exact .inr ⟨sh, _, ls i, notMem_empty _, _, .inr (ls j), fun c => e (congrArg Prod.fst c).symm,
        (mu i).symm.trans (h1.trans (mu j))⟩
  · obtain ⟨m, h1, h2, h3⟩ := h.asks (l.get z, z.ω.1.2.2) z.H z.ω.2 j _ ((Alg3.map_spec _ id ..).2.1 ▸ hj)
    exact .inr ⟨sh, _, ls j, notMem_empty _, _, .inr h3, fun c => h1 (congrArg Prod.snd c), (mu j).symm.trans h2⟩

variable {Q : ℕ} (hQ : ∀ ω H T, (asked H ((hist ω).fix T id)).length ≤ Q) (hN : N ≤ 2 ^ 10) (hQ' : Q ≤ 2 ^ 64) (hL : L ≤ 13107)

include hQ in
theorem voted_calls (ω H) : (asked H ((voted hist).scheme.setup ω)).length ≤ Q :=
  (congrArg List.length (Alg3.map_spec ..).2.2).trans_le (hQ ..)

include hN hQ' hL in
theorem ahead_le' : (N : ℝ) * (L * (1 / 2 ^ 295) + L * Q * (1 / 2 ^ 6000)) ≤ 1 / 2 ^ 200 := by
  have l1 : (L : ℝ) ≤ (13107 : ℕ) := by exact_mod_cast hL
  refine le_trans ?_ (ahead_le (hN.trans (by norm_num)) hQ')
  gcongr

include hQ hN hQ' hL in
theorem Pr_unvoted (hL' : 1000 ≤ L) : (Pr fun z => ¬ AllVote hist z) ≤ 1 / 2 ^ 6 := by
  have n1 : (N : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hN
  have hB : Holds (((voted hist).scheme.folded (fun st => st.1.2) Q).listed fun _ => Classical.arbitrary M)
    (Lens.fst.comp (lastingWorld (voted hist) (Equiv.refl _))) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have a1 : ((81 : ℝ) / 82) ^ L ≤ 1 / 2 ^ 17 := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hL').trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by decide +kernel : 81 ^ 1000 * 2 ^ 17 ≤ 82 ^ 1000)
  have u := (voted hist).scheme.Pr_unsigned signer (F := Rho) (L := L) (fun st => st.1.2) (by positivity)
    ((voted_stock hist).holds _ _).spread (voted_calls hist hQ) fun j g =>
      Pr_mono_inst ((hB.fails_at (fun ω _ => g ω) j).trans (add_le_add le_rfl a1)) fun _ h => h
  exact (Pr_mono_inst u fun _ h => h).trans ((add_le_add (mul_le_mul_of_nonneg_right n1 (by positivity))
    (ahead_le' hN hQ' hL)).trans (by norm_num))

include hQ hN hQ' hL in
theorem Pr_fitVote {pick : (voted hist).St → Fin N → Rho → M}
    (hF : (voted hist).scheme.FreshAfter (fun st => pick st.1) (1 / 2 ^ 253)) (j : Fin N) :
    (Pr fun z => FitsVote hist z ((voted hist).aim pick z j) j) ≤ 1 / 2 ^ 199 := by
  let A := (voted hist).scheme
  let A' := A.aimed (fun st => pick st.1) (fun st => st.1.2) Q
  have u := A'.Pr_fits (L := L) signer Sum.inr hF (fun ω => A'.mu ω j) j
  have v := (A.Pr_up signer (by positivity) ((voted_stock hist).holds _ _).spread (voted_calls hist hQ)
    (fun z => FitsVote hist z ((voted hist).aim pick z j) j) _ fun z hn ⟨s, h1, h2⟩ => by
      have h1' := (A.sign_down signer z hn j _).trans h1
      obtain ⟨i, -, hx, -⟩ := signer.sign_some h1'
      simp only [Lasting.aim, Lasting.mu, Lasting.after] at h1' h2
      rw [show (voted hist).scheme.st (A.down z) = _ from A.st_down z] at h1' h2
      rw [signer_point, signer_pub, signer_hash]
      exact ⟨s, h1', (if_neg fun c => hn j i (by
        have := List.mem_map_of_mem (f := Prod.snd) c; rw [signer_point, signer_pub] at hx; exact hx ▸ this)).symm.trans h2⟩).trans
    (add_le_add u (ahead_le' hN hQ' hL))
  rw [card_Seed] at v
  exact v.trans (by norm_num)

include hN hQ' hL in
/-- **Witness.** After any history within these limits, the premises of `Size65Lasting` hold with `p ≥ 1/2`, `QV = N` and
3,309 bytes a signer, for framing messages from any family that the list names. -/
theorem voted_meets {trail} {R n : ℕ} (h : Within hist trail Q R n) (hL' : 1000 ≤ L) (hR' : R ≤ 2 ^ 64) (hn : n ≤ 2 ^ 64)
    [Fintype X] (hX : Fintype.card X ≤ 2 ^ 1024) {pick : X → Rho → M} (hp : ∀ x, Injective (pick x))
    (family : (Fin N → M) → Fin N → X) :
    StockLasting (voted hist) (Equiv.refl _) ∧ (voted hist).Reads R ∧
      (voted hist).Sound signer (fun st j => pick (family st.2 j)) N (Q + N) N (8 * 3309 * N) (1 / 2 ^ 5) (1 / 2 ^ 140)
        (1 / 2 ^ 140) ∧
      (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 5 - (N + 2) * (1 / 2 ^ 140) - N * (1 / 2 ^ 140 + 1 / 2 ^ 54) -
        N * (4 * N + 8) * (N + (Q + N : ℕ) + R) / 2 ^ 253 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hN
  have q1 : (Q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ'
  have r1 : (R : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hR'
  have rd : ∀ ω H T, (((voted hist).setup ω).reads H T).length ≤ R := fun ω H T =>
    (congrArg List.length (Alg3.map_spec _ id ..).2.1).trans_le (h.reads ..)
  have nr : (N : ℝ) * (N + R) ≤ 2 ^ 10 * (2 ^ 10 + 2 ^ 64) :=
    mul_le_mul n1 (add_le_add n1 r1) (by positivity) (by positivity)
  have ζ : 2 * ((N : ℝ) * ((N + R) / Fintype.card Rho)) ≤ 1 / 2 ^ 150 := by
    rw [card_Rho, ← mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right nr (by positivity)) (by norm_num)).trans (by norm_num)
  have ζ' : (N : ℝ) * ((N + R) / Fintype.card Dig) ≤ 1 / 2 ^ 150 := by
    rw [card_Dig, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right nr (by positivity)).trans (by norm_num)
  have o := Pr_old hist h hN hn
  have hF := ((voted_stock hist).holds _ _).freshAfter pick hX hp fun st => family st.1.2
  generalize hpk : (fun (st : (voted hist).St) j => pick (family st.2 j)) = pk
  replace hF : (voted hist).scheme.FreshAfter (fun st => pk st.1) (1 / 2 ^ 253) := hpk ▸ hF
  refine ⟨voted_stock hist, fun ω T H H' r σ => ?_, ⟨?_, fun j => ?_, ?_⟩, ?_⟩
  · rw [voted_reads]
    exact rd ..
  · have t := ((voted hist).transfer (voted hist).mu (AllVote hist)
      (fun z => ((voted hist).setup z.ω.1).reads z.H z.ω.2) (fun z T ys h => (voted hist).mu_congr z T ys h)
      (fun z => rd ..) fun z T h hz j => by rw [(voted hist).mu_congr z T _ h]; exact hz j).trans
      (add_le_add (add_le_add le_rfl ζ) (add_le_add ((Pr_mono fun z hz => Or.inr hz).trans o) ζ'))
    have u := Pr_unvoted hist h.calls hN hQ' hL hL'
    rw [Pr_not] at u
    have f : ∀ x : ℝ, 1 - 1 / 2 ^ 6 ≤ x + 1 / 2 ^ 150 + (1 / 2 ^ 200 + 1 / 2 ^ 150) → 1 - 1 / 2 ^ 5 ≤ x :=
      fun x hx => by linarith
    exact (f _ ((sub_le_comm.1 u).trans t)).trans (Pr_mono fun p hp => by
      have := voted_succeeds hist _ h.calls hp
      rwa [Lasting.after_derive] at this)
  · have k := (voted hist).Pr_picked pk rd hF j
    have k' : (R : ℝ) * (1 / 2 ^ 253) ≤ 1 / 2 ^ 150 := (mul_le_mul_of_nonneg_right r1 (by positivity)).trans (by norm_num)
    have t := ((voted hist).transfer
      (fun z => update ((voted hist).mu z) j ((voted hist).digest z.ω.1 j ((voted hist).aim pk z j z.f)))
      (fun z => ¬ FitsVote hist z ((voted hist).aim pk z j) j) (fun z => ((voted hist).setup z.ω.1).reads z.H z.ω.2)
      (fun z T ys h => by rw [(voted hist).mu_congr z T ys h, (voted hist).aim_congr pk z T ys h]; rfl) (fun z => rd ..)
      fun z T h hz c => hz (by
        unfold FitsVote at c
        rw [(voted hist).mu_congr z T _ h, (voted hist).aim_congr pk z T _ h] at c; exact c)).trans
      (add_le_add (add_le_add le_rfl ζ) (add_le_add ((Pr_mono fun z hz => (voted hist).old_or_picked j z hz).trans
        ((Pr_or _ _).trans (add_le_add o (k.trans k')))) ζ'))
    have u := Pr_fitVote hist h.calls hN hQ' hL hF j
    rw [Pr_not, Pr_not] at t
    have f : ∀ x : ℝ, 1 - 1 / 2 ^ 199 ≤ 1 - x + 1 / 2 ^ 150 + (1 / 2 ^ 200 + 1 / 2 ^ 150 + 1 / 2 ^ 150) →
      x ≤ 1 / 2 ^ 140 := fun x hx => by linarith
    exact (Pr_mono fun p hp => voted_framed hist _ _ hp).trans (f _ ((sub_le_sub_left u 1).trans t))
  · have t := ((voted hist).untie (F := Rho) (fun z => ¬ (voted hist).Old z)
      (fun z => ((voted hist).setup z.ω.1).reads z.H z.ω.2) (fun z => rd ..)
      fun z T h _ _ hz c => hz (((voted hist).old_congr z T _ h).1 c)).trans (add_le_add le_rfl ζ)
    rw [Pr_not, Pr_not] at t
    have f : ∀ x : ℝ, 1 - 1 / 2 ^ 200 ≤ 1 - x + 1 / 2 ^ 150 → x ≤ 1 / 2 ^ 140 := fun x hx => by linarith
    exact f _ ((sub_le_sub_left o 1).trans t)
  · have a : (N : ℝ) * (4 * N + 8) * (N + (Q + N : ℕ) + R) ≤ 2 ^ 10 * 2 ^ 13 * 2 ^ 66 := by
      push_cast
      exact mul_le_mul (mul_le_mul n1 (by linarith) (by positivity) (by positivity)) (by linarith) (by positivity)
        (by positivity)
    have a' := div_le_div_of_nonneg_right a (show (0 : ℝ) ≤ 2 ^ 253 by positivity)
    have c := mul_le_mul_of_nonneg_right n1 (show (0 : ℝ) ≤ 1 / 2 ^ 140 + 1 / 2 ^ 54 by positivity)
    have c' := mul_le_mul_of_nonneg_right (add_le_add_left n1 2) (show (0 : ℝ) ≤ 1 / 2 ^ 140 by positivity)
    refine le_trans ?_ (sub_le_sub (sub_le_sub (sub_le_sub_left c' _) c) a')
    norm_num
end MLDSA

end LowerBounds.Aggregate
