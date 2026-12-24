import Frm.TestProg
import Frm.CmaLevel
import Frm.CmaWeak
import Frm.EvVer
import Frm.EvRsa
import Frm.EvPaillier
import Frm.GameSecEx
/-! Tests of the levels of unforgeability, the weak game, and keys and verifiers of the evaluation class. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Ev

/-- With party 9 corrupt and threshold 3, the three levels need one signer, two signers, and two signers that name one set. -/
theorem level_values :
    ((thr [9] 3).cor 9 ∧ ¬ (thr [9] 3).cor 3 ∧ (thr [9] 3).ok [1, 2, 3] ∧ ¬ (thr [9] 3).ok [1, 2] ∧ ¬ (thr [9] 3).ok [1, 2, 2]) ∧
    (tf0 [9] [(3, 8, none)] 8 ∧ ¬ tf0 [9] [(9, 8, none), (3, 6, none)] 8) ∧
    (tf1 [9] 3 [(3, 8, none), (4, 8, some [])] 8 ∧ ¬ tf1 [9] 3 [(3, 8, none), (3, 8, some []), (9, 8, none), (4, 6, none)] 8) ∧
    (tf4 [9] 3 [(3, 8, some [3, 4, 9]), (4, 8, some [3, 4, 9])] 8 ∧ ¬ tf4 [9] 3 [(3, 8, some [3, 4, 9]), (4, 8, some [3, 4])] 8 ∧
      ¬ tf4 [9] 3 [(3, 8, some [3, 3])] 8 ∧ ¬ tf4 [9] 3 [(3, 8, some [3, 9])] 8) ∧
    Free [(3, 8, none)] ∧ ¬ Free [(3, 8, none), (3, 8, some [])] ∧ Named [(3, 8, some [])] ∧ ¬ Named [(3, 8, some []), (3, 8, none)] := by
  have one : ∀ {l : List (Appr Nat Nat)}, tf4 [9] 3 l 8 → ∃ W : List Nat, W.Nodup ∧ 2 ≤ (W.filter (· ∉ [9])).length ∧
      (∀ i ∈ W, i ∉ [9] → (i, 8, some W) ∈ l) ∧ ∃ i, (i, 8, some W) ∈ l := fun ⟨W, d, c, s⟩ => by
    have c : 2 ≤ (W.filter (· ∉ [9])).length := by simpa using c
    obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := W.filter (· ∉ [9])) (by omega)
    exact ⟨W, d, c, s, i, s i (List.mem_filter.1 hi).1 (of_decide_eq_true (List.mem_filter.1 hi).2)⟩
  refine ⟨by simp [thr], by simp [tf0, Signer], ⟨⟨[3, 4], by simp [Signer]⟩, fun ⟨V, d, c, s⟩ => ?_⟩,
    ⟨⟨[3, 4, 9], by simp⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩, by simp [Free, Named]⟩
  · match V, d, c, s with
    | a :: b :: _, d, _, s => have x := s a (by simp); have y := s b (by simp); simp [Signer] at x y d; omega
  all_goals obtain ⟨W, d, c, s, i, h⟩ := one h; simp at h
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simpa using s 4
    · simpa using s 3
  · rw [h.2] at d; simp at d
  · rw [h.2] at c; simp at c

theorem forgeTf_values :
    let T (i m : Nat) : Prog (SH Nat Nat Nat ⊕ FA Nat Nat Nat) (SB Nat Nat ⊕ FC Nat Nat Nat (Nat × Nat × Nat) Nat) (Nat × Nat × Nat × Nat × Nat) :=
      .ask (.inr (.give 3)) fun _ => .ask (.inl (.approve (3, 8, none))) fun _ => .ret (i, m, 5, 2, 7)
    let win := forgeTf (tf0 [9]) vf (alg.res pol false [7])
    win (T 3 9) = 1 ∧ win (T 3 8) = 0 ∧ win (T 4 9) = 0 ∧ win (T 3 1) = 0 := by
  unfolds [forgeTf, tf0, Signer, note, viaHash, vf, Alg.res, alg, lazy, look, E_one]

/-- The adversary in the weak game gets the key and the signatures, and wins only outside the list. -/
theorem weak_values :
    let vf (p m : Nat) (o : Nat × Nat × Table Nat Nat) : Prog Nat Nat Bool := .ask 0 fun y => .ret (m < 9 && p == 6 && o == (6, y, [(1, 15), (2, 25)]))
    let win (m : Nat) := weak (.pure 5) (· + 1) (fun k m => (k, m, [])) vf [3, 4] [1, 2] fun p s =>
      .ask 0 fun y => .ret (m, p, y, s.map fun x => (x.1, x.2.1 + 10 * x.2.2.1))
    (win 3 = 1 ∧ win 1 = 0 ∧ win 2 = 0 ∧ win 9 = 0) ∧
    (outside [1] vf 6 1 (0, 0, []) = .ret false ∧ outside [1] vf 6 2 (0, 0, []) = vf 6 2 (0, 0, [])) ∧
    let T (m : Nat) : Prog (SH Nat Nat Nat ⊕ Unit) Bool Unit := .ask (.inl (.approve (0, 1, none))) fun a => .coin part fun b =>
      if a && b then .ask (.inl (.approve (0, m, none))) fun _ => .ask (.inr ()) fun _ => .ret () else .ret ()
    Only [1, 2] (T 2) ∧ ¬ Only [1, 2] (T 3) ∧ ¬ Only [2] (T 2) := by
  refine ⟨?_, by simp [outside], by simp [Only]⟩
  unfolds [weak, lazy, look]
  decide +kernel

/-- BLS verifiers refuse a missing signature, ElGamal decrypts valid ciphertexts only, and Paillier decrypts units only. -/
theorem evaluation_values {K G₁ G₂ Gt : Type} [Lean.Grind.CommRing K] [Mod K G₁] [Mod K G₂] [Mod K Gt] (E : Pairing K G₁ G₂ Gt) (g : G₂) :
    blsVf₂ E g (fun _ (m : Nat) => m) g 0 none = .ret false ∧
    (blsVf (2 : Int) (fun _ (m : Nat) => m) (· * 10 + ·) 5 0 none = .ret false ∧
      blsVf (2 : Int) (fun p (m : Nat) => p + m) (· - 10 * ·) 5 1 (some 3) = .ask 6 fun h => .ret (decide (h = 33))) ∧
    (let L := (elgamal (HX := Unit) (HY := Unit) (.pure (3 : Int)) (2 : Int) fun p c => .ret (c.2.2 == p)).alg;
      L.pub 3 = 6 ∧ L.eval 3 (5, 20, 6) = .ret (some 5) ∧ L.eval 3 (5, 20, 7) = .ret none) ∧
    (let F := paillier (HX := Unit) (HY := Unit) .zero;
      F.pub (16, 15, 4, 4) = 15 ∧ F.ev (16, 15, 4, 4) (paiEnc 15 7 2) = 7 ∧ F.test 15 2 = .ret (some 2) ∧ F.test 15 3 = .ret none) ∧
    (fdh (HX := Nat) .zero fun _ (m : Nat) => m).pub (3, 15, 7) = (15, 7) := by
  refine ⟨rfl, ⟨rfl, ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, by decide +kernel, rfl, rfl⟩, rfl⟩
  simp only [blsVf]; congr 1; funext h; congr 1; exact decide_eq_decide.2 (by omega)

/-- An ElGamal ciphertext, with the arguments of the prover in place of the proof, and its decryption. -/
theorem egEnc_values : ((Sec.egEnc [(3 : Int)] (2 : Int) (fun p r μ => .ret [p, r, μ]) 10 7).run add 0).atoms = [(((6, 37, [10, 3, 7]), 0), 1)] ∧
    (elgamal (HX := Unit) (HY := Unit) (.pure (5 : Int)) (2 : Int) fun _ _ => .ret true).alg.eval 5 (6, 37, ()) = .ret (some 7) :=
  ⟨by decide +kernel, rfl⟩

/-- Each clause in the form of RSA and Paillier keys refuses a record that the others admit. -/
theorem key_forms : (RsaKey (3, 15, 3) ∧ ¬ RsaKey (2, 15, 3) ∧ ¬ RsaKey (1, 0, 1)) ∧
    PaiKey (16, 15, 4, 4) ∧ ¬ PaiKey (16, 15, 2, 8) ∧ ¬ PaiKey (16, 15, 4, 5) ∧ ¬ PaiKey (8, 15, 4, 4) ∧ ¬ PaiKey (31, 15, 4, 4) ∧
      ¬ PaiKey (1, 0, 1, 1) := by
  have k : Kills 15 4 := fun a h => by
    rw [Nat.pow_mod]; rw [Nat.gcd_comm, Nat.gcd_rec] at h
    exact (by decide : ∀ b < 15, Nat.gcd b 15 = 1 → b ^ 4 % 15 = 1) _ (Nat.mod_lt _ (by decide)) h
  refine ⟨⟨⟨3, 15, 3, 4, 2, rfl, by decide, k, rfl⟩, ?_, ?_⟩, ⟨16, 15, 4, 4, rfl, by decide, k, rfl, rfl, by decide⟩, ?_, ?_, ?_, ?_,
    fun ⟨x, n, l, μ, h, z, _⟩ => by simp only [Prod.mk.injEq] at h; omega⟩
  · rintro ⟨d, N, e, l, t, h, -, z, w⟩
    obtain ⟨rfl, rfl, rfl⟩ : d = 2 ∧ N = 15 ∧ e = 3 := by simp only [Prod.mk.injEq] at h; omega
    have : l = 1 ∨ l = 5 := by
      have := Nat.le_of_dvd (by decide) (show l ∣ 5 from ⟨t, by omega⟩)
      exact (by decide : ∀ l ≤ 5, l ∣ 5 → l = 1 ∨ l = 5) l this ⟨t, by omega⟩
    rcases this with rfl | rfl <;> exact absurd (z 2 (by decide)) (by decide)
  · rintro ⟨d, N, e, l, t, h, z, -⟩; simp only [Prod.mk.injEq] at h; omega
  all_goals
    rintro ⟨x, n, l, μ, h, -, z, a, b, c⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    first | cases (by omega : x = 16) | cases (by omega : x = 8) | cases (by omega : x = 31)
    cases (by omega : n = 15)
    first | cases (by omega : l = 4) | cases (by omega : l = 2)
  · exact absurd (z 2 (by decide)) (by decide)
  · cases (by omega : μ = 5); exact absurd a (by decide)
  · exact absurd b (by decide)
  · exact absurd c (by decide)

end Frm.Test
