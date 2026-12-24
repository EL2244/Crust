import Rime.Counted.Proof.Bytes.Ask
import Rime.Counted.Proof.Bytes.Key
import Rime.Counted.Proof.Bytes.Read
open Cost
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Strings
open Classical Function Cost.Val
open Rime
open Common (Bytes Mat Prog call)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ t : Fees} {a : ℕ}

theorem way_eq (spare : Bool) {z : Ora x.T} (n : ∀ rho, z ≠ .a rho) :
    oraWay x spare z = (x.C.reading · z) <$> readStr x (oraPiece spare z) := by
  cases z <;> first | rfl | exact absurd rfl (n _)
theorem piece_long (spare : Bool) (z : Ora x.T) : (oraPiece spare z).len x.L = x.L ∧ (oraPiece spare z).Fits := by
  unfold oraPiece; split_ifs <;> exact ⟨rfl, trivial⟩
theorem more_le (z : Ora x.T) : strMore z ≤ 2 ^ 22 := by unfold strMore; split_ifs <;> omega
theorem ex_branch {Q α : Type} {R : Q → Type} {J : Port Q R} {v : Val} {P : Prop} {p : Prog Q R α} {r : _root_.Cost.Rep α} {b m n : ℕ} {c c' c'' : Code}
    (h : Ev E v P (sized b) c m) (yes : P → Ex E δ J v p r c' n) (no : ¬ P → Ex E δ J v p r c'' n) : Ex E δ J v p r (.ite c c' c'') (m + n + 1) :=
  ⟨Sim.test h (fun _ _ u => (yes u).out.mono fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩)
    fun _ _ u => (no u).out.mono fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩⟩
theorem ora_sum (P : Pays φ t) (b : Bool) (s : ℕ) : 1 + 14 + ((if b then 2 ^ 30 + 2 ^ 23 + 2 ^ 18 else 900000) + 66 * s +
    (s + if b then 2 ^ 22 else 2 ^ 11) + t.big + t.bit * (s + if b then 2 ^ 22 else 2 ^ 11) + (if b then 2 ^ 29 else 2 ^ 22 + 2 ^ 20) + 12) + 1 + 100 ≤
      (if b then φ.big else φ.call) + φ.bit * s := by
  obtain ⟨p₁, ⟨p₂, -⟩, -, p₄⟩ := P
  have := Nat.mul_le_mul_right s p₄
  unfold lightWork heavyWork bitWork at *
  rw [add_mul] at this; rw [mul_add, mul_comm t.bit (ite ..)]
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> linarith
variable (h : x.ρ ∈ Rime.rows)
include h
theorem stream_ex (spare : Bool) {z : Ora x.T} {c : Code} {m s : ℕ} (n : ∀ rho, z ≠ .a rho) (hp : ∀ p, z = .h (.description p) → p.name.length < 256)
    (K : Gives E (code (back θ z)) (oraKey spare (back θ z)) c m) (hs : (oraKey spare (back θ z)).size ≤ s) (ha : s ≤ a) :
    Ex E δ (piecePort θ a t) (code (back θ z)) (oraWay x spare z) exact (askThen (.pair (.num 3) c) (reading_at h).code)
      (m + s + t.big + t.bit * s + readWork z + 12) := by
  have e := piece_key h θ spare hp
  have l := Witness.reach_le x h
  rw [way_eq spare n]
  refine (read_ex (s := s) (g := t.big + t.bit * s) (m' := readWork z) (((ev_num 3 3).two K).as ?_) ha ?_ fun o N g u => ?_).mono
    (fun _ _ => id) (by omega)
  · rintro _ ⟨_, _, rfl, u, rfl⟩; exact ⟨by rw [e, u.1]; rfl, by rw [e]; exact hs, (piece_long spare z).2⟩
  · rw [e]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _
  · rw [(piece_long spare z).1] at g u
    rcases back_cases θ z with b | ⟨p, rfl⟩
    · rw [b]; exact (reading_at h).spec E z o N n g (by omega)
    · exact (reading_at h).spec E (.h (.description (real θ p))) o N nofun g (by omega)
theorem ora_at (spare : Bool) : Made 1256000 fun c => ∀ E (φ t : Fees) θ a z w, Pays φ t → φ.β + 2 ^ 24 ≤ a → oraCall θ φ z w →
    ∃ n, Ex E 0 (piecePort θ a t) w (oraWay x spare z) exact c n ∧ n + 100 ≤ oraFee θ φ z := by
  refine ⟨.ite (ap .eq .fst (.num 1)) (.comp xofCode .snd) (askThen (.pair (.num 3) (ora_key h spare).code) (reading_at h).code),
    fun E φ t θ a z w P ha ⟨⟨e, hs⟩, hp, hk⟩ => ?_, Sized.out.trans (by decide +kernel)⟩
  subst e
  obtain ⟨k, l, e, -, e₁, -⟩ := tag_ora (back θ z)
  have T := tag_ev (E := E) (c := .fst) (v := code (back θ z)) (congrArg (fun u => pure (u, 1)) e) (by omega) (by decide) e₁
  obtain ⟨p₁, ⟨p₂, p₃⟩, p₅, p₄⟩ := P
  by_cases n : ∃ rho, z = .a rho
  · obtain ⟨rho, rfl⟩ := n
    refine ⟨_, ex_branch T (fun _ => (xof_ex (by omega) rho).after (c' := .snd) rfl) fun u => absurd ⟨_, rfl⟩ u, ?_⟩
    simp only [oraFee, Heavy, if_true]; unfold heavyWork at p₃; omega
  · have b : Heavy (back θ z) = Heavy z ∧ Few 10 (back θ z) ∧ ¬ ∃ rho, back θ z = .a rho := by
      rcases back_cases θ z with b | ⟨p, rfl⟩
      exacts [by rw [b]; exact ⟨rfl, hk, n⟩, ⟨rfl, trivial, nofun⟩]
    have := more_le (back θ z)
    have A := stream_ex (δ := 0) (t := t) (a := a) h spare (fun r u => n ⟨r, u⟩) hp ((ora_key h spare).spec E _ _ le_rfl b.2.1)
      (key_size h spare b.2.1) (by omega)
    refine ⟨_, ex_branch T (fun u => absurd u b.2.2) fun _ => A, ?_⟩
    unfold oraFee keyWork strMore readWork
    rw [b.1]; exact ora_sum ⟨p₁, ⟨p₂, p₃⟩, p₅, p₄⟩ _ _
theorem fips_at : Made 1126000 fun c => ∀ E (φ t : Fees) θ a, Pays φ t → φ.β + 2 ^ 24 ≤ a →
    Ways E (fipsPort φ) (piecePort θ a t) (fun y => oraWay x false (.f y)) c := by
  refine ⟨.comp (askThen (.pair (.num 3) (fips_key h).code) (reading_at h).code) (.pair (.num 3) .id),
    fun E φ t θ a P ha => Ways.of fun y v ⟨e, hs⟩ => ?_, Sized.out.trans (by decide +kernel)⟩
  obtain rfl := Sum.inl.inj e
  have s : (code (Ora.f y : Ora x.T)).size = (code y).size + 4 := by change (num 3).size + _ + 1 = _; simp +ground only [Val.size]; omega
  have k := key_size h false (z := .f y) (k := 0) trivial
  have A := stream_ex (δ := 0) (E := E) (θ := θ) (t := t) (a := a) h false (z := .f y) nofun nofun
    (((fips_key h).spec E _ y le_rfl).as fun _ u => u.trans (if_neg (by simp)).symm) k (by simp only [strMore, Heavy] at *; simp; omega)
  refine ⟨_, A.after (k := 5) rfl, ?_⟩
  have := Nat.mul_le_mul_right (code y).size P.bit; have := P.call
  rw [add_mul] at *
  simp only [fipsPort, s, strMore, readWork, Heavy, lightWork, bitWork, mul_add, Bool.false_eq_true, if_false] at *; omega
end Rime.Counted.Strings
