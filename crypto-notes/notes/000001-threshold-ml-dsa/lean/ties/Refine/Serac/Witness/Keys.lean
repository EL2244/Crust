import Refine.Serac.Proof.Keys
import Refine.Serac.Proof.View
import Refine.Serac.Proof.Order
import Refine.Serac.Statement.Dealer
import Refine.NunatakCores.Witness.Keys
/-! # Rows, shares and orders exist, and the tests can pass and fail -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Refine.Serac.Proof Classical
open serac.profile (Profile)
open Refine.NunatakCores (deg atCore block)
open Common (Bytes)
open Refine.NunatakCores.Witness (copies copies_val importable)
open Fips204 (ml65 skDecode)
open Common.Negacyclic (mul conj elt)
open _root_.MoulinCores (KeyTest Admitted cross sideSquares)

/-- Two of three, and three of four on two slots. -/
def twoOfThree : Profile := ⟨.First, 2#usize, 480#usize, ⟨.Coarse, 3#usize, 1#usize, 2#usize, 0#usize, 18#usize, 5#usize, 10#usize,
  Array.make 4#usize [0#usize, 0#usize, 0#usize, 0#usize], 1#usize, 0#usize, false⟩, false⟩
def threeOfFour : Profile := ⟨.Second, 3#usize, 480#usize, ⟨.Coarse, 4#usize, 1#usize, 3#usize, 0#usize, 18#usize, 5#usize, 10#usize,
  Array.make 4#usize [0#usize, 0#usize, 0#usize, 0#usize], 2#usize, 0#usize, false⟩, false⟩
/-- **Rows of both kinds exist,** and a profile with four stages is none. -/
theorem rows : Row twoOfThree ∧ Row threeOfFour ∧ ¬ Row { twoOfThree with cores.stages := 4#usize } :=
  ⟨⟨by simp [twoOfThree, table, T, N, f, slots, kept], by simp [twoOfThree, stages], by simp [twoOfThree, T, f], by simp [twoOfThree, nats], rfl⟩,
    ⟨by simp [threeOfFour, table, T, N, f, slots, kept], by simp [threeOfFour, stages], by simp [threeOfFour, T, f], by simp [threeOfFour, nats], rfl⟩, fun h => by simpa [stages] using h.stages.2⟩
/-- **Each row has a set of signers.** -/
theorem chosen (p : Profile) (h : Row p) : Chosen p (2 ^ T p - 1) := by
  have := h.sizes
  refine ⟨?_, (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩
  exact (by decide +kernel : ∀ t ≤ 17, (members (2 ^ t - 1)).card = t) _ (by omega)

/-- Such a share, on the keys of a run among the holders of a list. -/
theorem recorded (p : Profile) (h : Row p) (j : Usize) (hj : j.val < N p) :
    ∃ sh k kems, FitShare sh ∧ Either k ∧ HasAdmitted sh k ∧ sh.group.profile = p ∧ sh.me = j ∧ (∀ s ∈ k.«seal», s.drawn.val = 0) ∧
      NunatakCores.FewKeys kems ∧ NunatakCores.OnRecord k none kems := by
  obtain ⟨sk, ls, -, -, hA, -⟩ := importable
  have lr : (skDecode ml65 sk).rho.length = 32 := by simp [skDecode, Fips204.part, ls]
  have zero : ∀ n, Mldsa.AllRed (List.replicate n (Array.repeat 256#usize 0#u32)) n := fun n =>
    ⟨by simp, fun i hi c _ => by
      rw [getElem!_pos _ i (by simpa using hi), List.getElem_replicate, Array.repeat_val, SeedEngine.Proof.Residue.replicate_zero rfl]; decide⟩
  have s := h.sizes
  have few : (N p - 1).choose (f p) ≤ 2 ^ 22 ∧ 2 * f p + slots p ≤ N p :=
    (by decide +kernel : ∀ x ∈ [[3, 1, 1, 18, 5, 10], [5, 2, 1, 18, 5, 10], [5, 2, 1, 18, 6, 10], [9, 4, 1, 18, 6, 10], [4, 1, 2, 18, 5, 10],
      [7, 2, 3, 18, 6, 10], [10, 3, 4, 18, 6, 10], [13, 4, 5, 18, 6, 10], [25, 8, 9, 19, 6, 11]],
      (x[0]! - 1).choose x[1]! ≤ 2 ^ 22 ∧ 2 * x[1]! + x[2]! ≤ x[0]!) _ h.wide.row
  have valid (d) : Valid ⟨p.cores.n, p.cores.f, d, .Aes, p.cores.slots⟩ :=
    ⟨s.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1.trans (by omega), few.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, few.2⟩
  obtain ⟨holders, kems, short, lists⟩ := NunatakCores.Witness.listed _ (valid (Array.repeat 64#usize 0#u8))
  obtain ⟨k, hk, et, em, on, z, run⟩ := NunatakCores.Witness.eitherRun _ (valid holders) j hj p.sealed
  obtain ⟨o, -, ho⟩ := spec_imp_exists (group_new_spec p (Array.make 3#usize [holders, k.«name», holders])
    (.from (unbytes (skDecode ml65 sk).rho) (by simpa using lr))
    (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) h (by rw [Array.repeat_val]; exact zero 6))
  cases o with
  | none => simp only [Array.from_val, bytes_unbytes] at ho; rw [ho] at hA; cases hA
  | some g =>
    obtain ⟨hg, rfl, e, -⟩ := ho
    have e : g.holders = holders ∧ g.setup = k.«name» := by simp [Array.make] at e; exact ⟨e.1, e.2.1⟩
    have d : deg g.profile.cores ≤ 8 := by have := h.cores.degree.1; unfold Degree at this; omega
    have t : tagged g.profile ≤ 25 := by unfold tagged; split <;> omega
    have red : ∀ n, RedF (List.replicate n seed_engine.fq.F.ZERO) := fun n x hx => List.eq_of_mem_replicate hx ▸ SeedEngine.Proof.isF_zero.1
    let sh (d : Array U8 64#usize) : key.Share := ⟨g, j, Array.repeat 32#usize 0#u8, copies 5 (Array.repeat 256#usize 0#u32) (by omega),
      copies 6 (Array.repeat 256#usize 0#u32) (by omega),
      copies (slots g.profile) (copies (deg g.profile.cores * 1280) 0#u64 (by omega)) (by omega), copies 128 0#u64 (by omega),
      (copies (min 1 (tagged g.profile) * 256) .ZERO (by omega), copies (min 1 (tagged g.profile) * 24) .ZERO (by omega)),
      (copies (tagged g.profile * 256) .ZERO (by omega), copies (tagged g.profile * 24) .ZERO (by omega)),
      copies (tagged g.profile * 256) .ZERO (by omega), .Run, d⟩
    refine ⟨sh (.from (unbytes (boundOf (sh holders) (Seal.delta k))) (by simp [boundOf, digest, Mldsa.read])), k, kems,
      ⟨hg, hj, ?_, ?_, ⟨?_, fun v hv => ?_⟩, ⟨?_, fun x hx => ?_⟩, ?_, ?_, ?_⟩, hk,
      ⟨⟨by rw [et]; exact ⟨rfl, rfl, rfl⟩, by rw [et]; exact e.1.symm, e.2.symm, em, on⟩, by simp only [sh, Array.from_val, bytes_unbytes]; rfl⟩, rfl, rfl, z, short, run, et ▸ lists⟩
    all_goals simp only [sh] at *
    any_goals simp only [copies_val, List.length_replicate, zero, red, and_self]
    · rw [copies_val] at hv
      rw [List.eq_of_mem_replicate hv, copies_val]
      exact ⟨by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
    · rw [copies_val] at hx
      rw [List.eq_of_mem_replicate hx]; decide
/-- **Under each row each holder has a share that fits and has admitted keys of its form.** -/
theorem share (p : Profile) (h : Row p) (j : Usize) (hj : j.val < N p) :
    ∃ sh k, FitShare sh ∧ Either k ∧ HasAdmitted sh k ∧ sh.group.profile = p ∧ sh.me = j ∧ ∀ s ∈ k.«seal», s.drawn.val = 0 :=
  let ⟨sh, k, _, a, b, c, d, e, f, _⟩ := recorded p h j hj; ⟨sh, k, a, b, c, d, e, f⟩

/-- **A request for one kit is accepted,** and the empty body is refused. -/
theorem orders (p : Profile) : (∃ b o, orderOf p b = .ok o) ∧ orderOf p [] = .error .Malformed := by
  have h : Ordered p ⟨0#u32, .Kits 1#usize⟩ :=
    ⟨by simp [countOf, kindOf], by simp, by simp [named], by simp [carried, named], by simp [carried, named], by simp [batchesOf, carried, named, NunatakCores.firsts]⟩
  refine ⟨⟨_, _, dif_pos ⟨_, h, rfl⟩⟩, dif_neg fun ⟨o, _, e⟩ => ?_⟩
  simpa [body] using congrArg List.length e

/-- **The window holds the middle of the circle and not zero,** at each place of each row. -/
theorem window (p : Profile) (h : Row p) (l : ℕ) : InWindow p l 4190208 ∧ ¬ InWindow p l 0 := by
  have a := (windows_holds p h).1 l
  have b := h.cores.block_small (h.cores.line_lt (Nat.mod_lt l (show 0 < NunatakCores.block p.cores by have := h.cores.block_eq; omega)))
  simp only [InWindow, atCore, q, abs_lt] at *
  omega

theorem unpack_zeros (w n : ℕ) : unpack w n (List.replicate ((n * w + 7) / 8) 0) = some (List.replicate n 0) := by
  have z (k : ℕ) : number (List.replicate k 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, number_cons, ih]; rfl
  rw [unpack, if_pos ⟨by simp, by rw [z]; positivity⟩, z]
  simp [split, List.map_const']
/-- **A reply of zeros to the first stage passes under one J' and fails under another,** and the empty reply is refused. -/
theorem views (p : Profile) (h : Row p) (S : ℕ) (mu : Bytes) : let reply := List.replicate (replyBytes p (blocks p S) 1) 0
    (∃ s, take p (opening p S (List.replicate 1536 (2 ^ (kept p - 5))) mu) 1 reply = .ok (s, true)) ∧
    (∃ s, take p (opening p S (List.replicate 1536 0) mu) 1 reply = .ok (s, false)) ∧ ∀ s, take p s 1 [] = .error .Malformed := by
  have hs := h.stages
  obtain ⟨b1, -, b3, b4, -⟩ := h.cores.block_eq
  have key (d : ℕ) : ∃ s, take p (opening p S (List.replicate 1536 d) mu) 1 (List.replicate (replyBytes p (blocks p S) 1) 0) =
      .ok (s, decide (∀ l < block p.cores, InWindow p l (16 * ((q - 1) / 2 ^ kept p) * d % q))) := by
    have e1 : unpackQ (block p.cores) ((List.replicate (replyBytes p (blocks p S) 1) 0).take ((block p.cores * 23 + 7) / 8)) =
        some (List.replicate (block p.cores) 0) := by
      rw [List.take_replicate, min_eq_left (by simp [replyBytes]), unpackQ, unpack_zeros]; simp
    have e2 (c : 1 = stages p) : (unpackP 1 ((List.replicate (replyBytes p (blocks p S) 1) 0).drop ((block p.cores * 23 + 7) / 8))).map (·[0]!)
        = some 0 := by
      rw [List.drop_replicate, show replyBytes p (blocks p S) 1 - (block p.cores * 23 + 7) / 8 = (1 * 49 + 7) / 8 by
        rw [replyBytes, if_neg one_ne_zero, if_pos c]; omega, unpackP, unpack_zeros]
      simp [wideP]
    have e3 (s : Shown) (hd : s.difference = List.replicate 1536 d) (x : ℕ) : decide (∀ l, (1 - 1) * block p.cores ≤ l → l < 1 * block p.cores →
        InWindow p l (lowPart p { s with
          low := s.low.take ((1 - 1) * block p.cores) ++ List.replicate (block p.cores) 0 ++ s.low.drop (1 * block p.cores), d := x } l)) =
        decide (∀ l < block p.cores, InWindow p l (16 * ((q - 1) / 2 ^ kept p) * d % q)) := by
      refine decide_eq_decide.2 (forall_congr' fun l => ?_)
      simp only [Nat.sub_self, zero_mul, zero_le, true_implies, one_mul, lowPart, hd]
      refine forall_congr' fun hl => ?_
      rw [show (List.replicate 1536 d)[l]! = d from (show ∀ n, l < n → (List.replicate n d)[l]! = d from fun n h => by simp [h]) _ (by omega),
        List.take_zero, List.nil_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simpa using hl), List.getElem_replicate,
        zero_add]
    rw [take, if_neg (by rintro (c | c); exacts [by omega, c List.length_replicate]), if_neg one_ne_zero]
    simp only [e1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    split
    · next c => rw [e2 c, Option.bind_some, e3 _ rfl]; exact ⟨_, rfl⟩
    · rw [e3 _ rfl]; exact ⟨_, rfl⟩
  refine ⟨?_, ?_, fun s => if_pos (.inr (by simp [replyBytes]; omega))⟩
  · obtain ⟨s, e⟩ := key (2 ^ (kept p - 5))
    have : 16 * ((q - 1) / 2 ^ kept p) * 2 ^ (kept p - 5) % q = 4190208 := by
      have := h.sizes
      rcases (by omega : kept p = 9 ∨ kept p = 10) with k | k <;> rw [k] <;> norm_num
    exact ⟨s, e.trans (by rw [this, decide_eq_true fun l _ => (window p h l).1])⟩
  · obtain ⟨s, e⟩ := key 0
    exact ⟨s, e.trans (by rw [decide_eq_false fun c => (window p h 0).2 (by simpa using c 0 (by omega))])⟩

/-- **The zero key passes the key test, and the key of fours fails it. The zero challenge is admitted.** -/
theorem tests : KeyTest 0 ∧ ¬ KeyTest (fun _ => 4) ∧ Admitted 0 := by
  have z : mul (0 : Fin 256 → ℤ) (conj 0) = 0 := funext fun k => by simp [self_eq]
  have e (l : Fin 5) : elt (0 : Fin (5 * 256) → ℤ) l = 0 := rfl
  refine ⟨by simp [KeyTest, cross, e, z, sideSquares], fun h => ?_, by simp [Admitted, z, sideSquares]⟩
  have := h.1
  simp [cross, self_eq, elt] at this

/-- **A stream of zeros holds enough strings** for a dealer's draws. -/
theorem enough (p : Profile) : (smalls (fun _ => 0) 2816 0).isSome ∧ ∀ i, (draws p (fun _ => 0) i).isSome := by
  have a (n i) : (smalls (fun _ => 0) n i).isSome := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [smalls, small, dif_pos ⟨0, by decide⟩]; simpa using ih _
  have zero (i n) : number (Mldsa.read (fun _ => 0) i n) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Mldsa.read, List.ofFn_succ, number_cons] at ih ⊢; simpa using ih
  have b (n i) : (manyBelowQ (fun _ => 0) n i).isSome := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [manyBelowQ, belowQ, dif_pos ⟨0, by simp [triple, zero]⟩]; simpa using ih _
  have c (n i) : (manyBelowWide (fun _ => 0) n i).isSome := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [manyBelowWide, belowWide, dif_pos ⟨0, by simp only [zero]; decide +kernel⟩]; simpa using ih _
  refine ⟨a _ _, fun i => ?_⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (b (2816 * tagged p) i)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (b (f p * (2816 * (1 + 2 * tagged p))) (x.2 + 32 * (24 * tagged p)))
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (c (f p * 128) (y.2 + 32 * (f p * (24 * tagged p))))
  simp [draws, hx, hy, hz]

end Refine.Serac.Witness
