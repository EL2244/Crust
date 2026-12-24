import Selection.Proof.Compose.Repeat
import Selection.Proof.Sdith.Keys
import Selection.Proof.Sdith.Mean
import Selection.Spec.Sdith.Deployed
/-! Calls that are new under given functions, and the mean work of `Gen`. -/
namespace Selection.Sdith
open Faest Faest.Enum Seeds Ratio Repeat
open Faest.Prog hiding pure bind

section
variable {κ n : Nat} {O : Sig} {α : Type} {C : CipherIn O κ n} {f : (q : O.Q) → O.R q} {M : List (Selection.Call κ n)}

def novel (C : CipherIn O κ n) (f : (q : O.Q) → O.R q) (M : List (Selection.Call κ n)) (q : O.Q) : Bool :=
  (entry C q (f q)).any (· ∉ M)

theorem fresh_pinned {p : Prog O α} {m : Nat} (h : (pin f p).AtMost (novel C f M) m) : fresh C f M p ≤ m := by
  induction p generalizing m with
  | pure a => exact Rat.natCast_nonneg
  | unif j k ih =>
    show (Prog.unif j fun i => withFns f (C.logged (k i))).expect _ ≤ _
    rw [expect_unif]; exact avg_le fun i => ih i (h i)
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 (show (Prog.query q fun _ => pin f (k (f q))).AtMost _ m from h)
    have h3 := ih _ (h2 (f q))
    have h4 := fresh_bind (C := C) (f := f) (M := M) (ask q) k
    have h5 : outside M (entry C q (f q)) ≤ if novel C f M q then 1 else 0 := by
      split
      · refine Nat.le_trans (outside_le_length ..) ?_
        unfold entry; cases C.asks q <;> simp
      · next e => exact length_eraseDups_le (l' := []) (by simpa [novel] using e)
    rw [fresh.eq_1 _ _ _ (ask q), logged_ask] at h4
    refine Rat.le_trans h4 (Rat.le_trans (Rat.add_le_add_left.2 h3) ?_)
    show ((outside M (entry C q (f q)) : Nat) : Rat) + _ ≤ _
    exact_mod_cast (by split at h5 <;> simp_all <;> omega)

theorem all_exists {P : α → Prop} {p : Prog Sig.empty α} (h : All P p) : ∃ a, P a := by
  induction p with
  | pure a => exact ⟨a, h⟩
  | unif j k ih => exact ih 0 (h 0)
  | query q => exact nomatch q

theorem pinned_of_log {p : Prog O α} (h : All (fun r => ∀ c ∈ r.2, c ∈ M) (withFns f (C.logged p))) :
    (pin f p).AtMost (novel C f M) 0 := by
  induction p with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    replace h : All _ (withFns f (loggedFrom C (k (f q)) (entry C q (f q) ++ []))) := h
    rw [loggedFrom_eq, withFns_bind, all_bind] at h
    obtain ⟨r, hr⟩ := all_exists h
    refine Thr.Count.query0 ?_ fun _ => ih _ (h.mono fun r hr c hc => hr c (List.mem_append_left _ hc))
    simpa [novel] using fun c hc => hr c (List.mem_append_right _ (List.mem_append_left _ hc))

theorem icm_enc (k : BitVec κ) (x : BitVec n) (g : BitVec n → Rat) : icm (fun E => g (E.enc k x)) = avg g := by
  have h (u : BitVec n) := icm_relabel k (σ := (· ^^^ u)) (σ' := (· ^^^ u)) (by simp [BitVec.xor_assoc])
    (by simp [BitVec.xor_assoc]) fun F => g (F k x)
  simp only [ite_true] at h
  rw [← avg_const (α := BitVec n) (icm _), ← avg_congr h]
  unfold icm
  rw [← expect_avg_comm]
  exact (congrArg _ (funext fun E => Reg.xor_left _ g)).trans (expect_const ..)

end

variable {P : Params} {H : Hashes P} {f : Fns P}

theorem novel_cipher {M} (q : Call) (h : novel (cipherIn H) f M q) : q.isCipher := by cases q <;> first | rfl | cases h

def Short (b : Block) : Prop := ∃ t ∈ List.range 4, ¬(b.extractLsb' (32 * t) 32).toNat < 185 * 23216039

theorem avg_short : avg (fun b => ind (Short b)) ≤ 4 * (81 / 2 ^ 32) := by
  refine avg_ind_exists_le_mul (List.range 4) _ fun t ht => ?_
  have ht := List.mem_range.1 ht
  rw [Reg.extract (32 * t) 32 (by omega) fun x => ind (¬x.toNat < 185 * 23216039)]
  refine Rat.le_trans (avg_ind_le_length ((List.range 81).map fun j => .ofNat 32 (185 * 23216039 + j)) fun x hx => ?_) ?_
  · have := x.isLt
    exact List.mem_map.2 ⟨x.toNat - 185 * 23216039, List.mem_range.2 (by omega),
      by rw [Nat.add_sub_cancel' (by omega)]; simp⟩
  · rw [card_bitVec, List.length_map, List.length_range]; decide +kernel

theorem words_pinned {p} (seed) (m left : Nat) (found) (hm : 56 ≤ found.length + 4 * m)
    (h : ∀ s < left, left ≤ s + m → ¬Short (f (.enc seed (.ofNat 128 (2 ^ 26 - 1 - s))))) :
    (pin f (acceptedWords seed left found)).AtMost p m := by
  induction left generalizing found m with
  | zero => trivial
  | succ left ih =>
    rw [acceptedWords]
    split
    · trivial
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine atMost_query.2 ⟨fun _ => by omega, fun _ => (ih m _ ?_ fun s a b => h s (by omega) (by omega)).mono (by split <;> omega)⟩
    have := h left (by omega) (by omega)
    simp only [Short, not_exists, not_and, Decidable.not_not] at this
    rw [List.length_append, List.filter_eq_self.2 (by simpa using this), List.length_map, List.length_range]
    omega

theorem mean_words (seed) {n : Nat} (hn : n = 2 ^ 26) :
    icm (fun E => fresh (cipherIn H) ((cipherIn H).fns E) [] (acceptedWords seed n [])) ≤ 88 := by
  let bad (E : Cipher 128 128) (s : Nat) := ind (Short (E.enc seed (.ofNat 128 (2 ^ 26 - 1 - s))))
  have h1 (E) : fresh (cipherIn H) ((cipherIn H).fns E) [] (acceptedWords seed n []) ≤
      14 + n * lsum (List.range' (n - 14) 14) (bad E) := by
    have h0 := lsum_nonneg (l := List.range' (n - 14) 14) (f := bad E) fun _ _ => ind_nonneg _
    have hn0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
    by_cases hb : ∃ s ∈ List.range' (n - 14) 14, Short (E.enc seed (.ofNat 128 (2 ^ 26 - 1 - s)))
    · obtain ⟨s, hs, hb⟩ := hb
      have h2 := le_lsum_of_mem (f := bad E) (fun _ _ => ind_nonneg _) hs
      rw [show bad E s = 1 from ind_true hb] at h2
      have h3 := fresh_costs (H := H) (f := (cipherIn H).fns E) (M := []) (acceptedWords_calls seed n [])
      have h4 := Rat.mul_le_mul_of_nonneg_left h2 hn0
      grind
    · have h3 := fresh_pinned (C := cipherIn H) (M := []) (words_pinned (f := (cipherIn H).fns E) seed 14 n [] (by decide)
        fun s a b c => hb ⟨s, List.mem_range'_1.2 (by omega), c⟩)
      have h4 := Rat.mul_nonneg hn0 h0
      have : ((14 : Nat) : Rat) = 14 := rfl
      grind
  refine Rat.le_trans (expect_mono _ h1) ?_
  rw [expect_add, expect_const, expect_mul_left, expect_lsum]
  have h2 := lsum_le_length_mul (l := List.range' (n - 14) 14) (f := fun s => icm (bad · s)) fun s _ =>
    Rat.le_trans (le_of_eq' (icm_enc seed _ fun b => ind (Short b))) avg_short
  rw [List.length_range'] at h2
  refine Rat.le_trans (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left h2 Rat.natCast_nonneg)) ?_
  rw [hn]; decide +kernel

theorem genCalls_le (P) (hashes : Prog Sig.empty (Hashes P)) : genCalls hashes ≤ 39800 := expect_le _ fun H => by
  have h (n) (hn : n = 2 ^ 26) : meanCalls (cipherIn H) ((bits 128).bind fun seed => (bits 128).bind fun s =>
      (acceptedWords s n []).bind fun words => keyPair seed fun c => words.getD c 0 % 185) ≤ 39800 := by
    have h1 (f : Fns P) : fresh (cipherIn H) f [] ((bits 128).bind fun seed => (bits 128).bind fun s =>
        (acceptedWords s n []).bind fun words => keyPair seed fun c => words.getD c 0 % 185) ≤
        0 + (0 + avg fun s => fresh (cipherIn H) f [] (acceptedWords s n []) + (39712 : Nat)) := by
      refine fresh_bind_le' (fresh_free (atMost_bits 128 0)) fun seed => Rat.le_trans (fresh_bind ..) ?_
      rw [withFns_bits, expect_bits]
      exact Rat.le_trans (Rat.add_le_add_right.2 (fresh_free (atMost_bits 128 0))) (Rat.add_le_add_left.2 (avg_mono fun s =>
        fresh_bind_le' Rat.le_refl fun _ => fresh_costs ((matrix_calls _).map _)))
    rw [meanCalls_eq]
    refine Rat.le_trans (expect_mono _ fun E => h1 _) ?_
    simp only [Rat.zero_add]
    rw [expect_avg_comm]
    refine avg_le fun s => ?_
    rw [expect_add, expect_const]
    have := mean_words (H := H) s hn
    exact Rat.le_trans (Rat.add_le_add_right.2 this) (by decide +kernel : (88 : Rat) + (39712 : Nat) ≤ 39800)
  exact h _ rfl

abbrev Asks (H : Hashes P) (f : Fns P) (c : Selection.Call 128 128) {α : Type} (p : Prog (O P) α) : Prop :=
  All (fun r => c ∈ r.2) (withFns f ((cipherIn H).logged p))

theorem Asks.bind {α β c} {p : Prog (O P) α} (h : Asks H f c p) (k : α → Prog (O P) β) : Asks H f c (p.bind k) := by
  simp only [Asks, logged_bind, withFns_bind, withFns_pure]
  exact All.bind h fun r hr => all_any fun _ => List.mem_append_right _ hr

theorem asks_each {α β c} {g : α → Prog (O P) β} {l a} (ha : a ∈ l) (h : Asks H f c (g a)) (done) :
    Asks H f c (each g l done) := by
  induction l generalizing done with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.bind _
    · exact (all_log_bind (M := fun _ => [c]) fun _ => (ih ha _).mono (by simp)).mono (by simp)

theorem matrix_log (seed) {n} (hn : n < 39712) :
    ⟨seed, .ofNat 128 n, f (.enc seed (.ofNat 128 n))⟩ ∈ matrixLog H f seed := by
  obtain ⟨_, h⟩ := logged_det (H := H) (f := f) (det_matrix seed)
  suffices a : Asks H f _ (matrix seed) by rwa [Asks, h] at a
  have hl : n / 4 ∈ List.range 9928 := List.mem_range.2 (by omega)
  rw [matrix_eq]
  generalize List.range 9928 = l at hl
  refine asks_each hl ?_ _
  unfold matrixColumn
  refine ((asks_each (a := .ofNat 128 n) ?_ (List.mem_singleton_self _) _).bind _).bind _
  exact Vector.mem_toList_iff.2 (Vector.mem_ofFn.2 ⟨⟨n % 4, Nat.mod_lt _ (by decide)⟩, by rw [Nat.div_add_mod]⟩)

theorem genCallsBound : GenCalls := fun P hashes => ⟨le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _)
  fun H _ => le_expect_on (all_valid _ _) fun E _ => le_expect_on gen_log fun r hr => by
    obtain ⟨m, hm⟩ : ∃ m, m = 39712 := ⟨_, rfl⟩
    have := List.Nodup.length_le_of_subset (l₁ := (List.range m).map fun n =>
      (⟨r.1.1.seed, .ofNat 128 n, E.enc r.1.1.seed (.ofNat 128 n)⟩ : Selection.Call 128 128)) (l₂ := r.2.eraseDups)
      (List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {a b} ha hb ne e => ne (by
        have := congrArg (·.inp.toNat) e
        simp only [BitVec.toNat_ofNat, List.mem_range] at this ha hb
        omega)))
      fun c hc => (List.mem_map.1 hc).elim fun n hn =>
        List.mem_eraseDups.2 (hr c (hn.2 ▸ matrix_log _ (hm ▸ List.mem_range.1 hn.1)))
    rw [List.length_map, List.length_range, hm] at this
    exact_mod_cast this, genCalls_le P hashes⟩

end Selection.Sdith
