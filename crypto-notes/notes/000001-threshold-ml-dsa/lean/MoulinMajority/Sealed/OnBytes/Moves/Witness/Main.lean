import MoulinMajority.Sealed.OnBytes.Moves.Witness
import MoulinMajority.Sealed.OnBytes.Witness.Met
import MoulinMajority.Sealed.OnBytes.Tables.Swaps
import MoulinMajority.Sealed.OnBytes.Tables.Games
/-! # The witnesses and the controls hold -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
set_option exponentiation.threshold 2100

/-- A key is its seed and zeros, and a ciphertext holds its coins, which are its secret. -/
def plainKem : MoulinMajority.Kem := ⟨fun x => (List.ofFn x ++ List.replicate 1504 0, []), fun _ m => (List.ofFn m ++ List.replicate 1536 0, m),
  fun _ c n => c.getD n 0, fun _ => True, fun _ => True⟩
def twin : Setup := ⟨256, 2 ^ 64, 1, 2 ^ 64, 1, 2 ^ 64, ∅, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 3, fun _ => .c32⟩
theorem twin_card : #(twin.members 0) = 128 ∧ #(twin.members 1) = 128 := by decide +kernel
theorem twin_mem {ρ} {j : Party twin} (h : j ∈ twin.members ρ) : j.val / 128 = ρ := (mem_filter.1 h).2
theorem twin_ok : twin.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., Nat.mod_lt _ (by norm_num)⟩, fun ρ => ⟨fun a ha b hb h => ?_, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  · have := twin_mem ha; have := twin_mem hb; have h : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1; omega
  by_cases h : ρ = 0 ∨ ρ = 1
  · refine .inr ⟨le_rfl, ?_, rfl⟩
    rcases h with rfl | rfl
    exacts [twin_card.1 ▸ (by decide : 3 ≤ 128), twin_card.2 ▸ (by decide : 3 ≤ 128)]
  · exact .inl (eq_empty_of_forall_notMem fun j hj => by have := twin_mem hj; have : j.val < 256 := j.2; omega)
theorem met : Met := by
  have some {ρ} (h : #(twin.members ρ) = 128) : (twin.members ρ).Nonempty := card_pos.1 (h ▸ by norm_num)
  refine ⟨twin, ⟨fun _ => List.replicate 96 0, .ofNat 256⟩, plainKem, twin_card.1, twin_card.2, by decide, by decide,
    fun _ m => (show (List.ofFn m ++ List.replicate 1536 0).length = _ by rw [List.length_append, List.length_ofFn, List.length_replicate]),
    fun y => (show (List.ofFn y ++ List.replicate 1504 0).length = _ by rw [List.length_append, List.length_ofFn, List.length_replicate]), ?_,
    ⟨fun _ => List.length_replicate, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_⟩,
    ⟨⟨twin_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, twin]⟩, by norm_num [own, twin]⟩,
    ⟨fun j _ => .ofNat 256 j, fun i j e => ?_⟩, Subset.rfl, some twin_card.1, twin_card.1 ▸ (by decide : 3 ≤ 128), one_ne_zero, rfl, some twin_card.2⟩
  · have right (m : MoulinMajority.Coins) : (fun n : Fin 32 => (List.ofFn m ++ List.replicate 1536 0).getD n 0) = m := funext fun n => by
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact n.2), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
    have none : {y : Dig × MoulinMajority.Coins | plainKem.dec (plainKem.gen y.1).2 (plainKem.enc (plainKem.gen y.1).1 y.2).1 ≠ (plainKem.enc (plainKem.gen y.1).1 y.2).2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y u => u (right y.2)
    rw [Kem.fail, none]; simp
  · have := twin_mem hi; have := twin_mem hj; have : i.val < 256 := i.2; have : j.val < 256 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
  · have := congrArg Fin.val (congrFun (List.ofFn_injective (List.append_inj e (by rw [List.length_ofFn, List.length_ofFn])).1) 0)
    have a : i.val < 256 := i.2; have b : j.val < 256 := j.2
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
/-- The listed indices give back the set. -/
theorem listed_back (hG : G.Ok) {S : Finset (Party G)} {ρ} (h : S ⊆ G.members ρ) {l : Bytes}
    (e : ∀ n : Fin 256, n ≠ 0 → (n ∈ l ↔ ∃ j ∈ S, Fin.ofNat 256 (G.point j) = n)) :
    ((G.members ρ).filter fun i => l.contains (.ofNat 256 (G.point i))) = S := by
  ext i
  have small (j : Party G) : (Fin.ofNat 256 (G.point j)).val = G.point j := Nat.mod_eq_of_lt (by have := (hG.1 j).2; omega)
  have nz : Fin.ofNat 256 (G.point i) ≠ 0 := fun c => by have := congrArg Fin.val c; rw [small] at this; have := (hG.1 i).1; simp at *; omega
  rw [mem_filter, List.contains_iff_mem, e _ nz]
  refine ⟨fun ⟨m, j, hj, q⟩ => ?_, fun m => ⟨h m, i, m, rfl⟩⟩
  rw [← (hG.2 ρ).1.injOn (h hj) m (by rw [← small, q, small])]; exact hj
theorem counted_tail (S : Finset (Party G)) (n : Fin 256) : n ∈ (counted ((S.sort (· ≤ ·)).map G.point)).tail ↔ ∃ j ∈ S, Fin.ofNat 256 (G.point j) = n := by
  simp [counted, le, eq_comm]
theorem reads : Reads := by
  intro G t cx name keyed hG ok hn
  have val {n : ℕ} (h : n < 256) : (Fin.ofNat 256 n).val = n := Nat.mod_eq_of_lt h
  cases t with
  | keygen ρ =>
    have S := listed_back hG (Subset.refl (G.members ρ)) fun n _ => counted_tail (G.members ρ) n
    simp only [written, shape, Task.committee, target, S, bare]; simp
  | batch S key K =>
    obtain ⟨K, k, w⟩ := K
    have e := listed_back hG (S := S) (ρ := key.committee) ok.1 fun n _ => counted_tail S n
    have c : #S ≤ 128 := (card_le_card ok.1).trans (few_members hG _)
    obtain ⟨-, -, -, -, hK, -, u⟩ := ok
    by_cases z : k = 0
    · obtain rfl : w = 0 := by omega
      subst z
      simp only [written, shape, Task.committee, target, if_true, List.cons_append, List.nil_append, e, bare]; simp; omega
    · have a : k < 256 := by omega
      have b : w < 256 := by omega
      simp only [written, shape, Task.committee, target, if_neg z, List.cons_append, List.nil_append, e, bare]; simp; omega
  | reshare S key ρ =>
    have e := listed_back hG (S := S) (ρ := key.committee) ok.1 (l := (S.sort (· ≤ ·)).flatMap fun j => [.ofNat 256 (G.point j), 0]) fun n h => by simp [h, eq_comm]
    have two (l : List (Party G)) : (l.map G.point).flatMap (le 2) = l.flatMap fun j => [.ofNat 256 (G.point j), 0] := by
      rw [List.flatMap_map]
      refine List.flatMap_congr fun j _ => ?_
      have : G.point j / 256 = 0 := Nat.div_eq_of_lt (by have := (hG.1 j).2; omega)
      simp [le, this, List.range_succ]
    simp only [written, shape, Task.committee, target, List.tail_cons, bare]
    erw [e]
    rw [two]; simp [le, hn]
theorem opens : Opens := by
  intro G pk cx o S key ρ name keyed i l p period seed hG t parts ok inj len apart hn hk
  have sh : shape parts key.committee ρ = some (bare t, name) := reads G t cx name keyed hG ok hn
  have kl : keyed.length = 64 := by
    have : keyed ∈ (fixed o (keyHash (G := G) key)).support := by rw [hk]; exact (PMF.mem_support_pure_iff ..).2 rfl
    exact leaves_at (P := fun y : Bytes => y.length = 64) (p := keyHash key) (fun _ _ (y : Dig) => show (List.ofFn y).length = 64 from List.length_ofFn) _ this
  have c : #S ≤ 128 := (card_le_card ok.1).trans (few_members hG _)
  have wide : ((S.sort (· ≤ ·)).flatMap fun j => [Fin.ofNat 256 (G.point j), 0]).length = 2 * #S := by
    rw [List.length_flatMap]; simp [mul_comm]
  have each : ∀ y ∈ parts, y.length ≤ 300 := fun y m => by
    simp only [parts, t, written, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (rw [len]; norm_num) | (rw [List.length_cons, wide]; omega) | omega | decide +kernel
  have br : Brief parts := ⟨by show 9 < _; norm_num, fun y m => (each y m).trans_lt (by norm_num)⟩
  have br' : Brief [encode parts] := ⟨by simp, fun y m => by
    cases List.mem_singleton.1 m
    have all (l : List Bytes) (h : ∀ y ∈ l, y.length ≤ 300) : (encode l).length ≤ l.length * 700 := by
      induction l with
      | nil => simp [encode_form]
      | cons p l ih =>
        have a := ih fun q m => h q (.tail _ m); have b := h p (.head _)
        have c : lenBytes p.length ≤ p.length + 1 := by have := Nat.log2_le_self (8 * p.length); unfold lenBytes; omega
        rw [encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, le_length]; omega
    exact (all parts each).trans_lt (by show 9 * 700 < _; norm_num)⟩
  have back : decodeParts (encode parts) = some parts := decode_encode _ (encode_short br.1.le br.2)
  have go (s joins) (h : joins = true ↔ i ∉ S) : fixed o (startOn pk i p parts s (some key) joins key.committee ρ) = .pure (.start p t s parts) := by
    unfold startOn
    rw [if_pos ⟨inj.injOn, fun _ => rfl, br, br'⟩, sh]
    refine (fixed_bind ..).trans ?_
    rw [hk, PMF.pure_bind]
    obtain ⟨j, hj⟩ := ok.2.1
    have c : G.committee j = key.committee := (mem_filter.1 (ok.1 hj)).2
    exact congrArg PMF.pure (if_pos ⟨rfl, h, fun e => ok.2.2.2.1 ((apart j (c ▸ e)).symm.trans c)⟩)
  refine ⟨fun m held => ?_, fun m => ?_⟩
  · obtain ⟨j, hj⟩ := ok.2.2.2.2.2
    obtain ⟨b, hb⟩ := min_of_mem (s := univ.filter fun j => cx (G.committee j) = cx ρ) (a := j) (mem_filter.2 ⟨mem_univ _, congrArg cx (mem_filter.1 hj).2⟩)
    have e : G.committee b = ρ := apart b (mem_filter.1 (mem_of_min hb)).2
    have := go (period + 2 ^ 64 * 3, seed) false (by simp [m])
    simp only [order, back, Option.getD_some, Option.none_or]
    erw [held]
    show fixed o (startOn pk i p parts _ (some key) false key.committee (Option.elim (univ.filter fun j => cx (G.committee j) = cx ρ).min _ G.committee)) = _
    rw [hb]; exact (congrArg (fun r => fixed o (startOn pk i p parts _ (some key) false key.committee r)) e).trans this
  · have e : G.committee i = ρ := (mem_filter.1 m).2
    have := go (period + 2 ^ 64 * 3 + 2 ^ 72, seed) true (iff_of_true rfl fun u => ok.2.2.2.1 (e.symm.trans (mem_filter.1 (ok.1 u)).2))
    simp only [order, back, Option.getD_some, Option.some_or]
    exact (congrArg (fun r => fixed o (startOn pk i p parts _ (some key) true key.committee r)) e).trans this
theorem needsHash : NeedsHash := by
  intro G T K pk cx top o a i spare hedge b nonces cts list own short ne
  have e : T.input pk (.hash (.part own)) = some (xofIn "private" [own]) := if_pos ⟨by simp, by simpa using short⟩
  show fixed o (T.oracle pk cx top (.inl (.inr (.hash (.part own)))) >>= _) = _
  rw [fixed_bind, show T.oracle pk cx top (.inl (.inr (.hash (.part own)))) = (T.input pk (.hash (.part own))).elim (.ask (.inr (.inr (.inl (.hash (.part own))))) .ret) fun f =>
    (fun y => cutSpot (G := G) (.hash (.part own)) (bytesOf f y)) <$> fn f from rfl, e]
  refine (PMF.pure_bind ..).trans ?_
  show fixed o (Prog.via _ (Prog.serve _ (Prog.via _ (if _ then _ else _)) _)) = _
  rw [if_pos (.inl fun u => ne (u.trans (funext fun k => dif_pos (k.2.trans (by norm_num)))))]
  rfl
theorem needsKeys : NeedsKeys := fun _ _ _ _ _ _ _ _ _ _ ⟨_, ha, _, hb, n, e⟩ => if_neg fun u => n (u.1 ha hb e)
end MoulinMajority.Sealed.OnBytes.Moves.Making
