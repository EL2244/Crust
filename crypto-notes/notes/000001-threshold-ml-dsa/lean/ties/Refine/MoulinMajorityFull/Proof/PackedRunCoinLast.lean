import Refine.MoulinMajorityFull.Proof.PackedRunCoinPairs
import Refine.MoulinMajorityFull.Proof.PackedRunCoinStep
open Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Classical Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {K n w : ℕ} {b p : ℕ → ℕ → Fp} {lt : ℕ → Fp} {hot : ℕ → ℕ → Fp}

theorem tie_first (u : ℕ → Fp) : (maskedOpen true w [] u : Program Fp (ℕ → Fp)).first = (List.range w).map fun i => ⟨[], u i, some true⟩ := rfl
theorem nexts_ties (u : ℕ → ℕ → Fp) (g : ℕ → Fp × Fp) : ∀ n,
    (((List.range n).map fun k => (maskedOpen true w [] (u k) : Program Fp (ℕ → Fp))).flatMap Program.first).length = w * n ∧
    nexts ((List.range n).map fun k => maskedOpen true w [] (u k)) ((List.range (w * n)).map g) =
      (List.range n).map fun k => done (below w fun i => (g (w * k + i)).2)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨l, ih⟩ := nexts_ties u g n
    rw [List.range_succ (n := n), List.map_append, List.map_append, nexts_append, List.flatMap_append, List.length_append, l, Nat.mul_succ,
      List.range_add, List.map_append, List.take_left' (by simp), List.drop_left' (by simp), ih]
    refine ⟨by simp [tie_first], congrArg _ ?_⟩
    simp only [List.map_cons, List.map_nil, nexts, tie_first, List.length_map, List.length_range]
    rw [List.take_of_length_le (by simp)]
    refine congrArg (fun x => [done x]) (funext fun i => ?_)
    by_cases hi : i < w <;> simp [below, hi]
def coinsOf (K : ℕ) (g : ℕ → Fp × Fp) (i : ℕ) : Option (ℕ → Fp) :=
  if i < K then ([2 * i, 2 * i + 1].find? fun k => (g k).1 = 1).map fun k => below 121 fun j => (g (2 * K + (121 * k + j))).2 else none
theorem last_facts : (coinsLast K b p lt hot).Flies ∧ (coinsLast K b p lt hot).first.map (fun c => (c.pairs, c.v)) =
      ((List.range (2 * K)).map fun k => ([], lt (15 * (k / 2) + 13 + k % 2))) ++
        rowsOf (2 * K) (fun k => (List.range 121).map fun j => ([], coinTie b p lt hot k j)) ∧
    ∀ g : ℕ → Fp × Fp, (coinsLast K b p lt hot).next ((List.range (244 * K)).map g) =
      if ∀ k < 2 * K, (g k).1 = 0 ∨ (g k).1 = 1 then done (coinsOf K g) else fail := by
  have lv : ∀ q ∈ (List.range (2 * K)).map fun k => (maskedOpen true 121 [] (coinTie b p lt hot k) : Program Fp (ℕ → Fp)), q.Live := fun q hq => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hq; trivial
  obtain ⟨l1, l2, -, l4⟩ := live_beside lv
  set A : Program Fp (ℕ → ℕ → Fp) := all (2 * K) fun k => maskedOpen true 121 [] (coinTie b p lt hot k) with hA
  set Gd : Program Fp (ℕ → Fp) := revealBits (2 * K) fun k => lt (15 * (k / 2) + 13 + k % 2) with hG
  have a1 : A.Live := (live_map ..).2 l1
  have a2 : A.first = _ := (first_map ..).trans l2
  have g2 : Gd.first = (List.range (2 * K)).map fun k => ⟨[], lt (15 * (k / 2) + 13 + k % 2), none⟩ := rfl
  obtain ⟨f1, f2, f3⟩ := (flies_par (p := Gd) trivial a1 (.inl trivial)).bind fun z =>
    (pure fun i => if i < K then ([2 * i, 2 * i + 1].find? (z.1 · = 1)).map z.2 else none : Program Fp (ℕ → Option (ℕ → Fp)))
  refine ⟨f1, ?_, fun g => ?_⟩
  · refine (congrArg _ (f2.trans (first_par trivial a1))).trans ?_
    rw [a2, g2, List.map_append, List.map_map, List.flatMap_map, List.map_flatMap]
    refine congrArg₂ _ rfl (List.flatMap_congr fun k _ => ?_)
    rw [tie_first, List.map_map]; rfl
  obtain ⟨n1, n2⟩ := nexts_ties (w := 121) (coinTie b p lt hot) (fun j => g (2 * K + j)) (2 * K)
  refine (f3 _).trans ?_
  have len : Gd.first.length = 2 * K := by simp [g2]
  rw [next_par (p := Gd) trivial a1 (by rw [len, a2, n1]; simp; omega), len, show 244 * K = 2 * K + 121 * (2 * K) by omega, List.range_add, List.map_append,
    List.take_left' (by simp), List.drop_left' (by simp), List.map_map, hA, all_eq, next_map, l4 _ (by rw [n1]; simp)]
  rw [show nexts _ (List.map (g ∘ fun x => 2 * K + x) _) = _ from n2]
  have e := all_done (n := 2 * K) fun k => below 121 fun i => (g (2 * K + (121 * k + i))).2
  rw [all_eq] at e
  rw [e, par_done]
  have y (k) (hk : k < 2 * K) : (((List.range (2 * K)).map g).getD k 0).1 = (g k).1 := by simp [hk]
  rw [show Gd.next ((List.range (2 * K)).map g) = ((MoulinMajority.need (∀ i < 2 * K, (((List.range (2 * K)).map g).getD i 0).1 = 0 ∨
    (((List.range (2 * K)).map g).getD i 0).1 = 1) : Program Fp Unit) >>= fun _ => pure fun i => (((List.range (2 * K)).map g).getD i 0).1) from rfl]
  unfold MoulinMajority.need
  by_cases c : ∀ k < 2 * K, (g k).1 = 0 ∨ (g k).1 = 1
  · rw [if_pos c, if_pos fun i hi => by rw [y i hi]; exact c i hi]
    refine congrArg done (funext fun i => ?_)
    unfold coinsOf
    split
    · next hi =>
      simp only [List.find?_cons, List.find?_nil, y _ (show 2 * i < 2 * K by omega), y _ (show 2 * i + 1 < 2 * K by omega)]
      by_cases c0 : (g (2 * i)).1 = 1 <;> by_cases c1 : (g (2 * i + 1)).1 = 1 <;>
        simp [c0, c1, show 2 * i < 2 * K by omega, show 2 * i + 1 < 2 * K by omega]
    · rfl
  · rw [if_neg c, if_neg fun h => c fun i hi => y i hi ▸ h i hi]; rfl
theorem left_last (L : ℕ → List (List (Fp × Fp))) (s : ℕ → ℕ → ℕ → Fp) : ∃ hot, coinsLeft K 11 b p L s =
    coinsLast K b p (resultOf (rowsOf K L)) hot ∧ ∀ k < 2 * K, hot k = hotEnd (s (k / 2) (k % 2)) := by
  refine ⟨fun k => (rowsOf K fun i => [hotEnd (s i 0), hotEnd (s i 1)]).getD k 0, ?_, fun k hk => ?_⟩
  · have e : (rowsOf K fun i => [(done (hotEnd (s i 0)) : Program Fp (ℕ → Fp)), done (hotEnd (s i 1))]) =
        (rowsOf K fun i => [hotEnd (s i 0), hotEnd (s i 1)]).map done := (rows_map _ _).symm ▸ rfl
    rw [coinsLeft, if_neg (by omega), if_neg (by omega), coinsOn, e, side_done, tests_done]; rfl
  · have := getD_parts (K := K) (n := 2) (i := k / 2) (u := k % 2) (f := fun i => [hotEnd (s i 0), hotEnd (s i 1)]) (fun _ _ => rfl)
      (by omega) (by omega) 0
    rw [Nat.div_add_mod] at this
    rw [rowsOf]; beta_reduce; rw [this]
    rcases Nat.mod_two_eq_zero_or_one k with c | c <;> rw [c] <;> rfl

variable {G : Setup} {t : MoulinMajority.Task G} {V : Dealt}
theorem shows_last (ht : Ok t) (h : Follows t V 11 (coinsLast K b p lt hot)) (r : Broadcast G) :
    (showsAt t r 11).map (Packed.evalP V) = (coinsLast K b p lt hot).first.map fun c => (c.pairs, c.v) := by
  obtain ⟨k, k', -, e, -⟩ := h.first ht (by omega) le_rfl
  rw [e, showsAt, if_neg (by omega), if_neg (by omega), Program.first, List.map_map, List.map_map]; rfl
theorem ends_last (ht : Ok t) (h : Follows t V 11 (coinsLast (attemptGroups t) b p lt hot)) (γ : ℕ → Broadcast G) (s : ℕ) :
    (ends t γ s).map (coinMap' (readAt V)) =
      if ∀ k < 2 * attemptGroups t, (got t γ s k).1 = 0 ∨ (got t γ s k).1 = 1 then
        some (coinsOf (attemptGroups t) fun j => ((got t γ s j).1, MoulinMajority.read V (got t γ s j).2)) else none := by
  obtain ⟨k, k', hk, e, hm⟩ := h.first ht (by omega) le_rfl
  have len : (claimsAt t 11).length = 244 * attemptGroups t := by
    rw [claims_len ht.facts coins_prof (by simp)]; simp; omega
  have a := hm V (agrees_refl t 11 V) ((List.range (claimsAt t 11).length).map (got t γ s))
  have nx := (last_facts (K := attemptGroups t) (b := b) (p := p) (lt := lt) (hot := hot)).2.2 fun j => ((got t γ s j).1, MoulinMajority.read V (got t γ s j).2)
  rw [e] at nx
  rw [List.map_map, len] at a
  rw [show k' (List.map ((fun z : Fp × Affine => (z.1, readAt V z.2)) ∘ got t γ s) (List.range (244 * attemptGroups t))) = _ from nx] at a
  rw [ends, show prog t 7 = _ from hk]
  dsimp only
  rw [len]
  rcases Maps'.cases _ a with ⟨x, y, e1, e2, rfl⟩ | ⟨e1, e2⟩ | ⟨c, u, u', e1, e2, -⟩ <;> rw [e1] <;> split at e2 <;>
    first | cases e2 | skip
  · next c => rw [if_pos c]; injection e2 with e2; rw [e2]; rfl
  · next c => rw [if_neg c]; rfl
end Refine.MoulinMajorityFull.PackedRun
