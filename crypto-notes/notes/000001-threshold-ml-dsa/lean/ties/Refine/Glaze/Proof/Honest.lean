import Refine.Glaze.Proof.Honest.Rounds
import Refine.Glaze.Proof.Top
/-! # An honest run completes -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)
namespace Honest
variable {O : Outside} {Γ : Setting} {ρ : Ranges} {S : Session}

theorem not_excused {n i P} (h : S.Replied n) (hi : i ∈ S.set) (a : S.Excused O Γ n i ∨ P) : P :=
  a.resolve_left fun e => by obtain ⟨x, r⟩ := h i hi; rw [e.1] at r; cases r

/-- What the rounds of the pool did, as far as they were played. -/
theorem pool_rounds (D : S.Prepared O Γ ρ) (h0 : S.Played O Γ 0) (r0 : S.Replied 0) : ∃ p0, (∀ i ∈ S.set, Fresh O Γ ρ S i (p0 i)) ∧
    (S.Played O Γ 1 → S.Replied 1 ∧ (S.Played O Γ 2 → S.Replied 2 ∧ (S.Played O Γ 3 → S.Replied 3 ∧ (S.Played O Γ 4 → S.Replied 4 ∧
      (∀ i ∈ S.set, (pad O Γ S p0 i).isSome) ∧ (S.Played O Γ 5 → S.Replied 5 ∧ (S.Played O Γ 6 → ∀ i ∈ S.set,
        if (S.set.map (share O Γ S p0)).sum = 0 then S.result 6 i = .ok [] ∧ (S.state 7 i).pool = some (ready O Γ S p0 i)
        else S.result 6 i = .error .nobody)))))) := by
  have hk i (hi : i ∈ S.set) := (D.keys i hi).1
  haveI : Nonempty Pool := ⟨⟨[], [], 0, 0, [], [], [], [], [], [], [], [], [], [], [], [], [], .ready, none, []⟩⟩
  choose! p0 F0 a0 using fun i (hi : i ∈ S.set) => not_excused r0 hi (round0 D h0 hi)
  refine ⟨p0, F0, fun h => ?_⟩
  have a1 := round1 F0 a0 h
  refine ⟨a1.replied, fun h => ?_⟩
  have a2 := round2 F0 hk a1 h
  refine ⟨a2.replied, fun h => ?_⟩
  have a3 := round3 F0 a2 h
  refine ⟨a3.replied, fun h => ?_⟩
  obtain ⟨a4, hp⟩ := round4 F0 hk a3 h
  refine ⟨a4.replied, hp, fun h => ?_⟩
  have a5 := round5 F0 a4 h
  exact ⟨a5.replied, fun h i hi => round6 F0 a5 h hi⟩

/-- What the rounds up to Reveal did. -/
theorem to_reveal (D : S.Dealt O Γ ρ) {n} (h : ∀ m ≤ n, S.Played O Γ m) (r0 : S.Replied 0) :
    (∀ m ≤ n, m ≤ 8 → S.Replied m) ∧ (8 ≤ n → ∃ p0 drawn, (∀ i ∈ S.set, Fresh O Γ ρ S i (p0 i)) ∧
      (∀ i ∈ S.set, (S.state 8 i).pool = some (holds O Γ S p0 (.committed (drawn i) (padSeed O S i) (cm O S i)) i)) ∧
      Did S 8 (padSeed O S) (fun i => holds O Γ S p0 (.bound (drawn i) (bound O Γ S p0)) i) ∧
      openSums O.H Γ S.id S.set S.b (S.sums Γ) (S.set.map (padSeed O S)) = some (cells Γ S drawn)) := by
  obtain ⟨p0, F0, a⟩ := pool_rounds D.toPrepared (h 0 (by omega)) r0
  have a6 (hn : 6 ≤ n) : Did S 6 (fun _ => []) (ready O Γ S p0) := fun i hi => by
    obtain ⟨-, hp, a⟩ := (((a (h 1 (by omega))).2 (h 2 (by omega))).2 (h 3 (by omega))).2 (h 4 (by omega))
    simpa only [sum_zero F0 D hp, if_true] using (a (h 5 (by omega))).2 (h 6 hn) i hi
  have a7 (hn : 7 ≤ n) : ∃ drawn : ℕ → List (Latent × Nonce), (∀ i ∈ S.set, ∀ k < Γ.perBlock, (drawn i)[k]!.2.cells.length = Γ.cells) ∧
      Did S 7 (fun i => cm O S i ++ cellsOut O Γ S (drawn i) i)
        fun i => holds O Γ S p0 (.committed (drawn i) (padSeed O S i) (cm O S i)) i := by
    choose! drawn c a using fun i (hi : i ∈ S.set) => round7 D F0 (fun i hi => (a6 (by omega) i hi).2) (h 7 hn) (i := i) hi
    exact ⟨drawn, c, a⟩
  refine ⟨fun m hm h8 => ?_, fun hn => ?_⟩
  · interval_cases m
    · exact r0
    · exact (a (h 1 hm)).1
    · exact ((a (h 1 (by omega))).2 (h 2 hm)).1
    · exact (((a (h 1 (by omega))).2 (h 2 (by omega))).2 (h 3 hm)).1
    · exact ((((a (h 1 (by omega))).2 (h 2 (by omega))).2 (h 3 (by omega))).2 (h 4 hm)).1
    · exact (((((a (h 1 (by omega))).2 (h 2 (by omega))).2 (h 3 (by omega))).2 (h 4 (by omega))).2.2 (h 5 hm)).1
    · exact (a6 hm).replied
    · exact let ⟨_, _, a⟩ := a7 hm; a.replied
    · exact let ⟨_, c, a⟩ := a7 (by omega); (round8 D F0 a c (h 8 hm)).replied
  · obtain ⟨drawn, c, a⟩ := a7 (by omega)
    exact ⟨p0, drawn, F0, fun i hi => (a i hi).2, round8 D F0 a c (h 8 hn), (sums_of a c).2.2⟩

variable (D : S.Dealt O Γ ρ) {p0 : ℕ → Pool} (F0 : ∀ i ∈ S.set, Fresh O Γ ρ S i (p0 i)) {drawn : ℕ → List (Latent × Nonce)}
  (a8 : Did S 8 (padSeed O S) fun i => holds O Γ S p0 (.bound (drawn i) (bound O Γ S p0)) i)
  (ho : openSums O.H Γ S.id S.set S.b (S.sums Γ) (S.set.map (padSeed O S)) = some (cells Γ S drawn))
include D F0 a8 ho
theorem to_prove (h9 : S.Played O Γ 9) (r9 : S.Replied 9) (h10 : S.Played O Γ 10) {pick} (hp : S.Names O Γ pick) :
    ∃ scores : ℕ → List F, ∀ i ∈ S.set, S.Excused O Γ 10 i ∨ ∃ x : List F × Bytes, Sent O Γ S p0 drawn scores i x.1 x.2 ∧
      S.result 10 i = .ok (reply Γ (p0 i) S.b S.k (Pool.head O Γ (bound O Γ S p0).content pick) (scores i)[S.k]! (link O Γ S p0 i) x.1 x.2) ∧
      (S.state 11 i).pool = some (proved O Γ S p0 drawn scores i) := by
  choose! scores l a using fun i (hi : i ∈ S.set) => not_excused r9 hi (round9 D F0 a8 ho h9 hi)
  exact ⟨scores, fun i hi => round10 D F0 a l (pick_of D a8 ho hp) ((sent_eq D a l).2 ▸ hp.2) h10 hi⟩
theorem to_answer (h9 : S.Played O Γ 9) (r9 : S.Replied 9) (h10 : S.Played O Γ 10) (r10 : S.Replied 10) (h11 : S.Played O Γ 11)
    {pick} (hp : S.Names O Γ pick) : ∃ scores : ℕ → List F, ∀ i ∈ S.set, S.result 11 i =
      .ok ((proved O Γ S p0 drawn scores i).respond O Γ (S.key i) (bound O Γ S p0).content (S.b * Γ.perBlock + S.k) pick.c
        (drawn i)[S.k]!.2.y) := by
  obtain ⟨scores, a⟩ := to_prove D F0 a8 ho h9 r9 h10 hp
  choose! x s a using fun i (hi : i ∈ S.set) => not_excused r10 hi (a i hi)
  exact ⟨scores, fun i hi => round11 D F0 pick a s (pick_of D a8 ho hp) h11 hi⟩
omit F0 a8 ho

theorem goesOn : S.GoesOn O Γ (S.Played O Γ) := by
  intro n hn h r hp i hi
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact (round0 D.toPrepared (h 0 le_rfl) hi).symm.imp_left fun ⟨_, _, a, _⟩ => ⟨_, a⟩
  obtain ⟨a, b⟩ := to_reveal D h (r 0 h0)
  by_cases h8 : n ≤ 8
  · exact .inl (a n le_rfl h8 i hi)
  obtain ⟨p0, drawn, F0, -, a8, ho⟩ := b (by omega)
  obtain rfl | rfl | rfl : n = 9 ∨ n = 10 ∨ n = 11 := by omega
  · exact (round9 D F0 a8 ho (h 9 le_rfl) hi).symm.imp_left fun ⟨_, _, a, _⟩ => ⟨_, a⟩
  · obtain ⟨pick, hp⟩ := hp le_rfl
    obtain ⟨_, a⟩ := to_prove D F0 a8 ho (h 9 (by omega)) (r 9 (by omega)) (h 10 le_rfl) hp
    exact (a i hi).symm.imp_left fun ⟨_, _, a, _⟩ => ⟨_, a⟩
  · obtain ⟨pick, hp⟩ := hp (by omega)
    obtain ⟨_, a⟩ := to_answer D F0 a8 ho (h 9 (by omega)) (r 9 (by omega)) (h 10 (by omega)) (r 10 (by omega)) (h 11 le_rfl) hp
    exact .inl ⟨_, a i hi⟩

theorem adds : S.Adds O Γ (S.Played O Γ) := by
  intro h
  have hn : S.set.Nodup := D.set.2.2.1.imp ne_of_lt
  obtain ⟨p0, drawn, F0, a7, a8, ho⟩ := (to_reveal D (n := 11) (fun m hm => (h m hm).1) (h 0 (by omega)).2).2 (by omega)
  refine ⟨drawn, fun i hi => ⟨_, a7 i hi, _, _, holds_at D F0 _ hi⟩, by rw [Session.opened, a8.all]; exact ho,
    fun pick hp P A pk centre hl => ?_⟩
  obtain ⟨scores, a⟩ := to_answer D F0 a8 ho (h 9 (by omega)).1 (h 9 (by omega)).2 (h 10 (by omega)).1 (h 10 (by omega)).2
    (h 11 le_rfl).1 hp
  let Q : Pool := { p0 0 with set := S.set }
  let z (i x : ℕ) : Fq := Pool.bare (S.key i) pick.c (drawn i)[S.k]!.2.y x +
    Q.masks O (S.key i) (bound O Γ S p0).content (S.b * Γ.perBlock + S.k) x
  let v (i : ℕ) := (List.range (Γ.l * 256)).map fun x => (z i x).val
  have lt i : ∀ x ∈ v i, x < q := fun x hx => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    exact ZMod.val_lt _
  have e : S.all 11 = S.set.map fun i => pack 23 (v i) := List.map_congr_left fun i hi => by
    have : (proved O Γ S p0 drawn scores i).set = S.set := (F0 i hi).set
    simp only [Session.out, a i hi, Except.toOption, Option.getD_some, Pool.respond, Pool.masks, this]
    rfl
  unfold combine
  rw [e, mapM_some _ _ v fun i _ => by
    rw [hl, show Γ.l * 256 = (v i).length by simp [v], unpack_pack _ _ fun x hx => (lt i x hx).trans (by decide)]]
  simp only [Option.bind_eq_bind, Option.bind_some, guard]
  rw [if_pos (fun r hr => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr; exact lt i)]
  · simp only [Option.pure_def, Option.bind_some]
    refine congrArg (Mldsa.assembleOn P A _ pk _ · _) (congrArg Vector.ofFn (funext fun j => congrArg Vector.ofFn (funext fun x => ?_)))
    have hx : j.val * 256 + x.val < Γ.l * 256 := by have := j.isLt; have := x.isLt; nlinarith
    have c := cancels O Q S.key (bound O Γ S p0).content (S.b * Γ.perBlock + S.k) (j.val * 256 + x.val) hn
      (fun i hi => (D.keys i hi).1) D.pairs
    push_cast
    rw [List.map_map, List.map_map, List.map_map, show (((Int.cast ∘ Nat.cast) ∘ (·[j.val * 256 + x.val]!)) ∘ v) = fun i => z i (j.val * 256 + x.val) from
      funext fun i => by simp [v, getElem!_pos, hx], List.sum_map_add, ← List.sum_toFinset (fun i => Q.masks O (S.key i) _ _ _) hn, c,
      add_zero]
end Honest

theorem completes : Completes := fun _ _ _ _ D => ⟨Honest.goesOn D, Honest.adds D⟩
theorem codeCompletes : CodeCompletes := by
  intro _ g O ρ S K s a Γ D h e
  suffices z : ∀ n, (∀ m ≤ n, S.Runs g s a m) → ∀ m ≤ n, S.Played O Γ m from
    ⟨fun n hn r => Honest.goesOn D n hn (z n r), fun r => Honest.adds D fun m hm => ⟨z 11 (fun m hm => (r m hm).1) m hm, (r m hm).2⟩⟩
  intro n r
  have reach m (hm : m ≤ n + 1) i (hi : i ∈ S.set) : Reached g (K i) (s m i) := by
    induction m with
    | zero => exact (h i hi).2.2
    | succ m ih => exact .step (ih (by omega)) (r m (by omega) i hi).1 (r m (by omega) i hi).2.2
  intro m hm i hi
  rw [e, e, ← (h i hi).2.1, ← (r m hm i hi).2.1]
  exact (reach m (by omega) i hi).took (h i hi).1 (r m hm i hi).1 (r m hm i hi).2.2

end Refine.Glaze
