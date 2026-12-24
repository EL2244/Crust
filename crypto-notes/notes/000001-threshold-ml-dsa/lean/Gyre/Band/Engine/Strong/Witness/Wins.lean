import Gyre.Band.Engine.Strong.Main
import Gyre.Band.Engine.Witness.Armed
import Gyre.Band.Witness.Irregular
/-! # The rule for winning can be met, and it is wider than the ordinary one -/
noncomputable section
namespace Gyre.Engine.BandStrong.Witness
open Common Gyre Gyre.Engine Gyre.Engine.Witness Classical Finset Polynomial Gyre.Band.Engine Gyre.Band.Engine.Witness
open Gyre.Circuit (Circ KeyDraw keyPrepare keyFinish Material nth nth_val)
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)
open scoped BigOperators

attribute [local irreducible] Band.Circuit.prepare keyPrepare keyFinish Band.Circuit.finish Band.Circuit.outcome in
/-- Some reachable state and valid pair meet the rule for winning the strong game. -/
theorem state_wins (hp : RoomyB p) (m : Bytes) : ∃ (ω : Coins p) (s : State p) (name : Name p) (σ : Sig),
    Reached band H E ω s ∧ Valid H (name.rho, E name.rho) name.t m σ ∧ (∃ i, (s.stored i name).isSome) ∧
    ¬ Given H E ω s name m σ := by
  obtain ⟨⟨Ψ, hΨ⟩, hF⟩ := Gyre.Circuit.Main.generates
  obtain ⟨o, k₀, hk₀, ho⟩ := key_fits
  let k : KeyDraw := (fun _ => 4, fun _ => 4, fun _ => 0)
  have hκ := hΨ (fun _ => Gyre.Engine.Witness.low) k
  rw [hk₀] at hκ
  obtain ⟨Φ, hΦ⟩ := Band.Circuit.Main.prepares (E k.2.2)
  obtain ⟨o', r₀, hr₀, h10, ho'⟩ := Band.Engine.Witness.tape_fits (E k.2.2)
  let mu := muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) m
  obtain ⟨x, σ, hx⟩ := Band.accepted H (E k.2.2) k.key r₀.d mu (by simp [k, KeyDraw.key, Common.size]) (by simp [k, KeyDraw.key, Common.size])
  rw [Band.Circuit.attempt_law, PMF.mem_support_map_iff] at hx
  obtain ⟨δ, -, hδ⟩ := hx
  have hτ := hΦ (fun _ => Gyre.Circuit.Witness.low) δ
  rw [hr₀] at hτ
  obtain ⟨c, hc⟩ := realize hp.room.ok.1 fun y => nth (Ψ (fun _ => Gyre.Engine.Witness.low, k)).1 (y - 2944)
  obtain ⟨ω, hω⟩ := two_batches hp.room c c ∅
  obtain ⟨s₀, name, l₀, n₀, d₀, e₀, e₁, kd⟩ := makes_key' (H := H) (E := E) (ω := ω) hp.room ho (k := k.material) (by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hκ
    rw [hc ω _ _ (fun i hi => (hω i hi).1) _ (lt_of_lt_of_le (by have := i.2; omega) (hp.room.key _)), Nat.add_sub_cancel_left, nth_val])
  rw [hF] at e₀
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₀
  have hf := Band.Circuit.finish_run H (E k.2.2) k.key r₀.d mu δ
  rw [hδ] at hf
  have B := (reaches p band good H E ω hp.room.ok).2 s₀ l₀
  have hq := hp.room.ok.2.1.trans hp.room.quorum
  obtain ⟨j₀, hj₀⟩ : (honest p).Nonempty := card_pos.1 (by omega)
  have ex : ∀ j ∈ honest p, ∃ n : ℕ, (s₀.procs[n]?).map (fun x => (x.party, x.task)) = some (j, .keygen) := by
    intro j hj
    have st := ((kd 0 1) _ _ _ rfl).2 j hj
    unfold State.stored at st
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 st
    have m1 := List.mem_of_find?_eq_some hy
    have m2 := List.find?_some hy
    simp only [decide_eq_true_eq] at m2
    obtain ⟨a, b, c⟩ := y
    obtain ⟨rfl, rfl⟩ := m2
    obtain ⟨-, x, hx, -⟩ := B.stored _ _ _ m1
    obtain ⟨n, -, h2, h3, h4, -⟩ := member_spec hx
    exact ⟨n, by rw [h2, Option.map_some, h3, h4]⟩
  choose! f hf' using ex
  have inj : Set.InjOn f (honest p) := fun a ha b hb e => by
    have := (hf' a ha).symm.trans (e ▸ hf' b hb)
    exact (Prod.mk.inj (Option.some.inj this)).1
  have sub : (honest p).image f ⊆ range s₀.procs.length := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hn
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 (hf' j hj)
    exact mem_range.2 (List.getElem?_eq_some_iff.1 hy).1
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj, card_range, n₀])
  refine ⟨ω, s₀, name, σ, l₀, ?_, ⟨j₀, by rw [((kd 0 1) _ _ _ rfl).2 j₀ hj₀]; rfl⟩, ?_⟩
  · have := Band.Circuit.Main.signs H E _ (Φ (fun _ => Gyre.Circuit.Witness.low, δ)).1 _ (δ.ready (E k.2.2) r₀.d) m σ (congrArg Prod.snd hκ)
    rw [hF] at this
    rw [e₂, e₃]
    exact this (congrArg Prod.snd hτ) (congrArg Prod.snd hf)
  · rintro ⟨w, B', M, j, V, v, note, kk, o₁, o₂, o₃, i, -, -, ⟨n, hn⟩, -⟩
    obtain ⟨-, -, a, u, ha⟩ := B.first.2 _ _ _ hn
    obtain ⟨y, hy, -⟩ := B.said _ _ _ ha
    obtain ⟨n', -, h2, -, h4, -⟩ := member_spec hy
    have : n' ∈ (honest p).image f := eq ▸ mem_range.2 (List.getElem?_eq_some_iff.1 h2).1
    obtain ⟨b, hb, rfl⟩ := mem_image.1 this
    have := hf' b hb
    rw [h2, Option.map_some, h4] at this
    cases (Prod.mk.inj (Option.some.inj this)).2
/-- On every reachable state a pair that counts as given has an approved message. So a win in the ordinary game is a win in
the strong game. -/
theorem given_excused {H E} (hp : p.Ok) {ω : Coins p} {s : State p} {name m σ} (r : Reached band H E ω s)
    (g : Given H E ω s name m σ) : s.Excused name m := by
  have B := (reaches p band good H E ω hp).2 s r
  obtain ⟨w, b, M, j, V, v, note, k, o₁, o₂, o₃, i, hc, ha, ⟨n, hn⟩, hm, -⟩ := g
  have K := skel_of_natural (p := p) (H := H) (E := E) natural good
  have sk : (skeleton band H E (.sign name w b, M) V).1.front.2.2 = note := by
    rw [K ω s _ j V]; simp only [Plan.front_map]; rw [hc]; rfl
  have hi : i < note.length := List.mem_range.1 (List.mem_of_find?_eq_some ha)
  have ne : note ≠ [] := by rintro rfl; simp at hi
  have hl : (skeleton band H E (.sign name w b, M) V).2 = true := by
    by_contra h; exact ne (sk ▸ unlocked_note _ _ (by simpa using h))
  obtain ⟨L, ⟨U, rfl⟩, a⟩ := exists_lockedAt hl
  obtain ⟨n', h1, -⟩ := spending_spec good ω a
  have f := congrArg (·.2.2) (clearNode_front (H := H) (E := E) good ω (.sign name w b, M) (L ++ U))
  simp only [h1] at f
  rw [sk] at f
  obtain ⟨-, ⟨m', U₀, p1, p2, -⟩, -⟩ := (spendFacts p band good H _ _ _ w n' _ U).1 (f ▸ ne)
  have em : m = m' := by
    unfold spending at f
    have p3 := f.symm.trans p2
    have mem : note.getD i ([], []) ∈ note := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    generalize note.getD i ([], []) = y at mem hm
    rw [p3] at mem
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 mem
    exact hm.symm
  subst em
  obtain ⟨-, -, a', u, hs⟩ := B.first.2 _ _ _ hn
  obtain ⟨x, hx, hV, -⟩ := B.said _ _ _ hs
  have := B.echoed _ a' x (L ++ U₀ ++ [.message m]) hx (by
    refine List.IsPrefix.trans ?_ ((List.prefix_append _ _).trans hV)
    rw [List.append_assoc, List.append_assoc]; exact (List.prefix_append_right_inj _).2 (by simpa using p1))
  exact ⟨w, b, M, L ++ U₀, this.trans ((count_le fun a ha => mem_filter.2 ⟨mem_univ _, ha⟩).trans
    (Nat.add_le_add_right (card_filter_le _ _) _))⟩
/-- For the ExpandA that gives the zero matrix, the statistical term of one key generation is 1 from two attempts on. -/
theorem void_at_zero (N : ℕ) (h : 2 ≤ N) : let E : Rho → Mat := fun _ => 0
    (𝔼 rho, min 1 ((N : ℝ) * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) = 1 := by
  intro E
  have h1 := Band.irregular_zero
  have h2 := Common.Regularity.Main.meanFine.1 0
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast h
  simp only [E, Finset.expect_const univ_nonempty]
  exact min_eq_left (by nlinarith)
/-- At 17 of 25 with up to `2^21` rows, one key, `2^68` attempts, `L = 814`, `2^128` calls of `G` and `2^80` steps, the loss of `UniformExpand` is under `2^-130`. -/
theorem numbers (p : Setup) (h1 : p.N = 25) (h2 : p.T = 17) (h3 : p.f = 8) (h4 : p.rows ≤ 2 ^ 21) :
    ((2 : ℝ) ^ 68 / 2 ^ 199 + 2 ^ 68 / 2 ^ 299 + 2 ^ 68 * 814 / 2 ^ 25600 + 2 ^ 68 / 2 ^ 2000) +
      (2 ^ 128 + p.N * 2 ^ 80) * luck p ≤ 1 / 2 ^ 130 := by
  have w : (2 : ℝ) ^ 68 * 814 / 2 ^ 25600 ≤ 2 ^ 68 * 814 / 2 ^ 2000 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two (by decide))
  refine le_trans (add_le_add_left (add_le_add_left (add_le_add_right w _) _) _) ?_
  have : Nat.choose (min (17 + 8) 25) (8 + 2) = 3268760 := by decide +kernel
  have hq : (q : ℝ) = 8380417 := by norm_num [q]
  have r : (p.rows : ℝ) ≤ 2 ^ 21 := by exact_mod_cast h4
  have l : luck p ≤ ((3268760 : ℕ) * 2 ^ 21 + 16 ^ 6) / 8380417 ^ 16 := by
    unfold luck
    rw [h1, h2, h3, this, hq]
    gcongr
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left l (by positivity)) _) ?_
  rw [h1]
  set_option exponentiation.threshold 3000 in
  norm_num
end Gyre.Engine.BandStrong.Witness
