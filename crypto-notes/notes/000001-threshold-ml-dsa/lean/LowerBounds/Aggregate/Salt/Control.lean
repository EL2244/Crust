import LowerBounds.Aggregate.Salt.Chain
/-! # The bound is met up to the verifier's calls, and it fails without a salt

Node `u` draws a salt `ρ`. Its one challenge point is `(u, ρ)`, and it answers the challenge `y = G(u, ρ)` with a tag
`a(u, ρ, y)` from a table that its private signer shares with the verifier. The root object lists the salts and adds up the
tags. The verifier calls `G` at each point and checks the sum.

The forger of node `u` is shown one pair `(y₀, a(u, ρ, y₀))` for each salt, with a random `y₀`. Its simulator draws a salt
and programs `G(u, ρ) = y₀`. This simulator is perfect, and the forger fails unless `G(u, ρ) = y₀` or two tags agree.

With salts of `lam` bits the root object has `lam` bits a node and one tag, where `Size` asks for `lam - log₂ n` bits a node, less one term for errors.
With no salt, all premises of `Size` hold but the one on the salt, and the root object is one tag, however many nodes there
are. -/
noncomputable section
namespace LowerBounds.Aggregate.Salt.Control
open Classical Function Finset LowerBounds.Oracle Witness

/-- Calls the oracle at each listed point, adds the tags of the answers to `s`, and compares the sum with `t`. -/
def sumAll {X Y Z : Type} [AddCommGroup Z] (a : X → Y → Z) (t : Z) : List X → Z → Alg X Y Bool
  | [], s => .ret (decide (s = t))
  | x :: l, s => .ask () x fun y => sumAll a t l (s + a x y)

theorem sumAll_spec {X Y Z : Type} [AddCommGroup Z] (a : X → Y → Z) (t : Z) (G : X → Y) : ∀ (l : List X) (s : Z),
    (sumAll a t l s).run G = decide (s + (l.map fun x => a x (G x)).sum = t) ∧ asked G (sumAll a t l s) = l
  | [], s => ⟨by simp only [sumAll, Tree.run, List.map_nil, List.sum_nil, add_zero], rfl⟩
  | x :: l, s => by
    obtain ⟨h1, h2⟩ := sumAll_spec a t G l (s + a x (G x))
    exact ⟨by simp only [sumAll, Tree.run, h1, List.map_cons, List.sum_cons, add_assoc], congrArg (x :: ·) h2⟩

variable (n : ℕ) (R Y Z : Type) [AddCommGroup Z] [Fintype R] [Fintype Y] [Fintype Z] [Nonempty R] [Nonempty Y]

/-- The tree whose tags are added up. Its coins are the table of tags and one spare challenge for each point. -/
def summed : Merge (Fin n × R) Y ((Fin n → R) × Z) n where
  Ω := (Fin n × R × Y → Z) × (Fin n × R → Y)
  V := (Fin n × R × Y → Z) × (Fin n × R → Y)
  R := R
  T := R
  Obj := Fin n × R × Z
  shown u ω := (fun p => if p.1 = u then ω.1 (u, p.2.1, ω.2 (u, p.2.1)) else ω.1 p, ω.2)
  obj u ω G r := (u, r u, ω.1 (u, r u, G (u, r u)))
  root ω G r := (r, ∑ w, ω.1 (w, r w, G (w, r w)))
  above u v G r o := (update r u o.2.1, o.2.2 + ∑ w ∈ univ.erase u, v.1 (w, r w, G (w, r w)))
  points o _ := {(o.1, o.2.1)}
  sim u v _ τ := ((u, τ, v.1 (u, τ, v.2 (u, τ))), [((u, τ), v.2 (u, τ))])
  ver ω t := sumAll (fun x y => ω.1 (x.1, x.2, y)) t.2 (List.ofFn fun u => (u, t.1 u)) 0
  root_eq u ω G r := by
    rw [update_eq_self, ← add_sum_erase _ _ (mem_univ u)]
    exact congrArg _ (congrArg _ (sum_congr rfl fun w hw => (if_neg (ne_of_mem_erase hw)).symm))
  order u v h ω G r ρ := by simp [update_of_ne h.ne]

theorem ver_iff (ω) (t : (Fin n → R) × Z) (G : Fin n × R → Y) :
    ((summed n R Y Z).ver ω t).run G = true ↔ ∑ u, ω.1 (u, t.1 u, G (u, t.1 u)) = t.2 := by
  rw [show (summed n R Y Z).ver ω t = sumAll (fun x y => ω.1 (x.1, x.2, y)) t.2 (List.ofFn fun u => (u, t.1 u)) 0 from rfl,
    (sumAll_spec _ _ G _ _).1, decide_eq_true_eq, zero_add, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The coins after the exchange of the true and the spare challenge at the simulator's point. -/
def swapIn (u : Fin n) (z : Cs n R Y Z) : Cs n R Y Z :=
  ((z.1.1, update z.1.2 (u, z.2.2.2) (z.2.1 (u, z.2.2.2))), update z.2.1 (u, z.2.2.2) (z.1.2 (u, z.2.2.2)),
    update z.2.2.1 u z.2.2.2, z.2.2.1 u)

theorem prog {X Y : Type} [DecidableEq X] (G : X → Y) (p : X) (c : Y) : programmed G [(p, c)] = update G p c := by
  convert Chain.prog1 G p c

omit [Fintype R] [Fintype Y] [Fintype Z] [Nonempty R] [Nonempty Y] in
theorem sum_other (a : Fin n × R × Y → Z) (G : Fin n × R → Y) (r : Fin n → R) (u : Fin n) (τ : R) :
    ∑ w, a (w, update r u τ w, G (w, update r u τ w)) = a (u, τ, G (u, τ)) + ∑ w ∈ univ.erase u, a (w, r w, G (w, r w)) := by
  rw [← add_sum_erase _ _ (mem_univ u), update_self]
  exact congrArg _ (sum_congr rfl fun w hw => by rw [update_of_ne (ne_of_mem_erase hw)])

theorem forged_eq (u : Fin n) (z : Cs n R Y Z) : (summed n R Y Z).forged u z = (update z.2.2.1 u z.2.2.2,
    z.1.1 (u, z.2.2.2, z.1.2 (u, z.2.2.2)) + ∑ w ∈ univ.erase u, z.1.1 (w, z.2.2.1 w, z.2.1 (w, z.2.2.1 w))) := by
  show (update z.2.2.1 u z.2.2.2, (if u = u then z.1.1 (u, z.2.2.2, z.1.2 (u, z.2.2.2)) else
    z.1.1 (u, z.2.2.2, z.1.2 (u, z.2.2.2))) + ∑ w ∈ univ.erase u, (if w = u then z.1.1 (u, z.2.2.1 w, z.1.2 (u, z.2.2.1 w))
      else z.1.1 (w, z.2.2.1 w, programmed z.2.1 [((u, z.2.2.2), z.1.2 (u, z.2.2.2))] (w, z.2.2.1 w)))) = _
  rw [if_pos rfl, prog]
  exact congrArg _ (congrArg _ (sum_congr rfl fun w hw => by
    rw [if_neg (ne_of_mem_erase hw), update_of_ne fun e => ne_of_mem_erase hw (congrArg Prod.fst e)]))

/-- **The simulator is perfect.** The table of tags, the oracle, the root object and the node's object have one joint
distribution in the simulated and in the honest world. -/
theorem perfect {_ : Fintype (summed n R Y Z).Coins} (u : Fin n)
    (E : (Fin n × R × Y → Z) → (Fin n × R → Y) → (Fin n → R) × Z → Fin n × R × Z → Prop) :
    (Pr fun z : (summed n R Y Z).Coins => E z.1.1 (programmed z.2.1 ((summed n R Y Z).simulated u z).2)
      ((summed n R Y Z).forged u z) ((summed n R Y Z).simulated u z).1) =
    Pr fun z : (summed n R Y Z).Coins =>
      E z.1.1 z.2.1 ((summed n R Y Z).root z.1 z.2.1 z.2.2.1) ((summed n R Y Z).obj u z.1 z.2.1 z.2.2.1) := by
  let Ψ : Cs n R Y Z → Cs n R Y Z := fun z =>
    ((z.1.1, update z.1.2 (u, z.2.2.1 u) (z.2.1 (u, z.2.2.1 u))), update z.2.1 (u, z.2.2.1 u) (z.1.2 (u, z.2.2.1 u)),
      update z.2.2.1 u z.2.2.2, z.2.2.1 u)
  refine Chain.bij (Φ := swapIn n R Y Z u) (Ψ := Ψ) (fun z => by simp [Ψ, swapIn]) _ _ fun z => ?_
  have e1 : programmed z.2.1 [((u, z.2.2.2), z.1.2 (u, z.2.2.2))] = (swapIn n R Y Z u z).2.1 := prog ..
  have e2 : (summed n R Y Z).forged u z = ((swapIn n R Y Z u z).2.2.1,
      ∑ w, z.1.1 (w, (swapIn n R Y Z u z).2.2.1 w, (swapIn n R Y Z u z).2.1 (w, (swapIn n R Y Z u z).2.2.1 w))) := by
    simp only [forged_eq, swapIn]
    rw [sum_other, update_self]
    exact congrArg _ (congrArg _ (sum_congr rfl fun w hw => by
      rw [update_of_ne fun e => ne_of_mem_erase hw (congrArg Prod.fst e)]))
  have e3 : ((summed n R Y Z).simulated u z).1 = (u, (swapIn n R Y Z u z).2.2.1 u,
      z.1.1 (u, (swapIn n R Y Z u z).2.2.1 u, (swapIn n R Y Z u z).2.1 (u, (swapIn n R Y Z u z).2.2.1 u))) := by
    simp only [swapIn, update_self]
    exact congrArg (fun c => (u, z.2.2.2, c)) (if_pos rfl)
  exact iff_of_eq (congr (congr (congrArg (E z.1.1) e1) e2) e3)

/-- **Witness.** All premises hold, with `n` calls and no error in completeness, simulation or salt. The root object takes
`|R|^n |Z|` values. -/
theorem tight : (summed n R Y Z).Premises n 0 (1 / Fintype.card Y + 1 / Fintype.card Z) 0 (1 / Fintype.card R) 0 ∧
    Fintype.card ((Fin n → R) × Z) = Fintype.card R ^ n * Fintype.card Z := by
  refine ⟨⟨fun ω a G => ?_, sure fun z => (ver_iff n R Y Z ..).2 rfl, fun u => ?_, fun u z p hp => ?_, fun u => ?_,
    nowhere fun z e => e fun u r x => salt_le n R u r x⟩, by simp⟩
  · exact (congrArg List.length (sumAll_spec _ _ G _ _).2).trans_le List.length_ofFn.le
  · refine le_trans (mono fun z hz => ?_) (forge_le n R Y Z u)
    have e := (ver_iff n R Y Z ..).1 hz
    rw [forged_eq n R Y Z u z] at e
    exact (add_right_cancel ((sum_other n R Y Z ..).symm.trans e)).symm
  · obtain rfl := List.mem_singleton.1 hp; exact mem_singleton_self _
  · rw [add_zero]
    exact (perfect n R Y Z u fun a G t o => (summed n R Y Z).Misses (a, fun _ => Classical.arbitrary Y) G t o).ge

/-- If nodes draw no coins, the salt fails on all coins and oracles. -/
theorem unsalted (hn : 0 < n) {s : ℝ} (hs : s < 1) (ω) (G) : ¬ (summed n Unit Y Z).Salted s ω G := fun h => by
  refine absurd (le_trans ?_ (h ⟨0, hn⟩ (fun _ => ()) (⟨0, hn⟩, ()))) (not_le.2 hs)
  exact (sub_zero (1 : ℝ)).ge.trans (sure fun _ => mem_singleton_self _)

/-- Tags and challenges of 128 bits, added bit by bit. -/
abbrev Tag := Fin 128 → ZMod 2

/-- **Control.** Take up to `2^64` nodes that draw no coins, and tags of 128 bits. The forger wins with chance at most
`2^-127` and the other premises hold with no error, but the premise on salts of 256 bits holds only with `β = 1`, since it
fails everywhere. The bound of `Size` for `k = 0` and `β = 0`, which asks for 192 bits or more a node, is false: the root
object has 128 bits in all. -/
theorem control (h0 : 0 < n) (hn : n ≤ 2 ^ 64) :
    (summed n Unit Tag Tag).Premises n 0 (1 / 2 ^ 127) 0 (1 / 2 ^ 256) 1 ∧
    (∀ ω G, ¬ (summed n Unit Tag Tag).Salted (1 / 2 ^ 256) ω G) ∧ Fintype.card ((Fin n → Unit) × Tag) = 2 ^ 128 ∧
    ¬ (1 - 0 - 0 - n * (1 / 2 ^ 127 + 0) / ((0 : ℕ) + 1) : ℝ) ≤
      Fintype.card ((Fin n → Unit) × Tag) * (n.choose 0 * (n * (1 / 2 ^ 256)) ^ (n - 0)) := by
  have c : Fintype.card Tag = 2 ^ 128 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have c' : (Fintype.card Tag : ℝ) = 2 ^ 128 := by rw [c]; norm_num
  obtain ⟨p, s⟩ := tight n Unit Tag Tag
  rw [c, Fintype.card_unit, one_pow, one_mul] at s
  rw [c', show (1 : ℝ) / 2 ^ 128 + 1 / 2 ^ 128 = 1 / 2 ^ 127 by norm_num] at p
  refine ⟨⟨p.calls, p.complete, p.unforged, p.own, p.simulates, one⟩, unsalted n Tag Tag h0 (by norm_num), s, ?_⟩
  have n1 : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have a : (n : ℝ) * (1 / 2 ^ 256) ≤ 1 / 2 ^ 192 :=
    (mul_le_mul_of_nonneg_right n1 (by positivity)).trans (by norm_num)
  have b : ((n : ℝ) * (1 / 2 ^ 256)) ^ n ≤ 1 / 2 ^ 192 :=
    (pow_le_of_le_one (by positivity) (a.trans (by norm_num)) h0.ne').trans a
  have d : (n : ℝ) * (1 / 2 ^ 127) ≤ 1 / 2 ^ 63 :=
    (mul_le_mul_of_nonneg_right n1 (by positivity)).trans (by norm_num)
  rw [s, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add, div_one, add_zero, not_le]
  have e := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ ((2 ^ 128 : ℕ) : ℝ) by positivity)
  refine e.trans_lt (lt_of_lt_of_le ?_ (sub_le_sub_left d _))
  norm_num
end LowerBounds.Aggregate.Salt.Control
