import MoulinCores.Proof.Quantum.Bound
import MoulinCores.Proof.Quantum.Hosts
import MoulinCores.Proof.Profiles

/-! # Many keys and quantum calls -/
noncomputable section
namespace MoulinCores.Gained
open Common Common.KeyOnly Function Classical Profiles
variable {G : ℕ} {p : Fin G → Profile} (C : (g : Fin G) → Finset (p g).Party) (N : Fin G → Counts) (g : Fin G)

/-- The other keys cost at most the price of one message, or of four calls of the hash. -/
theorem costs_other {c : Bytes ⊕ Call (p g) → ℕ} {j n : ℕ} (hj : ∀ x, c (.inl x) ≤ j) (h4 : 4 * j ≤ n) (hn : ∀ x, c (.inr x) ≤ n)
    (key : Fin G → Key) (x : (g : Fin G) × Call (p g)) (st : Books p) : Costs c (otherHost C N g key (.inr x) st) n := by
  obtain ⟨i, x⟩ := x
  rw [otherHost]
  split
  · exact Costs.map (Costs.call (hn _))
  · refine Costs.map (Costs.via (c := fun _ => j) (fun _ => Costs.call (hj _)) ?_)
    refine (Costs.serve (c := fun y => j * (Sum.isLeft y).toNat) ?_ (costs_step (C i) (N i) (j := j) (n := n) (fun _ => by simp) h4
      (fun _ => by simp) (fun _ _ _ _ => by simp) x _) _).map
    rintro (y | y) V
    · exact (Costs.call (by simp)).map
    · exact Costs.sample _ _
/-- The other keys, with their secrets in the state. -/
def others (x : Bytes ⊕ (g : Fin G) × Call (p g)) (u : (Fin G → Key) × Books p) :
    Adversary (p g) (Two (fun _ => Out) (fun x => x.2.Reply) x × (Fin G → Key) × Books p) :=
  (fun r => (r.1, u.1, r.2)) <$> otherHost C N g u.1 x u.2
theorem atKey_wrapped (A : Keyed p) : atKey C N g A =
    wrapped ((·, fun _ => ({}, {})) <$> sample (each G fun _ => ideal Stock.key)) (others C N g) (fun a _ => pure a.2) A := by
  rw [atKey_eq, wrapped, bind_map_left]
  refine congrArg _ (funext fun key => ?_)
  exact (map_eq_pure_bind ..).trans (Quantum.Lifting.carried (otherHost C N g) key A _ fun a _ => pure a.2)
variable {A : Keyed p} {m : ℕ} {v : Gains}
theorem others_forward : KeyOnly.Forwards (others C N g) Sum.isLeft Sum.isLeft := by
  rintro (x | c) s h
  · exact ⟨.inl x, id, rfl, rfl⟩
  · cases h
theorem atKey_bounds (sends : Sends Sum.isLeft (fun _ : Unit => A) m) (h : v.Bounds Sum.isLeft fun _ : Unit => A) :
    (v.under (fun k => k) (4 * m + 0)).Bounds Sum.isLeft fun _ : Unit => atKey C N g A := by
  rw [atKey_wrapped]
  have : Nonempty ((Fin G → Key) × Books p) := ⟨0, fun _ => ({}, {})⟩
  refine bounds_wrapped (e := 0) (last := fun (a : Fin G × Bytes × Sig) _ => pure a.2) (by exact fun _ => trivial) (others_forward C N g) sends ?_
    (fun _ _ => trivial) h
  rintro (x | x) B hx
  · exact absurd rfl hx
  · exact spends_of_costs (costs_other C N g (j := 1) (fun _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) _ x _).map
theorem atKey_sends (sends : Sends Sum.isLeft (fun _ : Unit => A) m) : Sends Sum.isLeft (fun _ : Unit => atKey C N g A) (1 * m + 0) := by
  rw [atKey_wrapped]
  refine sends_wrapped (e := 0) (last := fun (a : Fin G × Bytes × Sig) _ => pure a.2) (fun _ => trivial) (others_forward C N g) sends ?_
    fun _ _ => trivial
  rintro (x | x) B hx
  · exact absurd rfl hx
  · exact spends_of_costs (costs_other C N g (j := 0) (fun _ => le_rfl) (by omega) (fun _ => le_rfl) _ x _).map

end MoulinCores.Gained

namespace MoulinCores
open Common Common.KeyOnly Function Classical Profiles Gained

theorem quantumKeyed (h₀ : AnyGains) : QuantumKeyed := by
  intro G p C N F q d h m sends B
  refine ⟨⟨?_, fun g => ?_⟩, fun W a ok caps hq hd hh hm => ?_⟩
  · exact hosts_served sends (fun _ => sample (each G fun _ => ideal Stock.key)) (allHost C N) (fun _ => ({}, {}))
      (fun r s => won (s.1 r.1) r.2 (s.2 r.1)) (fun _ _ => none) (fun _ _ _ => trivial) (fun _ _ _ => rfl)
      (fun _ _ _ => (costs_whole _ _ _ _ _).map) (fun _ _ => calls_won _ _ _) fun A _ => gameKeyed_eq C N A
  · refine hosts_served (n := 0) (K := Public × (Fin G → Key)) sends (fun k => (k, ·) <$> sample (each G fun _ => ideal Stock.key))
      (fun k x (u : Books p × _) => (fun r => (r.1.1, r.1.2, r.2)) <$> (otherHost C N g k.2 x u.1).serve (joined (C g) (N g) k.1) u.2)
      (fun _ => ({}, {}), ({}, (bare (p g) (N g)).simStart, [], fun _ => none)) (fun r _ => pure r.2) (·.2.2.2.2) (fun _ _ _ => trivial)
      (fun k x s => ?_) (fun k x s => ?_) (fun _ _ => trivial) fun A k => ?_
    · simp only [otherHost, serve_map, serve_call, joined_reads, Functor.map_map]
    · refine (Costs.serve (c := fun y => if Sum.isLeft y then 1 else 4) ?_
        (costs_other C N g (j := 1) (fun _ => le_rfl) le_rfl (fun _ => le_rfl) _ x _) _).map
      rintro (y | y) u
      · rw [joined_reads]; exact (costs_read _ _).map
      · exact costs_joined _ _ _ _ _
    · simp only [B, forger_eq, atKey_eq, serve_seq, serve_sample, serve_map, serve_serve_pair, map_bind, bind_map_left, Functor.map_map]
      simp only [map_eq_pure_bind]
      exact (Law.bind_assoc ..).trans (congrArg _ (funext fun _ => Law.bind_assoc ..))
  · refine (eachKey G p C N (F.shadow ())).1.trans (Finset.sum_le_sum fun g _ => ?_)
    obtain ⟨o, hC, hQ, hT⟩ := ok g
    have adv : 0 ≤ World.rom.nma65 true (B g (F.shadow ())) := ENNReal.toReal_nonneg
    have b := Join.bits_pos 512
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    let n : ℝ := 64 * (m + 1) + 4 * m
    have e := h₀ (p g) (C g) (N g) (atKey C N g (F.shadow ())) ((Gains.quantum q d h).under (fun k => k) (4 * m + 0)) (1 * m + 0) 1024
      (World.rom.nma65 true (B g (F.shadow ())) + (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) o hC hQ
      (by norm_num) le_rfl (atKey_bounds C N g sends ((Hop.meets _ _ _ _ _).2 F q d h caps)) (atKey_sends C N g sends) (by positivity)
      (le_of_eq (by
        simp only [Gains.quantum, Gains.under, n, B]
        norm_num
        ring))
    refine e.trans (le_trans (le_of_eq ?_) (boundAt_le o.scale hQ hT a (n := n) (W := W) (Nat.cast_nonneg q) (Nat.cast_nonneg d)
      (Nat.cast_nonneg h) (by simp only [n]; linarith) (by exact_mod_cast hq) (by exact_mod_cast hd) (by exact_mod_cast hh)
      (by have : (68 * (m + 1) : ℝ) ≤ W := by exact_mod_cast hm
          simp only [n]; linarith) adv))
    congr 1 <;> simp only [Gains.quantum, Gains.under, n] <;> push_cast <;> ring_nf

end MoulinCores
