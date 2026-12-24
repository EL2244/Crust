import Ml87.Glaze.Centred.Game.Proof.Pool.SplitCell
-- A copy of `Glaze.Centred.Game.Proof.Pool.SplitPads` at the constants of ML-DSA-87.
/-! # The private pads of coins, moved from the base into cells -/
noncomputable section
namespace Glaze.Game.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

/-- The base `b` holds the pads `T` in its private table, and it agrees with `u` on all that other calls read. -/
structure Padded (b : BaseSt Γ) (T : B32 × ℕ → Party Γ.ρ × Party Γ.ρ → Option Coin) (u : BaseSt Γ) : Prop where
  rest : b.2 = u.2
  keys : b.1.K = u.1.K
  ora : b.1.ora = u.1.ora
  pub : b.1.pub = u.1.pub
  check : ∀ id v a c, b.1.hidden (.checkPad 0 id v a c) = u.1.hidden (.checkPad 0 id v a c)
  pads : ∀ id n a c, b.1.hidden (.pads 0 id a c n) = T (id, n) (a, c)
variable {C} {set : Bool} {b u : BaseSt Γ} {T : B32 × ℕ → Party Γ.ρ × Party Γ.ρ → Option Coin}
theorem Padded.readOra (h : Padded b T u) (z : Ora Γ) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded (r.2, b.2) T (r'.2, u.2)) (b.1.readOra z) (u.1.readOra z) := by
  rw [KeySt.readOra, KeySt.readOra, h.ora]
  exact .both _ fun _ => ⟨rfl, h.rest, h.keys, rfl, h.pub, h.check, h.pads⟩
theorem Padded.readPub (h : Padded b T u) (z : Ora₂ Γ) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded (r.2, b.2) T (r'.2, u.2)) (b.1.readPub z) (u.1.readPub z) := by
  rw [KeySt.readPub, KeySt.readPub, h.pub]
  exact .both _ fun _ => ⟨rfl, h.rest, h.keys, h.ora, rfl, h.check, h.pads⟩
theorem Padded.readCheck (h : Padded b T u) (id v a c) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded (r.2, b.2) T (r'.2, u.2)) (b.1.readHidden (.checkPad 0 id v a c))
      (u.1.readHidden (.checkPad 0 id v a c)) := by
  rw [KeySt.readHidden, KeySt.readHidden]
  rcases e : u.1.hidden (.checkPad 0 id v a c) with _ | x
  · rw [ro_none _ e, ro_none _ ((h.check ..).trans e), PMF.map_comp, PMF.map_comp]
    refine .both _ fun x => ⟨rfl, h.rest, h.keys, h.ora, h.pub, fun id' v' a' c' => ?_, fun id' n a' c' => ?_⟩
    · by_cases q : Ora₂.checkPad 0 id' v' a' c' = .checkPad 0 id v a c
      · cases q; simp only [comp_apply, update_self]
      · simp only [comp_apply, update_of_ne q, h.check]
    · exact (update_of_ne (by simp) ..).trans (h.pads ..)
  · rw [ro_some _ e, ro_some _ ((h.check ..).trans e), PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
theorem Padded.pair (h : Padded b T u) : b.1.pair = u.1.pair := by funext a c; simp only [KeySt.pair, h.keys]
theorem Padded.known (h : Padded b T u) {a c : Party Γ.ρ} (bad : a ∈ C ∨ c ∈ C) (id n) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded (r.2, b.2) T (r'.2, u.2)) (padHost C true (id, a, c, n) b.1)
      (padHost C true (id, a, c, n) u.1) := by
  simp only [padHost]
  split_ifs with _ e
  exacts [Coupled.pure ⟨rfl, h⟩, absurd e (by tauto), h.pair ▸ h.readPub (.pads ..)]
/-- Calls other than those for pads of coins. -/
theorem Padded.other (h : Padded b T u) (x : Rest Γ) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded r.2 T r'.2) (base C true set (.inr x) b) (base C true set (.inr x) u) := by
  rcases x with x | x | x
  · refine Exact.maps (Rel := fun r r' => r.1 = r'.1 ∧ Padded (r.2, b.2) T (r'.2, u.2)) ?_ fun _ _ e => e
    cases x <;> simp only [keyHost]
    · exact h.readOra _
    · exact h.readPub _
    · exact h.pair ▸ Coupled.pure ⟨rfl, h⟩
    · split_ifs
      exacts [Coupled.pure ⟨rfl, h⟩, h.pair ▸ h.readOra (.mask ..)]
    · split_ifs
      exacts [Coupled.pure ⟨rfl, h⟩, h.readCheck _ _ _ _, h.pair ▸ h.readPub (.checkPad ..)]
    · split_ifs with c
      exacts [h.known c _ _, Coupled.pure ⟨rfl, h⟩]
  · simp only [base, h.rest]
    exact .both _ fun _ => ⟨rfl, rfl, h.keys, h.ora, h.pub, h.check, h.pads⟩
  · simp only [base, h.rest]
    exact .both _ fun _ => ⟨rfl, rfl, h.keys, h.ora, h.pub, h.check, h.pads⟩
/-- A pad of an honest pair is read from its cell. -/
theorem Padded.pad {id : B32} {n : ℕ} {T₀} (h : Padded b (update T (id, n) T₀) u) {a c : Party Γ.ρ}
    (ne : a ≠ c) (ha : a ∉ C) (hc : c ∉ C) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded r.2 (update T (id, n) r'.2) u) (base C true set (.inl (id, a, c, n)) b)
      (ro (fun _ => Common.unif Coin) (min a c, max a c) T₀) := by
  have e₀ : b.1.hidden (.pads 0 id (min a c) (max a c) n) = T₀ (min a c, max a c) := by rw [h.pads, update_self]
  simp only [base, padHost, if_neg ne, ha, hc, not_false_iff, and_self, if_true, KeySt.readHidden, PMF.map_comp]
  rcases e : T₀ (min a c, max a c) with _ | x
  · rw [ro_none _ e, ro_none _ (e₀.trans e), PMF.map_comp]
    refine .both _ fun x => ⟨rfl, h.rest, h.keys, h.ora, h.pub, fun id' v' a' c' => ?_, fun id' n' a' c' => ?_⟩
    · exact (update_of_ne (by simp) ..).trans (h.check ..)
    · by_cases q : Ora₂.pads 0 id' a' c' n' = .pads 0 id (min a c) (max a c) n
      · cases q; simp only [comp_apply, update_self]
      · refine ((update_of_ne q ..).trans (h.pads ..)).trans ?_
        by_cases q' : (id', n') = (id, n)
        · cases q'
          rw [update_self, update_self]
          have z : (a', c') ≠ (min a c, max a c) := fun z => q (by rw [(Prod.mk.inj z).1, (Prod.mk.inj z).2])
          simp only [ne_eq, z, not_false_iff, update_of_ne]
        · rw [update_of_ne q', update_of_ne q']
  · rw [ro_some _ e, ro_some _ (e₀.trans e), PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
/-- What an attempt of a pool is dealt on. -/
def lotOf (p : Coins Γ) (n : ℕ) : Lot Γ := ⟨p.set, p.last, p.named n, p.order⟩
theorem Padded.part {id : B32} {n : ℕ} {T₀} (h : Padded b (update T (id, n) T₀) u) {p : Coins Γ} {v} (hv : p.shares = some v)
    {i : Party Γ.ρ} (hi : i ∉ C) :
    Exact (fun r r' => r.1 = r'.1 ∧ Padded r.2 (update T (id, n) r'.2) u) (lawWith (base C true set) (part C p id i n) b)
      (lawWith (ro fun _ => Common.unif Coin) (portion C (lotOf p n) (v n) i) T₀) := by
  simp only [Hybrid.part, portion, lawWith_map, forMembers, hv, Option.elim_some]
  refine Exact.maps (Exact.loop (E := fun _ => Eq) (Inv := fun b T₀ => Padded b (update T (id, n) T₀) u) (fun l b T₀ h => ?_) h)
    fun r r' e => ⟨by rw [funext e.1]; rfl, e.2⟩
  by_cases c : l ∈ (p.set \ C).erase i
  · rw [if_pos c, if_pos (by exact c), padCall, lawWith_call, lawWith_call]
    exact h.pad (ne_of_mem_erase c).symm hi (mem_sdiff.1 (mem_of_mem_erase c)).2
  · rw [if_neg c, if_neg (by exact c)]
    exact Coupled.pure ⟨rfl, h⟩
end Glaze.Game.Hybrid.Apart
