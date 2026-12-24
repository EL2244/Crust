import Pingo.Game.Engine.RunRoots
import Pingo.Game.Inner.Ledger.Seats
import Pingo.Witness.Proper
/-! # Pingo, an honest run of the engine: a witness and two controls -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (IsNode)
open Pingo.Engine.Setting
open Pingo.Honest (to_random mem_fixed can_bind can_map can_call)
open Pingo.Witness (few_signers still flat premises_met)
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)} {L : Layout Γ}

/-- **All signers send their roots.** On each row the design with stock pieces, some field and a pool of one attempt meet the premises
of `EngineRoots`, and in some run on random oracles each signer sends its roots. -/
theorem roots_met {ρ : Coin.Row} (row : ρ ∈ Coin.rows) :
    let Γ := design ρ (few_signers row) still Unit ((given (allSets ρ.N ρ.f flat).deal (AllPass ρ)).map Prod.swap)
    ∃ (κ : Arith Γ) (L : Layout Γ), κ.Runs L ∅ ∧ (∀ d ∈ Γ.deal.support, ∀ n j, Γ.Active n j → (d.2.2 (L.S j) (L.team n)).Passes ρ) ∧
      ∃ r ∈ (κ.rom.law ((model (whole κ)).play ∅ (κ.pool L))).support, ∀ j, ∃ m, r.1.2 j = some (.roots m) := by
  intro Γ
  obtain ⟨κ, fit, -⟩ := arithExists Γ row
  let L : Layout Γ := ⟨Fin.castLEOrderEmb (Coin.Proof.rowSizes.2 ρ row).corrupt.2.2.1, 1, 1⟩
  have h : κ.Runs L ∅ := ⟨row, fit, fun _ => notMem_empty _, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide⟩
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, P⟩ := premises_met row (C := ∅) (Nat.zero_le _)
  have pass d (hd : d ∈ Γ.deal.support) n j (a : Γ.Active n j) : (d.2.2 (L.S j) (L.team n)).Passes ρ :=
    (P.fits d hd).passes ⟨_, card_team (.of_mem row) L n⟩ _ (place_mem_team.2 a)
  refine ⟨κ, L, h, pass, by_contra fun no => ?_⟩
  have one := engineRoots Γ κ ∅ L h pass
  rw [Model.adv, Env.Pr, ← mean_ind_true, mean_congr (g' := fun _ => 1) _ fun b hb => ind_pos ?_, mean_const] at one
  · norm_num at one
  obtain ⟨_, h₀, m⟩ := (PMF.mem_support_bind_iff ..).1 hb
  obtain ⟨⟨_, T⟩, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨r, m₀, m₁⟩ := mem_lawWith_seq.1 m'
  obtain ⟨pid, -, e⟩ := mem_lawWith_map.1 m₁
  refine (Prod.mk.inj e).1 ▸ by_contra fun k => no ⟨r.1, (PMF.mem_support_bind_iff ..).2 ⟨_, h₀, (PMF.mem_support_map_iff ..).2 ⟨r, m₀, rfl⟩⟩,
    fun j => ?_⟩
  obtain ⟨⟨_, p⟩, q⟩ := not_or.1 k |>.imp_left not_not.1
  have := (p j).2.2.2.2
  split_ifs at this
  · exact (q ⟨j, this⟩).elim
  · obtain ⟨_, m, e, -⟩ := this; exact ⟨m, e⟩

/-- **Control: `EngineRoots` needs the key check.** If the constant coefficient of each dealt `κ` is `2⁸⁰`, the run does not pass or
some signer is silent, but for the chance `2⁻²⁴²`. -/
theorem wide_silent (h : κ.Runs L C) (wide : ∀ d ∈ Γ.deal.support, ∀ i A, (d.2.2 i A).kappa 0 = 2 ^ 80) :
    1 - 1 / 2 ^ 242 ≤ (model (whole κ)).adv κ.rom C (κ.unrooted L) (κ.pool L) := by
  refine le_of_le_of_eq ?_ (adv_eq fun r c pid => ¬ κ.Passed L r.2 c pid ∨ ∃ j, r.2 j = none).symm
  have size := Coin.Proof.rowSizes.2 _ h.1
  have k : ∀ r ∈ Coin.rows, r.extra ≤ 56 ∧ (r.T - 1).choose r.f ≤ 2 ^ 14 := by decide +kernel
  obtain ⟨k₁, k₂⟩ := k _ h.1
  let n : Place Γ := ⟨0, by have := size.corrupt; omega⟩
  let j := Γ.seat n 0 ⟨0, by have := size.active; omega⟩
  refine le_trans ?_ (ENNReal.toReal_mono (a := 1 - (Γ.row.T * last (G := κ.own) (κ.lay L) : ℕ) * (15 / 2 ^ 256))
    (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
    (le_mean _ fun _ _ => le_mean _ fun d hd => le_mean _ fun T _ => le_mean _ fun S _ => tsub_le_iff_right.2
      ((mean_ind_add_not _ _).ge.trans (add_le_add le_rfl ((mean_ind_mono _ fun ⟨b, U⟩ m k => by_contra fun no => ?_).trans
        (node_rare h.2.1 _ _))))))
  · refine le_trans ?_ (ENNReal.le_toReal_sub (count_top _))
    rw [count_real, Nat.cast_mul, ENNReal.toReal_one]
    linarith [figure_le h.on]
  obtain ⟨r, pid, rfl, -, z, p, _, q⟩ := judged_mem h.on m no
  refine k (.inr ⟨j, ?_⟩)
  have := (q j).2.2.2.2
  rwa [z, p, if_pos] at this
  refine ⟨n, 0, ⟨?_, Nat.pos_of_mul_pos_right h.2.2.2.1⟩, ⟨_, rfl⟩, fun f => ?_⟩
  · unfold Family.turns; split_ifs; exacts [one_pos, n.2]
  · have a : |value (without j (piecesAt T L (.kappa pid n (L.S j) 0)))| ≤ _ := Masks.maskRange _ _ j 57 _ 0
    have b : (2 : ℤ) ^ (Relation.kappaSize + Γ.row.extra - 1) ≤ 2 ^ 69 := pow_le_pow_right₀ one_le_two (by unfold Relation.kappaSize; omega)
    have c : ((Γ.row.T - 1).choose Γ.row.f : ℤ) ≤ 2 ^ 14 := by exact_mod_cast k₂
    have := f.2
    dsimp only at this
    rw [wide d hd] at this
    linarith [(abs_le.1 a).1]

/-! ## A node stops the run -/
/-- The view has not passed the circuit. -/
def Short (L : Layout Γ) (s : Signer κ) : Prop := (s.view 0).len ≤ 25 ∧ ∀ r ∈ s.state.desk.pool 0, r.L = L
variable {g : (z : κ.Ora) → κ.Ans z} {z : Tapes Γ × κ.Pages} {s : Signer κ} {i : Party Γ}
theorem old_short (h : Short L s) (out) : ∀ a ∈ (lawWith (at' g i z) (s.old i 0 (.inr .roots) out) ()).support, Short L a.1.2 := by
  refine Within.mem (P := fun _ => True) (Z := fun a : _ × Signer κ => Short L a.2) (Within.map (Within.via (P := fun _ => True)
    (Z := fun a : _ × State Γ => ∀ r ∈ a.2.desk.pool 0, r.L = L) ?_ fun _ _ => Within.any _) fun _ k => ⟨h.1, k⟩) _ _
  rcases e : s.state.desk.pool 0 with _ | r <;> simp only [State.step, Desk.step, e, Option.elim]
  · exact h.2
  · refine (Within.any _).map fun _ _ x k => ?_
    simp only [Desk.after, update_self, Option.mem_def, Option.some.injEq] at k
    exact k ▸ h.2 r e
theorem reply_short (all : ∀ z, IsNode κ.node ((g (.inr z)).2 none)) (lv : 26 < last (G := κ.own) (κ.lay L)) (h : Short L s) (e) :
    ∀ a ∈ (lawWith (at' g i z) (s.step i 0 (.inr (.reply e))) ()).support, Short L a.1.2 := fun a ha => by
  rw [Signer.step] at ha
  rcases q : s.running 0 with _ | ⟨M, j, pid⟩ <;> rw [q] at ha
  · exact old_short h _ a ha
  obtain rfl : M = L := by
    unfold Signer.running at q
    split at q
    · next k => cases q; exact h.2 _ k
    · cases q
  rw [Option.elim_some] at ha
  dsimp only at ha
  split_ifs at ha
  swap; · exact old_short h _ a ha
  rw [advance_eq] at ha
  split_ifs at ha
  swap; · exact old_short h _ a ha
  obtain ⟨_, k, ha'⟩ := (PMF.mem_support_bind_iff ..).1 ha
  cases (PMF.mem_support_pure_iff ..).1 k
  replace ha : a ∈ (lawWith (at' g i z) ((next (G := κ.own) (κ.lay M) (s.view 0) e (g (.inr ((s.view 0).len + 1, (s.view 0).now, e)))).elim
    (s.old i 0 (.inr .roots) none) (s.sends 0 none M j)) ()).support := ha'
  rw [next] at ha
  split_ifs at ha with c
  · exact old_short h _ a ha
  · obtain ⟨t, -, rfl⟩ := mem_lawWith_map.1 ha
    refine ⟨?_, h.2⟩
    simp only [update_self, Pingo.Engine.Proof.snoc_len]
    by_contra n
    exact c ⟨⟨show 25 < _ by omega, by have := h.1; omega⟩, all _⟩
theorem verdict_short (h : Short L s) (y) :
    ∀ a ∈ (lawWith (at' g i z) (s.step i 0 (.inr (.verdict y))) ()).support, Short L a.1.2 := fun a ha => by
  rw [Signer.step] at ha
  rcases q : s.running 0 with _ | ⟨M, j, pid⟩ <;> rw [q] at ha
  · exact old_short h _ a ha
  · obtain ⟨_, -, ha⟩ := mem_lawWith_seq.1 ha
    exact old_short h _ a ha
theorem rounds_short (all : ∀ z, IsNode κ.node ((g (.inr z)).2 none)) (lv : 26 < last (G := κ.own) (κ.lay L)) (n : ℕ) {o u}
    (hu : Calm' z L u) (h : ∀ j, Short L (u.1.state (L.S j))) :
    ∀ r ∈ (lawWith (fhost g) (κ.rounds L n o) u).support, Calm' z L r.2 ∧ ∀ j, Short L (r.2.1.state (L.S j)) := by
  induction n generalizing o u with
  | zero => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨hu, h⟩
  | succ n ih =>
    intro r hr
    obtain ⟨a, h1, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨c1, c2⟩ := round_mem hu (fun _ h => by cases h) a h1
    exact ih c1 (fun j => reply_short all lv (h j) _ _ (c2 j)) r hr
theorem has_level (h : κ.Runs L C) : 26 < last (G := κ.own) (κ.lay L) := by
  have k : ∀ r ∈ Coin.rows, r.nE ≤ 21 ∧ r.far / 256 < 32 ∧ 256 * (r.far / 256) = r.far ∧ 1 ≤ r.nE := by decide +kernel
  obtain ⟨a, b, c, d⟩ := k _ h.1
  have p := (Pingo.Engine.circuitClaim Γ.row.active _ _ a b).2.2.2 d
  rw [c] at p
  have n : 0 < (κ.lay L).atts.length := List.length_pos_of_mem (mem_lay (a := (0, 0)).2
    ⟨Nat.pos_of_mul_pos_right h.2.2.2.1, Nat.pos_of_mul_pos_left h.2.2.2.1⟩)
  have s : 0 < (Pingo.Engine.Setting.pairs (G := κ.own) (κ.lay L)).length := by
    rw [Pingo.Engine.Setting.pairs, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_pos (p.symm ▸ by omega) n
  have : 0 < Pingo.Engine.levels (count (G := κ.own) (κ.lay L)) := Nat.clog_pos (by norm_num) (by rw [count]; omega)
  show 26 < 25 + _ + 1
  omega
/-- **Control: a node stops the run.** At each table whose coins are all nodes no run passes, and on random oracles the run fails to pass
with a chance above zero. -/
theorem node_stops (h : κ.Runs L C) :
    (∀ g : (z : κ.Ora) → κ.Ans z, (∀ z, IsNode κ.node ((g (.inr z)).2 none)) →
      ∀ r ∈ (fixed g ((model (whole κ)).play C (κ.pool L))).support, ∀ pid, ¬ κ.Passed L r.1.2 r.2 pid) ∧
    0 < (model (whole κ)).adv κ.rom C (κ.halted L) (κ.pool L) := by
  have one (g : (z : κ.Ora) → κ.Ans z) (all : ∀ z, IsNode κ.node ((g (.inr z)).2 none)) r
      (hm : r ∈ (fixed g ((model (whole κ)).play C (κ.pool L))).support) pid : ¬ κ.Passed L r.1.2 r.2 pid := by
    obtain ⟨⟨p, st, z⟩, _, -, m⟩ := can_bind.1 (mem_fixed.1 hm)
    replace hm : r ∈ (fixed g (after C L (p, st, z))).support := mem_fixed.2 m
    rw [← Env.law_fixed, show (Env.fixed g).law _ = (lawWith (table g) _ ()).map Prod.fst from PMF.pure_bind _ _,
      PMF.mem_support_map_iff] at hm
    obtain ⟨r, m1, rfl⟩ := hm
    rw [after, lawWith_serve, PMF.mem_support_map_iff] at m1
    obtain ⟨r, m2, rfl⟩ := m1
    obtain ⟨a, ha, m3⟩ := mem_lawWith_seq.1 m2
    obtain ⟨a1, a2⟩ := round_mem (z := z) ⟨rfl, fun j k => h.2.2.1 j ((corrupt_first p _).1 k)⟩
      (fun j _ t ⟨o, n, k⟩ => by simp at k) a ha
    obtain ⟨o, ho, m4⟩ := mem_lawWith_seq.1 m3
    obtain ⟨o1, o2⟩ := round_mem a1 (fun _ h => by cases h) o ho
    obtain ⟨v, hv, m5⟩ := mem_lawWith_seq.1 m4
    obtain ⟨v1, v2⟩ := rounds_short all (has_level h) _ o1 (fun j => by
      obtain ⟨ν, e⟩ := at_name ⟨⟨j, rfl⟩, h.2.2.2⟩ _ (a2 j)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have := o2 j
      rw [at_coins (by simp only [e2, e1, bytesIn, moved, Desk.after, update_self]) rfl, PMF.mem_support_pure_iff] at this
      rw [(Prod.mk.inj (Prod.mk.inj this).1).2]
      refine ⟨by simp only [update_self]; exact Nat.zero_le _, fun r k => ?_⟩
      simp only [moved, Desk.after, update_self, Option.mem_def, Option.some.injEq] at k
      rw [← k]) v hv
    obtain ⟨y, hy, m6⟩ := mem_lawWith_seq.1 m5
    obtain rfl := mem_lawWith_pure.1 m6
    obtain ⟨-, y2⟩ := round_mem v1 (fun _ h => by cases h) y hy
    rintro ⟨_, q⟩
    have j : Place Γ := ⟨0, by have := (Coin.Proof.rowSizes.2 _ h.1).corrupt; omega⟩
    have := ((q j).2.1.symm.trans_le (verdict_short (v2 j) _ _ (y2 j)).1).trans_lt' (has_level h)
    omega
  refine ⟨one, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  let g : (z : κ.Ora) → κ.Ans z := Sum.rec (fun z => (laws Γ z).support_nonempty.some) fun _ => (0, fun _ => κ.node 0)
  obtain ⟨r, m⟩ := (fixed g ((model (whole κ)).play C (κ.pool L))).support_nonempty
  refine (PMF.mem_support_iff ..).1 (to_random (ν := lawsAll κ) (g := g) (fun z => ?_) (mem_fixed.2 (can_bind.2 ⟨r, (), mem_fixed.1 m,
    can_map.2 ⟨_, can_call.2 rfl, (eq_true (one g (fun _ => ⟨0, by decide, rfl⟩) r m _)).symm⟩⟩)))
  cases z
  exacts [Set.Nonempty.some_mem _, PMF.mem_support_uniformOfFintype _]
end Pingo.Game.Engine
