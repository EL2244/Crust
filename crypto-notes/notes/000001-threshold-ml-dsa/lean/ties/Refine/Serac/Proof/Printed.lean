import Refine.Serac.Proof.Bounded
import Refine.Serac.Proof.Noise
/-! # The witnesses on the engine have the numbers of the code -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Finset
open serac.profile (Profile)
open Refine.NunatakCores (block chain groups lines term onLine atCore slotOf wideChain)
open Refine.NunatakCores.Proof (mem_listed)
open Refine.SeedEngine.Batch (listed)
open _root_.MoulinCores (Engine Place)
open _root_.MoulinCores.Run
open Terms Terms.Proof
variable {p : Profile} {x : noise.Noise} {n k U : ℕ}

/-- A rising list is fixed by its members. -/
theorem rising {S : Finset (Fin n)} (h : #S = k) {l : List ℕ} (up : l.Pairwise (· < ·)) (mem : ∀ j, j ∈ l ↔ ∃ y ∈ S, y.val = j) :
    l = List.ofFn fun i => (S.orderEmbOfFin h i).val := by
  have up' : (List.ofFn fun i => (S.orderEmbOfFin h i).val).Pairwise (· < ·) := List.pairwise_ofFn.2 fun _ _ e => (S.orderEmbOfFin h).strictMono e
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ u v => (lt_asymm u v).elim) up up'
    ((List.perm_ext_iff_of_nodup (up.imp ne_of_lt) (up'.imp ne_of_lt)).2 fun j => ?_)
  rw [mem, List.mem_ofFn]
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun ⟨i, e⟩ => ⟨_, S.orderEmbOfFin_mem h i, e⟩⟩
  obtain ⟨i, rfl⟩ : y ∈ Set.range (S.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hy
  exact ⟨i, e⟩
theorem listed_eq {S : Finset (Fin n)} (h : #S = k) (hn : n ≤ 32) (hU : U < 2 ^ n) (mem : ∀ j, j ∈ S ↔ U.testBit j.val) :
    listed U = List.ofFn fun i => (S.orderEmbOfFin h i).val :=
  rising h (List.pairwise_lt_range.filter _) fun j => by
    rw [mem_listed, mem_members]
    refine ⟨fun ⟨_, b⟩ => ⟨⟨j, not_le.1 fun c => ?_⟩, (mem _).2 b, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨y.2.trans_le hn, (mem y).1 hy⟩⟩
    rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right two_pos c))] at b; cases b
theorem helpers_rise {S : Finset (Fin n)} (h : #Sᶜ = k) (hn : N p = n) (mem : ∀ j, j ∈ S ↔ U.testBit j.val) :
    helpers p U = List.ofFn fun i => (Sᶜ.orderEmbOfFin h i).val :=
  rising h (List.pairwise_lt_range.filter _) fun j => by
    simp only [helpers, hn, List.mem_filter, List.mem_range, mem_compl, mem, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_true]
    exact ⟨fun ⟨a, b⟩ => ⟨⟨j, a⟩, b, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩⟩
/-- Sets of holders and their numbers. -/
theorem crews (hn : N p = n) (ht : T p = k) (small : n ≤ 32) : (∀ S : Finset (Fin n), #S = k → ∃ U, Chosen p U ∧ ∀ j, j ∈ S ↔ U.testBit j.val) ∧
    ∀ U, Chosen p U → ∃ S : Finset (Fin n), #S = k ∧ ∀ j, j ∈ S ↔ U.testBit j.val := by
  have back (U) (lt : U < 2 ^ n) : #(SeedEngine.among n U) = #(members U) := card_among small lt
  refine ⟨fun S h => ?_, fun U h => ⟨SeedEngine.among n U, (back U (hn ▸ h.2)).trans (h.1.trans ht), fun j => by simp [SeedEngine.among]⟩⟩
  have lt := Nat.ofBits_lt_two_pow fun j : Fin n => decide (j ∈ S)
  have mem (j : Fin n) : j ∈ S ↔ (Nat.ofBits fun j : Fin n => decide (j ∈ S)).testBit j.val := by rw [Nat.testBit_ofBits_lt _ _ j.2]; simp
  refine ⟨_, ⟨?_, hn ▸ lt⟩, mem⟩
  rw [← back _ lt, ht, ← h]
  exact congrArg card (by ext j; simp [SeedEngine.among])
theorem windows (hp : Row p) {e : Engine} (c : Cuts p e) (i : Place) :
    ((e.below (e.seat i).2 : ℤ), (e.above (e.seat i).2 : ℤ)) = (atCore p.cores i.val).block := by
  have := ((NunatakCores.Proof.modelled_holds p.cores hp.cores e c.chain c.sizes.1).2 (e.seat i).2).2.2 (.inr c.sizes.2.1)
  rw [this.1, this.2, c.line, c.sizes.2.1, atCore, onLine, if_pos hp.coarse.1]
theorem order_eq {h t : ℕ} (a : Fin h → ℕ) (b : Fin t → ℕ) (τ : ℕ) (t0 : 0 < t) (g : Fin (h + t) → ℕ)
    (hg : ∀ d, g d = if c : d.val < h then a ⟨d, c⟩ else b ⟨(d.val - h + τ) % t, Nat.mod_lt _ t0⟩) : List.ofFn g = List.ofFn a ++ (List.ofFn b).rotate τ := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  rw [List.getElem_ofFn, hg, List.getElem_append]
  simp [List.getElem_rotate]

theorem onPrinted_holds : OnPrinted := fun p x hp hx two => by
  have n : block p.cores = 768 := by have := hp.cores.block_eq.1; change stages p * _ = _ at this; rw [two] at this; omega
  refine ⟨fun ht => ?_, fun hn => ?_⟩
  · obtain ⟨hn, hf, hs, hb, hr, hk, hq⟩ := (by decide : ∀ l ∈ allRows, l[0]! = 17 → l[1]! = 25 ∧ l[2]! = 8 ∧ l[3]! = 9 ∧ l[4]! = 19 ∧ l[5]! = 11 ∧ l[6]! = 10 ∧
      l[7]! = 480) _ hp.mem ht
    change N p = 25 at hn; change f p = 8 at hf; change slots p = 9 at hs; change p.cores.block_digits.val = 19 at hb
    change p.cores.cell_bits.val = 11 at hr; change kept p = 10 at hk; change p.scale.val = 480 at hq
    have ch : chain p.cores = wideChain 8 := hp.wide.chain_eq.trans (congrArg _ hf)
    have gr : groups p.cores 768 = 154 := by rw [groups, lines, ch]; rfl
    have cuts : Cuts p Printed.twenty := ⟨ch ▸ ⟨rfl, rfl, by decide⟩, ⟨hf.symm, hb.symm, by simp only [kept] at hk; show 6 = _; omega⟩, fun i => by rw [n, gr]; rfl⟩
    have second : p.kind ≠ .First := fun k => by have := hp.first_iff.1 k; omega
    have crew (c : Printed.printed.Crew) (U) (h : Chosen p U) (mem : ∀ j, j ∈ c.1 ↔ U.testBit j.val) : Crew p (π := Printed.printed) c U := by
      refine ⟨h, mem, fun i j => ?_⟩
      have i2 := i.2
      have at' : blockAt p U i.val = ((17 * (i.val % 768) + 16) / 768 * 768 / 17, ((17 * (i.val % 768) + 16) / 768 + 1) * 768 / 17 -
          (17 * (i.val % 768) + 16) / 768 * 768 / 17, openers U 17 ((17 * (i.val % 768) + 16) / 768)) := by
        have := blockAt_eq (S := U) hp (x := ((17 * (i.val % 768) + 16) / 768 * 768 / 17, ((17 * (i.val % 768) + 16) / 768 + 1) * 768 / 17 -
          (17 * (i.val % 768) + 16) / 768 * 768 / 17, openers U 17 ((17 * (i.val % 768) + 16) / 768))) (by
            rw [blocks, if_neg second, ht, n]
            exact List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩) (i.val / 768) (k := i.val % 768 - (17 * (i.val % 768) + 16) / 768 * 768 / 17) (by
            dsimp only; omega)
        rw [← this, n]; congr 1; dsimp only; omega
      rw [at', testBit_openers, listed_eq c.2 (by norm_num) (hn ▸ h.2) mem]
      refine MoulinCores.Witness.mem_nine.trans ⟨fun ⟨t, e⟩ => ⟨t, t.2, ?_⟩, fun ⟨t, lt, e⟩ => ⟨⟨t, lt⟩, Fin.ext ?_⟩⟩
      · rw [← e, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]
        exact congrArg (fun y => (c.1.orderEmbOfFin c.2 y).val) (Fin.ext (by
          have : (Printed.printed.slot i).val = i.val / 768 * 17 + (17 * (i.val % 768) + 16) / 768 := rfl
          simp only [MoulinCores.Witness.turnAt]; omega))
      · rw [← e, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]
        exact congrArg (fun y => (c.1.orderEmbOfFin c.2 y).val) (Fin.ext (by
          have : (Printed.printed.slot i).val = i.val / 768 * 17 + (17 * (i.val % 768) + 16) / 768 := rfl
          simp only [MoulinCores.Witness.turnAt]; omega))
    have all := crews hn ht (by norm_num)
    have rule := MoulinCores.Main.rows.2 (480, 9, MoulinCores.Run.Witness.chains) (by simp)
    rw [IsNoise, hq, ht, hf] at hx
    refine ⟨⟨Printed.printed_ok, ⟨hn.symm, hf.symm, ht.symm, hq.symm, two.symm, hr.symm, hk.symm⟩, fun i => ⟨?_, windows hp cuts i⟩,
      fun c => (all.1 c.1 c.2).imp fun U h => crew c U h.1 h.2, fun U h => (all.2 U h).elim fun S s => ⟨⟨S, s.1⟩, crew _ U h s.2⟩⟩, cuts, ?_, fun a i => ?_, fun c U τ h => ?_⟩
    · have := i.2
      rw [n]; show (i.val / 768 * 17 + (17 * (i.val % 768) + 16) / 768) / 17 = _; omega
    · exact congrArg₂ MoulinCores.Chains.mk (picked_inj hx.1 rule.1) (picked_inj hx.2.1 rule.2.1)
    · rw [slotOf, NunatakCores.each, gr, show p.cores.slots.val = 9 from hs]; rfl
    · rw [order, helpers_rise (Printed.helpers c) hn h.2.1, listed_eq c.2 (by norm_num) (hn ▸ h.1.2) h.2.1]
      exact order_eq (h := 8) (t := 17) _ _ _ (by norm_num) _ fun d => by unfold Printed.order'; split_ifs <;> rfl
  · obtain ⟨ht, hf, hb, hr, hk, hq⟩ := (by decide : ∀ l ∈ allRows, l[1]! = 9 → l[0]! = 5 ∧ l[2]! = 4 ∧ l[4]! = 18 ∧ l[5]! = 10 ∧ l[6]! = 10 ∧
      l[7]! = 384) _ hp.mem hn
    change T p = 5 at ht; change f p = 4 at hf; change p.cores.block_digits.val = 18 at hb
    change p.cores.cell_bits.val = 10 at hr; change kept p = 10 at hk; change p.scale.val = 384 at hq
    have ch : chain p.cores = wideChain 4 := hp.wide.chain_eq.trans (congrArg _ hf)
    have gr : groups p.cores 768 = 256 := by rw [groups, lines, ch]; rfl
    have cuts : Cuts p PrintedFirst.onNine := ⟨ch ▸ ⟨rfl, rfl, by decide⟩, ⟨hf.symm, hb.symm, by simp only [kept] at hk; show 6 = _; omega⟩, fun i => by rw [n, gr]; rfl⟩
    have first : p.kind = .First := hp.first_iff.2 (by omega)
    have crew (c : PrintedFirst.printed.Crew) (U) (h : Chosen p U) (mem : ∀ j, j ∈ c.1 ↔ U.testBit j.val) : Crew p (π := PrintedFirst.printed) c U := by
      refine ⟨h, mem, fun i j => ?_⟩
      have := (blockAt_mem hp U i.val).1
      rw [blocks, if_pos first, List.mem_singleton] at this
      rw [this]; exact mem j
    have all := crews hn ht (by norm_num)
    rw [IsNoise, hq, ht, hf] at hx
    refine ⟨⟨PrintedFirst.printed_ok, ⟨hn.symm, hf.symm, ht.symm, hq.symm, two.symm, hr.symm, hk.symm⟩, fun i => ⟨by rw [n]; rfl, windows hp cuts i⟩,
      fun c => (all.1 c.1 c.2).imp fun U h => crew c U h.1 h.2, fun U h => (all.2 U h).elim fun S s => ⟨⟨S, s.1⟩, crew _ U h s.2⟩⟩, cuts, ?_, fun i => ?_, fun c U τ h => ?_⟩
    · exact congrArg₂ MoulinCores.Chains.mk (picked_inj hx.1 PrintedFirst.by_rule.1) (picked_inj hx.2.1 PrintedFirst.by_rule.2.1)
    · rw [gr]; show i.val / 768 * 256 + i.val % 256 = _; omega
    · rw [order, helpers_rise (PrintedFirst.helpers c) hn h.2.1, listed_eq c.2 (by norm_num) (hn ▸ h.1.2) h.2.1]
      exact order_eq (h := 4) (t := 5) _ _ _ (by norm_num) _ fun d => by unfold PrintedFirst.order'; split_ifs <;> rfl

end Refine.Serac.Proof
