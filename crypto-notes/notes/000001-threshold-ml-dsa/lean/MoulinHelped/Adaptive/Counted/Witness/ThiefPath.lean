import MoulinHelped.Adaptive.Counted.Witness.Replies
import MoulinHelped.Adaptive.Counted.Witness.Thief
import MoulinHelped.Witness.NonzeroKeyOnBytes.ValuesBase
/-! # Tidy moves make each key at three parties -/
open Moulin.Engine
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 600
namespace MoulinHelped.Witness.Short
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof _root_.Common MoulinHelped.Witness.More
variable {G : Setup} {P : Move G → Prop}

/-- Rounds of true replies after the commit point, in which each stored share comes from a step. -/
theorem storing_rounds {g t S own no D₀ q₀ d} (hP : Late g t S own q₀ P d) (hC : G.corrupt = ∅) (hdi : Set.InjOn d S) {N : ℕ}
    (hcalm : LCalm g t S own q₀ N) (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N →
    LHalf g t S own no D₀ q₀ d n ∅ s ∧ FromStores g t S own q₀ s → ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ All P xs ∧
      LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧ FromStores g t S own q₀ s'
  | 0, _, s, _, h => ⟨[], s, .nil _, nofun, h⟩
  | k + 1, n, s, hk, h => by
    have one : ∀ D ⊆ S, ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ All P xs ∧ LHalf g t S own no D₀ q₀ d n D s' ∧ FromStores g t S own q₀ s' := by
      intro D
      induction D using Finset.induction_on with
      | empty => exact fun _ => ⟨[], s, .nil _, nofun, h⟩
      | insert j D hj ih =>
        intro sub
        obtain ⟨xs, s₁, p₁, a₁, h₁, f₁⟩ := ih ((subset_insert j D).trans sub)
        have m := sub (mem_insert_self j D)
        obtain ⟨_, s₂, e, h₂⟩ := late_half g t S own no D₀ q₀ hC d hdi (by omega : n < N) hcalm h₁ m hj
        exact ⟨_, s₂, Path.append g p₁ (Path.single g (after_mem g w s₁ b _ _ s₂ e)), a₁.append (.one (hP n j)), h₂,
          late_half_from g t S own no D₀ q₀ hC d (by omega : n < N) hcalm h₁ m hj e f₁⟩
    obtain ⟨xs, s₁, p₁, a₁, h₁, f₁⟩ := one S Subset.rfl
    obtain ⟨ys, s₂, p₂, a₂, h₂⟩ := storing_rounds hP hC hdi hcalm w b k (n + 1) s₁ (by omega) ⟨LHalf.next g t S own no D₀ q₀ h₁, f₁⟩
    exact ⟨_, s₂, Path.append g p₁ p₂, a₁.append a₂, by rwa [show n + (k + 1) = n + 1 + k by omega]⟩
end MoulinHelped.Witness.Short
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open MoulinHelped.Adaptive.Witness
open MoulinHelped.Witness (trio hon numberedC NoWave keepK keyR keyQ trio_on_zero)
open MoulinHelped.Witness.Across (Shares)

theorem tidy_key (g : MoulinHelped.Oracles) (s : Pair) (rng : InRange s) (hb : bits Class.c32.row s = (true, true)) :
    ∃ xs w x key c, MoulinHelped.Witness.Path MoulinHelped.Task.plan g MoulinHelped.Witness.Play.init xs (w, (x, false)) ∧
      MoulinHelped.Witness.Short.All (G := three.static ∅) (fun x => NoWave x ∧ Can (G := three) x.up) xs ∧ Shares g key s c x := by
  obtain ⟨T, δ, N, κ, wd, key, he, hl, hT, c, h0, tags, hc⟩ := MoulinHelped.Witness.Keyed.key_made_at g s rng hb
  have all : hon (.keygen 0 : MoulinHelped.Task (three.static ∅)) = univ := sdiff_empty.trans trio_on_zero
  have ok : (MoulinHelped.Task.up (G := three) (C := ∅) (.keygen 0)).Ok := (up_ok _).2 MoulinHelped.Witness.mk0_ok
  have lt (j : Party three) : j.val < 2 ^ 256 := j.2.trans (by norm_num)
  have num : numberedC (.keygen 0 : MoulinHelped.Task (three.static ∅)) 0 = fun j => j.val := funext fun j => by
    rw [numberedC, all, Fin.sort_univ, List.idxOf_finRange, zero_add]
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := MoulinHelped.Witness.enters_list g T δ keyR (N - 1) κ wd hl.wide (univ.sort (· ≤ ·)) MoulinHelped.GameState.init.2
  rw [hN] at hen
  set s₀ : MoulinHelped.State (trio 1) := { MoulinHelped.GameState.init.2 with runs := _ ++ _ }
  obtain ⟨xs, w, p₁, -, -, a₁⟩ := MoulinHelped.Witness.Short.early (G := three.static ∅) (P := fun x => NoWave x ∧ Can x.up) g (.keygen 0) T δ keyR he.dith (can_start (G := three))
    (can_early (G := three) (r := keyR) (by decide) three_fit ok T δ (fun n => by simp only [keyR]; split_ifs <;> rfl)
      (fun n j => by simp only [keyR]; split_ifs <;> first | exact lt j | exact Nat.two_pow_pos _) fun j => (congrFun num j).trans_lt (lt j))
    MoulinHelped.Witness.mk0_ok (all ▸ ⟨(0 : Party three), mem_univ _⟩) he.long
    ⟨fun n h j m => he.calm.fly n h j (mem_sdiff.1 m).1, fun n h i m j m' => he.calm.echo n h i (mem_sdiff.1 m).1 j (mem_sdiff.1 m').1,
      fun n h i m => he.calm.entry n h i (mem_sdiff.1 m).1⟩ κ (fun j _ => he.done j) s₀ (fun _ _ => rfl) (by rw [all]; decide) (by decide)
    (fun j _ => by rw [num, all]; exact he.nonce j) (all ▸ hen)
  obtain ⟨ys, x, p₂, a₂, h, from'⟩ := MoulinHelped.Witness.Short.storing_rounds (can_late (G := three) (by decide) three_fit ok g univ _ (fun j => by
      have ⟨v, _, e⟩ := (PMF.mem_support_map_iff ..).1 (Up.fixed_map .. ▸ hl.wide j)
      refine outs_single (x := .wideMask) ?_ (by simp [outputs, MoulinHelped.Output.up]) fun i hi => ?_
      · simp only [MoulinHelped.Witness.entryAt, MoulinHelped.Witness.passed_zero (P := []) (by simp)]
        exact (add_zero (_ : MoulinHelped.OutputShares)).symm ▸ outs_padded (G := three) three_fit ok (he.done j) j _ _
      · exact e ▸ (congrArg (Int.cast (R := Twin)) (past_nth v (by norm_num) i hi)).trans Int.cast_zero) lt) rfl Fin.val_injective.injOn hl.calm w false 9 0 s₀ le_rfl
    ⟨MoulinHelped.Witness.lhalf_zero g T δ keyR N κ wd _ (List.nil_append _), fun _ m => absurd m List.not_mem_nil⟩
  have one (j v) (m : (j, key, v) ∈ x.stored) : v = curve 1 c (three.point j) := by
    obtain ⟨n, sh, hm, e⟩ := from' _ m
    exact e.trans (MoulinHelped.Witness.store_share g _ _ _ _ hm ▸ hc j)
  refine ⟨_, w, x, key, c, MoulinHelped.Witness.Path.append g p₁ p₂, a₁.append a₂, hl.home, ⟨rng, hT⟩, h0, tags, fun j v => ⟨one j v, ?_⟩⟩
  rintro rfl
  obtain ⟨n, hn, sh, hs⟩ := hl.store j
  have m := h.recs j (mem_univ _) n (by simpa using hn) key sh hs
  exact one _ _ m ▸ m

theorem thief_reads : ThiefReads := by
  refine ⟨fun G l no key x hM hB hno => ?_, fun G g z key s l no fit ⟨a, ⟨c, b⟩, d, e, f, h, i⟩ => ?_, three, three_fit, fun g s rng hb => ?_⟩
  · exact ⟨fun _ => (brief_falling (x := x) l _ hM fun _ => (key_size hno _).trans hB).1,
      fun _ => (brief_falling l _ hM fun _ => (key_size hno _).trans hB).2⟩
  · rw [front_thief]; exact thief_wins G g z key s c l no fit a b d e f h i
  obtain ⟨xs, w, x, key, c, p, can, sh⟩ := tidy_key g s rng hb
  have no (y) (m : y ∈ xs.map (MoulinHelped.Move.up (G := three) (C := ∅))) (c ts msg) := let ⟨_, m', e⟩ := List.mem_map.1 m; e ▸ noWave_up (can _ m').1 c ts msg
  obtain ⟨ys, z, sub, path, f, st, calm, -, -, o⟩ := path_of_still three_alone (calm_start []) (g := g) rfl (fun y m c ts msg => (no y m c ts msg).2)
    (still_of_path (G := three) (C := ∅) p)
  replace o : z.opened = [] := o fun y m c ts msg => (no y m c ts msg).1
  have good (y) (m : y ∈ ys) : ∃ u, (NoWave u ∧ Can (G := three) u.up) ∧ u.up = y := (List.mem_map.1 (sub.subset m)).imp fun u v => ⟨can u v.1, v.2⟩
  obtain ⟨zs, e, tidy⟩ := calls_of (xs := ys) fun y m => by obtain ⟨u, v, rfl⟩ := good y m; exact v.2
  have hk := holds_up sh (congrArg (·.2.stored) st)
  have m : three.members key.up.committee = univ := (show key.up.committee = 0 from sh.home) ▸ three_members
  obtain ⟨no', hno⟩ := List.getElem?_of_mem ((hk.2.2 0 (m ▸ mem_univ _) _).2 rfl)
  exact ⟨zs, z, key.up, [2, 1], no', fun y u => (tidy y u).1, e ▸ path, f, ⟨c, hk⟩, by decide, by rw [three_f]; rfl, m ▸ subset_univ _,
    ⟨_, hno, by simp, rfl⟩, capped_few f calm rfl (by simp [Stand.fallen]) (by simp [o])⟩
end MoulinHelped.Adaptive.Counted.Witness
