import SeedEngine.Specified.Proof.HopsKnownPoint
import Common.Tools.StatDist
/-! Known seeds may be read from the pages as they stood when the keys were named. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open SeedEngine.Proof.Pages (dom card_update filled)
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

variable (S) in
/-- The state of the host, the table of the plain hash, and the keys of first coins that were asked. -/
abbrev HopsKnownState := (HopsShelf S × Tab (Hash.Ans G)) × (G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg))

variable (C : Finset G.Sets) (F : S.short.Fn) (keep : G.Tail → Prop) (g : S.long.Streams)

/-- The host with keys of first coins drawn when they are asked. -/
def hopsKnownHost (now : Bool) : (c : HopsCore S) → HopsKnownState S → PMF (c.Ans × HopsKnownState S) :=
  hopsLazy hopsPoint fun d => under (ro (Hash.law G)) (hopsBelow C F now keep g d)

/-- The names so far stand in the table, and the tables leave room for n calls among N. -/
def HopsRoom (N n : ℕ) (D : Set G.Dg) (u : HopsKnownState S) : Prop :=
  D ⊆ hopsNames u.1.2 ∧ #(hopsNames u.1.2) + n ≤ N ∧ #(dom u.2) + n ≤ N

/-- The potential of a state. -/
def hopsWorth (most N n : ℕ) (u : HopsKnownState S) : ℝ≥0∞ := hopsPot F (hopsEach Y most N) n u.1.1.1.1 u.1.1.2 u.1.2 u.2

variable {C F keep g} {most N n : ℕ} {D : Set G.Dg}

theorem hops_names_card {z : G.Hash} {T : Tab (Hash.Ans G)} {r} (hr : r ∈ (ro (Hash.law G) z T).support) {w : ℕ}
    (hw : ∀ x, z = .name x → w = 1) : #(hopsNames r.2) ≤ #(hopsNames T) + w := by
  have e := hops_names_step hr
  cases z with
  | name x =>
    rw [hw x rfl, show hopsNames r.2 = insert r.1 (hopsNames T) from coe_injective (e.trans (coe_insert ..).symm)]
    exact card_insert_le _ _
  | _ => exact (congrArg card (coe_injective e)).le.trans (Nat.le_add_right _ _)

theorem hopsAdd_mono {D D' : Set G.Dg} (h : D ⊆ D') (z : G.Hash) (a : Hash.Ans G z) : hopsAdd D z a ⊆ hopsAdd D' z a := by
  cases z <;> first | exact Set.insert_subset_insert h | exact h

attribute [-instance] instDecidableEqProd in
/-- One call from a state that is not bad. -/
theorem hopsKnown_step (hm : ∀ l, (S.reach l).keys ≤ most) (c : HopsCore S) (u : HopsKnownState S)
    (good : ¬ hopsBad F u.1.1.1.1 u.1.1.2 u.1.2 u.2) (room : HopsRoom N n D u) (hn : c.hashes.toNat ≤ n)
    (ok : ∀ rid U, c = .code (.inr (.seed rid U)) → rid ∈ D) :
    hopsKnownHost C F keep g true c u = hopsKnownHost C F keep g false c u ∧
    mean (hopsKnownHost C F keep g false c u) (fun r => hopsWorth F most N (n - c.hashes.toNat) r.2) ≤ hopsWorth F most N n u ∧
    ∀ r ∈ (hopsKnownHost C F keep g false c u).support, HopsRoom N (n - c.hashes.toNat) (hopsGrow D c r.1) r.2 := by
  obtain ⟨⟨s, T⟩, Td⟩ := u
  obtain ⟨sub, names, asked⟩ := room
  dsimp only at good sub names asked
  cases hc : hopsPoint c with
  | some i =>
    obtain ⟨w, grow, e, he, se⟩ := hops_shape_point C F keep g hc s
    have host (now : Bool) : hopsKnownHost C F keep g now c ((s, T), Td) = ((Td i).elim (unif _) PMF.pure).bind fun κ =>
        (ro (Hash.law G) (.coin i.1 false i.2) T).map fun r => ((e κ r.1).1, ((e κ r.1).2, r.2), update Td i (some κ)) := by
      simp only [hopsKnownHost, hopsLazy, hc, under, he, lawWith_map, lawWith_call, PMF.map_comp]
      rfl
    rw [w] at hn ⊢
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hn)
    rw [host, host]
    refine ⟨rfl, ?_, fun r hr => ?_⟩
    · simp only [mean_bind, mean_map, hopsWorth, (se _ _).1, (se _ _).2, Bool.toNat_true, Nat.add_sub_cancel]
      cases hi : Td i with
      | none => exact hopsPot_point hm good hi names asked
      | some κ =>
        obtain ⟨a, t, l⟩ := (by_contra fun c => good (.inl c) : hopsLaid s.1.1 T Td) i κ hi
        simp only [Option.elim_some, mean_pure, ro_some _ t, l]
        rw [← hi, update_eq_self]
        exact hopsPot_mono (Nat.le_succ m)
    · obtain ⟨κ, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have a := hops_names_card hy (w := 0) nofun
      have b := card_update Td i κ
      refine ⟨?_, ?_, ?_⟩ <;> dsimp only
      · rw [grow, hops_names_step hy]; exact sub
      all_goals simp only [Bool.toNat_true, Nat.add_sub_cancel]; omega
  | none =>
    have host (now : Bool) : hopsKnownHost C F keep g now c ((s, T), Td) =
        (lawWith (ro (Hash.law G)) (hopsBelow C F now keep g (Classical.arbitrary _) c s) T).map fun r => (r.1.1, (r.1.2, r.2), Td) := by
      simp only [hopsKnownHost, hopsLazy, hc, under, PMF.map_comp]
      rfl
    rw [host, host]
    rcases hops_shape_other C F keep g hc s with ⟨z, e, he, se, w, grow⟩ | ⟨p, he, none, se, grow⟩ | ⟨k, rfl⟩ | ⟨v, rfl⟩
    · have w' (x) (h : z = .name x) : c.hashes.toNat = 1 := by rw [w x h]; rfl
      simp only [he, lawWith_map, lawWith_call, PMF.map_comp]
      refine ⟨trivial, ?_, fun r hr => ?_⟩
      · simp only [mean_map, hopsWorth, comp_def, (se _).1, (se _).2]
        exact hopsPot_call good z w' hn
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        have a := hops_names_card hy w'
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [comp_def]
        · rw [hops_names_step hy]; exact (grow _ _).trans (hopsAdd_mono sub _ _)
        all_goals omega
    · simp only [he]
      refine ⟨trivial, ?_, fun r hr => ?_⟩
      · rw [mean_map]
        refine mean_le _ fun r hr => ?_
        have a := lawWith_leaves se T r hr
        simp only [hopsWorth, a.1, a.2, hops_still none T r hr]
        exact hopsPot_mono (Nat.sub_le ..)
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine ⟨?_, ?_, ?_⟩ <;> simp only [hops_still none T y hy, grow]
        exacts [sub, by omega, by omega]
    · simp only [hopsBelow, lawWith_pure, PMF.pure_map, mean_pure, PMF.mem_support_pure_iff]
      exact ⟨trivial, hopsPot_fix good k, fun r hr => hr ▸ ⟨sub, names, asked⟩⟩
    · simp only [hopsBelow, lawWith_pure, PMF.pure_map, mean_pure, PMF.mem_support_pure_iff]
      refine ⟨?_, le_rfl, fun r hr => hr ▸ ⟨sub, names, asked⟩⟩
      obtain ⟨s, _ | k⟩ := s
      · rfl
      · simp only [Option.elim_some, if_true, Bool.false_eq_true, if_false]
        rw [hops_read_same C g good fun rid U e => sub (ok rid U (by rw [e]))]

theorem hopsKnown_run (hm : ∀ l, (S.reach l).keys ≤ most) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) {p : HopsRun S α}
    (hn : p.Calls HopsCore.hashes n) (named : HopsRunNamed p D) {u : HopsKnownState S} (room : HopsRoom N n D u) :
    mean (lawWith (hopsKnownHost C F keep g true) p u) (fun r => φ r.1) ≤
      mean (lawWith (hopsKnownHost C F keep g false) p u) (fun r => φ r.1) + hopsWorth F most N n u := by
  induction p generalizing n D u with
  | ret a => exact le_self_add
  | draw l f ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hn b) (named b) room
  | ask c f ih =>
    by_cases good : hopsBad F u.1.1.1.1 u.1.1.2 u.1.2 u.2
    · exact (mean_le_one _ fun _ => hφ _).trans (le_add_left (le_add_right (le_add_right (ind_pos good).ge)))
    obtain ⟨same, pot, next⟩ := hopsKnown_step (C := C) (keep := keep) (g := g) hm c u good room hn.1 named.ask.1
    simp only [lawWith, mean_bind]
    rw [same]
    refine (mean_mono _ fun r hr => ih r.1 (hn.2 r.1) (named.ask.2 r.1) (next r hr)).trans ?_
    rw [mean_add]
    exact add_le_add_right pot _

theorem hopsKnown_world (now : Bool) (p : HopsRun S α) (φ : α → ℝ≥0∞) : mean (hopsBelowWorld C F now keep p) φ =
    mean (unif Y.Book) fun τ => mean (unif S.long.Streams) fun g => mean (lawWith (hopsKnownHost C F keep g now) p
      ((((τ, fun _ => none), none), fun _ => none), fun _ => none)) fun r => φ r.1 := by
  simp only [hopsBelowWorld, mean_bind, mean_unif_prod]
  rw [mean_comm]
  refine mean_congr _ fun τ _ => ?_
  rw [mean_comm]
  refine mean_congr _ fun g _ => ?_
  refine Eq.trans (mean_congr _ fun d _ => ?_) (hopsLazy_eq (fun c s d d' e => ?_) φ p _ fun _ => none)
  · rw [Env.mean_law]
    refine (mean_pure ..).trans ((mean_lawWith_map ..).trans ?_)
    exact mean_lawWith_serve (ro (Hash.law G)) _ p _ _ fun r => φ r.1.1
  · unfold under
    rw [hops_below_local C F keep g now c s.1 d d' e]

theorem hopsKnown : HopsKnown := by
  intro G _ Y S C F most hm α p T hT named
  refine (statDist_le_iff (by positivity)).2 (excess_le_of_means fun φ hφ => ?_)
  rw [hopsKnown_world, hopsKnown_world, ← mean_add_const]
  refine mean_mono _ fun τ _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun g _ => (hopsKnown_run (N := T) hm hφ hT named ⟨Set.empty_subset _, by simp [hopsNames], by simp [dom]⟩).trans
    (add_le_add_right ?_ _)
  have none : hopsMoved τ (none : Option (S.short.Named × Y.Book)) = ∅ := by simp [hopsMoved]
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  simp only [hopsWorth, hopsPot, none, sum_empty, mul_zero, add_zero]
  rw [ind_neg fun c => c.elim (fun c => c nofun) fun ⟨_, _, _, a, _⟩ => notMem_empty _ (none ▸ a), zero_add,
    ENNReal.ofReal_div_of_pos d, ← Nat.cast_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, hopsEach,
    ← mul_assoc, ← Nat.cast_mul]
  gcongr
  calc _ = Y.first.keys * ((Y.first.keys + most * Fintype.card G.Sets) * T * T) := by ring
    _ ≤ (Y.first.keys + most * Fintype.card G.Sets) * ((Y.first.keys + most * Fintype.card G.Sets) * T * T) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ = _ := by ring

end SeedEngine.Specified.Proof
