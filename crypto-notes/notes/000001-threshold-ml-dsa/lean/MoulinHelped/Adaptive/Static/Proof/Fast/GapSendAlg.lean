-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapSendAlg`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapCalmBase
import MoulinHelped.Adaptive.Static.Proof.Fast.GapRuleCall
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyFacts
open MoulinMajority MoulinHelped.MacField MoulinHelped.Adaptive.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Box rows back)
variable {G : Setup} {g : Oracles} {s : State G} {C : Crowd G} {d : Transcript G} {key : KeyInfo} {i : Party G} {u : Vals} {σ : Party G → OutputShares}

theorem Off.shares {x : OutputShares} (h : Off x) (t : Task G) (j : Party G) : Off (additiveShares t j x) := fun n h1 h2 h3 => by
  simp only [additiveShares, if_neg h3, h n h1 h2 h3, smul_zero]
theorem field_parts (h3 : 3 ≤ C.at d) (h6 : C.at d ≤ 6) : ∃ L : OutputShares → Vals, Lin L ∧
    (∀ o x, Off x → ((C.briefSent g i d key).body o).sum = ((C.briefSent g i d key).body (o - x)).sum + L x) ∧
    ∀ x, Off x → ((C.briefSent g i d key).body x).sum = L x := by
  have lin {L : OutputShares → Vals} (h : Lin L) : ∃ L' : OutputShares → Vals, Lin L' ∧ (∀ o x, Off x → L o = L (o - x) + L' x) ∧ ∀ x, Off x → L x = L' x :=
    ⟨L, h, fun o x _ => by rw [← h.map_add, sub_add_cancel], fun _ _ => rfl⟩
  rcases sent_cases g C i d key h3 h6 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact lin (lin_sentW ..)
  · exact lin (lin_sentGv ..)
  · exact lin (lin_sentAcc ..)
  · have h := Lin.rows (C.live' g d key) (1280, 0) (x := shutter C.t (C.live' g d key) (C.rep d 6).sum) fun τ => lin_shutter _ _ _ τ
    refine ⟨_, h, fun o x hx => ?_, fun x hx => ?_⟩
    · rw [sentShut_sum, sentShut_sum, add_assoc, ← h.map_add, sub_add_cancel]
      exact congrArg (rows _ _ · + _) (funext fun τ => lifted_congr _ τ fun k => by rw [hx.sub o, hx.sub o])
    · rw [sentShut_sum, show (fun τ => lifted ((C.c' g d key τ).getD 0) τ x) = fun _ => 0 from funext fun τ =>
        lifted_zero _ τ ⟨hx _ nofun nofun nofun, hx _ nofun nofun nofun⟩]
      have := rows_add (C.live' g d key) (1280, 0) (fun _ => 0) fun _ => 0
      simp only [add_zero] at this
      rw [left_eq_add.1 this, zero_add]
variable (hG : G.Ok) (ok : C.t.Ok) {S K} (ht : C.t = .batch S key K) (L : Lowered g s C key u σ)
  (armed : ∀ j ∈ C.t.signers \ G.corrupt, Armed s C.no j)
include hG ok ht L armed
theorem shift_sum : Alike (∑ j ∈ C.t.signers \ G.corrupt, additiveShares C.t j (σ j)) (veilKeep C.t (C.pool g key) C.tot (C.tot .macKeys)) := by
  obtain ⟨h, lead⟩ := min_of_nonempty (keepers_card hG ok ht).2.2.2
  have e := sum_shares_Z hG ok ht (Pi.single .macKeys (C.tot .macKeys)) fun j => σ j .part
  have parts : ∑ j ∈ C.t.signers \ G.corrupt, σ j .part = products g C key := by
    rw [sum_eq_single_of_mem h (mem_of_min lead) fun j hj ne => (L.part j).trans (if_neg fun c =>
      ne (WithTop.coe_injective (c.2.symm.trans lead))), L.part, if_pos ⟨armed h (mem_of_min lead), lead⟩]
  intro x h1 h2
  have : (∑ j ∈ C.t.signers \ G.corrupt, additiveShares C.t j (σ j)) x = (∑ j ∈ C.t.signers \ G.corrupt, additiveShares C.t j
      (update (vanishing C.t.committee j • Pi.single .macKeys (C.tot .macKeys)) .part (σ j .part))) x := by
    rw [Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    by_cases c : x = .part
    · subst c; simp only [additiveShares, if_true, update_self]
    · simp only [additiveShares, if_neg c, update_of_ne c, L.guard j x h2 c]
  rw [this, e, parts]
  cases x <;> first | contradiction | simp [veilKeep, products]
theorem all_gap (h3 : 3 ≤ C.at d) (h6 : C.at d ≤ 6) (E : Party G → OutputShares) :
    ∑ j ∈ C.t.signers \ G.corrupt, ((C.briefSent g i d key).body (additiveShares C.t j (E j))).sum =
      ∑ j ∈ C.t.signers \ G.corrupt, ((C.briefSent g i d key).body (additiveShares C.t j (E j - σ j))).sum +
        ((C.briefSent g i d key).body (veilKeep C.t (C.pool g key) C.tot (C.tot .macKeys))).sum := by
  obtain ⟨M, lin, h1, h2⟩ := field_parts (g := g) (i := i) (key := key) h3 h6
  rw [← sum_alike (shift_sum hG ok ht L armed), h2 _ fun x a b c => by
    rw [Finset.sum_apply]; exact sum_eq_zero fun j _ => ((L.off j).shares _ j) x a b c, ← lin.mk'_apply, map_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [shares_sub]; exact h1 _ _ ((L.off j).shares _ j)
omit armed hG ok ht
theorem veil_real {z : Bool} {x x' : Brief.Call G} (h : Canon g z C key x) {b : Box G} (hu : b.guards C.no = u)
    (same : x'.no = x.no ∧ x'.dg = x.dg ∧ x'.step = x.step ∧ x'.hot = x.hot) (lt : ∀ τ, C.told τ ≠ none → τ < C.t.attempts)
    (N : Noted g C key b) (before : 4 ≤ C.at x.dg → ∀ j ∈ C.t.signers \ G.corrupt, (b.marks j (back x.dg 1)).isSome) (v : Vals) :
    ((C.briefSent g x.seat x.dg key).body (veilKeep C.t (C.pool g key) C.tot (C.tot .macKeys))).sum = Brief.real x' b v := by
  have e : Brief.real x' b v = Brief.real x b v := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := x'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    rfl
  have u' := h.under.1
  have cg : cut C.t.macCount (C.tot .macKeys) = cut C.t.macCount u := by rw [L.total, cut_cut, min_self, min_self]
  have hl : ∀ τ ∈ C.live' g x.dg key, τ < C.t.attempts := fun τ m => lt τ (h.tries.2.2 τ (live_sub m))
  have head : x.dg.past.getD 0 {} = C.rep x.dg (C.at x.dg) := past_get u' (Nat.zero_le _)
  have prev (h4 : 4 ≤ C.at x.dg) := N (back x.dg 1) (by rw [back_eq u' (by omega)]; exact u'.upto _)
    (by rw [back_eq u' (by omega)]; exact h.short.1.pre_of (x.dg.pre_upto _) ⟨h.is_batch, by rw [Crowd.at_upto (by omega)]; omega⟩)
    (before h4)
  have at1 (h4 : 4 ≤ C.at x.dg) : C.at (back x.dg 1) = C.at x.dg - 1 ∧ (back x.dg 1).Pre x.dg := by
    rw [back_eq u' (by omega)]; exact ⟨Crowd.at_upto (by omega), x.dg.pre_upto _⟩
  have small {τ} (m : τ < C.t.attempts) : MacField.wide (macOf C.t τ fun _ => C.tot .macKeys) = MacField.wide (macOf C.t τ fun _ => u) := by
    have := congrArg (fun y => MacField.wide (cut (4, 8) y)) (guardOf_guards C.t cg m)
    simpa only [cut_cut, MacField.wide_cut (n := (4, 8)) le_rfl le_rfl, show min 4 1284 = 4 from rfl, min_eq_left (Nat.le_add_right 8 _)] using this
  rw [e, Brief.real, h.sent.2.2, h.no, hu, u'.t]
  rcases sent_cases g C x.seat x.dg key h.three h.short.2 with ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ <;> rw [e]
  · exact sentW_veil ..
  · have a := at1 n.ge
    rw [sentGv_veil _ _ _ _ hl _ _ _ (N := b.notes (back x.dg 1)) fun τ m k hk => by
      have ts := Crowd.ts_pre (C := C) a.2 (by omega)
      have := (prev n.ge).1 (by omega) τ (ts ▸ live_sub m) k hk
      rwa [ts] at this]
    show _ = rows x.live _ _
    rw [h.live_eq n.ge, h.ts_eq, Box.err, head, n]
    refine rows_congr fun τ m => ?_
    rw [inner_guards C.t cg, ← cutL_apply, ← cutL_apply, map_sub, map_sub, cutL_apply, cutL_apply, cutL_apply]
    have := congrArg (cut (0, 8)) (guardOf_guards C.t cg (hl τ m))
    rw [cut_cut, cut_cut] at this
    simp only [Nat.zero_min, min_eq_left (Nat.le_add_right 8 _)] at this
    rw [this]
  · have a := at1 (by omega)
    have c := Crowd.c'_pre (C := C) (g := g) (key := key) a.2 (by omega)
    rw [sentAcc_veil _ _ _ _ _ hl _ _ (N := b.notes (back x.dg 1)) fun τ m => by
      have := (prev (by omega)).2 (by omega) τ (c.2 ▸ m)
      rwa [c.1, c.2] at this]
    show _ = rows x.live _ _
    rw [h.live_eq (by omega), Box.err, head_eq, head, n]
    refine rows_congr fun τ m => ?_
    rw [wide_guards C.t cg, small (hl τ m), guarded_guards C.t cg (hl τ m), Brief.Call.gap, Brief.Call.acc, h.hot, u'.t]
    rfl
  · rw [sentShut_veil _ _ _ _ _ hl]
    show _ = rows x.live _ _
    rw [h.live_eq (by omega), head_eq, head, n]
    exact rows_congr fun τ m => by rw [small (hl τ m), guarded_guards C.t cg (hl τ m)]
end MoulinHelped.Adaptive.Gap
