import Refine.FrazilRobust.Proof.Coordinator.Shadows
/-! # Malformed accounts in a dispute that is cut short -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

open seed_engine.firm.account.sheet (Sheet)
variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}
omit X
theorem mapM_ok {α γ : Type} {f : α → Calling γ} (hf : ∀ a e, (f a).run ≠ ok (.error e)) {l : List α} {y} (h : (l.mapM f).run = ok y) :
    ∃ k, y = .ok k ∧ List.Forall₂ (fun a b => (f a).run = ok (.ok b)) l k := by
  induction l generalizing y with
  | nil => exact ⟨[], (ok_inj h).symm, .nil⟩
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨e, u, -⟩ | ⟨b, u, h⟩ := bind_ok h
    · exact absurd u (hf a e)
    obtain ⟨e, v, -⟩ | ⟨k, v, h⟩ := bind_ok h
    · obtain ⟨_, ⟨⟩, -⟩ := ih v
    obtain ⟨_, ⟨⟩, w⟩ := ih v
    exact ⟨_, (ok_inj h).symm, .cons u w⟩
variable [X : frazil_robust.Ext]
omit X in
/-- The holders that a refused summary names. -/
def namedOf {α : Type} : core.result.Result α seed_engine.firm.Fault → ℕ
  | .Err (.Named U) => U.val
  | _ => 0
theorem summary_ok {I rows x z} (h : (Office.summary g R I rows x).run = ok z) : ∃ y v, z = .ok v ∧
    seed_engine.firm.account.prover.summarize R g.kid (sliceOf I.case) rows (sliceOf (bytesOf x)) = ok y ∧ namedOf y = v.2.named := by
  unfold Office.summary at h
  obtain ⟨_, u, -⟩ | ⟨y, u, h⟩ := bind_ok h <;> obtain ⟨_, u, ⟨⟩⟩ := ask_ok u
  rcases y with _ | _ | _ | _ <;> exact ⟨_, _, (ok_inj h).symm, u, rfl⟩
theorem cut_one_spec (hg : C.group = g) (hR : C.roster = R) (I : Inquiry) (v : alloc.vec.Vec Sheet) {l s} (hv : v.val = l ++ [s]) (y : alloc.vec.Vec U8) {b}
    (h : (Office.summary g R I s (bytes y.val)).run = ok (.ok b)) :
    coordinator.after.Coordinator.cut_one C I.case.deref v (some y) ⦃ U w => U.val = b.2.named ∧ w.val = l ⦄ := by
  obtain ⟨z, _, ⟨⟩, u, ez⟩ := summary_ok h
  unfold coordinator.after.Coordinator.cut_one
  refine spec_bind (alloc.vec.Vec.pop_spec Global v) fun ⟨p, w⟩ ⟨p1, p2⟩ => ?_
  rw [hv] at p1 p2
  obtain rfl : p = some s := by simpa using p1
  rw [bytesOf_bytes] at u
  simp only [uncurry_apply_pair]
  rw [hg, hR, show seed_engine.firm.account.prover.summarize R g.kid I.case.deref s y.deref = ok z from u, bind_tc_ok, ← ez]
  rcases z with _ | _ | _ | _ <;> exact (spec_ok _).2 ⟨rfl, by simpa using p2⟩
theorem cut_spec (hg : C.group = g) (hR : C.roster = R) (I : Inquiry) (made : List (ℕ × Bytes × Sheet)) (hs : I.shadows.val = made.map (·.2.2)) (D : ℕ → Bytes)
    (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) {n} (hm : (made.map (·.1)).Pairwise (· < ·) ∧ ∀ a ∈ made, a.1 < n)
    (hg' : gotIn got.val = (List.range n).map fun j => if j ∈ made.map (·.1) then some (D j) else none) :
    Tracks (coordinator.after.Coordinator.cut C I.case.deref I.shadows got) (fun U x => ∃ l, x = .ok l ∧ U.val = l.foldl (· ||| ·.2.named) 0)
      (made.reverse.mapM fun a => Office.summary g R I a.2.2 (D a.1)) := by
  intro x ex
  obtain ⟨l, rfl, hl⟩ := mapM_ok (fun a e k => by obtain ⟨_, _, ⟨⟩, -⟩ := summary_ok k) ex
  have lg : got.val.length = n := by simpa using congrArg List.length hg'
  unfold coordinator.after.Coordinator.cut coordinator.after.Coordinator.cut_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec Sheet × U32) => ∃ (lo : List (ℕ × Bytes × Sheet)) (rest : List (Option seed_engine.firm.account.prover.Account × Blamed)),
    (∀ a ∈ lo, a.1 + k < n) ∧ (lo.map (·.1)).Pairwise (· < ·) ∧
    (∀ j, j + k < n → (j ∈ made.map (·.1) ↔ j ∈ lo.map (·.1))) ∧ s.1.val = lo.map (·.2.2) ∧
    List.Forall₂ (fun a b => (Office.summary g R I a.2.2 (D a.1)).run = ok (.ok b)) lo.reverse rest ∧
    rest.foldl (· ||| ·.2.named) s.2.val = l.foldl (· ||| ·.2.named) 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨made, l, by simpa using hm.2, hm.1, fun _ _ => .rfl, hs, hl, by simp⟩
  · rintro k it it' ⟨v, U⟩ hk e ⟨lo, rest, h1, h2, h3, h4, h5, h6⟩
    have hk' : k.val < n := by simpa [lg] using hk
    simp only [coordinator.after.Coordinator.cut_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have ej : j.val + k.val + 1 = n := by scalar_tac
    step as ⟨o, ho⟩
    have eo : o.map (bytes ·.val) = if j.val ∈ lo.map (·.1) then some (D j.val) else none := by
      rw [ho, ← gotIn_at _ _ (by omega), hg', ← if_congr (h3 j.val (by omega)) rfl rfl]
      simp [show j.val < n by omega]
    dsimp only at h4 h6
    by_cases c : j.val ∈ lo.map (·.1)
    swap
    · rw [if_neg c, Option.map_eq_none_iff] at eo
      simp only [eo, coordinator.after.Coordinator.cut_one, bind_tc_ok, uncurry_apply_pair, Std.lift, spec_ok]
      refine ⟨_, rfl, lo, rest, fun a m => ?_, h2, fun j c => h3 j (by omega), h4, h5, by simpa using h6⟩
      have := h1 a m; have : a.1 ≠ j.val := fun k => c (k ▸ List.mem_map_of_mem m)
      omega
    rw [if_pos c, Option.map_eq_some_iff] at eo
    obtain ⟨y, rfl, ey⟩ := eo
    obtain rfl | ⟨lo, a, rfl⟩ := lo.eq_nil_or_concat'
    · cases c
    rw [List.map_append, List.pairwise_append] at h2
    have low : ∀ b ∈ lo, b.1 < a.1 := fun b m => h2.2.2 _ (List.mem_map_of_mem m) _ (by simp)
    have ea : a.1 = j.val := by
      have := h1 a (by simp)
      obtain ⟨b, m, e⟩ := List.mem_map.1 c
      rcases List.mem_append.1 m with m | m
      · have := low b m; omega
      · rw [← e, List.mem_singleton.1 m]
    rw [List.reverse_concat', List.forall₂_cons_left_iff] at h5
    obtain ⟨b, rest, u, h5, rfl⟩ := h5
    rw [ea, ← ey] at u
    rw [List.map_append] at h4
    refine spec_bind (cut_one_spec hg hR I v h4 y u) fun ⟨f, w⟩ ⟨k1, k2⟩ => ?_
    simp only [bind_tc_ok, uncurry_apply_pair, Std.lift, spec_ok]
    refine ⟨_, rfl, lo, rest, fun b m => by have := low b m; omega, h2.1, fun i c => (h3 i (by omega)).trans ?_, k2, h5, ?_⟩
    · rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton]
      exact or_iff_left (by omega)
    · rw [← h6, List.foldl_cons, UScalar.val_or, k1]
  · rintro it it' ⟨v, U⟩ e ⟨lo, rest, h1, -, -, -, h5, h6⟩
    simp only [coordinator.after.Coordinator.cut_loop.body, e, bind_tc_ok, spec_ok]
    obtain rfl : lo = [] := List.eq_nil_iff_forall_not_mem.2 fun a m => by have := h1 a m; simp [lg] at this
    cases h5
    exact ⟨_, rfl, _, rfl, h6⟩

end Refine.FrazilRobust.Proof.Bureau
