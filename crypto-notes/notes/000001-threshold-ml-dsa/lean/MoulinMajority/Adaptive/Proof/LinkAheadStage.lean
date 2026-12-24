import MoulinMajority.Adaptive.Proof.LinkBox
/-! # The move at the opening of the accept bit, which keeps the image of the nonce -/
open Common Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
variable {G : Setup} {g : Oracles} {s : State G} {C : Crowd G} {key : KeyInfo} {σ σ' : OutputShares} {τ : ℕ} {x : Pair} {T : Box.Attempt} {c : Chal}

/-- The move for the response z of attempt τ, with test value y. -/
def addY (r : Row) (M : Mat) (τ : ℕ) (y : Fp) (z : Vec 5 Fq) : OutputShares := Pi.single (.nonce τ) (ofQ (flat (z, -M.app z))) +
  ((List.range 120).find? (Admitted r y ·)).elim 0 fun n => Pi.single (.noise τ) (ofP (Pi.single (1 + n) 1))
omit [Bad] in
theorem addY_eq {r : Row} {y gr : Fp} (a : Accepts r y gr) (M : Mat) (z : Vec 5 Fq) : addY r M τ y z = Pi.single (.nonce τ) (ofQ (flat (z, -M.app z))) +
    Pi.single (.noise τ) (ofP (Pi.single (1 + (List.range 120).findIdx (Admitted r y ·)) 1)) := by
  have lt : (List.range 120).findIdx (Admitted r y ·) < (List.range 120).length :=
    List.findIdx_lt_length_of_exists ⟨_, List.mem_range.2 (by have := gr.val_lt; unfold Moulin.P at this; omega), decide_eq_true a⟩
  rw [addY, List.find?_eq_getElem?_findIdx, List.getElem?_eq_getElem lt, List.getElem_range]; rfl
theorem onTry_addY (r M y z) : OnTry τ (addY r M τ y z) := fun _ h h' => by
  rw [addY, Pi.add_apply, Pi.single_eq_of_ne h, zero_add]
  cases (List.range 120).find? (Admitted r y ·)
  exacts [rfl, Pi.single_eq_of_ne h' _]
/-- An attempt that is done reads no place of the nonce modulo q past the first 1280. -/
theorem done_congr (H : HidesTry g s C key σ τ x T) (h : T.stage = .done) (h1 : ∀ k, (σ' (.nonce τ) k).1 = (σ (.nonce τ) k).1)
    (h1' : ∀ k < 1280, (σ' (.nonce τ) k).2 = (σ (.nonce τ) k).2) (h2 : σ' (.cross τ) = σ (.cross τ)) (h3 : σ' .key = σ .key)
    (h4 : σ' (.noise τ) = σ (.noise τ)) : HidesTry g s C key σ' τ x T := by
  have l3 : ¬ level T.stage < 3 := by rw [h]; decide
  refine ⟨H.gvTrue, H.hotTrue, (absurd · l3), (absurd · l3), fun a => absurd (a.trans (by decide)) l3, H.opened,
    fun _ _ _ _ _ e => (nomatch h.symm.trans e), fun _ => ?_, H.sent⟩
  obtain ⟨j, d, a, b, m, c', h5, h6, h7, h8⟩ := H.done h
  refine ⟨j, d, a, b, m, c', h5, ?_, by rw [h4]; exact h7, fun y => funext fun k => ?_⟩
  · rw [← h6]; simp only [testShare, h1, h2, h3, h4]
  · have := congrFun (h8 y) k
    unfold signZ at this ⊢
    rwa [h1' k k.2, h3]
theorem toDone (H : HidesTry g s C key σ τ x T) {mu w p y} (h : T.stage = .gated mu w p c y) {r : Row}
    (hk : σ .key = keyAndGram r x) (cm : s.Came C τ 7 fun d => C.c g d key τ = some c) (M : Mat) :
    HidesTry g s C key (σ - if Accepts C.t.row y T.gr then addY C.t.row M τ y (modq (T.y.1 + scale c x.1)) else 0) τ x
      { T with stage := .done } := by
  have := H.toDone h hk cm
  by_cases a : Accepts C.t.row y T.gr
  · rw [if_pos a] at this ⊢
    generalize modq (T.y.1 + scale c x.1) = z at this ⊢
    have n0 : addZ C.t.row τ y z (.nonce τ) = ofQ (nth z) := by
      rw [addZ, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne coin_ne_nx.symm, add_zero]
    have n1 : addY C.t.row M τ y z (.nonce τ) = ofQ (flat (z, -M.app z)) := by
      rw [addY_eq a, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne coin_ne_nx.symm, add_zero]
    have off (o : Output) (h1 : o ≠ .nonce τ) : (σ - addY C.t.row M τ y z) o = (σ - addZ C.t.row τ y z) o := by
      simp only [addY_eq a, addZ, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne h1]
    refine done_congr this rfl (fun k => ?_) (fun k hk => ?_) (off _ nofun) (off _ nofun) (off _ nofun)
    · simp only [Pi.sub_apply, n0, n1, Prod.fst_sub, ofQ]
    · rw [Pi.sub_apply, Pi.sub_apply σ, n0, n1]
      show _ - flat (z, -M.app z) k = _ - nth z k
      rw [flat, if_pos hk]
  · rwa [if_neg a] at this ⊢
end MoulinMajority.Adaptive.Link
