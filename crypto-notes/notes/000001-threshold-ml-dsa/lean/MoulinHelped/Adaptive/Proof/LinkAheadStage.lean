import MoulinHelped.Adaptive.Proof.LinkBox
/-! # The move at the opening of the accept bit, which keeps the image of the nonce -/
open Common Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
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
/-- An attempt that is done reads no place of the nonce modulo q past the first 1280, and no place of the noise past the first 121. -/
theorem done_congr (H : HidesTry g s C key σ τ x T) (h : T.stage = .done) (h1 : ∀ k, (σ' (.nonce τ) k).1 = (σ (.nonce τ) k).1)
    (h1' : ∀ k < 1280, (σ' (.nonce τ) k).2 = (σ (.nonce τ) k).2) (h2 : σ' (.cross τ) = σ (.cross τ)) (h3 : σ' .key = σ .key)
    (h4 : ∀ k ≤ 120, (σ' (.noise τ) k).1 = (σ (.noise τ) k).1) : HidesTry g s C key σ' τ x T := by
  have l3 : ¬ level T.stage < 3 := by rw [h]; decide
  have z (c : Chal) (e : signZ (fun _ => some c) σ τ = 0) : signZ (fun _ => some c) σ' τ = 0 := funext fun k => by
    have := congrFun e k
    unfold signZ at this ⊢
    rwa [h1' k k.2, h3]
  have acc (y : Fp) : ∑ j ∈ range 120 with Admitted C.t.row y j, (σ' (.noise τ) (1 + j)).1 =
      ∑ j ∈ range 120 with Admitted C.t.row y j, (σ (.noise τ) (1 + j)).1 :=
    sum_congr rfl fun j hj => h4 _ (by have := mem_range.1 (mem_filter.1 hj).1; omega)
  refine ⟨H.gvTrue, H.hotTrue, (absurd · l3), (absurd · l3), fun a => absurd (a.trans (by decide)) l3, H.opened,
    fun _ _ _ _ _ e => (nomatch h.symm.trans e), fun _ => ?_, H.sent⟩
  rcases H.done h with ⟨j, d, a, b, m, c', h5, h6, h7, h8⟩ | ⟨d, a, b, m, m', c', h5, h7, h8⟩
  · refine .inl ⟨j, d, a, b, m, c', h5, ?_, (acc _).trans h7, fun y => z _ (h8 y)⟩
    rw [← h6]; simp only [testShare, h1, h2, h3, h4 0 (Nat.zero_le _)]
  · exact .inr ⟨d, a, b, m, m', c', h5, fun e => (acc _).trans (h7 e), fun y => z _ (h8 y)⟩
/-- The move that keeps the image of the nonce serves as the static move does. -/
theorem done_addY {r : Row} {y : Fp} {z : Vec 5 Fq} {P : Prop} (H : HidesTry g s C key (σ - if P then addZ r τ y z else 0) τ x T)
    (h : T.stage = .done) (M : Mat) : HidesTry g s C key (σ - if P then addY r M τ y z else 0) τ x T := by
  by_cases a : P
  swap
  · rwa [if_neg a] at H ⊢
  rw [if_pos a] at H ⊢
  have n0 : addZ r τ y z (.nonce τ) = ofQ (nth z) := by
    rw [addZ, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne coin_ne_nx.symm, add_zero]
  have n1 : addY r M τ y z (.nonce τ) = ofQ (flat (z, -M.app z)) := by
    rw [addY, Pi.add_apply, Pi.single_eq_same]
    cases (List.range 120).find? (Admitted r y ·)
    exacts [add_zero _, (congrArg _ (Pi.single_eq_of_ne coin_ne_nx.symm _)).trans (add_zero _)]
  have off (o : Output) (h1 : o ≠ .nonce τ) (h2 : o ≠ .noise τ) : (σ - addY r M τ y z) o = (σ - addZ r τ y z) o := by
    rw [Pi.sub_apply, Pi.sub_apply, onTry_addY _ _ _ _ o h1 h2, onTry_addZ _ _ _ o h1 h2]
  refine done_congr H h (fun k => ?_) (fun k hk => ?_) (off _ nofun nofun) (off _ nofun nofun) fun k hk => ?_
  · simp only [Pi.sub_apply, n0, n1, Prod.fst_sub, ofQ]
  · rw [Pi.sub_apply, Pi.sub_apply σ, n0, n1]
    show _ - flat (z, -M.app z) k = _ - nth z k
    rw [flat, if_pos hk]
  · simp only [Pi.sub_apply, Prod.fst_sub, sub_right_inj, addY, addZ, Pi.add_apply, Pi.single_eq_of_ne coin_ne_nx, zero_add, Pi.single_eq_same,
      List.find?_eq_getElem?_findIdx]
    by_cases lt : (List.range 120).findIdx (Admitted r y ·) < (List.range 120).length
    · rw [List.getElem?_eq_getElem lt, List.getElem_range, Option.elim, Pi.single_eq_same]
    · rw [List.getElem?_eq_none (not_lt.1 lt)]
      rw [List.length_range] at lt
      show (0 : Fp) = Pi.single (M := fun _ => Fp) (1 + (List.range 120).findIdx (Admitted r y ·)) 1 k
      generalize (List.range 120).findIdx (Admitted r y ·) = i at lt ⊢
      have ne : k ≠ 1 + i := by omega
      rw [Pi.single_eq_of_ne ne]
theorem toDone (H : HidesTry g s C key σ τ x T) {mu w p y} (h : T.stage = .gated mu w p c y) {r : Row}
    (hk : σ .key = keyAndGram r x) (cm : s.Came C τ 7 fun d => C.c g d key τ = some c) (M : Mat) :
    HidesTry g s C key (σ - if Accepts C.t.row y T.gr then addY C.t.row M τ y (modq (T.y.1 + scale c x.1)) else 0) τ x
      { T with stage := .done } := done_addY (H.toDone h hk cm) rfl M
/-- The call for attempt τ before the step x, and the move that it gives. -/
def one (r : Row) (key : KeyInfo) (no : ℕ) (ts : List ℕ) (msg : Bytes) (tot : OutputShares) (M : Mat) (x : Step) (τ : ℕ) : OverIdeal OutputShares :=
  match x with
  | .accept gv => (gv τ).elim (pure 0) fun gv => (·.join.elim 0 (addY r M τ gv)) <$> under key.keyNo (.use (.release (8 * no + τ / 4) (.ofNat 4 τ)))
  | x => Sim.one r key no ts msg tot x τ
end MoulinHelped.Adaptive.Link
