import Refine.Serac.Proof.Honest.First.Answer
/-! # The first kind releases -/
noncomputable section
namespace Refine.Serac.Proof.Honest.One
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.Serac.Terms.Proof (tab_congr)
open Common (Bytes)
variable {g : key.Group} {S : ℕ} {sh : ℕ → key.Share} {layer : ℕ → List Bytes} {h : ℕ → Holding}

theorem pool_sums (hh : Helped g S sh layer) (k : g.profile.kind = .First) {pool : Bytes} {kits : ℕ → List items.Kit} {i a : ℕ} {sent : ℕ → Bytes}
    (hi : i < a) (he : ∀ j ∈ helpers g.profile S, (kits j).length = a ∧ (kits j)[i]? = some (h j).κ ∧ (∀ κ ∈ kits j, FitKit g.profile κ) ∧
      poolDeposits (sh j) (layer j) S pool (h j).β (kits j) = some (sent j)) :
    ∃ X, summed ((129, 1) :: .replicate a (1 + T g.profile, 63 + T g.profile)) ((helpers g.profile S).map sent) = some X ∧
      Summed g S layer pool .pool (fun j => atPool (sh j) (h j).β) (X.getD 0 none') ∧
      Summed g S layer pool (.kit i) (fun j => atKit (sh j) (h j).β (h j).κ) (X.getD (1 + i) none') := by
  let t := T g.profile
  obtain ⟨X, eX, vX⟩ := summed_tabs ((129, 1) :: .replicate a (1 + t, 63 + t)) (helpers g.profile S) sent
    (fun j x => if x = 0 then givenP (129, 1) (sh j) (layer j) S pool .pool (atPool (sh j) (h j).β)
      else givenP (1 + t, 63 + t) (sh j) (layer j) S pool (.kit (x - 1)) (atKit (sh j) (h j).β ((kits j).getD (x - 1) (h j).κ)))
    (fun j x => if x = 0 then givenK (129, 1) (sh j) (layer j) S pool .pool (atPool (sh j) (h j).β)
      else givenK (1 + t, 63 + t) (sh j) (layer j) S pool (.kit (x - 1)) (atKit (sh j) (h j).β ((kits j).getD (x - 1) (h j).κ))) fun j hj => by
    obtain ⟨e1, -, e2, e3⟩ := he j hj
    have eg := (hh j hj).1
    have := pool_message (h j).κ (hh j hj).2.2.1 (by rw [eg]; exact k) (by rw [eg]; exact e2) e3
    rw [eg, e1] at this
    exact this
  refine ⟨X, eX, ?_, ?_⟩
  · rw [Summed, vX 0 (by simp), List.getElem_cons_zero]
    simp only [if_true]
    exact tab_congr (fun i _ => (given_sum hh _ _ _ _ i).1) fun i _ => (given_sum hh _ _ _ _ i).2
  · have e : ∀ j ∈ helpers g.profile S, (kits j).getD i (h j).κ = (h j).κ := fun j hj => by
      rw [List.getD_eq_getElem?_getD, (he j hj).2.1, Option.getD_some]
    rw [Summed, add_comm 1 i, vX (i + 1) (by simpa using hi), List.getElem_cons_succ, List.getElem_replicate]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    refine tab_congr (fun x _ => ?_) fun x _ => ?_
    · rw [List.map_congr_left fun j hj => by rw [e j hj]]; exact (given_sum hh _ _ _ (fun j => atKit (sh j) (h j).β (h j).κ) x).1
    · rw [List.map_congr_left fun j hj => by rw [e j hj]]; exact (given_sum hh _ _ _ (fun j => atKit (sh j) (h j).β (h j).κ) x).2
theorem nonce_sums (hh : Helped g S sh layer) {pool batch : Bytes} {nonces : ℕ → List items.Nonce} {n b : ℕ} {more : ℕ → Bytes}
    (hn : n < b) (he : ∀ j ∈ helpers g.profile S, (nonces j).length = b ∧ (nonces j)[n]? = some (h j).y ∧ (∀ y ∈ nonces j, FitNonce g.profile j y) ∧
      nonceDeposits (sh j) (layer j) S pool (h j).β batch (nonces j) = some (more j)) :
    ∃ Y, summed (.replicate b (256, 0)) ((helpers g.profile S).map more) = some Y ∧
      Summed g S layer pool (.nonce batch n) (fun j => atNonce (h j).β (h j).y) (Y.getD n none') := by
  obtain ⟨Y, eY, vY⟩ := summed_tabs (.replicate b (256, 0)) (helpers g.profile S) more
    (fun j x => givenP (256, 0) (sh j) (layer j) S pool (.nonce batch x) (atNonce (h j).β ((nonces j).getD x (h j).y)))
    (fun j x => givenK (256, 0) (sh j) (layer j) S pool (.nonce batch x) (atNonce (h j).β ((nonces j).getD x (h j).y))) fun j hj => by
    obtain ⟨e1, -, e2, e3⟩ := he j hj
    have := nonce_message (j := j) (h j).y (by rw [(hh j hj).1]; exact e2) e3
    rw [e1] at this
    exact this
  have e : ∀ j ∈ helpers g.profile S, (nonces j).getD n (h j).y = (h j).y := fun j hj => by
    rw [List.getD_eq_getElem?_getD, (he j hj).2.1, Option.getD_some]
  refine ⟨Y, eY, ?_⟩
  rw [Summed, vY n (by simpa using hn), List.getElem_replicate]
  refine tab_congr (fun x _ => ?_) fun x _ => ?_
  · rw [List.map_congr_left fun j hj => by rw [e j hj]]; exact (given_sum hh _ _ _ (fun j => atNonce (h j).β (h j).y) x).1
  · rw [List.map_congr_left fun j hj => by rw [e j hj]]; exact (given_sum hh _ _ _ (fun j => atNonce (h j).β (h j).y) x).2

theorem _root_.Refine.Serac.Proof.Honest.answerOpens_holds : AnswerOpens := by
  intro g S sh layer h v vw c pool batch kits nonces i n a b sent more p t hh k hs sc he
  have s := t.row.sizes
  have f1 := t.row.first k
  obtain ⟨j, hj⟩ : ∃ j, j ∈ helpers g.profile S := List.exists_mem_of_ne_nil _ fun e => by
    have := sum_all t.row t.signers fun _ => (1 : ℕ)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, card_all t.row, t.signers.1, e, List.map_nil, List.sum_nil] at this
    omega
  obtain ⟨a1, a2, -, b1, b2, -⟩ := he j hj
  obtain ⟨X, eX, h0, h1⟩ := pool_sums (h := h) hh k (a1 ▸ (List.getElem?_eq_some_iff.1 a2).1) fun j hj =>
    let ⟨e1, e2, e3, _, _, _, e4, _⟩ := he j hj; ⟨e1, e2, e3, e4⟩
  obtain ⟨Y, eY, h2⟩ := nonce_sums (h := h) hh (b1 ▸ (List.getElem?_eq_some_iff.1 b2).1) fun j hj =>
    let ⟨_, _, _, e1, e2, e3, _, e4⟩ := he j hj; ⟨e1, e2, e3, e4⟩
  exact ⟨X, Y, eX, eY, fun D o ho => opens t hh k hs sc h0 h1 h2 vw c D o ho, fun reply m hm => answers t k hs sc h1 vw c reply m hm⟩

end Refine.Serac.Proof.Honest.One
