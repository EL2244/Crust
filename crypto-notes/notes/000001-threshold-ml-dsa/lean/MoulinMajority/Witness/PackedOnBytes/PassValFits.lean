import MoulinMajority.Proof.Packed.CallFindForm
import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
open MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Linking.Keep
open MoulinMajority.ByteBlame.Road.Empty
variable {G : Setup} {t : Task G} {i j : Party G} {γ : ℕ → Broadcast G} {o : PartyState G} {b : Message G} {n : ℕ}

theorem fitsP (ok : Packed.Ok t) (b : Road.Batch t) (hj : j ∈ t.parties) {l s f} (e : (t.plan.party t j).after (heardOf l) = .send s f)
    (one : 1 ≤ l.length) (o) : (Fits t j (t.rounds.getD l.length []) (s.body o) ∧
      ((∀ f ∈ t.rounds.getD l.length [], ¬ Pure.Lists f) → (s.body o).entry j = 0)) ∧ (l.length = 6 → j ∉ t.dealers → (s.body o).sum = 0) := by
  have lists := Road.listsFit G t j l s f ok.setup b hj e
  obtain ⟨lt, -, rfl⟩ := Call.stage_fly stages ok e
  generalize Call.replyOf l = γ, l.length = n at *
  refine ⟨?_, by rintro rfl h; exact padded_off h⟩
  have plain {X} {b : Message G} (s : (X.findSome? sumAt).elim (b.sum = 0) fun x => Van (Form.span x) b.sum) (z : b.entry j = 0) :
      Fits t j X b ∧ ((∀ f ∈ X, ¬ Pure.Lists f) → b.entry j = 0) :=
    ⟨⟨s, fun f _ _ _ => by rw [z]; split_ifs; exacts [van_zero _, rfl]⟩, fun _ => z⟩
  have listed {X : Field G} {s : Outgoing G (PartyState G)} {x u v} (q : s = Packed.listSent j u v x) (hu : j ∈ X.senders t ↔ j ∈ u) (hX : Pure.Lists X) (hs : sumAt X = none)
      (w : s.lists → ∃ Y ∈ [X], Pure.Lists Y ∧ j ∈ Y.senders t ∧ ∀ o, cut (Form.span (Y.entry t j)) ((s.body o).entry j) = (s.body o).entry j) :
      Fits t j [X] (s.body o) ∧ ((∀ f ∈ [X], ¬ Pure.Lists f) → (s.body o).entry j = 0) := by
    refine ⟨⟨by simp only [List.findSome?_cons, hs, List.findSome?_nil, q]; rfl, fun f' m _ _ => ?_⟩, fun u => absurd hX (u X (List.mem_singleton_self _))⟩
    cases List.mem_singleton.1 m
    split_ifs with c
    · obtain ⟨Y, m, -, -, w⟩ := w (by rw [q]; exact decide_eq_true (hu.1 c))
      cases List.mem_singleton.1 m; exact van_of_cut (w o)
    · rw [q]; exact if_neg (mt hu.2 c)
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed ok.packed
  interval_cases n
  iterate 5 exact plain rfl rfl
  · exact plain (van_padded o _ _ _ _ le_rfl) rfl
  iterate 4 exact plain rfl rfl
  · exact listed rfl List.mem_toFinset.symm trivial rfl lists
  · exact plain ((van_cut _ _).mono (by show 16 * (_ : ℕ) - 16 ≤ 16 * _ - 16 + 0; exact le_rfl) le_rfl) rfl
  · exact listed rfl List.mem_toFinset.symm trivial rfl lists
  · exact plain ((van_cut _ _).mono (by show 16 * (Plan.k2 _ + 1) - 16 ≤ 16 * Plan.k2 _ + 0; omega) le_rfl) rfl
  · exact listed rfl List.mem_toFinset.symm trivial rfl lists
  · exact listed rfl mem_olds trivial rfl lists
  · exact plain rfl rfl
theorem cut_van {m : ℕ × ℕ} {v : Vals} (h : Van m v) : cut m v = v := by
  funext i
  simp only [cut]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with c
  · rfl
  · exact ((h i).1 (by omega)).symm
  · rfl
  · exact ((h i).2 (by omega)).symm
theorem van_sum {ι : Type} {m : ℕ × ℕ} (s : Finset ι) {v : ι → Vals} (h : ∀ a ∈ s, Van m (v a)) : Van m (∑ a ∈ s, v a) := by
  intro i
  simp only [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  exact ⟨fun c => Finset.sum_eq_zero fun a ha => ((h a ha) i).1 c, fun c => Finset.sum_eq_zero fun a ha => ((h a ha) i).2 c⟩
theorem sumOf_fit {t : Task R5.Tri} (hk : t.slots ≠ 0) {F : List (Field R5.Tri)} {b : Party R5.Tri → Message R5.Tri}
    (h : ∀ j ∈ t.parties, (F.findSome? sumAt).elim ((b j).sum = 0) fun x => Van (Form.span x) (b j).sum) :
    PkWit.R5.sumOf t F b = ∑ j ∈ t.parties, (b j).sum := by
  have hs : PkWit.R5.sumSet t = t.parties := if_neg hk
  unfold PkWit.R5.sumOf
  rw [hs]
  induction F with
  | nil =>
    simp only [List.findSome?_nil, Option.elim] at h
    exact (Finset.sum_eq_zero fun j hj => h j hj).symm
  | cons f F ih =>
    cases f with
    | sum by' x =>
      simp only [List.findSome?_cons, sumAt, Option.elim] at h
      exact cut_van (van_sum _ h)
    | _ => exact ih (by simpa [List.findSome?_cons, sumAt] using h)
theorem listOf_fit {t : Task R5.Tri} {F : List (Field R5.Tri)} {b : Party R5.Tri → Message R5.Tri} {j : Party R5.Tri} (hn : Field.nonces ∉ F)
    (h : Fits t j F (b j) ∧ ((∀ f ∈ F, ¬ Pure.Lists f) → (b j).entry j = 0)) :
    PkWit.R5.listOf t F b j = (b j).entry j := by
  unfold PkWit.R5.listOf PkWit.R5.listed
  cases e : F.find? (fun f => (f matches .list _ ∨ f matches .echo ..) ∧ j ∈ f.senders t) with
  | some f =>
    have m := List.mem_of_find?_eq_some e
    have p := List.find?_some e
    simp only [decide_eq_true_eq] at p
    have lf : Pure.Lists f := by rcases p.1 with q | q <;> cases f <;> simp_all [Pure.Lists]
    have nf : f ≠ .nonces := fun q => hn (q ▸ m)
    have := h.1.2 f m lf nf
    rw [if_pos p.2] at this
    exact cut_van this
  | none =>
    simp only [Option.elim]
    by_cases ex : ∃ f ∈ F, Pure.Lists f
    · obtain ⟨f, m, lf⟩ := ex
      have nf : f ≠ .nonces := fun q => hn (q ▸ m)
      have nj : j ∉ f.senders t := fun q => by
        have := List.find?_eq_none.1 e f m
        simp only [decide_eq_true_eq, not_and] at this
        exact this (by cases f <;> simp_all [Pure.Lists]) q
      have := h.1.2 f m lf nf
      rw [if_neg nj] at this
      exact this.symm
    · exact (h.2 fun f m l => ex ⟨f, m, l⟩).symm
end MoulinMajority.ByteMove.PkWit.Pass.Val
