import Rime.BoundSessions.Witness.SureKeyAll
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Model.Controls
open Shared.Games.Roster.Core.Wit (path_iff)
variable {ρ : Row} {W : World ρ.n}
theorem mapM_some {G : Setting} {T : Signer G} (g : (z : Ora T) → z.Ans) {ι α : Type} (f : ι → Y T α) (φ : ι → α)
    (h : ∀ a b, Live.val g (f a) = some b → b = φ a) : ∀ (l : List ι) r, Live.val g (l.mapM f) = some r → r = l.map φ
  | [], r, e => by simpa using e.symm
  | a :: l, r, e => by
    rw [List.mapM_cons, val_bind] at e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    rw [val_bind] at e
    obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
    rw [h a b hb, mapM_some g f φ h l c hc] at e
    exact (Option.some.inj e).symm
theorem below_none {G : Setting} {i j : Party G} (a : i < j) : (Rime.below i)[j.val]? = none := by
  by_contra c
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 c
  have m := Rime.Live.mem_below.1 (List.mem_of_getElem? e)
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 ((List.nodup_finRange _).filter _)).1 (e.trans (below_get m).symm)
  exact absurd (m.trans a) (by rw [Fin.lt_def, this]; exact lt_irrefl _)
theorem sent4 : Sent4 := by
  intro ρ W τ x p seed i run rs vw₁ vw₂ e₁ rho sid upper mine e parcel l a ho
  rw [← path_iff] at ho
  have v := (path_sure (Key.sure_round _ _ _ _ _ _) ho).symm
  change Live.val τ _ = _ at v
  simp only [round, val_bind, val_H, Option.bind_some, val_test, val_viewAt] at v
  split at v
  swap
  · cases v
  rw [Option.bind_some] at v
  obtain ⟨got, hg, v⟩ := Option.bind_eq_some_iff.1 v
  have eg := mapM_some τ _ (fun j => let ps := τ (.h (.pair (W.kem.dec (W.kem.gen (τ (.h (.draw run vw₁ .kem)))).2 (parcel j).1) vw₂ (number j) (number i) (parcel j).1))
      (hide (parcel j).2 (τ (.h (.pad ps))), τ (.h (.give ps)), ps)) (fun j b hb => by
    simp only [val_bind, val_H, Option.bind_some, val_test, val_pure] at hb
    split at hb
    swap
    · cases hb
    rw [Option.bind_some] at hb
    split at hb
    swap
    · cases hb
    exact (Option.some.inj hb).symm) _ _ hg
  subst eg
  intro vw₃ dk
  have up : ∀ j ∈ above i, Live.val τ (H (T := signer ρ W) (.lock ((((Rime.below i).map fun j => let ps := τ (.h (.pair (W.kem.dec dk (parcel j).1) vw₂ (number j) (number i) (parcel j).1))
      (hide (parcel j).2 (τ (.h (.pad ps))), τ (.h (.give ps)), ps))[j.val]?.map (·.2)).getD (upper j)).2 vw₃)) = some (τ (.h (.lock (upper j).2 vw₃))) := fun j hj => by
    rw [List.getElem?_map, below_none (Rime.Live.mem_above.1 hj)]; rfl
  have down : ∀ j ∈ dealers i, Live.val τ (H (T := signer ρ W) (.lock ((((Rime.below i).map fun j => let ps := τ (.h (.pair (W.kem.dec dk (parcel j).1) vw₂ (number j) (number i) (parcel j).1))
      (hide (parcel j).2 (τ (.h (.pad ps))), τ (.h (.give ps)), ps))[j.val]?.map (·.2)).getD (upper j)).2 vw₃)) =
      some (τ (.h (.lock (τ (.h (.pair (W.kem.dec dk (parcel j).1) vw₂ (number j) (number i) (parcel j).1))) vw₃))) := fun j hj => by
    rw [List.getElem?_map, below_get (Locks.mem_dealers.1 hj).1]; rfl
  have up' := val_mapM _ _ _ _ up
  have down' := val_mapM _ _ _ _ down
  by_cases h : dealtBy i = []
  · simp only [if_pos h, val_bind, val_pure, Option.bind_some] at v ⊢
    erw [down'] at v
    cases v; rfl
  · simp only [if_neg h, val_bind, val_H, val_pure, Option.bind_some] at v ⊢
    erw [up', Option.bind_some, down'] at v
    cases v; rfl
theorem mapM_all {G : Setting} {T : Signer G} (g : (z : Ora T) → z.Ans) {ι α : Type} (f : ι → Y T α) (P : ι → α → Prop)
    (h : ∀ a b, Live.val g (f a) = some b → P a b) : ∀ (l : List ι) r, Live.val g (l.mapM f) = some r → List.Forall₂ P l r
  | [], r, e => by cases e; exact .nil
  | a :: l, r, e => by
    rw [List.mapM_cons, val_bind] at e
    obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 e
    rw [val_bind] at e
    obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact .cons (h a b hb) (mapM_all g f P h l c hc)
theorem kept3 : Kept3 := by
  intro ρ W τ x p seed i run rs vw₁ e₁ mine e m run' rs' vw₁' vw₂ e₁' rho sid upper mine' ho
  rw [← path_iff] at ho
  have v := (path_sure (Key.sure_round _ _ _ _ _ _) ho).symm
  change Live.val τ _ = _ at v
  simp only [round, val_bind, val_H, Option.bind_some, val_viewAt, val_expand, Option.bind_eq_some_iff] at v
  obtain ⟨_, -, _, -, _, -, _, -, E, -, out, hout, ids, -, v⟩ := v
  have key : vw₂ = viewAt τ vw₁ 2 (fun j => .two (e j).1) ∧ upper = fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0 := by
    split at v <;> simp only [val_bind, val_H, val_pure, Option.bind_some, Option.bind_eq_some_iff, val_idAt] at v
    · cases v; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, v⟩ := v; cases v; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := key
  refine ⟨rfl, fun j hj => ?_⟩
  have all := mapM_all τ _ (fun j (o : Parcel (setting ρ W) × Dig × Dig × Dig) => let c := W.kem.enc (e j).1.ek (τ (.h (.draw run (viewAt τ vw₁ 2 fun j => .two (e j).1) (.m (number j) (e j).1.ek))))
      o.2.2.2 = τ (.h (.pair c.2 (viewAt τ vw₁ 2 fun j => .two (e j).1) (number i) (number j) c.1))) (fun j b hb => by
    simp only [val_bind, val_H, Option.bind_some, val_pure, Option.bind_eq_some_iff] at hb
    obtain ⟨_, -, _, -, hb⟩ := hb
    cases hb; rfl) _ _ hout
  have k := List.idxOf_lt_length_of_mem hj
  have k' : (above i).idxOf j < out.length := all.length_eq ▸ k
  have := (List.forall₂_iff_get.1 all).2 _ k k'
  simp only [List.get_eq_getElem] at this
  have q : (above i)[(above i).idxOf j] = j := List.getElem_idxOf k
  rw [q] at this
  intro c
  beta_reduce
  erw [List.getElem?_eq_getElem k']
  exact this
end Rime.BoundSessions.Model.Honest
