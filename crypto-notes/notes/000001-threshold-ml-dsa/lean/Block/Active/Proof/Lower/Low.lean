import Block.Active.Proof.Lower.Joins
/-! # The game after the final check, with a trusted coin and without -/
noncomputable section
namespace MoulinBlock.Active.Lower
open Common Common.Threshold Common.Channels Moulin Classical Block Block.Joined Block.Joined.Toss
open Block.Joined.Layout (signsOf coinOf)
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)

def lowL (x : (face Q Z C R).Q) (t : Low Q Z C R) : PMF ((face Q Z C R).R x × Low Q Z C R) :=
  (lazyT IdealSigner.Oracle.law ((drawn Q Z C R).answer x t.1) t.2).map fun r => (r.1.1, (r.1.2 : St Q Z C R), r.2)
def lowR (x : (face Q Z C R).Q) (t : Low Q Z C R) : PMF ((face Q Z C R).R x × Low Q Z C R) := lawWith (low Q true) (renamed Q x) t
def Holds (L : List (ℕ × kit.Pub)) (S X : Set ℕ) (t : Low Q Z C R) : Prop :=
  (prep t.1).coins = L ∧ S ⊆ (prep t.1).joined ∧ (prep t.1).joined ⊆ S ∪ X
def Fine (L : List (ℕ × kit.Pub)) (S X : Set ℕ) : (face Q Z C R).Q → Prop
  | .inl x => onScheme Q x ≠ .bad ∧ ∀ c, onScheme Q x = .join c → c ∈ X
  | .inr (some v, .final a _ _) => Batch a.t → X = ∅ ∧
      L.lookup v.1 = if v.1 ∈ S then some (signsOf a.signs) else none
  | _ => True
variable {Q} {L : List (ℕ × kit.Pub)} {S X : Set ℕ}
theorem calm_of {x : Move (scheme Q)} (h : onScheme Q x ≠ .bad) : Calm (Q := Q) (Z := Z) (C := C) (R := R) L (.inl x) := by
  rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> trivial
theorem named_sid {v} {t : Job Z C R} (hb : Batch t) : (named v t).sid = v.1 := by
  obtain ⟨_, _, _, _, e⟩ := hb; simp [named, e]
theorem taken_iff {b : Prep} {v} {t : Job Z C R} : Taken b v t ↔ (Batch t → v.1 ∈ b.joined) := by
  unfold Taken Toss.Batch; cases t.kind <;> simp
theorem not_takes {b : Prep} {sid key k} {t : Job Z C R} (hb : Batch t) (h : b.coins.lookup sid = none) :
    ¬ Joined.Takes Q true C b sid (taskOf key k t) := by
  obtain ⟨k⟩ := t
  obtain ⟨_, _, _, _, rfl⟩ : ∃ P h o K, k = .batch P h o K := hb
  rintro ⟨h1, h2⟩
  simp [enrol, taskOf, Prep.name, Prep.Tossed, h, h1] at h2
theorem same_joined {y : (Joined.face Q Z C R).Q} (hy : y.isRight) (w : St Q Z C R) :
    Leaves (fun r => (prep r.2).joined = (prep w).joined) ((Joined.drawn Q true Z C R).answer y w) := by
  rcases y with x | ⟨_ | v, ⟨ρ, P⟩ | ⟨a, u, out⟩⟩
  · cases hy
  · exact leaves_ite (fun _ _ => rfl) rfl
  · exact rfl
  · exact rfl
  · exact leaves_ite (fun _ => leaves_map (leaves_ite (fun _ _ => enrol_joined _ _ _) rfl)) rfl
theorem right_tracks {y : (Joined.face Q Z C R).Q} (hy : y.isRight) {t : Low Q Z C R} (hx : Calm L y) (ht : Holds Q L S X t) :
    Tracks (drop Q) (fun _ => Holds Q L S X) (low Q true y t) (low Q false y (drop Q t)) := by
  refine (low_tracks Q y t hx ⟨ht.1, ht.2.1⟩).mono fun r hr h => ⟨h.1, h.2, ?_⟩
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact (leaves_of_path (same_joined hy t.1) z hz).subset.trans ht.2.2
theorem lows_track (x : (face Q Z C R).Q) (t : Low Q Z C R) (hx : Fine Q L S X x) (ht : Holds Q L S X t) :
    Tracks (drop Q) (fun _ => Holds Q L S X) (lowR Q x t) (lowL Q x (drop Q t)) := by
  rcases x with x | ⟨_ | v, ⟨ρ, P⟩ | ⟨a, u, out⟩⟩
  · rw [show lowR Q (.inl x) t = low Q true (.inl x) t from PMF.bind_pure _]
    refine Tracks.mono (p' := low Q false (.inl x) (drop Q t)) (low_tracks Q (.inl x) t (calm_of hx.1) ⟨ht.1, ht.2.1⟩)
      fun r hr h => ⟨h.1, h.2, ?_⟩
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have : Leaves (fun r => (prep r.2).joined ⊆ (prep t.1).joined ∪ X) ((Joined.drawn Q true Z C R).answer (.inl x) t.1) :=
      leaves_map (leaves_map (gate_under t.1.1.2 hx.2 t.1.1.1))
    exact (leaves_of_path this z hz).trans (Set.union_subset ht.2.2 Set.subset_union_right)
  · rw [show lowR Q (.inr (none, .toss ρ P)) t = low Q true (.inr (none, .toss ρ P)) t from PMF.bind_pure _]
    exact right_tracks (y := .inr (none, .toss ρ P)) rfl trivial ht
  · rw [show lowR Q (.inr (none, .final a u out)) t = low Q true (.inr (none, .final a u out)) t from PMF.bind_pure _]
    exact right_tracks (y := .inr (none, .final a u out)) rfl trivial ht
  · rw [show lowR Q (.inr (some v, .toss ρ P)) t = low Q true (.inr (some v.2, .toss ρ P)) t from PMF.bind_pure _]
    exact right_tracks (y := .inr (some v.2, .toss ρ P)) rfl trivial ht
  rw [show lowR Q (.inr (some v, .final a u out)) t = low Q true (.inr (some (named v a.t), .final a u out)) t from PMF.bind_pure _]
  by_cases h : Taken (prep t.1) v a.t
  · have e : lowL Q (.inr (some v, .final a u out)) (drop Q t) = low Q false (.inr (some (named v a.t), .final a u out)) (drop Q t) := by
      refine congrArg (fun q => (lazyT IdealSigner.Oracle.law q t.2).map _) ?_
      show (draw Q Z C R).functionality layout (.inr (some v, .final a u out)) _ =
        (Joined.draw Q false Z C R).functionality layout (.inr (some (named v a.t), .final a u out)) _
      simp only [Engine.Draw.functionality]
      rw [draw, if_pos (c := Taken _ _ _) (by exact h)]
    rw [e]
    refine right_tracks (y := .inr (some (named v a.t), .final a u out)) rfl (fun hb => ?_) ht
    replace hb : Batch a.t := by revert hb; unfold Toss.Batch; cases a.t.kind <;> simp
    obtain ⟨rfl, h2⟩ := hx hb
    rw [named_sid hb, h2, if_pos (by simpa using ht.2.2 (taken_iff.1 h hb))]
  · have hb : Batch a.t := by by_contra hb; exact h (taken_iff.2 fun h' => absurd h' hb)
    have hj : v.1 ∉ S := fun h' => h fun _ => ht.2.1 h'
    have hn : (prep t.1).coins.lookup (named v a.t).sid = none := by rw [named_sid hb, ht.1, (hx hb).2, if_neg hj]
    let c := Engine.Consistent layout t.1.2 a u out
    have e1 : (Joined.drawn Q true Z C R).answer (.inr (some (named v a.t), .final a u out)) t.1 =
        pure (if c then some () else none, t.1) := by
      show (Joined.draw Q true Z C R).functionality layout (.inr (some (named v a.t), .final a u out)) _ = _
      simp only [Engine.Draw.functionality, true_and]
      rw [Joined.draw, if_neg (c := Joined.Takes _ _ _ _ _ _) (not_takes (b := t.1.1.1.shared.1.1) hb hn)]; split_ifs <;> rfl
    have e2 : (drawn Q Z C R).answer (.inr (some v, .final a u out)) (forget t.1) = pure (if c then some () else none, forget t.1) := by
      show (draw Q Z C R).functionality layout (.inr (some v, .final a u out)) _ = _
      simp only [Engine.Draw.functionality, true_and]
      rw [draw, if_neg (c := Taken _ _ _) (by exact h)]
      exact (ite_congr rfl (fun _ => rfl) fun _ => rfl).trans (apply_ite (fun o => pure (o, forget t.1)) c (some ()) none).symm
    rw [Toss.low, lowL, e1]
    erw [e2, PMF.pure_map, PMF.pure_map]
    exact .pure (s := t) ht
end MoulinBlock.Active.Lower
