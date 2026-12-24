import ExactSeeds.Robust.Proof.Join.StartHollow
/-! # The two games stay side by side when the ideal game gets a new request -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Start
open Classical Finset Function Common Setup
open RobustTools (Extra)

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (e : List.Forall₂ R l l') {n : ℕ} {a : α}
    (k : l[n]? = some a) : ∃ b, l'[n]? = some b ∧ R a b := by
  induction e generalizing n with
  | nil => cases k
  | cons r _ ih =>
    cases n with
    | zero => cases k; exact ⟨_, rfl, r⟩
    | succ n => exact ih k
theorem forall₂_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (e : List.Forall₂ R l l') {n : ℕ} {b : β}
    (k : l'[n]? = some b) : ∃ a, l[n]? = some a ∧ R a b := forall₂_left (R := flip R) e.flip k

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {a : Rho × Mat} {s : Pair} {u : Left J h a} {v : Right J h a} (R : Rel H s u v)
include R

/-- The number of a batch of a party is the place of its input. -/
theorem number_eq {i : G.H} {n : ℕ} {B : (J a.2).Book} (e : (u.1.st.party i).books[n]? = some B) :
    v.1.number i n = v.1.names.idxOf B.x ∧ B.x ∈ v.1.names := by
  obtain ⟨B', hB', hx, -⟩ := forall₂_left (R.party i).books e
  obtain ⟨-, ⟨Z, hZ, hz, -⟩, -⟩ := (R.party i).record n B e
  exact ⟨by simp only [Clerk.number, hB', Option.elim_some, hx], hz ▸ R.desks.names.2.2.2 _ _ hZ⟩
theorem byName_eq (i : G.H) : byName (v.1.books i) = byName (u.1.st.party i).books :=
  byName_congr ((R.party i).books.imp fun _ _ k => ⟨k.2.2.1, k.2.2.2.2.1⟩)
/-- A party's number for a name is the number of the record. -/
theorem number_le (i : G.H) (rid : (J a.2).E.Dg) (m : ℕ) (e : v.1.number i <$> byName (v.1.books i) rid = some m) :
    numberOf (h := h) v.1.names u.2.2.1.desk rid = some m := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [byName_eq R] at hn
  obtain ⟨B, hB, rfl, -⟩ := byName_spec hn
  obtain ⟨-, ⟨Z, hZ, hz, -⟩, -⟩ := (R.party i).record n B hB
  simp only [numberOf, show u.2.2.1.desk.state.1.records B.rid = some Z from hZ, Option.map_some, hz, (number_eq R hB).1]

theorem rel_named {i : G.H} {x : (J a.2).E.Name} {r : BatchReq Γ.N}
    (e : (J a.2).request x (v.1.names.idxOf x) (fun rid => v.1.number i <$> byName (v.1.books i) rid) = some r) :
    Rel H s u ({ v.1 with names := namesWith v.1.names x }, idealWith v.1.names x r v.2.1, v.2.2.1, ()) := by
  by_cases hx : x ∈ v.1.names
  · simp only [namesWith, idealWith, if_pos hx]; exact R
  simp only [namesWith, idealWith, if_neg hx]
  have D := R.desks
  have idx {z} (k : z ∈ v.1.names) : (v.1.names ++ [x]).idxOf z = v.1.names.idxOf z := List.idxOf_append_of_mem k
  have rec' {rid B} (k : u.2.2.1.desk.state.1.records rid = some B) : (v.1.names ++ [x]).idxOf B.x = v.1.names.idxOf B.x ∧
      v.1.names.idxOf B.x < v.2.1.2.1.batches.length :=
    ⟨idx (D.names.2.2.2 _ _ k), D.names.2.1 ▸ List.idxOf_lt_length_of_mem (D.names.2.2.2 _ _ k)⟩
  have old {b : ℕ} (k : b < v.2.1.2.1.batches.length) (T) : (v.2.1.2.1.batches ++ [T])[b]? = v.2.1.2.1.batches[b]? :=
    List.getElem?_append_left k
  have keep {b : ℕ} {T} (k : v.2.1.2.1.batches[b]? = some T) (T') : (v.2.1.2.1.batches ++ [T'])[b]? = some T :=
    (old (List.getElem?_eq_some_iff.1 k).1 T').trans k
  have cases' {b : ℕ} {T T'} (k : (v.2.1.2.1.batches ++ [T'])[b]? = some T) :
      v.2.1.2.1.batches[b]? = some T ∨ (b = v.2.1.2.1.batches.length ∧ T = T') := by
    rcases lt_or_ge b v.2.1.2.1.batches.length with l | l
    · exact Or.inl ((old l T').symm.trans k)
    · rw [List.getElem?_append_right l, List.getElem?_singleton] at k
      split_ifs at k with z
      exact Or.inr ⟨by omega, (Option.some.inj k).symm⟩
  have num : numberOf (h := h) (v.1.names ++ [x]) u.2.2.1.desk = numberOf (h := h) v.1.names u.2.2.1.desk := by
    funext rid
    unfold numberOf
    cases k : u.2.2.1.desk.state.1.records rid with
    | none => rfl
    | some B => exact congrArg some (rec' k).1
  have nb (l : G.H) : Clerk.number { v.1 with names := v.1.names ++ [x] } l = v.1.number l := by
    funext n
    unfold Clerk.number
    cases k : (v.1.books l)[n]? with
    | none => rfl
    | some B' =>
      obtain ⟨B, hB, hx, -⟩ := forall₂_right (R.party l).books k
      exact idx (hx ▸ (number_eq R hB).2)
  refine { R with
    desks := { D with names := ⟨?_, ?_, ?_, ?_⟩, request := ?_, stage := ?_, blank := ?_, count := ?_, offers := ?_, carried := ?_, values := ?_ }
    party := fun l => ?_, named := fun rid B g y k1 k2 => ?_ }
  · exact List.nodup_append.2 ⟨D.names.1, List.nodup_singleton x, fun z hz y hy => by
      rw [List.mem_singleton.1 hy]; rintro rfl; exact hx hz⟩
  · simp only [List.length_append, D.names.2.1]; rfl
  · simp only [List.map_append, D.names.2.2.1]; rfl
  · exact fun rid B k => List.mem_append_left _ (D.names.2.2.2 rid B k)
  · intro b y k
    dsimp only at k ⊢
    rw [num]
    rcases lt_or_ge b v.1.names.length with l | l
    · obtain ⟨T, hT, q⟩ := D.request b y ((List.getElem?_append_left l).symm.trans k)
      exact ⟨T, keep hT _, q⟩
    · rw [List.getElem?_append_right l, List.getElem?_singleton] at k
      split_ifs at k with z
      have hb : b = v.2.1.2.1.batches.length := by rw [D.names.2.1]; omega
      cases k
      refine ⟨⟨r, false, false, false⟩, by rw [hb]; exact List.getElem?_concat_length, ?_⟩
      rw [List.idxOf_eq_length hx, ← D.names.2.1, ← hb] at e
      exact request_mono (number_le R i) e
  · intro b T k
    dsimp only at k ⊢
    rw [num]
    rcases cases' k with k | ⟨rfl, rfl⟩
    · obtain ⟨p1, p2, p3, p4⟩ := D.stage b T k
      exact ⟨p1, p2, p3, fun rid B q1 q2 => p4 rid B q1 ((rec' q1).1 ▸ q2)⟩
    · refine ⟨⟨fun q => absurd q (D.blank _ fun T hT => ?_).1, fun q => by cases q⟩, by simp, by simp, fun rid B q1 q2 => ?_⟩
      · simp at hT
      · have := rec' q1; omega
  · exact fun b k => D.blank b fun T hT => k T (keep hT _)
  · simpa only [List.filter_append, List.filter_cons, List.filter_nil, Bool.false_eq_true, if_false, List.append_nil] using D.count
  · intro g
    have := D.offers g
    cases k : u.2.2.1.desk.offers g with
    | none => rwa [k] at this
    | some y =>
      rw [k] at this
      obtain ⟨ht, B, hB, q⟩ := this
      exact ⟨ht, B, hB, by rw [(rec' hB).1]; exact q⟩
  · intro rid B T k1 k2
    dsimp only at k2 ⊢
    rw [(rec' k1).1] at k2 ⊢
    obtain ⟨p1, p2⟩ := D.carried rid B T k1 ((old (rec' k1).2 _).symm.trans k2)
    exact ⟨p1, fun n p q q1 q2 y hy h0 => let ⟨z1, T', hT', z2⟩ := p2 n p q q1 q2 y hy h0; ⟨z1, T', keep hT' _, z2⟩⟩
  · intro rid B T held gives k1 k2 k3
    dsimp only at k2 ⊢
    rw [(rec' k1).1] at k2 ⊢
    exact D.values rid B T held gives k1 ((old (rec' k1).2 _).symm.trans k2) k3
  · have P := R.party l
    refine { P with record := fun n B k => ?_, minds := ?_, tasks := ?_, ended := ?_ }
    · obtain ⟨p1, p2, ⟨T, hT, p3⟩, p4⟩ := P.record n B k
      rw [nb]
      exact ⟨p1, p2, ⟨T, keep hT _, p3⟩, p4⟩
    · rw [nb]; exact P.minds
    · rw [nb]; exact P.tasks
    · rw [nb]; exact P.ended
  · dsimp only
    rw [(rec' k1).1]
    exact R.named rid B g y k1 k2

/-- A join voids no offer if the holder may still join. -/
theorem voided_eq {j : (J a.2).E.H} {x : (J a.2).E.Name} {y : (J a.2).E.Request} (ht : Taken u.2.2.1 j x y)
    (hx : x ∈ v.1.names) : voided v.2.1.1 (v.1.names.idxOf x) = v.2.1.1 := by
  have : (fun g => (v.2.1.1.offers g).filter (·.b ≠ v.1.names.idxOf x)) = v.2.1.1.offers := by
    funext g'
    obtain ⟨g, rfl⟩ := (J a.2).digest.surjective g'
    have := R.desks.offers g
    cases k : u.2.2.1.desk.offers g with
    | none => rw [k] at this; rw [this]; rfl
    | some z =>
      rw [k] at this
      obtain ⟨-, B, hB, q, -⟩ := this
      obtain ⟨-, B', hB', hj⟩ := R.tidy.offers g z k
      cases (show some B = some B' from hB.symm.trans hB')
      rw [q]
      refine Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true fun e => ?_⟩
      exact (not_joined R.tidy ht hB ((List.idxOf_inj (R.desks.names.2.2.2 _ _ hB)).1 e)).2 hj
  simp only [voided, this]
end ExactSeeds.Robust.Join.Proof.Start
