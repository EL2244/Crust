import ExactSeeds.Robust.Proof.Join.StartSelf
/-! # The two games after a party has joined a batch -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Protocol (partsOf)

namespace Start
theorem coupled_point {α β : Type} {P : α → β → Prop} {x : α} {p : PMF β} (k : ∀ b ∈ p.support, P x b) :
    Coupled P 1 0 (.pure x) p :=
  .of_joint (p.map (x, ·)) (by rw [PMF.map_comp]; exact PMF.map_const _ _) (by rw [PMF.map_comp]; exact PMF.map_id _)
    fun c hc => by obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; exact k b hb
theorem coupled_twice {α β γ δ : Type} {P : α → β → Prop} (p : PMF γ) (q : γ → PMF δ) (f : γ → δ → α) (g : γ → δ → β)
    (k : ∀ c ∈ p.support, ∀ d ∈ (q c).support, P (f c d) (g c d)) :
    Coupled P 1 0 (p.bind fun c => (q c).map (f c)) (p.bind fun c => (q c).map (g c)) :=
  .of_joint (p.bind fun c => (q c).map fun d => (f c d, g c d)) (by simp only [PMF.map_bind, PMF.map_comp]; rfl)
    (by simp only [PMF.map_bind, PMF.map_comp]; rfl) fun z hz => by
      obtain ⟨c, hc, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      exact k c hc d hd

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {a : Rho × Mat} {s : Pair} {u : Left J h a} {v : Right J h a} (R : Rel H s u v) {i : G.H} {x : (J a.2).E.Name}
include R

theorem taken_iff (j y) : Taken v.1.inner j x y ↔ Taken u.2.2.1 j x y :=
  and_congr_right fun _ => hollow_takes R.desks.same.2.2.2.2.2.2 j y
theorem known_of_books (l : G.H) (k : (u.1.st.party l).books ≠ []) : u.1.st.known ≠ none := by
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ k
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hB
  obtain ⟨-, ⟨Z, hZ, -⟩, -⟩ := (R.party l).record n B hn
  intro e
  exact R.desks.known.2.1 (R.tidy.named _ _ hZ).2.2.1 (by rw [R.known.1, e]; rfl)
/-- The ideal game holds the request of an input that has a number. -/
theorem batch_named (hx : x ∈ v.1.names) {r : BatchReq Γ.N}
    (e : (J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books) = some r) :
    ∃ T, v.2.1.2.1.batches[v.1.names.idxOf x]? = some T ∧ T.req = onBatch (numbers u v i x) r := by
  obtain ⟨T, hT, q⟩ := R.desks.request _ x (List.getElem?_idxOf hx)
  have e' := request_numbers R (i := i) (x := x)
  rw [e] at e'
  exact ⟨T, hT, Option.some.inj (q.symm.trans (request_mono (number_le R i) e'))⟩
theorem holds_named (hx : x ∈ v.1.names) {r : BatchReq Γ.N}
    (e : (J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books) = some r) :
    Stands (numbers u v i x) ((u.1.st.party i).books.map (·.req) ++ [r]) v.2.1.2.1 := by
  intro b r' hb
  have hl : ((u.1.st.party i).books.map (·.req)).length = (u.1.st.party i).books.length := List.length_map ..
  rcases lt_or_ge b (u.1.st.party i).books.length with l | l
  · rw [List.getElem?_append_left (hl ▸ l)] at hb
    simp only [List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, Option.some.injEq] at hb
    subst hb
    have hB := List.getElem?_eq_getElem l
    obtain ⟨-, -, ⟨T, hT, q⟩, -⟩ := (R.party i).record b _ hB
    refine ⟨⟨T, by rw [numbers_lt l]; exact hT, q.trans (onBatch_congr (fun _ => numbers_lt) ?_).symm⟩,
      parts_le (R.party i).usable hB⟩
    exact parts_lt (R.party i).usable (List.getElem_mem l)
  · rw [List.getElem?_append_right (hl ▸ l), List.getElem?_singleton] at hb
    split_ifs at hb with z
    cases hb
    have hb : b = (u.1.st.party i).books.length := by omega
    subst hb
    refine ⟨numbers_self (u := u) (v := v) (i := i) (x := x) ▸ batch_named R hx e, fun q hq => ?_⟩
    obtain ⟨o, -, -, hl⟩ := request_eq_some.1 e
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hq
    obtain ⟨p, -, n1, n2⟩ := forall₂_right hl hn
    have key {p q : Name} (e : nameIn o (u.1.st.party i).books.length (byName (u.1.st.party i).books) p = some q) :
        q.1 ≤ (u.1.st.party i).books.length := by
      by_cases h0 : p.1 = 0
      · rw [nameIn, if_pos h0] at e; cases e; exact le_rfl
      · exact (carried_source R h0 e).1.le
    exact ⟨key n1, key n2⟩

theorem rel_joined (S : (J a.2).Fits a.2) (S' : G.Fits) (MS : MarksStay) (E : Rho → Mat) (hid : G.Streams) {y : (J a.2).E.Request}
    (ht : Taken u.2.2.1 ((J a.2).holder i) x y) {rid : (J a.2).E.Dg} (f : Free u.2.2.1.desk.state.1 ((J a.2).holder i) x y rid)
    (hr : rid ∈ (nameLaw u.2.2.1.desk.table x).support) (hx : x ∈ v.1.names) (hi : i ∉ G.corrupt) {r : BatchReq Γ.N}
    (e : (J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books) = some r)
    (free : ∀ k, ∀ z ∈ partsOf r k, z.1 ≠ (u.1.st.party i).books.length → (u.1.st.party i).mind.hold k z = .free) {p' : Local Γ}
    (M : Minds (numbers u v i x) ((u.1.st.party i).books.length + 1) (joins (u.1.st.party i).mind (u.1.st.party i).books.length r) p')
    (U : Usable ((joinedState u.1.st i x rid r).party i)) (sim tape) {φ : Flags (J a.2)}
    (t : Tidy (h := h a.2) ⟨sim, u.2.2.1.pages, deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid, tape⟩ φ) :
    Rel H s ({ u.1 with st := joinedState u.1.st i x rid r }, u.2.1,
        ⟨sim, u.2.2.1.pages, deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid, tape⟩, φ)
      (joinedClerk v.1 i x rid r ⟨sim, v.1.inner.pages, deskAfter v.1.inner.desk ((J a.2).holder i) x y rid, tape⟩,
        (v.2.1.1, { v.2.1.2.1 with party := update v.2.1.2.1.party i p' }, v.2.1.2.2), v.2.2.1, ()) := by
  obtain ⟨T, hT, q⟩ := batch_named R hx e
  have nm : namesWith v.1.names x = v.1.names := if_pos hx
  have other {l : G.H} (hl : l ≠ i) : (joinedState u.1.st i x rid r).party l = u.1.st.party l := update_of_ne hl ..
  have self : (joinedState u.1.st i x rid r).party i = _ := update_self ..
  have grows : Grows u.1.st (joinedState u.1.st i x rid r) := by
    refine ⟨fun _ => rfl, fun l n B hB => ?_, fun l z hz => ⟨z, ?_, rfl, fun _ => rfl⟩⟩
    · refine ⟨B, ?_, rfl, rfl, fun _ => rfl⟩
      by_cases hl : l = i
      · subst hl; rw [self]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hB).1).trans hB
      · rwa [other hl]
    · by_cases hl : l = i
      · subst hl; rw [self]; exact hz
      · rwa [other hl]
  have notes (l : G.H) : ((joinedState u.1.st i x rid r).party l).notes = (u.1.st.party l).notes := by
    by_cases hl : l = i
    · subst hl; rw [self]
    · rw [other hl]
  have marks := (MS _ _ J h H E 0 a s hid S S' _ _ grows).2 fun l => ⟨(R.party l).usable, R.closed l, known_of_books R l⟩
  refine { R with
    tidy := t
    desks := desks_joined R ht f hr hx S e free (fun _ => numbers_lt (x := x)) (fun T' hT' => ?_) sim tape
      (joinedClerk v.1 i x rid _ _) ⟨rfl, nm, rfl⟩ _
    party := fun l => ?_, named := fun z B g w k1 k2 => ?_, closed := fun l => ?_
    walked := fun l au => ⟨notes l ▸ (R.walked l au).1, (R.walked l au).2⟩
    signed := fun m hm => marks.1 m (R.signed m hm), given := fun z hz => marks.2 _ _ (R.given z hz)
    shut := fun l => ⟨notes l ▸ (R.shut l).1, (R.shut l).2⟩ }
  · cases hT.symm.trans hT'; exact q
  · by_cases hl : l = i
    · subst hl; exact beside_self R ht f hx hi ⟨T, hT, q⟩ _ M U
    · show Beside _ _ _ l ((joinedState u.1.st i x rid r).party l)
      rw [other hl]
      exact beside_other R ht f hl (joinedClerk v.1 i x rid _ _) ⟨nm, rfl, update_of_ne hl .., update_of_ne hl .., rfl⟩ _
  · show _ ∧ _
    simp only [joinedClerk, nm]
    rcases after_new f k1 with ⟨B₀, hB₀, rfl⟩ | ⟨-, -, rfl⟩
    · exact R.named z B₀ g w hB₀ k2
    · cases k2
  · show Closed H a s ((joinedState u.1.st i x rid r).party l)
    by_cases hl : l = i
    · subst hl; rw [self]; exact R.closed l
    · rw [other hl]; exact R.closed l
end Start
end ExactSeeds.Robust.Join.Proof
