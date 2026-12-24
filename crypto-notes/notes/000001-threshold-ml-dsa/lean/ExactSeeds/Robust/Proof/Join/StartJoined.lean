import ExactSeeds.Robust.Proof.Join.StartCarried
/-! # The two games stay side by side when a party joins a batch -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Start
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Protocol (partsOf)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out}
  {a : Rho × Mat} {s : Pair} {u : Left J h a} {v : Right J h a} (R : Rel H s u v) {i : G.H} {x : (J a.2).E.Name}
  {y : (J a.2).E.Request} (ht : Taken u.2.2.1 ((J a.2).holder i) x y)
include R ht

/-- The party has no batch with this input, so the number of the input is new to it. -/
theorem number_new {n : ℕ} (hn : n < (u.1.st.party i).books.length) : v.1.number i n ≠ v.1.names.idxOf x := by
  intro e
  have hB := List.getElem?_eq_getElem hn
  obtain ⟨e1, e2⟩ := number_eq R hB
  obtain ⟨-, ⟨Z, hZ, hz, hp⟩, -⟩ := (R.party i).record n _ hB
  exact hp (not_joined R.tidy ht hZ (hz.trans ((List.idxOf_inj e2).1 (e1.symm.trans e)))).1

variable {rid : (J a.2).E.Dg} (f : Free u.2.2.1.desk.state.1 ((J a.2).holder i) x y rid)
  (hr : rid ∈ (nameLaw u.2.2.1.desk.table x).support) (hx : x ∈ v.1.names)
include f hr hx
/-- A name with no record has no values, and the batch of its input has not gone on. -/
theorem new_name (hn : u.2.2.1.desk.state.1.records rid = none) : u.2.2.1.desk.went rid = none ∧ u.2.2.1.desk.state.2 rid = none ∧
    ∀ T ∈ v.2.1.2.1.batches[v.1.names.idxOf x]?, T.going = false := by
  have hw : u.2.2.1.desk.went rid = none := by
    cases k : u.2.2.1.desk.went rid with
    | none => rfl
    | some g =>
      obtain ⟨z, hz, rfl⟩ := (R.tidy.went rid).2 g k
      obtain ⟨-, B, hB, -⟩ := R.tidy.offers g z hz
      rw [hn] at hB; cases hB
  refine ⟨hw, (R.tidy.went rid).1.1 hw, fun T hT => ?_⟩
  by_contra hg
  obtain ⟨r, e⟩ := (R.desks.stage _ T hT).2.2.1 (by simpa using hg)
  obtain ⟨B, hB, e⟩ := Option.map_eq_some_iff.1 e
  have ex : B.x = x := (List.idxOf_inj (R.desks.names.2.2.2 _ _ hB)).1 e
  have h1 := (R.tidy.named r B hB).1
  rw [ex] at h1
  have : rid = r := by simpa [nameLaw, h1] using hr
  rw [this, hB] at hn; cases hn

theorem desks_joined (F : (J a.2).Fits a.2) {r : BatchReq Γ.N}
    (e : (J a.2).request x (u.1.st.party i).books.length (byName (u.1.st.party i).books) = some r)
    (free : ∀ k, ∀ z ∈ partsOf r k, z.1 ≠ (u.1.st.party i).books.length → (u.1.st.party i).mind.hold k z = .free)
    {φ : ℕ → ℕ} (hφ : ∀ b < (u.1.st.party i).books.length, φ b = v.1.number i b)
    (hT : ∀ T ∈ v.2.1.2.1.batches[v.1.names.idxOf x]?, T.req = onBatch φ r) (sim tape) (k' : Clerk J h a.2)
    (hk : k'.inner = ⟨sim, v.1.inner.pages, deskAfter v.1.inner.desk ((J a.2).holder i) x y rid, tape⟩ ∧ k'.names = v.1.names ∧
      k'.known = v.1.known) (party : G.H → Local Γ) :
    Desks (J := J) (h := h) ⟨sim, u.2.2.1.pages, deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid, tape⟩ k'
      (v.2.1.1, { v.2.1.2.1 with party := party }, v.2.1.2.2) := by
  have D := R.desks
  obtain ⟨k1, k2, k3⟩ := hk
  have ks : k'.streams = v.1.streams := by rw [Clerk.streams, k3]; rfl
  have f' := (hollow_free D.same.2.2.2.2.2.2 _ x y rid).2 f
  have num (r m) (e : numberOf (h := h) v.1.names u.2.2.1.desk r = some m) :
      numberOf (h := h) v.1.names (deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid) r = some m := by
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [numberOf, after_old f hB, Option.map_some]
  refine ⟨?_, fun r => ?_, ⟨k2 ▸ D.names.1, k2 ▸ D.names.2.1, D.names.2.2.1, fun r B hB => ?_⟩, fun b z hz => ?_, fun b T hb => ?_,
    D.blank, D.count, ?_, fun g => ?_, fun r B T hB hb => ?_, fun r B T held gives hB hb hv => ?_⟩
  · rw [k1]
    refine ⟨rfl, D.same.2.1, rfl, ?_, D.same.2.2.2.2.1, D.same.2.2.2.2.2.1, ?_⟩
    · simp only [deskAfter, D.same.2.2.2.1]
    · simp only [after_state f, after_state f']
      exact hollow_entered D.same.2.2.2.2.2.2 ..
  · rw [k1]
    refine ⟨(D.held r).1, fun B hB hs => ?_⟩
    rcases after_new f hB with ⟨B₀, hB₀, rfl⟩ | ⟨-, -, rfl⟩
    · exact (D.held r).2 B₀ hB₀ hs
    · exact hs.elim
  · rw [k2]
    rcases after_new f hB with ⟨B₀, hB₀, rfl⟩ | ⟨-, -, rfl⟩
    · exact D.names.2.2.2 _ B₀ hB₀
    · exact hx
  · rw [k2] at hz ⊢
    obtain ⟨T, hT, q⟩ := D.request b z hz
    exact ⟨T, hT, request_mono num q⟩
  · rw [k2]
    obtain ⟨p1, p2, p3, p4⟩ := D.stage b T hb
    refine ⟨p1, p2, fun g => let ⟨r, e⟩ := p3 g; ⟨r, num _ _ e⟩, fun r B hB hn => ?_⟩
    rcases after_new f hB with ⟨B₀, hB₀, rfl⟩ | ⟨rfl, h0, rfl⟩
    · exact p4 r B₀ hB₀ hn
    · obtain ⟨n1, n2, n3⟩ := new_name R ht f hr hx h0
      have hb' : v.2.1.2.1.batches[v.1.names.idxOf x]? = some T := by rw [show v.1.names.idxOf x = b from hn]; exact hb
      have g := n3 T hb'
      refine ⟨⟨fun q => by simp [g] at q, fun q => absurd n2 q⟩, ⟨fun q => ?_, False.elim⟩, fun q => ?_, ?_⟩
      · simpa [g] using p2 (Or.inl q)
      · simpa [g] using p2 (Or.inr q)
      · rw [← hn]
        exact (D.blank _ n3).2.trans (congrArg (Option.map _) n1).symm
  · rw [k3, ks]
    exact ⟨D.known.1, fun q => D.known.2.1 (after_known f ▸ q), D.known.2.2⟩
  · have := D.offers g
    have eo : (deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid).offers = u.2.2.1.desk.offers := rfl
    dsimp only
    rw [eo]
    cases k : u.2.2.1.desk.offers g with
    | none => rwa [k] at this
    | some z =>
      rw [k] at this
      obtain ⟨ht, B, hB, q⟩ := this
      rw [k2, k3, ks]
      exact ⟨ht, _, after_old f hB, q⟩
  · rw [k2] at hb ⊢
    rcases after_new f hB with ⟨B₀, hB₀, rfl⟩ | ⟨rfl, h0, rfl⟩
    · exact D.carried r B₀ T hB₀ hb
    · have hq := hT T hb
      refine ⟨hq ▸ carIn_eq R F ht e free hφ _ rfl, fun n p q e1 e2 z hz h0 => ?_⟩
      obtain ⟨o, ho, -, hl⟩ := request_eq_some.1 e
      rw [order, ht.1, Option.bind_some] at ho
      simp only [newRecord, SlotBatch.Prep.Design.Picker.reading, ho, Option.elim_some] at e1
      obtain ⟨q₀, hq₀, n1, n2⟩ := forall₂_left hl e1
      simp only [hq, onBatch, List.getElem?_map, hq₀, Option.map_some, Option.some.injEq] at e2
      subst e2
      have key {p q : Name} (h0 : p.1 ≠ 0) (e : nameIn o (u.1.st.party i).books.length (byName (u.1.st.party i).books) p = some q) :
          φ q.1 ≠ v.1.names.idxOf x ∧ ∃ T' ∈ v.2.1.2.1.batches[φ q.1]?, T'.going = true := by
        obtain ⟨l1, -, B, Z, out, held, T', -, -, -, b4, -, -, b7, b8⟩ := carried_source R h0 e
        rw [hφ _ l1]
        exact ⟨number_new R ht l1, T', b4 ▸ b7, b8⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      exacts [key h0 n1, key h0 n2]
  · rw [k2] at hb ⊢
    rcases after_new f hB with ⟨B₀, hB₀, rfl⟩ | ⟨rfl, h0, rfl⟩
    · exact D.values r B₀ T held gives hB₀ hb hv
    · have := (new_name R ht f hr hx h0).2.1
      rw [show u.2.2.1.desk.state.2 r = some (held, gives) from hv] at this; cases this

omit hr hx in
/-- The other parties. -/
theorem beside_other {l : G.H} (hl : l ≠ i) (k' : Clerk J h a.2) (hk : k'.names = v.1.names ∧ k'.salts l = v.1.salts l ∧
    k'.books l = v.1.books l ∧ k'.waits l = v.1.waits l ∧ k'.notes l = v.1.notes l) (p' : Local Γ) :
    Beside (deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid) k'
      (v.2.1.1, { v.2.1.2.1 with party := update v.2.1.2.1.party i p' }, v.2.1.2.2) l (u.1.st.party l) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  have P := R.party l
  have nb : k'.number l = v.1.number l := by funext n; simp only [Clerk.number, k1, k3]
  have hj : (J a.2).holder l ≠ (J a.2).holder i := fun e => hl ((J a.2).holder.injective e)
  refine { P with
    salts := ⟨k2 ▸ P.salts.1, after_count f ▸ P.salts.2⟩, waits := k4 ▸ P.waits, books := k3 ▸ P.books, notes := k5 ▸ P.notes
    record := fun n B hB => ?_, joined := fun r Z hZ hp => ?_, minds := ?_, tasks := ?_, ended := ?_ }
  · obtain ⟨p1, ⟨Z, hZ, hz, hp⟩, p3, p4, p5, p6, p7⟩ := P.record n B hB
    rw [nb]
    refine ⟨p1, ⟨_, after_old f hZ, hz, ?_⟩, p3, after_runs f (fun e => hj e.1) p4, fun o ho => after_passed f (p5 o ho), ?_, p7⟩
    · dsimp only
      split_ifs
      · rwa [update_of_ne hj]
      · exact hp
    · rw [after_stand f fun e => hj e.1]; exact p6
  · rcases after_new f hZ with ⟨B₀, hB₀, rfl⟩ | ⟨rfl, -, rfl⟩
    · refine P.joined r B₀ hB₀ ?_
      dsimp only at hp
      split_ifs at hp
      · rwa [update_of_ne hj] at hp
      · exact hp
    · exact absurd (by simp only [newRecord, update_of_ne hj]) hp
  · rw [nb]; simp only [update_of_ne hl]; exact P.minds
  · rw [nb]; exact P.tasks
  · rw [nb]; exact P.ended
end ExactSeeds.Robust.Join.Proof.Start
