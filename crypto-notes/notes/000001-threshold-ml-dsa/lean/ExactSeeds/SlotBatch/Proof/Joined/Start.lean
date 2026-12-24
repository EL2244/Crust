import ExactSeeds.SlotBatch.Proof.Joined.StartSelf
/-! # The start of a batch keeps the two games side by side -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Protocol (Local partsOf)

namespace Start
theorem coupled_point {α β : Type} {P : α → β → Prop} {x : α} {p : PMF β} (k : ∀ b ∈ p.support, P x b) :
    Coupled P 1 0 (.pure x) p :=
  .of_joint (p.map (x, ·)) (by rw [PMF.map_comp]; exact PMF.map_const _ _) (by rw [PMF.map_comp]; exact PMF.map_id _)
    fun c hc => by obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; exact k b hb
theorem coupled_twice {α β γ δ : Type} {P : α → β → Prop} (p : PMF γ) (q : PMF δ) (f : γ → δ → α) (g : γ → δ → β)
    (k : ∀ c ∈ p.support, ∀ d ∈ q.support, P (f c d) (g c d)) :
    Coupled P 1 0 (p.bind fun c => q.map (f c)) (p.bind fun c => q.map (g c)) :=
  .of_joint (p.bind fun c => q.map fun d => (f c d, g c d)) (by simp only [PMF.map_bind, PMF.map_comp]; rfl)
    (by simp only [PMF.map_bind, PMF.map_comp]; rfl) fun z hz => by
      obtain ⟨c, hc, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      exact k c hc d hd

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {C : Finset G.H}
  {a : Rho × Mat} {s : Pair} {u : Left J h a} {v : Right J h a} (R : Rel H C s u v) {i : G.H} {x : (J a.2).E.Name}
include R

theorem taken_iff (j y) : Taken v.1.inner j x y ↔ Taken u.2.2.1 j x y :=
  and_congr_right fun _ => hollow_takes R.desks.same.2.2.2.2.2 j y
theorem known_of_books (l : G.H) (k : (u.1.party l).books ≠ []) : u.1.known ≠ none := by
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ k
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hB
  obtain ⟨-, ⟨Z, hZ, -⟩, -⟩ := (R.party l).record n B hn
  intro e
  exact R.desks.known.2.1 (R.tidy.named _ _ hZ).2.2.1 (by rw [R.known, e]; rfl)
/-- The ideal game holds the request of an input that has a number. -/
theorem batch_named (hx : x ∈ v.1.names) {r : BatchReq Γ.N}
    (e : (J a.2).request x (u.1.party i).books.length (byName (u.1.party i).books) = some r) :
    ∃ T, v.2.1.2.batches[v.1.names.idxOf x]? = some T ∧ T.req = onBatch (numbers u v i x) r := by
  obtain ⟨T, hT, q⟩ := R.desks.request _ x (List.getElem?_idxOf hx)
  have e' := request_numbers R (i := i) (x := x)
  rw [e] at e'
  exact ⟨T, hT, Option.some.inj (q.symm.trans (request_mono (number_le R i) e'))⟩
theorem holds_named (hx : x ∈ v.1.names) {r : BatchReq Γ.N}
    (e : (J a.2).request x (u.1.party i).books.length (byName (u.1.party i).books) = some r) :
    Holds (numbers u v i x) ((u.1.party i).mem.reqs ++ [r]) v.2.1.2 := by
  intro b r' hb
  have hl : (u.1.party i).mem.reqs.length = (u.1.party i).books.length := List.length_map ..
  rcases lt_or_ge b (u.1.party i).books.length with l | l
  · rw [List.getElem?_append_left (hl ▸ l)] at hb
    simp only [Party.mem, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, Option.some.injEq] at hb
    subst hb
    have hB := List.getElem?_eq_getElem l
    obtain ⟨-, -, ⟨T, hT, q⟩, -⟩ := (R.party i).record b _ hB
    refine ⟨⟨T, by rw [numbers_lt l]; exact hT, q.trans (onBatch_congr (fun _ => numbers_lt) ?_).symm⟩,
      parts_le (R.party i).usable hB⟩
    exact parts_lt (R.party i).usable (List.getElem_mem l)
  · rw [List.getElem?_append_right (hl ▸ l), List.getElem?_singleton] at hb
    split_ifs at hb with z
    cases hb
    have hb : b = (u.1.party i).books.length := by omega
    subst hb
    refine ⟨numbers_self (u := u) (v := v) (i := i) (x := x) ▸ batch_named R hx e, fun q hq => ?_⟩
    obtain ⟨o, -, -, hl⟩ := request_eq_some.1 e
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hq
    obtain ⟨p, -, n1, n2⟩ := forall₂_right hl hn
    have key {p q : Name} (e : nameIn o (u.1.party i).books.length (byName (u.1.party i).books) p = some q) :
        q.1 ≤ (u.1.party i).books.length := by
      by_cases h0 : p.1 = 0
      · rw [nameIn, if_pos h0] at e; cases e; exact le_rfl
      · exact (carried_source R h0 e).1.le
    exact ⟨key n1, key n2⟩

theorem rel_joined {k : ℕ} (S : Set J C a k) (MS : MarksStay) (E : Rho → Mat) (hid : G.Streams) {y : (J a.2).E.Request}
    (ht : Taken u.2.2.1 ((J a.2).holder i) x y) {rid : (J a.2).E.Dg} (f : Free u.2.2.1.desk.state.1 ((J a.2).holder i) x y rid)
    (hr : rid ∈ (nameLaw u.2.2.1.desk.table x).support) (hx : x ∈ v.1.names) (hi : i ∉ C) {r : BatchReq Γ.N}
    (e : (J a.2).request x (u.1.party i).books.length (byName (u.1.party i).books) = some r)
    (free : ∀ k, ∀ z ∈ partsOf r k, z.1 ≠ (u.1.party i).books.length → (u.1.party i).mind.hold k z = .free) {p' : Local Γ.N}
    (M : Minds (numbers u v i x) ((u.1.party i).books.length + 1) (joins (u.1.party i).mind (u.1.party i).books.length r) p')
    (U : Usable ((joinedState u.1 i x rid r).party i)) (sim : (J a.2).E.Sim) {φ : Flags (J a.2)}
    (t : Tidy (h := h a.2) ⟨sim, u.2.2.1.pages, deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid⟩ φ) :
    Rel H C s (joinedState u.1 i x rid r, u.2.1, ⟨sim, u.2.2.1.pages, deskAfter u.2.2.1.desk ((J a.2).holder i) x y rid⟩, φ)
      (joinedClerk v.1 i x rid (onBatch (numbers u v i x) r)
        ⟨sim, v.1.inner.pages, deskAfter v.1.inner.desk ((J a.2).holder i) x y rid⟩,
        (v.2.1.1, { v.2.1.2 with party := update v.2.1.2.party i p' }), v.2.2.1, ()) := by
  obtain ⟨T, hT, q⟩ := batch_named R hx e
  have nm : namesWith v.1.names x = v.1.names := if_pos hx
  have other {l : G.H} (hl : l ≠ i) : (joinedState u.1 i x rid r).party l = u.1.party l := update_of_ne hl ..
  have self : (joinedState u.1 i x rid r).party i = _ := update_self ..
  have grows : Grows u.1 (joinedState u.1 i x rid r) := by
    refine ⟨fun _ => rfl, fun l n B hB => ?_, fun l z hz => ⟨z, ?_, rfl, fun _ => rfl, id⟩⟩
    · refine ⟨B, ?_, rfl, rfl, fun _ => rfl⟩
      by_cases hl : l = i
      · subst hl; rw [self]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hB).1).trans hB
      · rwa [other hl]
    · by_cases hl : l = i
      · subst hl; rw [self]; exact hz
      · rwa [other hl]
  have marks := (MS _ _ J h H E C 0 a s hid k S _ _ grows).2 fun l => ⟨(R.party l).usable, R.closed l, known_of_books R l⟩
  refine ⟨R.tape, t, desks_joined R ht f hr hx S.batches e free (fun _ => numbers_lt (x := x)) (fun T' hT' => ?_) sim
      (joinedClerk v.1 i x rid _ _) ⟨rfl, nm, rfl⟩ _,
    R.known, fun l => ?_, R.key, fun z B g w k1 k2 => ?_, fun l => ?_, fun l => ?_, fun m hm => marks.1 m (R.signed m hm),
    fun z hz => marks.2 _ _ (R.given z hz)⟩
  · cases hT.symm.trans hT'; exact q
  · by_cases hl : l = i
    · subst hl; exact beside_self R ht f hx hi ⟨T, hT, q⟩ _ M U
    · show Beside C _ _ _ _ l ((joinedState u.1 i x rid r).party l)
      rw [other hl]
      exact beside_other R ht f hl (joinedClerk v.1 i x rid _ _) ⟨nm, rfl, update_of_ne hl .., update_of_ne hl ..⟩ _
  · show _ ∧ _
    simp only [joinedClerk, nm]
    rcases after_new f k1 with ⟨B₀, hB₀, rfl⟩ | ⟨-, -, rfl⟩
    · exact R.named z B₀ g w hB₀ k2
    · cases k2
  · show Closed H a s ((joinedState u.1 i x rid r).party l)
    by_cases hl : l = i
    · subst hl; rw [self]; exact R.closed l
    · rw [other hl]; exact R.closed l
  · refine ⟨?_, (R.walked l).2⟩
    show ∀ o ∈ ((joinedState u.1 i x rid r).party l).sights, _
    by_cases hl : l = i
    · subst hl; rw [self]; exact (R.walked l).1
    · rw [other hl]; exact (R.walked l).1
end Start
open Start

theorem stepStart_of (JR : JoinRenamed) (US : UsableStays) (MS : MarksStay) (TS : TidyStays) : StepStart := by
  intro Γ G J h H E C cap a s hid k S c u v pick R _
  rcases c with _ | c
  · exact pick.elim
  cases c <;> try exact pick.elim
  rename_i i x
  have e' := request_numbers R (i := i) (x := x)
  cases e : (J a.2).request x (u.1.party i).books.length (byName (u.1.party i).books) with
  | none =>
    rw [left_none H C s hid e, right_none H E C cap s hid (e'.trans (by rw [e]; rfl))]
    exact .pure (Or.inr ⟨rfl, R⟩)
  | some r =>
    rw [e, Option.map_some] at e'
    have hl : (u.1.party i).mem.reqs.length = (u.1.party i).books.length := List.length_map ..
    have rj := rules_join (J := J a.2) H C a s i (u.1.party i).mem.reqs r (u.1.party i).mind
    rw [hl] at rj
    by_cases ht : ∃ y, Taken u.2.2.1 ((J a.2).holder i) x y
    swap
    · rw [right_untaken H E C cap s hid e' fun y k => ht ⟨y, (taken_iff R _ y).1 k⟩]
      rcases rj with rj | ⟨rj, -⟩
      · rw [left_refused H C s hid e rj]; exact .pure (Or.inr ⟨rfl, R⟩)
      · rw [left_untaken H C s hid e rj fun y k => ht ⟨y, k⟩]; exact .pure (Or.inr ⟨rfl, R⟩)
    obtain ⟨y, ht⟩ := ht
    have R₁ := rel_named R e'
    have hx : x ∈ namesWith v.1.names x := by unfold namesWith; split_ifs with k <;> simp [k]
    have hi : (namesWith v.1.names x).idxOf x = v.1.names.idxOf x := by
      unfold namesWith; split_ifs with k
      · rfl
      · rw [List.idxOf_append_of_notMem k, List.idxOf_eq_length k]; simp
    set v₁ : Right J h a := ({ v.1 with names := namesWith v.1.names x }, idealWith v.1.names x (onBatch (numbers u v i x) r) v.2.1,
      v.2.2.1, ()) with hv
    have hn : numbers u v₁ i x = numbers u v i x := by
      funext b
      rcases lt_trichotomy b (u.1.party i).books.length with l | rfl | l
      · have hB := List.getElem?_eq_getElem l
        rw [numbers_lt l, numbers_lt l, (number_eq R hB).1, (number_eq R₁ hB).1]
        show (namesWith v.1.names x).idxOf _ = _
        unfold namesWith; split_ifs
        exacts [rfl, List.idxOf_append_of_mem (number_eq R hB).2]
      · rw [numbers_self, numbers_self]; exact hi
      · have := (R.party i).books.length_eq
        simp only [numbers, update_of_ne l.ne', Clerk.number]
        rw [List.getElem?_eq_none (l := v.1.books i) (by omega)]; rfl
    obtain ⟨o, p', o', st', j1, j2, j3⟩ := JR Γ G (J a.2) (rule J h) H C cap a s (Empty ⊕ G.Hash)
      (Two (fun _ => Unit) Engine.Hash.Ans) (numbers u v₁ i x) (u.1.party i).mem.reqs i r (u.1.party i).mind v₁.2.1.2
      (hl ▸ minds_congr (fun _ => numbers_lt) (R₁.party i).minds) (holds_named R₁ hx e)
      (by rw [hl, numbers_self]; exact fun b l => numbers_lt (u := u) (v := v₁) (x := x) l ▸ number_new R₁ ht l)
    rw [hl] at j1 j2 j3
    rw [numbers_self, show v₁.1.names.idxOf x = v.1.names.idxOf x from hi] at j2
    have vd : voided v₁.2.1.1 (v.1.names.idxOf x) = v₁.2.1.1 := hi ▸ voided_eq R₁ ht hx
    rw [right_taken H E C cap s hid e' ((taken_iff R _ y).2 ht) j2 (j3.imp (·.2.1) (·.2.1))]
    rcases j3 with ⟨rfl, rfl, M, -, hs⟩ | ⟨rfl, rfl, rfl⟩
    · rcases rj with rj | ⟨rj, hc, free⟩
      · cases j1.symm.trans rj
      cases j1.symm.trans rj
      have lt := left_taken (h := h) H C s hid e rj ht
      have usable : ∀ z ∈ (left J h H C a s hid (.inr (.start i x)) u).support, ∀ l, Usable (z.2.1.party l) := fun z hz => by
        obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
        refine lawWith_leaves (US Γ G (J a.2) H C a s _ a.2 k _ u.1 S.batches
          (fun l => ⟨(R.party l).usable, _, _, (R.party l).minds⟩) fun l hl => ?_) _ w hw
        by_contra hb
        obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ hb
        obtain ⟨n, hn⟩ := List.getElem?_of_mem hB
        exact ((R.party l).record n B hn).1 hl
      rw [lt] at usable
      rw [lt, R.desks.same.2.2.1]
      refine coupled_twice _ _ _ _ fun rid hr m hm => ?_
      have tidy := (TS Γ G (J a.2) (h a.2) a.2 C k S.batches (.start ((J a.2).holder i) x ()) u.2.2 _ (by
        rw [law_watch_taken ht]
        exact (PMF.mem_support_bind_iff _ _ _).2 ⟨rid, hr, (PMF.mem_support_map_iff _ _ _).2 ⟨m, hm, rfl⟩⟩)).2.2 R.tidy
      have U := usable _ ((PMF.mem_support_bind_iff _ _ _).2 ⟨rid, hr, (PMF.mem_support_map_iff _ _ _).2 ⟨m, hm, rfl⟩⟩) i
      by_cases f : Free u.2.2.1.desk.state.1 ((J a.2).holder i) x y rid
      · have f' := (hollow_free R.desks.same.2.2.2.2.2 _ x y rid).2 f
        have cnt : v.1.inner.desk.state.1.count = u.2.2.1.desk.state.1.count :=
          (congrArg SeedEngine.Setting.Func.count R.desks.same.2.2.2.2.2 :)
        simp only [innerAfter, if_pos f, if_pos f', Option.elim_some, if_true, R.desks.same.1, cnt] at tidy U ⊢
        rcases tidy with t | t | ⟨t, -⟩
        · exact Or.inl (Or.inl t)
        · exact Or.inl (Or.inr (Or.inl t))
        · refine Or.inr ⟨trivial, ?_⟩
          have jc (r w) : joinedClerk v₁.1 i x rid r w = joinedClerk v.1 i x rid r w := by
            have nm : namesWith v₁.1.names x = namesWith v.1.names x := if_pos hx
            simp only [joinedClerk, nm]; rfl
          have := rel_joined R₁ S MS E hid ht f hr hx hc e free M U _ t
          rw [hn, jc] at this
          rw [vd, hs]
          exact this
      · simp only [innerAfter, if_neg f, Option.elim_none]
        exact Or.inl (Or.inl (clash_of_not_free R.tidy ht hr f))
    · rcases rj with rj | ⟨rj, -⟩
      swap
      · cases j1.symm.trans rj
      rw [left_refused H C s hid e rj]
      refine coupled_point fun z hz => Or.inr ?_
      obtain ⟨rid, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      obtain ⟨m, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      dsimp only
      rcases (innerAfter v.1.inner ((J a.2).holder i) x y rid m).1 with _ | q
      · exact ⟨rfl, R⟩
      · simp only [Option.elim_some, reduceCtorEq, if_false]
        rw [vd]
        exact ⟨trivial, R₁⟩
end ExactSeeds.SlotBatch.Joined.Proof
