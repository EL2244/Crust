import ExactSeeds.SlotBatch.Proof.Joined.UsableSweep
/-! # All that a party may still use gave output -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Protocol (Local Item partsOf newOf MayJoin)
open ExactSeeds.Proof (leaves_mono joinAt startAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair} {i : G.H}
  {books books' : List J.Book} {p : J.Party}

/-- The books `books'` keep the inputs, requests and results of `books`. -/
def Longer (books books' : List J.Book) : Prop := ∀ (n : ℕ) (B : J.Book), books[n]? = some B →
  ∃ B', books'[n]? = some B' ∧ B'.x = B.x ∧ B'.req = B.req ∧ (B.out ≠ none → B'.out = B.out)
theorem Gave.mono {P x} (h : Gave books P x) (l : Longer books books') : Gave books' P x :=
  let ⟨B, e, o, ho, g⟩ := h
  let ⟨B', e', x, _, k⟩ := l _ B e
  ⟨B', e', o, (k (by simp [Option.mem_def.1 ho])).trans ho, x ▸ g⟩
theorem HasGate.mono {x} (h : HasGate books x) (l : Longer books books') : HasGate books' x :=
  let ⟨B, e, o, g⟩ := h
  let ⟨B', e', _, r, k⟩ := l _ B e
  ⟨B', e', k o ▸ o, r ▸ g⟩
theorem Whole.mono {x} (h : Whole books x) (l : Longer books books') : Whole books' x :=
  let ⟨g, B, e, q, hq, k, f⟩ := h
  let ⟨B', e', _, r, _⟩ := l _ B e
  ⟨g.mono l, B', e', q, r ▸ hq, k.mono l, f.mono l⟩
theorem Gave.lt {P x} (h : Gave books P x) : x.1 < books.length := let ⟨_, e, _⟩ := h; (List.getElem?_eq_some_iff.1 e).1

theorem holds_mono {c w t} (h : Setup.Holds books c w t) (l : Longer books books') : Setup.Holds books' c w t := by
  unfold Setup.Holds at h ⊢
  split at h
  · exact h
  · obtain ⟨B, e, o, ho, g⟩ := h
    obtain ⟨B', e', -, -, k⟩ := l _ B e
    exact ⟨B', e', o, (k (by simp [Option.mem_def.1 ho])).trans ho, g⟩
/-- A request stays admitted as the books grow. -/
theorem admits_mono {x : RunReq Γ.N} {z : G.Plan} (h : Admits books x z) (l : Longer books books') : Admits books' x z := by
  rintro c w t ⟨n, hn, g, hg, y, k⟩
  have hn : n < x.attempts.length := hn
  obtain ⟨B, e, -⟩ := h .two _ _ ⟨n, hn, g, hg, .top 0 0, rfl, rfl⟩
  simp only [Engine.Mem.first, List.getElem?_eq_getElem hn, Option.getD_some, Option.mem_def] at e
  obtain ⟨B', e', -, r, -⟩ := l _ B e
  refine holds_mono (h c w t ⟨n, hn, g, hg, y, ?_⟩) l
  simp only [Engine.Mem.first, Engine.Mem.tag, List.getElem?_eq_getElem hn, Option.bind_some, List.getElem?_map, e, e', r,
    Option.map_some] at k ⊢
  exact k
theorem Planned.mono {s} {q q' : Local Γ.N} (h : Planned books s q) (l : Longer books books')
    (r : ∀ u ∈ q'.runs, ∃ u' ∈ q.runs, u.req = u'.req) : Planned books' s q' :=
  ⟨fun o m y e => admits_mono (h.1 o m y e) l, fun u m =>
    let ⟨u', m', e⟩ := r u m
    e ▸ (h.2 u' m').imp fun _ k => admits_mono k l⟩

theorem Usable.acts (u : Usable p) {mind sights} (m : Fades (hints H a s) p.mind mind ∨ Opens C i p.mem.reqs p.mind mind)
    (t : Tied sights mind) (z : Planned p.books sights mind) : Usable { p with mind := mind, sights := sights } := by
  rcases m with f | ⟨r, -, may, small, rfl⟩
  · refine ⟨fun x => ⟨fun h => (u.items x).1 (f.hold _ _ h), fun h => (u.items x).2.1 (f.hold _ _ h),
      fun h => (u.items x).2.2.1 (f.hold _ _ h), fun h => (u.items x).2.2.2 (f.ready _ h)⟩, fun w hw => ?_, fun w hw => ?_,
      fun w hw e => ?_,
      u.carried, u.request, fun n B e j => u.waiting n B e (f.joined n j), t, z.1, z.2, fun w hw =>
        let ⟨n, e⟩ := List.getElem?_of_mem hw
        let ⟨w', e', q, _⟩ := f.runs n w e
        q ▸ u.gated w' (List.mem_of_getElem? e')⟩
    · obtain ⟨n, e⟩ := List.getElem?_of_mem hw
      obtain ⟨w', e', q, -⟩ := f.runs n w e
      exact q ▸ u.runs w' (List.mem_of_getElem? e')
    · obtain ⟨n, e⟩ := List.getElem?_of_mem hw
      obtain ⟨w', e', q, -⟩ := f.runs n w e
      exact q ▸ u.filled w' (List.mem_of_getElem? e')
    · obtain ⟨w', hw', e'⟩ := f.sent w hw e
      exact u.unsent w' hw' e'
  · obtain ⟨-, online, sub, card, filled, -, some, -, ready, free, -⟩ := may
    have gate (g) (hg : g ∈ r.gates) : HasGate p.books g := (u.items g).2.2.1 (by rw [show p.mind.hold .gate g = _ from free g hg]; simp)
    refine ⟨fun x => ⟨fun h => (u.items x).1 (by simpa [startAt] using h), fun h => (u.items x).2.1 (by simpa [startAt] using h),
      fun h => ?_, fun h => (u.items x).2.2.2 (by simp [startAt] at h; exact h.2)⟩, fun w hw => ?_, fun w hw => ?_,
      fun w hw e => ?_,
      u.carried, u.request, u.waiting, t, z.1, z.2,
      fun w hw => (List.mem_append.1 hw).elim (u.gated w) fun k => List.mem_singleton.1 k ▸ some⟩
    · by_cases c : x ∈ r.gates
      exacts [gate x c, (u.items x).2.2.1 (by simpa [startAt, c] using h)]
    · rcases List.mem_append.1 hw with k | k
      · exact u.runs w k
      · rw [List.mem_singleton.1 k]
        exact ⟨fun x hx => (u.items x).2.2.2 (ready x hx), gate, small, sub, card, online⟩
    · rcases List.mem_append.1 hw with k | k
      · exact u.filled w k
      · rw [List.mem_singleton.1 k]; exact filled
    · rcases List.mem_append.1 hw with k | k
      · exact u.unsent w k e
      · rw [List.mem_singleton.1 k] at e
        simp at e; exact e.1

theorem Usable.join (u : Usable p) {x r rid} (e : J.request x p.books.length (byName p.books) = some r)
    (may : MayJoin Γ (alone (p.mem.reqs ++ [r]) p.mind) i p.books.length r) :
    Usable { p with mind := joinAt p.mind p.books.length r, books := p.books ++ [⟨x, p.salts, rid, r, none⟩] } := by
  obtain ⟨-, card, -, -, parts⟩ := may
  have l : Longer p.books (p.books ++ [⟨x, p.salts, rid, r, none⟩]) := fun n B e =>
    ⟨B, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, rfl, rfl, fun _ => rfl⟩
  have free {k y} (m : y ∈ partsOf r k) (n : y.1 ≠ p.books.length) : p.mind.hold k y ≠ .gone := by
    have := (parts k).2 y m
    rw [if_neg n] at this
    rw [show p.mind.hold k y = _ from this.1]; simp
  have hold {k y} (h : (joinAt p.mind p.books.length r).hold k y ≠ .gone) : p.mind.hold k y ≠ .gone := by
    simp only [joinAt] at h
    split_ifs at h with c
    exacts [free c.1 c.2, h]
  have book {n : ℕ} {B} (h : (p.books ++ [⟨x, p.salts, rid, r, none⟩])[n]? = some B) :
      p.books[n]? = some B ∨ (n = p.books.length ∧ B = ⟨x, p.salts, rid, r, none⟩) := by
    rcases lt_or_ge n p.books.length with d | d
    · exact .inl ((List.getElem?_append_left d).symm.trans h)
    · rw [List.getElem?_append_right d] at h
      obtain ⟨z, h⟩ := List.getElem?_eq_some_iff.1 h
      exact .inr ⟨by simp at z; omega, by simpa using h.symm⟩
  have z := Planned.mono ⟨u.admits, u.planned⟩ l (q' := joinAt p.mind p.books.length r) fun w m => ⟨w, m, rfl⟩
  refine ⟨fun y => ⟨fun h => ((u.items y).1 (hold h)).mono l, fun h => ((u.items y).2.1 (hold h)).mono l,
    fun h => ((u.items y).2.2.1 (hold h)).mono l, fun h => ((u.items y).2.2.2 h).mono l⟩, fun w hw => ?_, u.filled, u.unsent,
    fun n B h => ?_, fun n B h => ?_, fun n B h j => ?_, u.sights, z.1, z.2, u.gated⟩
  · obtain ⟨x, y, z⟩ := u.runs w hw
    exact ⟨fun k hk => (x k hk).mono l, fun k hk => (y k hk).mono l, z⟩
  · rcases book h with h | ⟨rfl, rfl⟩
    · obtain ⟨x, y⟩ := u.carried n B h
      exact ⟨x, fun k hk => ⟨fun c => ((y k hk).1 c).imp_right (·.mono l), fun c => ((y k hk).2 c).imp_right (·.mono l)⟩⟩
    · refine ⟨card, fun y hy => ⟨fun c => ?_, fun c => ?_⟩⟩
      · have g := (u.items _).1 (free (k := .kept) (List.mem_map_of_mem hy) c)
        exact ⟨g.lt, g.mono l⟩
      · have g := (u.items _).2.1 (free (k := .fresh) (List.mem_map_of_mem hy) c)
        exact ⟨g.lt, g.mono l⟩
  · rcases book h with h | ⟨rfl, rfl⟩
    · exact u.request n B h
    · exact ⟨_, fun rid m hm => (List.findIdx?_eq_some_iff_getElem.1 hm).1, e⟩
  · rcases book h with h | ⟨rfl, rfl⟩
    · refine u.waiting n B h ?_
      rwa [show (joinAt p.mind p.books.length r).joined n = p.mind.joined n from
        update_of_ne (List.getElem?_eq_some_iff.1 h).1.ne ..] at j
    · rfl

theorem Usable.ends (u : Usable p) {b B} (out) (hi : i ∉ C) (w : p.mind.joined b = some true) (e : p.books[b]? = some B) :
    Usable { p with mind := ended C i p.mind b B out, books := p.books.set b { B with out := out } } := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have here : (p.books.set b { B with out := out })[b]? = some { B with out := out } := List.getElem?_set_self lt
  have l : Longer p.books (p.books.set b { B with out := out }) := fun n B' e' => by
    by_cases c : b = n
    · subst c
      obtain rfl := Option.some.inj (e.symm.trans e')
      exact ⟨_, here, rfl, rfl, fun k => (k (u.waiting _ _ e w)).elim⟩
    · exact ⟨B', (List.getElem?_set_ne c).trans e', rfl, rfl, fun _ => rfl⟩
  have book {n : ℕ} {B'} (h : (p.books.set b { B with out := out })[n]? = some B') :
      ∃ B₀, p.books[n]? = some B₀ ∧ B'.x = B₀.x ∧ B'.req = B₀.req ∧ (b ≠ n → B' = B₀) := by
    by_cases c : b = n
    · subst c
      obtain rfl := Option.some.inj (here.symm.trans h)
      exact ⟨B, e, rfl, rfl, fun k => (k rfl).elim⟩
    · exact ⟨B', (List.getElem?_set_ne c).symm.trans h, rfl, rfl, fun _ => rfl⟩
  have f : Fades 0 (p.mind.verdict b B.req out.isSome) (ended C i p.mind b B out) := by
    unfold ended; rw [if_pos hi]; exact fades_sweeps _ _
  obtain ⟨number, below, req⟩ := u.request b B e
  have hold {k y} (h : (ended C i p.mind b B out).hold k y ≠ .gone) : p.mind.hold k y ≠ .gone ∨ ∃ o ∈ out, y.1 = b ∧
      y.2 < newOf B.req k ∧ (k ≠ .gate → J.gives B.x o.shown (partOf k) y.2) := by
    by_cases n : y.1 = b ∧ y.2 < newOf B.req k
    · obtain ⟨_, j⟩ := y
      obtain ⟨rfl, n⟩ := n
      cases out with
      | none => exact (f.hold _ _ h (by simp [Local.verdict, show j < _ from n])).elim
      | some o =>
        refine .inr ⟨o, rfl, rfl, n, fun g => unused_part (i := i) (p := p.mind) g n (fun t gt et => ?_)
          (by simpa [ended, hi] using h)⟩
        cases k
        · obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans et)
          simpa [eq, partOf] using (gives_parts below req gt hq).1
        · obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans et)
          simpa [eq, partOf] using (gives_parts below req gt hq).2
        · exact (g rfl).elim
    · refine .inl fun g => f.hold _ _ h ?_
      simp [Local.verdict, g, n]
  have gave {P y o} (ho : o ∈ out) (c : y.1 = b) (g : J.gives B.x o.shown P y.2) :
      Gave (p.books.set b { B with out := out }) P y := ⟨{ B with out := out }, by rw [c]; exact here, o, ho, g⟩
  have z := Planned.mono ⟨u.admits, u.planned⟩ l (q' := ended C i p.mind b B out) fun x m =>
    let ⟨n, k⟩ := List.getElem?_of_mem m
    let ⟨x', k', q, _⟩ := f.runs n x k
    ⟨x', List.mem_of_getElem? k', q⟩
  refine ⟨fun y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun x hx => ?_, fun x hx => ?_, fun x hx k => ?_, fun n B' h => ?_,
    fun n B' h => ?_, fun n B' h j => ?_, Tied.fades (p := p.mind.verdict b B.req out.isSome) u.sights f, z.1, z.2,
    fun x m =>
      let ⟨n, k⟩ := List.getElem?_of_mem m
      let ⟨x', k', q, _⟩ := f.runs n x k
      q ▸ u.gated x' (List.mem_of_getElem? k')⟩
  · exact (hold h).elim (fun k => ((u.items y).1 k).mono l) fun ⟨o, ho, c, _, g⟩ => gave ho c (g (by simp))
  · exact (hold h).elim (fun k => ((u.items y).2.1 k).mono l) fun ⟨o, ho, c, _, g⟩ => gave ho c (g (by simp))
  · exact (hold h).elim (fun k => ((u.items y).2.2.1 k).mono l) fun ⟨o, ho, c, n, _⟩ =>
      ⟨{ B with out := out }, by rw [c]; exact here, by simp [Option.mem_def.1 ho], n⟩
  · by_cases n : out.isSome = true ∧ y.1 = b ∧ y.2 < B.req.attempts.length
    · obtain ⟨_, t⟩ := y
      obtain ⟨ho, rfl, n⟩ := n
      obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 ho
      have g := unused_ready (i := i) (p := p.mind) (gives := J.gives B.x o.shown) n (by simpa [ended, hi] using h)
      have q := List.getElem?_eq_getElem n
      obtain ⟨k₁, k₂⟩ := gives_parts below req g q
      obtain ⟨c₁, c₂⟩ := (u.carried _ B e).2 _ (List.getElem_mem n)
      exact ⟨gave rfl rfl g, _, here, _, q, (Classical.em _).elim (fun c => gave rfl c (k₁ c)) fun c => (c₁ c).2.mono l,
        (Classical.em _).elim (fun c => gave rfl c (k₂ c)) fun c => (c₂ c).2.mono l⟩
    · have := f.ready y h
      simp only [Local.verdict] at this
      rw [if_neg n] at this
      exact ((u.items y).2.2.2 this).mono l
  · obtain ⟨n, k⟩ := List.getElem?_of_mem hx
    obtain ⟨x', k', q, -⟩ := f.runs n x k
    obtain ⟨x, y, z⟩ := u.runs x' (List.mem_of_getElem? k')
    rw [q]
    exact ⟨fun k hk => (x k hk).mono l, fun k hk => (y k hk).mono l, z⟩
  · obtain ⟨n, k⟩ := List.getElem?_of_mem hx
    obtain ⟨x', k', q, -⟩ := f.runs n x k
    exact q ▸ u.filled x' (List.mem_of_getElem? k')
  · obtain ⟨x', hx', k'⟩ := f.sent x hx k
    exact u.unsent x' hx' k'
  · obtain ⟨B₀, h₀, -, r, -⟩ := book h
    obtain ⟨x, y⟩ := u.carried n B₀ h₀
    rw [r]
    exact ⟨x, fun k hk => ⟨fun c => ((y k hk).1 c).imp_right (·.mono l), fun c => ((y k hk).2 c).imp_right (·.mono l)⟩⟩
  · obtain ⟨B₀, h₀, x, r, -⟩ := book h
    rw [x, r]; exact u.request n B₀ h₀
  · obtain ⟨B₀, h₀, -, -, same⟩ := book h
    have j := f.joined n j
    have c : b ≠ n := by rintro rfl; simp [Local.verdict] at j
    rw [same c]
    exact u.waiting n B₀ h₀ ((update_of_ne c.symm ..).symm.trans j)

theorem Moved.usable {st st' : J.State} (m : Moved H C a s st st') (u : ∀ j, Usable (st.party j))
    (c : ∀ j ∈ C, (st.party j).books = []) (j) : Usable (st'.party j) := by
  cases m with
  | same | fix => exact u j
  | salt i => exact put_all (P := fun _ q => Usable q) u (by exact { u i with }) j
  | start i x r rid e _ may => exact put_all (P := fun _ q => Usable q) u ((u i).join e may) j
  | ends i b B out w e =>
    exact put_all (P := fun _ q => Usable q) u ((u i).ends out (fun k => by simp [c i k] at e) w e) j
  | acts i mind sights f t z =>
    exact put_all (P := fun _ q => Usable q) u ((u i).acts f (t (u i).sights) (z ⟨(u i).admits, (u i).planned⟩)) j

theorem usableStays : UsableStays := fun _ _ _ _ _ _ _ _ _ _ c st _ u k =>
  leaves_mono (host_moved c st) fun _ m => m.usable (fun j => (u j).1) k
end ExactSeeds.SlotBatch.Joined.Proof
