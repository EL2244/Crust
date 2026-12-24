import ExactSeeds.Robust.Proof.Join.UsableSweep
/-! # All that a party may still use gave output -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open Protocol (Item partsOf newOf)
open ExactSeeds.Proof (leaves_mono)
open Robust.Proof (joinAt startAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {i : G.H}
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

/-- A request on attempts of known batches stays admitted as the books grow. -/
theorem admits_mono {x : Request Γ} {z : List G.Lay} (h : Admits books x z) (k : ∀ y ∈ x.attempts, y.1 < books.length)
    (l : Longer books books') : Admits books' x z := by
  rintro c w t ⟨n, hn, y, q⟩
  have e := List.getElem?_eq_getElem (k _ (List.getElem_mem hn))
  obtain ⟨B', e', -, r, -⟩ := l _ _ e
  obtain ⟨b, hb, B, hB, o, ho, g⟩ := h c w t ⟨n, hn, y, by
    simp only [Engine.Mem.first, mem, List.getElem?_eq_getElem hn, Option.bind_some, List.getElem?_map, e, e', r, Option.map_some] at q ⊢
    exact q⟩
  obtain ⟨D, f, -, -, k⟩ := l _ B hB
  exact ⟨b, hb, D, f, o, (k (by simp [Option.mem_def.1 ho])).trans ho, g⟩
theorem Tied.mono {q : Local Γ} {T L} (t : Tied (G := G) books q T L) (k : ∀ u ∈ q.runs, ∀ y ∈ u.req.attempts, y.1 < books.length)
    (l : Longer books books') : Tied books' q T L := by
  have placed {y z} (h : Placed (G := G) books q y z) : Placed books' q y z :=
    let ⟨⟨x, hx, e⟩, lt, w, ad, r⟩ := h
    ⟨⟨x, hx, e⟩, lt, w, admits_mono ad (e ▸ k x hx) l, r⟩
  refine ⟨t.length, fun au n u e => ?_, fun y hy => placed (t.ended y hy), fun u hu => (t.planned u hu).imp fun _ h => admits_mono h (k u hu) l⟩
  obtain ⟨h₁, h₂, h₃⟩ := t.tasks au n u e
  refine ⟨h₁, fun r w e => ?_, fun ys e b y f => placed (h₃ ys e b y f)⟩
  obtain ⟨⟨x, hx, q⟩, ad, lay⟩ := h₂ r w e
  exact ⟨⟨x, hx, q⟩, admits_mono ad (q ▸ k x (List.mem_of_getElem? hx)) l, lay⟩
theorem Tied.runs {q q' : Local Γ} {T L} (t : Tied (G := G) books q T L) (e : q'.runs = q.runs) : Tied books q' T L := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := t
  unfold Fitted Placed at *
  exact ⟨e ▸ h₁, by unfold Fitted Placed; rwa [e], by unfold Placed; rwa [e], e ▸ h₄⟩
theorem Usable.tied (u : Usable p) : Tied p.books p.mind p.notes.tasks p.notes.ended :=
  ⟨u.tasks.1, fun au n w e => ⟨(u.tasks.2 au n w e).1, fun r l q =>
    let ⟨h₁, h₂⟩ := (u.tasks.2 au n w e).2 r l q
    ⟨h₁, h₂, u.laid au n w e r l q⟩, u.audited au n w e⟩, u.ended, u.planned⟩
theorem Usable.longer (u : Usable p) (l : Longer p.books books') : Tied books' p.mind p.notes.tasks p.notes.ended :=
  u.tied.mono (fun w hw y hy => ((u.runs w hw).1 y hy).1.lt) l
/-- The facts on items, runs and books, with the facts on views, make a memory usable. -/
theorem Usable.of (t : Tied p.books p.mind p.notes.tasks p.notes.ended)
    (items : ∀ x, (p.mind.hold .kept x ≠ .gone → Gave p.books .kept x) ∧ (p.mind.hold .fresh x ≠ .gone → Gave p.books .fresh x) ∧
      (p.mind.hold .gate x ≠ .gone → HasGate p.books x) ∧ (p.mind.ready x = true → Whole p.books x))
    (runs : ∀ u ∈ p.mind.runs, (∀ x ∈ u.req.attempts, Whole p.books x) ∧ (∀ x ∈ u.req.gates, HasGate p.books x) ∧
      (∀ x ∈ u.req.attempts ++ u.req.gates, x.2 < 2 ^ 16) ∧ 2 * Γ.f + 1 ≤ #u.req.O)
    (filled : ∀ u ∈ p.mind.runs, u.req.attempts ≠ [])
    (carried : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B → 2 * Γ.f + 1 ≤ #B.req.prep ∧ ∀ y ∈ B.req.attempts,
      (y.1.1 ≠ n → y.1.1 < n ∧ Gave p.books .kept y.1) ∧ (y.2.1 ≠ n → y.2.1 < n ∧ Gave p.books .fresh y.2))
    (request : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B →
      ∃ number, (∀ rid, ∀ m ∈ number rid, m < n) ∧ J.request B.x n number = some B.req)
    (waiting : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B → p.mind.joined n = some true → B.out = none)
    (gated : ∀ u ∈ p.mind.runs, u.req.gates ≠ []) : Usable p :=
  ⟨items, runs, filled, carried, request, waiting, ⟨t.length, fun au n u e => ⟨(t.tasks au n u e).1, fun r l q =>
    let ⟨h₁, h₂, _⟩ := (t.tasks au n u e).2.1 r l q
    ⟨h₁, h₂⟩⟩⟩, t.ended, t.planned, gated, fun au n u e r l q => ((t.tasks au n u e).2.1 r l q).2.2, fun au n u e => (t.tasks au n u e).2.2⟩

theorem Usable.acts (u : Usable p) {mind notes} (m : Fades (hints H a s) p.mind mind ∨ Opens i (p.books.map (·.req)) p.mind mind)
    (t : Tied p.books mind notes.tasks notes.ended) : Usable { p with mind := mind, notes := notes } := by
  rcases m with f | ⟨r, -, may, small, rfl⟩
  · exact .of t (fun x => ⟨fun h => (u.items x).1 (f.hold _ _ h), fun h => (u.items x).2.1 (f.hold _ _ h),
      fun h => (u.items x).2.2.1 (f.hold _ _ h), fun h => (u.items x).2.2.2 (f.ready _ h)⟩)
      (fun _ hw => let ⟨w, m, q⟩ := f.back hw; q ▸ u.runs w m) (fun _ hw => let ⟨w, m, q⟩ := f.back hw; q ▸ u.filled w m)
      u.carried u.request (fun n B e j => u.waiting n B e (f.joined n j)) fun _ hw => let ⟨w, m, q⟩ := f.back hw; q ▸ u.gated w m
  · obtain ⟨-, online, filled, -, -, ⟨some, -⟩, ready, free, -⟩ := may
    have gate (g) (hg : g ∈ r.gates) : HasGate p.books g := (u.items g).2.2.1 (by rw [show p.mind.hold .gate g = _ from free g hg]; simp)
    refine .of t (fun x => ⟨fun h => (u.items x).1 (by simpa [startAt] using h), fun h => (u.items x).2.1 (by simpa [startAt] using h),
      fun h => ?_, fun h => (u.items x).2.2.2 (by simp [startAt] at h; exact h.2)⟩) (fun w hw => ?_)
      (fun w hw => (List.mem_append.1 hw).elim (u.filled w) fun k => List.mem_singleton.1 k ▸ filled) u.carried u.request u.waiting
      fun w hw => (List.mem_append.1 hw).elim (u.gated w) fun k => List.mem_singleton.1 k ▸ some
    · by_cases c : x ∈ r.gates
      exacts [gate x c, (u.items x).2.2.1 (by simpa [startAt, c] using h)]
    · rcases List.mem_append.1 hw with k | k
      · exact u.runs w k
      · rw [List.mem_singleton.1 k]
        exact ⟨fun x hx => (u.items x).2.2.2 (ready x hx), gate, small, online⟩

theorem Usable.hears (u : Usable p) {b : ℕ} {B} (said) (e : p.books[b]? = some B) :
    Usable { p with books := p.books.set b { B with said := said } } := by
  have here : (p.books.set b { B with said := said })[b]? = some { B with said := said } :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1
  have l : Longer p.books (p.books.set b { B with said := said }) := fun n B' e' => by
    by_cases c : b = n
    · subst c
      obtain rfl := Option.some.inj (e.symm.trans e')
      exact ⟨_, here, rfl, rfl, fun _ => rfl⟩
    · exact ⟨B', (List.getElem?_set_ne c).trans e', rfl, rfl, fun _ => rfl⟩
  have book {n : ℕ} {B'} (h : (p.books.set b { B with said := said })[n]? = some B') :
      ∃ B₀, p.books[n]? = some B₀ ∧ B'.x = B₀.x ∧ B'.req = B₀.req ∧ B'.out = B₀.out := by
    by_cases c : b = n
    · subst c
      obtain rfl := Option.some.inj (here.symm.trans h)
      exact ⟨B, e, rfl, rfl, rfl⟩
    · exact ⟨B', (List.getElem?_set_ne c).symm.trans h, rfl, rfl, rfl⟩
  refine .of (u.longer l) (fun y => ⟨fun h => ((u.items y).1 h).mono l, fun h => ((u.items y).2.1 h).mono l,
    fun h => ((u.items y).2.2.1 h).mono l, fun h => ((u.items y).2.2.2 h).mono l⟩) (fun w hw => ?_) u.filled (fun n B' h => ?_)
    (fun n B' h => ?_) (fun n B' h j => ?_) u.gated
  · obtain ⟨x, y, z⟩ := u.runs w hw
    exact ⟨fun k hk => (x k hk).mono l, fun k hk => (y k hk).mono l, z⟩
  · obtain ⟨B₀, h₀, -, r, -⟩ := book h
    obtain ⟨x, y⟩ := u.carried n B₀ h₀
    rw [r]
    exact ⟨x, fun k hk => ⟨fun c => ((y k hk).1 c).imp_right (·.mono l), fun c => ((y k hk).2 c).imp_right (·.mono l)⟩⟩
  · obtain ⟨B₀, h₀, x, r, -⟩ := book h
    rw [x, r]; exact u.request n B₀ h₀
  · obtain ⟨B₀, h₀, -, -, o⟩ := book h
    exact o.trans (u.waiting n B₀ h₀ j)

theorem Usable.join (u : Usable p) {x r rid} (e : J.request x p.books.length (byName p.books) = some r)
    (may : MayJoin (alone (p.books.map (·.req) ++ [r]) p.mind) i p.books.length r) :
    Usable { p with mind := joinAt p.mind p.books.length r, books := p.books ++ [⟨x, p.salts, rid, r, [], none⟩] } := by
  obtain ⟨-, card, -, parts⟩ := may
  have l : Longer p.books (p.books ++ [⟨x, p.salts, rid, r, [], none⟩]) := fun n B e =>
    ⟨B, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, rfl, rfl, fun _ => rfl⟩
  have free {k y} (m : y ∈ partsOf r k) (n : y.1 ≠ p.books.length) : p.mind.hold k y ≠ .gone := by
    have := (parts k).2 y m
    rw [if_neg n] at this
    rw [show p.mind.hold k y = _ from this.1]; simp
  have hold {k y} (h : (joinAt p.mind p.books.length r).hold k y ≠ .gone) : p.mind.hold k y ≠ .gone := by
    simp only [joinAt] at h
    split_ifs at h with c
    exacts [free c.1 c.2, h]
  have book {n : ℕ} {B} (h : (p.books ++ [⟨x, p.salts, rid, r, [], none⟩])[n]? = some B) :
      p.books[n]? = some B ∨ (n = p.books.length ∧ B = ⟨x, p.salts, rid, r, [], none⟩) := by
    rcases lt_or_ge n p.books.length with d | d
    · exact .inl ((List.getElem?_append_left d).symm.trans h)
    · rw [List.getElem?_append_right d] at h
      obtain ⟨z, h⟩ := List.getElem?_eq_some_iff.1 h
      exact .inr ⟨by simp at z; omega, by simpa using h.symm⟩
  refine .of ((u.longer l).runs rfl) (fun y => ⟨fun h => ((u.items y).1 (hold h)).mono l, fun h => ((u.items y).2.1 (hold h)).mono l,
    fun h => ((u.items y).2.2.1 (hold h)).mono l, fun h => ((u.items y).2.2.2 h).mono l⟩) (fun w hw => ?_) u.filled
    (fun n B h => ?_) (fun n B h => ?_) (fun n B h j => ?_) u.gated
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

theorem Usable.ends (u : Usable p) {b B} (out) (hi : i ∉ G.corrupt) (w : p.mind.joined b = some true) (e : p.books[b]? = some B) :
    Usable { p with mind := Proof.ended i p.mind b B out, books := p.books.set b { B with out := out } } := by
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
  have f : Fades 0 (p.mind.verdict b B.req out.isSome) (Proof.ended i p.mind b B out) := by
    unfold Proof.ended; rw [if_pos hi]; exact fades_sweeps _ _
  obtain ⟨number, below, req⟩ := u.request b B e
  have hold {k y} (h : (Proof.ended i p.mind b B out).hold k y ≠ .gone) : p.mind.hold k y ≠ .gone ∨ ∃ o ∈ out, y.1 = b ∧
      y.2 < newOf B.req k ∧ (k ≠ .gate → J.gives B.x o.shown (partOf k) y.2) := by
    by_cases n : y.1 = b ∧ y.2 < newOf B.req k
    · obtain ⟨_, j⟩ := y
      obtain ⟨rfl, n⟩ := n
      cases out with
      | none => exact (f.hold _ _ h (by simp [Local.verdict, show j < _ from n])).elim
      | some o =>
        refine .inr ⟨o, rfl, rfl, n, fun g => unused_part (i := i) (p := p.mind) g n (fun t gt et => ?_)
          (by simpa [Proof.ended, hi] using h)⟩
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
  refine .of (((u.longer l).runs (q' := p.mind.verdict b B.req out.isSome) rfl).fades f)
    (fun y => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩) (fun x hx => ?_) (fun _ hw => let ⟨w, m, q⟩ := f.back hw; q ▸ u.filled w m)
    (fun n B' h => ?_) (fun n B' h => ?_) (fun n B' h j => ?_) fun _ hw => let ⟨w, m, q⟩ := f.back hw; q ▸ u.gated w m
  · exact (hold h).elim (fun k => ((u.items y).1 k).mono l) fun ⟨o, ho, c, _, g⟩ => gave ho c (g (by simp))
  · exact (hold h).elim (fun k => ((u.items y).2.1 k).mono l) fun ⟨o, ho, c, _, g⟩ => gave ho c (g (by simp))
  · exact (hold h).elim (fun k => ((u.items y).2.2.1 k).mono l) fun ⟨o, ho, c, n, _⟩ =>
      ⟨{ B with out := out }, by rw [c]; exact here, by simp [Option.mem_def.1 ho], n⟩
  · by_cases n : out.isSome = true ∧ y.1 = b ∧ y.2 < B.req.attempts.length
    · obtain ⟨_, t⟩ := y
      obtain ⟨ho, rfl, n⟩ := n
      obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 ho
      have g := unused_ready (i := i) (p := p.mind) (gives := J.gives B.x o.shown) n (by simpa [Proof.ended, hi] using h)
      have q := List.getElem?_eq_getElem n
      obtain ⟨k₁, k₂⟩ := gives_parts below req g q
      obtain ⟨c₁, c₂⟩ := (u.carried _ B e).2 _ (List.getElem_mem n)
      exact ⟨gave rfl rfl g, _, here, _, q, (Classical.em _).elim (fun c => gave rfl c (k₁ c)) fun c => (c₁ c).2.mono l,
        (Classical.em _).elim (fun c => gave rfl c (k₂ c)) fun c => (c₂ c).2.mono l⟩
    · have := f.ready y h
      simp only [Local.verdict] at this
      rw [if_neg n] at this
      exact ((u.items y).2.2.2 this).mono l
  · obtain ⟨x', k', q⟩ := f.back hx
    obtain ⟨x, y, z⟩ := u.runs x' k'
    rw [q]
    exact ⟨fun k hk => (x k hk).mono l, fun k hk => (y k hk).mono l, z⟩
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

theorem Moved.usable {st st' : J.State} (m : Moved H a s st st') (u : ∀ j, Usable (st.party j))
    (c : ∀ j ∈ G.corrupt, (st.party j).books = []) (j) : Usable (st'.party j) := by
  cases m with
  | same | fix => exact u j
  | salt i => exact put_all (P := fun _ q => Usable q) u (by exact { u i with }) j
  | start i x r rid e _ may => exact put_all (P := fun _ q => Usable q) u ((u i).join e may) j
  | hears i b B l _ e => exact put_all (P := fun _ q => Usable q) u ((u i).hears l e) j
  | ends i b B out w e =>
    exact put_all (P := fun _ q => Usable q) u ((u i).ends out (fun k => by simp [c i k] at e) w e) j
  | acts i mind notes tally f t => exact put_all (P := fun _ q => Usable q) u ((u i).acts f (t (u i).tied)) j
end ExactSeeds.Robust.Join.Proof
