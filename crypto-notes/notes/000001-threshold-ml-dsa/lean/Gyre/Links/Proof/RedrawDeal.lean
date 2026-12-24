import Gyre.Links.Proof.Redraw
/-! # A dealing from streams and a dealing from polynomials -/
noncomputable section
namespace Gyre.Links.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {enc : Text p π → Bytes} {z : Seeds p.N π}
  {keys : ℕ → Party p → Key} {ω : Coins p} {m m' : Mem p π} {T T' : Tables p π}

theorem Coupled.of_left {γ : Type} {Rel : α → β → Prop} {a : PMF γ} {f : γ → PMF α} {b : PMF β} (h : ∀ u, Coupled Rel 1 0 (f u) b) :
    Coupled Rel 1 0 (a.bind f) b := fun F F' h1 h2 => by rw [mean_bind]; exact mean_le _ fun u _ => h u F F' h1 h2
theorem dealers_dealt {s : State p π} {n : ℕ} {x : Proc p π} {M e k h f} (hx : s.procs[n]? = some x) (h0 : x.members = none)
    (hM : M x.party = some n) (sid : Batch p π) (i : Party p) :
    dealers { s with procs := s.procs.set n { x with members := some (M, e), out := k, own := some h, fresh := f } } sid i =
      if sid = (x.job, M) ∧ i = x.party then some n else dealers s sid i := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  split
  · next c =>
    obtain ⟨rfl, rfl⟩ := c
    rw [dealers, (dealer_iff (w := (n, { x with members := some (M, e), out := k, own := some h, fresh := f }))).2 ⟨hM, List.getElem?_set_self lt, rfl, rfl, rfl⟩]; rfl
  · next c =>
    unfold dealers State.dealer
    cases e : sid.2 i with
    | none => rfl
    | some k =>
      by_cases hk : n = k
      · subst hk
        simp only [Option.bind_some, List.getElem?_set_self lt, hx, Option.filter_some, h0]
        rw [if_neg, if_neg (by simp)]
        simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq]
        exact fun ⟨a, b, d⟩ => c ⟨Prod.ext b.symm d.symm, a.symm⟩
      · simp only [Option.bind_some, List.getElem?_set_ne hk]
theorem body_eq (g : Stage) (hg : g ≠ 0) (hs : m.state = m'.state) (ho : m.opened = m'.opened) (n) (x : Proc p π) (M e links) :
    inside g z keys m (body enc keys n x M e links) =
      (each p.N fun l => (look 3 z keys True m' (.kappa (keys n l) (x.job, M) x.party l) : Tabs p π Digest)) >>= fun κ =>
      (each p.N fun l => (look g z keys True m (.stream (keys n l) (x.job, M) x.party l) : Tabs p π (Rows p Fq))) >>= fun s =>
      inside g z keys m (closing enc keys n x M e links κ fun l => trim (Batch.rows (x.job, M)) (s l)) := by
  simp only [inside_eq, body]
  rw [serve_seq, serve_each (g := fun l => look 3 z keys True m' (.kappa (keys n l) (x.job, M) x.party l)) fun l => by
    rw [ask, serve_call, serving, look_same hg hs ho True fun _ _ _ _ e => by cases e], bind_map_left]
  refine congrArg _ (funext fun κ => ?_)
  rw [serve_seq, each_map, serve_map, serve_each (g := fun l => look g z keys True m (.stream (keys n l) (x.job, M) x.party l))
    fun l => by rw [ask, serve_call, serving], Functor.map_map, bind_map_left]
theorem closing_couples {D st} (hs : m.state = m'.state) (ho : m.opened = m'.opened) (hb : m.book = m'.book) {S : Party p × Bytes → Prop}
    (h1 : ∀ a ∈ m.book.signed, S a) (n) (x : Proc p π) (M e links κ s) (h : Match keys D st T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∃ h f, r.1.1.2 = { x with members := some (M, e), out := keys n, own := some h, fresh := f }) ∧
      (∀ a ∈ r.1.2.signed, S a ∨ a.1 = x.party ∧ ∃ h, a.2 = enc (.head (x.job, M) h)) ∧ Match keys D st r.2 r'.2) 1 0
      (runs (inside 2 z keys m (closing enc keys n x M e links κ s)) T) (runs (inside 3 z keys m' (closing enc keys n x M e links κ s)) T') := by
  refine inside_couples (S := fun a => S a ∨ a.1 = x.party ∧ ∃ h, a.2 = enc (.head (x.job, M) h))
    (ok := fun y => (∀ i a, y = .inl (.sign i a) → i = x.party ∧ ∃ h, a = enc (.head (x.job, M) h)) ∧ ∀ k a i l, y ≠ .inr (.stream k a i l))
    (path_closing n x M e links κ s (fun _ _ _ _ _ _ _ => ⟨fun _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩)
      (fun _ _ _ => ⟨fun _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩)
      fun h => ⟨fun _ _ e => (by cases e; exact ⟨rfl, h, rfl⟩), fun _ _ _ _ e => (by cases e)⟩)
    (fun _ _ h => .inr (h.1 _ _ rfl)) (fun _ h => .inl (h1 _ h)) hb (fun y V V' hy hV => ?_) h
  have hy : ∀ k sid i l, y ≠ .stream k sid i l := fun _ _ _ _ e => hy.2 _ _ _ _ (congrArg _ e)
  rw [look_same (by decide) hs ho True hy]; exact match_runs (look_open True hy) hV
theorem twin_deal (ok : p.Ok) (inj : Injective enc) (h : Twin enc keys (m, T) (m', T')) {n : ℕ} {x : Proc p π}
    (hx : m.state.procs[n]? = some x) (M e a b) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Twin enc keys (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 (runs (dealAt 2 z keys ω enc n x M e a b m) T)
      ((unif (Rows p (Poly p))).bind fun c => runs (dealAt 3 z keys (fun _ => c) enc n x M e a b m') T') := by
  have hs : m.state = m'.state := h.state
  have ho : m.opened = m'.opened := h.opened
  obtain ⟨f1, f2, -, -⟩ := h.fine n x hx
  have of (c : Rows p (Poly p)) : Coins.of (p := p) (fun _ => c) n = c := by simp [Coins.of, nth, f2]
  simp only [dealAt_eq, runs, lawWith_seq, of]
  rw [PMF.bind_comm]
  refine Coupled.then (inside_couples (S := (· ∈ m.book.signed)) (path_checkList n x M e a b (x.job, M) x.party) (fun _ _ h => h.1.elim)
    (fun _ h => h) h.book (fun y U U' hy hU => look_match hs ho True y (fun _ _ _ _ e _ => by subst e; exact hy.1.elim) hU) h.tables) ?_
  rintro ⟨⟨links, book⟩, U⟩ ⟨_, U'⟩ ⟨rfl, h1, h2, h3⟩
  cases links with
  | none =>
    simp only [Option.elim, PMF.bind_const]
    exact Coupled.pure ⟨rfl, hs, rfl, ho, h.fine, fun _ _ _ hk => h.signed _ _ _ (h2 _ hk), h3⟩
  | some links =>
  obtain ⟨h0, hM⟩ := h1 rfl
  have dr (l) : drawn keys (x.job, M) x.party l = some (keys n l) := by simp [drawn, f1, hM, f2, Option.filter]
  simp only [Option.elim, lawWith_sample_seq]
  refine Coupled.of_left fun u => ?_
  let R (v : Party p → Rows p Fq) : Mem p π := { m' with book := book, streams := update m'.streams n v }
  let G (v : Party p → Rows p Fq) := lawWith (ro laws) ((fun y => (y.1.1, { R v with
    book := y.2, state := { m'.state with procs := m'.state.procs.set n y.1.2 } })) <$>
      inside 3 z keys (R v) (body enc keys n x M e links)) U'
  rw [show ((unif (Rows p (Poly p))).bind fun c => (unif (Party p → Rows p Fq)).bind fun u => _) = (unif _).bind G from
    ext_mean fun φ => by simp only [mean_bind]; exact streams_uniform ok (x.job, M) x.party fun v => mean (G v) φ]
  have lk (v l) : look 3 z keys True (R v) (.stream (keys n l) (x.job, M) x.party l) = pure (v l) := by
    simp [look, dr, hM, R]
  simp only [G, body_eq (m := R _) (m' := m') 3 (by decide) rfl rfl, lk, each_pure, pure_bind, map_bind, lawWith_seq]
  generalize update m.streams n (streamsOf (ω.of n) (x.job, M) x.party u) = st
  let L : Mem p π := { m with book := book, streams := st }
  rw [body_eq (m := L) (m' := m') 2 (by decide) hs ho, PMF.bind_comm, map_bind, lawWith_seq]
  refine Coupled.then (match_runs (Path.each' fun l => look_open True (x := .kappa (keys n l) (x.job, M) x.party l) fun _ _ _ _ e => by cases e) h3) ?_
  rintro ⟨κ, W⟩ ⟨_, W'⟩ ⟨rfl, h4⟩
  have nd : dealers m'.state (x.job, M) x.party = none := by
    simp [dealers, State.dealer, hM, ← hs, hx, h0]
  have lk' (l) : look 2 z keys True L (.stream (keys n l) (x.job, M) x.party l) = priv (.stream (keys n l) (x.job, M) x.party l) := by
    simp [look, dr]
  simp only [lk', map_bind, lawWith_seq]
  rw [← Ladder.each_unif]
  refine Coupled.then (fresh_streams (keys n) (x.job, M) x.party id injective_id W fun l => (h4.2 _ _ _ _ (dr l)).trans (by rw [nd]; rfl)) ?_
  rintro ⟨s, W₁⟩ _ ⟨rfl, h5, h6⟩
  simp only [lawWith_map]
  have hm : Match keys (fun sid i => if sid = (x.job, M) ∧ i = x.party then some n else dealers m'.state sid i)
      (update m'.streams n s) W₁ W' := ⟨fun a ha => ?_, fun k sid i l hk => ?_⟩
  rotate_left
  · exact (h6 a fun l e => ha ⟨_, _, _, _, e⟩).trans (h4.1 a ha)
  · dsimp only
    split
    · next c =>
      obtain ⟨rfl, rfl⟩ := c
      cases (dr l).symm.trans hk
      simpa using h5 l
    · next c =>
      refine ((h6 _ fun l e => c ?_).trans (h4.2 _ _ _ _ hk)).trans ?_
      · injection e with e; injection e with _ e1 e2; exact ⟨e1, e2⟩
      unfold dealers
      cases e : m'.state.dealer sid i with
      | none => rfl
      | some w =>
        have : w.1 ≠ n := fun en => by
          obtain ⟨-, g2, -, -, g5⟩ := dealer_iff.1 e
          rw [en, ← hs, hx] at g2; cases g2; simp [h0] at g5
        simp [update_of_ne this]
  · refine Coupled.map ((closing_couples (z := z) (enc := enc) (m := L) (m' := R s) hs ho rfl h2 n x M e links κ _ hm).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨⟨o, y⟩, book'⟩, V⟩ ⟨_, V'⟩ ⟨rfl, ⟨hd, f, rfl⟩, h7, h8⟩
    obtain ⟨gr, fi⟩ := dealt_moves (e := e) (h := hd) (f := f) h.fine hx h0 hM
    refine ⟨rfl, by dsimp only; rw [hs], rfl, ho, fi, fun i sid k hk => ?_, ?_⟩
    · rcases h7 _ hk with hk | ⟨rfl, k', hk⟩
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h.signed _ _ _ hk)
        obtain ⟨y, hy, -⟩ := gr.dealer hw
        exact hy ▸ rfl
      · cases inj hk
        have := dealers_dealt (e := e) (k := keys n) (h := hd) (f := f) hx h0 hM (x.job, M) x.party
        rw [if_pos ⟨rfl, rfl⟩, dealers] at this
        obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 this
        exact Option.isSome_iff_exists.2 ⟨w, hw⟩
    · have := funext₂ (dealers_dealt (e := e) (k := keys n) (h := hd) (f := f) (hs ▸ hx) h0 hM)
      dsimp only; rw [this]; exact h8
end Gyre.Links.Shape
