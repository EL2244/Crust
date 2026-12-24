import Gyre.Records.Proof.Redraw
/-! # A dealing from streams and a dealing from polynomials -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
open Gyre.Keyed.Shape (serve_each Coupled.then Coupled.of_left bind_unif_pair)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {enc : Text p π → Bytes} {z : Seeds p.N π}
  {keys : ℕ → Party p → Key} {ω : Coins p} {m m' : Mem p π} {T T' : Tables p π}

theorem dealers_dealt {s : State p π} {n : ℕ} {x : Proc p π} {M e k h f coins} (hx : s.procs[n]? = some x) (h0 : x.members = none)
    (hM : M x.party = some n) (sid : Batch p π) (i : Party p) :
    dealers { s with procs := s.procs.set n { x with members := some (M, e), out := k, coins, own := some h, mine := f } } sid i =
      if sid = (x.job, M) ∧ i = x.party then some n else dealers s sid i := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  split
  · next c =>
    obtain ⟨rfl, rfl⟩ := c
    rw [dealers, (dealer_iff (w := (n, { x with members := some (M, e), out := k, coins, own := some h, mine := f }))).2 ⟨hM, List.getElem?_set_self lt, rfl, rfl, rfl⟩]; rfl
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
theorem body_eq (g : Stage) (hg : g ≠ 0) (hs : m.state = m'.state) (ho : m.opened = m'.opened) (n) (x : Proc p π) (M e links coins) :
    inside g z keys m (body enc keys n x M e links coins) =
      (each p.N fun l => (look 3 z keys True m' (.kappa (keys n l) (x.job, M) x.party l) : Tabs p π Digest)) >>= fun κ =>
      (each p.N fun l => (look g z keys True m (.stream (keys n l) (x.job, M) x.party l) : Tabs p π Long)) >>= fun s =>
      inside g z keys m (closing enc keys n x M e links coins κ fun l => spread (Batch.rows (x.job, M)) (s l)) := by
  simp only [inside_eq, body]
  rw [serve_seq, serve_each (g := fun l => look 3 z keys True m' (.kappa (keys n l) (x.job, M) x.party l)) fun l => by
    rw [ask, serve_call, serving, look_same (x := .kappa ..) hg hs ho True id], bind_map_left]
  refine congrArg _ (funext fun κ => ?_)
  rw [serve_seq, each_map, serve_map, serve_each (g := fun l => look g z keys True m (.stream (keys n l) (x.job, M) x.party l))
    fun l => by rw [ask, serve_call, serving], Functor.map_map, bind_map_left]
theorem closing_couples {D st gf P} (hs : m.state = m'.state) (ho : m.opened = m'.opened) (hb : m.book = m'.book) {S : Party p × Bytes → Prop}
    (h1 : ∀ a ∈ m.book.signed, S a) (n) (x : Proc p π) (M e links coins κ s) (h : Match keys D st gf P T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∃ h f, r.1.1.2 = { x with members := some (M, e), out := keys n, coins, own := some h, mine := f }) ∧
      (∀ a ∈ r.1.2.signed, S a ∨ a.1 = x.party ∧ ∃ h, a.2 = enc (.head (x.job, M) h)) ∧ Match keys D st gf P r.2 r'.2) 1 0
      (runs (inside 2 z keys m (closing enc keys n x M e links coins κ s)) T) (runs (inside 3 z keys m' (closing enc keys n x M e links coins κ s)) T') := by
  refine inside_couples (S := fun a => S a ∨ a.1 = x.party ∧ ∃ h, a.2 = enc (.head (x.job, M) h))
    (ok := fun y => (∀ i a, y = .inl (.sign i a) → i = x.party ∧ ∃ h, a = enc (.head (x.job, M) h)) ∧ ∀ a, y = .inr a → ¬ Differs a)
    (path_closing n x M e links coins κ s (fun _ _ _ _ _ _ _ => ⟨nofun, fun _ e => (by cases e; exact id)⟩) (fun _ _ _ => ⟨nofun, fun _ e => (by cases e; exact id)⟩)
      fun h => ⟨fun _ _ e => (by cases e; exact ⟨rfl, h, rfl⟩), nofun⟩)
    (fun _ _ h => .inr (h.1 _ _ rfl)) (fun _ h => .inl (h1 _ h)) hb (fun y V V' hy hV => ?_) h
  rw [look_same (by decide) hs ho True (hy.2 y rfl)]; exact match_runs (look_open True (hy.2 y rfl)) hV
theorem fill_at {n : ℕ} {k : Fin n → Key} {sid : Batch p π} {j : Party p} {e : Fin n → Party p} (he : Injective e) (T : Tables p π)
    (s : Fin n → Long) (i : Fin n) : fill T k sid j e s (.inr (.stream (k i) sid j (e i))) = some (s i) := by
  have ex : ∃ i', k i' = k i ∧ sid = sid ∧ j = j ∧ e i' = e i := ⟨i, rfl, rfl, rfl, rfl⟩
  have : ex.choose = i := he ex.choose_spec.2.2.2
  show dite _ _ _ = _; rw [dif_pos ex, this]
theorem fill_ne {n : ℕ} {k : Fin n → Key} {sid : Batch p π} {j : Party p} {e : Fin n → Party p} (T : Tables p π)
    (s : Fin n → Long) {a : In p π ⊕ In p π} (h : ∀ i, a ≠ .inr (.stream (k i) sid j (e i))) : fill T k sid j e s a = T a := by
  unfold fill; split
  · rw [dif_neg]; rintro ⟨i, a1, rfl, rfl, a4⟩; exact h i (by rw [a1, a4])
  · rfl
theorem twin_deal (hr : p.rows ≤ 2 ^ 24) (inj : Injective enc) (h : Twin enc keys (m, T) (m', T')) {n : ℕ} {x : Proc p π}
    (hx : m.state.procs[n]? = some x) (M e a b) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Twin enc keys (r.1.2, r.2) (r'.1.2, r'.2)) 1 0 (runs (dealAt 2 z keys ω enc n x M e a b m) T)
      ((unif (Rows p (Poly p))).bind fun c => runs (dealAt 3 z keys (fun _ => c) enc n x M e a b m') T') := by
  have hs : m.state = m'.state := h.state
  have ho : m.opened = m'.opened := h.opened
  obtain ⟨f1, f2, -, -⟩ := h.fine n x hx
  have of (c : Rows p (Poly p)) : streamsOf (dealt (fun _ => c) x.job.com n) (x.job, M) x.party = rowsFor c (x.job, M) x.party := by
    funext u l t; simp only [streamsOf, rowsFor]; unfold dealt; simp [Engine.Coins.of, nth, f2]
  simp only [dealAt_eq, runs, of, lawWith_sample_seq, 
    show checkList enc m'.state.seeds n = checkList enc m.state.seeds n by rw [hs]]
  rw [PMF.bind_comm]
  refine Coupled.then (Coupled.refl _) ?_
  rintro coins _ rfl
  simp only [lawWith_seq]
  rw [PMF.bind_comm]
  refine Coupled.then (inside_couples (S := (· ∈ m.book.signed)) (ok := Bare)
    (path_checkList (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) _ n x M e a b coins) (fun _ _ => False.elim)
    (fun _ h => h) h.book (fun _ _ _ => False.elim) h.tables) ?_
  rintro ⟨⟨links, book⟩, U⟩ ⟨_, U'⟩ ⟨rfl, h1, h2, h3⟩
  cases links with
  | none =>
    simp only [Option.elim, PMF.bind_const]
    exact Coupled.pure ⟨rfl, hs, rfl, ho, h.fine, ⟨fun _ _ _ hk => h.signed.1 _ _ _ (h2 _ hk), fun _ _ _ _ hk => h.signed.2 _ _ _ _ (h2 _ hk)⟩, h3⟩
  | some links =>
  obtain ⟨h0, hM, hL, -⟩ := h1 rfl
  have dr (l) : drawn keys (x.job, M) x.party l = some (keys n l) := by simp [drawn, f1, hM, f2, Option.filter]
  simp only [Option.elim, lawWith_sample_seq]
  refine Coupled.of_left fun u => ?_
  let R (v : Party p → Rows p Fq) : Mem p π := { m' with book := book, streams := update m'.streams n v }
  let vo (y : Rows p (Poly p) × (Party p → Rows p Fq)) : Party p → Rows p Fq := rowsFor y.1 (x.job, M) x.party y.2
  let G (y : Rows p (Poly p) × (Party p → Rows p Fq)) := lawWith (ro laws) ((fun r => (r.1.1, { R (vo y) with
    book := r.2, state := { m'.state with procs := m'.state.procs.set n r.1.2 } })) <$>
      inside 3 z keys (R (vo y)) (body enc keys n x M e links coins)) U'
  rw [show ((unif (Rows p (Poly p))).bind fun c => (unif (Party p → Rows p Fq)).bind fun u => _) = (unif _).bind G from
    ext_mean fun φ => by simp only [mean_bind]; rw [mean_unif_prod]]
  have lk (v l) : look 3 z keys True (R v) (.stream (keys n l) (x.job, M) x.party l) =
      inlay (Batch.rows (x.job, M)) (v l) <$> priv (.stream (keys n l) (x.job, M) x.party l) := by
    simp [look, dr, hM, R]
  simp only [G, body_eq (m := R _) (m' := m') 3 (by decide) rfl rfl, lk, map_bind, lawWith_seq]
  generalize update m.streams n (streamsOf (dealt ω x.job.com n) (x.job, M) x.party u) = st
  let L : Mem p π := { m with book := book, streams := st }
  rw [body_eq (m := L) (m' := m') 2 (by decide) hs ho, PMF.bind_comm, map_bind, lawWith_seq]
  refine Coupled.then (match_runs (Path.each' fun l => look_open True (x := .kappa (keys n l) (x.job, M) x.party l) id) h3) ?_
  rintro ⟨κ, W⟩ ⟨_, W'⟩ ⟨rfl, h4⟩
  have nd : dealers m'.state (x.job, M) x.party = none := by
    simp [dealers, State.dealer, hM, ← hs, hx, h0]
  have lk' (l) : look 2 z keys True L (.stream (keys n l) (x.job, M) x.party l) = priv (.stream (keys n l) (x.job, M) x.party l) := by
    simp [look, dr]
  have fr (l) := (h4.2 _ _ _ _ (dr l)).1 nd
  simp only [lk', map_bind, lawWith_seq, each_map (f := fun l => (priv (.stream (keys n l) (x.job, M) x.party l) : Tabs p π Long)), lawWith_map]
  have fe (T0 : Tables p π) (hT0 : ∀ l, T0 (.inr (.stream (keys n l) (x.job, M) x.party l)) = none) :
      lawWith (ro laws) (each p.N fun l => (priv (.stream (keys n l) (x.job, M) x.party l) : Tabs p π Long)) T0 =
        (unif (Party p → Long)).map fun s => (s, fill T0 (keys n) (x.job, M) x.party id s) :=
    fresh_eq (keys n) (x.job, M) x.party id injective_id T0 hT0
  rw [fe W fun l => (fr l).1, PMF.bind_map]
  simp only [fe W' fun l => (fr l).2, PMF.map_comp, PMF.bind_map]
  let f (yw : (Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long)) : Party p → Long :=
    fun l => inlay (Batch.rows (x.job, M)) (vo yw.1 l) (yw.2 l)
  have hq : (unif ((Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long))).map f = unif (Party p → Long) := ext_mean fun φ => by
    rw [mean_map, mean_unif_prod, mean_unif_prod]; exact streams_uniform hr (x.job, M) (h.fine.coms n x hx).1 hL x.party φ
  have cq : Coupled (fun L' yw => L' = f yw) 1 0 (unif (Party p → Long)) (unif ((Rows p (Poly p) × (Party p → Rows p Fq)) × (Party p → Long))) := by
    have := Coupled.of_eq (p := (unif (Party p → Long)).map id) (p' := (unif _).map f) (by rw [PMF.map_id, hq])
    exact (Coupled.of_map this).mono (fun _ _ e => e) le_rfl le_rfl
  simp only [bind_unif_pair]
  refine Coupled.then cq ?_
  rintro s ⟨y, w⟩ rfl
  have hm : Match keys (fun sid i => if sid = (x.job, M) ∧ i = x.party then some n else dealers m'.state sid i)
      (update m'.streams n (vo y)) m'.gifts (Gave m'.state) (fill W (keys n) (x.job, M) x.party id (f (y, w))) (fill W' (keys n) (x.job, M) x.party id w) :=
    ⟨fun a ha => ?_, fun k sid i l hk => ?_, fun K ct sid V i j hi => ?_⟩
  rotate_left
  · rw [fill_ne _ _ fun l e => ha ⟨_, e, trivial⟩, fill_ne _ _ fun l e => ha ⟨_, e, trivial⟩]; exact h4.1 a ha
  · split
    · next c =>
      obtain ⟨rfl, rfl⟩ := c
      cases (dr l).symm.trans hk
      refine ⟨fun e => (by cases e), fun n' hn => ?_⟩
      cases hn
      exact ⟨w l, fill_at (e := id) injective_id _ _ l, (fill_at (e := id) injective_id _ _ l).trans (by simp [f])⟩
    · next c =>
      have ne : ∀ l', (.inr (.stream k sid i l) : In p π ⊕ In p π) ≠ .inr (.stream (keys n l') (x.job, M) x.party (id l')) :=
        fun l' e => c (by injection e with e; injection e with _ e1 e2; exact ⟨e1, e2⟩)
      rw [fill_ne _ _ ne, fill_ne _ _ ne]
      refine ⟨(h4.2 _ _ _ _ hk).1, fun n' hn => ?_⟩
      obtain ⟨w', e1, e2⟩ := (h4.2 _ _ _ _ hk).2 n' hn
      refine ⟨w', e1, e2.trans ?_⟩
      unfold dealers at hn
      obtain ⟨w₀, hw₀, rfl⟩ := Option.map_eq_some_iff.1 hn
      have : w₀.1 ≠ n := fun en => by
        obtain ⟨-, g2, -, -, g5⟩ := dealer_iff.1 hw₀
        rw [en, ← hs, hx] at g2; cases g2; simp [h0] at g5
      simp [update_of_ne this]
  · exact h4.3 _ _ _ _ _ _ hi
  · refine Coupled.map ((closing_couples (z := z) (enc := enc) (m := L) (m' := R (vo y)) hs ho rfl h2 n x M e links coins κ _ hm).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨⟨o, y'⟩, book'⟩, V⟩ ⟨_, V'⟩ ⟨rfl, ⟨hd, f', rfl⟩, h7, h8⟩
    obtain ⟨gr, fi⟩ := dealt_moves (e := e) (h := hd) (f := f') (coins := coins) h.fine hx h0 hM
    have stays : Onward m.state { m.state with
        procs := m.state.procs.set n { x with members := some (M, e), out := keys n, coins, own := some hd, mine := f' } } :=
      onward_set hx rfl rfl fun V a b => ⟨V, a, b⟩
    refine ⟨rfl, by dsimp only; rw [hs], rfl, ho, fi, ⟨fun i sid k hk => ?_, fun i sid V w hk => ?_⟩, ?_⟩
    · rcases h7 _ hk with hk | ⟨rfl, k', hk⟩
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h.signed.1 _ _ _ hk)
        obtain ⟨y, hy, -⟩ := gr.dealer hw
        exact hy ▸ rfl
      · cases inj hk
        have := dealers_dealt (e := e) (k := keys n) (h := hd) (f := f') (coins := coins) hx h0 hM (x.job, M) x.party
        rw [if_pos ⟨rfl, rfl⟩, dealers] at this
        obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.1 this
        exact Option.isSome_iff_exists.2 ⟨w, hw⟩
    · rcases h7 _ hk with hk | ⟨-, k', hk⟩
      · exact stays _ (h.signed.2 _ _ _ _ hk)
      · cases inj hk
    · have := funext₂ (dealers_dealt (e := e) (k := keys n) (h := hd) (f := f') (coins := coins) (hs ▸ hx) h0 hM)
      dsimp only; rw [this]; exact h8.mono fun k a => ⟨hs ▸ stays k (hs ▸ a), rfl⟩
end Gyre.Records.Shape
