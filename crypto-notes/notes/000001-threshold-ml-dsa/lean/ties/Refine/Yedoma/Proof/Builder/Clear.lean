import Refine.Yedoma.Proof.Builder.Calls
/-! # The circuits run on the engine -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder
open _root_.seed_engine.program (Wire Public)

theorem Tile.le : ∀ {l a n}, Tile l a n → a + (l.map (·.2)).sum = n ∧ ∀ x ∈ l, x.1 + x.2 ≤ n
  | [], _, _, h => ⟨h, nofun⟩
  | x :: l, a, n, h => by
    obtain ⟨h1, h2⟩ := h.2.le
    exact ⟨by simp; omega, List.forall_mem_cons.2 ⟨by have := h.1; omega, h2⟩⟩
theorem joined_tile {W R : Type} [CommRing R] {v : W → ℕ → R} {f : ℕ → R} {parts : List (Run W)} {l a n}
    (h : List.Forall₂ (fun x run => x.2 = (0, run.2) ∧ ∀ i < run.2, v x.1 i = f (run.1 + i)) parts l) (t : Tile l a n) (i : ℕ)
    (hi : a + i < n) : joined v parts i = f (a + i) := by
  induction h generalizing a i with
  | nil => cases t; omega
  | @cons x run _ _ h _ ih =>
    simp only [joined, h.1]
    split
    · next c => rw [zero_add, h.2 i c, t.1]
    · rw [ih t.2 _ (by omega)]; congr 1; omega

variable [X : Engine] {E : Sight} {V : Values} {u u' u'' : Built} {n k : ℕ} {α β : Type}
theorem later_refl : (reading E V).Later k [] u u :=
  ⟨by omega, by simp, ⟨.refl _, List.prefix_rfl, rfl, rfl, le_rfl⟩, id, fun _ _ => id, fun _ _ => id, fun _ => id⟩
theorem later_next {k'} (a : (reading E V).Later k [] u u') (b : (reading E V).Later k' [] u' u'') : (reading E V).Later (k + k') [] u u'' :=
  ⟨by have := a.1; have := b.1; omega, by rw [b.2.1, a.2.1]; simp, ⟨a.2.2.1.1.trans b.2.2.1.1, a.2.2.1.2.1.trans b.2.2.1.2.1,
    b.2.2.1.2.2.1.trans a.2.2.1.2.2.1, b.2.2.1.2.2.2.1.trans a.2.2.1.2.2.2.1, a.2.2.1.2.2.2.2.trans b.2.2.1.2.2.2.2⟩,
    fun x => a.agrees (b.agrees x), fun _ _ x => b.has (a.has x), fun _ _ x => b.shows (a.shows x), fun _ x => b.top (a.top x)⟩
theorem gives_bind {x : Makes α} {f : α → Makes β} {p q k₁ k₂} (hx : (reading E V).Gives k₁ u x p)
    (hf : ∀ a u', (reading E V).Later k₁ [] u u' → p a u' → (reading E V).Gives k₂ u' (f a) q) :
    (reading E V).Gives (k₁ + k₂) u (x >>= f) q := by
  intro s hs hr
  obtain ⟨a, s', u', e, h1, h2, h3⟩ := hx s hs (by omega)
  obtain ⟨b, s'', u'', e', h4, h5, h6⟩ := hf a u' h2 h3 s' h1 (by have := h2.1; omega)
  exact ⟨b, s'', u'', run_bind.2 ⟨a, s', e, e'⟩, h4, later_next h2 h5, h6⟩
theorem gives_pure {a : α} {p : α → Built → Prop} (h : p a u) : (reading E V).Gives k u (pure a) p := fun s hs _ => ⟨a, s, u, rfl, hs, later_refl, h⟩
theorem Built.Beside.trans (a : u.Beside u') (b : u'.Beside u'') : u.Beside u'' := by unfold Built.Beside at *; rw [b, a]

variable (B : Builds E)
include B
theorem clear_cut {a} {run : ℕ × ℕ} (h : u.net.Bits a n) (hr : run.1 + run.2 ≤ n) : (reading E V).Gives 64 u (Builder.cut run a) fun w u' =>
    (reading E V).Is u' w run.2 (fun i => V.bit a (run.1 + i)) ∧ u.Beside u' := by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := h
  refine gives_bind (k₁ := 0) (k₂ := 64) (gives_count B e (h2 ▸ h3)) ?_
  rintro _ _ - ⟨rfl, rfl⟩
  split
  · next c => exact gives_pure ⟨⟨⟨x, e, h1, c.symm, by omega, h4⟩, fun _ i _ => by simp [show run.1 = 0 by omega, reading]⟩, rfl⟩
  · refine (clear_concat B (by simp [lanes]) (by simp; omega) (by simpa using ⟨n, ⟨x, e, h1, h2, h3, h4⟩, hr⟩)).imp fun w u' _ s => ⟨?_, s.2⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at s
    exact ⟨s.1.1, fun g i hi => by rw [s.1.2 g i hi]; simp [joined, hi]⟩
/-- y is a kept vector that holds f on the lanes of a run. -/
def Piece (E : Sight) (V : Values) (u : Built) (f : ℕ → ExactSeeds.Lines.Bit) (run : ℕ × ℕ) (y : Wire) : Prop :=
  (reading E V).Is u y run.2 (fun i => f (run.1 + i)) ∧ ∃ x ∈ u.net.node y, x.made = .kept
theorem clear_keepRun {p : Wire × Wire} {a} {run : ℕ × ℕ} {s} (h : (reading E V).Formed u [p] a n) (hr : run.1 + run.2 ≤ n) :
    (reading E V).Gives (64 + (64 + (64 + (0 + (4 * run.2 + 195))))) u (keepRun [p] a run s) fun y u' =>
      Piece E V u' (formAt V.bit [p] a) run y.1 ∧ Piece E V u' (formAt V.bit [p] a) run y.2 ∧ u.Beside u' := by
  have h1 := (h.2.2.1 p (by simp)).1
  have h2 := (h.2.2.1 p (by simp)).2
  simp only [keepRun, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine gives_bind (clear_cut B h1 hr) fun x u1 l1 ⟨a1, b1⟩ => ?_
  refine gives_bind (clear_cut B (l1.has h2) hr) fun y u2 l2 ⟨a2, b2⟩ => ?_
  refine gives_bind (p := fun a' u3 => u2.Beside u3 ∧ (∀ w ∈ a', u3.net.Bits w run.2) ∧
    (V.Agree u3.net → ∀ i < run.2, a'.elim 0 (V.bit · i) = a.elim 0 (V.bit · (run.1 + i)))) ?_ fun a' u3 l3 ⟨b3, c3, d3⟩ => ?_
  · cases a with
    | none => exact gives_pure ⟨rfl, nofun, fun _ _ _ => rfl⟩
    | some a => exact gives_bind (k₂ := 0) (clear_cut B (l2.has (l1.has (h.2.2.2 a rfl))) hr) fun w u3 _ t =>
        gives_pure ⟨t.2, fun _ e => Option.some.inj e ▸ t.1.1, t.1.2⟩
  have all : ∀ w ∈ Net.wires [(x, y)] a', u3.net.Bits w run.2 := fun w m => by
    rcases mem_wires.1 m with ⟨_, m', e⟩ | e
    · cases List.mem_singleton.1 m'
      rcases e with rfl | rfl
      exacts [l3.has (l2.has a1.1), l3.has a2.1]
    · exact c3 w e
  have val (g : V.Agree u3.net) (i) (hi : i < run.2) : formAt V.bit [(x, y)] a' i = formAt V.bit [p] a (run.1 + i) := by
    have e1 : V.bit x i = _ := a1.2 (l2.agrees (l3.agrees g)) i hi
    have e2 : V.bit y i = _ := a2.2 (l3.agrees g) i hi
    simp [formAt, e1, e2, d3 g i hi]
  have b := (b1.trans b2).trans b3
  refine gives_bind gives_get ?_
  rintro _ u4 - ⟨rfl, e4⟩
  obtain rfl := e4.symm
  split
  · rw [← bind_pure_comp]
    refine (gives_bind (k₂ := 0) (clear_keep B (by simp) (by simp) all) fun w u4 l4 ⟨t1, t2, t3⟩ => gives_pure ?_).more (by simp; omega)
    have : Piece E V u4 _ run w := ⟨⟨t1.1, fun g i hi => (t1.2 g i hi).trans (val (l4.agrees g) i hi)⟩, t2⟩
    exact ⟨this, this, b.trans t3⟩
  · next c =>
    refine gives_sound fun so _ => ?_
    obtain ⟨k1, k2, k3, k4⟩ := kept_of (wires_ne (by simp)) all
    have := so.small
    have := so.sets
    refine (gives_bind (k₁ := 0) (k₂ := 4 * run.2 + 195) (p := fun _ u' => u' = u3)
      (fun s hs _ => ⟨(), s, _, run_need.2 ⟨by omega, rfl⟩, hs, later_refl, rfl⟩) ?_).more (by omega)
    rintro _ u4 - e4
    obtain rfl := e4.symm
    refine gives_bind (k₂ := 0) ((gives_keepIn B ⟨wires_ne (by simp), by simp, fun w m => (all w m).has⟩ (by omega)).more
      (by simp [Node.price, span, k1, k2]; omega)) fun ws u4 l4 ⟨⟨t1, t2, t3⟩, t4⟩ s hs _ => ?_
    have one (w) (m : w ∈ ws) : Piece E V u4 (formAt V.bit [p] a) run w := ⟨⟨⟨_, t2 w m, k1, k2, k3, by rw [t3]; exact le_max_right _ _⟩,
      fun g i hi => (Values.Agree.bit g (t2 w m) k1 (k2 ▸ hi)).trans (val (l4.agrees g) i hi)⟩, _, t2 w m, rfl⟩
    exact ⟨(ws[0], ws[ws.length - 1]), s, u4, run_bind.2 ⟨_, s, run_entry.2 ⟨by omega, rfl⟩, run_bind.2 ⟨_, s, run_entry.2 ⟨by omega, rfl⟩, rfl⟩⟩,
      hs, later_refl, one _ (by simp), one _ (by simp), b.trans t4⟩
omit B in
theorem Piece.later {f run y} (l : (reading E V).Later k [] u u') (h : Piece E V u f run y) : Piece E V u' f run y := by
  obtain ⟨h, x, e, m⟩ := h
  obtain ⟨o, e', -⟩ := (later_within l).node e
  exact ⟨l.is h, _, e', m⟩
theorem clear_runs {p : Wire × Wire} {a} (l : List ((ℕ × ℕ) × ℕ)) (h : (reading E V).Formed u [p] a n) (hr : ∀ x ∈ l, x.1.1 + x.1.2 ≤ n) :
    (reading E V).Gives (4 * (l.map (·.1.2)).sum + 451 * l.length) u (l.mapM fun x => do
      let (first, last) ← keepRun [p] a x.1 x.2
      on (Build.output last)
      pure ((first, 0, x.1.2), last)) fun all u' => u.Beside u' ∧ u.net.calls + l.length ≤ u'.net.calls ∧ List.Forall₂ (fun y x =>
        y.1.2 = (0, x.1.2) ∧ Piece E V u' (formAt V.bit [p] a) x.1 y.1.1 ∧ Piece E V u' (formAt V.bit [p] a) x.1 y.2 ∧
          ∀ z ∈ u'.net.node y.2, z.output) all l := by
  induction l generalizing u with
  | nil => exact gives_pure ⟨rfl, le_rfl, .nil⟩
  | cons x l ih =>
    simp only [List.mapM_cons, bind_assoc, pure_bind, List.length_cons, List.map_cons, List.sum_cons, show 4 * (x.1.2 + (l.map (·.1.2)).sum) + 451 * (l.length + 1) =
      64 + (64 + (64 + (0 + (4 * x.1.2 + 195)))) + (64 + 0 + (4 * (l.map (·.1.2)).sum + 451 * l.length + 0)) by omega]
    refine gives_bind (clear_keepRun B h (hr x (by simp))) fun y u1 l1 ⟨a1, a2, a3⟩ => ?_
    obtain ⟨z, e, -⟩ := a2.2
    refine gives_bind (gives_on (B.output _ y.2 z e) fun _ _ s => ⟨0, by omega, s ▸ Net.output_step e⟩) fun _ u2 l2 ⟨c1, c2⟩ => ?_
    have f : (reading E V).Formed u2 [p] a n := ⟨h.1, h.2.1, fun q m => ⟨l2.has (l1.has (h.2.2.1 q m).1), l2.has (l1.has (h.2.2.1 q m).2)⟩,
      fun w m => l2.has (l1.has (h.2.2.2 w m))⟩
    refine gives_bind (ih f fun x m => hr x (by simp [m])) fun all u3 l3 ⟨d1, d2, d3⟩ => gives_pure ⟨(a3.trans c2).trans d1, ?_,
      .cons ⟨rfl, (a1.later l2).later l3, (a2.later l2).later l3, fun z' e' => ?_⟩ d3⟩
    · have : u2.net.calls = u1.net.calls + 1 := by rw [c1]; rfl
      have := l1.2.2.1.2.2.2.2
      omega
    · obtain ⟨o, e2, ho⟩ := (later_within l3).node (x := { z with output := true }) (w := y.2) (by rw [c1]; simp)
      cases Option.mem_unique e' e2; exact ho rfl
theorem clear_keepTop {l a} (h : (reading E V).Formed u l a n) (hl : l.length = 1) (ht : (reading E V).Tops u n) :
    (reading E V).Gives (4 * n + 2 ^ 13) u (keepTop l a) (fun w u' => (reading E V).Is u' w n (formAt V.bit l a)) ([·]) := by
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hl
  intro b hb hr
  obtain rfl := hb.1
  obtain ⟨t1, t2⟩ := ht.1.le
  have hn : n < lanes := (h.2.2.1 p (by simp)).1.lt
  have t3 := ht.2
  have t4 : (u.state.runs.zipIdx.map (·.1.2)).sum = n := by
    rw [← t1, zero_add]; conv_rhs => rw [← List.zipIdx_map_fst 0 u.state.runs, List.map_map]
    rfl
  obtain ⟨all, _, u1, e1, h1, l1, a1, a2, a3⟩ := clear_runs B u.state.runs.zipIdx h (fun x m => t2 _ (List.fst_mem_of_mem_zipIdx m)) _ hb
    (by rw [t4]; simp; omega)
  obtain rfl := h1.1
  have a4 := (List.forall₂_map_right_iff (f := Prod.fst) (R := fun (y : Run Wire × Wire) (x : ℕ × ℕ) =>
    y.1.2 = (0, x.2) ∧ Piece E V u1 (formAt V.bit [p] a) x y.1.1 ∧ Piece E V u1 (formAt V.bit [p] a) x y.2 ∧
      ∀ z ∈ u1.net.node y.2, z.output)).2 a3
  rw [List.zipIdx_map_fst] at a4
  have len := a4.length_eq
  have tops : u1.state.tops = u.state.tops := by rw [a1]
  have := hb.2.2.1.small
  have := room_lt
  simp only [List.length_zipIdx, t4] at a2 l1
  have hr' : _ ≤ room - u.size := hr
  -- the last call, on the state before the list of tops grows
  obtain ⟨w, p2, u2, e2, h2, l2, c1, c2, c3⟩ : ∃ w p2 u2, (∀ t, (match all with | [x] => pure x.1.1 | _ => on (Build.concat (all.map (·.1))) : Makes Wire)
        { u1.state with tops := t } = some (w, { u1.state with program := p2, tops := t })) ∧ (reading E V).Holds u2.state u2 ∧
      (reading E V).Later 64 [] u1 u2 ∧ u2.state = { u1.state with program := p2 } ∧ u.net.calls < u2.net.calls ∧
      (reading E V).Is u2 w n (formAt V.bit [p] a) := by
    split
    · next x =>
      obtain ⟨run, er⟩ := List.length_eq_one_iff.1 len.symm
      rw [er] at a4 a2 t1
      have t0 := ht.1
      rw [er] at t0
      obtain ⟨-, ⟨q, -⟩, -⟩ := List.forall₂_cons.1 a4 |>.1
      simp at a2 t1
      exact ⟨_, _, u1, fun _ => rfl, h1, later_refl, rfl, by omega, by simpa [t0.1, t1] using q⟩
    · have s : ((all.map (·.1)).map (·.2.2)).sum = n := by
        rw [← t1, zero_add, List.map_map]
        exact congrArg List.sum (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
          (a4.imp fun _ _ h => by simp [h.1])))
      obtain ⟨w, _, u2, e, g1, g2, g3, g4, g5⟩ := clear_concat' B (V := V) (u := u1) (l := all.map (·.1)) (by simp [len, lanes]; omega) (s ▸ hn)
        (fun x m => by
          obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m'
          have q := List.forall₂_iff_get.1 a4 |>.2 i hi (len ▸ hi)
          exact ⟨_, q.2.1.1.1, by simp at q; simp [q.1]⟩) _ h1 (by have := l1.1; omega)
      obtain rfl := g1.1
      obtain ⟨p2, e', e''⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨e3, e4⟩ := Prod.mk.inj e''
      refine ⟨w, u2.state.program, u2, fun t => ?_, g1, g2, g4, ?_, s ▸ g3.1, fun g i hi => ?_⟩
      · simp [on, e', e3, ← e4]
      · omega
      · rw [g3.2 g i (s ▸ hi), joined_tile (v := V.bit) (f := formAt V.bit [p] a) (List.forall₂_map_left_iff.2 (a4.imp fun _ _ q =>
          ⟨q.1, q.2.1.1.2 (g2.agrees g)⟩)) ht.1 i (by omega), zero_add]
  have l3 := later_next l1 l2
  have w12 := later_within l2
  obtain ⟨-, sees, ⟨s1, ⟨s2, s3, s4, s5, s6⟩, s7, s8⟩, cuts⟩ := h2
  have r2 : u2.state.runs = u.state.runs := l3.2.2.1.2.2.1
  have p2' : u2.state.tops = u.state.tops := by rw [c1]; exact tops
  refine ⟨w, { u2.state with tops := u2.state.tops ++ [all.map (·.2)] }, ⟨_, u2.net, u2.tops ++ [w], u2.size⟩, ?_, ⟨rfl, sees,
    ⟨s1, ⟨s2, s3, s4, s5, by simp [p2']; omega⟩, s7, s8⟩, List.rel_append cuts (.cons ?_ .nil)⟩,
    ⟨by have := l3.1; change room - _ ≤ room - _ + _ at this ⊢; simp only; omega, congrArg (· ++ [w]) (by simpa using l3.2.1 : (reading E V).tops u2 = (reading E V).tops u), l3.2.2⟩, c3⟩
  · refine run_bind.2 ⟨_, _, rfl, run_bind.2 ⟨all, _, e1, run_bind.2 ⟨_, _, rfl, run_bind.2 ⟨(), _, run_need.2 ⟨by rw [tops]; omega, rfl⟩,
      run_bind.2 ⟨(), _, rfl, (e2 _).trans ?_⟩⟩⟩⟩⟩
    rw [c1]
  · show List.Forall₂ _ _ u2.state.runs
    rw [r2, List.forall₂_map_left_iff]
    refine ((List.forall₂_and_left _ _).2 ⟨t2, a4.flip⟩).flip.imp fun y run ⟨m, _, _, q, o⟩ => ?_
    obtain ⟨x, e, k⟩ := q.2
    obtain ⟨o', e', ho⟩ := w12.node e
    exact ⟨⟨_, e', k, ho (o x e)⟩, w12.bits q.1.1, fun g i hi => (q.1.2 (l2.agrees g) i hi).trans (c3.2 g _ (by omega)).symm⟩

omit B in
theorem holds_new (B : Begins E) {t p} (h : Refine.SeedEngine.Valid t) (hf : t.slots.val = 1 ∨ p.folds = false) (hp : 0 < card p.preparers) : ∃ b ∈ Builder.new t p,
    (reading E V).Holds b ⟨b, (Net.empty t p false).tick, [], 64⟩ ∧ b.lists = [] ∧ b.runs = [] ∧ b.tops = [] := by
  obtain ⟨c, e, s⟩ := B.new t p h hf
  obtain ⟨_, c', _, e', s', rfl⟩ := (B.plain _ false 0#u64).1 c _ s (by decide)
  have : card p.preparers ≤ 32 := by simpa [card, listed] using List.length_filter_le _ (List.range 32)
  have hv : t.f.val < 32 ∧ t.slots.val ≤ 32 := by unfold Refine.SeedEngine.Valid at h; omega
  have hn : (if 1 < t.slots.val then card p.preparers else t.f.val + 1) ≤ 32 := by split <;> omega
  have hr : 64 * 1 ≤ 64 ∧ 64 ≤ room := by decide
  refine ⟨⟨c', p.preparers, if 1 < t.slots.val then card p.preparers else t.f.val + 1, 0, [], 0, t.slots.val, [], [], 0#u32⟩, ?_,
    ⟨rfl, s', ⟨⟨rfl, hp, hn, le_rfl, hv.2⟩, ⟨hr, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ h => (by cases h)⟩, .nil⟩, rfl, rfl, rfl⟩
  show Builder.new t p = some _
  unfold Builder.new
  rw [show Build.new t p = some c from e]
  show (Build.follow c).bind _ = _
  rw [e']; rfl
omit B in
/-- The empty program of a batch under a valid profile. -/
theorem holds_begin (B : Begins E) {p : Profile} {t U G} (hp : p.Valid) (ht : p.Fits t) (hU : 0 < card U) : ∃ b ∈ Builder.begin p t U G, ∃ u,
    (reading E V).Holds b u ∧ u.net.terms = t ∧ u.net.parties = p.parties U G ∧ (u.net.run, u.net.guards) = (false, p.guarding G) ∧
      u.tops = [] ∧ u.size ≤ 128 := by
  obtain ⟨b, e, h, l, -, tp⟩ := holds_new (V := V) (p := p.parties U G) B ht.1
    (hp.packs.imp ht.2.2.2.trans fun h => by simp [Profile.parties, h.2.2.2.1]) hU
  by_cases z : p.Sealed
  swap
  · exact ⟨b, by simp [Builder.begin, Builder.guard, Option.mem_def.1 e, z], _, h, rfl, rfl, by simp [Profile.guarding, z, Net.tick, Net.empty], rfl,
      show 64 ≤ 128 by decide⟩
  obtain ⟨_, c, _, e', s', rfl⟩ := B.guard _ G (p.seals = .Lean) b.program 64 h.2.1 (by decide)
  obtain ⟨-, -, ⟨s1, ⟨-, s2, s3, s4, s5⟩, s6, -⟩, -⟩ := h
  refine ⟨{ b with program := c, guards := if p.slots = 1 then G else 0#u32 }, ?_, ⟨_, _, [], 128⟩, ⟨rfl, s', ⟨s1, ⟨⟨le_rfl, show 128 ≤ room by decide⟩,
    Nat.zero_le _, s3.trans (show 32 * 1 ≤ 32 * 2 by decide), s4.trans (show 1 ≤ 2 by decide), s5.trans (show 1 ≤ 2 by decide)⟩, s6, by simp [l]⟩,
      by rw [show Builder.tops _ = [] from tp]; exact .nil⟩, rfl, rfl,
      by simp [Profile.guarding, z, Net.tick, Net.empty], rfl, le_rfl⟩
  simp only [Builder.begin, Option.mem_def.1 e, Builder.guard, if_pos z, Option.bind_eq_bind, Option.bind_some]
  rw [run_bind.2 ⟨(), { b with program := c }, by simp [on, e'], rfl⟩]; rfl
omit B in
/-- Other runs, and an empty list of tops. -/
theorem holds_reset (runs) (h : (reading E V).Holds u.state u) :
    (reading E V).Holds { u.state with runs, tops := [] } ⟨{ u.state with runs, tops := [] }, u.net, [], u.size⟩ := by
  obtain ⟨-, sees, ⟨s1, ⟨s2, s3, s4, s5, -⟩, s7, s8⟩, -⟩ := h
  exact ⟨rfl, sees, ⟨s1, ⟨s2, s3, s4, s5, Nat.zero_le _⟩, s7, s8⟩, .nil⟩
theorem builderClear' : Clear Builder.gates (reading E V) := clear_with B keepTop fun _ _ _ _ => clear_keepTop B
omit X B in
theorem Proof.builderClear : BuilderClear := fun _ _ B => builderClear' B
omit X B in
theorem Proof.builderKeeps : BuilderKeeps := fun _ _ B => ⟨fun _ _ => holds_new B, fun _ _ _ _ => holds_begin B, fun _ =>
  ⟨fun _ h => (gives_turnTo B h).imp fun _ _ _ s => s.1, fun _ h => (gives_fixed B h).imp fun _ _ _ s => s.2.1,
    fun _ _ _ h hr => clear_open B h hr, holds_reset⟩⟩
end Refine.Yedoma
