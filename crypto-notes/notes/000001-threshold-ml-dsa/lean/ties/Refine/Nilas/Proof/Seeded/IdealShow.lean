import Refine.Nilas.Proof.Seeded.Ideal
/-! # A corruption draws the same names in the ideal box and in the reduction -/
noncomputable section
namespace Refine.Nilas.Seeded.Ideal
open Aeneas Aeneas.Std Common Common.Hop Rust nilas Classical Function
open Refine.Nilas.Code
variable {Y : Setting} (weak : Bool) (K : ℕ)

abbrev Alike {α β : Type} (Rel : α → β → Prop) (p : Prog Own (fun _ => Fresh) α) (q : Prog Own (fun _ => Fresh) β) : Prop :=
  Twin (fun _ => unif Fresh) Rel p q
abbrev Shown := (Line × ℕ) × Code.Drawn × (ℕ → Option Code.Drawn)
def both (f t : List (ℕ × Dig)) : Names := fun b => if b then t else f
theorem both_eta (N : Names) : both (N false) (N true) = N := by funext b; cases b <;> rfl
/-- The names of hidden inputs and hedges, drawn one pair after the other. -/
def canon : List (ℕ × ℕ) → Names → Prog Own (fun _ => Fresh) Names
  | [], N => .ret N
  | k :: ks, N => Prog.bind (named k.1 (N false)) fun n => Prog.bind (named k.2 (N true)) fun m => canon ks (both n.2 m.2)
def Grown (ks : List (ℕ × ℕ)) (N N' : Names) : Prop := (∀ b, N b <+: N' b) ∧ (∀ k ∈ ks, Has (N' false) k.1 ∧ Has (N' true) k.2) ∧
  (∀ j, Has (N' false) j → Has (N false) j ∨ ∃ k ∈ ks, k.1 = j) ∧ ∀ j, Has (N' true) j → Has (N true) j ∨ ∃ k ∈ ks, k.2 = j
theorem Grown.nil (N : Names) : Grown [] N N := ⟨fun _ => List.prefix_rfl, nofun, fun _ => .inl, fun _ => .inl⟩
theorem Grown.cons {k : ℕ × ℕ} {ks N N' n m} (hn : Named k.1 (N false) n) (hm : Named k.2 (N true) m)
    (h : Grown ks (both n.2 m.2) N') : Grown (k :: ks) N N' ∧ n.1 = nameOf (N' false) k.1 ∧ m.1 = nameOf (N' true) k.2 := by
  refine ⟨⟨fun b => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, hn.2.2.1.trans (nameOf_ext hn.2.1 (h.1 false)).symm,
    hm.2.2.1.trans (nameOf_ext hm.2.1 (h.1 true)).symm⟩
  · cases b
    · exact hn.1.trans (h.1 false)
    · exact hm.1.trans (h.1 true)
  · rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨hn.2.1.ext (h.1 false), hm.2.1.ext (h.1 true)⟩
    · exact h.2.1 j hj
  · rcases h.2.2.1 j hj with c | ⟨x, hx, e⟩
    · exact (hn.2.2.2 j c).imp id fun e => ⟨k, List.mem_cons_self, e.symm⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, e⟩
  · rcases h.2.2.2 j hj with c | ⟨x, hx, e⟩
    · exact (hm.2.2.2 j c).imp id fun e => ⟨k, List.mem_cons_self, e.symm⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, e⟩
def keyX (x : Shown) : ℕ × ℕ := (handle weak x.1.1.p x.1.2, x.1.2)
def outOf (N : Names) (x : Shown) := x.1.1.drawn weak (nameOf (N false) (keyX weak x).1) (nameOf (N true) x.1.2) x.2

theorem bind_ret' {Q α : Type} {R : Q → Type} (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | draw P k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem Twin.bind_right {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {Rel : α → β → Prop} {Rel' : α → γ → Prop}
    {p : Prog Z V α} {q : Prog Z V β} {f : β → γ} (h : Twin ν Rel p q) (k : ∀ a b, Rel a b → Rel' a (f b)) :
    Twin ν Rel' p (q.bind fun b => .ret (f b)) := by
  rw [← bind_ret' p]; exact h.bind fun a b r => .ret (k a b r)
theorem Twin.bind_left {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {Rel : α → β → Prop} {Rel' : γ → β → Prop}
    {p : Prog Z V α} {q : Prog Z V β} {f : α → γ} (h : Twin ν Rel p q) (k : ∀ a b, Rel a b → Rel' (f a) b) :
    Twin ν Rel' (p.bind fun a => .ret (f a)) q := by
  rw [← bind_ret' q]; exact h.bind fun a b r => .ret (k a b r)

theorem serve_show {α : Type} (H : (x : Code.Move Y) → Code.State → PMF (x.Reply × Code.State)) (B : Book) (b : Bool) (k : ℕ)
    (f : Dig × Book → Back Y α) (s : Code.State) : (Prog.bind (B.show b k) f).serve (outer H) s =
      Prog.bind (named k (B.shown b)) fun r => (f (r.1, { B with shown := update B.shown b r.2 })).serve (outer H) s :=
  (congrArg (Prog.serve _ · s) (Law.map_bind ..)).trans (serve_named ..)
/-- What the set inputs are after the runs are shown. -/
def Filled (xs : List Shown) (B : Book) (N : Names) (set : List ((Bool × ℕ × Bytes) × Fresh)) : Prop :=
  (∀ y ∈ set, y ∈ B.set ∨ ∃ x ∈ xs, y ∈ x.1.1.cells weak x.1.2 (outOf weak N x)) ∧ B.set ⊆ set ∧
    ∀ x ∈ xs, Has (B.shown true) x.1.2 ∨ x.1.1.cells weak x.1.2 (outOf weak N x) ⊆ set
/-- The reduction shows the runs. -/
theorem show_right (H : (x : Code.Move Y) → Code.State → PMF (x.Reply × Code.State)) (s : Code.State) (xs : List Shown) (B : Book)
    (one : ∀ x ∈ xs, ∀ x' ∈ xs, x.1.2 = x'.1.2 → x = x') :
    Alike (fun N r => r.2 = s ∧ r.1.1 = xs.map (outOf weak N) ∧ r.1.2.shown = N ∧ r.1.2.lines = B.lines ∧
      Grown (xs.map (keyX weak)) B.shown N ∧ Filled weak xs B N r.1.2.set)
    (canon (xs.map (keyX weak)) B.shown) ((showRuns weak xs B).serve (outer H) s) := by
  induction xs generalizing B with
  | nil => exact .ret ⟨rfl, rfl, rfl, rfl, .nil _, fun _ => .inl, List.Subset.refl _, nofun⟩
  | cons x xs ih =>
    refine (serve_show H B false _ _ s).symm ▸ Twin.named _ _ fun n hn => ?_
    refine (serve_show H _ true _ _ s).symm ▸ Twin.named _ _ fun m hm => ?_
    have e : update (update B.shown false n.2) true m.2 = both n.2 m.2 := by funext b; cases b <;> rfl
    refine (serve_bind' ..).symm ▸ ?_
    dsimp only
    rw [e]
    refine (ih ⟨B.lines, both n.2 m.2, _⟩ fun a ha b hb => one a (.tail _ ha) b (.tail _ hb)).bind_right
      fun N r ⟨h1, h2, h3, h4, h5, f1, f2, f3⟩ => ?_
    obtain ⟨g, g1, g2⟩ := Grown.cons (k := keyX weak x) hn hm h5
    have o : outOf weak N x = x.1.1.drawn weak n.1 m.1 x.2 := by rw [g1, g2]; rfl
    have own : Has (B.shown true) x.1.2 ∨ x.1.1.cells weak x.1.2 (outOf weak N x) ⊆ r.1.2.set := by
      by_cases c : ∃ e ∈ B.shown true, e.1 = x.1.2
      · exact .inl c
      · exact .inr fun y hy => f2 (List.mem_append_left _ (by rw [if_neg c, ← o]; exact hy))
    refine ⟨h1, by rw [List.map_cons, o, h2], h3, h4, g, fun y hy => ?_, fun y hy => f2 (List.mem_append_right _ hy), fun z hz => ?_⟩
    · rcases f1 y hy with c | ⟨z, hz, c⟩
      · refine (List.mem_append.1 c).symm.imp id fun c => ⟨x, .head _, ?_⟩
        split at c
        · cases c
        · exact o ▸ c
      · exact .inr ⟨z, .tail _ hz, c⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact own
      · rcases f3 z hz with c | c
        · rcases hm.2.2.2 _ c with c | c
          · exact .inl c
          · exact one z (.tail _ hz) x (.head _) c ▸ own
        · exact .inr c

/-- What the core asks of the box for one run. -/
def askRun (x : Shown) : Over (Code.Drawn × (ℕ → Option Code.Drawn)) :=
  (fun r => x.1.1.drawn weak r.1 (r.2 x.1.2) x.2) <$> box' (.show (handle weak x.1.1.p x.1.2))
theorem serve_askRun {α : Type} (x : Shown) (f : _ → Over α) (d : Desk) (N : Names) (hK : (keyX weak x).1 < K)
    (hu : d.Under (keyX weak x).1 x.1.2) : (Prog.bind (askRun weak x) f).serve (alone (idealHost weak K)) (d, N) =
      Prog.bind (named (keyX weak x).1 (N false)) fun n =>
        Prog.bind (namedAll ((List.range d.shares.length).filter (d.Under (keyX weak x).1 ·)) (N true)) fun l =>
          (f (x.1.1.drawn weak n.1 (nameOf l x.1.2) x.2)).serve (alone (idealHost weak K))
            ({ d with shown := (keyX weak x).1 :: d.shown }, both n.2 l) := by
  show Prog.bind (idealHost weak K (.show (keyX weak x).1) (d, N)) _ = _
  simp only [idealHost, if_pos hK]
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun n => (Law.bind_assoc ..).trans (congrArg _ (funext fun l => ?_))))
  show Prog.serve _ (f (x.1.1.drawn weak n.1 (if d.Under (keyX weak x).1 x.1.2 then nameOf l x.1.2 else 0) x.2)) _ = _
  rw [if_pos hu]; rfl
def LeftPost (xs : List Shown) (d : Desk) (r : List (Code.Drawn × (ℕ → Option Code.Drawn)) × Desk × Names) (N : Names) : Prop :=
  r.1 = xs.map (outOf weak N) ∧ r.2.2 = N ∧ ∃ sh, r.2.1 = { d with shown := sh } ∧ ∀ h ∈ sh, h ∈ d.shown ∨ ∃ x ∈ xs, (keyX weak x).1 = h
/-- The core shows runs that have a hidden input each. -/
theorem show_each (xs : List Shown) (d : Desk) (N : Names) (hx : ∀ x ∈ xs, (keyX weak x).1 < K ∧
    (List.range d.shares.length).filter (d.Under (keyX weak x).1 ·) = [x.1.2]) :
    Alike (fun r N' => LeftPost weak xs d r N' ∧ Grown (xs.map (keyX weak)) N N')
      ((xs.mapM (askRun weak)).serve (alone (idealHost weak K)) (d, N)) (canon (xs.map (keyX weak)) N) := by
  induction xs generalizing d N with
  | nil => exact .ret ⟨⟨rfl, rfl, d.shown, rfl, fun _ => .inl⟩, .nil _⟩
  | cons x xs ih =>
    obtain ⟨hK, hf⟩ := hx x List.mem_cons_self
    have hu : d.Under (keyX weak x).1 x.1.2 := by
      have := List.mem_singleton_self x.1.2
      rw [← hf] at this
      exact of_decide_eq_true (List.mem_filter.1 this).2
    rw [List.mapM_cons]
    refine (serve_askRun weak K x _ d N hK hu).symm ▸ Twin.named _ _ fun n hn => ?_
    rw [hf]
    refine (Law.bind_assoc ..).symm ▸ Twin.named _ _ fun m hm => ?_
    show Alike _ (Prog.serve _ (Prog.bind _ _) _) _
    rw [serve_bind']
    refine (ih { d with shown := (keyX weak x).1 :: d.shown } (both n.2 m.2) fun y hy => hx y (List.mem_cons_of_mem _ hy)).bind_left
      fun r N' ⟨⟨h1, h2, sh, h3, h4⟩, h5⟩ => ?_
    obtain ⟨g, g1, g2⟩ := Grown.cons (k := keyX weak x) hn hm h5
    refine ⟨⟨?_, h2, sh, h3, fun h hh => ?_⟩, g⟩
    · rw [List.map_cons, ← h1, outOf, ← g1, nameOf_ext hm.2.1 (h5.1 true)]
    · rcases h4 h hh with c | ⟨y, hy, e⟩
      · exact (List.mem_cons.1 c).symm.imp id fun e => ⟨x, List.mem_cons_self, e.symm⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, e⟩
theorem namedAll_has {Q : Type} {R : Q → Type} {ks : List ℕ} {l : List (ℕ × Dig)} (h : ∀ k ∈ ks, Has l k) :
    (namedAll ks l : Prog Q R _) = .ret l := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [namedAll, named_has (h k List.mem_cons_self)]; exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)
/-- Where all names stand, the core's calls draw nothing. -/
theorem show_found (xs : List Shown) (d : Desk) (N : Names) (hx : ∀ x ∈ xs, (keyX weak x).1 < K ∧ d.Under (keyX weak x).1 x.1.2 ∧
    Has (N false) (keyX weak x).1 ∧ ∀ ℓ, d.Under (keyX weak x).1 ℓ → Has (N true) ℓ) :
    ∃ r, LeftPost weak xs d r N ∧ (xs.mapM (askRun weak)).serve (alone (idealHost weak K)) (d, N) = .ret r := by
  induction xs generalizing d with
  | nil => exact ⟨_, ⟨rfl, rfl, d.shown, rfl, fun _ => .inl⟩, rfl⟩
  | cons x xs ih =>
    obtain ⟨hK, hu, h1, h2⟩ := hx x List.mem_cons_self
    obtain ⟨r, ⟨p1, p2, sh, p3, p4⟩, e⟩ := ih { d with shown := (keyX weak x).1 :: d.shown } fun y hy => hx y (List.mem_cons_of_mem _ hy)
    refine ⟨(outOf weak N x :: r.1, r.2), ⟨by rw [p1]; rfl, p2, sh, p3, fun h hh => ?_⟩, ?_⟩
    · rcases p4 h hh with c | ⟨y, hy, e⟩
      · exact (List.mem_cons.1 c).symm.imp id fun e => ⟨x, List.mem_cons_self, e.symm⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, e⟩
    · rw [List.mapM_cons]
      refine (serve_askRun weak K x _ d N hK hu).trans ?_
      rw [named_has h1, namedAll_has fun k hk => h2 k (of_decide_eq_true (List.mem_filter.1 hk).2)]
      refine (serve_bind' ..).trans ?_
      rw [both_eta, e]; rfl
/-- Under one hidden input that has its name, only hedges are drawn. -/
theorem canon_one {p : ℕ} {f : List (ℕ × Dig)} (hp : Has f p) (ks : List ℕ) (t : List (ℕ × Dig)) :
    canon (ks.map (p, ·)) (both f t) = Prog.bind (namedAll ks t) fun l => .ret (both f l) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    show Prog.bind (named p f) _ = _
    rw [named_has hp]
    exact (congrArg (Prog.bind (named k t)) (funext fun m => ih m.2)).trans (Law.bind_assoc ..).symm

/-! ## The runs of the corrupted party -/
variable {weak} {d : Desk} {lines : List Line} {s : Code.State} {B : Book}
def drawsOf (s : Code.State) (ℓ : ℕ) : Code.Drawn × (ℕ → Option Code.Drawn) := (ghost s ℓ).elim ((0, 0), fun _ => none) (·.2)
theorem filterMap_range {α β : Type} (l : List α) (q : α → Prop) [DecidablePred q] (f : ℕ → Option β) (u : ℕ → β) (k : ℕ)
    (h : ∀ i, ∀ a ∈ l[i]?, f (k + i) = if q a then some (u (k + i)) else none) :
    (List.range' k l.length).filterMap f = ((l.zipIdx k).filter fun x => q x.1).map fun x => u x.2 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    have := h 0 a rfl
    rw [List.length_cons, List.range'_succ, List.filterMap_cons, List.zipIdx_cons, List.filter_cons,
      ih (k + 1) fun i b hb => by rw [Nat.add_right_comm, Nat.add_assoc]; exact h (i + 1) b hb]
    rw [Nat.add_zero] at this
    rw [this]
    by_cases c : q a <;> simp [c]
theorem shown_eq (hb : Booked Y lines s) (p : ℕ) : (lines.zipIdx.filter (·.1.p = p)).zip ((List.range s.next).filterMap fun ℓ =>
    ((s.runs ℓ).filter (·.p = p)).map fun r => (r.share, r.nonces)) =
      (lines.zipIdx.filter (·.1.p = p)).map fun x => (x, drawsOf s x.2) := by
  rw [← hb.length, List.range_eq_range', filterMap_range lines (·.p = p) _ (drawsOf s) 0 fun i L hL => ?_]
  · exact (List.map_prod_left_eq_zip ..).symm
  · rw [Nat.zero_add]
    rcases hr : s.runs i with _ | r
    · have := (hb.none i).1 hr
      have := (List.getElem?_eq_some_iff.1 hL).1
      have := hb.length; omega
    · obtain ⟨L', e, q, -⟩ := hb.runs i r hr
      cases (show lines[i]? = some L from hL).symm.trans e
      simp only [drawsOf, ghost, hr, Option.map_some, Option.elim, q, Option.filter]
      by_cases c : r.p = p <;> simp [c]
theorem under_iff (hd : Desked weak d lines s) {h ℓ : ℕ} : d.Under h ℓ ↔ ∃ L ∈ lines[ℓ]?, handle weak L.p ℓ = h :=
  ⟨fun ⟨_, he, q⟩ => let ⟨L, hL, k, _⟩ := line_of hd he; ⟨L, hL, k.symm.trans q⟩,
    fun ⟨L, hL, q⟩ => let ⟨_, _, e⟩ := hd.shares ℓ L hL; ⟨_, e, q⟩⟩
/-- After the runs of `p` are shown, the book holds what the desk holds. -/
theorem Noted.show {p : ℕ} {B' : Book} {xs : List Shown} (hn : Noted weak d B s.corrupt) (hd : Desked weak d B.lines s)
    (hxs : ∀ x, x ∈ xs ↔ B.lines[x.1.2]? = some x.1.1 ∧ x.1.1.p = p ∧ x.2 = drawsOf s x.1.2) (sh : List ℕ) (hl : B'.lines = B.lines)
    (ext : ∀ b, B.shown b <+: B'.shown b) (has : ∀ x ∈ xs, Has (B'.shown true) x.1.2)
    (newF : ∀ j, Has (B'.shown false) j → Has (B.shown false) j ∨ (weak ∧ j = p) ∨ ∃ x ∈ xs, (keyX weak x).1 = j)
    (newT : ∀ j, Has (B'.shown true) j → Has (B.shown true) j ∨ ∃ x ∈ xs, x.1.2 = j)
    (set : Filled weak xs B B'.shown B'.set) :
    Noted weak { d with shown := sh } B' (p :: s.corrupt) := by
  have keep : ∀ ℓ, Done d B.set ℓ → Done d B'.set ℓ := fun ℓ k =>
    ⟨fun h r D e => let ⟨x, hx, q⟩ := k.1 h r D e; ⟨x, set.2.1 hx, q⟩,
      fun r y e => let ⟨x, hx, q⟩ := k.2 r y e; ⟨x, set.2.1 hx, q⟩⟩
  have done : ∀ ℓ, ∀ L ∈ B.lines[ℓ]?, L.p = p → Done d B'.set ℓ := fun ℓ L hL hp => by
    have hx := (hxs ((L, ℓ), drawsOf s ℓ)).2 ⟨hL, hp, rfl⟩
    obtain ⟨v, hv, e⟩ := hd.shares ℓ L hL
    rcases set.2.2 _ hx with old | sub
    · exact keep ℓ (hn.hedges ℓ old).2
    refine ⟨fun h r D e' => ?_, fun r y hy => ?_⟩
    · cases e.symm.trans e'
      exact ⟨_, sub List.mem_cons_self, rfl⟩
    · obtain ⟨L', e', v', hv', j, hj, x, hx', rfl, rfl⟩ := (hd.nonces ℓ r y).1 hy
      cases (show B.lines[ℓ]? = some L from hL).symm.trans e'
      refine ⟨((true, ℓ, _), x.2), sub (List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨j, List.mem_range.2 hj, ?_⟩)), rfl⟩
      simp only [outOf, Line.drawn, drawsOf, show ghost s ℓ = some v' from hv', Option.elim, show v'.2.2 j = some x from hx',
        Option.map_some]
  have sub : s.corrupt ⊆ p :: s.corrupt := List.subset_cons_self _ _
  refine ⟨fun y hy => ?_, fun h hh => ?_, fun ℓ hh => ?_⟩
  · rcases set.1 y hy with hy | ⟨x, hx, hy⟩
    · have := hn.right y hy
      obtain ⟨⟨_ | _, k, r⟩, y⟩ := y
      · obtain ⟨ℓ, D, e, q, rfl⟩ := this
        exact ⟨ℓ, D, e, q.ext (ext true), by rw [nameOf_ext q (ext true)]⟩
      · exact this
    · obtain ⟨hL, -, hx2⟩ := (hxs x).1 hx
      obtain ⟨v, hv, e⟩ := hd.shares _ _ hL
      have hv : ghost s x.1.2 = some v := hv
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨x.1.2, _, e, has x hx, by simp only [outOf, Line.drawn, hx2, drawsOf, hv, Option.elim]⟩
      · obtain ⟨j, hj, q⟩ := List.mem_filterMap.1 hy
        simp only [outOf, Line.drawn, hx2, drawsOf, hv, Option.elim, Option.map_map, Option.map_eq_some_iff] at q
        obtain ⟨z, hz, rfl⟩ := q
        exact (hd.nonces _ _ _).2 ⟨_, hL, v, hv, j, List.mem_range.1 hj, z, hz, rfl, rfl⟩
  · rw [hl]
    rcases newF h hh with c | ⟨w, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨(hn.hid h c).1.mono (.refl _) sub, fun ℓ u => keep ℓ ((hn.hid h c).2 ℓ u)⟩
    · subst w
      exact ⟨List.mem_cons_self, fun ℓ u => let ⟨L, hL, q⟩ := (under_iff hd).1 u; done ℓ L hL q⟩
    · obtain ⟨hL, hp, -⟩ := (hxs x).1 hx
      cases weak
      · refine ⟨⟨_, hL, hp ▸ List.mem_cons_self⟩, fun ℓ u => ?_⟩
        obtain ⟨L, hL', q⟩ := (under_iff hd).1 u
        obtain rfl : ℓ = x.1.2 := q
        exact done _ _ hL hp
      · exact ⟨hp ▸ List.mem_cons_self, fun ℓ u => let ⟨L, hL, q⟩ := (under_iff hd).1 u; done ℓ L hL (q.trans hp)⟩
  · rw [hl]
    rcases newT ℓ hh with c | ⟨x, hx, rfl⟩
    · exact ⟨(hn.hedges ℓ c).1.mono (.refl _) sub, keep ℓ (hn.hedges ℓ c).2⟩
    · obtain ⟨hL, hp, -⟩ := (hxs x).1 hx
      exact ⟨⟨_, hL, hp ▸ List.mem_cons_self⟩, done _ _ hL hp⟩
end Refine.Nilas.Seeded.Ideal
