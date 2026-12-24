import LargeRobust.Proof.Wire.Ends.Record

/-! # The caller keeps the rules of the board, on all replies -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial
open MoulinTables (Name Item)
open LargeTables (Profile Listing)
open LargeFew.Wire (Fair)
open Core (Third Firm)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {s s' : State W} {j : p.Party} {v : View W}
  {B : Rec W} {α β : Type}
attribute [local irreducible] LargeTables.index LargeTables.statistic MoulinTables.pickAt Vault.value

variable (R C) in
def Rules (Φ : α → Rec W → Prop) : Out' W α → Rec W → Prop
  | .ret a, B => Φ a B
  | .draw l k, B => ∀ b ∈ l.support, Rules Φ (k b) B
  | .ask x k, B => B.Allows R C x ∧ ∀ r, Rules Φ (k r) (B.after x r)
theorem Rules.bind {Φ : β → Rec W → Prop} {c : Out' W α} {f : α → Out' W β} (h : Rules R C (fun a B => Rules R C Φ (f a) B) c B) : Rules R C Φ (c >>= f) B := by
  induction c generalizing B with
  | ret a => exact h
  | draw l k ih => exact fun b e => ih b (h b e)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Rules.mono {Φ Φ' : α → Rec W → Prop} {c : Out' W α} (h : Rules R C Φ c B) (e : ∀ a B, Φ a B → Φ' a B) : Rules R C Φ' c B := by
  induction c generalizing B with
  | ret a => exact e _ _ h
  | draw l k ih => exact fun b z => ih b (h b z)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Rules.fair {Φ : α → Rec W → Prop} {c : Out' W α} {ok} (h : Rules R C Φ c B) : Fair (Rec.Allows R C) ok Rec.after c B := by
  induction c generalizing B with
  | ret a => trivial
  | draw l k ih => exact fun b z => ih b (h b z)
  | ask x k ih => exact ⟨h.1, fun r _ => ih r (h.2 r)⟩
variable (R C C' g key) in
def Both (s : State W) (B : Rec W) : Prop := Good C C' g key s ∧ Rc R C C' key s B
variable (R C C' g key) in
def Inv (s : State W) (B : Rec W) : Prop := s.dead ∨ Both R C C' g key s B
variable (R C C' g key) in
abbrev Ends {γ : Type} (c : Out' W (γ × State W)) (B : Rec W) : Prop := Rules R C (fun r B => Inv R C C' g key r.2 B) c B

section
variable (ok : Bounded W C C') (h : Both R C C' g key s B)
include h
theorem onward_rule {r P a B₁ u} (e : Either r s P a B₁) (hu : s.book.key ≠ none → P → r = (some a, { s with book := B₁ }) → Ends R C C' g key (u { s with book := B₁ }) B) :
    Ends R C C' g key (State.onward r u) B := by
  rcases e with ⟨rfl, -⟩ | ⟨a, b, e⟩
  · exact .inr h
  · exact e ▸ Rules.bind ((hu a b e).mono fun _ _ z => z)
theorem counting_rule {w G t u} (hu : ∀ G', Ends R C C' g key (u G') B) : Ends R C C' g key (s.counting C C' w j G t u) B :=
  ⟨fun i e => mem_filter.2 ⟨mem_univ _, (h.2.voted w i e).2⟩, fun G' => by
    show Ends R C C' g key (if _ then _ else _) B
    split_ifs; exacts [hu G', .inl trivial]⟩
theorem keying_rule {k P u} (a : B.Allows R C (.key v j k P)) (hu : P → Ends R C C' g key u B) : Ends R C C' g key (s.keying v j k P u) B :=
  ⟨a, fun b => by
    show Ends R C C' g key (if _ then _ else _) B
    split_ifs with _ z; exacts [hu z, .inl trivial, .inr h]⟩
theorem votes_rule {w} (hj : j ∉ C) (a : Told s.names w) (b : s.names.downVote C' w ∈ s.book.votes j) : Ends R C C' g key (s.votes w j) B :=
  ⟨hj, fun _ => .inr ⟨h.1, h.2.who, h.2.read, fun w' i e => by
    simp only [Rec.after, update_apply] at e; split_ifs at e with z
    · subst z; exact (mem_insert.1 e).elim (fun z => z ▸ ⟨a, b⟩) (h.2.voted _ i)
    · exact h.2.voted w' i e, h.2.opened⟩⟩
include ok
theorem sends_rule (h' : Good C C' g key s') (q : Grows s.book s'.book) (m : More s.names s'.names) (k : Kept s.book.made s.vault s'.vault)
    (new : ∀ i u, u ∈ s'.book.called i ↔ (i = j ∧ u = s'.names.down C' v) ∨ u ∈ s.book.called i) (fresh : s'.names.down C' v ∉ s.book.called j)
    (before : ∀ u ∈ s.book.called j, u.list = v.list → u = base W v.list ∨ u = v.second) {last} (hl : last ↔ s'.book.Agreed C (s'.names.down C' v)) :
    Ends R C C' g key (s'.sends R key v j last) B := by
  have who := h.2.who_more h.1 m
  have me : s'.names.down C' v ∈ s'.book.called j := (new ..).2 (.inl ⟨rfl, rfl⟩)
  obtain ⟨v₁, v₂, v₃, v₄⟩ := h'.sound.views j _ me
  have tch : s'.book.Touched j v.list := h'.sound.touched (v := s'.names.down C' v) me
  have sz := h'.sound.sized j _ tch
  have hj := (h'.sound.honest j _ fun z => by have := h'.sound.gone j _ tch _ (coin_mem _); rw [z] at this; exact this).1
  have rc : Rc R C C' key s' (B.after (.send s'.names v (vals R key s'.vault v) j last) {}) := h.2.rest q m k (fun u i => by
      simp only [Rec.after, update_apply, new]; split_ifs with z
      · subst z; simp [who]
      · rw [who, or_iff_right fun w => z (down_inj w.2)])
    (fun y e => e.symm.imp_right (by rintro rfl; exact ⟨rfl, sz, fun z e => ⟨h'.touched_named tch z e, rfl⟩, fun t => ⟨h'.later j (s'.names.down C' v) (.inl ⟨me, t⟩), rfl⟩⟩))
    (fun _ _ => .inl) fun _ _ => .inl
  have old {u} (e : u ∈ s'.book.called j) (ne : u ≠ s'.names.down C' v) : u ∈ s.book.called j := ((new ..).1 e).resolve_left fun z => ne z.2
  refine ⟨⟨mem_sdiff.2 ⟨v₁, hj⟩, sz.card, fun z => fresh ((who ..).1 z), hl.trans ⟨fun a i e => (who ..).2 (((new ..).1 (a i (mem_of_mem_erase e))).resolve_left
      fun z => ne_of_mem_erase e z.1), fun a i e => (new ..).2 (or_iff_not_imp_left.2 fun z => (who ..).1 (a (mem_erase.2 ⟨fun w => z ⟨w, rfl⟩, e⟩)))⟩,
    Rc.agrees (fun y e => (h.2.read y e).up q m k) sz, fun t => ?_, fun t => (who ..).2 (old v₂ fun z => t (congrArg View.toss z).symm),
    fun w => ⟨(v₃.third (mt down_poly.1 w)).2, (who ..).2 (old v₄ fun z => w (down_poly.1 (congrArg View.poly z).symm))⟩, fun u e a => ?_, fun a t u e t' b => ?_,
    fun a w => rc.live h'.toCore ok ⟨mt down_poly.1 w, .inl ⟨⟨j, me⟩, hl.1 a⟩⟩⟩, fun _ => .inr ⟨h', rc⟩⟩
  · have := v₃.first t; rwa [down_none (down_poly.1 (congrArg View.poly this))] at this
  · exact (before _ ((who ..).1 a) e).imp (fun z => by rwa [down_none (down_poly.1 (congrArg View.poly z))] at z)
      fun z => by rwa [down_none (down_poly.1 (congrArg View.poly z))] at z
  · refine rc.alone h'.toCore ok (h'.firm_agreed (v := s'.names.down C' v) me t (hl.1 a)) u e t' (b.imp_left fun z => ?_)
    have sub (i) (y : i ∈ B.who u) : i ∈ (B.after (.send s'.names v (vals R key s'.vault v) j last) {}).who u := (rc.who ..).2 (q.called i ((who ..).1 y))
    exact ⟨z.1.imp sub, fun i y => sub i (z.2 y)⟩
theorem bares_rule {o} (hj : j ∉ C) (f : Firm C s.book v.second) (kn : Known s.names v) (op : Opened C C' s o v) (nm : ∃ i, s.book.Touched i v.list)
    (lg : o = .long → s.book.lists j v.list.coin ≠ some (s.names.down C' v)) (sc : o = .second → v.poly = none) : Ends R C C' g key (s.bares R C' key o v j) B := by
  have hs := h.1.sound
  refine ⟨⟨hj, f.2.2.1.card, f.2.1, Rc.agrees h.2.read f.2.2.1, fun z => (h.2.who ..).2 (hs.held _ _ _ z).2.1, h.2.alone h.1.toCore ok f, ?_⟩, fun _ => .inr ⟨h.1,
    h.2.rest ⟨fun _ => subset_rfl, fun _ => subset_rfl, fun _ => subset_rfl, subset_rfl, subset_rfl, subset_rfl⟩ .refl .refl h.2.who
      (fun y e => e.symm.imp_right (by rintro rfl; exact ⟨rfl, f.2.2.1, fun z e => ⟨h.1.touched_named nm.choose_spec z e, rfl⟩, fun _ => ⟨kn, rfl⟩⟩)) (fun _ _ => .inl)
      fun _ _ e => e.symm.imp_right (by rintro ⟨⟩; exact ⟨kn, op⟩)⟩⟩
  cases o with
  | second =>
    have q := (hs.opened v op).1; have w := sc rfl
    have third {u : View W} (e : u.list = v.list) (a : Third C s.book u) : False := a.2.elim (fun z => hs.no_release ok q w e a.1 z.2) fun z =>
      a.1 (hs.one_burn ok q z (e ▸ .refl _) ▸ w)
    obtain ⟨i, m, z⟩ := hs.member ok q f.2.2.1.card
    refine ⟨w, fun u e a => ⟨fun d => third (u := s.names.down C' u) e (h.2.third h.1.toCore ok a (.inl d)), fun o d => ?_⟩, i, m, fun u e a b => ?_⟩
    · by_cases l : o = .long
      · subst l
        obtain ⟨k, d⟩ := (h.2.opened _ _ d).2
        obtain ⟨-, -, r, x₁, x₂, x₃⟩ := hs.unlocks k _ d
        obtain ⟨u', y₁, y₂⟩ := h.1.asked _ r x₁ (by simp [x₃])
        exact third (y₁.trans (x₂.trans e)) y₂
      · exact third (u := s.names.down C' u) e (h.2.third h.1.toCore ok a (.inr ⟨o, l, d⟩))
    · have c := (h.2.who ..).1 b
      exact a (down_poly.1 ((hs.how i v z (e ▸ (hs.views i _ c).2.1 :)).2 w _ c e))
  | third => exact h.2.live h.1.toCore ok ⟨mt down_poly.1 op.2, .inr op.1⟩
  | fourth =>
    obtain ⟨P, op⟩ := op
    have a : Third C s.book (s.names.down C' v) := ⟨(h.1.pass_burn ok op).2, .inr (h.1.pass_burn ok op).1⟩
    refine ⟨h.2.live h.1.toCore ok a, ?_⟩
    obtain ⟨w, t, ag⟩ := h.1.used
    obtain ⟨r, y, c, z, -, -, -, -, x₅, x₆, x₇⟩ := t.only_passes hs ok (.inl ⟨P, op⟩)
    obtain ⟨_, _, c', _, -, -, -, -, -, y₆, -, y₈, y₉, -⟩ := h.1.third_true ok a
    cases x₅.symm.trans y₆
    have := ag.passes x₆ x₇
    rwa [y₈, ← y₉, down_number] at this
  | long => exact lg rfl
theorem asks {l} (a : Almost C C' g key s' l) (hk : s'.book.key ≠ none) (t : Third C s'.book v) (e : l = v.list) (q : Grows s.book s'.book) (c : s'.book.called = s.book.called)
    (n : s'.names = s.names) (w : s'.vault = s.vault) : Both R C C' g key (s'.ask C C' key l) B ∧ Grows s'.book (s'.ask C C' key l).book ∧ (s'.ask C C' key l).names = s.names ∧
      (s'.ask C C' key l).book.lists = s'.book.lists := by
  subst e
  obtain ⟨x, y, B₁, z, z₁, -, z₃, -⟩ := a.ask ok hk t
  have := y.grows
  refine ⟨⟨x, h.2.up h.1 ⟨fun i => (q.called i).trans (this.called i), fun i => (q.votes i).trans (this.votes i), fun i => (q.told i).trans (this.told i),
    q.opened.trans this.opened, q.made.trans this.made, q.committed.trans this.committed⟩ ?_ ?_ ?_⟩, this, ?_, ?_⟩ <;> rw [z]
  exacts [n ▸ .refl, w ▸ .refl, z₁.trans c, n, z₃]
omit ok h in
theorem burnt_facts (h : Good C C' g key s) {d} (a : s.book.All j d.list (.burnt d)) : j ∉ C ∧ Known s.names d ∧ s.book.Touched j d.list ∧ s.names.item (.kit d.kit) ≠ none :=
  have b := (h.full.burnt j _ d (a _ (coin_mem _))).1
  have t : s.book.Touched j d.list := .inr ⟨d, b, rfl⟩
  ⟨(h.sound.honest j _ (all_some a _ (coin_mem _))).1, h.later j d (.inr b), t, h.touched_named t _ (kit_mem (h.sound.sized j _ t).one)⟩
theorem act_rule (x : Move W) : Ends R C C' g key (s.act R g C C' Q key x) B := by
  have hs := h.1.sound
  have up {B₁} (a : Good C C' g key { s with book := B₁ }) (q : Next C s.book B₁) (e : B₁.called = s.book.called) : Both R C C' g key { s with book := B₁ } B :=
    ⟨a, h.2.up h.1 q.grows .refl .refl e⟩
  cases x with
  | hash => exact ⟨trivial, fun _ => .inr h⟩
  | hold j y x =>
    refine .inr ?_
    rcases run_hold (C' := C') (key := key) (s := s) (j := j) (C := C) y with ⟨e, -⟩ | ⟨-, a, e⟩ <;> simp only [e]
    · exact h
    · have c := Either.core e h.1.toCore ok; exact ⟨h.1.hold ok c, h.2.up h.1 c.1.grows (more_named ..) .refl rfl⟩
  | list j l =>
    simp only [State.act]
    refine onward_rule h (run_list l) fun _ a e => ?_
    have c := Either.core e h.1.toCore ok
    have no {u} (z : u ∈ s.book.called j) : u.list ≠ l := fun x => hs.fresh a.2.2 (hs.touched z) (x ▸ .refl _)
    exact sends_rule ok h (h.1.list ok a c rfl) c.1.grows .refl .refl (fun i u => by dsimp only; split_ifs <;> exact send_called) (fun z => no z rfl)
      (fun u z w => (no z w).elim) .rfl
  | number j n t y =>
    simp only [State.act]
    by_cases a : s.book.key ≠ none ∧ ∃ v, s.book.Numbers j n v
    swap
    · intro r hr
      rw [State.law, number_refused a, lawWith_pure, PMF.pure_map] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr; exact .inr h
    obtain ⟨hk, v, a⟩ := a
    intro r hr
    obtain ⟨B₁, V, e, c, k, -⟩ := h.1.law ok _ hr
    obtain ⟨μ, w⟩ := law_number' (C := C) (C' := C') (Q := Q) (g := g) (key := key) (x := t) hk a
    rw [w] at hr
    obtain ⟨⟨π, V'⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨rfl, rfl, -⟩ := State.mk.inj e
    obtain ⟨e₀, e₁, e₂, -⟩ := afterNumber_eq (C := C) (key := key) (V := V') (B := s.book) (j := j) (n := n) (v := v.tossed t π) (t := t)
    obtain ⟨x₁, -, x₃⟩ := hs.held j n v a.list
    have np : (v.tossed t π).poly = none := by rw [hs.numbers_base a]; rfl
    have bs {u} (z : u ∈ s.book.called j) (l : u.list = v.list) : u = base W v.list := by
      have e := hs.numbers_base a
      rcases x₃ u z l with y | y | y; exacts [y, by rw [y, e]; rfl, y.trans e]
    simp only [Prog.bind]
    rw [State.onward, if_pos e₀]
    refine Rules.bind (Rules.mono ?_ fun _ _ z => z)
    rw [show (afterNumber C key V' s.book j n (v.tossed t π) t).2.lists j n = some (v.tossed t π) by rw [e₂, send_lists, if_pos ⟨rfl, x₁.symm⟩]]
    exact sends_rule (v := v.tossed t π) ok h (h.1.number (y := y) ok a c) c.1.grows (more_name ..) k (fun i u => by rw [down_none np]; exact e₁ ▸ send_called)
      (fun z => by rw [down_none np] at z; cases congrArg View.toss (bs z rfl)) (fun u z l => .inl (bs z l)) (by rw [down_none np])
  | release j n P k =>
    simp only [State.act]
    rcases ho : s.book.lists j n with _ | v
    · exact .inr h
    simp only [Option.elim_some]
    split_ifs with a
    swap; · exact .inr h
    obtain ⟨x₁, x₂, x₃⟩ := hs.held j n v ho
    refine keying_rule h ⟨(h.2.who ..).2 ((down_none a.2.1).symm ▸ x₂), a.1, fun z => ?_⟩ fun _ => onward_rule h (run_release ho _) fun hk ⟨c, t, _⟩ e => ?_
    · rw [Rec.Shown, if_pos a.2.1] at z
      refine z.imp (fun z => (h.2.opened .second v z).2) fun ⟨d, y, m, e, w⟩ => ?_
      rw [h.2.done, down_none a.2.1] at d
      obtain ⟨r, y', y₁, y₂⟩ := h.1.full.numbered j v x₂ a.2.1 a.1 d.2
      obtain ⟨u, td, ag⟩ := h.1.used
      rw [Rec.TrueCoin, (h.2.read y m).1, e] at w
      obtain ⟨t, w, w'⟩ := Option.map_eq_some_iff.1 w
      exact ⟨r, x₁ ▸ y₁, _, y₂, rfl, w.trans (congrArg some ((R.enc.injective w').trans (ag.coins _ _ (td.records _ r y₁).coin)))⟩
    have c := Either.core e h.1.toCore ok
    have dn : v.third ((s.names.down C' (v.third P)).poly.getD 0) = s.names.down C' (v.third P) := rfl
    rw [dn] at c ⊢
    obtain ⟨al, gd⟩ := h.1.release ok t c
    have bf (u) (z : u ∈ s.book.called j) (l : u.list = v.list) : u = base W v.list ∨ u = (v.third P).second := by
      have e : (v.third P).second = v := View.second_eq a.2.1
      rcases x₃ u z l with y | y | y; exacts [.inl y, .inr y, .inr (y.trans e.symm)]
    have fr : s.names.down C' (v.third P) ∉ s.book.called j := fun z => by rcases bf _ z rfl with y | y <;> cases congrArg View.poly y
    dsimp only
    split_ifs with l
    · obtain ⟨x, y, B₁, z, z₁, -⟩ := Almost.ask (v := s.names.down C' (v.third P)) al ok hk ⟨nofun, .inl ⟨⟨j, send_called.2 (.inl ⟨rfl, rfl⟩)⟩, l⟩⟩
      have q := c.1.grows; have q' := y.grows
      erw [z] at x q' ⊢
      exact sends_rule ok h x ⟨fun i => (q.called i).trans (q'.called i), fun i => (q.votes i).trans (q'.votes i), fun i => (q.told i).trans (q'.told i),
        q.opened.trans q'.opened, q.made.trans q'.made, q.committed.trans q'.committed⟩ .refl .refl (fun i u => z₁ ▸ send_called) fr bf
        ⟨fun a i m => z₁ ▸ a i m, fun _ => l⟩
    · exact sends_rule ok h (gd l) c.1.grows .refl .refl (fun i u => send_called) fr bf .rfl
  | burn j v G t y =>
    have h' : Both R C C' g key { s with names := s.names.name v y } B :=
      ⟨h.1.names (more_name ..), h.2.up h.1 (Next.grows (C := C) (.quiet .same)) (more_name ..) .refl rfl⟩
    refine counting_rule h' fun G' => onward_rule h' run_burn fun _ a e => ?_
    have c := Either.core e h'.1.toCore ok
    have mk := h'.1.burn_marks ok a
    exact votes_rule ⟨h'.1.burn (v := (s.names.name v y).down C' v) ok (known_name _ v y) mk c, h'.2.up h'.1 c.1.grows .refl .refl rfl⟩ (hs.honest j _ (mk _ (coin_mem _))).1 (known_name _ v y)
      (vote_votes.2 (.inl ⟨rfl, rfl⟩))
  | dispute j v G t =>
    refine counting_rule h fun G' => onward_rule h run_dispute fun hk a e => ?_
    have c := Either.core e h.1.toCore ok
    obtain ⟨hj, kn, tc, -⟩ := burnt_facts h.1 a.1
    have q : s.book.Quorum C (.burn (s.names.down C' v)) := ⟨_, a.2⟩
    by_cases w : v.poly = none
    · simp only [down_poly, w, if_true] at c ⊢
      have b := up (h.1.still ok c rfl rfl rfl (fun _ _ => id) fun _ _ => .inl) c.1 rfl
      exact bares_rule ok b hj (b.1.firm_burn ok (v := s.names.down C' v) q) kn (.inl (down_none w).symm) ⟨j, tc⟩ nofun fun _ => w
    · simp only [down_poly, w, if_false] at c ⊢
      obtain ⟨b, gr, n, -⟩ := asks ok h (h.1.tells ok c) hk (v := s.names.down C' v) ⟨mt down_poly.1 w, .inr q⟩ rfl c.1.grows rfl rfl rfl
      have q' := Quorum.up (Quorum.up q c.1.grows) gr
      exact bares_rule ok b hj (b.1.firm_burn ok (v := s.names.down C' v) q') (n ▸ kn) ⟨n ▸ q', w⟩ ⟨j, .inr ⟨_, gr.votes j (h.1.full.burnt j _ _ (a.1 _ (coin_mem _))).1, rfl⟩⟩
        nofun nofun
  | pass j v P =>
    simp only [State.act]
    refine onward_rule h (run_pass _) fun _ a e => ?_
    have c := Either.core e h.1.toCore ok
    obtain ⟨hj, kn, -, kt⟩ := burnt_facts h.1 a.1.burnt
    exact votes_rule (up (h.1.vote ok (fun _ e => by cases e) c) c.1 rfl) hj ⟨kn, kt⟩ (vote_votes.2 (.inl ⟨rfl, rfl⟩))
  | finish j v P G t =>
    refine counting_rule h fun G' => onward_rule h (run_finish _) fun _ a e => ?_
    have c := Either.core e h.1.toCore ok
    obtain ⟨hj, kn, tc, -⟩ := burnt_facts h.1 a.2.1
    have b := up (h.1.still ok c rfl rfl rfl (fun _ _ => id) fun _ _ => .inl) c.1 rfl
    exact bares_rule ok b hj (b.1.firm_burn ok (v := s.names.down C' v) (h.1.pass_burn ok ⟨_, a.2.2⟩).1) kn ⟨_, _, a.2.2⟩ ⟨j, tc⟩ nofun nofun
  | «show» j n k =>
    simp only [State.act]
    rcases ho : s.book.lists j n with _ | v
    · exact .inr h
    simp only [Option.elim_some]
    split_ifs with a
    swap; · exact .inr h
    obtain ⟨x₁, x₂, -⟩ := hs.held j n v ho
    have sp := (hs.views j v x₂).2.2.1.third a
    refine keying_rule h ⟨(h.2.who ..).2 (down_up.symm ▸ x₂), sp.2, fun z => ?_⟩ fun _ => onward_rule h (run_show ho) fun _ _ e => ?_
    · rw [Rec.Shown, if_neg fun w => a (by simpa [Names.up] using w)] at z
      have fin (t : Third C s.book v) (as : Asked s.book v.list) (b : s.vault.Bit v.kit v.number) : s.Passed n v := by
        obtain ⟨r, y, c, _, y₁, y₂, y₃, -, -, y₆, -, -, y₉, -⟩ := h.1.third_true ok t
        obtain ⟨r', z₁, -, z₃⟩ := as; cases y₁.symm.trans z₁
        obtain ⟨b', z₃⟩ := Option.ne_none_iff_exists'.1 z₃
        exact ⟨r, x₁ ▸ y₁, y₂, z₃.trans (congrArg some ((h.1.passed_true ok y₁ y₃ y₆ z₃).2 (y₉ ▸ b)))⟩
      rcases z with z | ⟨d, y, m, e, w⟩
      · obtain ⟨P, z⟩ := (h.2.opened _ _ z).2
        rw [down_up] at z
        have t : Third C s.book v := ⟨a, .inr (h.1.pass_burn ok z).1⟩
        obtain ⟨i, b⟩ := hs.voter ok z
        obtain ⟨w, td, ag⟩ := h.1.used
        obtain ⟨r, y, c, _, -, -, -, -, y₅, y₆, y₇⟩ := td.only_passes hs ok (.inl ⟨P, z⟩)
        obtain ⟨_, _, c', _, -, -, -, -, -, z₆, -, z₈, z₉, -⟩ := h.1.third_true ok t
        cases y₅.symm.trans z₆
        exact fin t (h.1.told i v (hs.passes i v P b).1) (by have := ag.passes y₆ y₇; rwa [z₈, ← z₉] at this)
      · rw [h.2.done, down_up] at d
        rw [(h.2.read y m).1, e, ← vals_down (N := s.names) (C' := C'), down_up] at w
        exact fin ⟨a, .inl d⟩ (h.1.agreed j v x₂ a d.2) w
    have c := Either.core e h.1.toCore ok
    have tc := hs.touched x₂
    exact votes_rule (up (h.1.vote ok (fun _ e => by cases e) c) c.1 rfl) (hs.honest j _ fun z => by have := hs.gone j _ tc _ (coin_mem _); rw [z] at this; exact this).1
      (h.1.later j v (.inl ⟨x₂, sp.1⟩)) (vote_votes.2 (.inl ⟨rfl, congrArg Vote.unlock down_up⟩))
  | help j v G t =>
    refine counting_rule h fun G' => onward_rule h run_help fun _ a e => ?_
    have c := Either.core e h.1.toCore ok
    obtain ⟨i, m⟩ := honest_one ok.few a.votes.1
    have z := a.votes.2 i m
    have u := hs.unlocks i _ z
    have b := up (h.1.help ok a c) c.1 rfl
    exact bares_rule ok b (hs.honest j (.attempt v.attempt) (by rcases a.mark with w | w <;> exact fun z => nomatch w.symm.trans z)).1 (b.1.firm_unlock ok (v := s.names.down C' v) z)
      (h.1.later i (s.names.down C' v) (.inl ⟨u.1, a.witness.2.1⟩)) ⟨i, z⟩ ⟨i, hs.touched (v := s.names.down C' v) u.1⟩ (fun _ w => a.witness.2.2 _ w rfl) nofun
  | call x =>
    simp only [State.act]
    split_ifs with hx
    swap; · exact .inr h
    intro r hr
    obtain ⟨B₁, V, e, c, k, z⟩ := h.1.law ok x hr
    exact .inr ⟨(z hx).2, e ▸ h.2.up h.1 c.1.grows .refl k (z hx).1.called⟩
end
theorem outer_fair (ok : Bounded W C C') (A : Player W (Bytes × Sig)) {all} : Fair (Rec.Allows R C) all Rec.after (outer R g C C' Q A) {} := by
  refine Rules.fair (Φ := fun _ _ => True) fun key _ => Rules.bind (c := A.serve _ _) (Rules.mono (Φ := fun _ _ => True) ?_ fun _ _ _ _ _ => trivial)
  suffices ∀ s B, Inv R C C' g key s B → Rules R C (fun _ _ => True) (A.serve (host R g C C' Q key) s) B from this _ _ (.inr ⟨.first, by constructor <;> simp⟩)
  induction A with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun s B h b _ => ih b s B h
  | ask x k ih =>
    intro s B h
    refine Rules.bind (Rules.mono (Φ := fun r B => Inv R C C' g key r.2 B) ?_ fun r B z => ih r.1 r.2 B z)
    rcases x with x | x
    · exact h
    · simp only [host, State.move]; split_ifs with d
      exacts [h, act_rule ok (h.resolve_left d) x]

end LargeRobust.Wire.Ends
