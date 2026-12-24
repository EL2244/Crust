import Glaze.Game.Quantum.Proof.Pool.TiedInv
/-! # What stays true as the lists grow -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (Grows)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public}
/-- The second state extends the first. -/
structure Later (c : Clerk Γ) (value : Label Γ → Ext) (co : CoinSt Γ) (c' : Clerk Γ) (value' : Label Γ → Ext) (co' : CoinSt Γ) : Prop where
  made : ∀ h v, c.made h = some v → c'.made h = some v ∧ value' h = value h ∧ shiftOf c' h = shiftOf c h
  opened : ∀ h y, c.opened h = some y → c'.opened h = some y
  found : ∀ y, c.found y ≠ none → c'.found y = c.found y
  stand : ∀ y, c.stand y ≠ none → c'.stand y = c.stand y
  written : Grows c.written c'.written
  coins : ∀ id q, co.coins id = some q → ∃ q', co'.coins id = some q' ∧ q'.set = q.set ∧ q'.blocks = q.blocks ∧ q.taken ⊆ q'.taken ∧
    (q.shares ≠ none → q'.shares ≠ none)
variable {c c' c'' : Clerk Γ} {value value' value'' : Label Γ → Ext} {co co' co'' : CoinSt Γ} {own own' : Party Γ.ρ → Label Γ → Dig → Prop}
  {listed listed' : Set (Label Γ × Dig)} {h : Label Γ} {cm : Dig} {i : Party Γ.ρ} {id : B32} {p p' : Seat Γ} {T : Tab (Ora₂.Ans (Γ := Γ))}
theorem Later.refl : Later c value co c value co :=
  ⟨fun _ _ e => ⟨e, rfl, rfl⟩, fun _ _ e => e, fun _ _ => rfl, fun _ _ => rfl, .refl _, fun _ q e => ⟨q, e, rfl, rfl, Subset.rfl, fun e => e⟩⟩
theorem Later.trans (a : Later c value co c' value' co') (b : Later c' value' co' c'' value'' co'') : Later c value co c'' value'' co'' where
  made h v e := let ⟨x, y, z⟩ := a.made h v e; let ⟨x', y', z'⟩ := b.made h v x; ⟨x', y'.trans y, z'.trans z⟩
  opened h y e := b.opened h y (a.opened h y e)
  found y e := (b.found y (a.found y e ▸ e)).trans (a.found y e)
  stand y e := (b.stand y (a.stand y e ▸ e)).trans (a.stand y e)
  written z v e := b.written z v (a.written z v e)
  coins id q e := let ⟨q', e', x, y, z, w⟩ := a.coins id q e; let ⟨q'', e'', x', y', z', w'⟩ := b.coins id q' e'
    ⟨q'', e'', x'.trans x, y'.trans y, z.trans z', w' ∘ w⟩
theorem Later.size (a : Later c value co c' value' co') {m} (e : sizeOf' co id = some m) : sizeOf' co' id = some m := by
  obtain ⟨q, u, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨q', e', -, x, -⟩ := a.coins id q u
  rw [sizeOf', e', Option.map_some, x]
theorem Later.write (a : Later c value co c' value' co') {z} (e : c.written z ≠ none) : c'.written z ≠ none := a.written.eq e ▸ e
theorem Marks.free (m : Marks g C own c value listed) (e : c.made h = some cm) : c.stand (h, cm) = none := by
  by_contra x
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 x
  exact (m.found h cm (mt (m.stands h cm (m.stand h cm y hy).1).2 x)).2 e
theorem Marks.seen (m : Marks g C own c value listed) (e : c.stand (h, cm) ≠ none) : c.found (h, cm) ≠ none := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 e
  exact mt (m.stands h cm (m.stand h cm y hy).1).2 e
section
variable (a : Later c value co c' value' co') (m : Marks g C own c value listed) (m' : Marks g C own' c' value' listed')
include a m'
theorem Later.unmade (e : c.found (h, cm) ≠ none) : c'.made h ≠ some cm := (m'.found h cm (a.found _ e ▸ e)).2
theorem Later.held (e : c.made h = some cm ∨ c.stand (h, cm) ≠ none) : c'.made h = some cm ∨ c'.stand (h, cm) ≠ none :=
  e.imp (fun e => (a.made h cm e).1) fun e => a.stand _ e ▸ e
include m
theorem Later.standing (e : c.made h = some cm ∨ c.stand (h, cm) ≠ none) (x) : c'.standing h cm x = c.standing h cm x := by
  unfold Clerk.standing
  rcases e with e | e
  · rw [m.free e, m'.free (a.made h cm e).1]
  · rw [a.stand _ e]
theorem Later.secret (e : c.made h = some cm ∨ c.stand (h, cm) ≠ none) (o : c'.opened h = c.opened h) : c'.secret h cm = c.secret h cm := by
  unfold Lists.secret
  rcases e with e | e
  · rw [if_pos e, if_pos (a.made h cm e).1, o]
  · rw [if_neg (m.found h cm (m.seen e)).2, if_neg (a.unmade m' (m.seen e)), a.found _ (m.seen e), o]
theorem Known.later {x} (e : Known c h cm x) : Known c' h cm x := by
  refine ⟨?_, a.held m' e.2⟩
  rcases o : c.opened h with _ | y
  · have s := e.1
    unfold Lists.secret at s ⊢
    rcases e.2 with e | e
    · simp [e, o] at s
    · rw [if_neg (m.found h cm (m.seen e)).2, o] at s
      rw [if_neg (a.unmade m' (m.seen e)), a.found _ (m.seen e)]
      obtain ⟨y, hy, s⟩ := Option.bind_eq_some_iff.1 s
      rw [hy, Option.bind_some, show y.2 = some x by simpa using s]; rfl
  · rw [a.secret m m' e.2 ((a.opened h y o).trans o.symm)]; exact e.1
theorem Later.tossIn {L : Party Γ.ρ → Option (Dig × Dig × B32)} (e : ∀ l y, L l = some y → Known c (0, id, l) y.2.1 y.2.2) :
    tossIn c' id L = tossIn c id L := funext fun l => by
  unfold Pool.tossIn
  rcases x : L l with _ | y
  · rfl
  · simp only [Option.map_some, a.standing m m' (e l y x).2]
theorem Later.checkIn {L : Party Γ.ρ → Option (Dig × B32)} (e : ∀ l y, L l = some y → Known c (1, id, l) y.1 y.2) :
    checkIn c' id L = checkIn c id L := funext fun l => by
  unfold Pool.checkIn
  rcases x : L l with _ | y
  · rfl
  · simp only [Option.map_some, a.standing m m' (e l y x).2]
theorem Pages.later (P : Pages c co T) (w : c'.written = c.written) : Pages c' co' T where
  under := w ▸ P.under
  pads := w ▸ P.pads
  checkPad := w ▸ P.checkPad
  toss tr id L sd e := by
    rw [w] at e ⊢
    obtain ⟨x, y, z, n, s, r⟩ := P.toss tr id L sd e
    exact ⟨fun l y e => (x l y e).later a m m', by rw [a.tossIn m m' x]; exact y, z, n, a.size s, r⟩
  tossed tr id L' e := by
    obtain ⟨L, x, y⟩ := P.tossed tr id L' e
    obtain ⟨sd, x'⟩ := Option.ne_none_iff_exists'.1 x
    exact ⟨L, w ▸ x, by rw [a.tossIn m m' (P.toss _ _ _ _ x').1, y]⟩
  check id sd L sd' e := by
    rw [w] at e ⊢
    obtain ⟨x, y, n, s, r⟩ := P.check id sd L sd' e
    exact ⟨fun l y e => (x l y e).later a m m', by rw [a.checkIn m m' x]; exact y, n, a.size s, r⟩
  checked id sd L' e := by
    obtain ⟨L, x, y⟩ := P.checked id sd L' e
    obtain ⟨sd, x'⟩ := Option.ne_none_iff_exists'.1 x
    exact ⟨L, w ▸ x, by rw [a.checkIn m m' (P.check _ _ _ _ x').1, y]⟩
theorem Sits.later (s : Sits g C K c value co i id p p') (ch : c'.chair i id = c.chair i id) (la : co'.lam (id, i) = co.lam (id, i)) :
    Sits g C K c' value' co' i id p p' := { s with
  coins := by
    obtain ⟨q, e, x, y, z, w, u⟩ := s.coins
    obtain ⟨q', e', x', y', z', w'⟩ := a.coins id q e
    exact ⟨q', e', x'.trans x, y' ▸ y, z' z, w, w' u⟩
  free := la ▸ s.free
  empty := ch ▸ s.empty
  chair := ch ▸ s.chair
  first := fun e => ⟨(a.made _ _ (s.first e).1).1, (a.made _ _ (s.first e).2).1⟩
  fifth := fun e => ⟨(a.made _ _ (s.fifth e).1).1, (a.made _ _ (s.fifth e).1).2.1.trans (s.fifth e).2⟩
  lines := fun e l hl kind hk => ⟨a.held m' (s.lines e l hl kind hk).1, by
    rw [a.standing m m' (s.lines e l hl kind hk).1]; exact (s.lines e l hl kind hk).2⟩
  seeded := fun e l hl n hn => a.write (s.seeded e l hl n hn)
  commits := fun e q hq => by
    obtain ⟨x, y⟩ := s.commits e q (ch ▸ hq)
    refine ⟨fun l hl => ?_, (sum_congr rfl fun l hl => ?_).trans y⟩ <;> have x := x l hl <;> by_cases u : c.made (2, id, l) = some (p.commits l)
    · rw [if_pos u] at x; rwa [if_pos (a.made _ _ u).1]
    · rw [if_neg u] at x; rw [if_neg (a.unmade m' x.1), a.found _ x.1]; exact x
    · rw [if_pos u, if_pos (a.made _ _ u).1, (a.made _ _ u).2.2]
    · rw [if_neg u] at x; rw [if_neg u, if_neg (a.unmade m' x.1), foundValue, a.found _ x.1, foundValue] }
theorem Later.secrets {kind S} {cms : Party Γ.ρ → Dig} (e : ∀ l ∈ S, c.made (kind, id, l) = some (cms l) ∨ c.stand ((kind, id, l), cms l) ≠ none)
    (o : ∀ l, c'.opened (kind, id, l) = c.opened (kind, id, l)) {x'} (s : c'.secrets kind id S cms = some x') :
    ∃ x, c.secrets kind id S cms = some x ∧ ∀ l ∈ S, x' l = x l := by
  unfold Lists.secrets at s ⊢
  have y (l) (hl : l ∈ S) := a.secret m m' (e l hl) (o l)
  split_ifs at s with u
  exact ⟨_, if_pos fun l hl => y l hl ▸ u l hl, fun l hl => by rw [← Option.some.inj s]; dsimp only; rw [y l hl]⟩
omit a m m' in
theorem onSet_congr {S : Finset (Party Γ.ρ)} {f f' : Party Γ.ρ → α} (e : ∀ l ∈ S, f l = f' l) : onSet S f = onSet S f' :=
  funext fun l => by unfold onSet; split_ifs with x; exacts [congrArg some (e l x), rfl]
theorem Tossed.later (t : Tossed g k c id p) (s : Sits g C K c value co i id p p') (o : ∀ l, c'.opened (0, id, l) = c.opened (0, id, l)) :
    Tossed g k c' id p := fun e x' hx => by
  obtain ⟨x, hx, y⟩ := a.secrets m m' (fun l hl => (s.lines e l hl 0 (by decide)).1) o hx
  rw [onSet_congr fun l hl => by rw [y l hl]]
  exact a.write (t e x hx)
theorem Checked.later (t : Checked c id p) (s : Sits g C K c value co i id p p') (o : ∀ l, c'.opened (1, id, l) = c.opened (1, id, l)) :
    Checked c' id p := fun e x' hx => by
  obtain ⟨x, hx, y⟩ := a.secrets m m' (fun l hl => (s.lines (by omega) l hl 1 (by decide)).1) o hx
  rw [onSet_congr fun l hl => by rw [y l hl]]
  obtain ⟨sd, u, v⟩ := t e x hx
  exact ⟨sd, a.written _ _ u, a.write v⟩
end

/-! ## Changes of the lists on commitments -/
theorem Marks.owners (m : Marks g C own c value listed) (e : ∀ i h cm, own i h cm → own' i h cm) : Marks g C own' c value listed :=
  { m with stand := fun h cm y x => let ⟨a, b, u, i, v, w⟩ := m.stand h cm y x; ⟨a, b, u, i, v, e _ _ _ w⟩ }
/-- Other parts of the state change. -/
theorem Marks.congr (m : Marks g C own c value listed) (e₁ : c'.made = c.made) (e₂ : c'.opened = c.opened) (e₃ : c'.found = c.found)
    (e₄ : c'.stand = c.stand) (e₅ : c'.chair = c.chair) : Marks g C own c' value listed :=
  ⟨by unfold shiftOf; rw [e₁, e₅]; exact m.made, by rw [e₁, e₂]; exact m.opened, by rw [e₁, e₃]; exact m.found, by rw [e₃, e₄]; exact m.stands,
    by rw [e₂, e₄]; exact m.stand⟩
theorem chair_sit (c : Clerk Γ) (i id q) : (c.sit i id q).chair i id = some q := by simp [Clerk.sit]
theorem chair_sit_ne (c : Clerk Γ) (q) {j id'} (e : ¬ (j = i ∧ id' = id)) : (c.sit i id q).chair j id' = c.chair j id' := by
  by_cases x : j = i
  · subst x; simp [Clerk.sit, update_of_ne fun y => e ⟨rfl, y⟩]
  · simp [Clerk.sit, update_of_ne x]
theorem seats_sit (u : Up Γ) (i id q) : (u.sit i id q).seats i id = some q := by simp [Up.sit]
theorem seats_sit_ne (u : Up Γ) (q) {j id'} (e : ¬ (j = i ∧ id' = id)) : (u.sit i id q).seats j id' = u.seats j id' := by
  by_cases x : j = i
  · subst x; simp [Up.sit, update_of_ne fun y => e ⟨rfl, y⟩]
  · simp [Up.sit, update_of_ne x]
theorem shiftOf_sit {q : Chair Γ} (e : h = (2, id, i) → q.shift = shiftOf c h) : shiftOf (c.sit i id q) h = shiftOf c h := by
  obtain ⟨kind, id', j⟩ := h
  by_cases x : j = i ∧ id' = id
  · obtain ⟨rfl, rfl⟩ := x
    by_cases y : kind = 2
    · subst y; rw [← e rfl]; simp [shiftOf, chair_sit]
    · simp [shiftOf, y]
  · simp only [shiftOf, chair_sit_ne c q x]
theorem Marks.sit (m : Marks g C own c value listed) {q : Chair Γ} (e : c.made (2, id, i) ≠ none → q.shift = shiftOf c (2, id, i) ∧ 5 ≤ q.step) :
    Marks g C own (c.sit i id q) value listed := { m with
  made := fun h v x => by
    obtain ⟨a, b, u, w⟩ := m.made h v x
    refine ⟨a, by rw [shiftOf_sit fun y => by subst y; exact (e (by simp [show c.made _ = _ from x])).1]; exact b, u, ?_⟩
    by_cases y : h.2.2 = i ∧ h.2.1 = id
    · obtain ⟨kind, id', j⟩ := h
      obtain ⟨rfl, rfl⟩ := y
      exact ⟨q, chair_sit .., fun y => by subst y; exact (e (by simp [show c.made _ = _ from x])).2⟩
    · rwa [chair_sit_ne c q y] }
theorem Later.sit {q : Chair Γ} (e : c.made (2, id, i) ≠ none → q.shift = shiftOf c (2, id, i)) : Later c value co (c.sit i id q) value co :=
  { (Later.refl : Later c value co c value co) with made := fun h v x => ⟨x, rfl, shiftOf_sit fun y => by subst y; exact e (by simp [x])⟩ }
theorem Owner.sit {q : Chair Γ} (e : ∀ q₀, c.chair i id = some q₀ → 2 ≤ q₀.step → 2 ≤ q.step ∧ q.lines = q₀.lines) (j h cm) (o : Owner c j h cm) :
    Owner (c.sit i id q) j h cm := by
  obtain ⟨q₀, a, b, x⟩ := o
  by_cases y : j = i ∧ h.2.1 = id
  · obtain ⟨rfl, rfl⟩ := y
    exact ⟨q, chair_sit .., (e q₀ a b).1, (e q₀ a b).2 ▸ x⟩
  · exact ⟨q₀, (chair_sit_ne c q y).trans a, b, x⟩
/-- An honest commitment opens. -/
theorem Marks.show (m : Marks g C own c value listed) (e : c.made h = some cm) (fine : ¬ ∀ j : Fin 32, j ≠ 0 → g.salt h j = 0) :
    Marks g C own { c with opened := update c.opened h (some (g.salt h, value h, cm)) } value listed := { m with
  opened := fun h' y x => by
    by_cases u : h' = h
    · subst u; obtain rfl : _ = y := by simpa using x
      exact ⟨e, rfl, rfl⟩
    · exact m.opened h' y (by simpa [update_of_ne u] using x)
  stand := fun h' cm' y x => by
    obtain ⟨a, b, u, w⟩ := m.stand h' cm' y x
    refine ⟨a, b, ?_, w⟩
    by_cases v : h' = h
    · subst v
      simp only [update_self, Option.elim_some]
      rcases o : c.opened h' with _ | z <;> rw [o] at u
      · exact fun x => fine (x ▸ u)
      · rw [← (m.opened _ _ o).2.1]; exact u
    · simpa only [update_of_ne v] using u }
theorem Later.show (m : Marks g C own c value listed) (e : c.made h = some cm) :
    Later c value co { c with opened := update c.opened h (some (g.salt h, value h, cm)) } value co :=
  { (Later.refl : Later c value co c value co) with
    opened := fun h' y x => by
      by_cases u : h' = h
      · subst u
        obtain ⟨a, b, u⟩ := m.opened _ _ x
        simp only [update_self, ← b, ← u, ← Option.some.inj (a.symm.trans e)]
      · simpa only [update_of_ne u] using x }
/-- An honest party commits. -/
theorem Marks.make (m : Marks g C own c value listed) {x : Ext} (e : c.made h = none) (fine : (h, cm) ∉ listed) (hon : h.2.2 ∉ C)
    (val : cm = g.tab (h, x - shiftOf c h, g.salt h)) (zero : h.1 ≠ 2 → x = 0) (ch : ∃ q, c.chair h.2.2 h.2.1 = some q ∧ (h.1 = 2 → 5 ≤ q.step)) :
    Marks g C own { c with made := update c.made h (some cm) } (update value h x) listed := { m with
  made := fun h' v u => by
    by_cases w : h' = h
    · subst w; obtain rfl : cm = v := by simpa using u
      simpa only [update_self] using ⟨hon, val, zero, ch⟩
    · simp only [update_of_ne w] at u ⊢; exact m.made h' v u
  opened := fun h' y u => by
    have := m.opened h' y u
    have w : h' ≠ h := fun w => by simp [w, e] at this
    simpa only [update_of_ne w] using this
  found := fun h' cm' u => by
    refine ⟨(m.found h' cm' u).1, ?_⟩
    by_cases w : h' = h
    · subst w; simp only [update_self]; exact fun y => fine (Option.some.inj y ▸ (m.found h' cm' u).1)
    · simpa only [update_of_ne w] using (m.found h' cm' u).2 }
theorem Later.make {x : Ext} (e : c.made h = none) : Later c value co { c with made := update c.made h (some cm) } (update value h x) co :=
  { (Later.refl : Later c value co c value co) with
    made := fun h' v u => by
      have w : h' ≠ h := fun w => by simp [w, e] at u
      exact ⟨by simpa only [update_of_ne w] using u, update_of_ne w .., rfl⟩ }
theorem Marks.list (m : Marks g C own c value listed) (y) : Marks g C own c value (insert y listed) :=
  { m with found := fun h cm u => ⟨.inr (m.found h cm u).1, (m.found h cm u).2⟩ }
/-- Two known commitments under one label have different terms in the layered game. -/
theorem Marks.inj (m : Marks g C (Owner c') c value listed) (N : Γ.ρ.N ≤ 256) {cm' x x'} (a : Known c h cm x) (b : Known c h cm' x')
    (e : c.standing h cm x = c.standing h cm' x') : cm = cm' ∧ x = x' := by
  have mixed {cm cm' x x' y} (b : Known c h cm' x') (u : c.stand (h, cm) = some y) (v : c.stand (h, cm') = none)
      (e : c.standing h cm x = c.standing h cm' x') : False := by
    have s := b.1
    rw [Lists.secret, if_pos (b.2.resolve_right fun w => w v)] at s
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 s
    have := (m.stand h cm y u).2.2.1
    rw [ho] at this
    simp only [Clerk.standing, u, v, Option.elim_some, Option.elim_none, Prod.mk.injEq] at e
    exact this e.2.symm
  rcases u : c.stand (h, cm) with _ | y <;> rcases v : c.stand (h, cm') with _ | y'
  · simpa [Clerk.standing, u, v] using e
  · exact (mixed a v u e.symm).elim
  · exact (mixed b u v e).elim
  · obtain ⟨-, -, -, i, s, q, a₁, -, a₂⟩ := m.stand h cm y u
    obtain ⟨-, -, -, i', s', q', b₁, -, b₂⟩ := m.stand h cm' y' v
    simp only [Clerk.standing, u, v, Option.elim_some, Prod.mk.injEq] at e
    obtain rfl : i = i' := by
      have := congrArg Fin.val ((s.symm.trans (congrFun e.2 0)).trans s')
      simp only [Fin.val_ofNat] at this
      rw [Nat.mod_eq_of_lt (i.2.trans_le N), Nat.mod_eq_of_lt (i'.2.trans_le N)] at this
      exact Fin.ext this
    obtain rfl : cm = cm' := by rw [a₂, b₂, Option.some.inj (a₁.symm.trans b₁)]
    exact ⟨rfl, Option.some.inj (a.1.symm.trans b.1)⟩

/-! ## The relation after a step -/
variable {s s' : Under Γ} {t t' : Over Γ}
/-- A step that changes the seats of one party in one pool. -/
theorem Base.next (B : Base g C K k own s c t) (i : Party Γ.ρ) (id : B32) (a : Later c s.2.2.value s.2.1 c' s'.2.2.value s'.2.1)
    (others : ∀ j id', ¬ (j = i ∧ id' = id) → s'.1.seats j id' = s.1.seats j id' ∧ t'.1.seats j id' = t.1.seats j id' ∧
      c'.chair j id' = c.chair j id' ∧ s'.2.1.lam (id', j) = s.2.1.lam (id', j))
    (here : s'.1.seats i id = none ∧ t'.1.seats i id = none ∧ c'.chair i id = none ∧ s'.2.1.lam (id, i) = none ∨
      ∃ p p', s'.1.seats i id = some p ∧ t'.1.seats i id = some p' ∧ Sits g C K c' s'.2.2.value s'.2.1 i id p p')
    (board : t'.1.board = s'.1.board) (joins : t'.1.joins = s'.1.joins) (tr : s'.1.tr.getD (g.tr k) = g.tr k) (tr' : t'.1.tr.getD (g.tr k) = g.tr k)
    (coins : ∀ id, t'.2.1.coins id = (s'.2.1.coins id).map (moved g C K id)) (lam : t'.2.1.lam = s'.2.1.lam)
    (fit : ∀ id q, s'.2.1.coins id = some q → q.last ∈ q.set ∧ q.last ∉ C ∧ q.blocks * Γ.ρ.K < 2 ^ 16)
    (lists : c'.toLists = s'.2.2.toLists) (keys : s'.2.2.K = K) (key : c'.key = k) (pair : ∀ l ∈ C, ∀ i, c'.pair l i = pairKey K l i)
    (marks : Marks g C own' c' s'.2.2.value s'.2.2.listed) (pages : Pages c' s'.2.1 t'.2.2) : Base g C K k own' s' c' t' :=
  ⟨board, joins, tr, tr', fun j id' => by
    by_cases e : j = i ∧ id' = id
    · obtain ⟨rfl, rfl⟩ := e; exact here
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := others j id' e
      rw [e₁, e₂, e₃, e₄]
      exact (B.seats j id').imp_right fun ⟨p, p', x, y, z⟩ => ⟨p, p', x, y, z.later a B.marks marks e₃ e₄⟩,
    coins, lam, fit, lists, keys, key, pair, marks, pages⟩
/-- A step that changes no seat. -/
theorem Base.still (B : Base g C K k own s c t) (a : Later c s.2.2.value s.2.1 c' s'.2.2.value s'.2.1)
    (e₁ : s'.1.seats = s.1.seats) (e₂ : t'.1.seats = t.1.seats) (e₃ : c'.chair = c.chair) (e₄ : s'.2.1.lam = s.2.1.lam)
    (board : t'.1.board = s'.1.board) (joins : t'.1.joins = s'.1.joins) (tr : s'.1.tr.getD (g.tr k) = g.tr k) (tr' : t'.1.tr.getD (g.tr k) = g.tr k)
    (coins : ∀ id, t'.2.1.coins id = (s'.2.1.coins id).map (moved g C K id)) (lam : t'.2.1.lam = s'.2.1.lam)
    (fit : ∀ id q, s'.2.1.coins id = some q → q.last ∈ q.set ∧ q.last ∉ C ∧ q.blocks * Γ.ρ.K < 2 ^ 16)
    (lists : c'.toLists = s'.2.2.toLists) (keys : s'.2.2.K = K) (key : c'.key = k) (pair : ∀ l ∈ C, ∀ i, c'.pair l i = pairKey K l i)
    (marks : Marks g C own' c' s'.2.2.value s'.2.2.listed) (pages : Pages c' s'.2.1 t'.2.2) : Base g C K k own' s' c' t' :=
  ⟨board, joins, tr, tr', fun j id' => by
    rw [e₁, e₂, e₃, e₄]
    exact (B.seats j id').imp_right fun ⟨p, p', x, y, z⟩ => ⟨p, p', x, y, z.later a B.marks marks (by rw [e₃]) (by rw [e₄])⟩,
    coins, lam, fit, lists, keys, key, pair, marks, pages⟩
theorem Base.seat (B : Base g C K k own s c t) (e : s.1.seats i id = some p) :
    ∃ p', t.1.seats i id = some p' ∧ Sits g C K c s.2.2.value s.2.1 i id p p' := by
  rcases B.seats i id with x | ⟨q, p', x, y, z⟩
  · simp [e] at x
  · obtain rfl := Option.some.inj (e.symm.trans x); exact ⟨p', y, z⟩
theorem Base.ofChair (B : Base g C K k own s c t) {q} (e : c.chair i id = some q) :
    ∃ p p', s.1.seats i id = some p ∧ t.1.seats i id = some p' ∧ Sits g C K c s.2.2.value s.2.1 i id p p' ∧ 1 ≤ p.step ∧ Faces C q p p' := by
  rcases B.seats i id with x | ⟨p, p', x, y, z⟩
  · simp [e] at x
  · have one : 1 ≤ p.step := Nat.one_le_iff_ne_zero.2 fun u => by simp [z.empty u] at e
    obtain ⟨q', u, v⟩ := z.chair one
    exact ⟨p, p', x, y, z, one, Option.some.inj (u.symm.trans e) ▸ v⟩
/-- The seeds of complete lists stay written while no secret of the kind opens and the lists of the seats stay. -/
theorem Core.tossed' (B : Core g C K k s c t) (a : Later c s.2.2.value s.2.1 c' value' co') (m : Marks g C own' c' value' listed') {j id'}
    (e : s.1.seats j id' = some p) (o : ∀ l, c'.opened (0, id', l) = c.opened (0, id', l)) : Tossed g k c' id' p :=
  let ⟨_, _, x⟩ := B.seat e; (B.tossed j id' p e).later a B.marks m x o
theorem Core.checked' (B : Core g C K k s c t) (a : Later c s.2.2.value s.2.1 c' value' co') (m : Marks g C own' c' value' listed') {j id'}
    (e : s.1.seats j id' = some p) (o : ∀ l, c'.opened (1, id', l) = c.opened (1, id', l)) : Checked c' id' p :=
  let ⟨_, _, x⟩ := B.seat e; (B.checked j id' p e).later a B.marks m x o
/-- The bureaus differ in caches and the flag alone. -/
def Kin (b b' : Bureau Γ) : Prop := b'.toLists = b.toLists ∧ b'.K = b.K ∧ b'.value = b.value ∧ b'.listed = b.listed
theorem Kin.refl (b : Bureau Γ) : Kin b b := ⟨rfl, rfl, rfl, rfl⟩
theorem Kin.trans {b b' b'' : Bureau Γ} (x : Kin b b') (y : Kin b' b'') : Kin b b'' :=
  ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.trans x.2.2.2⟩
theorem Base.kin {u co b b'} (B : Base g C K k own (u, co, b) c t) (e : Kin b b') : Base g C K k own (u, co, b') c t :=
  { B with seats := e.2.2.1 ▸ B.seats, lists := B.lists.trans e.1.symm, keys := e.2.1.trans B.keys, marks := e.2.2.1 ▸ e.2.2.2 ▸ B.marks }
theorem Core.kin {u co b b'} (B : Core g C K k (u, co, b) c t) (e : Kin b b') : Core g C K k (u, co, b') c t :=
  ⟨B.toBase.kin e, B.tossed, B.checked⟩
end Glaze.Game.Quantum.Pool
