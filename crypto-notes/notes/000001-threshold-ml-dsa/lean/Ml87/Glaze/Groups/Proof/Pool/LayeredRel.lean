import Ml87.Glaze.Groups.Proof.Pool.LayeredTabs
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.LayeredRel` for keys on small groups.
/-! # Rounds against seats, and the board against the board -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix Glaze.Game.Hybrid.Lay
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (K : Keys Γ)

abbrev padAt (id : Sid) (i l : Party Γ.ρ) (g : ℕ) : Ora₂ Γ := .pads (K (min i l) (max i l)) id (min i l) (max i l) g
/-- The pads of a round are those of honest pairs in the table, and the known pads. -/
def Dealt (T : Table Γ) (id : Sid) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (B : Order Γ) (pads known : ℕ → Quartet) (o : Option (Late Γ)) : Prop :=
  ∃ P, ∃ pad : ℕ → Party Γ.ρ → Quartet, o = some P ∧ P.set = S ∧ P.order = B.bare ∧ i ∈ P.taken ∧ i ∈ S ∧
    (∀ g < B.quartets, ∀ l ∈ (S \ C).erase i, T (.inr (.inr (padAt K id i l g))) = some (pad g l)) ∧
    ∀ g, pads g = (if g < B.quartets then signed (S \ C) i (pad g) else 0) + known g
/-- What a seat holds beside its round. -/
structure Side where (known : ℕ → Quartet) (sent mine : ℕ → Four) (entries : ℕ → Option Entry)
/-- The seat of a round. -/
def seat (r : Round Γ) (e : Side) : Seat Γ :=
  { toRound := { r with coins := 0, pads := 0, κ := 0, ν := 0, secret := 0 }, known := e.known, sent := e.sent, mine := e.mine, entries := e.entries, key := r.κ }
/-- The columns on which a member linked, and whether it sent its tie. -/
def marks (c : CoinSt Γ) (x : Name Γ) : Option Columns × Prop := (c.lam x, x ∈ c.tied)
/-- What party `i` has bound in the pool `id`. -/
structure Bound (z : Board Γ) (id : Sid) (i : Party Γ.ρ) (set : Prop) (κ : Fin 128 → ℤ) (μ : Four) (entries : ℕ → Option Entry) : Prop where
  short : Short κ
  whole : ∀ n, ∀ x ∈ entries n, x.κ = κ
  node : ∀ l b d y, z.bound (id, l, b, d) = some (some (some i, y)) → set ∧ y.hat = hat κ ∧ y.ν = μ ∧ ∀ n, (y.leaf n).map (·.entry) = entries n
  key : ∀ l d x, z.keyed (id, l, d) = some (some (some i, x)) → set ∧ x = (κ, μ)
/-- Party `i` has bound nothing new in the pool `id`. -/
def Kept (z z' : Board Γ) (id : Sid) (i : Party Γ.ρ) : Prop :=
  (∀ l b d y, z'.bound (id, l, b, d) = some (some (some i, y)) → z.bound (id, l, b, d) = some (some (some i, y))) ∧
  ∀ l d x, z'.keyed (id, l, d) = some (some (some i, x)) → z.keyed (id, l, d) = some (some (some i, x))
theorem Kept.refl (z : Board Γ) (id i) : Kept z z id i := ⟨fun _ _ _ _ e => e, fun _ _ _ e => e⟩
variable (i : Party Γ.ρ) (id : Sid) (T : Table Γ) (z : Shared Γ) (m : Option Columns × Prop) (n : Option B32 × Option Four)
structure Sat (r : Round Γ) (e : Side) : Prop where
  late : r.late = true
  dealt : Dealt C K T id i r.set r.order r.pads e.known (z.1 id)
  early : r.step ≠ 5 → r.coins = r.pads
  coins : r.step = 5 → (∃ P ∈ z.1 id, ∃ u ∈ P.shares, r.coins = u i + r.pads) ∧ ∀ g, e.mine g = r.link g
  sealed : 2 ≤ r.step → ∃ P ∈ z.1 id, i ∈ P.sealed
  unlinked : r.step < 3 → m.1 = none ∧ ¬ m.2
  linked : 3 ≤ r.step → m.1 = some r.lam ∧ (∀ g, e.sent g = linkOf r.lam (r.pads g).1 (r.pads g).2) ∧
    ∃ Υ : Tie, T (.inr (.inr (.tie r.seed i))) = some Υ ∧ r.tie = r.ν + Υ *ᵥ hat r.κ
  ties : 4 ≤ r.step → r.ties i = r.tie
  cells : n = if r.step = 0 then (none, none) else (some r.secret, some r.ν)
  bound : Bound z.2 id i (r.step ≠ 0) r.κ r.ν e.entries
inductive Slot : Option (Round Γ) → Option (Seat Γ) → Prop
  | empty : m.1 = none ∧ ¬ m.2 → n = (none, none) → Bound z.2 id i False 0 0 (fun _ => none) → Slot none none
  | sat {r e} : Sat C K i id T z m n r e → Slot (some r) (some (seat r e))
/-- Sessions keep their sets, orders, takers, seals and shares. -/
def Later (f g : Sid → Option (Late Γ)) : Prop := ∀ id P, f id = some P →
  ∃ P', g id = some P' ∧ P'.set = P.set ∧ P'.order = P.order ∧ P.taken ⊆ P'.taken ∧ P.sealed ⊆ P'.sealed ∧ ∀ u, P.shares = some u → P'.shares = some u
theorem Later.refl (f : Sid → Option (Late Γ)) : Later f f := fun _ P e => ⟨P, e, rfl, rfl, Subset.refl _, Subset.refl _, fun _ e => e⟩
/-- The board drops what honest parties bound. -/
def strip {α : Type} (d : α) (x : Option (Party Γ.ρ) × α) : Option (Party Γ.ρ) × α := (x.1, if ∀ i ∈ x.1, i ∈ C then x.2 else d)
structure Boards (z w : Board Γ) : Prop where
  bound : ∀ r, w.bound r = (z.bound r).map (Option.map (strip C ⟨hat 0, 0, fun _ => none⟩))
  keyed : ∀ r, w.keyed r = (z.keyed r).map (Option.map (strip C (0, 0)))
  proved : ∀ y, w.proved y = none ↔ z.proved y = none
  tied : w.tied = z.tied
structure Rel (k : Public) (J : List (Sid × Order Γ)) (rs : Party Γ.ρ → Rounds Γ) (s : Shared Γ × Table Γ) (H : Bytes → Option Out) (u : Up Γ)
    (t : CoinSt Γ × BaseSt Γ) : Prop where
  tabs : Tabs K H (cells t.2) s.2 t.2
  coins : s.1.1 = t.1.coins
  board : Boards C s.1.2 u.board
  slots : ∀ i ∉ C, ∀ id, Slot C K i id s.2 s.1 (marks t.1 (id, i)) (cells t.2 (id, i)) (rs i id) (u.seats i id)
  tr : ∀ x ∈ u.tr, ∃ o, H k.pk.encode = some o ∧ x = take 64 o
  joins : u.joins.Sublist J

variable {C K i id T z m n} {T' : Table Γ} {z' : Shared Γ} {N N' : Cells Γ}
theorem Bound.keep {y y' : Board Γ} {p p' κ μ e} (h : Bound y id i p κ μ e) (b : Kept y y' id i) (o : p → p') : Bound y' id i p' κ μ e :=
  ⟨h.short, h.whole, fun _ _ _ _ f => (h.node _ _ _ _ (b.1 _ _ _ _ f)).imp_left o, fun _ _ _ f => (h.key _ _ _ (b.2 _ _ _ f)).imp_left o⟩
theorem Dealt.keep {S B pads known} (h : Dealt C K T id i S B pads known (z.1 id)) (g : Grow T T') (c : Later z.1 z'.1) :
    Dealt C K T' id i S B pads known (z'.1 id) := by
  obtain ⟨P, pad, e, a, b, d, f, p, q⟩ := h
  obtain ⟨P', e', a', b', d', -⟩ := c id P e
  exact ⟨P', pad, e', a'.trans a, b'.trans b, d' d, f, fun n hn l hl => g _ _ (p n hn l hl), q⟩
theorem Sat.keep {r e} (h : Sat C K i id T z m n r e) (g : Grow T T') (c : Later z.1 z'.1) (b : Kept z.2 z'.2 id i) : Sat C K i id T' z' m n r e := by
  refine ⟨h.late, h.dealt.keep g c, h.early, fun a => (h.coins a).imp_left ?_, fun a => ?_, h.unlinked, fun a => ?_, h.ties, h.cells, h.bound.keep b fun a => a⟩
  · rintro ⟨P, hP, u, hu, f⟩
    obtain ⟨P', e', -, -, -, -, f'⟩ := c id P hP
    exact ⟨P', e', u, f' u hu, f⟩
  · obtain ⟨P, hP, f⟩ := h.sealed a
    obtain ⟨P', e', -, -, -, f', -⟩ := c id P hP
    exact ⟨P', e', f' f⟩
  · obtain ⟨x, y, Υ, a, b⟩ := h.linked a
    exact ⟨x, y, Υ, g _ _ a, b⟩
theorem Slot.keep {r p} (h : Slot C K i id T z m n r p) (g : Grow T T') (c : Later z.1 z'.1) (b : Kept z.2 z'.2 id i) : Slot C K i id T' z' m n r p := by
  rcases h with ⟨a, d, e⟩ | h
  · exact .empty a d (e.keep b fun a => a)
  · exact .sat (h.keep g c b)
variable {k : Public} {J J' : List (Sid × Order Γ)} {rs : Party Γ.ρ → Rounds Γ} {s s' : Shared Γ × Table Γ} {H : Bytes → Option Out} {u u' : Up Γ}
  {t t' : CoinSt Γ × BaseSt Γ}
theorem Rel.start (h : Rel C K k J rs s H u t) : Still K H (cells t.2) s.1 t.1 s.2 s t := ⟨rfl, rfl, h.tabs, Grow.refl _⟩
/-- No round moves. -/
theorem Rel.move (h : Rel C K k J rs s H u t) (tabs : Tabs K H (cells t.2) s'.2 t'.2) (grow : Grow s.2 s'.2)
    (coins : s'.1.1 = t'.1.coins) (later : Later s.1.1 s'.1.1) (lam : marks t'.1 = marks t.1) (board : Boards C s'.1.2 u'.board)
    (others : ∀ l ∉ C, ∀ id, Kept s.1.2 s'.1.2 id l) (seats : u'.seats = u.seats) (tr : u'.tr = u.tr) (joins : u'.joins = u.joins) : Rel C K k J rs s' H u' t' :=
  ⟨tabs.names ▸ tabs, coins, board, fun l hl id => by
    rw [lam, seats, tabs.names]; exact (h.slots l hl id).keep grow later (others l hl _), tr ▸ h.tr, joins ▸ h.joins⟩
theorem Rel.still (h : Rel C K k J rs s H u t) (e : Still K H (cells t.2) s.1 t.1 s.2 s' t') : Rel C K k J rs s' H u t' :=
  h.move e.tabs e.grow (by rw [e.ideal, e.coins, h.coins]) (e.ideal ▸ Later.refl _) (by rw [e.coins]) (e.ideal ▸ h.board)
    (fun _ _ _ => e.ideal ▸ Kept.refl ..) rfl rfl rfl
/-- One round moves. -/
theorem Rel.sit (h : Rel C K k J rs s H u t) {r e} (tabs : Tabs K H N' s'.2 t'.2) (grow : Grow s.2 s'.2)
    (names : ∀ x ≠ (id, i), N' x = cells t.2 x) (coins : s'.1.1 = t'.1.coins) (later : Later s.1.1 s'.1.1)
    (lam : ∀ x ≠ (id, i), marks t'.1 x = marks t.1 x) (board : Boards C s'.1.2 u'.board)
    (others : ∀ l ∉ C, ∀ id', (id', l) ≠ (id, i) → Kept s.1.2 s'.1.2 id' l) (seats : u'.seats = (u.sit i id (seat r e)).seats)
    (sat : Sat C K i id s'.2 s'.1 (marks t'.1 (id, i)) (N' (id, i)) r e) (tr : u'.tr = u.tr) (joins : u'.joins.Sublist J') :
    Rel C K k J' (update rs i (update (rs i) id (some r))) s' H u' t' := by
  refine ⟨tabs.names ▸ tabs, coins, board, fun l hl id' => ?_, tr ▸ h.tr, joins⟩
  rw [seats, tabs.names, Up.sit]
  by_cases a : (id', l) = (id, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
    simp only [update_self]; exact .sat sat
  · have : update rs i (update (rs i) id (some r)) l id' = rs l id' ∧ update u.seats i (update (u.seats i) id (some (seat r e))) l id' = u.seats l id' := by
      by_cases b : l = i
      · subst b; have : id' ≠ id := fun b => a (by rw [b]); simp [this]
      · simp [b]
    simp only [this.1, this.2, lam _ a, names _ a]
    exact (h.slots l hl id').keep grow later (others l hl _ a)
/-- One round moves, while the rest stays. -/
theorem Rel.next (h : Rel C K k J rs s H u t) {r e} (sat : Sat C K i id s.2 s.1 (marks t.1 (id, i)) (cells t.2 (id, i)) r e) :
    Rel C K k J (update rs i (update (rs i) id (some r))) s H (u.sit i id (seat r e)) t :=
  h.sit h.tabs (Grow.refl _) (fun _ _ => rfl) h.coins (Later.refl _) (fun _ _ => rfl) h.board (fun _ _ _ _ => Kept.refl ..) rfl sat rfl h.joins
theorem Rel.more (h : Rel C K k J rs s H u t) (e : J.Sublist J') : Rel C K k J' rs s H u t :=
  ⟨h.tabs, h.coins, h.board, h.slots, h.tr, h.joins.trans e⟩
theorem Rel.lists (h : Rel C K k J rs s H u t) (L) : Rel C K k J rs s H { u with lists := L } t :=
  ⟨h.tabs, h.coins, h.board, h.slots, h.tr, h.joins⟩
theorem Rel.hashed (h : Rel C K k J rs s H u t) {o} (e : H k.pk.encode = some o) :
    u.tr.getD (take 64 o) = take 64 o ∧ Rel C K k J rs s H { u with tr := some (take 64 o) } t := by
  refine ⟨?_, h.tabs, h.coins, h.board, h.slots, fun x hx => ⟨o, e, (Option.some.inj hx).symm⟩, h.joins⟩
  rcases a : u.tr with _ | x
  · rfl
  · obtain ⟨o', e', rfl⟩ := h.tr x a; rw [e] at e'; cases e'; rfl
theorem Rel.hash (h : Rel C K k J rs s H u t) {x l v} (hv : v ∈ ((s.2 (.inl x)).elim l PMF.pure).support) :
    Rel C K k J rs (s.1, put s.2 (.inl x) v) (put (V := fun _ => Out) H x v) u t := by
  have g := Grow.cell hv
  have tb : Tabs K (put (V := fun _ => Out) H x v) (cells t.2) (put s.2 (.inl x) v) t.2 := by
    refine ⟨h.tabs.key, rfl, h.tabs.tossed, fun y => ?_, fun y => (put_ne (by simp)).trans (h.tabs.ora y),
      fun y => (put_ne (by simp)).trans (h.tabs.pool y)⟩
    by_cases e : y = x
    · subst e; exact (put_self ..).trans (put_self (V := fun _ => Out) ..).symm
    · exact (put_ne (by simpa using e)).trans ((h.tabs.hash y).trans (put_ne (V := fun _ => Out) e).symm)
  refine ⟨tb, h.coins, h.board, fun l hl id => (h.slots l hl id).keep g (Later.refl _) (Kept.refl ..), fun y hy => ?_, h.joins⟩
  obtain ⟨o, e, f⟩ := h.tr y hy
  exact ⟨o, (tb.hash _).symm.trans (g _ _ ((h.tabs.hash _).trans e)), f⟩
theorem Rel.rounds (h : Rel C K k J rs s H u t) {rs' : Party Γ.ρ → Rounds Γ} (e : ∀ i ∉ C, rs' i = rs i) : Rel C K k J rs' s H u t :=
  ⟨h.tabs, h.coins, h.board, fun i hi id => e i hi ▸ h.slots i hi id, h.tr, h.joins⟩
theorem Rel.cases (h : Rel C K k J rs s H u t) (hi : i ∉ C) (id : Sid) : (rs i id = none ∧ u.seats i id = none ∧ ((marks t.1 (id, i)).1 = none ∧ ¬ (marks t.1 (id, i)).2) ∧
    cells t.2 (id, i) = (none, none) ∧ Bound s.1.2 id i False 0 0 fun _ => none) ∨
    ∃ r e, rs i id = some r ∧ u.seats i id = some (seat r e) ∧ Sat C K i id s.2 s.1 (marks t.1 (id, i)) (cells t.2 (id, i)) r e := by
  have := h.slots i hi id
  generalize rs i id = r, u.seats i id = p at this
  rcases this with ⟨a, b, c⟩ | d
  · exact .inl ⟨rfl, rfl, a, b, c⟩
  · exact .inr ⟨_, _, rfl, rfl, d⟩
theorem Rel.sat (h : Rel C K k J rs s H u t) (hi : i ∉ C) {r e} (a : rs i id = some r) (b : u.seats i id = some (seat r e)) :
    Sat C K i id s.2 s.1 (marks t.1 (id, i)) (cells t.2 (id, i)) r e := by
  rcases h.cases hi id with ⟨c, -⟩ | ⟨r', e', c, f, d⟩
  · exact nomatch a.symm.trans c
  cases a.symm.trans c
  obtain ⟨_, _, _, _⟩ := e; obtain ⟨_, _, _, _⟩ := e'
  cases b.symm.trans f; exact d

/-! ## What the coins answer -/
theorem linkOf_add (lam : Columns) (x y : Quartet) : linkOf lam (x + y).1 (x + y).2 = linkOf lam x.1 x.2 + linkOf lam y.1 y.2 := by
  simp only [linkOf, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib]; abel
theorem base_part {b : BaseSt Γ} {S : Finset (Party Γ.ρ)} {pad : Party Γ.ρ → Quartet} {g} (tb : Tabs K H N T b)
    (e : ∀ l ∈ (S \ C).erase i, T (.inr (.inr (padAt K id i l g))) = some (pad l)) :
    lawWith (base C false false) (part (R := Rest.Ans) C S id i g) b = .pure (signed (S \ C) i pad, b) := by
  have : lawWith (base C false false) (forMembers ((S \ C).erase i) 0 fun l => padCall (R := Rest.Ans) (id, i, l, g)) b =
      .pure (fun l => if l ∈ (S \ C).erase i then pad l else 0, b) := law_each_pure fun l => by
    split_ifs with m
    · have a : b.1.pub (.pads (b.1.pair i l) id (min i l) (max i l) g) = some (pad l) := by
        have := (tb.pool _).symm.trans (e l m); rwa [← tb.key] at this
      refine (lawWith_call _ (Sum.inl (id, i, l, g)) b).trans ?_
      simp only [base, padHost, if_neg (ne_of_mem_erase m).symm, Bool.false_eq_true, false_and, if_false, KeySt.readPub, ro_some _ a,
        PMF.pure_map]
    · rfl
  rw [part, lawWith_map, this, PMF.pure_map]
  congr 2; exact sum_congr rfl fun l m => by simp only [if_pos m]
variable {S B pads known}
theorem low_share (hi : i ∉ C) (tb : Tabs K H N T t.2) (d : Dealt C K T id i S B pads known (t.1.coins id)) {coins : ℕ → Quartet}
    (sh : ∃ P ∈ t.1.coins id, ∃ u ∈ P.shares, coins = u i + pads) {n} (hn : n < B.size) :
    ∃ E, lawWith (low C) (coin (.share i id n)) t = .pure (E, t) ∧ E + (known (n / 4)).1 (Fin.ofNat _ n) = (coins (n / 4)).1 (Fin.ofNat _ n) := by
  obtain ⟨c, b⟩ := t
  obtain ⟨P, pad, e, rfl, o, -, f, p, q⟩ := d
  obtain ⟨_, e', u, a, rfl⟩ := sh
  cases e.symm.trans e'
  have m : n / 4 < B.quartets := by unfold Order.quartets; omega
  rw [low_coin]; simp only [coinLayer, show c.coins id = _ from e, show P.shares = _ from a, Option.elim_some, Bool.false_eq_true, if_false]
  rw [if_pos ⟨mem_sdiff.2 ⟨f, hi⟩, o ▸ hn⟩, lawWith_map, base_part tb (p _ m)]
  simp only [PMF.pure_map]
  exact ⟨_, rfl, by simp only [Pi.add_apply, q, if_pos m, Prod.fst_add, add_assoc]⟩
theorem low_link (hi : i ∉ C) (tb : Tabs K H N T t.2) (d : Dealt C K T id i S B pads known (t.1.coins id)) (new : t.1.lam (id, i) = none) (lam : Columns) :
    ∃ v, lawWith (low C) (coin (.link i id lam)) t = .pure (v, { t.1 with lam := update t.1.lam (id, i) (some lam) }, t.2) ∧
      ∀ g, v g + linkOf lam (known g).1 (known g).2 = linkOf lam (pads g).1 (pads g).2 := by
  obtain ⟨c, b⟩ := t
  obtain ⟨P, pad, e, rfl, o, -, f, p, q⟩ := d
  have o' : P.order.quartets = B.quartets := o ▸ rfl
  rw [low_coin]; simp only [coinLayer, show c.coins id = _ from e, Option.elim_some]
  rw [if_pos ⟨mem_sdiff.2 ⟨f, hi⟩, new⟩, lawWith_map, law_each_pure fun g => base_part tb (p g (o' ▸ g.2))]
  simp only [PMF.pure_map]
  refine ⟨_, rfl, fun g => ?_⟩
  rw [q g, linkOf_add, padWith, ← o']; split_ifs
  · rfl
  · simp [linkOf]
theorem low_tie {a μ} (old : cells t.2 (id, i) = (a, some μ)) (new : (id, i) ∉ t.1.tied) (shift : Four) :
    lawWith (low C) (coin (.tie i id shift)) t = .pure (μ + shift, { t.1 with tied := insert (id, i) t.1.tied }, t.2) := by
  obtain ⟨c, b⟩ := t
  rw [low_coin]; simp only [coinLayer, if_pos new, padCall, lawWith_map]
  rw [lawWith_call]
  simp only [base, padHost, if_true, ro_some (V := fun _ => Four) _ (show b.1.own (id, i) = _ from congrArg Prod.snd old), PMF.pure_map]; rfl
theorem low_own (x) (t : CoinSt Γ × BaseSt Γ) : lawWith (low C) (coin (.own i x)) t = (owning C i t.1 x).map fun r => (r.1, r.2, t.2) := by
  refine (low_coin C _ t.1 t.2).trans ?_
  simp only [coinLayer, lawWith_sample, PMF.map_comp]; rfl
theorem low_completing (t : CoinSt Γ × BaseSt Γ) (tr p) (u : Up Γ) :
    ∃ L, lawWith (low C) (completing C tr id p u) t = .pure ({ u with lists := L }, t) := by
  have e : lawWith (low C) (sec .seen) t = .pure (_, t) := (low_sec C _ t.1 t.2).trans (PMF.pure_map ..)
  rw [completing, lawWith_seq, e, PMF.pure_bind]
  split_ifs
  · rw [lawWith_seq, show lawWith (low C) (toss _) t = .pure ((), t) from (low_toss C _ t.1 t.2).trans (by simp [tossHost, PMF.pure_map]), PMF.pure_bind]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end Glaze.Game.Joined.Hybrid.Lay
