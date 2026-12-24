import Glaze.Game.Proof.Pool.LayeredTabs
/-! # Rounds against seats, and the board against the board -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (K : Keys Γ)

abbrev padAt (id : B32) (i l : Party Γ.ρ) (n : ℕ) : Ora₂ Γ := .pads (K (min i l) (max i l)) id (min i l) (max i l) n
/-- The coins of a round are the dealt shares, the pads of honest pairs in the table, and the known pads. -/
def Dealt (T : Table Γ) (id : B32) (i : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (size : ℕ) (coins known : ℕ → Coin) (o : Option (Coins Γ)) : Prop :=
  ∃ P u, ∃ pad : ℕ → Party Γ.ρ → Coin, o = some P ∧ P.set = S ∧ P.blocks * Γ.ρ.K = size ∧ i ∈ P.taken ∧ P.shares = some u ∧
    (∀ n < size, ∀ l ∈ (S \ C).erase i, T (.inr (.inr (padAt K id i l n))) = some (pad n l)) ∧
    ∀ n, coins n = (if n < size then u n i + signed (S \ C) i (pad n) else 0) + known n
/-- The seat of a round. -/
def seat (r : Round Γ) (known : ℕ → Coin) (trip : ℕ → Triple) (entries : ℕ → Option Entry) : Seat Γ :=
  { toRound := { r with coins := 0, secret := 0, checkSecret := 0, salt := 0 }, known, trip, entries }
def leaves (coins : ℕ → Coin) (entries : ℕ → Option Entry) (n : ℕ) : Option Leaf := (entries n).map (·, (coins n).1, (coins n).2.1)
variable (i : Party Γ.ρ) (id : B32) (T : Table Γ) (z : Ideal Γ) (lam : Option Four) (N : Names Γ)
structure Sat (r : Round Γ) (known : ℕ → Coin) (trip : ℕ → Triple) (entries : ℕ → Option Entry) : Prop where
  dealt : Dealt C K T id i r.set r.size r.coins known (z.coins id)
  trip : 3 ≤ r.step → ∀ n, trip n = triple r.lam (r.coins n)
  lam : r.step < 3 → lam = none
  toss : N (0, id, i) = if r.step = 0 then none else some r.secret
  check : N (1, id, i) = if r.step = 0 then none else some r.checkSecret
  salt : N (2, id, i) = if r.step < 5 then none else some r.salt
  bound : ∀ l root e, z.bound (id, l, root) = some (some (some i, e)) → r.step ≠ 0 ∧ e = leaves r.coins entries
inductive Slot : Option (Round Γ) → Option (Seat Γ) → Prop
  | empty : lam = none → (∀ j, N (j, id, i) = none) → (∀ l root e, z.bound (id, l, root) ≠ some (some (some i, e))) → Slot none none
  | sat {r known trip entries} : Sat C K i id T z lam N r known trip entries → Slot (some r) (some (seat r known trip entries))
/-- Pools of coins keep their sets, sizes, takers and shares. -/
def Later (f g : B32 → Option (Coins Γ)) : Prop := ∀ id P, f id = some P →
  ∃ P', g id = some P' ∧ P'.set = P.set ∧ P'.blocks = P.blocks ∧ P.taken ⊆ P'.taken ∧ ∀ u, P.shares = some u → P'.shares = some u
theorem Later.refl (f : B32 → Option (Coins Γ)) : Later f f := fun _ P e => ⟨P, e, rfl, rfl, Subset.refl _, fun _ e => e⟩
/-- The board drops the leaves of honest roots. -/
def strip (x : Option (Party Γ.ρ) × (ℕ → Option Leaf)) : Option (Party Γ.ρ) × (ℕ → Option Leaf) :=
  (x.1, if ∀ i ∈ x.1, i ∈ C then x.2 else fun _ => none)
structure Board (z w : Ideal Γ) : Prop where
  bound : ∀ r, w.bound r = (z.bound r).map (Option.map (strip C))
  proved : ∀ y, w.proved y = none ↔ z.proved y = none
structure Rel (k : Public) (J : List (B32 × ℕ)) (rs : Party Γ.ρ → Rounds Γ) (s : Ideal Γ × Table Γ) (H : Bytes → Option Out) (u : Up Γ)
    (t : CoinSt Γ × BaseSt Γ) : Prop where
  tabs : Tabs K H t.2.2.1.names s.2 t.2
  coins : s.1.coins = t.1.coins
  board : Board C s.1 u.board
  slots : ∀ i ∉ C, ∀ id, Slot C K i id s.2 s.1 (t.1.lam (id, i)) t.2.2.1.names (rs i id) (u.seats i id)
  tr : ∀ x ∈ u.tr, ∃ o, H k.pk.encode = some o ∧ x = take 64 o
  joins : u.joins.Sublist J

variable {C K i id T z lam N} {T' : Table Γ} {z' : Ideal Γ} {N' : Names Γ}
theorem Dealt.keep {S size coins known} (h : Dealt C K T id i S size coins known (z.coins id)) (g : Grow T T') (c : Later z.coins z'.coins) :
    Dealt C K T' id i S size coins known (z'.coins id) := by
  obtain ⟨P, u, pad, e, a, b, d, f, p, q⟩ := h
  obtain ⟨P', e', a', b', d', f'⟩ := c id P e
  exact ⟨P', u, pad, e', a'.trans a, b' ▸ b, d' d, f' u f, fun n hn l hl => g _ _ (p n hn l hl), q⟩
theorem Slot.keep {r p} (h : Slot C K i id T z lam N r p) (g : Grow T T') (c : Later z.coins z'.coins) (n : ∀ j, N' (j, id, i) = N (j, id, i))
    (b : ∀ l root e, z'.bound (id, l, root) = some (some (some i, e)) → z.bound (id, l, root) = some (some (some i, e))) :
    Slot C K i id T' z' lam N' r p := by
  rcases h with ⟨a, d, e⟩ | h
  · exact .empty a (fun j => (n j).trans (d j)) fun l root x f => e l root x (b l root x f)
  · exact .sat ⟨h.dealt.keep g c, h.trip, h.lam, (n _).trans h.toss, (n _).trans h.check, (n _).trans h.salt,
      fun l root x f => h.bound l root x (b l root x f)⟩
variable {k : Public} {J J' : List (B32 × ℕ)} {rs : Party Γ.ρ → Rounds Γ} {s s' : Ideal Γ × Table Γ} {H : Bytes → Option Out} {u u' : Up Γ}
  {t t' : CoinSt Γ × BaseSt Γ}
theorem Rel.start (h : Rel C K k J rs s H u t) : Still K H t.2.2.1.names s.1 t.1 s.2 s t := ⟨rfl, rfl, h.tabs, Grow.refl _⟩
/-- No round moves. -/
theorem Rel.move (h : Rel C K k J rs s H u t) (tabs : Tabs K H t.2.2.1.names s'.2 t'.2) (grow : Grow s.2 s'.2)
    (coins : s'.1.coins = t'.1.coins) (later : Later s.1.coins s'.1.coins) (lam : t'.1.lam = t.1.lam) (board : Board C s'.1 u'.board)
    (others : ∀ l ∉ C, ∀ r e, s'.1.bound r = some (some (some l, e)) → s.1.bound r = some (some (some l, e)))
    (seats : u'.seats = u.seats) (tr : u'.tr = u.tr) (joins : u'.joins = u.joins) : Rel C K k J rs s' H u' t' :=
  ⟨tabs.names ▸ tabs, coins, board, fun l hl id => by
    rw [lam, seats, tabs.names]; exact (h.slots l hl id).keep grow later (fun _ => rfl) fun _ _ _ => others l hl _ _,
    tr ▸ h.tr, joins ▸ h.joins⟩
theorem Rel.still (h : Rel C K k J rs s H u t) (e : Still K H t.2.2.1.names s.1 t.1 s.2 s' t') : Rel C K k J rs s' H u t' :=
  h.move e.tabs e.grow (by rw [e.ideal, e.coins, h.coins]) (e.ideal ▸ Later.refl _) (by rw [e.coins]) (e.ideal ▸ h.board)
    (fun _ _ _ _ f => e.ideal ▸ f) rfl rfl rfl
/-- One round moves. -/
theorem Rel.sit (h : Rel C K k J rs s H u t) {r known trip entries} (tabs : Tabs K H N' s'.2 t'.2) (grow : Grow s.2 s'.2)
    (names : ∀ x : Name Γ, x.2 ≠ (id, i) → N' x = t.2.2.1.names x) (coins : s'.1.coins = t'.1.coins) (later : Later s.1.coins s'.1.coins)
    (lam : ∀ x ≠ (id, i), t'.1.lam x = t.1.lam x) (board : Board C s'.1 u'.board)
    (others : ∀ l ∉ C, ∀ r e, (r.1, l) ≠ (id, i) → s'.1.bound r = some (some (some l, e)) → s.1.bound r = some (some (some l, e)))
    (seats : u'.seats = (u.sit i id (seat r known trip entries)).seats)
    (sat : Sat C K i id s'.2 s'.1 (t'.1.lam (id, i)) N' r known trip entries) (tr : u'.tr = u.tr) (joins : u'.joins.Sublist J') :
    Rel C K k J' (update rs i (update (rs i) id (some r))) s' H u' t' := by
  refine ⟨tabs.names ▸ tabs, coins, board, fun l hl id' => ?_, tr ▸ h.tr, joins⟩
  rw [seats, tabs.names, Up.sit]
  by_cases e : (id', l) = (id, i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp only [update_self]; exact .sat sat
  · have : update rs i (update (rs i) id (some r)) l id' = rs l id' ∧
        update u.seats i (update (u.seats i) id (some (seat r known trip entries))) l id' = u.seats l id' := by
      by_cases a : l = i
      · subst a; have : id' ≠ id := fun b => e (by rw [b]); simp [this]
      · simp [a]
    simp only [this.1, this.2, lam _ e]
    exact (h.slots l hl id').keep grow later (fun j => names _ e) fun _ _ _ => others l hl _ _ e
/-- One round moves, while the board and the coins stay. -/
theorem Rel.next (h : Rel C K k J rs s H u t) {r known trip entries} {c} (e : Still K H N' s.1 c s.2 s' t')
    (names : ∀ x : Name Γ, x.2 ≠ (id, i) → N' x = t.2.2.1.names x) (coins : c.coins = t.1.coins) (lam : ∀ x ≠ (id, i), c.lam x = t.1.lam x)
    (sat : Sat C K i id s'.2 s.1 (c.lam (id, i)) N' r known trip entries) :
    Rel C K k J (update rs i (update (rs i) id (some r))) s' H (u.sit i id (seat r known trip entries)) t' :=
  h.sit e.tabs e.grow names (by rw [e.ideal, e.coins, coins, h.coins]) (e.ideal ▸ Later.refl _) (e.coins ▸ lam) (e.ideal ▸ h.board)
    (fun _ _ _ _ _ f => e.ideal ▸ f) rfl (by rw [e.ideal, e.coins]; exact sat) rfl h.joins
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
  have tb : Tabs K (put (V := fun _ => Out) H x v) t.2.2.1.names (put s.2 (.inl x) v) t.2 := by
    refine ⟨h.tabs.key, rfl, h.tabs.tossed, fun y => ?_, fun y => (put_ne (by simp)).trans (h.tabs.ora y),
      fun y => (put_ne (by simp)).trans (h.tabs.pool y)⟩
    by_cases e : y = x
    · subst e; exact (put_self ..).trans (put_self (V := fun _ => Out) ..).symm
    · exact (put_ne (by simpa using e)).trans ((h.tabs.hash y).trans (put_ne (V := fun _ => Out) e).symm)
  refine ⟨tb, h.coins, h.board, fun l hl id => (h.slots l hl id).keep g (Later.refl _) (fun _ => rfl) fun _ _ _ f => f, fun y hy => ?_, h.joins⟩
  obtain ⟨o, e, f⟩ := h.tr y hy
  exact ⟨o, (tb.hash _).symm.trans (g _ _ ((h.tabs.hash _).trans e)), f⟩
theorem Rel.rounds (h : Rel C K k J rs s H u t) {rs' : Party Γ.ρ → Rounds Γ} (e : ∀ i ∉ C, rs' i = rs i) : Rel C K k J rs' s H u t :=
  ⟨h.tabs, h.coins, h.board, fun i hi id => e i hi ▸ h.slots i hi id, h.tr, h.joins⟩

/-! ## What the coins answer -/
theorem triple_add (lam : Four) (x y : Coin) : triple lam (x + y) = triple lam x + triple lam y := by
  simp only [triple, Prod.mk_add_mk, Prod.mk.injEq, Prod.fst_add, Prod.snd_add, and_true]
  constructor <;> funext j <;> simp only [Coin.link, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add] <;> ring
theorem triple_zero (lam : Four) : triple lam 0 = 0 := by
  have := triple_add lam 0 0; rw [add_zero] at this; exact left_eq_add.1 this
theorem base_part {b : BaseSt Γ} {P : Coins Γ} {pad : Party Γ.ρ → Coin} {n} (tb : Tabs K H N T b)
    (e : ∀ l ∈ (P.set \ C).erase i, T (.inr (.inr (padAt K id i l n))) = some (pad l)) :
    lawWith (base C false false) (part (R := Rest.Ans) C P id i n) b = .pure (P.shares.elim 0 (· n i) + signed (P.set \ C) i pad, b) := by
  have : lawWith (base C false false) (forMembers ((P.set \ C).erase i) 0 fun l => padCall (R := Rest.Ans) (id, i, l, n)) b =
      .pure (fun l => if l ∈ (P.set \ C).erase i then pad l else 0, b) := law_each_pure fun l => by
    split_ifs with m
    · have a : b.1.pub (.pads (b.1.pair i l) id (min i l) (max i l) n) = some (pad l) := by
        have := (tb.pool _).symm.trans (e l m); rwa [← tb.key] at this
      refine (lawWith_call _ (Sum.inl (id, i, l, n)) b).trans ?_
      simp only [base, padHost, if_neg (ne_of_mem_erase m).symm, Bool.false_eq_true, false_and, if_false, KeySt.readPub, ro_some _ a,
        PMF.pure_map]
    · rfl
  rw [part, lawWith_map, this, PMF.pure_map]
  congr 3; exact sum_congr rfl fun l m => by simp only [if_pos m]
variable {c : CoinSt Γ} {T₀ : Table Γ} {S size coins known}
theorem low_share (hi : i ∉ C) (e : Still K H N z c T₀ s t) (zc : z.coins = c.coins) (d : Dealt C K T₀ id i S size coins known (z.coins id)) (n) :
    ∃ E, lawWith (low C) (coin (.share i id n)) t = .pure (E, t) ∧ E + (known n).1 = (coins n).1 := by
  obtain ⟨c, b⟩ := t; obtain ⟨-, rfl, tb, g⟩ := e
  obtain ⟨P, u, pad, e, rfl, rfl, f, a, p, q⟩ := d
  replace e : c.coins id = some P := zc ▸ e
  rw [low_coin]; simp only [coinLayer, e, Option.elim_some, hi, f, not_false_iff, true_and, Bool.false_eq_true, if_false, q n]
  split_ifs with m
  · rw [lawWith_map, base_part tb fun l hl => g _ _ (p n m l hl)]
    simp only [PMF.pure_map, a]; exact ⟨_, rfl, rfl⟩
  · exact ⟨0, PMF.pure_map .., by simp⟩
theorem low_link (hi : i ∉ C) (e : Still K H N z c T₀ s t) (zc : z.coins = c.coins) (d : Dealt C K T₀ id i S size coins known (z.coins id))
    (new : c.lam (id, i) = none) (lam : Four) :
    ∃ v, lawWith (low C) (coin (.link i id lam)) t = .pure (v, { c with lam := update c.lam (id, i) (some lam) }, t.2) ∧
      ∀ n, v n + triple lam (known n) = triple lam (coins n) := by
  obtain ⟨c, b⟩ := t; obtain ⟨-, rfl, tb, g⟩ := e
  obtain ⟨P, u, pad, e, rfl, rfl, f, a, p, q⟩ := d
  replace e : c.coins id = some P := zc ▸ e
  rw [low_coin]; simp only [coinLayer, e, Option.elim_some, hi, f, not_false_iff, true_and, show c.lam (id, i) = none from new, Option.getD_none, if_true]
  rw [lawWith_map, law_each_pure fun n => base_part tb fun l hl => g _ _ (p n n.2 l hl)]
  simp only [PMF.pure_map, a]
  refine ⟨_, rfl, fun n => ?_⟩
  rw [q n]; split_ifs with m
  · simp only [triple_add]; rfl
  · rw [zero_add, zero_add]
theorem low_named (t : CoinSt Γ × BaseSt Γ) : ∃ v, lawWith (low C) (coin (.named id)) t = .pure (v, t) :=
  ⟨_, (low_coin C _ t.1 t.2).trans (PMF.pure_map ..)⟩
theorem low_seen (t : CoinSt Γ × BaseSt Γ) : ∃ v, lawWith (low C) (sec .seen) t = .pure (v, t) :=
  ⟨_, (low_sec C _ t.1 t.2).trans (PMF.pure_map ..)⟩
theorem low_fix (t : CoinSt Γ × BaseSt Γ) (tr l size off) : lawWith (low C) (toss (.fix id tr l size off)) t = .pure ((), t) :=
  (low_toss C _ t.1 t.2).trans (by simp [tossHost, PMF.pure_map])
theorem low_ready (t : CoinSt Γ × BaseSt Γ) (seed ok) : lawWith (low C) (toss (.ready id seed ok)) t = .pure ((), t) :=
  (low_toss C _ t.1 t.2).trans (by simp [tossHost, PMF.pure_map])
theorem low_completing (t : CoinSt Γ × BaseSt Γ) (tr p) (u : Up Γ) :
    ∃ L, lawWith (low C) (completing C tr id p u) t = .pure ({ u with lists := L }, t) := by
  obtain ⟨v, e⟩ := low_seen (C := C) t
  rw [completing, lawWith_seq, e, PMF.pure_bind]
  split_ifs
  · obtain ⟨w, f⟩ := low_named (C := C) (id := id) t
    simp only [lawWith_seq, f, PMF.pure_bind]
    rw [low_fix, PMF.pure_bind]; exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end Glaze.Game.Hybrid.Lay
