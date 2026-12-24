import LedgerRules.CountedScanCodec
import Batteries.Data.List.Perm
/-! Stateful sync finds what an INTACT sender numbered, from a state that is in step with the chain. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.PaymentProtocol
open List PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : PS W} {au vr : W} {ga : Nat} {on : W → Bool}
theorem mem_win {g n i} : i ∈ win g n ↔ i ≠ 0 ∧ n + 1 - g ≤ i ∧ i < n + 1 - g + 2 * g := by
  simp only [win, mem_filter, mem_map, mem_range, bne_iff_ne]
  exact ⟨fun ⟨⟨k, a, b⟩, c⟩ => by omega, fun h => ⟨⟨i - (n + 1 - g), by omega, by omega⟩, h.1⟩⟩
abbrev Ep.all (e : Ep W) : List (Rw W) := e.fst ++ e.rep
abbrev Ep.fu (e : Ep W) : Nat := 2 * (e.fst.length + e.rep.length) + 1
theorem Ep.le (e : Ep W) : e.all.length ≤ e.fu := by simp only [Ep.all, Ep.fu, length_append]; omega
local notation "RD" => round o P X ga au vr on
local notation "RS" => rounds o P X ga au vr on
theorem rd_mem {rs : Ep W} {s y x} (h : (y, x) ∈ (rs.all.flatMap (opens o P X ga au vr (rs.hit s.2) s.1)).filter (on <| ·.2.nt.cm o)) : x ∈ (RD rs s).2 :=
  mem_eraseDups.2 (mem_append_left _ (mem_append_right _ (mem_map.2 ⟨_, h, rfl⟩)))
theorem rounds_keep {rs x} : ∀ {k s}, x ∈ s.2 → x ∈ (RS rs k s).2
  | 0, _, h => h
  | k + 1, s, h => by
    have : x ∈ (RD rs s).2 := by simp [round, h]
    simp only [rounds]; split; exact this; exact rounds_keep this
theorem sync_keep {x} : ∀ {es s}, x ∈ s.2 → x ∈ (sync o P X ga au vr on es s).2
  | [], _, h => h
  | _ :: es, _, h => sync_keep (es := es) (rounds_keep h)
variable (o P X au vr ga on) in
/-- a counter of the state (At), its window g, and the rows of a table that carry number i and open to x (Good) -/
structure Ctr (At : St W → Nat → Prop) (g N : Nat) (Good : Ep W → Nat → Got W → Prop) : Prop where
  g0 : 0 < g
  fn : ∀ {s n m}, At s n → At s m → n = m
  step : ∀ rs s n, At s.1 n → n + 2 * g ≤ N → ∃ m, At (RD rs s).1 m ∧ n ≤ m ∧ (m = n ∨ m ∈ win g n ∧ ∃ x, Good rs m x) ∧ ∀ i x, Good rs i x → i ∈ win g n → x ∈ (RD rs s).2 ∧ i ≤ m
  few : ∀ rs (l : List Nat), l.Nodup → (∀ i ∈ l, ∃ x, Good rs i x) → l.length ≤ rs.all.length
section
variable {At : St W → Nat → Prop} {g N : Nat} {Good : Ep W → Nat → Got W → Prop} (C : Ctr o P X au vr ga on At g N Good)
include C
theorem Ctr.run {rs} (hb : ∀ j x, Good rs j x → j + 2 * g ≤ N) : ∀ k s n, At s.1 n → n + 2 * g ≤ N → ∃ m, At (RS rs k s).1 m ∧ n ≤ m ∧ (m = n ∨ ∃ x, Good rs m x) ∧
    ∀ i x, Good rs i x → i ≠ 0 → n < i + g → i < n + g + k → 0 < k → (∀ j, n < j → j + g ≤ i → ∃ x, Good rs j x) → x ∈ (RS rs k s).2 ∧ i ≤ m
  | 0, s, n, h, _ => ⟨n, h, Nat.le_refl _, .inl rfl, fun _ _ _ _ _ _ c => absurd c (by omega)⟩
  | k + 1, s, n, h, nb => by
    obtain ⟨m, a, b, c, d⟩ := C.step rs s n h nb; have g0 := C.g0
    have pr {i} (f : ∀ j, n < j → j + g ≤ i → ∃ x, Good rs j x) (w : n + g < i) : n < m := by
      obtain ⟨y, e⟩ := f (n + 1) (by omega) (by omega); exact (d _ y e (mem_win.2 (by omega))).2
    simp only [rounds]; split
    · rename_i e; have := C.fn h (e ▸ a)
      exact ⟨m, a, b, c.imp_right (·.2), fun i x u z v _ _ f => d i x u (mem_win.2 (by have := @pr i f; omega))⟩
    · obtain ⟨m', a', b', c', d'⟩ := Ctr.run hb k _ m a (c.elim (· ▸ nb) fun ⟨_, y, u⟩ => hb _ y u)
      refine ⟨m', a', by omega, c'.elim (fun e => e ▸ c.imp_right (·.2)) .inr, fun i x u z v w _ f => ?_⟩
      by_cases e : i ∈ win g n
      · exact ⟨rounds_keep (d i x u e).1, by have := (d i x u e).2; omega⟩
      · rw [mem_win] at e; have := @pr i f; have := c.imp_right fun c => mem_win.1 c.1
        exact d' i x u z (by omega) (by omega) (by omega) fun j p q => f j (by omega) q
omit C in
/-- the state is in step with the numbers D that are done: none above n, all up to n - g; N bounds the numbers in play -/
def Step (g N : Nat) (D : Nat → Prop) (n : Nat) : Prop := (∀ m, D m → m ≤ n) ∧ (∀ m, m ≠ 0 → m + g ≤ n → D m) ∧ n + 2 * g ≤ N
omit C in
/-- the sender's rule as the chain shows it: under a number j, all numbers up to j - g are in this table or before -/
def Rule (g N : Nat) (Good : Ep W → Nat → Got W → Prop) : (Nat → Prop) → List (Ep W) → Prop
  | _, [] => True
  | D, rs :: es => (∀ j x, Good rs j x → (j ≠ 0 ∧ j + 2 * g ≤ N) ∧ ∀ m, m ≠ 0 → m + g ≤ j → D m ∨ ∃ y, Good rs m y) ∧ Rule g N Good (fun m => D m ∨ ∃ y, Good rs m y) es
theorem Ctr.epoch {rs es k s n D} (f : rs.all.length ≤ k) (h : At s.1 n) (S : Step g N D n) (R : Rule g N Good D (rs :: es)) :
    ∃ m, At (RS rs k s).1 m ∧ Step g N (fun m => D m ∨ ∃ y, Good rs m y) m ∧ ∀ i x, Good rs i x → ¬ D i → x ∈ (RS rs k s).2 := by
  obtain ⟨m, a, b, c, d⟩ := C.run (fun j x u => (R.1 j x u).1.2) k s n h S.2.2; have g0 := C.g0
  have F i x (u : Good rs i x) (v : ¬ D i) : x ∈ (RS rs k s).2 ∧ i ≤ m := by
    have ⟨⟨z, _⟩, r⟩ := R.1 i x u
    have e j (p : n < j) (q : j + g ≤ i) : ∃ x, Good rs j x := (r j (by omega) q).resolve_left fun t => by have := S.1 j t; omega
    have := C.few rs (i :: range' (n + 1) (i - g - n)) (nodup_cons.2 ⟨by simp [mem_range'_1]; omega, nodup_range' ..⟩) fun j p => by
      rcases mem_cons.1 p with rfl | p; exact ⟨x, u⟩; rw [mem_range'_1] at p; exact e j (by omega) (by omega)
    simp only [length_cons, length_range'] at this
    exact d i x u z (Nat.lt_of_not_le fun t => v (S.2.1 i z t)) (by omega) (by omega) e
  refine ⟨m, a, ⟨fun j p => ?_, fun j z p => ?_, c.elim (· ▸ S.2.2) fun ⟨y, u⟩ => (R.1 m y u).1.2⟩, fun i x u v => (F i x u v).1⟩
  · by_cases t : D j
    · have := S.1 j t; omega
    · obtain ⟨y, u⟩ := p.resolve_left t; exact (F j y u t).2
  · rcases c with rfl | ⟨y, u⟩; exact .inl (S.2.1 j z p); exact (R.1 m y u).2 j z p
theorem Ctr.sync : ∀ {a : List (Ep W)} {rs b s n D i x}, At s.1 n → Step g N D n → Rule g N Good D (a ++ rs :: b) → Good rs i x → ¬ D i →
    (∀ r ∈ a, ∀ y, ¬ Good r i y) → x ∈ (sync o P X ga au vr on (a ++ rs :: b) s).2
  | [], _, b, _, _, _, _, _, h, S, R, u, v, _ => let ⟨_, _, _, d⟩ := C.epoch (Nat.le_succ_of_le (Ep.le _)) h S R; sync_keep (es := b) (d _ _ u v)
  | r :: a, _, _, _, _, _, _, _, h, S, R, u, v, w => let ⟨_, h', S', _⟩ := C.epoch (Nat.le_succ_of_le (Ep.le _)) h S R
    Ctr.sync (a := a) h' S' R.2 u (fun t => t.elim v fun ⟨y, t⟩ => w r mem_cons_self y t) fun r m => w r (mem_cons_of_mem _ m)
end
theorem fold_max {α} {At : St W → Nat → Prop} {f : Src W → Nat} (B : ∀ s n y, At s n → At (bump s y) (max n (f y))) : ∀ (l : List (Src W × α)) s n, At s n →
    ∃ m, At (l.foldl (bump · ·.1) s) m ∧ n ≤ m ∧ (m = n ∨ ∃ y ∈ l, f y.1 = m) ∧ ∀ y ∈ l, f y.1 ≤ m
  | [], s, n, h => ⟨n, h, Nat.le_refl _, .inl rfl, by simp⟩
  | y :: l, s, n, h => by
    obtain ⟨m, a, b, c, d⟩ := fold_max B l _ _ (B s n y.1 h)
    refine ⟨m, a, by omega, ?_, fun z k => (mem_cons.1 k).elim (fun e => by subst e; omega) (d z)⟩
    rcases c with c | ⟨z, k, c⟩
    · by_cases e : m = n; exact .inl e; exact .inr ⟨y, mem_cons_self, by omega⟩
    · exact .inr ⟨z, mem_cons_of_mem _ k, c⟩
theorem mem_opens {as s r y x} : (y, x) ∈ opens o P X ga au vr as s r ↔
    r.ct ≠ [] ∧ (∃ a < s.na + ga, r.tag = some (he o (adr o P X au vr a).2) ∧ y = .ch a (keyF o X vr a r) 0 ∧ opnI o P X au vr a (keyF o X vr a r) r = some x) ∨
    r.ct = [] ∧ (((r.A ∈ as ∧ r.tag = some (tagO o X vr r.A)) ∧ y = .own ∧ x ∈ opnO o P X au vr r) ∨
      ∃ c ∈ s.chs, ∃ i ∈ win X.g c.2.2, r.tag = some (tag o X c.2.1 i) ∧ y = .ch c.1 c.2.1 i ∧ opnI o P X au vr c.1 c.2.1 r = some x) := by
  simp only [opens]; split <;> rename_i c <;> simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c <;>
    simp only [c, wantF, wantI, mem_ite_nil_right, Bool.and_eq_true, contains_iff_mem, mem_filterMap, mem_map, mem_filter, mem_range, mem_append, mem_flatMap, Option.map_eq_some_iff, Prod.mk.injEq, beq_iff_eq,
      ne_eq, not_true, not_false_iff, true_and, false_and, false_or, or_false]
  · exact ⟨fun ⟨_, ⟨_, ⟨⟨a, p, rfl⟩, q⟩, rfl⟩, _, u, v, rfl⟩ => ⟨a, p, q, v.symm, u⟩, fun ⟨a, p, q, v, u⟩ => ⟨a, ⟨_, ⟨⟨a, p, rfl⟩, q⟩, rfl⟩, _, u, v.symm, rfl⟩⟩
  · exact or_congr ⟨fun ⟨p, _, u, v, rfl⟩ => ⟨p, v.symm, u⟩, fun ⟨p, v, u⟩ => ⟨p, _, u, v.symm, rfl⟩⟩
      (exists_congr fun c => and_congr_right fun _ => ⟨fun ⟨_, ⟨_, ⟨⟨a, p, rfl⟩, q⟩, rfl⟩, _, u, v, rfl⟩ => ⟨a, p, q, v.symm, u⟩,
        fun ⟨a, p, q, v, u⟩ => ⟨a, ⟨_, ⟨⟨a, p, rfl⟩, q⟩, rfl⟩, _, u, v.symm, rfl⟩⟩)
variable (o X) in
/-- no two numbers below N give one tag under k (else a collision of H under the tag sk) -/
def Apart (k : W) (N : Nat) : Prop := ∀ i < N, ∀ j < N, tag o X k i = tag o X k j → i = j
theorem few {k N} (I : Apart o X k N) {rs : List (Rw W)} {l : List Nat} (d : l.Nodup) (h : ∀ i ∈ l, i < N ∧ ∃ r ∈ rs, r.tag = some (tag o X k i)) : l.length ≤ rs.length := by
  have : l.map (fun i => some (tag o X k i)) <+~ rs.map Rw.tag := subperm_of_subset
    (pairwise_map.2 (d.imp_of_mem fun a b n e => n (I _ (h _ a).1 _ (h _ b).1 (Option.some.inj e)))) fun t m => by
      obtain ⟨i, a, rfl⟩ := mem_map.1 m; obtain ⟨-, r, b, c⟩ := h i a; exact mem_map.2 ⟨r, b, c⟩
  simpa using this.length_le
variable (o P X au vr on) in
def GoodI (a : Nat) (k : W) (N : Nat) (rs : Ep W) (i : Nat) (x : Got W) : Prop :=
  (i ≠ 0 ∧ i < N) ∧ ∃ r ∈ rs.all, r.ct = [] ∧ r.tag = some (tag o X k i) ∧ opnI o P X au vr a k r = some x ∧ on (x.nt.cm o) = true
/-- the state has the channel of key k once, on address a, at number n -/
def Has (a : Nat) (k : W) (s : St W) (n : Nat) : Prop := (a, k, n) ∈ s.chs ∧ ∀ c ∈ s.chs, c.2.1 = k → c = (a, k, n)
def num (k : W) : Src W → Nat | .ch _ k' i => if k' = k then i else 0 | _ => 0
theorem has_bump {a} {k : W} s n y (h : Has a k s n) : Has a k (bump s y) (max n (num k y)) := by
  cases y with
  | own => simpa [bump, num, Has] using h
  | ch a' k' i =>
    simp only [bump, num]; split <;> rename_i e
    · refine ⟨mem_map.2 ⟨_, h.1, by by_cases t : k = k' <;> simp [t, eq_comm]⟩, fun c0 m0 u => ?_⟩
      obtain ⟨c, m, rfl⟩ := mem_map.1 m0
      by_cases t : c.2.1 = k' <;> simp only [t, ite_true, ite_false] at u ⊢
      · subst u; rw [h.2 c m t]; simp
      · rw [h.2 c m u, if_neg fun v => t (u.trans v.symm)]; simp
    · have t : ¬ k' = k := fun t => e (any_eq_true.2 ⟨_, h.1, by simp [t]⟩)
      simp only [t, ite_false, Nat.max_zero]
      exact ⟨mem_append_left _ h.1, fun c m u => (mem_append.1 m).elim (h.2 c · u) fun m => by cases mem_singleton.1 m; exact absurd u t⟩
theorem ctrI {a k N} (g : 0 < X.g) (I : Apart o X k N) : Ctr o P X au vr ga on (Has a k) X.g N (GoodI o P X au vr on a k N) where
  g0 := g
  fn a b := by simpa using b.2 _ a.1 rfl
  few _ _ d h := few I d fun i m => let ⟨_, a, r, b, _, c, _⟩ := h i m; ⟨a.2, r, b, c⟩
  step rs s n h nb := by
    obtain ⟨m, a, b, c, d⟩ := fold_max has_bump ((rs.all.flatMap (opens o P X ga au vr (rs.hit s.2) s.1)).filter (on <| ·.2.nt.cm o)) s.1 n h
    refine ⟨m, a, b, ?_, fun i x ⟨_, r, p, q, t, u, v⟩ w => ?_⟩
    · refine (Decidable.em _).imp_right fun e => ?_
      obtain ⟨⟨y, x⟩, p0, rfl⟩ := c.resolve_left e; clear c
      obtain ⟨p1, v⟩ := mem_filter.1 p0; obtain ⟨r, p, u0⟩ := mem_flatMap.1 p1
      rcases mem_opens.1 u0 with ⟨-, _, -, -, rfl, -⟩ | ⟨q, ⟨-, rfl, u⟩ | ⟨c, z, i, w, t, rfl, u⟩⟩
      · simp [num] at b e; omega
      · simp [num] at b e; omega
      · by_cases f : c.2.1 = k <;> simp only [num, f, ite_true, ite_false] at b e ⊢
        · cases h.2 c z f; exact ⟨w, x, by have := mem_win.1 w; dsimp only at this; omega, r, p, q, t, u, v⟩
        · omega
    · have : (Src.ch _ k i, x) ∈ (rs.all.flatMap (opens o P X ga au vr (rs.hit s.2) s.1)).filter (on <| ·.2.nt.cm o) :=
        mem_filter.2 ⟨mem_flatMap.2 ⟨r, p, mem_opens.2 (.inr ⟨q, .inr ⟨_, h.1, i, w, t, rfl, u⟩⟩)⟩, v⟩
      exact ⟨rd_mem this, by simpa [num] using d _ this⟩
theorem Car.good (L : Law o X) {ovk y n r a N rs} (m : r ∈ Ep.all rs) (h : Car o X ovk y n r) (t : To o P X au vr a y) (c : on (n.cm o) = true) (z : y.a.j ≠ 0 ∧ y.a.j < N) :
    GoodI o P X au vr on a (chan o X ovk y).2 N rs y.a.j (got o X a y n) := ⟨z, r, m, by simp [h.ct, z.1], by simp [h.tag, tagY, z.1], h.opn L t, c⟩
/-- follow-ups on a channel that the state has -/
theorem sync_pay (L : Law o X) {N a rs b s D n r ovk y j k} (g : 0 < X.g) (I : Apart o X (chan o X ovk y).2 N) (H : Has j (chan o X ovk y).2 s.1 k) (S : Step X.g N D k)
    (R : Rule X.g N (GoodI o P X au vr on j (chan o X ovk y).2 N) D (a ++ rs :: b)) (m : r ∈ Ep.all rs) (h : Car o X ovk y n r) (t : To o P X au vr j y) (c : on (n.cm o) = true)
    (z : y.a.j ≠ 0 ∧ y.a.j < N) (d : ¬ D y.a.j) (f : ∀ r ∈ a, ∀ x, ¬ GoodI o P X au vr on j (chan o X ovk y).2 N r y.a.j x) :
    got o X j y n ∈ (sync o P X ga au vr on (a ++ rs :: b) s).2 := (ctrI g I).sync H S R (h.good L m t c z) d f
/-- the window, with no rule: a repeated number within g below the counter is read too -/
theorem round_window (L : Law o X) {rs s n r ovk y j k} (H : (j, (chan o X ovk y).2, k) ∈ s.1.chs) (m : r ∈ Ep.all rs) (h : Car o X ovk y n r) (t : To o P X au vr j y) (c : on (n.cm o) = true)
    (z : y.a.j ≠ 0) (w : k < y.a.j + X.g ∧ y.a.j ≤ k + X.g) : got o X j y n ∈ (RD rs s).2 :=
  rd_mem (y := .ch j _ y.a.j) (mem_filter.2 ⟨mem_flatMap.2 ⟨r, m, mem_opens.2 (.inr ⟨by simp [h.ct, z],
    .inr ⟨_, H, y.a.j, mem_win.2 (by dsimp only; omega), by simp [h.tag, tagY, z], rfl, h.opn L t⟩⟩)⟩, c⟩)
theorem sync_inv {Q : St W → Prop} {es} (B : ∀ rs ∈ es, ∀ s, Q s.1 → Q (RD rs s).1) : ∀ s, Q s.1 → Q (sync o P X ga au vr on es s).1 := by
  induction es with
  | nil => exact fun _ h => h
  | cons rs es ih =>
    have : ∀ k s, Q s.1 → Q (RS rs k s).1 := fun k => by
      induction k with
      | zero => exact fun _ h => h
      | succ k i => intro s h; have := B rs mem_cons_self s h; simp only [rounds]; split; exact this; exact i _ this
    exact fun s h => ih (fun r m => B r (mem_cons_of_mem _ m)) _ (this _ s h)
theorem fold_inv {α} {Q : St W → Prop} : ∀ {l : List (Src W × α)} {s}, (∀ y ∈ l, ∀ s, Q s → Q (bump s y.1)) → Q s → Q (l.foldl (bump · ·.1) s)
  | [], _, _, h => h
  | y :: l, s, B, h => fold_inv (l := l) (fun z m => B z (mem_cons_of_mem _ m)) (B y mem_cons_self s h)
theorem sync_na {es s} : s.1.na ≤ (sync o P X ga au vr on es s).1.na := sync_inv (Q := (s.1.na ≤ ·.na)) (fun _ _ _ => fold_inv (Q := (s.1.na ≤ ·.na)) fun y _ t h => by
  cases y.1 <;> simp only [bump]; exact h; split; exact h; exact Nat.le_trans h (Nat.le_max_left ..)) s (Nat.le_refl _)
theorem first_opens (L : Law o X) {s : St W} {as n r ovk y j} (h : Car o X ovk y n r) (t : To o P X au vr j y) (z : y.a.j = 0) (f : ¬ Fails o X vr ovk j y) (lt : j < s.na + ga) :
    (.ch j (chan o X ovk y).2 0, got o X j y n) ∈ opens o P X ga au vr as s r := mem_opens.2 (.inl ⟨by simp [h.ct, z, t.ct L], j, lt,
  by unfold To at t; simp [h.tag, tagY, z, t], by rw [h.key t z f], by rw [h.key t z f]; exact h.opn L t⟩)
/-- first contacts. State premise: the address is below na + ga. Any number of senders or salts on one address. -/
theorem sync_first (L : Law o X) {a rs b s n r ovk y j} (m : r ∈ Ep.all rs) (h : Car o X ovk y n r) (t : To o P X au vr j y) (c : on (n.cm o) = true) (z : y.a.j = 0) (lt : j < s.1.na + ga) :
    got o X j y n ∈ (sync o P X ga au vr on (a ++ rs :: b) s).2 ∨ Fails o X vr ovk j y := by
  refine (Decidable.em (X.dec _ _ ≠ _)).symm.imp_left fun f => ?_
  have e := sync_na (o := o) (P := P) (X := X) (au := au) (vr := vr) (ga := ga) (on := on) (es := a) (s := s)
  rw [sync, foldl_append]; refine sync_keep (es := b) ?_
  have : got o X j y n ∈ (RD rs (sync o P X ga au vr on a s)).2 := rd_mem
    (mem_filter.2 ⟨mem_flatMap.2 ⟨r, m, first_opens L h t z f (by omega)⟩, c⟩)
  show _ ∈ (RS rs (rs.fu + 1) (sync o P X ga au vr on a s)).2
  generalize rs.fu = u; simp only [rounds]; split; exact this; exact rounds_keep this
def Lacks (k : W) (s : St W) : Prop := ∀ c ∈ s.chs, c.2.1 ≠ k
theorem lacks_bump {k : W} {s y} (h : Lacks k s) : Lacks k (bump s y) ∨ ∃ a i, y = .ch a k i ∧ Has a k (bump s y) i := by
  cases y with
  | own => exact .inl h
  | ch a k' i =>
    simp only [bump]; split <;> rename_i e
    · refine .inl fun c0 m0 => ?_
      obtain ⟨c, m, rfl⟩ := mem_map.1 m0; split; rename_i t; exact t ▸ h c m; exact h c m
    · by_cases t : k' = k
      · subst t; exact .inr ⟨a, i, rfl, by simp, fun c m u => (mem_append.1 m).elim (absurd u <| h c ·) mem_singleton.1⟩
      · exact .inl fun c m => (mem_append.1 m).elim (h c) fun m => by cases mem_singleton.1 m; exact t
theorem src_first {k : W} {as s r a i x} (h : Lacks k s) (u : (.ch a k i, x) ∈ opens o P X ga au vr as s r) : i = 0 ∧ r.tag = some (he o (adr o P X au vr a).2) ∧ a < s.na + ga ∧ keyF o X vr a r = k := by
  rcases mem_opens.1 u with ⟨-, _, q, p, e, -⟩ | ⟨-, ⟨-, ⟨⟩, -⟩ | ⟨c, z, _, -, -, e, -⟩⟩
  · cases e; exact ⟨rfl, p, q, rfl⟩
  · cases e; exact absurd rfl (h c z)
/-- tables with no ciphertext for k leave it out -/
theorem sync_lacks {k es s} (n : ∀ rs ∈ es, ∀ r ∈ Ep.all rs, ∀ a, r.tag = some (he o (adr o P X au vr a).2) → keyF o X vr a r ≠ k) (h : Lacks k s.1) : Lacks k (sync o P X ga au vr on es s).1 :=
  sync_inv (Q := Lacks k) (fun rs m s h => fold_inv (fun y p _ g => (lacks_bump g).resolve_right fun ⟨a, i, e, _⟩ => by
    obtain ⟨r, p, u⟩ := mem_flatMap.1 (mem_filter.1 p).1
    have := src_first (x := y.2) h (e ▸ (show (y.1, y.2) ∈ _ from u)); exact n rs m r p a this.2.1 this.2.2.2) h) s h
theorem new_has (L : Law o X) {r0 s n r ovk y j} (H : Lacks (chan o X ovk y).2 s.1)
    (m : r ∈ Ep.all r0) (h : Car o X ovk y n r) (t : To o P X au vr j y) (c : on (n.cm o) = true) (z : y.a.j = 0) (lt : j < s.1.na + ga) (f : ¬ Fails o X vr ovk j y)
    (one : ∀ r ∈ r0.all, ∀ a < s.1.na + ga, keyF o X vr a r = (chan o X ovk y).2 → a = j) : Has j (chan o X ovk y).2 (RD r0 s).1 0 := by
  generalize hk : (chan o X ovk y).2 = k at *
  have p : (Src.ch j k 0, got o X j y n) ∈ (r0.all.flatMap (opens o P X ga au vr (r0.hit s.2) s.1)).filter (on <| ·.2.nt.cm o) :=
    mem_filter.2 ⟨mem_flatMap.2 ⟨r, m, hk ▸ first_opens L h t z f lt⟩, c⟩
  have q : ∀ v ∈ (r0.all.flatMap (opens o P X ga au vr (r0.hit s.2) s.1)).filter (on <| ·.2.nt.cm o), ∀ a i, v.1 = .ch a k i → a = j ∧ i = 0 := fun v p a i e => by
    obtain ⟨r, p, u⟩ := mem_flatMap.1 (mem_filter.1 p).1
    have := src_first (x := v.2) H (e ▸ (show (v.1, v.2) ∈ _ from u)); exact ⟨one r p a this.2.2.1 this.2.2.2, this.1⟩
  have A : Has j k (RD r0 s).1 0 := by
    simp only [round]; generalize filter _ _ = l at p q
    have st : ∀ v ∈ l, ∀ s, Has j k s 0 → Has j k (bump s v.1) 0 := fun v m s h => by
      have : num k v.1 = 0 := by
        cases e : v.1 with | own => rfl | ch a k' i => simp only [num]; split; rename_i t; exact (q v m a i (t ▸ e)).2; rfl
      simpa [this] using has_bump s 0 v.1 h
    obtain ⟨l1, l2, rfl⟩ := append_of_mem p
    have B : ∀ v ∈ l1 ++ _ :: l2, ∀ s, Lacks k s ∨ Has j k s 0 → Lacks k (bump s v.1) ∨ Has j k (bump s v.1) 0 := fun v m s h =>
      h.elim (fun h => (lacks_bump h).imp_right fun ⟨a, i, e, d⟩ => by obtain ⟨rfl, rfl⟩ := q v m a i e; exact d) fun h => .inr (st v m s h)
    rw [foldl_append, foldl_cons]
    refine fold_inv (Q := (Has j k · 0)) (fun v m => st v (by simp [m])) ((B _ p _ (fold_inv (Q := fun s => Lacks k s ∨ Has j k s 0) (fun v m => B v (by simp [m])) (.inl H))).resolve_left fun h => ?_)
    generalize foldl _ s.1 l1 = s' at h; simp only [bump] at h; split at h
    · rename_i e; obtain ⟨c, m, e⟩ := any_eq_true.1 e; exact h _ (mem_map.2 ⟨c, m, rfl⟩) (by simp [beq_iff_eq.1 e])
    · exact h (j, k, 0) (by simp) rfl
  exact A
/-- a new channel: from the table r0 with its first contact on, all that obeys the rule is found -/
theorem sync_new (L : Law o X) {N r0 es s n r ovk y j} (g : 0 < X.g) (I : Apart o X (chan o X ovk y).2 N) (nb : 2 * X.g ≤ N) (H : Lacks (chan o X ovk y).2 s.1)
    (m : r ∈ Ep.all r0) (h : Car o X ovk y n r) (t : To o P X au vr j y) (c : on (n.cm o) = true) (z : y.a.j = 0) (lt : j < s.1.na + ga) (f : ¬ Fails o X vr ovk j y)
    (one : ∀ r ∈ r0.all, ∀ a < s.1.na + ga, keyF o X vr a r = (chan o X ovk y).2 → a = j)
    (R : Rule X.g N (GoodI o P X au vr on j (chan o X ovk y).2 N) (fun _ => False) (r0 :: es)) {a rs b i x} (e : r0 :: es = a ++ rs :: b)
    (u : GoodI o P X au vr on j (chan o X ovk y).2 N rs i x) (w : ∀ r ∈ a, ∀ x, ¬ GoodI o P X au vr on j (chan o X ovk y).2 N r i x) :
    x ∈ (sync o P X ga au vr on (r0 :: es) s).2 := by
  have A := new_has L H m h t c z lt f one
  generalize hk : (chan o X ovk y).2 = k at *
  obtain ⟨v, A', S, d⟩ := (ctrI (ga := ga) g I).epoch (Ep.le _) A ⟨fun _ => False.elim, fun _ _ _ => by omega, by omega⟩ R
  have E : sync o P X ga au vr on (r0 :: es) s = sync o P X ga au vr on es (RS r0 r0.fu (RD r0 s)) := by
    simp only [sync, foldl_cons, rounds]; rw [if_neg fun e => H _ (e ▸ A.1) rfl]
  rw [E]; cases a with
  | nil => cases e; exact sync_keep (d i x u id)
  | cons _ a => cases e; exact (ctrI g I).sync A' S R.2 u (fun t => t.elim id fun ⟨y, t⟩ => w _ mem_cons_self y t) fun r m => w r (mem_cons_of_mem _ m)
/-- the sender's choice gives the rule's clause: if 1..F are done (final, so in earlier tables or this one), so are all numbers up to i - g -/
theorem next_gives {g F busy i} {D : Nat → Prop} (h : next g F busy = some i) (d : ∀ m, m ≠ 0 → m ≤ F → D m) : i ≠ 0 ∧ ∀ m, m ≠ 0 → m + g ≤ i → D m :=
  have := next_rule h; ⟨by omega, fun m z p => d m z (by omega)⟩
/-- recovery then sync IS the sync of the wallet that posted, from its posted state -/
theorem restore (L : Law o X) {new old h s last ns es l} (B : Small o P au vr s last ns) (n : ∀ x ∈ new, (post o P X vr x).bind (getS o P X au vr) = none)
    (p : post o P X vr h = some (putS o s last ns)) : sync o P X ga au vr on es ((recover o P X au vr (new ++ h :: old)).1, l) = sync o P X ga au vr on es (s, l) ∧
      (recover o P X au vr (new ++ h :: old)).2 = (last, ns) := by rw [recover_post L B n p]; exact ⟨rfl, rfl⟩
theorem sync_mid {a rs b s x} (h : x ∈ (RS rs (rs.fu + 1) (sync o P X ga au vr on a s)).2) : x ∈ (sync o P X ga au vr on (a ++ rs :: b) s).2 := by
  rw [sync, foldl_append]; exact sync_keep (es := b) h
theorem rounds_one {rs k s x} (h : x ∈ (RD rs s).2) : x ∈ (RS rs (k + 1) s).2 := by simp only [rounds]; split; exact h; exact rounds_keep h
/-- one step of lineage, first row or repeat, NO counter: the bundle's A is hit -/
theorem round_own {rs : Ep W} {s r x} (m : r ∈ rs.all) (a : r.A ∈ rs.hit s.2) (p : r.ct = []) (q : r.tag = some (tagO o X vr r.A)) (u : x ∈ opnO o P X au vr r) (c : on (x.nt.cm o) = true) :
    x ∈ (RD rs s).2 := rd_mem (y := .own) (mem_filter.2 ⟨mem_flatMap.2 ⟨r, m, mem_opens.2 (.inr ⟨p, .inl ⟨⟨a, q⟩, rfl, u⟩⟩)⟩, c⟩)
variable (o P X au vr on) in
/-- d bundles deep from the notes l: each spends an own lane id (ys empty) or a note above it; true word table: whoever lists those notes is given A -/
inductive Lin (rs : Ep W) (l : List (Got W)) : Nat → Got W → Prop
  | held {d x} : x ∈ l → Lin rs l d x
  | step {d r x} (ys : List (Got W)) : (∀ y ∈ ys, Lin rs l d y) → (∀ k, ys ⊆ k → r.A ∈ rs.hit k) → r ∈ rs.all → r.ct = [] → r.tag = some (tagO o X vr r.A) →
      x ∈ opnO o P X au vr r → on (x.nt.cm o) = true → Lin rs l (d + 1) x
/-- where the loop rests, any depth, above any note found (receipts of this table too) -/
theorem Lin.rest {rs t d x} (e : RD rs t = t) (h : Lin o P X au vr on rs t.2 d x) : x ∈ t.2 := by
  induction h with | held h => exact h | step _ _ a m p q u c i => exact e ▸ round_own m (a _ i) p q u c
theorem Lin.down {rs s d x} (h : Lin o P X au vr on rs s.2 d x) : Lin o P X au vr on rs (RD rs s).2 (d - 1) x := by
  induction h with
  | held h => exact .held (by simp [round, h])
  | @step d r x ys w a m p q u c i => cases d with
    | zero => exact .held (round_own m (a _ fun y k => by cases w y k; assumption) p q u c)
    | succ d => exact .step ys i a m p q u c
theorem Lin.run {rs x} : ∀ {k s d}, d ≤ k → Lin o P X au vr on rs s.2 d x → x ∈ (RS rs k s).2
  | 0, _, _, l, h => by cases Nat.le_zero.1 l; cases h; assumption
  | k + 1, s, d, l, h => by simp only [rounds]; split; rename_i e; exact e.symm ▸ h.rest e; exact Lin.run (by omega) h.down
/-- lineage inside a table, from what was held or found before it; d is at most the number of rows -/
theorem sync_own {a rs b s d x} (h : Lin o P X au vr on rs (sync o P X ga au vr on a s).2 d x) (l : d ≤ rs.all.length) : x ∈ (sync o P X ga au vr on (a ++ rs :: b) s).2 :=
  sync_mid (h.run (by have := rs.le; omega))
def Knows (a : Nat) (k : W) (s : St W) : Prop := ∃ n, (a, k, n) ∈ s.chs
theorem knows_rd {a k rs s} (h : Knows a k s.1) : Knows a k (RD rs s).1 := fold_inv (Q := Knows a k) (fun y _ t ⟨n, m⟩ => by
  cases y.1 with
  | own => exact ⟨n, m⟩
  | ch a' k' i =>
    simp only [bump]; split
    · by_cases e : k = k'; exact ⟨max n i, mem_map.2 ⟨_, m, by simp [e]⟩⟩; exact ⟨n, mem_map.2 ⟨_, m, by simp [e]⟩⟩
    · exact ⟨n, mem_append_left _ m⟩) h
theorem round_again (L : Law o X) {rs : Ep W} {s n r ovk y j} (H : Knows j (chan o X ovk y).2 s.1) (m : r ∈ rs.rep) (h : Car o X ovk y n r) (t : To o P X au vr j y) (c : on (n.cm o) = true)
    : got o X j y n ∈ (RD rs s).2 := let ⟨_, k⟩ := H
  mem_eraseDups.2 (mem_append_right _ (mem_filter.2 ⟨mem_flatMap.2 ⟨r, m, mem_filterMap.2 ⟨_, k, h.opn L t⟩⟩, c⟩))
/-- a repeat on a channel in the state, at any number, with no rule (a repeated tag of index 0: sync_first) -/
theorem sync_again (L : Law o X) {a rs b s n r ovk y j} (H : Knows j (chan o X ovk y).2 s.1) (m : r ∈ Ep.rep rs) (h : Car o X ovk y n r) (t : To o P X au vr j y) (c : on (n.cm o) = true)
    : got o X j y n ∈ (sync o P X ga au vr on (a ++ rs :: b) s).2 :=
  sync_mid (rounds_one (round_again L (sync_inv (Q := Knows _ _) (fun _ _ _ => knows_rd) s H) m h t c))
/-- the same on a channel that this sync opens in table r0 (A: new_has) -/
theorem again_new (L : Law o X) {r0 es a rs b s n r ovk y j} (H : Lacks (chan o X ovk y).2 s.1) (A : Has j (chan o X ovk y).2 (RD r0 s).1 0) (e : r0 :: es = a ++ rs :: b) (m : r ∈ Ep.rep rs)
    (h : Car o X ovk y n r) (t : To o P X au vr j y) (c : on (n.cm o) = true) : got o X j y n ∈ (sync o P X ga au vr on (r0 :: es) s).2 := by
  have E : sync o P X ga au vr on (r0 :: es) s = sync o P X ga au vr on es (RS r0 r0.fu (RD r0 s)) := by
    simp only [sync, foldl_cons]; rw [rounds, if_neg fun e => H _ (e ▸ A.1) rfl]
  cases a with
  | nil => cases e; rw [E]; exact sync_keep (rounds_one (round_again L ⟨0, A.1⟩ m h t c))
  | cons _ a =>
    cases e; rw [E]; refine sync_again L ?_ m h t c
    have : ∀ k s, Knows j (chan o X ovk y).2 s.1 → Knows j (chan o X ovk y).2 (RS r0 k s).1 := fun k => by
      induction k with | zero => exact fun _ h => h | succ k i => intro s h; simp only [rounds]; split; exact knows_rd h; exact i _ (knows_rd h)
    exact this _ _ ⟨0, A.1⟩
/-- As of last. The state after tables u (cut at a fork point or a post's last), with any notes l, finds on any continuation what u did not show.
    Rule is asked of the chain only, so a hostile payer's 1..5 in one bundle is covered. -/
theorem Ctr.asOf {At g N Good} (C : Ctr o P X au vr ga on At g N Good) {a rs b l i x} : ∀ {u s n D}, At s.1 n → Step g N D n → Rule g N Good D (u ++ (a ++ rs :: b)) → Good rs i x → ¬ D i →
    (∀ r ∈ u ++ a, ∀ y, ¬ Good r i y) → x ∈ (PaymentProtocol.sync o P X ga au vr on (a ++ rs :: b) ((PaymentProtocol.sync o P X ga au vr on u s).1, l)).2
  | [], s, _, _, h, S, R, G, v, w => C.sync (s := (s.1, l)) h S R G v w
  | r :: u, _, _, _, h, S, R, G, v, w => let ⟨_, h', S', _⟩ := C.epoch (Nat.le_succ_of_le (Ep.le _)) h S R
    Ctr.asOf C (u := u) h' S' R.2 G (fun t => t.elim v fun ⟨y, t⟩ => w r mem_cons_self y t) fun r m => w r (mem_cons_of_mem _ m)
variable (o P X au vr ga) in
/-- the short list: repeats under an asked tag (none omitted as seen) or a number 1..n + g of a channel -/
def short (as : List W) (s : St W) (r : Rw W) : Bool := asked (asks o P X ga au vr [] as s) r || s.chs.any fun c => (range' 1 (c.2.2 + X.g)).any fun i => r.tag == some (tag o X c.2.1 i)
/-- same state; what is lost comes from a repeat outside the list; an honest follow-up numbered at most n + g is not lost -/
theorem round_short (L : Law o X) {rs : Ep W} {s} : let e : Ep W := ⟨rs.fst, rs.rep.filter (short o P X au vr ga (rs.hit s.2) s.1), rs.hit⟩
    (RD e s).1 = (RD rs s).1 ∧ (∀ x ∈ (RD rs s).2, x ∈ (RD e s).2 ∨ ∃ r ∈ rs.rep, short o P X au vr ga (rs.hit s.2) s.1 r = false ∧ x ∈ again o P X au vr s.1 r) ∧
    ∀ {n r ovk y j k}, (j, (chan o X ovk y).2, k) ∈ s.1.chs → r ∈ rs.rep → Car o X ovk y n r → To o P X au vr j y → on (n.cm o) = true → y.a.j ≠ 0 → y.a.j ≤ k + X.g →
      got o X j y n ∈ (RD e s).2 := by
  have : (rs.rep.filter (short o P X au vr ga (rs.hit s.2) s.1)).flatMap (opens o P X ga au vr (rs.hit s.2) s.1) = rs.rep.flatMap (opens o P X ga au vr (rs.hit s.2) s.1) := by
    induction rs.rep with
    | nil => rfl
    | cons r l ih =>
      cases k : short o P X au vr ga (rs.hit s.2) s.1 r <;> simp [filter_cons, k, ih]
      exact opens_asked (Bool.or_eq_false_iff.1 k).1 nofun
  refine ⟨by simp only [round, flatMap_append, this], fun x m => ?_, fun H m h t c z l => round_again L ⟨_, H⟩ (mem_filter.2 ⟨m, Bool.or_eq_true_iff.2 (.inr
    (any_eq_true.2 ⟨_, H, any_eq_true.2 ⟨_, mem_range'_1.2 ⟨Nat.pos_of_ne_zero z, by dsimp only; omega⟩, by simp [h.tag, tagY, z]⟩⟩))⟩) h t c⟩
  simp only [round, flatMap_append, this, mem_eraseDups] at m ⊢
  rcases mem_append.1 m with m | m; exact .inl (mem_append_left _ m)
  obtain ⟨m, c⟩ := mem_filter.1 m; obtain ⟨r, p, u⟩ := mem_flatMap.1 m
  cases k : short o P X au vr ga (rs.hit s.2) s.1 r
  · exact .inr ⟨r, p, k, u⟩
  · exact .inl (mem_append_right _ (mem_filter.2 ⟨mem_flatMap.2 ⟨r, mem_filter.2 ⟨p, k⟩, u⟩, c⟩))
end LedgerRules.ChainCircuits.PaymentProtocol
