import Gyre.Party.Proof.SeedFresh
/-! # Couple: the relation, and reads of the table -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset Member
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
variable {p : Setup} {g : Table} (ids links : Fin p.N → Seed) {a : ℕ} (k : Early p a)

def cellOf (x : Drawn.Proc p) (l : Fin p.N) : Bytes := List.ofFn x.wallet.seed ++ (x.member.batch.sid ++ word x.party) ++ word (l.val + 1)
def InCell (x : Drawn.Proc p) (y : Pt) : Prop := (y.1 = .key ∨ y.1 = .coin) ∧ y.2.2 = false ∧ Cell x y.2.1.1
structure Link (L : Lazy p) (R : Right p) : Prop where
  (m : R.m = L.m) (st : R.st = reseed 0 L.st) (alive : ¬ L.dead) (sound : Sound k L.st L.gh L.m)
  (seeds : ∀ (n : ℕ) y, L.st.procs[n]? = some y → ¬ Waits y.member → (timed k (R.dealt n) 0).2 .session = y.wallet.seed)
  (marks : ∀ y, R.τ y = none → L.τ y ≠ none → Mark ids links k L.st L.gh L.m y)
  (seen : ∀ y c, R.τ y = some c → ∃ l sh, (l, y.2.1, sh) ∈ R.log ∧ tagOf l = some y.1 ∧ sh ⊆ R.shown ∧
    ((∃ (n : ℕ) (x : Drawn.Proc p), L.st.procs[n]? = some x ∧ ¬ Waits x.member ∧ InCell x y) ∨
      L.τ y = some c ∧ ∀ n ∈ sh, ∀ x, L.st.procs[n]? = some x → ¬ InCell x y))
  (cells : ∀ (n : ℕ) x, L.st.procs[n]? = some x → ¬ Waits x.member → ∀ l,
    L.τ (.key, inp (cellOf x l), false) = some (x.wallet.keys l) ∧ L.τ (.coin, inp (cellOf x l), false) = some (x.wallet.coins l))
variable {ids links k} {L : Lazy p} {R : Right p}
theorem shown_dealt {x : Member} (h : Shown x) : ¬ Waits x := fun ⟨_, e⟩ => by obtain ⟨_, h, -⟩ := h; simp [e] at h
theorem Link.shown (T : Link ids links k L R) {n} : n ∈ R.shown ↔ ∃ x, L.st.procs[n]? = some x ∧ Shown x.member := by
  simp only [Right.shown, T.st, reseed_get, Set.mem_ofPred_eq, Option.mem_def, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, ⟨x, h, rfl⟩, s⟩ => ⟨x, h, s⟩, fun ⟨x, h, s⟩ => ⟨_, ⟨x, h, rfl⟩, s⟩⟩
theorem Link.full (T : Link ids links k L R) {n : ℕ} {x} (h : L.st.procs[n]? = some x) (w : ¬ Waits x.member) : (R.full k).procs[n]? = some x := by
  rw [Right.full, T.st, reseed_reseed, reseed_get, h, Option.map_some, T.seeds n x h w]
theorem cell_len {x : Drawn.Proc p} (h : x.member.batch.sid.length = 64) (l) : (cellOf x l).length = 104 := by
  simp only [cellOf, List.length_append, List.length_ofFn, word_len, h]
theorem cell_take {x : Drawn.Proc p} (h : x.member.batch.sid.length = 64) (l) :
    (cellOf x l).take 100 = List.ofFn x.wallet.seed ++ x.member.batch.sid ++ word x.party ∧ (cellOf x l).drop 100 = word (l.val + 1) := by
  have : (List.ofFn x.wallet.seed ++ (x.member.batch.sid ++ word x.party)).length = 100 := by simp only [List.length_append, List.length_ofFn, word_len, h]
  exact ⟨by rw [cellOf, List.take_left' this, List.append_assoc], List.drop_left' this⟩
/-- A logged read in the cell of a process that had not disclosed. -/
theorem Link.peek (T : Link ids links k L R) {R' : Right p} (e1 : R'.st = R.st) (e2 : R'.dealt = R.dealt) {l y sh} {n : ℕ} {x} (hl : (l, y.2.1, sh) ∈ R'.log)
    (ht : tagOf l = some y.1) (h : L.st.procs[n]? = some x) (w : ¬ Waits x.member) (c : InCell x y) (hn : n ∉ sh) : Peek k R' := by
  obtain ⟨c1, -, j, c3⟩ := c
  refine ⟨_, hl, by rcases c1 with e | e <;> rw [e] at ht <;> cases l <;> simp_all [tagOf], n, hn, { x with wallet.seed := 0 },
    by rw [e1, T.st, Option.mem_def, reseed_get, h]; rfl, w, ?_⟩
  rw [e2, T.seeds n x h w]; exact c3 ▸ (cell_take ((T.sound.procs n x h).1.dealt (not_waits.1 w)).2.2 j).1
theorem word_number {b : Bytes} (h : b.length = 4) : word (number b) = b := by
  match b, h with
  | [a, b, c, d], _ =>
    have := a.2; have := b.2; have := c.2; have := d.2
    simp only [word, number, List.foldr, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, byte,
      List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat]
    omega
theorem opened_some {s : Drawn.State p} {l b v} (h : Drawn.opened s l b = some v) : ∃ (n : ℕ) (x : Drawn.Proc p) (j : Fin p.N), s.procs[n]? = some x ∧
    Shown x.member ∧ b = cellOf x j ∧ v = if l = .dealtKey then x.wallet.keys j else x.wallet.coins j := by
  obtain ⟨h, c⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  split at h <;> [skip; cases h]
  split at h <;> [skip; cases h]
  rename_i r hr c'; obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨n, x, j, hx, ⟨r, hr, c'.1⟩, ?_, rfl⟩
  simp only [decide_eq_true_eq] at c
  have : number (b.drop (32 + 64 + 4)) = j.val + 1 := by unfold party at hj; split at hj <;> cases hj; dsimp only; omega
  rw [cellOf, ← List.append_assoc, ← c'.2, ← this, word_number (by simp [c.2]), List.take_append_drop]
theorem opened_none (hN : p.N ≤ 128) {s : Drawn.State p} {l j} {n : ℕ} {x} (hl : l = .dealtKey ∨ l = .spareCoins) (hx : s.procs[n]? = some x) (sh : Shown x.member)
    (ln : x.member.batch.sid.length = 64) : Drawn.opened s l (cellOf x j) ≠ none := fun h => by
  rw [Drawn.opened, Option.filter_eq_none_iff] at h
  obtain ⟨r, hr, hv⟩ := sh
  generalize hf : List.findSome? _ s.procs = o at h
  cases o with
  | some v => exact h v rfl (by simp [hl, cell_len ln])
  | none =>
    have := List.findSome?_eq_none_iff.1 hf x (List.mem_of_getElem? hx)
    simp only [hr, hv, show 32 + 64 + 4 = 100 from rfl, (cell_take ln j).1, (cell_take ln j).2, and_self, if_true,
      number_word (show j.val + 1 < 2 ^ 32 by omega), party_val] at this
    cases this
/-- The value at one place, on both sides. -/
theorem Link.value (T : Link ids links k L R) {l b t} (ht : tagOf l = some t) (u : Bool) (s : Pt → Seed32)
    (nb : ¬ Bad ids links k { R with τ := touch R.τ (fill R.τ s) (l, b), log := (l, b, R.shown) :: R.log }) :
    (∃ (n : ℕ) (x : Drawn.Proc p), L.st.procs[n]? = some x ∧ Shown x.member ∧ InCell x (t, b, u)) ∨
      fill L.τ s (t, b, u) = fill R.τ s (t, b, u) ∧ ∀ n ∈ R.shown, ∀ x, L.st.procs[n]? = some x → ¬ InCell x (t, b, u) := by
  by_cases c : ∃ (n : ℕ) (x : Drawn.Proc p), L.st.procs[n]? = some x ∧ ¬ Waits x.member ∧ InCell x (t, b, u)
  · obtain ⟨n, x, h, w, c⟩ := c
    by_cases sh : n ∈ R.shown
    · obtain ⟨x', h', sh⟩ := T.shown.1 sh; cases h.symm.trans h'; exact .inl ⟨n, x, h, sh, c⟩
    · exact absurd (.inr (.inr (T.peek (y := (t, b, u)) rfl rfl (.head _) ht h w c sh))) nb
  refine .inr ⟨?_, fun n hn x h i => ?_⟩
  · unfold fill
    cases e : R.τ (t, b, u) with
    | some v => obtain ⟨_, _, -, -, -, h | h⟩ := T.seen _ v e; exact absurd h c; rw [h.1]
    | none =>
      cases e' : L.τ (t, b, u) with
      | none => rfl
      | some v =>
        rcases mark_hit (T.marks _ e (by simp [e'])) ht with h | ⟨h1, h2, n, x, h3, h4, h5⟩
        · exact absurd (.inr (.inl ⟨_, .head _, h⟩)) nb
        · exact absurd ⟨n, x, h3, h4, h1, h2, h5⟩ c
  · obtain ⟨x', h', sh⟩ := T.shown.1 hn; cases h.symm.trans h'; exact c ⟨n, x, h, shown_dealt sh, i⟩
theorem inset_glue (a b c : Seed32) : inset (glue a b) c = glue c b := funext fun i => by unfold inset glue; split <;> rfl
theorem clash_reseed {f} {s : Drawn.State p} : (reseed f s).Clash ↔ s.Clash := by
  simp only [Drawn.State.Clash, Option.mem_def, reseed_get, Option.map_eq_some_iff]
  exact ⟨fun ⟨n, m, c, _, ⟨x, h, rfl⟩, _, ⟨y, h', rfl⟩, r⟩ => ⟨n, m, c, x, h, y, h', r⟩, fun ⟨n, m, c, x, h, y, h', r⟩ => ⟨n, m, c, _, ⟨x, h, rfl⟩, _, ⟨y, h', rfl⟩, r⟩⟩
theorem Link.keyed (T : Link ids links k L R) (hN : p.N ≤ 128) {l b t} (hl : l = .dealtKey ∧ t = .key ∨ l = .spareCoins ∧ t = .coin)
    (s : Pt → Seed32) (nb : ¬ Bad ids links k { R with τ := touch R.τ (fill R.τ s) (l, b), log := (l, b, R.shown) :: R.log }) :
    whole (fill L.τ s) t b = (Drawn.opened (R.full k) l b.1).elim (whole (fill R.τ s) t b) (inset (whole (fill R.τ s) t b)) := by
  have ht : tagOf l = some t := by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hi := ((T.value ht true s nb).resolve_left fun ⟨_, _, _, _, c⟩ => by cases c.2.1).1
  have sid {n : ℕ} {x} (h : L.st.procs[n]? = some x) (w : Shown x.member) := ((T.sound.procs n x h).1.dealt (not_waits.1 (shown_dealt w))).2.2
  cases e : Drawn.opened (R.full k) l b.1 with
  | none =>
    rcases T.value ht false s nb with ⟨n, x, h, sh, -, -, j, c⟩ | h
    · exact absurd (c ▸ e) (opened_none hN (hl.imp And.left And.left) (T.full h (shown_dealt sh)) sh (sid h sh))
    · simp only [whole, hi, h.1, Option.elim]
  | some v =>
    obtain ⟨n, x', j, h, sh, c, rfl⟩ := opened_some e
    rw [Right.full, T.st, reseed_reseed, reseed_get] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [T.seeds n x hx (shown_dealt sh)] at c
    have := T.cells n x hx (shown_dealt sh) j
    rw [show inp (cellOf x j) = b from Subtype.ext ((inp_val (by rw [cell_len (sid hx sh)]; norm_num)).trans c.symm)] at this
    simp only [whole, hi, Option.elim, inset_glue]
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fill, this.1, this.2]
theorem Link.read (T : Link ids links k L R) (hN : p.N ≤ 128) (x : Label × Input) (s : Pt → Seed32)
    (nb : ¬ Bad ids links k { R with τ := touch R.τ (fill R.τ s) x, log := (x.1, x.2, R.shown) :: R.log }) :
    merge g (fill L.τ s) x = reply (merge g (fill R.τ s)) (R.full k) x ∧ Link ids links k { L with τ := touch L.τ (fill L.τ s) x }
      { R with τ := touch R.τ (fill R.τ s) x, log := (x.1, x.2, R.shown) :: R.log } := by
  obtain ⟨l, b⟩ := x
  have plain {t} (ht : tagOf l = some t) (c : t ≠ .key ∧ t ≠ .coin) : whole (fill L.τ s) t b = whole (fill R.τ s) t b := by
    have f u := ((T.value ht u s nb).resolve_left fun ⟨_, _, _, _, h⟩ => h.1.elim c.1 c.2).1
    simp only [whole, f]
  refine ⟨?_, ?_⟩
  · cases l <;> first | rfl | exact plain rfl (by simp) | exact T.keyed hN (by simp) s nb
  cases ht : tagOf l with
  | none =>
    simp only [touch, ht, Option.elim]
    exact { T with seen := fun y c h => let ⟨l, sh, h1, h2⟩ := T.seen y c h; ⟨l, sh, .tail _ h1, h2⟩ }
  | some t =>
    simp only [touch, ht, Option.elim]
    have old {y v} (h : L.τ y = some v) : keep L.τ (fill L.τ s) {(t, b, false), (t, b, true)} y = some v := by unfold keep fill; split <;> simp [h]
    refine { T with marks := fun y h h' => ?_, seen := fun y c h => ?_, cells := fun n x h w j => (T.cells n x h w j).imp old old }
    · simp only [keep] at h h'; split at h; cases h; rw [if_neg ‹_›] at h'; exact T.marks y h h'
    · simp only [keep] at h ⊢; split at h <;> rename_i hy
      · obtain ⟨u, rfl⟩ : ∃ u, y = (t, b, u) := by rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩
        refine ⟨l, _, .head _, ht, subset_rfl, (T.value ht u s nb).imp (fun ⟨n, x, h, w, c⟩ => ⟨n, x, h, shown_dealt w, c⟩) fun v => ⟨?_, v.2⟩⟩
        rw [if_pos hy, v.1]; exact h
      · obtain ⟨l, sh, h1, h2, h3, h4⟩ := T.seen y c h; exact ⟨l, sh, .tail _ h1, h2, h3, by rw [if_neg hy]; exact h4⟩
end Gyre.Party.Seeds
