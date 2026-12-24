import MoulinTables.Proof.Two.Wire.Ends.Relay.Runs
import MoulinTables.Proof.Two.Use.Run

/-! # What is known of each complete list -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (key : Key)

/-- The verdict and the answer of an attempt under a challenge. -/
def Pass (V : Vault p) (a : Name) (c : Chal) : Prop := (V.attempts a).Passes (arc p.row p.digit ((V.attempts a).value c))
def told (V : Vault p) (a : Name) (c : Chal) : Fm p.seeds × Option (Vec 5 Fq) :=
  ((V.attempts a).value c, if Pass V a c then some ((V.attempts a).mask + modq (scale c key.2.1)) else none)
/-- The record `r` of a complete list, where `t` positions were asked for if none passed. -/
structure Rec (B : Book p) (V : Vault p) (τ : Name → Toss) (r : Record p) (t : ℕ) : Prop where
  made : ∀ y, Names r.list y → y ∈ B.made
  toss : r.toss = V.coins r.list.coin ∧ τ r.list.coin = r.toss
  ready : ∀ i c, r.ready[i]? = some c → PickAt g key V r.list r.toss i (some c)
  asked : ∀ k < r.asked, ∀ x c, r.list.positions[k]? = some x → r.ready[k]? = some c → (Pass V x.attempt c ↔ r.passed ∧ k + 1 = r.asked)
  under : r.asked ≤ t ∧ t ≤ r.ready.length ∧ r.ready.length ≤ r.list.positions.length ∧ (¬ r.passed → r.asked = t) ∧ (r.passed → 0 < r.asked)
/-- All records. -/
def Known (B : Book p) (V : Vault p) (τ : Name → Toss) (e : Name → ℕ → ℕ) : Prop :=
  ∀ n r, B.records n = some r → Rec g key B V τ r (e n r.ready.length)
/-- At rest all ready positions were asked for. While the positions of the list `n` from `s` on are walked, those below `k` were. -/
def rest : Name → ℕ → ℕ := fun _ L => L
def upto (n : Name) (s k : ℕ) : Name → ℕ → ℕ := fun m L => if m = n then min (max k s) L else L
/-- No position before `i` passes on the true coin. -/
def LiveAt (V : Vault p) (l : Listing p) (i : ℕ) : Prop :=
  ∀ k < i, ∃ x c, l.positions[k]? = some x ∧ PickAt g key V l (V.coins l.coin) k (some c) ∧ ¬ Pass V x.attempt c
/-- The vault keeps the values of the items that were made, and its shifts. -/
structure Keeps' (B : Book p) (V V' : Vault p) : Prop where
  coins : ∀ n, .coin n ∈ B.made → V'.coins n = V.coins n
  attempts : ∀ a, .attempt a ∈ B.made → V'.attempts a = V.attempts a
  shifts : ∀ z y, V.shifts z = some y → V'.shifts z = some y
/-- Both invariants of the book on ideal steps. -/
def Ideal (B : Book p) : Prop := B.Sound C C' ∧ Views C B
/-- The records keep their lists. -/
def Stay (B B' : Book p) : Prop := ∀ n r, B.records n = some r → ∃ r', B'.records n = some r' ∧ r'.list = r.list

variable {g C C' key} {B B' : Book p} {V V' : Vault p} {τ τ' : Name → Toss} {r : Record p} {t : ℕ}
theorem Keeps'.grown (h : Grown V V') : Keeps' B V V' := ⟨fun _ _ => by rw [h.1], fun _ _ => by rw [h.1], h.2⟩
theorem named_at {l : Listing p} {i : ℕ} {x : Position} (h : l.positions[i]? = some x) : Names l (.attempt x.attempt) :=
  .inr ⟨x, List.mem_of_getElem? h, rfl⟩
theorem pickAt_keeps (k : Keeps' B V V') {l κ i c} (h : PickAt g key V l κ i c) : PickAt g key V' l κ i c :=
  fun x hx => (h x hx).imp fun _ u => ⟨k.shifts _ _ u.1, u.2⟩
theorem pickAt_unique {l : Listing p} {κ i c c' x} (hx : l.positions[i]? = some x) (h : PickAt g key V l κ i c) (h' : PickAt g key V l κ i c') : c = c' := by
  obtain ⟨y, a, b⟩ := h x hx; obtain ⟨y', a', b'⟩ := h' x hx
  rw [← b, ← b', Option.some.inj (a.symm.trans a')]
theorem Rec.frame (h : Rec g key B V τ r t) (made : B.made ⊆ B'.made) (k : Keeps' B V V') (toss : τ' r.list.coin = τ r.list.coin) :
    Rec g key B' V' τ' r t :=
  ⟨fun y e => made (h.made y e), ⟨by rw [k.coins _ (h.made _ (.inl rfl))]; exact h.toss.1, toss.trans h.toss.2⟩,
    fun i c a => pickAt_keeps k (h.ready i c a), fun i hi x c a b => by
      rw [Pass, k.attempts _ (h.made _ (named_at a))]; exact h.asked i hi x c a b, h.under⟩
theorem Known.quiet {e} (h : Known g key B V τ e) (rc : B'.records = B.records) (made : B.made ⊆ B'.made) (k : Keeps' B V V') : Known g key B' V' τ e :=
  fun m r a => (h m r (rc ▸ a)).frame made k rfl
theorem LiveAt.keeps {l : Listing p} {i} (h : LiveAt g key V l i) (made : ∀ y, Names l y → y ∈ B.made) (k : Keeps' B V V') : LiveAt g key V' l i :=
  fun n hn => let ⟨x, c, a, b, d⟩ := h n hn
    ⟨x, c, a, by rw [k.coins _ (made _ (.inl rfl))]; exact pickAt_keeps k b, by rwa [Pass, k.attempts _ (made _ (named_at a))]⟩
/-- A live position is not dead. -/
theorem Rec.undead (h : Rec g key B V τ r t) {i} (l : LiveAt g key V r.list i) : ¬ r.Dead i := fun ⟨a, b⟩ => by
  obtain ⟨u₁, u₂, -, -, u₃⟩ := h.under
  have := u₃ a
  obtain ⟨x, c, d, e, f⟩ := l (r.asked - 1) (by omega)
  have y := List.getElem?_eq_getElem (show r.asked - 1 < r.ready.length by omega)
  rw [Option.some.inj (pickAt_unique d e (h.toss.1 ▸ h.ready _ _ y))] at f
  exact f ((h.asked _ (by omega) x _ d y).2 ⟨a, by omega⟩)
theorem Rec.live (h : Rec g key B V τ r t) (a : ¬ r.passed) : LiveAt g key V r.list r.asked := fun k hk => by
  obtain ⟨u₁, u₂, u₃, -⟩ := h.under
  have x := List.getElem?_eq_getElem (show k < r.list.positions.length by omega)
  have y := List.getElem?_eq_getElem (show k < r.ready.length by omega)
  exact ⟨_, _, x, h.toss.1 ▸ h.ready _ _ y, fun e => a ((h.asked k hk _ _ x y).1 e).1⟩
/-- An attempt is live in one complete list alone. -/
theorem live_once {e} (h : B.Sound C C') (k : Known g key B V τ e) {n n' r' a i i'} (hr : B.records n = some r) (hr' : B.records n' = some r')
    (x : At r.list a i) (x' : At r'.list a i') (l : LiveAt g key V r.list i) (l' : LiveAt g key V r'.list i') : r.list = r'.list := by
  by_cases u : n = n'
  · subst u; rw [Option.some.inj (hr.symm.trans hr')]
  · exact ((h.dead n n' r r' a i i' hr hr' u x x').elim ((k n r hr).undead l) ((k n' r' hr').undead l')).elim

/-! ## The values of a job -/
theorem attemptAt_at {v : View p} {i : ℕ} {x : Position} (h : v.list.positions[i]? = some x) : attemptAt v i = x.attempt := by
  simp [attemptAt, List.getD_eq_getElem?_getD, h]
theorem cell_arc (t : Attempt p.row p.seeds) (v : Fm p.seeds) :
    t.Passes (cellAt R (∑ n, stride R n (residues v n))).val ↔ t.Passes (arc p.row p.digit v) := by
  have := R.digit
  have d : (∑ n, stride R n (residues v n)).val = digit p.digit v := by
    simp only [stride, residues, digit]; rw [← Nat.cast_sum]; exact ZMod.val_natCast ..
  have G : (0 : ℤ) < p.row.cells := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have : ((cellAt R (∑ n, stride R n (residues v n))).val : ℤ) = arc p.row p.digit v % p.row.cells := by
    simp only [cellAt, Fin.val_ofNat, d, arc]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ G.ne'), Int.emod_emod]
  have e (a j : ℤ) : (a - j % p.row.cells - p.row.k₀ - 1) % p.row.cells = (a - j - p.row.k₀ - 1) % p.row.cells := by
    rw [Int.emod_def j, show a - (j - p.row.cells * (j / p.row.cells)) - p.row.k₀ - 1 = a - j - p.row.k₀ - 1 + p.row.cells * (j / p.row.cells) by ring,
      Int.add_mul_emod_self_left]
  simp only [Attempt.Passes, this, e]
variable {W : Desk R} {v : View p} {cs : List Chal} {i : ℕ} {x : Position}
theorem job_number (h : v.list.positions[i]? = some x) : (listJob key W V v.list cs).number v i = (V.attempts x.attempt).value (cs.getD i 0) := by
  simp only [Job.number, listJob, only, attemptAt_at h, if_pos (named_at h), values, Attempt.value, Cover.part, Piece.share, weigh]
  push_cast
  simp only [mul_add, mul_sum, sum_add_distrib, sum_comm (s := (univ : Finset (Fin p.seeds)))]
  ring
theorem job_passes (h : v.list.positions[i]? = some x) : (listJob key W V v.list cs).Passes v i ↔ Pass V x.attempt (cs.getD i 0) := by
  rw [Job.Passes, job_number h, Pass, ← cell_arc (R := R)]
  generalize cs.getD i 0 = c
  simp only [listJob, only, attemptAt_at h, if_pos (named_at h), values]
  split_ifs with e <;> simp [e]
theorem job_told (h : v.list.positions[i]? = some x) :
    ((listJob key W V v.list cs).number v i, (listJob key W V v.list cs).answer v i) = told key V x.attempt (cs.getD i 0) := by
  rw [told, job_number h, Job.answer, modq_scale]
  refine Prod.ext rfl (if_congr (job_passes h) ?_ rfl)
  simp only [listJob, only, attemptAt_at h, if_pos (named_at h), values]
theorem job_agree (h : v.steps.sum ≤ v.list.positions.length) : Agree v (listJob key W V v.list cs).setting (W.setting cs) :=
  ⟨rfl, rfl, if_pos (.inl rfl), fun i hi => if_pos (attemptAt_at (List.getElem?_eq_getElem hi) ▸ named_at (List.getElem?_eq_getElem hi)), h⟩
theorem picked_at (pk : Picked g key V v cs) (hi : i < v.steps.sum) :
    ∃ x, v.list.positions[i]? = some x ∧ PickAt g key V v.list v.toss i (some (cs.getD i 0)) := by
  have lt : i < cs.length := pk.1 ▸ hi
  obtain ⟨x, a, y, b, c⟩ := pk.2 i lt
  exact ⟨x, a, fun x' e => ⟨y, b, by rw [← Option.some.inj (a.symm.trans e), c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl⟩⟩
theorem job_live (pk : Picked g key V v cs) (hi : i ≤ v.steps.sum) :
    (listJob key W V v.list cs).Live v i ↔ v.toss = V.coins v.list.coin ∧ LiveAt g key V v.list i := by
  refine and_congr_right fun (t : v.toss = V.coins v.list.coin) => forall₂_congr fun k hk => ?_
  obtain ⟨x, a, b⟩ := picked_at pk (hk.trans_le hi)
  rw [job_passes a]
  refine ⟨fun e => ⟨x, _, a, t ▸ b, e⟩, fun ⟨x', c, a', b', e⟩ => ?_⟩
  rwa [Option.some.inj (pickAt_unique a b (t ▸ b')), Option.some.inj (a.symm.trans a')]

/-! ## The outcomes of a call -/
theorem fit_pick {l : Listing p} {κ i c} (hi : i < l.positions.length) (h : PickAt g key V l κ i (some c)) : Fit c :=
  let ⟨_, _, e⟩ := h _ (List.getElem?_eq_getElem hi); fit_first (fun _ => ⟨_, rfl⟩) e
variable {Q : ℕ}
theorem goes_ideal (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (h : Ideal C C' B) {ans x y} (e : Goes g key ans C C' Q B V x y B' V') : Ideal C C' B' := by
  obtain ⟨s, w⟩ := h
  have one {j y m} (B' : Book p) (hm : B'.mark = (B.setMarks j (update (B.mark j) y (some m))).mark) (hl : B'.lists = B.lists)
      (hc : B'.called = B.called) (hr : B'.records = B.records) (hd : B'.made = B.made) (hy : y ∈ B.made) : Views C B' :=
    w.change _ hc (fun _ _ _ e => hl ▸ e) (fun l z e => by
      rw [hm, setMarks_mark] at e; rw [hd]
      split_ifs at e with u
      · by_cases z' : z = y
        · exact z' ▸ hy
        · rw [update_of_ne z'] at e; exact w.made _ _ e
      · exact w.made _ _ e) fun _ => by rw [hr]
  cases e with
  | refused | known | plus => exact ⟨s, w⟩
  | key => exact ⟨s.same _ rfl rfl rfl rfl rfl le_rfl, w.change _ rfl (fun _ _ _ => id) w.made fun _ => rfl⟩
  | attempt | coin => exact ⟨s.same _ rfl rfl rfl rfl rfl le_rfl, w.change _ rfl (fun _ _ _ => id) (fun j y e => .inr (w.made j y e)) fun _ => rfl⟩
  | commit => exact ⟨s.same _ rfl rfl rfl rfl rfl (Set.subset_insert ..), w.change _ rfl (fun _ _ _ => id) w.made fun _ => rfl⟩
  | @hold j y _ a b c =>
    refine ⟨s.mark _ rfl rfl rfl rfl rfl rfl (mem_sdiff.1 a).2 (by simp [c]) (by simp [c]) ?_ ?_, one _ rfl rfl rfl rfl rfl b⟩
    · cases y <;> simp
    · rintro a rfl; simp
  | @take j a _ b c => exact ⟨s.mark (j := j) (y := .attempt a) (m := .free) _ rfl rfl rfl rfl rfl rfl (s.honest j _ (b ▸ Option.some_ne_none _))
      (by simp [b]) (by simp [b]) (by simp) fun _ z _ => Item.attempt.inj z ▸ c, one _ rfl rfl rfl rfl rfl (w.made j _ (b ▸ Option.some_ne_none _))⟩
  | list t a => exact ⟨s.join t.1 t.2.2.2.1 fun x z => (t.2.2.2.2 x z).1,
      w.listed s t.2.1 t.2.2.2.1 (fun x z => (t.2.2.2.2 x z).1) rfl rfl rfl rfl (.inl ⟨a, rfl⟩)⟩
  | complete t a =>
    have no := s.no_record ok hC hf t.1 t.2.1 t.2.2.2.1 a
    exact ⟨((s.join t.1 t.2.2.2.1 fun x z => (t.2.2.2.2 x z).1).complete ok hC hf t.1 no a _).same _ rfl rfl rfl rfl rfl le_rfl,
      w.listed s t.2.1 t.2.2.2.1 (fun x z => (t.2.2.2.2 x z).1) rfl rfl rfl rfl (.inr ⟨a, no, _, rfl⟩)⟩
  | shut | close | spendIn => exact ⟨s.close .., w.leave ..⟩
  | step ho _ _ _ _ a => exact ⟨s.step ho rfl (by simp [next]), w.step s ho _ _ rfl rfl rfl rfl (.inl ⟨a, rfl⟩)⟩
  | @ready j n toss more o _ r chals ho hd _ hc pk hr a b =>
    refine ⟨(s.step (o' := ⟨next o toss more, o.sent + more⟩) ho rfl (by simp [next])).note hr _ rfl rfl rfl rfl rfl rfl (fun c x => ?_)
      (fun x => ⟨x, rfl⟩) le_rfl fun _ => .inl, w.step s ho _ _ rfl rfl rfl rfl (.inr ⟨r, chals, hr, a, b, hc, rfl⟩)⟩
    rcases List.mem_append.1 x with x | x
    · exact (s.records n r hr).2.2.2 c x
    · obtain ⟨i, u⟩ := List.getElem?_of_mem x
      have := (List.getElem?_eq_some_iff.1 u).1; have := hd.1
      exact fit_pick (by omega) (pk i c u)
  | @ask n r x c z hr hx _ u =>
    refine ⟨s.note hr _ rfl rfl rfl rfl rfl rfl (s.records n r hr).2.2.2 (absurd · u) (fun a w => ?_) fun a w => ?_,
      w.change _ rfl (fun _ _ _ => id) w.made fun m => ?_⟩
    · show a ∈ ite _ _ _; split_ifs; exacts [.inr w, w]
    · change a ∈ ite _ _ _ at w; split_ifs at w with y
      exacts [w.elim (fun w => .inr ⟨y, _, rfl, x, hx, w.symm⟩) .inl, .inl w]
    · refine (congrArg _ (note_records ..)).trans ?_
      split_ifs with y
      · rw [y, hr]; rfl
      · rfl
  | reclaim ho _ a => exact ⟨s.reclaim ho a, w.leave ..⟩
  | spend a b => exact ⟨s.mark _ rfl rfl rfl rfl rfl rfl (s.honest _ _ a) (fun _ => rfl) b (by simp) (by simp), one _ rfl rfl rfl rfl rfl (w.made _ _ a)⟩
  | @restart j => exact ⟨s.restart j, w.change _ rfl (fun l n o e => by by_cases x : l = j <;> simp_all) (fun l y e => by
      replace e : (B.setMarks j _).mark l y ≠ none := e
      rw [setMarks_mark] at e; split_ifs at e with u
      exacts [w.made j y (by simpa using e), w.made l y e]) fun _ => rfl⟩
theorem goes_keeps {ans x y F} (e : Goes g key ans C F Q B V x y B' V') : B.made ⊆ B'.made ∧ Keeps' B V V' ∧ (B.key ≠ none → B'.key = B.key) ∧
    ((∀ a s, x ≠ .commit a s) → B'.committed = B.committed) ∧ ((∀ n, x ≠ .ask n) → B'.passed = B.passed) := by
  have s : Keeps' B V V := .grown (.refl V)
  cases e with
  | key a => exact ⟨fun _ e => e, s, fun e => (e a).elim, fun _ => rfl, fun _ => rfl⟩
  | attempt _ a => exact ⟨Set.subset_insert .., ⟨s.1, fun _ e => update_of_ne (by rintro rfl; exact a e) .., s.3⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | coin _ a => exact ⟨Set.subset_insert .., ⟨fun _ e => update_of_ne (by rintro rfl; exact a e) .., s.2, s.3⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | commit => exact ⟨fun _ e => e, s, fun _ => rfl, fun e => (e _ _ rfl).elim, fun _ => rfl⟩
  | ask => exact ⟨fun _ e => e, s, fun _ => rfl, fun _ => rfl, fun e => (e _ rfl).elim⟩
  | plus _ a => exact ⟨fun _ e => e, .grown a, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | shut _ _ a | step _ _ a | ready _ _ a => exact ⟨fun _ e => e, .grown a, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨fun _ e => e, s, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem Stay.note {n r r'} (hr : B.records n = some r) (e : B'.records = (B.note n r').records) (l : r'.list = r.list) : Stay B B' := fun m t a => by
  rw [e, note_records]; split_ifs with u
  · subst u; exact ⟨r', rfl, l.trans (congrArg _ (Option.some.inj (hr.symm.trans a)))⟩
  · exact ⟨t, a, rfl⟩
theorem Stay.same (e : B'.records = B.records) : Stay B B' := fun _ t a => ⟨t, e ▸ a, rfl⟩
theorem Stay.trans {B'' : Book p} (h : Stay B B') (h' : Stay B' B'') : Stay B B'' := fun n r a =>
  let ⟨r', b, c⟩ := h n r a; let ⟨r'', d, e⟩ := h' n r' b; ⟨r'', d, e.trans c⟩

/-- A list completes. -/
theorem Known.complete (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (h : Ideal C C' B) (k : Known g key B V τ rest) {j l} (t : Lists B j l)
    (ha : (B.listing j l).Agreed C { list := l }) (S) :
    let B' := { (B.listing j l).note l.coin { list := l, toss := V.coins l.coin } with signed := S }
    Known g key B' V (update τ l.coin (V.coins l.coin)) rest ∧ Stay B B' := by
  have no := h.1.no_record ok hC hf t.1 t.2.1 t.2.2.2.1 ha
  refine ⟨fun n r e => ?_, fun n r e => ⟨r, (note_records ..).trans ((if_neg fun z => by rw [z, no] at e; cases e).trans e), rfl⟩⟩
  replace e := (note_records ..).symm.trans e
  split_ifs at e with z
  · obtain rfl := Option.some.inj e
    refine ⟨fun y e => ?_, ⟨rfl, update_self ..⟩, by simp, by simp, by simp [rest]⟩
    rcases e with rfl | ⟨x, e, rfl⟩
    exacts [h.2.made j _ (by simp [t.2.2.2.1]), h.2.made j _ (by simp [(t.2.2.2.2 x e).1])]
  · exact (k n r e).frame (fun _ e => e) (.grown (.refl V)) (update_of_ne ((h.1.records n r e).1 ▸ z) ..)
/-- A step completes on the true coin. -/
theorem Known.ready (h : Ideal C C' B) (k : Known g key B V τ rest) {j n o toss more} {chals : List Chal} (ho : B.lists j n = some o)
    (hd : Steps o more) (gr : Grown V V') (hc : chals.length = more)
    (pk : ∀ i c, chals[i]? = some c → PickAt g key V' o.view.list (next o toss more).toss (o.sent + i) (some c)) (hr : B.records n = some r)
    (ha : (answered B j n o toss more).Agreed C (next o toss more)) (ht : (next o toss more).toss = r.toss) :
    Known g key ((answered B j n o toss more).note n { r with ready := r.ready ++ chals }) V' τ (upto n o.sent 0) := fun m r' e => by
  obtain ⟨rl, rm⟩ := h.2.aligned h.1 ho toss more hr ha ht
  replace e := (note_records ..).symm.trans e
  split_ifs at e with z
  swap
  · rw [upto, if_neg z]; exact (k m r' e).frame (fun _ e => e) (.grown gr) rfl
  obtain rfl := Option.some.inj e
  have b := (k n r hr).frame (B' := B) (fun _ e => e) (.grown gr) (τ' := τ) rfl
  obtain ⟨u₁, u₂, u₃, u₄, u₅⟩ := b.under
  simp only [rest] at u₁ u₄
  have up : upto n o.sent 0 m (r.ready ++ chals).length = r.ready.length := by simp [upto, z, rm]
  refine ⟨b.made, b.toss, fun i c e => ?_, fun i hi x c a e => b.asked i hi x c a ?_, ?_⟩
  · by_cases u : i < r.ready.length
    · exact b.ready i c ((List.getElem?_append_left u).symm.trans e)
    · have := pk _ c ((List.getElem?_append_right (not_lt.1 u)).symm.trans e)
      rwa [ht, ← rm, show r.ready.length + (i - r.ready.length) = i by omega, ← rl] at this
  · exact (List.getElem?_append_left (lt_of_lt_of_le hi u₁)).symm.trans e
  · rw [up]; have := hd.1
    exact ⟨u₁, by simp, by simp only [List.length_append, rl]; omega, u₄, u₅⟩
/-- The record after an answer. -/
theorem Known.ask (h : B.Sound C C') {n s c} (k : Known g key B V τ (upto n s i)) (hr : B.records n = some r) (hi : s ≤ i ∧ i < r.ready.length)
    (np : ¬ r.passed) (hx : r.list.positions[i]? = some x) (hy : r.ready[i]? = some c) (P) : r.asked = i ∧
    Known g key { B.note n { r with asked := r.asked + 1, passed := (told key V x.attempt c).2.isSome } with passed := P } V τ (upto n s (i + 1)) := by
  have b := k n r hr
  have up : upto n s i n r.ready.length = i := by simp only [upto, if_true]; omega
  rw [up] at b
  have ra := b.under.2.2.2.1 np
  refine ⟨ra, fun m r' e => ?_⟩
  replace e := (note_records ..).symm.trans e
  split_ifs at e with u
  swap
  · have := k m r' e
    rw [upto, if_neg u] at this ⊢
    exact this.frame (fun _ e => e) (.grown (.refl V)) rfl
  obtain rfl := Option.some.inj e
  have up : upto n s (i + 1) m r.ready.length = i + 1 := by simp only [upto, if_pos u]; omega
  refine ⟨b.made, b.toss, b.ready, fun k hk x' c' a e => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [b.asked k hk x' c' a e]; simp only [np, false_and, false_iff]; omega
    · rw [ra] at a e
      obtain rfl := Option.some.inj (a.symm.trans hx); obtain rfl := Option.some.inj (e.symm.trans hy)
      simp only [told, and_true]; split_ifs with w <;> simp [w]
  · rw [up]; exact ⟨by simp [ra], hi.2, b.under.2.2.1, fun _ => by simp [ra], fun _ => by simp⟩
/-- A bound that differs only where a position has passed. -/
theorem Known.shift {e e'} (k : Known g key B V τ e) (he : ∀ n r, B.records n = some r →
    e n r.ready.length ≤ e' n r.ready.length ∧ e' n r.ready.length ≤ r.ready.length ∧ (¬ r.passed → e' n r.ready.length = e n r.ready.length)) :
    Known g key B V τ e' := fun n r a => let b := k n r a
  { b with under := ⟨b.under.1.trans (he n r a).1, (he n r a).2.1, b.under.2.2.1, fun u => ((he n r a).2.2 u).symm ▸ b.under.2.2.2.1 u, b.under.2.2.2.2⟩ }

end MoulinTables.Two.Wire.Ends.Relay
