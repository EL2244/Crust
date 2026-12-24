import Graupel.Adaptive.Whole.Proof.MemoryGood
import Graupel.Adaptive.Whole.Statement.Imitate
import Graupel.Proof.CommitTop
/-! # The state of the commitments under late openers, against the rules' memory -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator}

abbrev Seals' := Commit.State (seals caps engine)
abbrev Stream := Digest × Rounded
section
variable (gs : Stem × Digest → Stream) (s : Seals')
/-- The value of behind, at the table gs of streams. -/
def back (st : Stem) (c : Digest) : Stream := if h : ∃ h y, s.stage h = .opened st (c, y) then h.choose_spec.choose else gs (st, c)
/-- No honest commitment c waits in the context st, and v lies behind it. -/
def Stays (st : Stem) (c : Digest) (v : Stream) : Prop := ¬ s.Waits st c ∧ back gs s st c = v
/-- The states after tests. -/
structure More (s s' : Seals') : Prop where
  (stage : s'.stage = s.stage) (drawn : s'.drawn = s.drawn) (clash : s'.clash = s.clash) (named : s.named ⊆ s'.named)
variable {gs s} {s' s'' : Seals'} {st st' : Stem} {c c' : Digest} {v x : Stream} {h : Handle}
theorem sealAt_off {h' : Handle} (q : h' ≠ h) : (s.sealAt h st c).stage h' = s.stage h' := by simp [Commit.State.sealAt, q]
theorem sealAt_on : (s.sealAt h st c).stage h = .sealed st c := by simp [Commit.State.sealAt]
theorem openAt_off {h' : Handle} {y n} (q : h' ≠ h) : (s.openAt h st y n).stage h' = s.stage h' := by simp [Commit.State.openAt, q]
theorem openAt_on {y n} : (s.openAt h st y n).stage h = .opened st y := by simp [Commit.State.openAt]
theorem More.refl (s : Seals') : More s s := ⟨rfl, rfl, rfl, List.Subset.refl _⟩
theorem More.trans (a : More s s') (b : More s' s'') : More s s'' :=
  ⟨b.1.trans a.1, b.2.trans a.2, b.3.trans a.3, List.Subset.trans a.4 b.4⟩
theorem More.back (a : More s s') : back gs s' = back gs s := by funext st c; simp only [Wide.back, a.stage]
theorem More.waits (a : More s s') : s'.Waits st c ↔ s.Waits st c := by simp only [Commit.State.Waits, a.stage]
theorem More.stays (a : More s s') : Stays gs s' st c v ↔ Stays gs s st c v := by rw [Stays, Stays, a.back, a.waits]
theorem More.apart (a : More s s') (b : Commit.Apart s) : Commit.Apart s' := by simpa only [Commit.Apart, a.stage, a.drawn] using b
theorem back_opened (a : Commit.Apart s) (e : s.stage h = .opened st (c, v)) : back gs s st c = v := by
  have ex : ∃ h y, s.stage h = .opened st (c, y) := ⟨h, v, e⟩
  have q := ex.choose_spec.choose_spec
  have : ex.choose = h := a.2 _ _ c (by rw [q]; rfl) (by rw [e]; rfl)
  rw [back, dif_pos ex]
  generalize ex.choose_spec.choose = y at q
  rw [this, e] at q; cases q; rfl
theorem stays_opened (a : Commit.Apart s) (e : s.stage h = .opened st (c, v)) : Stays gs s st c v :=
  ⟨fun ⟨h', e'⟩ => (by
    have : h' = h := a.2 _ _ c (by rw [e']; rfl) (by rw [e]; rfl)
    subst this; cases e.symm.trans e'), back_opened a e⟩
/-- A stage that changes away from st, c leaves what lies behind c. -/
theorem Stays.change (k : Stays gs s st c v) (a' : Commit.Apart s') (same : ∀ h', h' ≠ h → s'.stage h' = s.stage h')
    (old : ∀ y, s.stage h ≠ .opened st (c, y)) (new : s'.stage h ≠ .sealed st c ∧ ∀ y, s'.stage h ≠ .opened st (c, y))
    (a : Commit.Apart s) : Stays gs s' st c v := by
  refine ⟨fun ⟨h', e⟩ => ?_, ?_⟩
  · by_cases q : h' = h; exacts [new.1 (q ▸ e), k.1 ⟨h', same h' q ▸ e⟩]
  · by_cases ex : ∃ h y, s.stage h = .opened st (c, y)
    · obtain ⟨h', y, e⟩ := ex
      have q : h' ≠ h := fun q => old y (q ▸ e)
      rw [back_opened a' ((same h' q).trans e), ← k.2, back_opened a e]
    · rw [← k.2, back, back, dif_neg ex, dif_neg]
      rintro ⟨h', y, e⟩
      by_cases q : h' = h; exacts [new.2 y (q ▸ e), ex ⟨h', y, same h' q ▸ e⟩]
theorem fresh_of (n : ¬ (s.sealAt h st' c').clash) : ¬ s.clash ∧ (st', c') ∉ s.named ∧ c' ∉ s.drawn := by
  simpa [Commit.State.sealAt, not_or] using n
theorem Stays.sealAt (k : Stays gs s st c v) (a : Commit.Apart s) (e : s.stage h = .new) (n : ¬ (s.sealAt h st' c').clash)
    (safe : (st, c) ∈ s.named ∨ st ≠ st') : Stays gs (s.sealAt h st' c') st c v :=
  k.change (h := h) (a.sealAt _ _ (fresh_of n).2.2) (fun _ => sealAt_off) (fun _ q => nomatch e.symm.trans q)
    ⟨fun q => by
      simp only [Commit.State.sealAt, update_self, Commit.Stage.sealed.injEq] at q
      exact safe.elim (fun m => (fresh_of n).2.1 (q.1 ▸ q.2 ▸ m)) fun m => m q.1.symm, fun _ => by simp [Commit.State.sealAt]⟩ a
theorem Stays.openAt (k : Stays gs s st c v) (a : Commit.Apart s) (e : s.stage h = .sealed st' c') (n) :
    Stays gs (s.openAt h st' (c', x) n) st c v :=
  k.change (h := h) (a.openAt e x n) (fun _ => openAt_off) (fun _ q => nomatch e.symm.trans q)
    ⟨by simp [Commit.State.openAt], fun y q => by
      simp only [Commit.State.openAt, update_self, Commit.Stage.opened.injEq, Prod.mk.injEq] at q
      exact k.1 ⟨h, q.1 ▸ q.2.1 ▸ e⟩⟩ a
end

/-! ## Tests at a fixed table -/
section
variable (g : (z : Commit.Own (seals caps engine)) → z.Ans) (s : Seals')
/-- The streams of the table. -/
abbrev streamsOf (z : Stem × Digest) : Stream := g (.inr z)
/-- The result of a test. -/
def tested (st : Stem) (c : Digest) (o : Opener) : Option Stream × Seals' := eval g (s.test (Commit.factored _) true st c o)
theorem noDraw_read (st : Stem) (o : Opener) : NoDraw (s.read (Commit.factored _) st o) := by
  unfold Commit.State.read; cases s.place st o; exacts [trivial, fun _ _ => trivial]
theorem noDraw_test (st : Stem) (c o) : NoDraw (s.test (Commit.factored _) true st c o) := by
  unfold Commit.State.test; split_ifs; exacts [trivial, noDraw_map _ (noDraw_read ..)]
theorem tested_more (st c o) : More s (tested g s st c o).2 ∧ (st, c) ∈ (tested g s st c o).2.named := by
  unfold tested Commit.State.test; split_ifs
  · exact ⟨⟨rfl, rfl, rfl, List.subset_cons_self ..⟩, List.mem_cons_self⟩
  · rw [eval_map]; exact ⟨⟨rfl, rfl, rfl, List.subset_cons_self ..⟩, List.mem_cons_self⟩
variable {g s}
/-- A test that passes gives what lies behind the commitment. -/
theorem tested_some (a : Commit.Apart s) {st c o x} (e : (tested g s st c o).1 = some x) : Stays (streamsOf g) s st c x := by
  have k := (Commit.knows _ g s).1 st c o (tested g s st c o) (by rw [fixed_eval g (noDraw_test s st c o)]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  rcases k.2 x e with ⟨h, -, q⟩ | ⟨q, w, n⟩
  · exact stays_opened a q
  · exact ⟨w, by rw [back, dif_neg fun ⟨h, y, d⟩ => n h y d, q]⟩
variable (g)
/-- The results of the tests on a list. -/
def testedAll (stem : Party → Stem) (L : ByParty Digest) (o : ByParty Opener) : List Party → Seals' → ByParty Stream × Seals'
  | [], s => (fun _ => none, s)
  | k :: l, s => let r := tested g s (stem k) ((L k).getD 0) ((o k).getD 0); let t := testedAll stem L o l r.2; (update t.1 k r.1, t.2)
theorem testedAll_more (stem L o) : ∀ l s, More s (testedAll g stem L o l s).2 ∧
    ∀ k ∈ l, (stem k, (L k).getD 0) ∈ (testedAll g stem L o l s).2.named
  | [], s => ⟨.refl s, nofun⟩
  | k :: l, s => let a := tested_more g s (stem k) ((L k).getD 0) ((o k).getD 0); let b := testedAll_more stem L o l _
    ⟨a.1.trans b.1, List.forall_mem_cons.2 ⟨b.1.named a.2, b.2⟩⟩
variable {g}
theorem testedAll_some {stem L o k x} : ∀ {l s}, Commit.Apart s → (testedAll g stem L o l s).1 k = some x →
    Stays (streamsOf g) s (stem k) ((L k).getD 0) x
  | [], _, _, e => nomatch e
  | k' :: l, s, a, e => by
    have m := (tested_more g s (stem k') ((L k').getD 0) ((o k').getD 0)).1
    by_cases q : k = k'
    · subst q; exact tested_some a (by simpa [testedAll] using e)
    · exact m.stays.1 (testedAll_some (m.apart a) (by simpa [testedAll, q] using e))
end

/-! ## The invariant -/
variable (P : Setting E) (gs : Stem × Digest → Stream)
abbrev Coins := Task × ByParty Digest → Option (List Digest × Digest)
/-- No honest piece of the list waits, and the pieces are those behind its commitments. -/
def Complete (s : Seals') (y : Task × ByParty Digest) (pieces : List Digest) : Prop :=
  (∀ k ∈ y.1.signers, ¬ s.Waits (.coin (P.tid y.1) k) ((y.2 k).getD 0)) ∧
    pieces = y.1.signers.sort.map fun k => (back gs s (.coin (P.tid y.1) k) ((y.2 k).getD 0)).1
structure Sealing (m : Memory E) (s : Seals') (stream : Handle → Option Stream) (kept : Coins) : Prop where
  apart : Commit.Apart s
  new : ∀ h, ¬ m.Owns h → s.stage h = .new ∧ stream h = none
  coin : ∀ {j t y h}, m.slot j t = some y → handle none y.no = some h →
    if m.opened h then ∃ v, s.stage h = .opened (.coin (P.tid y.t) j) (y.c, v) else s.stage h = .sealed (.coin (P.tid y.t) j) y.c
  w : ∀ {j B a u}, m.at' j B a = some u → ((stream u.2.1).isSome ↔ j ∈ (m.settled B a).getD ∅) ∧
    if m.opened u.2.1 then ∃ v, s.stage u.2.1 = .opened (.w (B.rid P) a j) (u.2.2, v) ∧ ∀ x ∈ stream u.2.1, x = v
    else s.stage u.2.1 = .sealed (.w (B.rid P) a j) u.2.2 ∧ m.opener u.2.1 = none
  named : ∀ y ∈ m.listed, ∀ k ∈ y.1.signers, (Up.Stem.coin (P.tid y.1) k, (y.2 k).getD 0) ∈ s.named
  kept : ∀ {y r}, kept y = some r → y ∈ m.listed ∧ Complete P gs s y r.1
  plain : ∀ h : Handle, h.1 = none → stream h = none
variable {P gs} {m m' : Memory E} {s s' : Seals'} {f : Handle → Option Stream} {kept : Coins}
theorem sealing_start : Sealing P gs (.start : Memory E) (.start _) (fun _ => none) fun _ => none :=
  ⟨⟨nofun, nofun⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ _ => rfl⟩
theorem Complete.of {y p} (k : Complete P gs s y p) (h : ∀ k ∈ y.1.signers, ∀ v, Stays gs s (.coin (P.tid y.1) k) ((y.2 k).getD 0) v →
    Stays gs s' (.coin (P.tid y.1) k) ((y.2 k).getD 0) v) : Complete P gs s' y p :=
  ⟨fun j l => (h j l _ ⟨k.1 j l, rfl⟩).1, k.2.trans (List.map_congr_left fun j l => by
    rw [(h j ((mem_sort _).1 l) _ ⟨k.1 j ((mem_sort _).1 l), rfl⟩).2])⟩
theorem Sealing.more (k : Sealing P gs m s f kept) (a : More s s') : Sealing P gs m s' f kept :=
  ⟨a.apart k.apart, a.stage ▸ k.new, a.stage ▸ k.coin, a.stage ▸ k.w, fun y l j q => a.named (k.named y l j q),
    fun e => (k.kept e).imp_right fun c => c.of fun _ _ _ => a.stays.2, k.plain⟩
/-- A coin is kept. -/
theorem Sealing.keep (k : Sealing P gs m s f kept) {y r} (l : y ∈ m.listed) (c : Complete P gs s y r.1) :
    Sealing P gs m s f (update kept y (some r)) := by
  refine { k with kept := fun {y' r'} e => ?_ }
  by_cases q : y' = y
  · subst q; rw [update_self] at e; cases e; exact ⟨l, c⟩
  · rw [update_of_ne q] at e; exact k.kept e
/-- A step that makes and opens no commitment and fixes no w. -/
theorem Sealing.calm (k : Sealing P gs m s f kept) (w : Grows m m')
    (slot : ∀ j t y', m'.slot j t = some y' → ∃ y, m.slot j t = some y) (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener) (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed) :
    Sealing P gs m' s f kept := by
  refine ⟨k.apart, fun h n => k.new h fun o => n (w.owns o), fun e q => ?_, fun e => e1 ▸ e2 ▸ e3 ▸ k.w (at' _ _ _ _ e), e4 ▸ k.named,
    e4 ▸ k.kept, k.plain⟩
  obtain ⟨y, d⟩ := slot _ _ _ e
  obtain ⟨z, z0, z1, z2, z3, -⟩ := w.slot _ _ y d
  cases e.symm.trans z0
  rw [e1, z1, z3]; exact k.coin d (z2 ▸ q)
theorem kind_coin {r} {h : Handle} (q : handle none r = some h) (tid j) : (seals caps engine).kind (.coin tid j) = h.1 := (handle_eq q).1.symm
theorem kind_w {r} {a : Attempt} {h : Handle} (q : handle (some a.position) r = some h) (rid j) :
    (seals caps engine).kind (.w rid a j) = h.1 := (handle_eq q).1.symm
/-- The handle of a new batch is unused. -/
theorem Good.coin_new (G : Good P m) {h : Handle} (q : handle none m.next = some h) : ¬ m.Owns h := by
  rintro (⟨k, s', y, a, b⟩ | ⟨k, B, a, u, b, d⟩)
  · have := (G.slots.fit a).2.2.1; have := (handle_eq b).2; have := (handle_eq q).2; omega
  · exact at'_kind b q d
theorem kept_sealAt (k : Sealing P gs m s f kept) {h st c} (e : s.stage h = .new) (n : ¬ (s.sealAt h st c).clash) {y r}
    (d : kept y = some r) : Complete P gs (s.sealAt h st c) y r.1 :=
  (k.kept d).2.of fun j l _ u => u.sealAt k.apart e n (.inl (k.named y (k.kept d).1 j l))
theorem Sealing.lot (k : Sealing P gs m s f kept) (G : Good P m) {j t x c b l} {h : Handle} (q : handle none m.next = some h)
    (e : m.slot j t = none) (n : ¬ (s.sealAt h (.coin (P.tid x) j) c).clash) {nx} :
    Sealing P gs { m.setSlot j t ⟨x, m.next, c, none, none⟩ with next := nx, tasks := l, bad := b } (s.sealAt h (.coin (P.tid x) j) c) f kept := by
  have new := G.coin_new q
  have keep {k t' z} (h : m.slot k t' = some z) : (m.setSlot j t ⟨x, m.next, c, none, none⟩).slot k t' = some z := by
    rw [Memory.setSlot_slot, if_neg fun q => by simp [q.1, q.2, e] at h]; exact h
  have at' {k B a} : (m.setSlot j t ⟨x, m.next, c, none, none⟩).at' k B a = m.at' k B a := by
    simp only [Memory.at', Memory.setSlot_slot]
    refine Option.bind_congr fun s' d => ?_
    obtain ⟨⟨z, d, -⟩, -⟩ := G.slots.bound d
    rw [if_neg fun q => by simp [q.1, q.2, e] at d]; rfl
  have off {h'} (o : m.Owns h') : (s.sealAt h (.coin (P.tid x) j) c).stage h' = s.stage h' := sealAt_off fun d : h' = h => new (d ▸ o)
  refine ⟨k.apart.sealAt _ _ (fresh_of n).2.2, fun h' o => ?_, fun d q' => ?_, fun d => ?_, k.named,
    fun d => ⟨(k.kept d).1, kept_sealAt k (k.new h new).1 n d⟩, k.plain⟩
  · have ne : h' ≠ h := fun d => o (.inl ⟨j, t, _, (Memory.setSlot_slot ..).trans (if_pos ⟨rfl, rfl⟩), d ▸ q⟩)
    rw [sealAt_off ne]
    refine k.new h' fun u => o (u.imp (fun ⟨a, b, y, c, d⟩ => ⟨a, b, y, keep c, d⟩) fun ⟨a, b, y, u, c, d⟩ => ?_)
    exact ⟨a, b, y, u, at'.trans c, d⟩
  · rcases slot_cases d with ⟨rfl, rfl, rfl⟩ | ⟨-, u⟩
    · cases q.symm.trans q'
      exact (if_neg fun o => new (G.seals.owns _ (G.seals.opened _ o))).mpr sealAt_on
    · rw [off (.inl ⟨_, _, _, u, q'⟩)]; exact k.coin u q'
  · have d := at'.symm.trans d
    rw [off (.inr ⟨_, _, _, _, d, rfl⟩)]; exact k.w d
/-- The handle of an attempt on which the party has not committed is unused. -/
theorem Good.fix_new (G : Good P m) {j B a t y b} {h : Handle} (e1 : m.bound j B = some t) (e2 : m.slot j t = some y)
    (e3 : B.blocks[a.val / 7]? = some b) (e4 : handle (some (Attempt.position a)) (y.no + a / 7) = some h) (fr : m.Free j)
    (n : (m.tries j B a).fixed = none) : ¬ m.Owns h := by
  have st := Step.fix (P := P) 0 e1 e2 e3 e4 fr n
  have G' := G.step st; have w := G.grows st
  have new := Memory.at'_eq.2 ⟨t, y, (b, 0), h, w.bound _ _ _ e1, e2, by simp [Memory.put_tries], e4, rfl⟩
  rintro (⟨k, s', z, -, d⟩ | ⟨k, B', a', u, d, q⟩)
  · exact at'_kind new d rfl
  · obtain ⟨rfl, rfl, rfl⟩ := at'_inj G'.slots G'.chain (w.at' d) new q; simp [(at'_data d).2.2.2.2] at n
theorem Sealing.fix (k : Sealing P gs m s f kept) (G : Good P m) {j B a t y b c} {h : Handle} (e1 : m.bound j B = some t)
    (e2 : m.slot j t = some y) (e3 : B.blocks[a.val / 7]? = some b) (e4 : handle (some (Attempt.position a)) (y.no + a / 7) = some h)
    (fr : m.Free j) (n : (m.tries j B a).fixed = none) (cl : ¬ (s.sealAt h (.w (B.rid P) a j) c).clash) :
    Sealing P gs (m.put j B a { m.tries j B a with fixed := some (b, c) }) (s.sealAt h (.w (B.rid P) a j) c) f kept := by
  have new := G.fix_new e1 e2 e3 e4 fr n
  have w := G.grows (Step.fix c e1 e2 e3 e4 fr n)
  have at' := Memory.at'_eq.2 ⟨t, y, (b, c), h, w.bound _ _ _ e1, e2, by simp [Memory.put_tries], e4, rfl⟩
  have off {h'} (o : m.Owns h') : (s.sealAt h (.w (B.rid P) a j) c).stage h' = s.stage h' := sealAt_off fun d : h' = h => new (d ▸ o)
  refine ⟨k.apart.sealAt _ _ (fresh_of cl).2.2, fun h' o => ?_, fun d q' => ?_, fun {j' B' a' u} d => ?_, k.named,
    fun d => ⟨(k.kept d).1, kept_sealAt k (k.new h new).1 cl d⟩, k.plain⟩
  · have ne : h' ≠ h := fun d => o (.inr ⟨_, _, _, _, at', d.symm⟩)
    rw [sealAt_off ne]; exact k.new h' fun u => o (w.owns u)
  · rw [off (.inl ⟨_, _, _, d, q'⟩)]; exact k.coin d q'
  · by_cases q : j' = j ∧ B' = B ∧ a' = a
    · obtain ⟨rfl, rfl, rfl⟩ := q
      cases at'.symm.trans d
      have o : m.opener h = none := Option.not_isSome_iff_eq_none.1 fun o => new (G.seals.owns _ o)
      refine ⟨by
        simp only [(k.new h new).2, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro l
        cases z : m.settled B' a' with
        | none => exact absurd l (by show _ ∉ (m.settled B' a').getD ∅; simp [z])
        | some H =>
          have l : j' ∈ H := by have : j' ∈ (m.settled B' a').getD ∅ := l; rwa [z] at this
          obtain ⟨-, -, -, -, W, -, -, all⟩ := G.pads.settled z
          obtain ⟨v, d, -⟩ := Option.map_eq_some_iff.1 (all _ l)
          obtain ⟨-, -, -, ⟨u, d, -⟩, -⟩ := G.chain.asked d
          simp [(at'_data d).2.2.2.2] at n, ?_⟩
      exact (if_neg fun z => by simpa [o] using G.seals.opened h z).mpr ⟨sealAt_on, o⟩
    · obtain ⟨s', y', f', h', d1, d2, d3, d4⟩ := Memory.at'_eq.1 d
      rw [Memory.put_tries, if_neg q] at d3
      have d := (Memory.at'_eq (m := m)).2 ⟨s', y', f', h', d1, d2, d3, d4⟩
      rw [off (.inr ⟨_, _, _, _, d, rfl⟩)]; exact k.w d
/-- A handle is opened with the stream x, where the slots keep their tasks, numbers and commitments. -/
theorem Sealing.opens (k : Sealing P gs m s f kept) (w : Grows m m') {h : Handle} {st c x o}
    (e : s.stage h = .sealed st c) (own : m.Owns h) (slot : ∀ j t y', m'.slot j t = some y' → ∃ y, m.slot j t = some y)
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u) (e1 : m'.opened = update m.opened h true)
    (e2 : m'.opener = update m.opener h (some o)) (e3 : m'.settled = m.settled) (hx : ∀ y ∈ f h, y = x) (no : ¬ m.opened h)
    (named : ∀ y ∈ m'.listed, ∀ k ∈ y.1.signers, (Up.Stem.coin (P.tid y.1) k, (y.2 k).getD 0) ∈ s.named) :
    Sealing P gs m' (s.openAt h st (c, x) o) f kept := by
  have off {h'} (q : h' ≠ h) : (s.openAt h st (c, x) o).stage h' = s.stage h' := openAt_off q
  have on' : (s.openAt h st (c, x) o).stage h = .opened st (c, x) := openAt_on
  refine ⟨k.apart.openAt e x o, fun h' n => ?_, fun {j t y' h'} d q => ?_, fun {j B a u} d => ?_, named,
    fun d => ⟨w.listed (k.kept d).1, (k.kept d).2.of fun _ _ _ u => u.openAt k.apart e o⟩, k.plain⟩
  · rw [off fun d : h' = h => n (w.owns (d ▸ own))]; exact k.new h' fun u => n (w.owns u)
  · obtain ⟨y, d'⟩ := slot _ _ _ d
    obtain ⟨z, z0, z1, z2, z3, -⟩ := w.slot _ _ y d'
    cases d.symm.trans z0
    have := k.coin d' (z2 ▸ q)
    rw [e1, z1, z3]
    by_cases q : h' = h
    · subst q; rw [if_neg no, e] at this; cases this; rw [update_self, if_pos rfl]; exact ⟨x, on'⟩
    · rw [update_of_ne q, off q]; exact this
  · have := k.w (at' _ _ _ _ d)
    rw [e1, e2, e3]
    by_cases q : u.2.1 = h
    · subst q; rw [if_neg no, e] at this; cases this.2.1; rw [update_self, if_pos rfl]; exact ⟨this.1, x, on', hx⟩
    · rw [update_of_ne q, update_of_ne q, off q]; exact this
/-- The streams after w is fixed for the signers H, where v k is the stream of k. -/
def restream (m : Memory E) (B : Fixed E) (a : Attempt) (H : Finset Party) (v : Handle → Party → Stream) (f : Handle → Option Stream)
    (g : Handle) : Option Stream := if e : ∃ k ∈ H, (m.at' k B a).map (·.2.1) = some g then some (v g e.choose) else f g
theorem restream_at (G : Good P m) {B a H v j B' a' u} (d : m.at' j B' a' = some u) :
    restream m B a H v f u.2.1 = if B' = B ∧ a' = a ∧ j ∈ H then some (v u.2.1 j) else f u.2.1 := by
  have one {k} (e : (m.at' k B a).map (·.2.1) = some u.2.1) : j = k ∧ B' = B ∧ a' = a :=
    let ⟨_, e1, e2⟩ := Option.map_eq_some_iff.1 e; at'_inj G.slots G.chain d e1 e2.symm
  unfold restream
  split_ifs with e q q
  · rw [← (one e.choose_spec.2).1]
  · obtain ⟨k, l, e⟩ := e; obtain ⟨rfl, b⟩ := one e; exact absurd ⟨b.1, b.2, l⟩ q
  · obtain ⟨rfl, rfl, l⟩ := q; exact absurd ⟨j, l, by rw [d]; rfl⟩ e
  · rfl
theorem Sealing.settle (k : Sealing P gs m s f kept) (G : Good P m) {W : Content E} {a v} (n : m.settled W.toFixed a = none) {c b l} :
    Sealing P gs { m with
      settled := update m.settled W.toFixed (update (m.settled W.toFixed) a (some (W.t.signers \ m.book.marked)))
      count := c, book := b, mus := l } s (restream m W.toFixed a (W.t.signers \ m.book.marked) v f) kept := by
  refine ⟨k.apart, fun h o => ⟨(k.new h o).1, (dif_neg ?_).trans (k.new h o).2⟩, k.coin, fun {j B a' u} d => ?_, k.named, k.kept,
    fun h q => (dif_neg ?_).trans (k.plain h q)⟩
  on_goal 3 => rintro ⟨j, -, e⟩; obtain ⟨u, e1, e2⟩ := Option.map_eq_some_iff.1 e; exact at'_w e1 (e2 ▸ q)
  · rintro ⟨j, -, e⟩; obtain ⟨u, e1, e2⟩ := Option.map_eq_some_iff.1 e; exact o (.inr ⟨_, _, _, u, e1, e2⟩)
  · have d : m.at' j B a' = some u := d
    have := k.w d
    rw [restream_at G d]
    by_cases q : B = W.toFixed ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := q
      simp only [update_self, Option.getD_some, true_and, n, Option.getD_none, notMem_empty, iff_false] at this ⊢
      by_cases l : j ∈ W.t.signers \ m.book.marked
      · have no : ¬ m.opened u.2.1 := fun o => (G.seals.w d o).elim (by simp [n]) (mem_sdiff.1 l).2
        rw [if_pos l, if_neg no]; rw [if_neg no] at this; exact ⟨by simpa using l, this.2⟩
      · rw [if_neg l]; exact ⟨by simpa [l] using this.1, this.2⟩
    · have e : update m.settled W.toFixed (update (m.settled W.toFixed) a (some (W.t.signers \ m.book.marked))) B a' = m.settled B a' := by
        by_cases q' : B = W.toFixed
        · subst q'; simp [update_of_ne fun e => q ⟨rfl, e⟩]
        · simp [update_of_ne q']
      rw [if_neg fun c => q ⟨c.1, c.2.1⟩]; dsimp only; rw [e]; exact this
/-- A commitment that waits belongs to a handle of the memory that is not opened. -/
theorem Sealing.waits (k : Sealing P gs m s f kept) {st c} (w : s.Waits st c) :
    (∃ j t y h, m.slot j t = some y ∧ handle none y.no = some h ∧ ¬ m.opened h ∧ st = .coin (P.tid y.t) j ∧ c = y.c) ∨
    ∃ j B a u, m.at' j B a = some u ∧ ¬ m.opened u.2.1 ∧ st = .w (B.rid P) a j ∧ c = u.2.2 := by
  obtain ⟨h, e⟩ := w
  rcases by_contra fun n => nomatch (k.new h n).1.symm.trans e with ⟨j, t, y, a, b⟩ | ⟨j, B, a, u, b, rfl⟩
  · have := k.coin a b
    split_ifs at this with o
    · obtain ⟨_, q⟩ := this; exact nomatch q.symm.trans e
    · cases this.symm.trans e; exact .inl ⟨j, t, y, h, a, b, o, rfl, rfl⟩
  · have := (k.w b).2
    split_ifs at this with o
    · obtain ⟨_, q, -⟩ := this; exact nomatch q.symm.trans e
    · cases this.1.symm.trans e; exact .inr ⟨j, B, a, u, b, o, rfl, rfl⟩
/-- If the party's own commitment does not wait, it is opened and its opener is known. -/
theorem Sealing.own (k : Sealing P gs m s f kept) {j B a u} (d : m.at' j B a = some u) (n : ¬ s.Waits (.w (B.rid P) a j) u.2.2) :
    m.opened u.2.1 := by_contra fun o => n ⟨_, ((if_neg o).mp (k.w d).2).1⟩
/-- The list that the coin's oracle finds for a listed batch is that batch's. -/
theorem Good.find (G : Good P m) (b : ¬ m.bad) {y} (l : y ∈ m.listed) :
    m.listed.find? (fun z => P.tid z.1 = P.tid y.1 ∧ z.2 = y.2) = some y := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun z => decide (P.tid z.1 = P.tid y.1 ∧ z.2 = y.2))).2 ⟨y, l, by simp⟩)
  have q := List.find?_some e
  rw [decide_eq_true_eq] at q
  have task {z} (l : z ∈ m.listed) : z.1 ∈ m.tasks := let ⟨_, _, _, a, b, _⟩ := G.slots.listed z l; b ▸ (G.slots.fit a).2.2.2
  rw [e, Prod.ext (G.slots.tasks b _ (task (List.mem_of_find?_eq_some e)) _ (task l) q.1) q.2]
end Graupel.Falls.Wide
