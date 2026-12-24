import Graupel.Adaptive.Whole.Proof.Sealed
import Graupel.Resets.Proof.MemoryGood
import Graupel.Resets.Statement.Imitate
/-! # The state of the commitments under late openers, against the rules' memory -/
noncomputable section
namespace Graupel.Resets.Wide
export Graupel.Falls.Wide (Seals' Stream Coins back Stays More Complete streamsOf tested testedAll)
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (sealAt_on sealAt_off openAt_on openAt_off fresh_of handle_eq)
variable {E : Evaluator} (P : Setting E) (gs : Stem × Digest → Stream)

structure Sealing (m : Memory E) (s : Seals') (stream : Handle → Option Stream) (kept : Coins) : Prop where
  apart : Commit.Apart s
  new : ∀ h, ¬ m.Owns h → s.stage h = .new ∧ stream h = none
  coin : ∀ {x y} {h : Handle}, m.slot x = some y → handle none y.no = some h →
    if m.opened h then ∃ v, s.stage h = .opened (.coin (P.tid x.task) x.party) (y.c, v)
    else s.stage h = .sealed (.coin (P.tid x.task) x.party) y.c
  w : ∀ {j B a u}, m.at' j B a = some u → ((stream u.2.1).isSome ↔ (m.settled (B, a)).isSome) ∧
    if m.opened u.2.1 then ∃ v, s.stage u.2.1 = .opened (.w (B.rid P) a j) (u.2.2, v) ∧ ∀ x ∈ stream u.2.1, x = v
    else s.stage u.2.1 = .sealed (.w (B.rid P) a j) u.2.2 ∧ m.opener u.2.1 = none
  named : ∀ y ∈ m.listed, ∀ k ∈ y.1.signers, (Up.Stem.coin (P.tid y.1) k, (y.2 k).getD 0) ∈ s.named
  kept : ∀ {y r}, kept y = some r → y ∈ m.listed ∧ Complete P.toSetting gs s y r.1
  plain : ∀ h : Handle, h.1 = none → stream h = none
variable {P gs} {m m' : Memory E} {s s' : Seals'} {f : Handle → Option Stream} {kept : Coins}
theorem sealing_start : Sealing P gs (.start : Memory E) (.start _) (fun _ => none) fun _ => none :=
  ⟨⟨nofun, nofun⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, fun _ _ => rfl⟩
theorem Sealing.more (k : Sealing P gs m s f kept) (a : More s s') : Sealing P gs m s' f kept :=
  ⟨a.apart k.apart, a.stage ▸ k.new, a.stage ▸ k.coin, a.stage ▸ k.w, fun y l j q => a.named (k.named y l j q),
    fun e => (k.kept e).imp_right fun c => c.of fun _ _ _ => a.stays.2, k.plain⟩
/-- A coin is kept. -/
theorem Sealing.keep (k : Sealing P gs m s f kept) {y r} (l : y ∈ m.listed) (c : Complete P.toSetting gs s y r.1) :
    Sealing P gs m s f (update kept y (some r)) :=
  { k with kept := fun e => by rcases upd_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩; exacts [⟨l, c⟩, k.kept e] }
/-- A step that makes and opens no commitment and fixes no w. -/
theorem Sealing.calm (k : Sealing P gs m s f kept) (w : Grows m m') (e0 : m'.slot = m.slot)
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener) (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed) :
    Sealing P gs m' s f kept :=
  ⟨k.apart, fun h n => k.new h fun o => n (w.owns o), e0 ▸ e1 ▸ k.coin, fun e => e1 ▸ e2 ▸ e3 ▸ k.w (at' _ _ _ _ e), e4 ▸ k.named,
    e4 ▸ k.kept, k.plain⟩
/-- The handle of a new start is unused. -/
theorem Good.coin_new (G : Good P m) {h : Handle} (q : handle none m.starts = some h) : ¬ m.Owns h := by
  rintro (⟨x, y, a, b⟩ | ⟨k, B, a, u, b, d⟩)
  · exact absurd ((handle_eq b).2.symm.trans (handle_eq q).2) (G.slots.fit a).2.2.1.ne
  · exact at'_kind b q d
theorem kept_sealAt (k : Sealing P gs m s f kept) {h st c} (e : s.stage h = .new) (n : ¬ (s.sealAt h st c).clash) {y r}
    (d : kept y = some r) : Complete P.toSetting gs (s.sealAt h st c) y r.1 :=
  (k.kept d).2.of fun j l _ u => u.sealAt k.apart e n (.inl (k.named y (k.kept d).1 j l))
theorem Sealing.lot (k : Sealing P gs m s f kept) (G : Good P m) {x : Start} {c l n'} {h : Handle} (q : handle none m.starts = some h)
    (e : m.slot x = none) (n : ¬ (s.sealAt h (.coin (P.tid x.task) x.party) c).clash) :
    Sealing P gs { m with starts := n', slot := update m.slot x (some ⟨m.starts, c⟩), tasks := l }
      (s.sealAt h (.coin (P.tid x.task) x.party) c) f kept := by
  have new := G.coin_new q
  have cs {z y} (u : update m.slot x (some ⟨m.starts, c⟩) z = some y) := upd_cases u
  have off {h'} (o : m.Owns h') : (s.sealAt h (.coin (P.tid x.task) x.party) c).stage h' = s.stage h' :=
    sealAt_off fun d : h' = h => new (d ▸ o)
  refine ⟨k.apart.sealAt _ _ (fresh_of n).2.2, fun h' o => ?_, fun d q' => ?_, fun d => ?_, k.named,
    fun d => ⟨(k.kept d).1, kept_sealAt k (k.new h new).1 n d⟩, k.plain⟩
  · have ne : h' ≠ h := fun d => o (.inl ⟨x, _, update_self x _ m.slot, d ▸ q⟩)
    rw [sealAt_off ne]
    exact k.new h' fun u => o (u.imp (fun ⟨a, y, c, d⟩ => ⟨a, y, stands_new e a y c, d⟩) id)
  · rcases cs d with ⟨rfl, rfl⟩ | ⟨-, u⟩
    · cases q.symm.trans q'
      exact (if_neg fun o => new (G.seals.owns _ (G.seals.opened _ o))).mpr sealAt_on
    · rw [off (.inl ⟨_, _, u, q'⟩)]; exact k.coin u q'
  · rw [off (.inr ⟨_, _, _, _, d, rfl⟩)]; exact k.w d
/-- The handle of an attempt on which the party has not committed is unused. -/
theorem Good.fix_new (G : Good P m) {j B} {a : Attempt} {b block} {h : Handle} (n : m.fixed (j, B, a) = none) (e1 : m.bound (j, B) = some b)
    (e2 : B.blocks[a.val / 7]? = some block) (e3 : handle (some a.position) (b.2 + a / 7) = some h) : ¬ m.Owns h := fun o => by
  have st := Step.fix (P := P) 0 n e1 e2 e3
  have G' := G.step st; have w := G.grows st
  have new := Memory.at'_eq.2 ⟨b, (block, 0), h, w.bound _ _ e1, update_self (j, B, a) _ m.fixed, e3, rfl⟩
  obtain ⟨-, -, -, -, _, d⟩ := at'_data (owns_back G'.slots G'.chain w new o)
  exact nomatch n.symm.trans d
/-- Where w is fixed, each honest signer has committed. -/
theorem Good.settled_at (G : Good P m) {B a W} (e : m.settled (B, a) = some W) {k} (l : k ∈ P.honest B.t.signers) :
    ∃ u, m.at' k B a = some u ∧ (W.x a).2 k = some u.2.2 := by
  obtain ⟨rfl, i, -, -, all, -⟩ := G.pads.settled e
  exact ((G.chain.asked (all k l)).2.2 a i).2
theorem Sealing.fix (k : Sealing P gs m s f kept) (G : Good P m) {j B} {a : Attempt} {b block c} {h : Handle}
    (n : m.fixed (j, B, a) = none) (e1 : m.bound (j, B) = some b) (e2 : B.blocks[a.val / 7]? = some block)
    (e3 : handle (some a.position) (b.2 + a / 7) = some h) (cl : ¬ (s.sealAt h (.w (B.rid P) a j) c.1).clash) :
    Sealing P gs { m with fixed := update m.fixed (j, B, a) (some (block, c)) } (s.sealAt h (.w (B.rid P) a j) c.1) f kept := by
  have new := G.fix_new n e1 e2 e3
  have w := G.grows (Step.fix c n e1 e2 e3)
  have at' := Memory.at'_eq.2 ⟨b, (block, c), h, w.bound _ _ e1, update_self (j, B, a) _ m.fixed, e3, rfl⟩
  have off {h'} (o : m.Owns h') : (s.sealAt h (.w (B.rid P) a j) c.1).stage h' = s.stage h' := sealAt_off fun d : h' = h => new (d ▸ o)
  refine ⟨k.apart.sealAt _ _ (fresh_of cl).2.2, fun h' o => ?_, fun d q' => ?_, fun {j' B' a' u} d => ?_, k.named,
    fun d => ⟨(k.kept d).1, kept_sealAt k (k.new h new).1 cl d⟩, k.plain⟩
  · have ne : h' ≠ h := fun d => o (.inr ⟨_, _, _, _, at', d.symm⟩)
    rw [sealAt_off ne]; exact k.new h' fun u => o (w.owns u)
  · rw [off (.inl ⟨_, _, d, q'⟩)]; exact k.coin d q'
  · obtain ⟨b', f', h', d1, d2, d3⟩ := Memory.at'_eq.1 d
    rcases upd_cases d2 with ⟨q, -⟩ | ⟨-, d2⟩
    · cases q
      cases at'.symm.trans d
      have o : m.opener h = none := Option.not_isSome_iff_eq_none.1 fun o => new (G.seals.owns _ o)
      refine ⟨?_, (if_neg fun z => by simpa [o] using G.seals.opened h z).mpr ⟨sealAt_on, o⟩⟩
      simp only [(k.new h new).2, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro l
      obtain ⟨W, z⟩ := Option.isSome_iff_exists.1 l
      obtain ⟨u, d, -⟩ := G.settled_at z (G.signer e1).1
      obtain ⟨-, -, -, -, _, d⟩ := at'_data d
      exact nomatch n.symm.trans d
    · have d := (Memory.at'_eq (m := m)).2 ⟨b', f', h', d1, d2, d3⟩
      rw [off (.inr ⟨_, _, _, _, d, rfl⟩)]; exact k.w d
/-- A handle is opened with the stream x. -/
theorem Sealing.opens (k : Sealing P gs m s f kept) (w : Grows m m') {h : Handle} {st c x o}
    (e : s.stage h = .sealed st c) (own : m.Owns h) (e0 : m'.slot = m.slot)
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u) (e1 : m'.opened = update m.opened h true)
    (e2 : m'.opener = update m.opener h (some o)) (e3 : m'.settled = m.settled) (hx : ∀ y ∈ f h, y = x) (no : ¬ m.opened h)
    (named : ∀ y ∈ m'.listed, ∀ k ∈ y.1.signers, (Up.Stem.coin (P.tid y.1) k, (y.2 k).getD 0) ∈ s.named) :
    Sealing P gs m' (s.openAt h st (c, x) o) f kept := by
  have off {h'} (q : h' ≠ h) : (s.openAt h st (c, x) o).stage h' = s.stage h' := openAt_off q
  have on' : (s.openAt h st (c, x) o).stage h = .opened st (c, x) := openAt_on
  refine ⟨k.apart.openAt e x o, fun h' n => ?_, fun {z y h'} d q => ?_, fun {j B a u} d => ?_, named,
    fun d => ⟨w.listed (k.kept d).1, (k.kept d).2.of fun _ _ _ u => u.openAt k.apart e o⟩, k.plain⟩
  · rw [off fun d : h' = h => n (w.owns (d ▸ own))]; exact k.new h' fun u => n (w.owns u)
  · have := k.coin (e0 ▸ d) q
    rw [e1]
    by_cases q : h' = h
    · subst q; rw [if_neg no, e] at this; cases this; rw [update_self, if_pos rfl]; exact ⟨x, on'⟩
    · rw [update_of_ne q, off q]; exact this
  · have := k.w (at' _ _ _ _ d)
    rw [e1, e2, e3]
    by_cases q : u.2.1 = h
    · subst q; rw [if_neg no, e] at this; cases this.2.1; rw [update_self, if_pos rfl]; exact ⟨this.1, x, on', hx⟩
    · rw [update_of_ne q, update_of_ne q, off q]; exact this
/-- The streams after w is fixed for the signers H, where v g k is the stream of k under the handle g. -/
def restream (m : Memory E) (B : Fixed E) (a : Attempt) (H : Finset Party) (v : Handle → Party → Stream) (f : Handle → Option Stream)
    (g : Handle) : Option Stream := if e : ∃ k ∈ H, (m.at' k B a).map (·.2.1) = some g then some (v g e.choose) else f g
theorem restream_at (G : Good P m) {B a H v j B' a' u} (d : m.at' j B' a' = some u) :
    restream m B a H v f u.2.1 = if B' = B ∧ a' = a ∧ j ∈ H then some (v u.2.1 j) else f u.2.1 := by
  have one {k} (e : (m.at' k B a).map (·.2.1) = some u.2.1) : j = k ∧ B' = B ∧ a' = a :=
    let ⟨_, e1, e2⟩ := Option.map_eq_some_iff.1 e; at'_inj G d e1 e2.symm
  unfold restream
  split_ifs with e q q
  · rw [← (one e.choose_spec.2).1]
  · obtain ⟨k, l, e⟩ := e; obtain ⟨rfl, b⟩ := one e; exact absurd ⟨b.1, b.2, l⟩ q
  · obtain ⟨rfl, rfl, l⟩ := q; exact absurd ⟨j, l, by rw [d]; rfl⟩ e
  · rfl
theorem Good.at_honest (G : Good P m) {j B a u} (d : m.at' j B a = some u) : j ∈ P.honest B.t.signers :=
  let ⟨_, _, _, ⟨_, e⟩, _⟩ := at'_data d; (G.signer e).1
theorem Sealing.settle (k : Sealing P gs m s f kept) (G : Good P m) {W : Content E} {a v} (n : m.settled (W.toFixed, a) = none) {c b l} :
    Sealing P gs { m with settled := update m.settled (W.toFixed, a) (some W), count := c, book := b, mus := l } s
      (restream m W.toFixed a (P.honest W.t.signers) v f) kept := by
  refine ⟨k.apart, fun h o => ⟨(k.new h o).1, (dif_neg ?_).trans (k.new h o).2⟩, k.coin, fun {j B a' u} d => ?_, k.named, k.kept,
    fun h q => (dif_neg ?_).trans (k.plain h q)⟩
  on_goal 3 => rintro ⟨j, -, e⟩; obtain ⟨u, e1, e2⟩ := Option.map_eq_some_iff.1 e; exact at'_w e1 (e2 ▸ q)
  · rintro ⟨j, -, e⟩; obtain ⟨u, e1, e2⟩ := Option.map_eq_some_iff.1 e; exact o (.inr ⟨_, _, _, u, e1, e2⟩)
  · have d : m.at' j B a' = some u := d
    have := k.w d
    rw [restream_at G d]
    by_cases q : B = W.toFixed ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := q
      have no : ¬ m.opened u.2.1 := fun o => by simpa [n] using G.seals.w d o
      rw [if_pos ⟨rfl, rfl, G.at_honest d⟩, if_neg no]; rw [if_neg no] at this
      exact ⟨by simp, this.2⟩
    · rw [if_neg fun c => q ⟨c.1, c.2.1⟩]; dsimp only; rw [update_of_ne fun e => q (Prod.mk.inj e)]; exact this
/-- A commitment that waits belongs to a handle of the memory that is not opened. -/
theorem Sealing.waits (k : Sealing P gs m s f kept) {st c} (w : s.Waits st c) :
    (∃ x y, ∃ h : Handle, m.slot x = some y ∧ handle none y.no = some h ∧ ¬ m.opened h ∧ st = .coin (P.tid x.task) x.party ∧ c = y.c) ∨
    ∃ j B a u, m.at' j B a = some u ∧ ¬ m.opened u.2.1 ∧ st = .w (B.rid P) a j ∧ c = u.2.2 := by
  obtain ⟨h, e⟩ := w
  rcases by_contra fun n => nomatch (k.new h n).1.symm.trans e with ⟨x, y, a, b⟩ | ⟨j, B, a, u, b, rfl⟩
  · have := k.coin a b
    split_ifs at this with o
    · obtain ⟨_, q⟩ := this; exact nomatch q.symm.trans e
    · cases this.symm.trans e; exact .inl ⟨x, y, h, a, b, o, rfl, rfl⟩
  · have := (k.w b).2
    split_ifs at this with o
    · obtain ⟨_, q, -⟩ := this; exact nomatch q.symm.trans e
    · cases this.1.symm.trans e; exact .inr ⟨j, B, a, u, b, o, rfl, rfl⟩
/-- If the party's own commitment does not wait, it is opened and its opener is known. -/
theorem Sealing.own (k : Sealing P gs m s f kept) {j B a u} (d : m.at' j B a = some u) (n : ¬ s.Waits (.w (B.rid P) a j) u.2.2) :
    m.opened u.2.1 := by_contra fun o => n ⟨_, ((if_neg o).mp (k.w d).2).1⟩
/-- The list that the coin's oracle finds for a listed batch is that batch's. -/
theorem Good.find (G : Good P m) {y} (l : y ∈ m.listed) :
    m.listed.find? (fun z => P.tid z.1 = P.tid y.1 ∧ z.2 = y.2) = some y := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun z => decide (P.tid z.1 = P.tid y.1 ∧ z.2 = y.2))).2 ⟨y, l, by simp⟩)
  have q := List.find?_some e
  rw [decide_eq_true_eq] at q
  have task {z} (l : z ∈ m.listed) : z.1 ∈ m.tasks := by
    obtain ⟨_, _, a⟩ := G.slots.listed z l
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨-, -, _, _, b, -⟩ := G.slots.kept a
    exact (G.slots.fit b).2.2.2
  rw [e, Prod.ext (G.slots.tasks _ (task (List.mem_of_find?_eq_some e)) _ (task l) q.1) q.2]
end Graupel.Resets.Wide
