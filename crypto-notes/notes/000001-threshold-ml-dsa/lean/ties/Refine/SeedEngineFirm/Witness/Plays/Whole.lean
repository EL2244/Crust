import Refine.SeedEngineFirm.Witness.Plays.Desk
import Refine.SeedEngine.Witness.Run
/-! # A batch is played up to a tally that fails -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plays
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Honest
open seed_engine.firm.crew (Crew)
variable {aes : Cipher} {k : keys.Keys} {c : Crew} {x y : Member} {D D' : Desk}

/-- The party stands beside the coordinator, in a state that the code reaches with no vector given twice. -/
def Both (aes : Cipher) (k : keys.Keys) (x : Member) (D : Desk) (o : Option Bytes) : Prop :=
  Beside aes k x D o ∧ Member.Reached aes x ∧ Dispute.GivenOnce aes x
theorem Both.send {out} (E : Either k) (h : Both aes k x D none) (e : x.send aes k = .ok (.ok out, y)) : Both aes k y D (some out) :=
  ⟨.send _ _ _ _ h.1 e, .send _ _ _ h.2.1 E e, .send _ _ _ h.2.2 E e⟩
theorem Both.reply {out b rest m o} (E : Either k) (h : Both aes k x D (some out)) (p : x.plan = B) (me : x.me = 0) (l : b.length ≤ 2 ^ 31)
    (d : coordinateFirm B D (out :: m) = (.ok (b :: rest), D')) (e : x.take aes k b = .ok (o, y)) : Both aes k y D' none := by
  have r : rank x = 0 := by simp [rank, p, me, b1, l15]
  have := @usize_big
  obtain ⟨s, rfl⟩ : ∃ s : Slice U8, bytes s.val = b := ⟨.from (unbytes b) (by simp; omega), by simp⟩
  exact ⟨.reply _ _ out (out :: m) [] (_ :: rest) _ _ h.1 (by rw [r]; rfl) (by rw [Honest.answer, if_pos rfl, p, d]) (by rw [r]; exact e),
    .take _ k s _ h.2.1 E e, .take _ k s _ h.2.2 E e⟩
theorem keys_exist : ∃ k c, ∃ kid : Array U8 64#usize, Fit k ∧ Mine k ∧ IsCrew k (bytes kid.val) 15 c ∧ Manned four c := by
  obtain ⟨k, f, e, me, -⟩ := Keys.exists_holder (j := 0) valid (by simp [four])
  obtain ⟨c, C, M⟩ := Keys.exists_crew (k := k) (P := 15) (e ▸ ⟨valid, rfl, rfl, by simp [four], by simp [four, m15]⟩) (Array.repeat 64#usize 0#u8)
  exact ⟨k, c, _, f, ⟨me, e, f.plain⟩, C, e ▸ M⟩
/-- Join and round 1, where the other holders repeat the entry and the message of holder 0. -/
theorem first (aes : Cipher) (E : Either k) (h : Mine k) {kid : Array U8 64#usize} (C : IsCrew k (bytes kid.val) 15 c) (M : Manned four c) :
    ∃ id key g m own e out pubs log cs, id.length = 64 ∧ g.length = 64 ∧ Opened m ∧
      Both aes k (st k c id key g .Ready 1 m own .Working [id, g] [e, out] [] none []) (desk g (some 2) pubs [id, g] log cs none) none := by
  let z : Array U8 64#usize := Array.repeat 64#usize 0#u8
  obtain ⟨s, q, lq, a, e, he, h0⟩ := starts (aes := aes) h kid C (bytes z.to_slice.val) (bytes z.val)
  have x0 : Both aes k _ (blank (firmName q (bytes z.to_slice.val)) 0) _ :=
    ⟨.start c s q _ B z _ _ firmB M lq h0, .start k c s q _ B z _ _ E firmB M lq h0, .start k c s q _ B z _ _ E firmB M lq h0⟩
  have li : (firmName q (bytes z.to_slice.val)).length = 64 := digest_length ..
  generalize firmName q (bytes z.to_slice.val) = id at x0 li
  have x1 := x0.reply E rfl rfl (by simp [rootOf]) (desk_commits rfl) (take_root h (digest_length ..))
  have x2 := x1.send E (send_entry h)
  obtain ⟨m, dm, h3⟩ := take_list (aes := aes) (c := c) h he
  have x3 := x2.reply E rfl rfl (by simp [he.reads.1]) (desk_lists rfl he) h3
  obtain ⟨u, own, lo, h4⟩ := send1 (aes := aes) (c := c) h dm
  have x4 := x3.send E h4
  obtain ⟨r1, r2, r3, r4, l1, l2, l3, l4, rest, pubs, d5⟩ := desk1 (a := u) lo
  obtain ⟨m', om, h5⟩ := take1 (aes := aes) (c := c) h dm lo l1 l2 l3 l4
  have n4 : r4.length = 1 := by
    by_contra n
    simp [decode, unpackBits, n] at l4
  exact ⟨_, _, _, m', own, e, _, pubs, _, _, li, digest_length .., om, x4.reply E rfl rfl (by simp [l1, l2, l3, n4]) d5 h5⟩
/-- The commit and the reveal of the tally, where the entries of the others differ by one from that of holder 0. -/
theorem failing (aes : Cipher) (E : Either k) (h : Mine k) {kid : Array U8 64#usize} (C : IsCrew k (bytes kid.val) 15 c) (M : Manned four c) :
    ∃ id key g m views sent pubs log cs, Opened m ∧ views.length = 4 ∧ (∀ v ∈ views, v.length = 64) ∧ sent.getD 3 [] ≠ [] ∧
      Both aes k (st k c id key g .Ready 3 m [] .Closed views sent [false] none []) (desk g none pubs views log cs (some false)) none := by
  obtain ⟨id, key, g, m, own, e0, out, pubs, log, cs, li, lg, om, x0⟩ := first aes E h C M
  obtain ⟨a, e, m', he, om', h1⟩ := send2 (aes := aes) (c := c) h om
  obtain ⟨d, hd⟩ : ∃ d, IsEntry (a + 1) d := ⟨_, .replicate 32 0, List.length_replicate, rfl⟩
  have ne : a ≠ a + 1 := fun c => (SeedEngine.Proof.unit_K.1 isUnit_one) (left_eq_add.1 c)
  have x1 := (x0.send E h1).reply E rfl rfl (by simp [rootOf]) (desk2 (e := e) (d := d)) (take2 h (digest_length ..))
  obtain ⟨rest, d3⟩ := desk3 he hd ne
  refine ⟨id, key, _, m', _, _, pubs, _, _, om', rfl, by simp [li, lg], ?_,
    (x1.send E (send3 h om')).reply E rfl rfl (by simp [hd.reads.1]) d3 (take3 h he hd ne)⟩
  exact fun c => by simpa [show e = [] from c] using he.reads.1
theorem playsMet : PlaysMet := by
  obtain ⟨k, c, kid, f, h, C, M⟩ := keys_exist
  obtain ⟨id, key, g, m, own, e, out, pubs, log, cs, -, -, -, x⟩ := first default (Keys.either_of f) h C M
  exact ⟨_, k, _, _, Witness.aligned _, Keys.either_of f, finishedB, x.1, by simp [st, Member.now], rfl⟩

end Refine.SeedEngineFirm.Met.Plays
