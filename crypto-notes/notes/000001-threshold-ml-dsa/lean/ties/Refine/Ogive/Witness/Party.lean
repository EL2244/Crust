import Refine.Ogive.Witness.Toss
import Refine.Ogive.Statement.Blocks
import Refine.Ogive.Statement.Chain
import Refine.Ogive.Statement.Lists
import Refine.Ogive.Statement.Stage
import Refine.Ogive.Proof.Halves.Shapes
/-! # A keeper under the toy functions -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust
open Common hiding fixed
open Fips204 (part)
open Rime.Lemmas.Sampler (blk ties)
set_option maxRecDepth 100000

/-! ## Draws on streams of bytes 255 -/
attribute [local irreducible] Rime.Lemmas.Sampler.ties Rime.Lemmas.Sampler.value blk in
theorem sample_ones {v₁ v₂ : ℕ × ℕ} (h : ties (fun p => decide (p < 5440)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) < 4) :
    ∃ y, Rime.gaussianSample v₁ v₂ (fun _ _ => 255) = some y := by
  have b (i) (hi : i < 64) : Rime.Strings.bit (fun _ _ => 255) i = fun p => decide (p < 5440) := funext fun p => by
    have : ∀ k < 8, (255 : ℕ).testBit k = true := by decide
    simp [Rime.Strings.bit, hi, this _ (Nat.mod_lt p (by decide))]
  have f : (Rime.Lemmas.Sampler.sampleVec (Rime.Strings.bit fun _ _ => 255) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).2 = false :=
    List.any_eq_false.2 fun i hi => by rw [b i (List.mem_range.1 hi), decide_eq_true_eq]; omega
  unfold Rime.gaussianSample
  generalize Rime.Lemmas.Sampler.sampleVec _ _ _ = r at f ⊢
  exact ⟨_, if_neg (by rw [f]; decide)⟩
theorem noise_ones (G toss j) : ∃ e, noise toy G toss j = some e := by
  have w : Gauss.words (2 ^ 31, 1) 1 = 665 := by decide +kernel
  have b (i) (hi : i < 64) : (fun x => decide (x < 665) && (num (ones 5320) (8 * x) 8).testBit i) = fun x => decide (x < 665) :=
    funext fun x => by
      by_cases hx : x < 665
      · rw [num, part_ones (by omega), show number (ones 8) = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hi]
      · simp [hx]
  have k : ((List.range (4 * (1 + 0))).filter fun g => Gauss.tied (4 * (1 + 0)) (fun x => decide (x < 665))
      (if g < 4 * 1 then blk (2 ^ 31) 1 else blk (2 ^ 31) 1) g).length < 4 := by decide +kernel
  rw [noise, link_H _ "score-pad", planes]
  simp only [w]
  rw [if_neg]
  · exact ⟨_, rfl⟩
  · simp only [Gauss.fails, Bool.not_eq_true, List.any_eq_false, List.mem_range, decide_eq_true_eq, not_le]
    exact fun i hi => b i hi ▸ k
theorem mapM_all {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a, ∃ b, f a = some b) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a
    obtain ⟨r, hr⟩ := mapM_all (l := l) h
    exact ⟨b :: r, by simp [hb, hr]⟩

variable {τ : Terms} {S p : ℕ} {s : Signer} {a : Pool}
def head : Bytes := blockHead (ones 16) 0 1
/-- The link string that a block of two pairs carries, the number of slots, and the approvers. -/
def tail (τ : Terms) : Bytes := if τ.form = .three then [] else zeros 32
def slots (τ : Terms) : ℕ := if τ.form = .slots then 1 else 0
def approvers (τ : Terms) : ℕ := 2 ^ τ.T - 1
def listed (τ : Terms) (S : ℕ) : Bytes :=
  ones 16 ++ le 2 S ++ le 2 (approvers τ) ++ le 1 (slots τ) ++ le 1 0 ++ le 1 1 ++ le 1 0 ++ le 2 0 ++ le 1 0
structure Ready (τ : Terms) (S : ℕ) : Prop extends Whole τ S where
  nonce : ties (fun p => decide (p < 5440)) (blk (32 * τ.row.V) 1) (blk τ.row.V 1) < 4
  list : readList (listed τ S) = .ok ⟨S, approvers τ, [], [], ones 16, slots τ, [(ones 16, 0)]⟩
  approve : approvers τ &&& S = approvers τ ∧ size (approvers τ) = τ.T
theorem Ready.sizes (h : Ready τ S) : τ.row.h = 960 ∧ τ.row.Even := by simp [Row.h, Row.Even, Row.w, h.cells]
theorem draw_toy (h : Ready τ S) (G toss j) : ∃ d, draw toy (grp τ) G toss j = some d := by
  obtain ⟨y, hy⟩ := sample_ones (v₁ := (32 * τ.row.V, 1)) (v₂ := (τ.row.V, 1)) h.nonce
  obtain ⟨e, he⟩ := noise_ones G toss j
  have n : ∃ x, nonce toy τ.row (grp τ).A G toss j = some x := by
    rw [nonce, if_pos h.cells, onCells, link_flow _ "nonce"]
    simp only [read_flat]
    rw [show (fun _ : Fin 320 => fix 136 (List.replicate 136 (255 : Fin 256))) = fun _ _ => 255 by
      funext _ i; rw [fix, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos i.2]; rfl, hy]
    exact ⟨_, rfl⟩
  obtain ⟨x, n⟩ := n
  unfold draw
  simp only [show (grp τ).τ = τ from rfl, n, he, Option.bind_eq_bind, Option.bind_some]
  split <;> exact ⟨_, rfl⟩
theorem commitment_toy (h : Ready τ S) (pid : Bytes) : ∃ pad : List ℕ, pad.length = 768 ∧
    ∀ l sd, commitment toy (grp τ) pid 0 1 l sd = (ones 64, some [pad]) := by
  refine ⟨upTo 768 fun p => field (ones 960) (τ.row.w * p) τ.row.w, by simp [upTo], fun l sd => ?_⟩
  simp only [commitment, flow_toy _ "commit" _ (by decide), read_flat, show (grp τ).τ = τ from rfl, Row.pads, Row.pad, Row.padBytes,
    h.sizes.1, h.sizes.2, if_true, ones]
  rfl
/-- What the steps after Commit read of the pool. -/
structure Used (τ : Terms) (S p : ℕ) (link : Option Bytes) (a : Pool) : Prop where
  (i : a.i = p + 1) (pid : a.pid = ones 64) (set : a.set = S) (places : a.places = List.range' 1 τ.width) (p : a.p = p)
  (counter : a.counter = 0) (link : a.link = link) (links : a.links.length = if τ.form = .three then 2 else 1)
  (kits : τ.form = .three → a.kits.length = 16)
theorem found {a : Pool} (h : a.pid = ones 64) (b f l n) : Keeper.pool ⟨s, [a], b, f, l, n⟩ (ones 16) = .ok 0 := by
  simp [Keeper.pool, Pool.id, nameOf, h, ones]
theorem keep_toy (hs : s.g = grp τ ∧ s.i = p + 1) (ha : Fresh τ S p a) :
    (Keeper.new s).keep a = (⟨s, [a], [], [], [], [ones 16]⟩, .ok ()) := by
  simp [Keeper.keep, Keeper.new, ha.gid, ha.i, hs, grp, Pool.id, nameOf, ha.pid, ones]
theorem commit_toy (h : Ready τ S) (hs : s.g = grp τ ∧ s.i = p + 1) (ha : Fresh τ S p a) (n) : ∃ e a' d, e.length = 960 ∧
    Used τ S p none a' ∧ Keeper.commit toy ⟨s, [a], [], [], [], n⟩ head =
      (⟨s, [a'], [⟨ones 16, 0, 1, ones 48, ones 64, [d], none⟩], [], [], n⟩, .ok (ones 64 ++ e ++ tail τ)) := by
  have r : readHead head = (ones 16, 0, 1) := by decide
  have ad : Keeper.admits ⟨s, [a], [], [], [], n⟩ head = .ok 0 := by
    unfold Keeper.admits
    simp only [r]
    rw [need_pos (by decide), ok_bind, found ha.pid, ok_bind, need_pos (by simp [ha.next, ha.J, Keeper.load]), ok_bind, pure_ok]
  obtain ⟨pad, lp, hp⟩ := commitment_toy h a.pid
  obtain ⟨y, hy⟩ := mapM_all (l := a.links) fun G => draw_toy h G a.toss 0
  unfold Keeper.commit
  simp only [ad, r, hs.1, List.getElem!_cons_zero, hp, List.range_one, List.mapM_cons, List.mapM_nil, attempt, Nat.add_zero, hy,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, F_toy _ _ _ (show TAG ≠ 7 by decide) (show 48 ≤ 136 by decide), linkPad,
    F_toy _ _ _ (show LINK ≠ 7 by decide) (show 32 ≤ 136 by decide), link_H _ "link", xor_ones, show (grp τ).τ = τ from rfl]
  refine ⟨_, _, _, ?_, ?_, Prod.ext rfl rfl⟩
  · rw [List.flatMap_singleton, enc_length h.fit.1 (by simp [plus, Row.partAt, upTo, lp]), h.sizes.1]
  · exact ⟨ha.i, ha.pid, ha.set, ha.places, ha.p, ha.counter, ha.link, ha.links, ha.kits⟩
theorem sums_toy (h : Ready τ S) {b : Bytes} (hb : b.length = 1920) : ∃ v, readSums (grp τ) b 1 = .ok v := by
  unfold readSums
  have d (m) (hm : m < 2) : ∃ v, τ.row.dec (part b (960 * m) 960) = some v := by
    simp only [Row.dec, h.sizes.1, h.sizes.2, if_true]
    rw [if_neg (by simp [Fips204.part]; omega)]; exact ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := d 0 (by decide); obtain ⟨v, hv⟩ := d 1 (by decide)
  simp only [show (grp τ).τ = τ from rfl, h.sizes.1]
  rw [need_pos (by omega), ok_bind, show List.range (2 * 1) = [0, 1] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, hu, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, must_some, ok_bind]
  exact ⟨_, rfl⟩
/-- The reply to Open, and the link key after it. -/
def gated (τ : Terms) : Bytes := if τ.form = .three then ones 144 else zeros 48 ++ ones 48
def linked (τ : Terms) : Option Bytes := if τ.form = .three then none else some (ones 32)
theorem open_toy (h : Ready τ S) (hp : p < τ.width) (hs : s.g = grp τ ∧ s.i = p + 1) (ha : Used τ S p none a) (d n) {sums : Bytes}
    (hl : sums.length = 1920) : ∃ a' v, Used τ S p (linked τ) a' ∧
    Keeper.open toy ⟨s, [a], [⟨ones 16, 0, 1, ones 48, ones 64, [d], none⟩], [], [], n⟩ (head ++ ones (64 * τ.width) ++ sums ++ tail τ) =
      (⟨s, [a'], [⟨ones 16, 0, 1, ones 48, ones 64, [d], some (ones (64 * τ.width), v, ones 64)⟩], [], [], n⟩, .ok (gated τ)) := by
  generalize hb : head ++ ones (64 * τ.width) ++ sums ++ tail τ = b
  have lh : head.length = 19 := by decide
  have r : readHead b = (ones 16, 0, 1) := by
    rw [← hb, List.append_assoc, List.append_assoc, readHead, num, num, part_head _ _ (by decide), part_head _ _ (by decide),
      List.take_append_of_le_length (by decide)]; decide
  have c : part b 19 (64 * τ.width) = ones (64 * τ.width) := by
    rw [← hb, List.append_assoc, List.append_assoc]
    exact (part_skip head _ 0 _).trans (by rw [part_head _ _ (by simp), part_all _ (by simp)])
  have u : part b (19 + 64 * τ.width) (2 * 1 * 960) = sums := by
    rw [← hb, List.append_assoc]
    have := part_skip (head ++ ones (64 * τ.width)) (sums ++ tail τ) 0 (2 * 1 * 960)
    rw [part_head sums _ (by omega), part_all sums (by omega)] at this
    simpa [lh] using this
  have t : b.drop (19 + 64 * τ.width + 2 * 1 * 960) = tail τ := by rw [← hb]; exact List.drop_left' (by simp [lh]; omega)
  have l : b.length = 19 + 64 * τ.width + 2 * 1 * 960 + (tail τ).length := by rw [← hb]; simp [lh]; omega
  obtain ⟨v, hv⟩ := sums_toy h hl
  unfold Keeper.open Keeper.onBlock
  rw [if_neg (by omega)]
  simp only [r, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found ha.pid, ok_bind,
    List.getElem!_cons_zero, hs.1, show (grp τ).τ = τ from rfl, ha.places, List.length_range', h.sizes.1, c, u, t, hv, ha.link, ha.p,
    content, H_toy _ "content", Keeper.gate, F_toy _ _ _ (show GATE ≠ 7 by decide) (show 48 ≤ 136 by decide), linkPad,
    F_toy _ _ _ (show LINK ≠ 7 by decide) (show 32 ≤ 136 by decide)]
  rw [need_pos trivial, ok_bind, need_pos (by rw [l, tail]; split <;> simp [*]), ok_bind, need_pos (part_ones (by omega)), ok_bind,
    need_pos (by by_cases f : τ.form = .three <;> simp [f]), ok_bind, pure_ok]
  by_cases f : τ.form = .three
  · refine ⟨a, v, by rwa [linked, if_pos f], ?_⟩
    simp [f, gated, partners, xor_ones, xor_zeros]; rfl
  · refine ⟨{ a with link := some (ones 32), taken := zeros 32 }, v, by
      rw [linked, if_neg f]; exact ⟨ha.i, ha.pid, ha.set, ha.places, ha.p, ha.counter, rfl, ha.links, ha.kits⟩, ?_⟩
    simp [f, gated, partners, xor_ones, xor_zeros', tail, ← ha.places, ← ha.p]
theorem opened_toy (h : Ready τ S) (v sds) : ∃ w, openedSums toy (grp τ) (ones 64) (List.range' 1 τ.width) 0 1 (ones (64 * τ.width)) v sds = .ok w := by
  obtain ⟨pad, -, hp⟩ := commitment_toy h (ones 64)
  unfold openedSums
  simp only [hp, must_some, List.length_range']
  rcases τ.width_cases with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil,
      part_ones (show 64 * 0 + 64 ≤ 64 * 3 by decide), part_ones (show 64 * 1 + 64 ≤ 64 * 3 by decide),
      part_ones (show 64 * 2 + 64 ≤ 64 * 3 by decide), part_ones (show 64 * 0 + 64 ≤ 64 * 4 by decide),
      part_ones (show 64 * 1 + 64 ≤ 64 * 4 by decide), part_ones (show 64 * 2 + 64 ≤ 64 * 4 by decide),
      part_ones (show 64 * 3 + 64 ≤ 64 * 4 by decide), need, if_true, ok_bind, pure_ok] <;> exact ⟨_, rfl⟩
theorem take_toy (h : Ready τ S) (hs : s.g = grp τ ∧ s.i = p + 1) {k} (ha : Used τ S p k a) (d v n) {sds : Bytes}
    (hl : sds.length = 48 * τ.width) : ∃ w, Keeper.take toy
      ⟨s, [a], [⟨ones 16, 0, 1, ones 48, ones 64, [d], some (ones (64 * τ.width), v, ones 64)⟩], [], [], n⟩ (head ++ sds) =
      (⟨s, [a], [], [⟨ones 16, S, 0, ones 64, w, d⟩], [], n⟩, .ok ()) := by
  have lh : head.length = 19 := by decide
  have r : readHead (head ++ sds) = (ones 16, 0, 1) := by
    rw [readHead, num, num, part_head _ _ (by decide), part_head _ _ (by decide), List.take_append_of_le_length (by decide)]; decide
  obtain ⟨w, hw⟩ := opened_toy h v ((head ++ sds).drop 19)
  unfold Keeper.take Keeper.onBlock
  rw [if_neg (by simp [lh])]
  simp only [r, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found ha.pid, ok_bind,
    List.getElem!_cons_zero, hs.1, ha.places, List.length_range', must_some, ha.pid, hw, ha.set]
  rw [need_pos trivial, ok_bind, need_pos (by simp [lh, hl]), ok_bind, pure_ok]
  exact ⟨_, rfl⟩
theorem listed_toy (h : Ready τ S) (hs : s.g = grp τ ∧ s.i = p + 1) (ha : Used τ S p (linked τ) a) (x : Attempt)
    (hx : x.pool = ones 16 ∧ x.j = 0 ∧ x.set = S) (n) : ∃ mu, Keeper.listed toy ⟨s, [a], [], [x], [], n⟩
      ⟨S, approvers τ, [], [], ones 16, slots τ, [(ones 16, 0)]⟩ = .ok (⟨s, [a], [], [],
        [⟨ones 16, ones 16, ones 64, mu, slots τ, [x], .listed, [], ones 64, 0, .new (ones 64), .new⟩], n⟩, ones 64) := by
  have m : Names S (ones 16, 0) x := hx
  unfold Keeper.listed
  simp only [found ha.pid, ok_bind, List.getElem!_cons_zero, hs.1, show (grp τ).τ = τ from rfl, listDigest, H_toy _ "list", half,
    link_H _ "half", across, H_toy _ "across", List.mapM_cons, List.mapM_nil, List.find?_cons, m, decide_true, must_some, pure_ok,
    lessNamed, List.foldl_cons, List.foldl_nil, List.eraseP_cons, cond_true, ha.link]
  have sub (i) (hi : has (approvers τ) i) : has S i := ⟨hi.1, hi.2.1, by
    have := hi.2.2
    rw [← h.approve.1, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.2⟩
  rw [need_pos ⟨ha.set.symm, sub, h.approve.2, by rw [slots]; split <;> simp [*], by
    rw [linked]; split <;> simp [*]⟩, ok_bind, need_pos (by simp), ok_bind, need_pos (by simp), ok_bind]
  · refine ⟨_, congrArg _ (Prod.ext rfl ?_)⟩
    have := ha.links
    rw [linked]
    split at this <;> rename_i f
    · obtain ⟨u, v, e⟩ := List.length_eq_two.1 this
      simp [e, f]; rfl
    · obtain ⟨u, e⟩ := List.length_eq_one_iff.1 this
      simp [e, f]; rfl
theorem tested_toy (hp : p < τ.width) (hs : s.g = grp τ ∧ s.i = p + 1) (ha : Used τ S p (linked τ) a) (x mu n) :
    let K : Keeper := ⟨s, [a], [], [], [⟨ones 16, ones 16, ones 64, mu, slots τ, [x], .listed, [], ones 64, 0, .new (ones 64), .new⟩], n⟩
    ∃ b r, Brief b ∧ ((K.score toy b).2 = .ok r ∨ (K.flags toy b).2 = .ok r) := by
  intro K
  by_cases f : τ.form = .three
  · have w : τ.width = 3 := if_pos f
    refine ⟨ones 16 ++ [1, 0, 0] ++ zeros 96, ?_⟩
    unfold Keeper.score Keeper.onList
    rw [if_neg (by decide)]
    simp only [K, show (ones 16 ++ [1, 0, 0] ++ zeros 96).take 16 = ones 16 by decide, takeOut, List.find?_cons, decide_true,
      Option.map_some, List.eraseP_cons, cond_true, found ha.pid, ok_bind, List.getElem!_cons_zero, hs.1, show (grp τ).τ = τ from rfl,
      Listing.reopen, show (ones 16 ++ [1, 0, 0] ++ zeros 96).drop 19 = zeros 96 by decide,
      show num (ones 16 ++ [1, 0, 0] ++ zeros 96) 16 1 = 1 by decide, show num (ones 16 ++ [1, 0, 0] ++ zeros 96) 17 2 = 0 by decide]
    rw [need_pos (by decide), ok_bind, need_pos ⟨f, by decide⟩, ok_bind, if_neg (by decide), need_pos (by decide), ok_bind,
      need_pos (show a.TrueCoin toy (ones 64) (zeros 96) from fun m _ => ?_), ok_bind, pure_ok, ok_bind, need_pos (by simp [ha.counter, ha.kits f]), ok_bind, pure_ok]
    · exact ⟨_, by simp [Brief], .inl rfl⟩
    · have : (a.p + 2 * m) % 3 < 3 := Nat.mod_lt _ (by decide)
      simp only [half, link_H _ "half", xor_ones, Fips204.part, zeros, List.drop_replicate, List.take_replicate]
      congr 1; omega
  · have w : τ.width = 4 := if_neg f
    refine ⟨ones 16 ++ [0, 1] ++ zeros 64, ?_⟩
    unfold Keeper.flags Keeper.onList
    rw [if_neg (show ¬ List.length (ones 16 ++ [0, 1] ++ zeros 64 : Bytes) < 16 by decide)]
    simp only [K, show (ones 16 ++ [0, 1] ++ zeros 64).take 16 = ones 16 by decide, takeOut, List.find?_cons, decide_true,
      Option.map_some, List.eraseP_cons, cond_true, found ha.pid, ok_bind, List.getElem!_cons_zero, hs.1, ha.link, linked, f, if_false,
      if_true, must_some, openChain, show (ones 16 ++ [0, 1] ++ zeros 64).drop 18 = zeros 64 by decide, half, link_H _ "half", across,
      H_toy _ "across", xor_ones, xor_zeros,
      show num (ones 16 ++ [0, 1] ++ zeros 64) 16 1 = 0 by decide, show num (ones 16 ++ [0, 1] ++ zeros 64) 17 1 = 1 by decide]
    rw [need_pos (by decide), ok_bind, need_pos (by simp), ok_bind, need_pos ?_, ok_bind, pure_ok, ok_bind, pure_ok]
    · exact ⟨_, by simp [Brief], .inr rfl⟩
    · simp only [Fips204.part, zeros, List.drop_replicate, List.take_replicate, ha.p]
      congr 1; omega
end Refine.Ogive.Witness
