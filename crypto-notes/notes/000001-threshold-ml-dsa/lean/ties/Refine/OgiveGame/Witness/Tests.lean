import Refine.OgiveGame.Witness.Blocks
import Refine.Ogive.Proof.Agrees.Pads
/-! # The same keeper answers the steps after the message, if its place has a pick -/
noncomputable section
namespace Refine.Ogive.Play.Lives
open Classical Rust
open Common hiding part fixed
open Fips204 (part)
open Witness (part_skip part_head part_all)
variable [Shake] (φ : Fns) {s : Signer} {a : Pool} {n : List Bytes}

omit [Shake] in
theorem reads {id : Bytes} (h : id.length = 16) (x : Bytes) : (id ++ x).take 16 = id ∧ (∀ k, (id ++ x).drop (16 + k) = x.drop k) ∧
    ∀ i k, num (id ++ x) (16 + i) k = num x i k :=
  ⟨List.take_left' h, fun k => by rw [← h, List.drop_length_add_append], fun i k => by rw [num, num, ← h, part_skip]⟩
omit [Shake] in
theorem H_len (G : Link) (tag parts k) : (G.H φ tag parts k).length = k := by simp [Link.H, Mldsa.read]
omit [Shake] in
theorem F_len (key p c l) {k : ℕ} (h : k ≤ 136) : (φ.F key p c l k).length = k := by
  rw [Fns.F, List.length_take, List.length_ofFn]; omega
theorem score_ok (f : s.g.τ.form = .three) (hp : a.p < 3) (hc : a.counter = 0) (hk : 1 ≤ a.kits.length) {d1 : Bytes} (hd : d1.length = 64) (mu x)
    (picks : ∀ coin : Bytes, coin.length = 96 → (pick φ s.g mu x.w coin d1 0).isSome) : ∃ b a' l r,
    a'.id = a.id ∧ l.id = nameOf d1 ∧ l.pool = a.id ∧ l.last = .tested ∧ l.stage.places = [0] ∧
    Keeper.score φ ⟨s, [a], [], [], [⟨nameOf d1, a.id, d1, mu, 0, [x], .listed, [], d1, 0, .new d1, .new⟩], n⟩ b =
      (⟨s, [a'], [], [], [l], n⟩, .ok r) := by
  let v (G : ℕ) := let L := a.links[if G = a.p then 0 else 1]!
    xor (half φ L d1 a.places[G]!) (half φ L d1 a.places[(G + 1) % 3]!)
  have lv (G) : (v G).length = 32 := by simp [v, xor_length, half, H_len]
  have lc : (upTo 3 v).flatten.length = 96 := by simp [upTo, List.range_succ, lv]
  have tc : a.TrueCoin φ d1 (upTo 3 v).flatten := fun m hm => by
    dsimp only
    rw [part_upTo (fun i _ => lv i) (Nat.mod_lt _ (by decide))]
    interval_cases m
    · simp only [v, if_pos (show (a.p + 2 * 0) % 3 = a.p by omega)]
    · simp only [v, if_neg (show ¬ (a.p + 2 * 1) % 3 = a.p by omega)]
  obtain ⟨pk, e⟩ := Option.isSome_iff_exists.1 (picks _ lc)
  generalize (upTo 3 v).flatten = coin at lc tc e
  have li : (nameOf d1).length = 16 := by simp [nameOf, hd]
  obtain ⟨r1, r2, r3⟩ := reads li ([1, 0, 0] ++ coin)
  refine ⟨nameOf d1 ++ ([1, 0, 0] ++ coin), ?_⟩
  unfold Keeper.score Keeper.onList
  rw [if_neg (by simp [li])]
  simp only [r1, r2 3, r3 0, r3 1, takeOut, List.find?_cons, decide_true, Option.map_some, List.eraseP_cons, cond_true, found, step_ok,
    List.getElem!_cons_zero, Listing.reopen, show ([1, 0, 0] ++ coin).drop 3 = coin from rfl, show num ([1, 0, 0] ++ coin) 0 1 = 1 from rfl,
    show num ([1, 0, 0] ++ coin) 1 2 = 0 from rfl]
  rw [need_pos (by simp [li]; omega), step_ok, need_pos ⟨f, by decide⟩, step_ok, if_neg (by decide), need_pos lc, step_ok, need_pos tc, step_ok,
    step_pure, step_ok, need_pos (by simp [hc, hk]), step_ok, step_pure]
  refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, rfl⟩
  exacts [rfl, rfl, rfl, rfl, by simp [enter, Listing.pick, e]]
omit [Shake] in
theorem release_ok (f : s.g.τ.form = .three) (hb : (s.g.τ.row.bits + 7) / 8 = 1) {l : Listing} (li : l.id.length = 16)
    (hl : l.pool = a.id ∧ l.last = .tested ∧ l.stage.places = [0]) : ∃ b l' r, l'.id = l.id ∧ l'.last = .released ∧ l'.stage.sealed.length = 32 ∧
    Keeper.release φ ⟨s, [a], [], [], [l], n⟩ b = (⟨s, [a], [], [], [l'], n⟩, .ok r) := by
  obtain ⟨r1, r2, r3⟩ := reads li [1, 0]
  refine ⟨l.id ++ [1, 0], ?_⟩
  unfold Keeper.release Keeper.onList
  rw [if_neg (by simp [li])]
  simp only [r1, r2 1, r3 0, takeOut, List.find?_cons, decide_true, Option.map_some, List.eraseP_cons, cond_true, hl.1, found, step_ok,
    List.getElem!_cons_zero, show num [1, 0] 0 1 = 1 from rfl, Stage.claim, hl.2.2]
  rw [need_pos (by simp [li]), step_ok, need_pos ⟨f, hl.2.1, by decide, by decide⟩, step_ok,
    need_pos ⟨by simp [hb], fun e _ => bitAt_zeros 1 e⟩, step_ok, step_pure, step_ok, step_pure]
  refine ⟨_, _, ?_, ?_, ?_, rfl⟩
  exacts [rfl, rfl, by simp [xor_length, Signer.sealKey, F_len]]
omit [Shake] in
theorem reclaim_ok {l : Listing} (li : l.id.length = 16) (hl : l.last = .released ∧ l.stage.sealed.length = 32) : ∃ b K,
    Keeper.reclaim ⟨s, [a], [], [], [l], n⟩ b = (K, .ok ()) := by
  obtain ⟨r1, r2, -⟩ := reads li l.stage.sealed
  refine ⟨l.id ++ l.stage.sealed, ?_⟩
  unfold Keeper.reclaim Keeper.onList
  rw [if_neg (by simp [li])]
  simp only [r1, r2 0, takeOut, List.find?_cons, decide_true, Option.map_some]
  rw [need_pos (by simp [li, hl.2]), step_ok, need_pos hl.1, step_ok, need_pos (by simp), step_ok, step_pure]
  exact ⟨_, rfl⟩
/-- The coin that passes (L4) at a party of two pairs. -/
def coinOf (s : Signer) (a : Pool) (d1 : Bytes) : Bytes :=
  let G := a.links[0]!; let own := 2 * (a.p / 2); let far (k : ℕ) := G.H φ "link" [le 2 a.places[k - own]!] 32
  xor (xor (xor (half φ G d1 a.places[own]!) (half φ G d1 a.places[own + 1]!)) (across φ s.g.τ.form (far 2) d1)) (across φ s.g.τ.form (far 3) d1)
theorem flags_ok (hp : a.p < 4) (hl : a.link.isSome) {d1 v : Bytes} (hd : d1.length = 64) (hv : coinOf φ s a d1 = v) (mu k x)
    (picks : ∀ coin : Bytes, coin.length = 64 → (pick φ s.g mu x.w coin d1 0).isSome)
    (flag : ∀ c, Rime.accept (64 * s.g.τ.row.V) 1 s.g.τ.row.lnMZ c a.shares[0]! (x.drawn[0]!).y (x.drawn[0]!).coins) : ∃ l y r,
    l.id = nameOf d1 ∧ l.pool = a.id ∧ l.chain.places = [y] ∧ y.k = 0 ∧ y.sent ∧ y.flag ∧ y.shown.length = 32 ∧
    Keeper.flags φ ⟨s, [a], [], [], [⟨nameOf d1, a.id, d1, mu, k, [x], .listed, [], d1, 0, .new d1, .new⟩], n⟩
      (nameOf d1 ++ ([0, 1] ++ (v ++ v))) = (⟨s, [a], [], [], [l], n⟩, .ok r) := by
  have lv : v.length = 32 := by simp [← hv, coinOf, xor_length, half, across, H_len, Fns.H, Mldsa.read]
  obtain ⟨pk, e⟩ := Option.isSome_iff_exists.1 (picks (v ++ v) (by simp [lv]))
  obtain ⟨lk, el⟩ := Option.isSome_iff_exists.1 hl
  have li : (nameOf d1).length = 16 := by simp [nameOf, hd]
  obtain ⟨r1, r2, r3⟩ := reads li ([0, 1] ++ (v ++ v))
  have pv : part (v ++ v) (16 * (2 * (a.p / 2))) 32 = v := by
    rcases (show a.p / 2 = 0 ∨ a.p / 2 = 1 by omega) with z | z <;> rw [z]
    · rw [part_head _ _ (by omega)]; exact part_all _ lv.symm
    · rw [show 16 * (2 * 1) = v.length + 0 by omega, part_skip]; exact part_all _ lv.symm
  unfold Keeper.flags Keeper.onList
  rw [if_neg (by simp [li])]
  simp only [r1, r2 2, r3 0, r3 1, takeOut, List.find?_cons, decide_true, Option.map_some, List.eraseP_cons, cond_true, found, step_ok,
    List.getElem!_cons_zero, el, must, if_true, openChain, show ([0, 1] ++ (v ++ v)).drop 2 = v ++ v from rfl,
    show num ([0, 1] ++ (v ++ v)) 0 1 = 0 from rfl, show num ([0, 1] ++ (v ++ v)) 1 1 = 1 from rfl, pv]
  rw [need_pos (by simp [li, lv]), step_ok, need_pos (by simp), step_ok, need_pos (by exact hv), step_ok, step_pure, step_ok, step_pure]
  simp only [bodies, List.range'_one, List.filterMap_cons, List.filterMap_nil, Listing.pick, List.getElem!_cons_zero, e,
    Option.map_some, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, walk, flagAt, flag]
  refine ⟨_, ?y, _, ?_, ?_, ?e, ?_, ?_, ?_, ?_, rfl⟩
  case e => exact rfl
  exacts [rfl, rfl, rfl, by simp; omega, rfl, by simp [showing, Fns.H, Mldsa.read]]
omit [Shake] in
theorem call_ok {l : Listing} {y : Body} (li : l.id.length = 16) (hl : l.pool = a.id ∧ l.chain.places = [y])
    (hy : y.k = 0 ∧ y.sent ∧ y.flag ∧ y.shown.length = 32) : ∃ b K r, Keeper.call ⟨s, [a], [], [], [l], n⟩ b = (K, .ok r) := by
  obtain ⟨r1, r2, r3⟩ := reads li ([0] ++ y.shown)
  refine ⟨l.id ++ ([0] ++ y.shown), ?_⟩
  unfold Keeper.call Keeper.onList
  rw [if_neg (by simp [li])]
  simp only [r1, r2 1, r3 0, takeOut, List.find?_cons, decide_true, Option.map_some, List.eraseP_cons, cond_true, hl.1, hl.2, found, step_ok,
    show num ([0] ++ y.shown) 0 1 = 0 from rfl, hy.1, must]
  rw [need_pos (by simp [li, hy.2.2.2]), step_ok, need_pos ⟨hy.2.1, rfl, hy.2.2.1⟩, step_ok, step_pure]
  exact ⟨_, _, rfl⟩
end Refine.Ogive.Play.Lives
