import Refine.OgiveGame.Proof.Bytes
import Refine.Ogive.Witness.Party
import Refine.Ogive.Proof.Session.Request
/-! # One keeper with one pool answers Commit, Open, Take and List, under any hashes whose draws end -/
noncomputable section
namespace Refine.Ogive.Play.Lives
open Classical Rust
open Common hiding part fixed
open Fips204 (part)
open Witness (part_skip part_head part_all field_zeros mapM_all)
variable (φ : Fns) {s : Signer} {a : Pool} {n : List Bytes}

def head (a : Pool) : Bytes := blockHead a.id 0 1
theorem id_length (h : a.pid.length = 64) : a.id.length = 16 := by simp [Pool.id, nameOf, h]
theorem head_length (h : a.pid.length = 64) : (head a).length = 19 := by simp [head, blockHead, id_length h]
theorem read_head (h : a.pid.length = 64) (x : Bytes) : readHead (head a ++ x) = (a.id, 0, 1) := by
  have l := id_length h
  have e : head a ++ x = a.id ++ ([0, 0, 1] ++ x) := by rw [head, blockHead, ← List.append_assoc, List.append_assoc a.id]; rfl
  have p (i k : ℕ) : part (a.id ++ ([0, 0, 1] ++ x)) (16 + i) k = part ([0, 0, 1] ++ x) i k := by rw [← l, part_skip]
  rw [e, readHead, num, num, List.take_left' l, p 0, p 2]
  rfl
theorem found (b f l) : Keeper.pool ⟨s, [a], b, f, l, n⟩ a.id = .ok 0 := by simp [Keeper.pool, must]
/-- The own seed of the block, and its digest. -/
def seed (s : Signer) (pid : Bytes) : Bytes :=
  φ.F (s.key s.i) TAG 0 (φ.H s.g.τ.form "token" [s.g.gid, pid, le 2 0, le 2 1, le 2 s.i]) 48
theorem commit_ok (h : a.pid.length = 64) (h0 : a.next = 0) (hJ : 1 ≤ a.J) (hd : ∀ G ∈ a.links, (draw φ s.g G a.toss 0).isSome)
    (hp : (commitment φ s.g a.pid 0 1 s.i (seed φ s a.pid)).2.isSome) : ∃ y r, a.links.mapM (draw φ s.g · a.toss 0) = some y ∧
    Keeper.commit φ ⟨s, [a], [], [], [], n⟩ (head a) = (⟨s, [{ a with next := 1 }],
      [⟨a.id, 0, 1, seed φ s a.pid, (commitment φ s.g a.pid 0 1 s.i (seed φ s a.pid)).1, [y.map (·.1)], none⟩], [], [], n⟩, .ok r) := by
  have r : readHead (head a) = (a.id, 0, 1) := by simpa using read_head h []
  have ad : Keeper.admits ⟨s, [a], [], [], [], n⟩ (head a) = .ok 0 := by
    unfold Keeper.admits
    simp only [r]
    rw [need_pos (head_length h), step_ok, found, step_ok, need_pos (by simp [h0, hJ, Keeper.load]), step_ok, step_pure]
  obtain ⟨y, hy⟩ : ∃ y, a.links.mapM (draw φ s.g · a.toss 0) = some y := by
    generalize a.links = l at hd
    induction l with
    | nil => exact ⟨_, rfl⟩
    | cons G l ih =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hd G (by simp))
      obtain ⟨y, hy⟩ := ih fun G k => hd G (by simp [k])
      exact ⟨x :: y, by simp [hx, hy]⟩
  obtain ⟨pads, e⟩ := Option.isSome_iff_exists.1 hp
  refine ⟨y, ?_⟩
  unfold Keeper.commit
  rw [seed] at e
  simp only [ad, r, List.getElem!_cons_zero, e, List.range_one, List.mapM_cons, List.mapM_nil, attempt, Nat.add_zero, hy,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, seed, true_and]
  exact ⟨_, rfl⟩
theorem dec_zeros (ρ : Row) : ∃ v, ρ.dec (zeros ρ.h) = some v := by
  have l : (zeros ρ.h).length = ρ.h := by simp [zeros]
  simp only [Row.dec, l, ne_eq, not_true, if_false]
  split
  · exact ⟨_, rfl⟩
  · rename_i e
    have d : (zeros ρ.h).drop 384 = zeros ((ρ.digitBits + 7) / 8) := by simp [zeros, Row.h, e]
    rw [d, if_pos ⟨⟨by simp [zeros], fun e _ => bitAt_zeros _ e⟩, fun m _ => by
      rw [field_zeros]; exact Nat.pow_pos (Nat.pos_of_ne_zero fun z => e (.inl z))⟩]
    exact ⟨_, rfl⟩
theorem sums_zeros (g : Group) : ∃ v, readSums g (zeros (2 * 1 * g.τ.row.h)) 1 = .ok v := by
  obtain ⟨v, hv⟩ := dec_zeros g.τ.row
  have p (m) (hm : m < 2) : part (zeros (2 * 1 * g.τ.row.h)) (g.τ.row.h * m) g.τ.row.h = zeros g.τ.row.h := by
    simp only [Fips204.part, zeros, List.drop_replicate, List.take_replicate]
    congr 1
    interval_cases m <;> omega
  unfold readSums
  rw [need_pos (by simp [zeros]), step_ok, show List.range (2 * 1) = [0, 1] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, p 0 (by decide), p 1 (by decide), hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, must,
    step_ok]
  exact ⟨_, rfl⟩
theorem open_ok (h : a.pid.length = 64) (hn : a.link = none) (sd cm d) {cms : Bytes} (hl : cms.length = 64 * a.places.length) (hc : part cms (64 * a.p) 64 = cm) :
    ∃ x lk tk v ct r, (s.g.τ.form ≠ .three → lk.isSome) ∧
    Keeper.open φ ⟨s, [a], [⟨a.id, 0, 1, sd, cm, [d], none⟩], [], [], n⟩ (head a ++ x) =
      (⟨s, [{ a with link := lk, taken := tk }], [⟨a.id, 0, 1, sd, cm, [d], some (cms, v, ct)⟩], [], [], n⟩, .ok r) := by
  obtain ⟨v, hv⟩ := sums_zeros s.g
  generalize hu : zeros (2 * 1 * s.g.τ.row.h) = u at hv
  have lu : u.length = 2 * 1 * s.g.τ.row.h := by simp [← hu, zeros]
  have lh := head_length h
  let tail : Bytes := if s.g.τ.form = .three then [] else zeros 32
  refine ⟨cms ++ (u ++ tail), ?_⟩
  have r := read_head h (cms ++ (u ++ tail))
  generalize hb : head a ++ (cms ++ (u ++ tail)) = b at r
  have c : part b 19 (64 * a.places.length) = cms := by
    rw [← hb, ← lh]
    exact (part_skip (head a) _ 0 _).trans (by rw [part_head _ _ (by omega), part_all _ hl.symm])
  have e : part b (19 + 64 * a.places.length) (2 * 1 * s.g.τ.row.h) = u := by
    rw [← hb, ← lh, ← hl, part_skip]
    exact (part_skip cms _ 0 _).trans (by rw [part_head _ _ (by omega), part_all _ lu.symm])
  have l : b.length = 19 + 64 * a.places.length + 2 * 1 * s.g.τ.row.h + tail.length := by rw [← hb]; simp [lh, hl, lu]; omega
  unfold Keeper.open Keeper.onBlock
  rw [if_neg (by omega)]
  simp only [r, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found, step_ok,
    List.getElem!_cons_zero, c, e, hv]
  rw [need_pos trivial, step_ok, need_pos (by rw [l]; simp only [tail]; split <;> simp [zeros]), step_ok, need_pos hc, step_ok,
    need_pos (by simp only [hn]; tauto), step_ok, step_pure]
  by_cases t : s.g.τ.form ≠ .three ∧ a.link = none
  · exact ⟨some _, _, _, _, _, fun _ => rfl, by rw [if_pos t]; rfl⟩
  · exact ⟨a.link, a.taken, _, _, _, fun f => Option.isSome_iff_ne_none.2 fun z => t ⟨f, z⟩, by rw [if_neg t]; rfl⟩
theorem take_ok (h : a.pid.length = 64) (sd cm d cms v ct) {sds : Bytes} (hl : sds.length = 48 * a.places.length)
    (hc : ∀ l < a.places.length, let x := commitment φ s.g a.pid 0 1 a.places[l]! (part sds (48 * l) 48)
      x.1 = part cms (64 * l) 64 ∧ x.2.isSome) : ∃ w,
    Keeper.take φ ⟨s, [a], [⟨a.id, 0, 1, sd, cm, [d], some (cms, v, ct)⟩], [], [], n⟩ (head a ++ sds) =
      (⟨s, [a], [], [⟨a.id, a.set, 0, ct, w, d⟩], [], n⟩, .ok ()) := by
  have lh := head_length h
  obtain ⟨w, hw⟩ : ∃ w, openedSums φ s.g a.pid a.places 0 1 cms v sds = .ok w := by
    unfold openedSums
    rw [Tools.mapM_ok _ (fun l => (commitment φ s.g a.pid 0 1 a.places[l]! (part sds (48 * l) 48)).2.getD []) _ fun l k => by
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (hc l k).2
      dsimp only
      rw [need_pos (hc l k).1, step_ok, e]; rfl]
    exact ⟨_, rfl⟩
  unfold Keeper.take Keeper.onBlock
  rw [if_neg (by simp [lh])]
  simp only [read_head h, takeOut, List.find?_cons, and_self, decide_true, Option.map_some, List.eraseP_cons, cond_true, found, step_ok,
    List.getElem!_cons_zero, must, List.drop_left' lh, hw]
  rw [need_pos trivial, step_ok, need_pos (by simp [lh, hl]), step_ok, step_pure]
  exact ⟨_, rfl⟩
theorem list_ok [Shake] (h : a.pid.length = 64) (ct w d) {A k : ℕ} (hS : a.set < 2 ^ 16) (hA : A < 2 ^ 16) (sub : ∀ i, has A i → has a.set i)
    (hT : size A = s.g.τ.T) (hk : if s.g.τ.form = .slots then 1 ≤ k ∧ k ≤ 8 else k = 0) (hl : s.g.τ.form = .three ∨ a.link.isSome) :
    ∃ b mu d1 r, d1.length = 64 ∧ Keeper.list φ ⟨s, [a], [], [⟨a.id, a.set, 0, ct, w, d⟩], [], n⟩ b s.g.did s.g.gid s.i a.set [] [] = (⟨s, [a], [], [],
      [⟨nameOf d1, a.id, d1, mu, k, [⟨a.id, a.set, 0, ct, w, d⟩], .listed, [], d1, 0, .new d1, .new⟩], n⟩, .ok r) := by
  have m : Names a.set (a.id, 0) ⟨a.id, a.set, 0, ct, w, d⟩ := ⟨rfl, rfl, rfl⟩
  refine ⟨listRequest a.id a.set A k [⟨a.id, 0, [], 0⟩] [] [], ?_⟩
  unfold Keeper.list
  rw [Sess.readList_request _ _ _ _ _ _ _ (id_length h) hS hA (by split at hk <;> omega) (by simp) (by simp [id_length h]) (by simp), step_ok,
    need_pos ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, step_ok]
  unfold Keeper.listed
  simp only [found, step_ok, List.getElem!_cons_zero, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, List.find?_cons, m,
    decide_true, must, step_pure, lessNamed, List.foldl_cons, List.foldl_nil, List.eraseP_cons, cond_true]
  rw [need_pos ⟨trivial, sub, hT, hk, hl⟩, step_ok, need_pos (by simp), step_ok, need_pos (by simp), step_ok]
  exact ⟨_, _, _, by simp [listDigest, Fns.H, Mldsa.read], rfl⟩
end Refine.Ogive.Play.Lives
