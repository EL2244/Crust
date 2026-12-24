import Refine.OgiveGame.Proof.Flags.Start
import Refine.OgiveGame.Proof.Frame
/-! # The bodies of one request -/
noncomputable section
namespace Refine.Ogive.Play.Flags
open Classical Common Function
open Common.Hop (eval eval_bind eval_pure eval_map)
open _root_.Ogive (Hash Key Listed pack20 picks stream eval_stream)
open _root_.Ogive.Pairs (groupOf seat taken partOf tested filled)
variable {slots : Bool} {Y : Pairs.Setup slots} {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y} {x : Pool} {pid : Hash} {P : Held Y}
  (hP : PoolIs W i x pid P) {l : Listing} {all : List _root_.Ogive.Attempt} (ha : List.Forall₂ (AttemptIs W i K k) l.attempts all)
  (hs : ∀ a ∈ l.attempts, a.set = seats P.S)
include hP ha hs in
/-- The flag and the part of the response at a place. -/
theorem placed {j : ℕ} {y} (h : all[j]? = some y) (c) :
    flagAt (Y.group W.a W.t) x l j c = (eval W.g (tested P.S W.a.2 W.s (groupOf P.p) y c)).1 ∧
    responsePart x l j c = bits (pack20 (partOf P.p (eval W.g (tested P.S W.a.2 W.s (groupOf P.p) y c)).2)) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have lt' : j < l.attempts.length := ha.length_eq ▸ lt
  obtain ⟨Q, ⟨-, x', -, -, hQ⟩, set, -, -, -, -, toss, dr⟩ := ha.get lt' lt
  have eS : Q.S = P.S := seats_inj W.fit hQ.set.1 hP.set.1 (set.symm.trans (hs _ (List.getElem_mem lt')))
  have ep : Q.p = P.p := seated_injective hP.set.1 (by rw [hP.set.2.2.2.2, ← eS, hQ.set.2.2.2.2])
  simp only [DrawnIs, own, eS, ep, List.get_eq_getElem] at dr toss
  obtain ⟨d, rest, ⟨ny, -, co⟩, nil, e⟩ := List.forall₂_cons_right_iff.1 dr
  have e0 : (l.attempts[j]!).drawn[0]! = d := by rw [getElem!_pos l.attempts j lt', e]; rfl
  have sh : x.shares[0]! = Rime.scaled (W.s (groupOf P.p)) := by rw [hP.more.1]; rfl
  simp only [flagAt, responsePart, e0, sh, tested, eval_bind, eval_pure, toss, ny, Option.getD_some, co nofun, hP.set.2.2.2.1, respond_part,
    pack_twenty]
  exact ⟨rfl, trivial⟩
/-- The list after the test of its coin. -/
structure Started (W : World Y) (pid : Hash) (P : Held Y) (all : List _root_.Ogive.Attempt) (l : Listing)
    (c : Ogive.Pairs.Chain) : Prop where
  (coin : l.coin = joined c.coin) (opened : l.opened = bits c.d) (ch : l.chain.ch = bits c.ch)
  far : l.chain.far = [bits (eval W.g (Ogive.Pairs.link pid P.S (seat (groupOf P.p + 1) 0))),
    bits (eval W.g (Ogive.Pairs.link pid P.S (seat (groupOf P.p + 1) 1)))]
  kept : Keeps all l.chain.places c.kept
theorem same_sums {xs ys} (h : List.Forall₂ (AttemptIs W i K k) xs ys) : xs.map (·.w) = ys.map (·.w) := by
  induction h with
  | nil => rfl
  | cons h _ ih => obtain ⟨_, -, -, -, -, -, e, -⟩ := h; rw [List.map_cons, List.map_cons, e, ih]
theorem found_up (F : ℕ → Option Pick) (a m : ℕ) : let ps := (List.range' a m).filterMap fun j => (F j).map (j, ·)
    (ps.map (·.1)).Pairwise (· < ·) ∧ ps.length ≤ m ∧ ∀ u ∈ ps, a ≤ u.1 := by
  refine ⟨?_, (List.length_filterMap_le ..).trans (by simp), fun u hu => ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.filterMap _ (fun u v h b hb b' hb' => ?_) (List.pairwise_lt_range' (s := a) (n := m))
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb'
    exact h
  · obtain ⟨j, hj, e⟩ := List.mem_filterMap.1 hu
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (List.mem_range'_1.1 hj).1
theorem bodies_is [S : Shake] (hS : S = shake W.g) {φ : Fns} {n : ℕ} (R : Reads φ n W.g) (hP : PoolIs W i x pid P) {z : Key}
    (hz : P.more.string = some z) {L : Listed Ogive.Pairs.After} (ha : List.Forall₂ (AttemptIs W i K k) l.attempts L.places)
    (hs : ∀ a ∈ l.attempts, a.set = seats P.S) {d : Hash} (hd : l.d1 = bits d) (hmu : l.mu = L.mu) (hw : l.slots ≤ 8) {m : ℕ}
    (hm : l.done + m ≤ L.places.length) (len : L.places.length ≤ 64) (old : ∀ b ∈ l.chain.places, b.k < l.done) {c} (st : Started W pid P L.places l c) :
    let ps := eval W.g (picks W.a.2 W.t d L c.coin l.done m)
    let y := bodies φ (Y.group W.a W.t) x (bits (eval W.g (taken pid P.S P.p z))) l m
    let r := eval W.g (Ogive.Pairs.bodies pid P.S P.p z l.slots (fun y => tested P.S W.a.2 W.s (groupOf P.p) y.2.1 y.2.2.c) ps 0 0
      (eval W.g (filled pid P.S P.p z c.d ps.length l.slots)) c)
    y.1.chain.places.length = l.chain.places.length + ps.length ∧ (l.slots = 0 ∨ n = ps.length →
      y.2 = bodyBytes ps.length l.slots r.1 ∧ Started W pid P L.places y.1 r.2 ∧ r.2.coin = c.coin) := by
  intro ps y r
  have hw' := same_sums ha
  have pk := picks_is W.a W.t R hS hd st.coin hmu hw' hm (by omega)
  obtain ⟨up, few, from'⟩ := found_up (l.pick φ (Y.group W.a W.t)) l.done m
  simp only [y, bodies]
  generalize (List.range' l.done m).filterMap _ = qs at pk up few from' ⊢
  have e : qs.length = ps.length := pk.length_eq
  refine ⟨by rw [walk_len, List.length_zipIdx, e], fun hn => ?_⟩
  have pl : List.Forall₂ (Placed W.g (Y.group W.a W.t) x l P.p L.places fun y => tested P.S W.a.2 W.s (groupOf P.p) y.2.1 y.2.2.c) qs ps :=
    pk.imp fun u v ⟨a, b, c⟩ => ⟨a, by have := (List.getElem?_eq_some_iff.1 c).1; omega, b, c, by rw [a, b.2.1]; exact placed hP ha hs c _⟩
  have hi : x.i = P.S P.p + 1 := by rw [hP.names.2.1, hP.set.2.2.2.2]
  have ht : x.taken = bits z := by rw [hP.more.2.2.2.2, hz]; rfl
  have fill : Out qs.length l.slots (if l.slots = 0 then zeros ((qs.length + 7) / 8 + 32 * qs.length + 1600 * l.slots) else
      x.links[0]!.H φ "fill" [l.opened, Rust.le 2 x.i, x.taken] ((qs.length + 7) / 8 + 32 * qs.length + 1600 * l.slots))
      (eval W.g (filled pid P.S P.p z c.d ps.length l.slots)) := by
    unfold filled
    split
    · rename_i h0; rw [h0]; exact out_zero _
    · rename_i h0
      obtain rfl : n = qs.length := e ▸ hn.resolve_left h0
      rw [eval_map, ← e, link_zero W hP, eval_stream, st.opened, hi, ht]
      exact (Out.of_bytes (by omega) hw (R.1 (.stream _ pid _ (.fill c.d (P.S P.p) z)) (by omega) _ hw)).under
  obtain ⟨o, ch, kp, co, dd⟩ := walk_bodies W.g φ n R _ rfl x l pid P.S P.p z c.d hi ht st.opened st.far L.places _ qs.length pl 0
    ⟨_, 0, l.chain.ch, l.chain.places⟩ _ c (Nat.zero_add _) up (fun b hb u hu => (old b hb).trans_le (from' u hu)) fill st.ch rfl st.kept
  exact ⟨e ▸ o.bytes (by omega) hw, ⟨st.coin.trans (congrArg joined co.symm), st.opened.trans (congrArg bits dd.symm), ch, st.far, kp⟩, co⟩
end Refine.Ogive.Play.Flags
