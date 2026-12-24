import Refine.OgiveGame.Proof.Release.Reclaim
import Refine.OgiveGame.Proof.Bytes
/-! # Call -/
noncomputable section
namespace Refine.Ogive.Play.Release
open Classical Function Common
open Common.Hop
open Rust (le)
open _root_.Ogive (Hash Key)
open Single

/-- The nonces of a listed attempt, read under the pool of its list. -/
theorem nonces {f : Shape} {Y : Setup f} {W : World Y} {i T k x pid P} (p : PoolIs W i x pid P) {xs ys} (h : List.Forall₂ (AttemptIs W i T k) xs ys)
    (set : ∀ x ∈ xs, x.set = seats P.S) {m : ℕ} {y} (e : ys[m]? = some y) :
    List.Forall₂ (fun d e => eval W.g (_root_.Ogive.nonce W.a.2 y.pid P.S y.toss y.j e) = some d.y) (xs[m]!).drawn (own f P.p) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have lt' : m < xs.length := h.length_eq ▸ lt
  obtain ⟨P', ⟨-, x', -, -, p'⟩, s, -, -, -, -, toss, d⟩ := List.forall₂_iff_get.1 h |>.2 m lt' lt
  simp only [List.get_eq_getElem] at s toss d p'
  have eS : P'.S = P.S := seats_inj W.fit p'.set.1 p.set.1 (s.symm.trans (set _ (List.getElem_mem lt')))
  have ep : P'.p = P.p := seated_injective p.set.1 (by rw [p.set.2.2.2.2, ← eS, p'.set.2.2.2.2])
  rw [getElem!_pos xs m lt', toss, ← eS, ← ep]
  exact d.imp fun _ _ a => a.1

namespace Pairs
open Play.Pairs
variable {slots : Bool} {Y : Play.Pairs.Setup slots}
theorem ends {K : Calls Y} {g a fit drawn s n σ i} (R : Rel K g a fit drawn s n σ) (r : Request) {z o T σ'}
    (hr : opened (s.keepers i) s.attempts r = s.attempts)
    (ey : @Request.run (shake g) (K.φ g) (s.keepers i) r = (o, T)) (ez : z = ((o, bare T), σ'))
    (h : σ' = σ ∧ Holds R.world i T (σ.keepers i) ∨ ∃ k, σ' = { σ with keepers := update σ.keepers i k } ∧ Holds R.world i T k) :
    let y := @Request.run (shake g) (K.φ g) (s.keepers i) r
    let used := if y.1.isSome then opened (s.keepers i) s.attempts r else s.attempts
    z.1.1 = y.1 ∧ Rel K g a fit drawn
      { s with keepers := update s.keepers i y.2, log := (r.answered y).map (i, ·) ++ s.log, attempts := used }
      { n with keepers := update n.keepers i z.1.2, attempts := used } z.2 := by
  subst ez
  rcases h with ⟨rfl, h⟩ | ⟨k, rfl, h⟩
  · exact ⟨by rw [ey], R.still r (R.used hr _) (by rw [ey]) (by rwa [ey])⟩
  · exact ⟨by rw [ey], R.at r (R.used hr _) (by rw [ey]) (by rwa [ey])⟩
def callStep (b : Bytes) (K : Keeper) (l : Listing) : Step (Keeper × Bytes) := do
  let x := K.pools[← K.pool l.pool]!
  need (b.length = 49) .malformed
  let k := num b 16 1
  let y ← must .refused (l.chain.places.find? (·.k = k))
  need (y.sent ∧ y.shown = b.drop 17 ∧ y.flag) .nobody
  pure ({ K with free := K.free ++ l.attempts.drop (k + 1) }, if l.slots = 0 then responsePart x l k y.pick.c else [])
variable {i : Y.Party} {W : World Y} {T : Keeper} {k : Kept Y} {l : Listing} {rest : List Listing} {b : Bytes}
theorem call_step (h : Holds W i T k) (t : Tidy T) {id} (e : takeOut T.lists (·.id = id) = some (l, rest)) (hb : 16 ≤ b.length) {m : ℕ} {v : Key}
    (hm : m < 2 ^ 8) (hv : b.drop 16 = le 1 m ++ bits v) :
    let r := eval W.g (Ogive.Pairs.call W.a.2 W.s k (hashOf l.d1) m v)
    (r.1 = none ∧ (∀ y, callStep b { T with lists := rest } l ≠ .ok y) ∧ Holds W i { T with lists := rest } r.2) ∨
    ∃ z, r.1 = some z ∧ let T' := { T with lists := rest, free := T.free ++ l.attempts.drop (m + 1) }
      callStep b { T with lists := rest } l = .ok (T', z.elim [] (pack 20 <| vals ·)) ∧ Holds W i T' r.2 := by
  obtain ⟨mem, sub, ne, -⟩ := taken t e
  obtain ⟨d, L, P, e1, e2, e3, has, -, -, -, att, set, w, sl, -, more⟩ := h.lists l mem
  have gone := rest_holds h sub (d := d) (fun y my => e2 ▸ ne y my) none
  have len : b.length = 49 := by
    have := congrArg List.length hv; rw [List.length_drop, List.length_append, bits_length, Rust.le_length] at this; omega
  obtain ⟨hk, hd⟩ := head_byte hm hv
  obtain ⟨q, eq⟩ := has.found
  have p := has.at t.base.ids eq
  have eq' : ({ T with lists := rest } : Keeper).pool l.pool = .ok q := eq
  have text (y) : callStep b { T with lists := rest } l = .ok y ↔ ∃ u ∈ l.chain.places.find? (·.k = m), (u.sent ∧ u.shown = bits v ∧ u.flag) ∧
      ({ T with lists := rest, free := T.free ++ l.attempts.drop (m + 1) }, if l.slots = 0 then responsePart T.pools[q]! l m u.pick.c else []) = y := by
    simp only [callStep, eq', bind_ok, need_ok, must_ok, pure_ok, len, hk, hd, Except.ok.injEq, exists_eq_left', exists_const, true_and, Option.mem_def]
  rw [e1, hashOf_bits]
  simp only [Ogive.Pairs.call, Scores.ev_orElse, eval_optionBind, Scores.ev_need, Scores.ev_test, Scores.ev_up, e3, has.1,
    Option.bind_some, eval_optionPure]
  cases c : L.more.chain with
  | none =>
    rw [c] at more
    exact .inl ⟨rfl, fun y k => (by obtain ⟨u, f, -⟩ := (text y).1 k; rw [more.2.2] at f; cases f), gone⟩
  | some ch =>
    rw [c] at more
    obtain ⟨last, -, -, -, -, -, kept⟩ := more
    have kept := kept m
    rw [Option.bind_some]
    generalize ch.kept m = y, f : l.chain.places.find? (·.k = m) = u at kept text
    cases kept with
    | none => exact .inl ⟨rfl, fun y k => (by obtain ⟨u, f, -⟩ := (text y).1 k; cases f), gone⟩
    | some rel =>
      rename_i u y
      obtain ⟨r1, r2, r3, r4, r5⟩ := rel
      rw [Option.bind_some]
      by_cases ok : y.sent ∧ v = y.shown ∧ y.flag
      swap
      · refine .inl ⟨by rw [if_neg ok]; rfl, fun z k => ok ?_, by rw [if_neg ok]; exact gone⟩
        obtain ⟨_, ⟨⟩, a, -⟩ := (text z).1 k
        exact ⟨r3 ▸ a.1, bits_inj (a.2.1.symm.trans r1), r2 ▸ a.2.2⟩
      rw [if_pos ok]
      refine .inr ⟨_, rfl, (text _).2 ⟨u, rfl, ⟨r3 ▸ ok.1, by rw [r1, ok.2.1], r2 ▸ ok.2.2⟩, ?_⟩,
        release_holds gone (List.forall₂_drop _ att) (apart t mem (by
          rw [ids_open (by rw [last]; simp)]; exact (List.drop_sublist ..).map _))⟩
      congr 1
      cases slots with
      | true => rw [if_neg (by have := sl.1; omega)]; rfl
      | false =>
        have dr := nonces p att set r5
        obtain ⟨d0, ds, n0, -, e0⟩ := List.forall₂_cons_right_iff.1 dr
        rw [if_pos (show l.slots = 0 from sl), responsePart, e0, p.more.1, p.set.2.2.2.1, respond_vals, r4.2.1]
        simp only [Ogive.Pairs.tested, eval_bind, eval_pure, n0, Option.getD_some, Option.elim, Bool.false_eq_true, if_false, ← part_vals]
        simp [AllLive.shift, Rime.scaled]

theorem same_call (b : Bytes) : Play.Pairs.Same (.call b) := by
  intro slots Y K g a x fit drawn s n σ i R hi next _ z
  have h := R.holds i hi
  have t := R.tidy i
  have ey {r} (p : (s.keepers i).onList b (callStep b) = r) : @Request.run (shake g) (K.φ g) (s.keepers i) (.call b) = said r := congrArg said p
  have ez : z = eval g ((after a n.t i (bare (s.keepers i)) (.call b)).serve (handler a x) σ) := by rw [← R.notes i]; rfl
  simp only [after] at ez
  rcases both_split Bytes (Listing × ℕ × Key) (s.keepers i) b with ⟨p, q⟩ | ⟨hb, l, rest, e, p, q⟩
  · obtain ⟨w, p⟩ := p (callStep b)
    obtain ⟨w', q⟩ := q _
    exact ends R _ rfl (ey p) (by rw [ez, q]; rfl) (.inl ⟨rfl, h⟩)
  replace p := p (callStep b)
  rw [q] at ez
  cases c : anyOf fun r : ℕ × Key => r.1 < 2 ^ 8 ∧ b.drop 16 = le 1 r.1 ++ bits r.2 with
  | none =>
    obtain ⟨w, p'⟩ := refuses (left := { s.keepers i with lists := rest }) (z := callStep b { s.keepers i with lists := rest } l) fun y k => by
      simp only [callStep, bind_ok, need_ok] at k
      obtain ⟨-, -, -, len, -⟩ := k
      obtain ⟨v, hv⟩ := bits_of (b := b.drop 17) (n := 256) (by rw [List.length_drop]; omega)
      exact anyOf_none c (num b 16 1, v) (hv ▸ split_byte (by omega))
    exact ends R _ rfl (ey (p.trans p')) (by rw [ez, c]; rfl) (.inl ⟨rfl, less_holds h (taken t e).2.1⟩)
  | some mv =>
    obtain ⟨m, v⟩ := mv
    obtain ⟨hm, hv⟩ := anyOf_some (p := fun r : ℕ × Key => r.1 < 2 ^ 8 ∧ b.drop 16 = le 1 r.1 ++ bits r.2) c
    obtain ⟨_, _, _, -, -, -, hp, -⟩ := h.lists l (taken t e).1
    obtain ⟨all, key, -⟩ := R.keyed hp.found.choose_spec
    have r := ev_reply g (handler a x) (bare { s.keepers i with lists := rest }) (.call i (hashOf l.d1) m v) id
      (fun z => let N := bare { s.keepers i with lists := rest }
        (z.elim [] (pack 20 <| vals ·), { N with free := N.free ++ (bareL l).attempts.drop (m + 1) })) σ
      (move (.call i (hashOf l.d1) m v)) (ev_send ..)
    have step := call_step h t e hb hm hv
    have em : eval g (handler a x (.inr (.call i (hashOf l.d1) m v)) σ) = (fun r => (r.1, { σ with keepers := update σ.keepers i r.2 }))
        (eval g (Ogive.Pairs.call a.2 (σ.key.getD 0) (σ.keepers i) (hashOf l.d1) m v)) := by
      simp only [handler, Ogive.Pairs.answer, key, Option.elim, Option.getD_some]; exact key ▸ Play.Pairs.ev_at ..
    rw [em] at r
    rw [c] at ez
    replace ez := ez.trans r
    simp only [bare_free, id] at ez
    rcases step with ⟨u, k, hh⟩ | ⟨o, u, k, hh⟩ <;> erw [u] at ez
    · obtain ⟨w, p'⟩ := refuses (left := { s.keepers i with lists := rest }) k
      exact ends R _ rfl (ey (p.trans p')) ez (.inr ⟨_, rfl, hh⟩)
    · rw [k] at p
      exact ends R _ rfl (ey p) ez (.inr ⟨_, rfl, hh⟩)
end Pairs
end Refine.Ogive.Play.Release
