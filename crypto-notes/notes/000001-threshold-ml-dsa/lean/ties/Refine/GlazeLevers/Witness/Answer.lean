import Refine.GlazeLevers.Proof.Rules.Marks
import Refine.GlazeSamples.Proof.Joins
import Refine.GlazeLasting.Proof.Store.Returns
/-! # An Answer passes its tests -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite frame hashed Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Glaze (Hash)
open GlazeJoined (Setting verified cut)

/-- The premises of Cleared, and those of the last clause of Gated but for the state of pool, block and load, are met at 2 of 2 on the text of Check, with a proof that holds (v = false) or fails (v = true),
where the draws of the statement end and the node is the listed one. -/
theorem passes (v : Bool) (H : Hash) (O₀ : GlazeSamples.Prover.Fns) (x : O₀.Read) (Γ : Setting) (p : Pool) (l : Loaded) (σ : Sess) (w : Weighed) (k : GlazeSamples.Check.Call) (toss v₀ s) (b : ℕ) (h listed : Bytes)
    (hT : Γ.T = 2) (hs : p.run.ask.set = [0, 1]) (h0 : p.run.place = 0) (hσ : p.run.session = some σ) (es : σ.pairs.set = [0, 1]) (e0 : σ.pairs.place = 0)
    (ad : σ.admitted l = .ok ()) (ht : p.toss = .ok toss) (rd₀ : p.run.ofBlock b = .ok v₀) (st : p.statement H Γ toss v₀.2 b w.called 1 w.view.links[1]! = some s) (lh : h.length = 12)
    (ll : listed.length = p.run.ask.listed Γ.per) (ko : k.own = []) (kd : k.due = [])
    (node : nodeOf s.context (GlazeJoined.climb (GlazeJoined.leafNode H 48 s.context) (O₀.leaf x) w.called.attempt (cut 48 (Glaze.depth Γ.per) listed)) = p.run.kept 1 b) :
    ∃ m t write l', p.Passes H { O₀ with read := fun _ _ _ _ _ => some (some x), fails := fun _ _ _ _ => some v } Check.text Γ l b m w k t write l' ∧
      12 + (p.run.size - 1) * 179 + (Γ.T - 1) * p.run.ask.listed Γ.per ≤ m.length ∧ m.take 12 = h ∧ t.failed = v ∧ (v = false → Check.accept σ l t = .ok ()) := by
  have sz : p.run.size = 2 := by simp [Pool.Run.size, hs]
  have pl : verified p.run.place p.run.size Γ.T = [1] := by simp [verified, sz, hT, h0]
  have ot : σ.others = [1] := by simp [Sess.others, Sess.size, es, e0]; rfl
  have pa : σ.partners = [1] := by simp [Sess.partners, ot, es]
  let z := packZ (List.replicate 5 0)
  let hash := hashed k.cx 1 σ.pairs.party z ((k.sums ((k.keys.drop (10 * 0)).take 10) σ.weights[1]! (l.partner 1).keys.joined).mapIdx fun i y => y - (l.partner 1).digit * (List.replicate 5 (0 : ZQ))[i]!)
  let tag := σ.pairs.tag 1 false 12 k.cx (z ++ hash)
  let hand := σ.pairs.tag 1 false 13 (O₀.context x) []
  have lz : z.length = 83 := by simp [z, packZ]
  have lhash : hash.length = 64 := GlazeSamples.Check.hashed_length ..
  have ltag : tag.length = 32 := by simp [tag, Pairs.tag, Mldsa.read]
  have lhand : hand.length = 32 := by simp [hand, Pairs.tag, Mldsa.read]
  have lc : (z ++ hash ++ tag).length = 179 := by simp [lz, lhash, ltag]
  have d1 : (h ++ ((z ++ hash ++ tag) ++ (listed ++ frame hand))).drop (12 + (p.run.size - 1) * 179) = listed ++ frame hand := by
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, lh, lc, sz])]
  have d2 : ((h ++ ((z ++ hash ++ tag) ++ (listed ++ frame hand))).drop 12).take ((p.run.size - 1) * 179) = z ++ hash ++ tag := by
    rw [List.drop_left' lh, List.take_left' (by rw [lc, sz])]
  have up : unpackZ 5 z = some (List.replicate 5 0) := GlazeLasting.Store.unpack_pack (by simp)
  have t1 : (z ++ hash ++ tag).take 83 = z := by rw [List.append_assoc, List.take_left' lz]
  have t2 : ((z ++ hash ++ tag).drop 83).take 64 = hash := by rw [List.append_assoc, List.drop_left' lz, List.take_left' lhash]
  have hd : (σ.pairs.handed 1 12 k.cx (z ++ hash ++ tag)).isSome := by
    have a : (z ++ hash ++ tag).length - 32 = (z ++ hash).length := by simp [lz, lhash, ltag]
    simp only [Pairs.handed, a, List.take_left, List.drop_left]
    rw [if_pos ⟨by omega, rfl⟩]; rfl
  have ct : cut 179 1 (z ++ hash ++ tag) = [z ++ hash ++ tag] := by simp only [cut, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, List.drop_zero, ← lc, List.take_length]
  have rd : Check.read σ l k (z ++ hash ++ tag) = .ok ⟨k, [(List.replicate 5 0, z, hash)]⟩ := by
    simp only [Check.read, ad, Sess.read, ot, List.length_singleton, lc, ct, need, bind, Except.bind, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, if_true, Nat.lt_one_iff, forall_eq,
      List.getElem!_cons_zero, hd, List.mem_singleton, t1, up, Option.isSome_some, List.map_cons, List.map_nil, t2, Option.getD_some]
    rfl
  have nf : ¬ Check.Fails σ l ⟨k, [(List.replicate 5 0, z, hash)]⟩ 0 := by
    simp only [Check.Fails, pa, ot, List.getElem!_cons_zero, ne_eq, not_not]; rfl
  have ts : Check.test σ l ⟨k, [(List.replicate 5 0, z, hash)]⟩ [v] = .ok (⟨[], [], v⟩, l.mark [1] [v]) := by
    simp only [Check.test, ad, need, pa, List.length_singleton, if_true, bind, Except.bind, ko, kd]
    have nf' : ¬ Check.Fails σ l ⟨k, [([0, 0, 0, 0, 0], z, hash)]⟩ 0 := nf
    cases v <;> simp [nf', pure, Except.pure]
  refine ⟨h ++ ((z ++ hash ++ tag) ++ (listed ++ frame hand)), ⟨[], [], v⟩, _, _, ⟨[x], ⟨[hand], ?_, ?_⟩, σ, hσ, _, [v], (congrArg (Check.read σ l k) d2).trans rd, ?_, ts⟩, ?_, List.take_left' lh, rfl, ?_⟩
  · simp only [pl, d1, List.length_singleton, Nat.one_mul, List.drop_left' ll]
    simpa using GlazeSamples.Desk.Meet.framed_frames [hand] (by simp [lhand])
  · simp only [pl, d1, List.length_singleton, cut, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, List.drop_zero, List.take_left' ll, List.zip_cons_cons, List.zip_nil_right]
    refine .cons ?_ .nil
    have step {α β : Type} {x : GlazeLasting.Sign.Run α} {a} {f : α → GlazeLasting.Sign.Run β} (h : x.run = some (.ok a)) : (x >>= f).run = (f a).run := by
      show (x.run >>= _) = _
      rw [h]; rfl
    have hh : (σ.pairs.handed 1 13 (O₀.context x) hand).isSome := by
      simp only [Pairs.handed, lhand, Nat.sub_self, List.take_zero, List.drop_zero]
      rw [if_pos ⟨le_rfl, rfl⟩]; rfl
    simp only [Pool.reading]
    refine (step (a := toss) (by rw [ht]; rfl)).trans ((step (a := v₀) (by rw [rd₀]; rfl)).trans ((step (a := s) (by rw [st]; rfl)).trans ((step (a := ()) (by rw [need, if_pos lhand.ge]; rfl)).trans
      ((step rfl).trans ((step rfl).trans ((step (a := ()) (by rw [need, if_pos node]; rfl)).trans ((step (a := σ) (by rw [hσ]; rfl)).trans
      ((step (a := ()) (by rw [need, if_pos hh]; rfl)).trans rfl))))))))
  · rw [pl]; simp [Pool.verdicts, sz, h0]
  · simp only [List.length_append, lh, lc, ll, sz, hT]; omega
  · rintro rfl
    simp [Check.accept, Sess.passed, ad, need, bind, Except.bind]
end Refine.GlazeLevers.Sign
