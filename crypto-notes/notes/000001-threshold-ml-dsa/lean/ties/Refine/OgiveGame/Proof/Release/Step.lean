import Refine.OgiveGame.Proof.Release.Call
/-! # Release, at one keeper -/
noncomputable section
namespace Refine.Ogive.Play.Release.Three
open Classical Function Common
open Common.Hop
open Rust (le)
open _root_.Ogive (Hash Key Counts Word below)
open Single

def releaseStep (φ : Fns) (b : Bytes) (K : Keeper) (l : Listing) : Step (Keeper × Bytes) := do
  let q ← K.pool l.pool
  let a := K.pools[q]!; let i := K.s.i
  need (17 ≤ b.length) .malformed
  let k := num b 16 1
  need (K.s.g.τ.form = .three ∧ l.last = .tested ∧ 1 ≤ k ∧ k ≤ l.stage.places.length) .refused
  let x ← l.stage.claim φ K.s.g.τ.row a.p (b.drop 17) (2 ^ (k - 1)) k
  let lb := φ.H .three "call" [x.d, le 2 k]
  let pb := asked φ x.pb b
  let others := partners .three a.p
  let sealed := xor (K.s.sealKey φ a.places[others[0]!]! i lb) (K.s.sealKey φ a.places[others[1]!]! i lb)
  let covered (p : ℕ) := xor (K.s.sealKey φ a.places[p]! a.places[p]! lb)
    ((a.links[if p = (a.p + 1) % 3 then 1 else 0]!).H φ "cover" [lb] 32)
  pure ({ K with lists := K.lists ++
      [{ l with last := .released, stage := { Stage.new pb with d := lb, sealed := sealed, called := x.places[k - 1]! } }] },
    pack 20 (plus P (coded φ a l (k - 1) lb) (sealing φ pb i sealed)) ++ others.flatMap covered)
variable {Y : Play.Three.Setup} {i : Y.Party} {W : World Y} {φ : Fns} {n : ℕ} (hφ : Reads φ n W.g) {s : Signer} {x : Pool} {pid : Hash} {P : Held Y}
  (hs : s.key = keyName (i + 1)) (p : PoolIs W i x pid P) (lb : Hash)
include hφ hs p
theorem seal_is : let o := partners .three x.p
    xor (s.sealKey φ x.places[o[0]!]! (i + 1) (bits lb)) (s.sealKey φ x.places[o[1]!]! (i + 1) (bits lb)) =
      bits (eval W.g (Ogive.Three.sealOf P.S P.p lb)) := by
  have a (l : Fin 3) : s.sealKey φ x.places[l.val]! (i + 1) (bits lb) = bits (W.g (.inr (.inr (.seal (P.S P.p) (P.S l) lb)))) := by
    rw [Signer.sealKey, hs, p.set.2.2.1, places_get, p.set.2.2.2.2]; exact hφ.2 (.seal i (P.S l) lb)
  simp only [Ogive.Three.sealOf, eval_bind, eval_pure, Scores.ev_F, p.set.2.2.2.1, ← bits_add]
  rcases three_cases P.p with e | e | e <;> rw [e] at a ⊢
  · exact congrArg₂ xor (a 1) (a 2)
  · exact (congrArg₂ xor (a 0) (a 2)).trans (xor_comm ..)
  · exact congrArg₂ xor (a 0) (a 1)
theorem covers_are : (partners .three x.p).flatMap (fun o => xor (s.sealKey φ x.places[o]! x.places[o]! (bits lb))
      ((x.links[if o = (x.p + 1) % 3 then 1 else 0]!).H φ "cover" [bits lb] 32)) =
    (partners .three x.p).flatMap (bits <| eval W.g (Ogive.Three.covered pid P.S P.p lb) <| .ofNat 3 ·) := by
  have a (l : Fin 3) (hl : l ≠ P.p) (m : ℕ) (hm : (own .three P.p)[m]? = some (l + 1)) :
      xor (s.sealKey φ x.places[l.val]! x.places[l.val]! (bits lb)) ((x.links[m]!).H φ "cover" [bits lb] 32) =
        bits (eval W.g (Ogive.Three.covered pid P.S P.p lb) l) := by
    simp only [Ogive.Three.covered, eval_each, if_neg hl, eval_bind, eval_pure, Scores.ev_F, ← bits_add, Ogive.stream,
      Scores.ev_H]
    refine congrArg₂ xor ?_ ?_
    · rw [Signer.sealKey, hs, p.set.2.2.1, places_get, keyName_comm, p.set.2.2.2.2]; exact hφ.2 (.seal (P.S l) i lb)
    · rw [p.links, List.getElem!_eq_getElem?_getD, List.getElem?_map, hm]
      exact hφ.1 (.stream _ pid _ (.cover lb))
  rw [p.set.2.2.2.1]
  rcases three_cases P.p with e | e | e <;> rw [e] at a ⊢
  · exact congrArg₂ (· ++ ·) (a 1 (by decide) 1 rfl) (congrArg (· ++ []) (a 2 (by decide) 0 rfl))
  · exact congrArg₂ (· ++ ·) (a 0 (by decide) 0 rfl) (congrArg (· ++ []) (a 2 (by decide) 1 rfl))
  · exact congrArg₂ (· ++ ·) (a 0 (by decide) 1 rfl) (congrArg (· ++ []) (a 1 (by decide) 0 rfl))
omit hs in
theorem coded_is {l : Listing} {m : ℕ} {y : _root_.Ogive.Attempt} {c} (hc : (l.stage.picks[m]!).c = c)
    (dr : List.Forall₂ (fun d e => eval W.g (_root_.Ogive.nonce W.a.2 y.pid P.S y.toss y.j e) = some d.y)
      (l.attempts[l.stage.places[m]!]!).drawn (own .three P.p)) :
    coded φ x l m (bits lb) = vals (Ogive.Three.coded P.p (eval W.g (Ogive.Three.own P.p fun e =>
      (fun z => Ogive.Three.response (z.getD 0).1 c (Ogive.Three.triple W.s P.S e)) <$>
        _root_.Ogive.nonce W.a.2 y.pid P.S y.toss y.j e))
      (W.g (.inr (.inl (.blind (W.g (.inr (.inr (.common (Finset.univ.image P.S) pid)))) lb))))) := by
  obtain ⟨d0, ds, n0, r, e0⟩ := List.forall₂_cons_right_iff.1 dr
  obtain ⟨d1, ds', n1, -, rfl⟩ := List.forall₂_cons_right_iff.1 r
  refine coded_vals φ x l m _ P.p _ _ p.set.2.2.2.1 ?_ ?_ ?_
  · rw [e0, p.more.1, hc, respond_vals, Scores.ev_own, if_neg (Scores.ne_one _).1, eval_map, n0]
    exact congrArg vals (funext fun e => by simp [Ogive.Three.response, AllLive.shift, own])
  · rw [e0, p.more.1, hc, respond_vals, Scores.ev_own, if_neg (Scores.ne_one _).2, eval_map, n1]
    exact congrArg vals (funext fun e => by simp [Ogive.Three.response, AllLive.shift, own])
  · rw [p.more.2.1]; exact hφ.1 (.blind _ lb)
end Refine.Ogive.Play.Release.Three
