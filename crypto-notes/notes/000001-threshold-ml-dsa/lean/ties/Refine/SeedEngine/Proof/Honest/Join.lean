import Refine.SeedEngine.Proof.Setup.Base
import Refine.SeedEngine.Proof.Honest.Sending
/-! # Join passes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open seed_engine.program hiding Ring Unit
open Common (Bytes)
namespace Join

theorem decode_one {b : Bytes} (h : b.length = 32) : ∃ v, decode .K 1 b = some v := by simp [decode, h]
/-- The sum of elements of K is the sum of their bytes. -/
theorem sum_xor (l : List Bytes) (h : ∀ b ∈ l, b.length = 32) : ∀ (a : Bytes) (x : Vec), decode .K 1 a = some x →
    ∃ vs, l.mapM (decode .K 1) = some vs ∧ decode .K 1 (l.foldl xorBytes a) = some (vs.foldl Vec.add x) := by
  induction l with
  | nil => exact fun a x e => ⟨[], rfl, e⟩
  | cons b l ih =>
    intro a x e
    obtain ⟨v, hv⟩ := decode_one (h b (by simp))
    obtain ⟨vs, e1, e2⟩ := ih (fun c hc => h c (by simp [hc])) _ _ (decode_xor (.inr rfl) e hv)
    exact ⟨v :: vs, by simp [List.mapM_cons, hv, e1], e2⟩
theorem sumOf_xor {m : ℕ} (hm : Degree m) (l : List Bytes) (h : ∀ b ∈ l, b.length = 32) :
    (sumOf .K 1 l).map (encode m .K) = some (l.foldl xorBytes (List.replicate 32 0)) := by
  obtain ⟨vs, e1, e2⟩ := sum_xor l h _ _ (decode_zeros (.inr rfl) 1)
  rw [sumOf, e1]
  exact congrArg some (encode_decode hm (by simp [PlainRing]) e2)

variable {P : Plan}
theorem targets_nodup (P : Plan) : (allTargets P).Nodup := listed_nodup _
theorem erase_holder {v : ℕ} (hv : v ∈ ranks P) :
    (allTargets P).erase (holder P v) = ((ranks P).filter (· ≠ v)).map (holder P) := by
  rw [(targets_nodup P).erase_eq_filter]
  conv_lhs => rw [← Relay.map_holder P]
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun j hj => ?_
  by_cases c : j = v
  · simp [c]
  · have : holder P j ≠ holder P v := fun e => c (Relay.holder_inj hj hv e)
    simp [c, this]
theorem at_rank (m : ℕ → Bytes) {j : ℕ} (hj : j ∈ ranks P) : ((allTargets P).map m)[j]! = m (holder P j) := by
  have := Relay.mem_ranks.1 hj
  simp [holder, this]
/-- The place of target v among the targets other than j. -/
theorem other_at {j v : ℕ} (hj : j ∈ ranks P) (hv : v ∈ ranks P) (ne : j ≠ v) :
    ((allTargets P).erase (holder P j))[if j < v then v - 1 else v]? = some (holder P v) := by
  have a := Relay.mem_ranks.1 hj
  have b := Relay.mem_ranks.1 hv
  rw [holder, holder, getElem!_pos _ j a, getElem!_pos _ v b, (targets_nodup P).erase_getElem j a, List.getElem?_eraseIdx]
  split
  · rw [if_neg (by omega), show v - 1 + 1 = v by omega, List.getElem?_eq_getElem b]
  · rw [if_pos (by omega), List.getElem?_eq_getElem b]
theorem mac_length (k id l a b) : (joinMac k id l a b).length = 32 := by simp [joinMac]

/-- The replies of Join. -/
theorem exchange_macs (h : Framed P) {k} (A : Matched P k) (id : Bytes) {m kept : ℕ → Bytes}
    (hm : ∀ j ∈ allTargets P, m j = ((allTargets P).erase j).flatMap fun v => joinMac (k j) id v j v)
    (hk : ∀ j ∈ allTargets P, kept j =
      ((allTargets P).erase j).foldl (fun sum v => xorBytes sum (joinMac (k j) id v v j)) (List.replicate 32 0)) :
    exchange P [.K] (ranks P) ((allTargets P).map m) = some ((allTargets P).map kept) := by
  rw [exchange, if_pos]
  · rw [mapM_some]
    conv_rhs => rw [← Relay.map_holder P]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    have e : (((ranks P).filter (· ≠ v)).map fun j => piece ((allTargets P).map m)[j]!
        (eachBytes [.K] * (if j < v then v - 1 else v) + eachBytes (List.take 0 [.K])) (ringBytes .K 1)) =
        (((ranks P).filter (· ≠ v)).map (holder P)).map fun l => joinMac (k (holder P v)) id l l (holder P v) := by
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      obtain ⟨hj, ne⟩ := List.mem_filter.1 hj
      have ne : j ≠ v := by simpa using ne
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (other_at hj hv ne)
      show piece _ (32 * _) 32 = _
      rw [at_rank m hj, hm _ (Relay.holder_mem hj), piece,
        Setup.flatMap_piece _ 32 _ (fun a _ => mac_length ..) _ lt, e]
      simp only [joinMac, Function.comp]
      rw [A.tape (Relay.holder_mem hj) (Relay.holder_mem hv) fun c => ne (Relay.holder_inj hj hv c.symm)]
    simp only [toward, List.length_singleton, List.range_one, List.mapM_cons, List.mapM_nil, List.getElem!_cons_zero]
    rw [e, sumOf_xor h.degree _ (fun b hb => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb; exact mac_length ..), Function.comp, Function.comp, hk _ (Relay.holder_mem hv), erase_holder hv,
      List.foldl_map]
    simp
  · intro j hj
    rw [if_pos hj, at_rank m hj, hm _ (Relay.holder_mem hj), Setup.flatMap_const_length _ 32 _ fun a _ => mac_length ..,
      List.length_erase_of_mem (Relay.holder_mem hj)]
    simp [ranks, eachBytes, ringBytes]
theorem kept_length (f : ℕ → Bytes) (hf : ∀ v, (f v).length = 32) (l : List ℕ) : ∀ a : Bytes, a.length = 32 →
    (l.foldl (fun sum v => xorBytes sum (f v)) a).length = 32 := by
  induction l with
  | nil => exact fun _ e => e
  | cons v l ih => exact fun a e => ih _ (by rw [xorBytes_length (e.trans (hf v).symm), e])
theorem asDealer_points (me : ℕ) (x : Mem) : (linkStart P me x).points = x.points := by
  rw [linkStart, asDealer]
  generalize List.filter _ _ = l
  induction l generalizing x with
  | nil => rfl
  | cons d l ih =>
    rw [List.foldl_cons, ih, enterN]
    generalize d.sums.val = s
    induction s generalizing x with
    | nil => rfl
    | cons u s ih => rw [List.foldl_cons, ih]
end Join

open Join in
/-- Join passes on keys of either kind that match. -/
theorem join_passes {P : Plan} {k : ℕ → keys.Keys} (aes) {s : ℕ → name.Salt} {q held} {x : ℕ → Party} {m : ℕ → Bytes} (u) (h : Framed P)
    (hb : P.run = false) (A : Matched P k) (S : ∀ j ∈ allTargets P, start (k j) (s j) q held P = .ok (x j, m j)) : let id := rid q held
    coordinate P ⟨id, some 0, u⟩ ((allTargets P).map m) = (.ok ((allTargets P).map fun j => (x j).kept), ⟨id, some 1, u⟩) ∧
    ∀ j ∈ allTargets P, (x j).take aes (k j) (x j).kept = .error .missing ∨ ∃ x', (x j).take aes (k j) (x j).kept = .ok (.ok (), x') ∧
      x'.stage = .Ready ∧ x'.g = id ∧ x'.done = 0 ∧
      x'.mem.points = (drawn aes P (k j) .Mask id (drawn aes P (k j) .Source id (x j).mem)).points := by
  intro id
  have me (j) (hj : j ∈ allTargets P) : (k j).me.val = j := (A j hj).1
  have F (j) (hj : j ∈ allTargets P) : P.terms = (k j).terms ∧ x j = ⟨P, j, bytes (k j).«name».val, id, id, .Joined, 0,
        ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩, none, [], none,
        ((allTargets P).erase j).foldl (fun sum v => xorBytes sum (joinMac (k j) id v v j)) (List.replicate 32 0), [],
        (List.range (rounds P + 1)).map (waitsAt P), printOf (k j), List.replicate 32 0⟩ ∧
      m j = ((allTargets P).erase j).flatMap fun v => joinMac (k j) id v j v := by
    have e := S j hj
    unfold start at e
    split at e
    · rename_i c
      simp only [me j hj, Except.ok.injEq, Prod.mk.injEq] at e
      exact ⟨c.2.1, e.1.symm, e.2.symm⟩
    · cases e
  refine ⟨?_, fun j hj => ?_⟩
  · have e := exchange_macs h A id (kept := fun j => (x j).kept) (fun j hj => (F j hj).2.2) fun j hj => by rw [(F j hj).2.1]
    have len : (ranks P).length = (allTargets P).length := by simp [ranks]
    simp [coordinate, len, e, orElse, hb]
  · have on : (x j).On (k j) := by
      rw [(F j hj).2.1]
      exact ⟨me j hj, rfl, (F j hj).1.symm, rfl⟩
    have len : (x j).kept.length = 32 := by
      rw [(F j hj).2.1]
      exact kept_length _ (fun _ => mac_length ..) _ _ (by simp)
    have e1 : (x j).stage = .Joined := by rw [(F j hj).2.1]
    have e2 : (x j).plan = P := by rw [(F j hj).2.1]
    have e3 : (x j).rid = id := by rw [(F j hj).2.1]
    have e4 : (x j).g = id := by rw [(F j hj).2.1]
    have e5 : (x j).done = 0 := by rw [(F j hj).2.1]
    rw [Party.take, if_pos ⟨on, e1⟩, Party.joined, if_neg (by simp [len]), if_neg (by simp), e2, e3]
    dsimp only
    split
    · unfold need
      split
      · exact .inr ⟨_, rfl, rfl, e4, e5, asDealer_points ..⟩
      · exact .inl rfl
    · exact .inr ⟨_, rfl, rfl, e4, e5, rfl⟩
theorem joinPasses_holds : JoinPasses := fun aes _ _ _ _ _ _ _ _ _ u h A => join_passes aes u h h.simple.batch (A.matched h)

end Refine.SeedEngine.Batch.Proof
