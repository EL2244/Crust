import Refine.Freshet.Witness.Blame.Lots
import Refine.Freshet.Witness.Blame.Hear
/-! # An honest party among any joins -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Refine.RangeKeys (range_map_get cut_length append_get!)
open Refine.RangeKeys.Spec (cut zeros keyIn)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap cut_left cut_within)
open Refine.RangeKeys.Bridge (cut_append)
open Greet
variable {O : Oracles} {g : Group} {y : Drawn} {c : Checking}

/-- What party and coordinator share from the joins on. -/
structure Seat (O : Oracles) (g : Group) (y : Drawn) (c : Checking) : Prop where
  drew : Drew O g y
  (shape : c.shape = y.joined.session.shape) (sid : c.sid = y.joined.session.sid) (lives : c.lives = y.joined.lives)
  (keys : c.keys[me y - 1]! = y.joined.keys) (joined : c.Joined (me y)) (long : c.sid.length = 64)
  seeds : ∀ i ∈ g.s.parties, y.joined.seeds[i - 1]!.length = 64 ∧
    (i ≠ me y → cut y.joined.keys (64 * (i - 1)) 64 = keyDig O (O.kemKey y.joined.seeds[i - 1]!))
  present : ∀ l ∈ g.s.parties, l ≠ me y → c.Joined l → l ∈ y.present ∧ cut c.keys[l - 1]! (64 * (me y - 1)) 64 = y.keys.digests[l - 1]!
theorem Seat.moves {z : Checking} (h : Seat O g y c) (a : z.shape = c.shape) (b : z.sid = c.sid) (d : z.lives = c.lives)
    (e : z.keys = c.keys) : Seat O g y z :=
  ⟨h.drew, a.trans h.shape, b.trans h.sid, d.trans h.lives, e ▸ h.keys, by rw [Checking.Joined, e]; exact h.joined, b ▸ h.long, h.seeds,
    fun l hl n j => e ▸ h.present l hl n (by rwa [Checking.Joined, e] at j)⟩

theorem digests_cut (f : ℕ → Bytes) (l : ℕ) : let x := g.s.parties.flatMap fun i => if i = l then zeros 64 else keyDig O (f i)
    x.length = 64 * g.s.n ∧ ∀ i ∈ g.s.parties, i ≠ l → cut x (64 * (i - 1)) 64 = keyDig O (f i) := by
  have len : ∀ i ∈ g.s.parties, (if i = l then zeros 64 else keyDig O (f i)).length = 64 :=
    fun j _ => by split; exacts [zeros_len _, g_len ..]
  refine ⟨by rw [length_flatMap len, parties_length], fun i hi ne => ?_⟩
  have := mem_parties.1 hi
  rw [cut_flatMap len (by rw [parties_length]; omega), parties_self hi, if_neg ne]
theorem admitted_ne {sid join : Bytes} {l : ℕ} (h : admitted O g sid l join ≠ []) : join.length = 1568 * (g.s.n - 1) + 3309 ∧
    admitted O g sid l join = g.s.parties.flatMap fun i => if i = l then zeros 64 else keyDig O (keyIn join i l) := by
  unfold admitted at h ⊢
  dsimp only at h ⊢
  split at h
  · exact ⟨‹_ ∧ _›.1, if_pos ‹_›⟩
  · exact absurd rfl h
theorem key_place {i l : ℕ} (hi : i ∈ g.s.parties) (hl : l ∈ g.s.parties) (n : i ≠ l) :
    (if i < l then i - 1 else i - 2) < g.s.n - 1 := by
  have := mem_parties.1 hi; have := mem_parties.1 hl
  split <;> omega

theorem starts (hs : g.s.Ok) (hL : Refine.RangeKeys.Code.Lengths O.toRange) {z : Greeted} {sh lives joins s₂ s₃ lasting keys body σ asks}
    (hz : z.me ∈ g.s.parties) (e₁ : z.join O g sh lives s₂ lasting = .ok (y.joined, keys, body)) (e₂ : joins[z.me - 1]! = keys ++ σ)
    (e₃ : Checking.new O g sh lives joins = .ok (c, asks)) (e₄ : y.joined.draw O g asks[z.me - 1]! s₃ lasting = .ok y) :
    Seat O g y c ∧ c.Ok g ∧ ∀ k : ℕ, c.fronts[k]! = [] := by
  unfold Greeted.join at e₁
  split at e₁
  · cases e₁
  split at e₁
  · cases e₁
  rename_i c₁ c₂
  obtain ⟨fits, len⟩ := not_or.1 c₁
  rw [not_not] at fits len
  dsimp only at e₁
  rw [not_not.1 (not_or.1 c₂).1] at e₁
  generalize hsid : sessionId O g.mark lives sh = sid at e₁
  generalize hseeds : (g.s.parties.map fun i => bytesG O _ (s₂ ++ lasting ++ sid ++ le 1 z.me ++ le 1 i) 64) = seeds at e₁
  obtain ⟨ej, ek⟩ := Prod.mk.inj (Except.ok.inj e₁)
  replace ek := (Prod.mk.inj ek).1
  have eme : me y = z.me := by rw [me, ← ej]
  unfold Checking.new at e₃
  dsimp only at e₃
  rw [hsid] at e₃
  generalize hK : (g.s.parties.map fun l => admitted O g sid l joins[l - 1]!) = K at e₃
  have K_at {l} (hl : l ∈ g.s.parties) : K[l - 1]! = admitted O g sid l joins[l - 1]! := hK ▸ parties_at _ hl
  generalize hP : (g.s.parties.filter fun l => K[l - 1]! ≠ []) = P at e₃
  have memP {l} : l ∈ P ↔ l ∈ g.s.parties ∧ K[l - 1]! ≠ [] := by rw [← hP, List.mem_filter, decide_eq_true_iff]
  split_ifs at e₃
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e₃)
  have drew : Drew O g y := ⟨hs, by rw [← ej]; exact hz, by rw [← ej]; exact fits, _, _, _, e₄⟩
  rw [parties_at _ hz] at e₄
  obtain ⟨Q, hQ, e₄⟩ := Laying.bind_ok e₄
  obtain ⟨Z, hZ, e₄⟩ := Laying.bind_ok e₄
  have eQ : y.present = Q := by rw [← Except.ok.inj e₄]
  have eZ : y.keys = Z := by rw [← Except.ok.inj e₄]
  obtain ⟨-, -, hQ⟩ := Laying.bind_ok hQ
  have n4 := hs.1
  have mP : z.me ∈ P := by_contra fun n => by
    rw [if_pos n] at hQ
    dsimp only at hQ
    rw [if_pos (.inl (by rw [List.length_nil]; omega))] at hQ
    cases hQ
  rw [if_neg (not_not.2 mP)] at hQ hZ
  have fl : (g.s.parties.map fun l => if l ∈ P then (1 : Fin 256) else 0).length = g.s.n := by rw [List.length_map, parties_length]
  rw [List.drop_left' fl] at hZ
  replace hQ : Q = P.filter (· ≠ z.me) := by
    dsimp only at hQ
    split_ifs at hQ
    rw [← Except.ok.inj hQ, show y.joined.session.me = z.me from eme]
    conv_rhs => rw [← hP, List.filter_filter]
    refine List.filter_congr fun l hl => ?_
    have := mem_parties.1 hl
    rw [append_get!, if_pos (by omega), parties_at _ hl]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
    refine and_congr_right fun _ => ?_
    split
    · exact iff_of_true rfl (memP.1 ‹_›).2
    · exact iff_of_false (by decide) fun b => ‹l ∉ P› (memP.2 ⟨hl, b⟩)
  have keyLen {l} (hl : l ∈ Q) : l ∈ g.s.parties ∧ l ≠ z.me ∧ K[l - 1]!.length = 64 * g.s.n ∧ (keyIn joins[l - 1]! z.me l).length = 1568 ∧
      joins[l - 1]!.length = 1568 * (g.s.n - 1) + 3309 := by
    obtain ⟨a, b⟩ := List.mem_filter.1 (hQ ▸ hl)
    obtain ⟨a1, a2⟩ := memP.1 a
    obtain ⟨d1, d2⟩ := admitted_ne (K_at a1 ▸ a2)
    have := Nat.mul_le_mul_left 1568 (Nat.succ_le_of_lt (key_place hz a1 (Ne.symm (of_decide_eq_true b))))
    exact ⟨a1, of_decide_eq_true b, by rw [K_at a1, d2, (digests_cut ..).1], by rw [keyIn, cut_length, d1]; omega, d1⟩
  have own : K[z.me - 1]! = y.joined.keys := by
    rw [K_at hz, (admitted_ne (K_at hz ▸ (memP.1 mP).2)).2, ← ej]
    refine List.flatMap_congr fun i hi => ?_
    split
    · rfl
    have lt := key_place hi hz ‹_›
    have kl : ∀ i ∈ g.s.parties.filter (· ≠ z.me), (O.kemKey seeds[i - 1]!).length = 1568 := fun _ _ => hL.kemKey _
    rw [e₂, ← ek, keyIn, cut_left _ _ (by
        rw [length_flatMap kl, others_eq hz, List.length_map, List.length_range, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt),
      cut_flatMap kl (by rw [others_eq hz]; simpa using lt), others_eq hz, range_map_get _ lt]
    have := mem_parties.1 hi; have := mem_parties.1 hz
    congr 4
    split_ifs <;> omega
  refine ⟨⟨drew, by rw [← ej], by rw [← ej], by rw [← ej], eme ▸ own, eme ▸ (memP.1 mP).2, hsid ▸ g_len .., fun i hi => ?_, fun l hl n j => ?_⟩,
    ⟨fits, len, by rw [← hK, List.length_map, parties_length], fun k hk => ?_, List.length_replicate, ⟨List.length_replicate, List.length_replicate⟩, List.nodup_nil,
      fun k hk => absurd (by simp [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl) hk⟩,
    fun k => by simp [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl⟩
  · rw [eme, ← ej]
    exact ⟨by rw [← hseeds, parties_at _ hi, g_len], (digests_cut _ _).2 i hi⟩
  · have m : l ∈ Q := hQ ▸ List.mem_filter.2 ⟨memP.2 ⟨hl, j⟩, decide_eq_true (eme ▸ n)⟩
    refine ⟨eQ ▸ m, ?_⟩
    unfold sealAll at hZ
    dsimp only at hZ
    split at hZ <;> cases hZ
    have lt := List.idxOf_lt_length_of_mem m
    have part := cut_flatMap (L := Q) (m := g.shownJoinLen) (f := fun l => K[l - 1]! ++ keyIn joins[l - 1]! z.me l ++
      joins[l - 1]!.drop (1568 * (g.s.n - 1))) (fun l hl => by
        obtain ⟨-, -, a, b, d⟩ := keyLen hl
        rw [List.length_append, List.length_append, a, b, List.length_drop, d, Group.shownJoinLen]; omega) lt
    rw [getElem!_pos Q _ lt, List.getElem_idxOf lt] at part
    obtain ⟨-, -, a, b, -⟩ := keyLen m
    rw [eZ, parties_at _ hl, if_pos m, ← hQ, ← cut_within (n := g.shownJoinLen) _ (by rw [Group.shownJoinLen]; omega), part,
      cut_append _ _ _ a b, eme]
    show cut K[l - 1]! _ _ = _
    rw [K_at hl, (admitted_ne (K_at hl ▸ j)).2, (digests_cut _ _).2 _ hz (Ne.symm (eme ▸ n))]
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 (hK ▸ hk)
    exact (Classical.em _).imp_right fun n => by rw [(admitted_ne n).2, (digests_cut ..).1]

end Refine.Freshet.Prepare.Blame
