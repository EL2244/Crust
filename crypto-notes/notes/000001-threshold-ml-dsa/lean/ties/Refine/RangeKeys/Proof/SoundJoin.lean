import Refine.RangeKeys.Proof.SoundSteps
/-! # Hello, Join and Deal in the run -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first)
open Refine.Nilas.Witness (firstRow)
variable {grp : shape.Group} {L : List (String × Bytes)} {s : State trio} {l : Fin 4} {sid : Bytes}

theorem parties0 : g0.parties = [1, 2, 3, 4] := rfl
theorem h0 : g0.h = zeros 64 := by
  show first (loud.g _ _) 64 = _
  rw [loud_zero (by decide) (by decide)]; exact first_zero 64
theorem key0 (l : Fin 4) : g0.key (l.val + 1) = (k0 l).1 := by
  rw [Group.key, show g0.L.keys = List.ofFn (trio.listed a0 fun i => (k0 i).1) from rfl, listed0, Nat.add_sub_cancel, ofFn_get]; rfl
theorem fits0 : one.Fits g0 := one_fits
theorem shape0 : shapeOf ⟨1#usize, 0#usize, 0#usize⟩ = one := rfl
theorem same {α : Type} {a : α} : ¬ a ≠ a := fun h => h rfl
theorem verify_Q {n : ℕ} {k m σ : Bytes} (h : σ.length ≤ 4627) : (Q sid).verify n k m σ = true := decide_eq_true h
theorem once_Q (x : Bytes) : oneTime (Q sid) x = .ok ⟨87, zeros 2592, [0]⟩ := rfl
theorem rnd0 : List.ofFn R0.2.1 = zeros 32 := List.ofFn_const 32 0
theorem sign_Q (n : ℕ) (pub : Bytes) (c : String) (m r : Bytes) (h : (Nilas.formatted (label c) m).length ≤ 4627) :
    Identity.sign (Q sid) ⟨n, pub, zeros 64⟩ c m r = .ok (Nilas.formatted (label c) m) := by
  simp only [Identity.sign, Q, tabled, based, zeros_len, if_true, if_pos h]
def τ0 : nilas.certificate.Terms := ⟨0#u64, 0#u64, alloc.vec.Vec.new U8⟩
theorem terms0 : Refine.Nilas.terms τ0 = ⟨0, 0, []⟩ := rfl

def greeted0 (me : ℕ) : Greeted := ⟨g0.mark, me, zeros 64, zeros 32⟩
def joined0 (me : ℕ) : Joined := ⟨g0.mark, me, one, ⟨0, 0, []⟩, zeros 64, zeros 256, zeros 32, .replicate 4 (zeros 64), zeros 256⟩
theorem hello0 : hello (Q sid) g0 (l.val + 1) (zeros 64) (zeros 32) = .ok (greeted0 (l.val + 1), zeros 64) := by
  rw [hello, if_neg (not_not.2 ⟨by omega, l.isLt⟩)]
  simp only [once_Q, short_Q "range-keys/once", keyDig, dig_Q0 "range-keys/ek"]; rfl
theorem join0 : ∃ r, (greeted0 (l.val + 1)).join (Q sid) g0 ⟨trio.no, (k0 l).1, zeros 64⟩ one ⟨0, 0, []⟩ (zeros 256) (zeros 64)
    (zeros 32) (zeros 32) = .ok (joined0 (l.val + 1), r) := by
  have := l.isLt
  rw [greeted0, Greeted.join]
  dsimp only
  rw [if_neg same, if_neg (fun h => h (key0 l)),
    if_neg (not_or.2 ⟨fun h => h (zeros_len _), not_not.2 fits0⟩),
    if_neg (not_not.2 (show g0.Allows ⟨0, 0, []⟩ from ⟨le_rfl, le_rfl, Nat.zero_le _⟩)),
    if_neg (fun h => h (cut_zeros (by omega))), sign_Q _ _ _ _ _ (by
      rw [joinDig, dig_Q0 "range-keys/join"]; simp [Nilas.formatted]; decide)]
  simp only [sessionId, keyDig, dig_Q0 "range-keys/session", dig_Q0 "range-keys/kem", dig_Q0 "range-keys/ek", ite_self, parties0,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, zeros_add, List.map_cons, List.map_nil]
  exact ⟨_, rfl⟩

/-- The notes of a party that has joined. -/
def Keyed (t : Notes) : Prop := ∀ i, t.eks i = zeros 1568
theorem joins (hw : Wide) (hg : GroupIs grp g0) (hL : Spread L) (hl : l ≠ 3) (b : Base L s) (hx : X s l = .idle) :
    ∃ s', Leads grp s s' ∧ Base L s' ∧ (X s' l = .joined (joined0 (l.val + 1)) ∧ Keyed (s'.notes κ0 l)) ∧ Aside l s s' := by
  obtain ⟨p, r₁, s₁, a1, a2, a3, a4, a5, a6, a7, -⟩ := enters hw hg hL b hl (c := .hello) trivial (x := .idle) trivial rfl
    (y := .greeted (greeted0 (l.val + 1))) (r := some (.ok (zeros 64)))
    (by simp only [Ask.call, step, seed0, lasting0, hello0, next]) trivial trivial trivial (b.fine l) (b.calm l)
  have n1 : s₁.notes κ0 = s.notes κ0 := a5.trans (update_eq_self ..)
  have b1 : Base L s₁ := ⟨a6, a7.1, a4 ▸ b.good, n1 ▸ b.fine, n1 ▸ b.calm, a4 ▸ b.named, a7.2⟩
  have x1 : (s₁.hall.proc κ0 l).read = .idle := by rw [a4]; exact hx
  have at1 : s₁.hall.pool[s.hall.pool.length]? = some (l, p) := by rw [a4]; simp [Hall.leave]
  obtain ⟨lives, hv⟩ := slice_of hw (zeros 256) (by rw [zeros_len]; norm_num)
  have en : s₁.hall.enter Proc.read .idle .gone κ0 l (.join s.hall.pool.length τ0 lives) = p := by
    simp [Hall.enter, x1, at1, Option.filter]
  obtain ⟨r, hr⟩ := join0 (l := l) (sid := [])
  obtain ⟨p', r₂, s₂, c1, c2, c3, c4, c5, c6, c7, -⟩ := enters hw hg hL b1 hl (c := .join s.hall.pool.length τ0 lives) trivial
    (en ▸ a3) (x := .greeted (greeted0 (l.val + 1))) (en ▸ a2) (y := .joined (joined0 (l.val + 1))) (r := some (.ok r))
    (by simp only [Ask.call, step, seed0, lasting0, rnd0, hv, shape0, terms0, Local.sid, hr, next])
    ⟨fun κ h => absurd (Subsingleton.elim ..) h, b1.named⟩ trivial (fun h => absurd x1 h) (b1.fine l) (b1.calm l)
  simp only [Hall.leave, x1, at1, Option.mem_def, Option.some.injEq, exists_eq_left', and_self, if_true, c2, Hall.put] at c4
  have pr : s₂.hall.proc κ0 = update (s₁.hall.proc κ0) l p' := by rw [c4]; simp only [update_self]
  refine ⟨s₂, (Leads.one a1).trans (.one c1), ⟨c6, c7.1, fun j => ?_, c5 ▸ update_all (P := fun t : Notes => t.hashed ⊆ L) b1.fine (b1.fine l),
    c5 ▸ update_all (P := Calm) b1.calm (b1.calm l), ?_, c7.2⟩, ⟨by rw [X, pr, update_self, c2], ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
  · rw [pr]; exact update_all (P := ProcGood g0) b1.good c3 j
  · rw [c4]; simp only [update_self]; exact fun x h => (Option.some.inj h).symm
  · rw [c5, update_self]; exact fun _ => rfl
  · rw [X, pr, update_of_ne hj, a4]; rfl
  · rw [c5, update_of_ne hj, n1]

/-! ## Deal -/

/-- One flag for each other honest party. -/
def flags (me : ℕ) : Bytes := [1, 2, 3, 4].map fun i => if i = me ∨ i = 4 then 0 else 1
def rest (me : ℕ) : List ℕ := [1, 2, 3].filter (· ≠ me)
def dealReq (me : ℕ) : Bytes := flags me ++ zeros 10266
theorem three (hl : l ≠ 3) : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide
theorem flagged (me : ℕ) (y : Bytes) : g0.Flagged (flags me ++ y) := ⟨by simp [flags, n0], fun j hj => by
  have hj : j < 4 := hj
  rw [append_get!, if_pos (by simpa [flags] using hj)]
  interval_cases j <;> simp only [flags, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] <;> split <;> decide⟩
theorem rest_length (hl : l ≠ 3) : (rest (l.val + 1)).length = 2 := by rcases three hl with rfl | rfl | rfl <;> rfl
theorem mem_rest {me i : ℕ} : i ∈ rest me ↔ (i = 1 ∨ i = 2 ∨ i = 3) ∧ i ≠ me := by simp [rest]
theorem admit0 (hl : l ≠ 3) : (joined0 (l.val + 1)).admit (Q sid) g0 (dealReq (l.val + 1)) = .ok (rest (l.val + 1)) := by
  have P : others g0 (l.val + 1) (dealReq (l.val + 1)) = rest (l.val + 1) := by rcases three hl with rfl | rfl | rfl <;> rfl
  have len : (dealReq (l.val + 1)).length = g0.n + cardLen g0 * (rest (l.val + 1)).length := by
    rw [rest_length hl, dealReq, List.length_append, zeros_len]; rfl
  unfold Joined.admit
  dsimp only [joined0]
  rw [P]
  refine (if_neg same).trans ((if_neg (not_not.2 (flagged _ _))).trans ((if_neg (by rw [rest_length hl]; decide)).trans
    ((if_neg fun h => h len).trans (if_pos fun j hj => ?_))))
  rw [rest_length hl] at hj
  have := l.isLt
  rw [dealReq, cut_past (k := g0.n) rfl, show cardLen g0 = 5133 from rfl, cut_zeros (by omega)]
  refine ⟨(cut_zeros (by omega)).trans (dig_Q0 ..).symm, verify_Q ?_⟩
  rw [drop_zeros, zeros_len, n0]; norm_num
theorem keyFor0 (hl : l ≠ 3) {i : ℕ} (hi : i ∈ rest (l.val + 1)) :
    keyFor g0 (rest (l.val + 1)) ((dealReq (l.val + 1)).drop g0.n) i = zeros 1568 := by
  have := List.idxOf_lt_length_of_mem hi
  rw [rest_length hl] at this
  rw [keyFor, dealReq, List.drop_left' (show (flags _).length = g0.n from rfl), show cardLen g0 = 5133 from rfl, n0, cut_zeros (by omega)]

/-- What the dealing of party me is. -/
structure Made (me : ℕ) (d : Dealing) (z : Dealt) (r : Bytes) : Prop where
  deal : (joined0 me).deal (Q (zeros 64)) g0 (dealReq me) (zeros 64) (zeros 32) (zeros 32) = .ok (z, r)
  of : dealingOf (Q (zeros 64)) g0 (joined0 me) (dealReq me) (zeros 64) (zeros 32) = some d
  close : z = (joined0 me).close (Q (zeros 64)) g0 (rest me) d.keys (pointsAt g0 me d.rows me) d.cms (r.take g0.headerLen)
  keys : ∀ i ∈ rest me, d.keys[i - 1]! = (zeros 1568, zeros 32) ∧ d.eks[i - 1]! = zeros 64 ∧
    (shownTo (Q (zeros 64)) g0 (joined0 me) d r i).length = shownLen g0 one me i
  nil : ∀ m : ℕ, Nil d.keys[m]!.2
  cms : d.cms = zeros 128
  rows : d.rows[0]!.length = one.values g0
  size : r.length = bodyAt g0 one (one.lots g0) + (g0.parties.flatMap (d.sent (Q (zeros 64)) g0 (zeros 64) me)).length
theorem deals0 (hg : g0.Ok) (hl : l ≠ 3) : ∃ d z r, Made (l.val + 1) d z r := by
  set me := l.val + 1
  have coins : ∀ x, first ((Q (zeros 64)).g (label "range-keys/dealer") x) (32 * g0.n) = zeros 128 := fun x => by
    rw [Q_g (by decide) (by decide) (by decide), loud_zero (by decide) (by decide)]; exact first_zero _
  obtain ⟨keys, hk⟩ : ∃ keys, sealAll (Q (zeros 64)) g0 (rest me) ((dealReq me).drop g0.n) (zeros 128) = .ok keys :=
    ⟨_, if_pos fun l hl => by rw [sealFor, if_pos hl]; rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, dealing (Q (zeros 64)) g0 one (zeros 64) me (rest me) ((dealReq me).drop g0.n) (zeros 64)
      ((joined0 me).rest (zeros 32) (dealReq me)) = .ok d := by
    simp only [dealing, coins, hk, Bind.bind, Except.bind]; exact ⟨_, rfl⟩
  obtain ⟨k1, k2, k3, -⟩ := dealing_ok hd
  rw [coins] at k1
  have h1 := header_length hg hd
  obtain ⟨h2, h3⟩ := lots_lengths hg hd
  have rw0 : d.rows[0]!.length = one.values g0 := (rows_facts hg hd).2 0 (by decide)
  have e : (joined0 me).deal (Q (zeros 64)) g0 (dealReq me) (zeros 64) (zeros 32) (zeros 32) = .ok
      ((joined0 me).close (Q (zeros 64)) g0 (rest me) d.keys (pointsAt g0 me d.rows me) d.cms (d.header (Q (zeros 64)) g0 one (zeros 64) me),
      d.header (Q (zeros 64)) g0 one (zeros 64) me ++ zeros 2592 ++ zeros 4627 ++ d.cms ++ d.bodies ++
        g0.parties.flatMap (d.sent (Q (zeros 64)) g0 (zeros 64) me)) := by
    have hd' : dealing (Q (zeros 64)) g0 (joined0 me).shape (joined0 me).sid (joined0 me).me (rest me) ((dealReq me).drop g0.n) (zeros 64)
      ((joined0 me).rest (zeros 32) (dealReq me)) = .ok d := hd
    simp only [Joined.deal, me, admit0 hl, Bind.bind, Except.bind] at hd' ⊢
    rw [hd']; rfl
  have b0 : bodyAt g0 one 0 = g0.headerLen + 7219 + 64 * one.lots g0 := by simp [bodyAt, cmsAt, Shape.bodyAt, Shape.keyLots]
  refine ⟨d, _, _, e, by rw [dealingOf, admit0 hl]; exact congrArg Except.toOption hd, ?_, fun i hi => ?_,
    sealed_nil (O := Q (zeros 64)) rfl (nil_zeros _) k1, ?_, rw0, ?_⟩
  · simp only [List.append_assoc]; rw [List.take_left' h1]
  · have rng := (mem_rest.1 hi).1
    have ki : d.keys[i - 1]! = (zeros 1568, zeros 32) := by
      unfold sealAll at k1; split at k1
      swap; · cases k1
      rw [← Except.ok.inj k1, Group.parties, upto_get _ (by omega) (by rw [n0]; omega), sealFor, if_pos hi]; rfl
    refine ⟨ki, ?_, ?_⟩
    · rw [k3, Group.parties, upto_get _ (by omega) (by rw [n0]; omega), if_pos hi]; exact dig_Q0 ..
    · rw [shownTo, show (joined0 me).me = me from rfl, List.length_append, List.length_take, min_eq_left (by
        simp only [joined0, b0, List.length_append, h1, h2, zeros_len]; omega), Dealing.sent, ki, if_neg (by simp [zeros]), parcel,
        shownLen, parcelLen]
      simp only [joined0, b0]
      split
      · rw [zeros_len]
      · simp only [subVals, pointsAt, blend, stream, vals, rw0, List.length_append, zeros_len, pack_length, List.length_zipWith,
          List.length_map, List.length_range, min_self]
  · rw [Dealing.cms, k2, formLots, show one.lots g0 = 2 from rfl]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, form, commitKey, commitNonce, Q_gq, Q_commit, show (0 : ℕ) < one.keyLots from by decide,
      show ¬ 1 < one.keyLots from by decide, if_true, if_false]
    rfl
  · simp only [List.length_append, h1, h2, h3, zeros_len, bodyAt, cmsAt]

end Refine.RangeKeys.Witness
