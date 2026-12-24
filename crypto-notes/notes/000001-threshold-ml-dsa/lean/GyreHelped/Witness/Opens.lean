import GyreHelped.Proof.Layer.Locks
import GyreHelped.Proof.Layer.Lin
import GyreHelped.Proof.Round
/-! # The locks open on true replies, and only on them

On an honest run of one nonce with true replies, the round-2 messages sum to `(ψ(c), ψ'(c) + 16 c t)` by the Lagrange
identity on the key shares (`opens_round2`), and the coordinator adds the round-3 messages, reads each holder's seed from
the sum of its lock (`LockSum`), and removes the values of `G` at the seeds from the sum of the packed mask `m̄`: what is
left is `m̄` (`opens`). Two values of `m` share an element, `m̄_g = m_{2g} + 1024 m_{2g+1}`, and since each value lies in
`[-292, 283]`, the centred value of an element gives both back: the low one as the residue in `[-512, 512)` modulo 1024, the
high one as the rest over 1024 (`unpackMask_packMask`). With `E` from round 1, the coordinator then holds the attempt's
values, so the signature it assembles is the attempt's (`signatureOf_modq`, `signatureOf_mask`), which the stock verifier
accepts when the attempt passes (`GyreHelped.signs`).

The control (`opens_without_keys`): with the key part of the locks removed, `Kᵢ = 0`, every lock gives its seed whatever
the replies were, so a false reply to round 1, which makes the signers use a false challenge and claim values `V*` other than
`V(c)`, still opens `m`. With the keys, a lock whose claimed values are false hides its seed behind `⟨Kᵢ, V(c) - V*⟩`, which is
uniform over the key (`false_reply_hides`). The control of the unpacking (`unpack_out_of_range`): a first value outside
`[-512, 512)`, such as 600, is read back wrong, so the range of the masks is what makes packing two to an element safe. -/
noncomputable section
namespace GyreHelped.Witness
open Classical Finset Function Common GyreHelped.Layer
open scoped BigOperators ENNReal

section Opens
variable (L : LockField) {N : ℕ} (T : ℕ) (A : Mat) (s : Pair) (K : Fin N → Fin L.ℓ → L.F) (S : Finset (Fin N))
  (xi : Vec 5 Fq) (x : Vec 6 Fq) (E : Fin 308 → Fq) (share : Fin N → Share L N) (coord : Share L N)
  (c1 : Fin (T - 1) → Vec 5 Fq) (cσ : Fin N → Fin (T - 1) → Fin 256 → L.F)

/-- The key shares of the game's polynomials. -/
def keyOf : Fin N → KeyShare L N := fun j => (shamir (modq s.1) c1 j, fun i => shamir (sigma L A s (K i)) (cσ i) j)

/-- The true values `V(c)` at the challenge `c`. -/
def trueV (c : Fin 256 → ℤ) : Fin L.ℓ → L.F := L.pack (E, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2))

/-- What honest signer `j` sends in round 3 with seed `g j`, the mask `G j (g j)`, its pad `p j` and claimed values `v`. -/
def third (g : Fin N → L.F) (G : Fin N → L.F → Fin 640 → Fq) (p : Fin N → Third L N) (c : Fin 256 → ℤ) (v : Fin L.ℓ → L.F)
    (j : Fin N) : Third L N :=
  ((share j).2.2.2.1 + G j (g j), lockOf L S j (share j) (keyOf L T A s K c1 cσ j) (K j) (g j) c (image A s) v) + p j

/-- The sum of lock `i` that the coordinator reads, with its own share of the tag. -/
def lockTotal (g : Fin N → L.F) (G : Fin N → L.F → Fin 640 → Fq) (p : Fin N → Third L N) (c : Fin 256 → ℤ)
    (v : Fin L.ℓ → L.F) (i : Fin N) : L.F :=
  (∑ j ∈ S, (third L T A s K S share c1 cσ g G p c v j).2 i) + coord.2.2.2.2 i

/-- Each lock sums to its seed plus `⟨Kᵢ, V(c) - v⟩` when the pads sum to zero. -/
theorem lockTotal_eq (hN : N < q) (hS : #S = T)
    (htag : ∀ i ∈ S, (∑ j ∈ S, (share j).2.2.2.2 i) + coord.2.2.2.2 i = dot L (K i) (L.pack (E, xi, x)))
    (g : Fin N → L.F) (G : Fin N → L.F → Fin 640 → Fq) (p : Fin N → Third L N) (hp : ∑ j ∈ S, p j = 0)
    (c : Fin 256 → ℤ) (v : Fin L.ℓ → L.F) {i : Fin N} (hi : i ∈ S) :
    lockTotal L T A s K S share coord c1 cσ g G p c v i = g i + dot L (K i) (trueV L s xi x E c - v) := by
  have hl := lockSum L N T A s K S xi x E share coord c1 cσ c v g hN hS htag i hi
  have hp2 : ∑ j ∈ S, (p j).2 i = 0 := by
    have : (∑ j ∈ S, p j).2 i = 0 := by rw [hp]; rfl
    rwa [Prod.snd_sum, Finset.sum_apply] at this
  unfold lockTotal third
  simp only [Prod.snd_add, Pi.add_apply, sum_add_distrib, hp2, add_zero]
  exact hl

/-- **Opens.** On true replies, the round-3 sums less the values of `G` at the seeds read from the locks give the packed mask
`m̄`. -/
theorem opens (hN : N < q) (hS : #S = T)
    (htag : ∀ i ∈ S, (∑ j ∈ S, (share j).2.2.2.2 i) + coord.2.2.2.2 i = dot L (K i) (L.pack (E, xi, x)))
    (m : Vec 5 Fq) (hm : (∑ j ∈ S, (share j).2.2.2.1) + coord.2.2.2.1 = packMask m)
    (g : Fin N → L.F) (G : Fin N → L.F → Fin 640 → Fq) (p : Fin N → Third L N) (hp : ∑ j ∈ S, p j = 0) (c : Fin 256 → ℤ) :
    (∑ j ∈ S, (third L T A s K S share c1 cσ g G p c (trueV L s xi x E c) j).1) + coord.2.2.2.1 -
      ∑ i ∈ S, G i (lockTotal L T A s K S share coord c1 cσ g G p c (trueV L s xi x E c) i) = packMask m := by
  have hl : ∀ i ∈ S, lockTotal L T A s K S share coord c1 cσ g G p c (trueV L s xi x E c) i = g i := fun i hi => by
    rw [lockTotal_eq L T A s K S xi x E share coord c1 cσ hN hS htag g G p hp c _ hi, sub_self, dot_zero, add_zero]
  have hp1 : ∑ j ∈ S, (p j).1 = 0 := by
    have := congrArg Prod.fst hp
    rwa [Prod.fst_sum] at this
  rw [show ∑ i ∈ S, G i (lockTotal L T A s K S share coord c1 cσ g G p c (trueV L s xi x E c) i) =
    ∑ i ∈ S, G i (g i) from sum_congr rfl fun i hi => by rw [hl i hi]]
  unfold third
  simp only [Prod.fst_add, sum_add_distrib, hp1, add_zero]
  rw [← hm]
  abel

/-- **The control: no keys.** With `Kᵢ = 0` for every holder, each lock gives its seed whatever values `v` the signers
claim, so `m̄` opens on any replies, a false reply to round 1 among them. -/
theorem opens_without_keys (hN : N < q) (hS : #S = T)
    (htag : ∀ i ∈ S, (∑ j ∈ S, (share j).2.2.2.2 i) + coord.2.2.2.2 i = 0)
    (m : Vec 5 Fq) (hm : (∑ j ∈ S, (share j).2.2.2.1) + coord.2.2.2.1 = packMask m)
    (g : Fin N → L.F) (G : Fin N → L.F → Fin 640 → Fq) (p : Fin N → Third L N) (hp : ∑ j ∈ S, p j = 0) (c : Fin 256 → ℤ)
    (v : Fin L.ℓ → L.F) :
    (∑ j ∈ S, (third L T A s (fun _ => 0) S share c1 cσ g G p c v j).1) + coord.2.2.2.1 -
      ∑ i ∈ S, G i (lockTotal L T A s (fun _ => 0) S share coord c1 cσ g G p c v i) = packMask m := by
  have hl : ∀ i ∈ S, lockTotal L T A s (fun _ => 0) S share coord c1 cσ g G p c v i = g i := fun i hi => by
    rw [lockTotal_eq L T A s (fun _ => 0) S 0 0 0 share coord c1 cσ hN hS (fun i hi => by rw [htag i hi]; simp [dot])
      g G p hp c v hi]
    simp [dot]
  have hp1 : ∑ j ∈ S, (p j).1 = 0 := by
    have := congrArg Prod.fst hp
    rwa [Prod.fst_sum] at this
  rw [show ∑ i ∈ S, G i (lockTotal L T A s (fun _ => 0) S share coord c1 cσ g G p c v i) =
    ∑ i ∈ S, G i (g i) from sum_congr rfl fun i hi => by rw [hl i hi]]
  unfold third
  simp only [Prod.fst_add, sum_add_distrib, hp1, add_zero]
  rw [← hm]
  abel

/-- With keys, a false claim hides the seed: if the claimed values are not `V(c)`, then `⟨Kᵢ, V(c) - v⟩` is uniform over a
uniform key, so the lock's sum equals the seed for only a `1/|F|` share of keys. -/
theorem false_reply_hides (i : Fin N) (c : Fin 256 → ℤ) {v : Fin L.ℓ → L.F} (hv : v ≠ trueV L s xi x E c) :
    (unif (Fin N → Fin L.ℓ → L.F)).map (fun K => dot L (K i) (trueV L s xi x E c - v)) = unif L.F ∧
      mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K => ind (dot L (K i) (trueV L s xi x E c - v) = 0)) =
        (Fintype.card L.F : ℝ≥0∞)⁻¹ :=
  ⟨dot_unif_at L i (sub_ne_zero.2 (Ne.symm hv)), mean_dot_eq L i (sub_ne_zero.2 (Ne.symm hv)) 0⟩

/-- A false reply to round 1 makes false claims: packed digits other than the true `Ē` give claimed values other than
`V(c)`, since `pack` is injective. -/
theorem false_digits_false_claim (c : Fin 256 → ℤ) {E' : Fin 308 → Fq} (hE : E' ≠ E) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) :
    L.pack (E', psi, psi') ≠ trueV L s xi x E c := fun h => hE (by
  have := L.inj h
  exact congrArg Prod.fst this)

/-- What honest signer `j` sends in round 2 at the challenge `c`, with its pad `p j`. -/
def second (p : Fin N → Vec 5 Fq × Vec 6 Fq) (c : Fin 256 → ℤ) (j : Fin N) : Vec 5 Fq × Vec 6 Fq :=
  ((share j).1 + 8 • scale c (weight S j • (keyOf L T A s K c1 cσ j).1),
    (share j).2.1 + 16 • A.app (scale c (weight S j • (keyOf L T A s K c1 cσ j).1))) + p j

/-- **Round 2 opens `ψ(c)` and `ψ'(c)`** (the Lagrange identity): on an honest run the round-2 messages and the coordinator's
shares sum to `(ξ + 8 c s₁, x - 16 c s₂ + 16 c t)`, from which the coordinator removes the public `16 c t`. -/
theorem opens_round2 (hN : N < q) (hT : 1 ≤ T) (hS : #S = T) (hxi : (∑ j ∈ S, (share j).1) + coord.1 = xi)
    (hx : (∑ j ∈ S, (share j).2.1) + coord.2.1 = x) (p : Fin N → Vec 5 Fq × Vec 6 Fq) (hp : ∑ j ∈ S, p j = 0)
    (c : Fin 256 → ℤ) :
    (∑ j ∈ S, second L T A s K S share c1 cσ p c j) + (coord.1, coord.2.1) =
      (xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2) + 16 • scale c (image A s)) := by
  have hS' : #S = T - 1 + 1 := by omega
  have hkey : ∑ j ∈ S, weight S j • (keyOf L T A s K c1 cσ j).1 = modq s.1 :=
    game_key_fst L hN hS' (modq s.1) (fun i => sigma L A s (K i)) c1 cσ
  have h := round2_sum L (S := S) (C := ∅) A s c (share := share) (key := keyOf L T A s K c1 cσ) (xi := xi)
    (a := coord.1) (x := x) (b := coord.2.1) hkey (by rw [sdiff_empty, ← hxi, add_sub_cancel_right])
    (by rw [sdiff_empty, ← hx, add_sub_cancel_right])
  simp only [sdiff_empty, inter_empty, sum_empty, sub_zero] at h
  unfold second
  rw [sum_add_distrib, hp, add_zero, h, sub_add_cancel]

end Opens

/-! ## Reading the packed mask back -/

/-- The low value of a packed element: the residue of its centred value in `[-512, 512)` modulo 1024. -/
def unpackLow (y : Fq) : ℤ := (y.valMinAbs + 512) % 1024 - 512
/-- The high value of a packed element: the rest of its centred value, over 1024. -/
def unpackHigh (y : Fq) : ℤ := (y.valMinAbs - unpackLow y) / 1024
/-- The mask read back from the packed mask: value `i` is the low value of element `⌊i/2⌋` for even `i` and its high value
for odd `i`. -/
def unpackMask (y : Fin 640 → Fq) : Vec 5 Fq := fun i =>
  let g : Fin 640 := ⟨i.val / 2, by have := i.2; omega⟩
  ((if i.val % 2 = 0 then unpackLow (y g) else unpackHigh (y g) : ℤ) : Fq)

/-- One element: for `a` and `b` in `[-292, 283]`, the centred value of `a + 1024 b` is itself (it lies within 299,300 of zero,
far inside `q/2`), so the rule gives `a` and `b` back. -/
theorem unpack_pair {a b : ℤ} (ha : -292 ≤ a ∧ a ≤ 283) (hb : -292 ≤ b ∧ b ≤ 283) :
    unpackLow ((a : Fq) + 1024 * (b : Fq)) = a ∧ unpackHigh ((a : Fq) + 1024 * (b : Fq)) = b := by
  have hv : ((a : Fq) + 1024 * (b : Fq)).valMinAbs = a + 1024 * b := by
    rw [ZMod.valMinAbs_spec]
    have hq : ((q : ℕ) : ℤ) = 8380417 := by norm_num [q]
    refine ⟨by push_cast; ring, ?_, ?_⟩ <;> rw [hq] <;> omega
  have hl : unpackLow ((a : Fq) + 1024 * (b : Fq)) = a := by
    unfold unpackLow; rw [hv]; omega
  refine ⟨hl, ?_⟩
  unfold unpackHigh; rw [hv, hl]; omega

/-- **Unpacking.** For a mask `m` with values in `[-292, 283]`, as every mask of an attempt has (`signatureOf_mask`), reading the
packed mask back gives `m`. -/
theorem unpackMask_packMask (m : Vec 5 ℤ) (hm : ∀ i, -292 ≤ m i ∧ m i ≤ 283) : unpackMask (packMask (modq m)) = modq m := by
  funext ⟨i, hi⟩
  have key := unpack_pair (a := m ⟨2 * (i / 2), by omega⟩) (b := m ⟨2 * (i / 2) + 1, by omega⟩) (hm _) (hm _)
  show ((if i % 2 = 0 then unpackLow ((m ⟨2 * (i / 2), by omega⟩ : Fq) + 1024 * (m ⟨2 * (i / 2) + 1, by omega⟩ : Fq))
    else unpackHigh ((m ⟨2 * (i / 2), by omega⟩ : Fq) + 1024 * (m ⟨2 * (i / 2) + 1, by omega⟩ : Fq)) : ℤ) : Fq) =
      (m ⟨i, hi⟩ : Fq)
  by_cases h : i % 2 = 0
  · rw [if_pos h, key.1]
    exact congrArg (fun k : Fin (5 * 256) => (m k : Fq)) (Fin.ext (show 2 * (i / 2) = i by omega))
  · rw [if_neg h, key.2]
    exact congrArg (fun k : Fin (5 * 256) => (m k : Fq)) (Fin.ext (show 2 * (i / 2) + 1 = i by omega))

/-- The control: outside `[-512, 512)` the low value is read back wrong, as 600 beside a zero reads as -424. So the
range of the masks is what lets two values share an element. -/
theorem unpack_out_of_range : unpackLow (((600 : ℤ) : Fq) + 1024 * ((0 : ℤ) : Fq)) = -424 := by
  have hv : (((600 : ℤ) : Fq) + 1024 * ((0 : ℤ) : Fq)).valMinAbs = 600 := by
    rw [ZMod.valMinAbs_spec]
    have hq : ((q : ℕ) : ℤ) = 8380417 := by norm_num [q]
    refine ⟨by push_cast; ring, ?_, ?_⟩ <;> rw [hq] <;> norm_num
  unfold unpackLow; rw [hv]; norm_num

/-- The signature that the coordinator assembles from the values it opened in `ℤ/q`: the view of the attempt, and the mask read
back from the opened packed mask. -/
def signatureOf (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (view : Gyre.Online.View) (mbar : Fin 640 → Fq) :
    Sig :=
  let mq := unpackMask mbar
  let z : Vec 5 Fq := fun i => (((view.2.1 i).val / 8 : ℕ) : Fq) - 523776 - mq i
  ⟨ct, z, fun k => highBits (A.app z - scale c (scaleUp (high t))) k ≠ view.1 k⟩

/-- **The assembled signature is the attempt's.** With the packed mask of an `m` with values in `[-292, 283]` opened, as the locks
open it, the coordinator's signature is the one that the attempt gives, which the stock verifier accepts when the attempt
passes (`GyreHelped.signs`). -/
theorem signatureOf_modq (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (view : Gyre.Online.View)
    (m : Vec 5 ℤ) (hm : ∀ i, -292 ≤ m i ∧ m i ≤ 283) :
    signatureOf A t ct c view (packMask (modq m)) = Gyre.Online.signature A t ct c view m := by
  unfold signatureOf
  rw [unpackMask_packMask m hm]
  rfl

/-- The same for every mask that an attempt draws: its values lie in `[-292, 283]`. -/
theorem signatureOf_mask (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (view : Gyre.Online.View) {e : Pair}
    (he : e ∈ maskKey.support) :
    signatureOf A t ct c view (packMask (modq e.1)) = Gyre.Online.signature A t ct c view e.1 :=
  signatureOf_modq A t ct c view e.1 (inRange_of_mem he).1

end GyreHelped.Witness
