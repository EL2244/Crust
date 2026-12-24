import GyreHelped.Proof.Layer.KGroups3
import GyreHelped.Proof.Layer.KStep
import GyreHelped.Proof.Layer.Locks
/-! # The message that closes round 3

When the last honest signer sends round 3, round 2 has closed, so the online attempt is open at the reply's high bits and
the middle host knows the true `V(c*)`. Its message is then what the sum of the honest signers' parts lacks, for seeds that are
its draws moved by a fixed offset: no offset for an open lock, and what the corrupt parties add less `⟨Kᵢ, V(c*) - V*⟩` for
a shut one. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped BigOperators

variable {H : Bytes → Out} {L : LockField} {N : ℕ} {T : ℕ} {a : Rho × Mat} {s : Pair} {C : Finset (Fin N)}
  {K : Fin N → Fin L.ℓ → L.F} {key : Fin N → KeyShare L N} {n : ℕ} {r : SimNonce L N} {o : GNonce}
  {fins : List (Closed L N)} {msg : Bytes} {e : Fin 308 → Fq}

/-- Once round 2 has closed, the records show the attempt's true values at the reply's challenge, and its mask if the
replies are the true values and pass the test. -/
theorem NonceInv.of_closed2 (hi : NonceInv H L T a s C key n r o fins) (hc : Closed2 L C r msg e) :
    ∃ h : Hidden, o.hid = some h ∧ r.w1.getD 0 = rounded r.d (scaled a.2 h.1 (image a.2 h.2.2) h.2.1) h.2.1 ∧
      (r.opened.getD (0, none)).1 = (h.1 + 8 • scale (chalAt H L a s r msg e) (modq s.1),
        scaled a.2 h.1 (image a.2 h.2.2) h.2.1 - 16 • scale (chalAt H L a s r msg e) (modq s.2)) ∧
      (e = packE (digits r.d (r.w1.getD 0)) →
        pass3 H L a s r msg e (r.opened.getD (0, none)).1.1 (r.opened.getD (0, none)).1.2 →
        (r.opened.getD (0, none)).2.getD 0 = h.2.2.1) := by
  obtain ⟨t, ht, rfl⟩ := hi.att_of_closed1 fun i hi' => (hc i hi').1
  obtain ⟨h, hh, -, hmu, hout, hw, h0, h1⟩ := hi.of_att_some ht
  rcases hop : t.opened with _ | w
  · exact absurd hc ((h0 hop).2 e)
  obtain ⟨e', hc', -, hr⟩ := h1 w hop
  obtain ⟨i, hiP⟩ := hi.nonempty
  obtain rfl : e = e' := Option.some.inj ((hc i hiP).2.symm.trans (hc' i hiP).2)
  have hs := congrArg Prod.fst hout
  have hw1 : t.shown.1.1 = rounded r.d (scaled a.2 h.1 (image a.2 h.2.2) h.2.1) h.2.1 := by
    have := congrArg (fun z => z.1.1) hs
    simp only [outcome] at this
    split at this <;> exact this
  have hch : Wrapped.chal H t.mu (highOfPacked r.d e) = chalAt H L a s r t.msg e := by rw [hmu]; rfl
  refine ⟨h, hh, by rw [hw, Option.getD_some, hw1], ?_, fun he hp => ?_⟩
  · rw [hr, Option.getD_some, ← hch]; rfl
  · have hh1 : highOfPacked r.d e = t.shown.1.1 := by rw [he, highOfPacked_packE, hw, Option.getD_some]
    rw [hr, Option.getD_some] at hp ⊢
    have e2 : (openAt H a s r.d t h e).2 = t.shown.2 := by unfold openAt; dsimp only; rw [if_pos hh1]
    rw [e2]
    have hp' : Passes r.d (image a.2 s) (Wrapped.chal H t.mu (highOfPacked r.d e)) (highOfPacked r.d e,
        h.1 + 8 • scale (Wrapped.chal H t.mu (highOfPacked r.d e)) (modq s.1),
        scaled a.2 h.1 (image a.2 h.2.2) h.2.1 - 16 • scale (Wrapped.chal H t.mu (highOfPacked r.d e)) (modq s.2)) := by
      rw [hch]; rw [← hch]; unfold pass3 at hp; rw [← hch] at hp; exact hp
    rw [hh1, hw1] at hp'
    unfold Wrapped.chal at hp'
    have : t.shown = (outcome H a s r.d t.mu h).1 := hs
    rw [this]
    unfold outcome
    dsimp only
    rw [if_pos hp']
    rfl

/-- The seeds and masks of round 3 under the digest `d3`: the draws `gs` moved by `off`, with the value of `G` there from the
table, or from `fr` at a new point. -/
def seedsAt (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (d3 : D3) (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) (i : Fin N) :
    L.F × (Fin 640 → Fq) := (gs i, (tbl (d3, i, gs i)).getD (fr i))

/-- The parts that the honest signers add in round 3 sum to the packed mask `m̄`, their masks and the locks, less the corrupt parts. -/
theorem sum_kn3 (hk : KeysFit L T a s K key) (hT : #r.S = T) {h : Hidden} {share : Fin N → Share L N}
    (hsh : ∑ i ∈ r.S \ C, share i = totalOf L a K r.d h - r.corrupt C) (sd : Fin N → L.F × (Fin 640 → Fq)) (d : Tail3) :
    ∑ i ∈ r.S \ C, kn3 H L a s K key r share sd d i =
      (packMask (modq h.2.2.1) - (r.corrupt C).2.2.2.1 + ∑ i ∈ r.S \ C, (sd i).2, fun i =>
        let c := chalAt H L a s r d.1 d.2.1
        let x := scaled a.2 h.1 (image a.2 h.2.2) h.2.1
        let Vc := L.pack (packE (digits r.d (rounded r.d x h.2.1)), h.1 + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2))
        if i ∈ r.S then (if i ∈ C then dot L (K i) (Vc - pubPart L c (image a.2 s)) - lockCorrupt L C key r c i
          else (sd i).1 + dot L (K i) (Vc - L.pack (d.2.1, d.2.2.1, d.2.2.2)) - lockCorrupt L C key r c i) else 0) := by
  have hm : ∑ i ∈ r.S \ C, (share i).2.2.2.1 = packMask (modq h.2.2.1) - (r.corrupt C).2.2.2.1 := by
    have := congrArg (fun z : Share L N => z.2.2.2.1) hsh
    simp only [Prod.fst_sum, Prod.snd_sum] at this
    exact this
  have ht : ∀ i ∈ r.S, ∑ j ∈ r.S \ C, (share j).2.2.2.2 i =
      dot L (K i) (L.pack (packE (digits r.d (rounded r.d (scaled a.2 h.1 (image a.2 h.2.2) h.2.1) h.2.1)), h.1,
        scaled a.2 h.1 (image a.2 h.2.2) h.2.1)) - (r.corrupt C).2.2.2.2 i := fun i _ => by
    have := congrArg (fun z : Share L N => z.2.2.2.2 i) hsh
    simp only [Prod.snd_sum, Finset.sum_apply] at this
    exact this
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simp only [kn3, known3, sum_add_distrib, hm]
  · rw [Prod.snd_sum]
    exact lock_sum_honest L a.2 s K (fun i => (sd i).1) _ _ (fun i _ k => hk.2 r.S hT i k) ht

/-- **The message that closes round 3**, in the mode with keys. -/
theorem close3_eq {u : MidSt L N} (hk : KeysFit L T a s K key) (hi : NonceInv H L T a s C key n r o u.2)
    (ho : u.1.2.nonces[n]? = some o) (hc : Closed2 L C r msg e) {j : Fin N} {psi : Vec 5 Fq} {psi' : Vec 6 Fq}
    (hp : pass3 H L a s r msg e psi psi') (v3 : Fin N → Option (Vec 5 Fq × Vec 6 Fq)) :
    ∃ (h : Hidden) (off : Fin N → L.F), o.hid = some h ∧ ∀ z : Draws3 L N,
      let res := close3 L a s C K key (shutG L (some K) u.1.1.table z) n j psi psi' u z { r with v3 := v3 } msg e
        (chalAt H L a s r msg e)
      let sd := seedsAt u.1.1.table (n, msg, e, psi, psi') (z.1 + off) z.2.1
      (∀ share : Fin N → Share L N, ∑ i ∈ r.S \ C, share i = totalOf L a K r.d h - r.corrupt C →
        res.1 = ∑ i ∈ r.S \ C, kn3 H L a s K key r share sd (msg, e, psi, psi') i - ∑ i ∈ (r.S \ C).erase j, r.sent3 i) ∧
      (∀ k, ¬ (k.1 = (n, msg, e, psi, psi') ∧ k.2.1 ∈ r.S \ C ∧ k.2.2 = (sd k.2.1).1) → res.2.1 k = u.1.1.table k) ∧
      ∃ f, res.2.2 = some f ∧ f.d3 = (n, msg, e, psi, psi') ∧ ∀ i ∈ r.S \ C, (f.seed K i, f.G i) = sd i := by
  obtain ⟨h, hh, hw, hop, hmask⟩ := hi.of_closed2 hc
  have hV : L.pack (packE (digits r.d (r.w1.getD 0)), (r.opened.getD (0, none)).1.1, (r.opened.getD (0, none)).1.2) =
      L.pack (packE (digits r.d (rounded r.d (scaled a.2 h.1 (image a.2 h.2.2) h.2.1) h.2.1)),
        h.1 + 8 • scale (chalAt H L a s r msg e) (modq s.1),
        scaled a.2 h.1 (image a.2 h.2.2) h.2.1 - 16 • scale (chalAt H L a s r msg e) (modq s.2)) := by rw [hw, hop]
  by_cases hopen : L.pack (e, psi, psi') =
      L.pack (packE (digits r.d (r.w1.getD 0)), (r.opened.getD (0, none)).1.1, (r.opened.getD (0, none)).1.2)
  · refine ⟨h, 0, hh, fun z => ?_⟩
    have hinj := L.inj hopen
    have hm : (r.opened.getD (0, none)).2.getD 0 = h.2.2.1 :=
      hmask (congrArg Prod.fst hinj) (by
        rw [← show psi = _ from congrArg (fun z => z.2.1) hinj, ← show psi' = _ from congrArg (fun z => z.2.2) hinj]
        exact hp)
    unfold close3
    dsimp only
    rw [if_pos hopen, add_zero]
    refine ⟨fun share hsh => ?_, fun k hk' => if_neg hk', _, rfl, rfl, fun i _ => rfl⟩
    rw [sum_kn3 hk hi.card hsh]
    dsimp only
    rw [← hV, hopen, hm]
    congr 2
    funext i
    simp only [sub_self, dot_zero, add_zero]
    rfl
  · refine ⟨h, fun i => lockCorrupt L C key r (chalAt H L a s r msg e) i - dot L (K i)
      (L.pack (packE (digits r.d (r.w1.getD 0)), (r.opened.getD (0, none)).1.1, (r.opened.getD (0, none)).1.2) -
        L.pack (e, psi, psi')), hh, fun z => ?_⟩
    have hmask' : u.1.2.mask n = packMask (modq h.2.2.1) := by
      obtain ⟨d, att, hid⟩ := o
      obtain rfl : hid = some h := hh
      simp only [GState.mask, ho]
    unfold close3
    dsimp only
    rw [if_neg hopen]
    refine ⟨fun share hsh => ?_, fun k _ => rfl, _, rfl, rfl, fun i hi' => ?_⟩
    · rw [sum_kn3 hk hi.card hsh]
      dsimp only
      rw [← hV, hmask']
      congr 2
      · congr 1
        refine sum_congr rfl fun i hi' => ?_
        simp only [shutG, if_pos hi', seedsAt, Pi.add_apply, add_sub_assoc]
        rfl
      · funext i
        simp only [seedsAt, Pi.add_apply]
        split_ifs
        · rfl
        · abel
        · rfl
    · simp only [Closed.seed, shutG, if_pos hi', seedsAt, Pi.add_apply, add_sub_assoc, if_true]
      rfl

end GyreHelped.Layer
