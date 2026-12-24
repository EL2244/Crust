import GyreHelped.Proof.Layer.Groups
import GyreHelped.Proof.Layer.InvKeep
/-! # The pads of round 3 as groups under digests

A signer that has taken round 3 on replies whose test passes has sent under the digest of its message and replies. With its
seed and mask given, the pads of round 3 in the law `kappa` are those of the general rule for groups of senders. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped BigOperators

/-- The digest of round 3 within a nonce: the message and the three replies. -/
abbrev Tail3 := Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq

section Defs
variable (H : Bytes → Out) (L : LockField) {N : ℕ} (a : Rho × Mat) (s : Pair) (C : Finset (Fin N))
  (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- The digest under which signer `i` has sent round 3, if it has taken round 3 on replies whose test passes. -/
def dg3 (r : SimNonce L N) (i : Fin N) : Option Tail3 :=
  match r.msg1 i, r.e2 i, r.v3 i with
  | some msg, some e, some v => if pass3 H L a s r msg e v.1 v.2 then some (msg, e, v.1, v.2) else none
  | _, _, _ => none

/-- What signer `i` adds to its pad under a digest of round 3, with the seeds and masks `sd`. -/
def kn3 (r : SimNonce L N) (share : Fin N → Share L N) (sd : Fin N → L.F × (Fin 640 → Fq)) (d : Tail3) (i : Fin N) : Third L N :=
  known3 L a s K key r share (chalAt H L a s r d.1 d.2.1) d.2.1 d.2.2.1 d.2.2.2 (sd i) i
end Defs

variable {H : Bytes → Out} {L : LockField} {N : ℕ} {a : Rho × Mat} {s : Pair} {C : Finset (Fin N)}
  {K : Fin N → Fin L.ℓ → L.F} {key : Fin N → KeyShare L N} {r : SimNonce L N}

theorem dg3_eq_some {i : Fin N} {d : Tail3} : dg3 H L a s r i = some d ↔
    (r.msg1 i = some d.1 ∧ r.e2 i = some d.2.1 ∧ r.v3 i = some (d.2.2.1, d.2.2.2)) ∧
      pass3 H L a s r d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  obtain ⟨m, e, p, p'⟩ := d
  unfold dg3
  split
  · rename_i m' e' v h1 h2 h3
    obtain ⟨v1, v2⟩ := v
    rw [h1, h2, h3]
    split
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨a, b, c, d⟩ => by subst a b c d; exact ⟨⟨rfl, rfl, rfl, rfl⟩, hp⟩, fun ⟨⟨a, b, c, d⟩, _⟩ => ⟨a, b, c, d⟩⟩
    · rename_i hp
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff]
      rintro ⟨⟨rfl, rfl, rfl, rfl⟩, hp'⟩
      exact hp hp'
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨⟨h1, h2, h3⟩, -⟩
    exact h _ _ _ h1 h2 h3

theorem dg3_of_v3 {i : Fin N} (hv : r.v3 i = none) : dg3 H L a s r i = none := by
  rcases h : dg3 H L a s r i with _ | d
  · rfl
  · simpa [hv] using (dg3_eq_some.1 h).1.2.2

theorem gGrp_dg3 {d : Tail3} (hp : pass3 H L a s r d.1 d.2.1 d.2.2.1 d.2.2.2) :
    gGrp (r.S \ C) (dg3 H L a s r) d = grp3 L C r d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  ext i; simp only [mem_gGrp, dg3_eq_some, grp3, mem_filter, hp, and_true]

theorem gGrp_dg3_fail {d : Tail3} (hp : ¬ pass3 H L a s r d.1 d.2.1 d.2.2.1 d.2.2.2) :
    gGrp (r.S \ C) (dg3 H L a s r) d = ∅ := by
  ext i; simp only [mem_gGrp, dg3_eq_some, hp, and_false, notMem_empty]

section Seeds
variable {share : Fin N → Share L N} {seeds : Fin N → Option (L.F × (Fin 640 → Fq))} {sd : Fin N → L.F × (Fin 640 → Fq)}
  (hs : ∀ i ∈ r.S \ C, dg3 H L a s r i ≠ none → seeds i = some (sd i))
include hs

theorem rev3_eq {d : Tail3} (hp : pass3 H L a s r d.1 d.2.1 d.2.2.1 d.2.2.2) :
    rev3 H L a s C K key r share seeds d.1 d.2.1 d.2.2.1 d.2.2.2 =
      gRev (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share sd) d := by
  funext i
  unfold rev3 gRev
  rw [gGrp_dg3 hp]
  split
  · rename_i hi
    have hi' := mem_gGrp.1 (gGrp_dg3 (C := C) hp ▸ hi)
    rw [hs i hi'.1 (by simp [hi'.2])]
    rfl
  · rfl

theorem comp3Law_eq : comp3Law H L a s C K key r share seeds =
    gComp (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share sd) := by
  funext i
  unfold comp3Law gComp
  split
  · rename_i m e v h1 h2 h3
    by_cases hp : pass3 H L a s r m e v.1 v.2
    · have hd : dg3 H L a s r i = some (m, e, v.1, v.2) := dg3_eq_some.2 ⟨⟨h1, h2, h3⟩, hp⟩
      rw [hd]
      dsimp only
      rw [gGrp_dg3 (d := (m, e, v.1, v.2)) hp, ← rev3_eq hs (d := (m, e, v.1, v.2)) hp]
      simp only [hp, true_and]
    · have hd : dg3 H L a s r i = none := by unfold dg3; rw [h1, h2, h3]; exact if_neg hp
      rw [hd, if_neg fun h => hp h.2.1]
  · rename_i h
    have hd : dg3 H L a s r i = none := by
      rcases e : dg3 H L a s r i with _ | d
      · rfl
      · obtain ⟨⟨h1, h2, h3⟩, -⟩ := dg3_eq_some.1 e
        exact absurd h3 (h _ _ _ h1 h2)
    rw [hd]

theorem pads3Of_eq (c : Fin N → Fin N → Third L N) : pads3Of H L a s C K key r share seeds c =
    gPads (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share sd) c := by
  funext d
  unfold pads3Of gPads
  by_cases hp : pass3 H L a s r d.1 d.2.1 d.2.2.1 d.2.2.2
  · simp only [hp, and_true, ← gGrp_dg3 hp, rev3_eq hs hp]
  · rw [dif_neg fun h => hp h.2, dif_neg (by rw [gGrp_dg3_fail hp]; exact not_nonempty_empty)]
end Seeds

/-- After signer `j` takes round 3 on replies whose test passes, it has sent under their digest. -/
theorem dg3_took {j : Fin N} {msg : Bytes} {e : Fin 308 → Fq} {psi : Vec 5 Fq} {psi' : Vec 6 Fq}
    (hm : r.msg1 j = some msg) (he : r.e2 j = some e) (hp : pass3 H L a s r msg e psi psi') (sent : Fin N → Third L N) :
    dg3 H L a s (r.took3 j psi psi' sent) = update (dg3 H L a s r) j (some (msg, e, psi, psi')) := by
  funext i
  by_cases hi : i = j
  · subst hi
    rw [update_self]
    exact dg3_eq_some.2 ⟨⟨hm, he, update_self ..⟩, hp⟩
  · rw [update_of_ne hi]
    unfold dg3
    have : (r.took3 j psi psi' sent).v3 i = r.v3 i := update_of_ne hi _ _
    rw [this]; rfl

/-- After signer `j` takes round 3 on replies whose test fails, nothing more is sent. -/
theorem dg3_took_fail {j : Fin N} {msg : Bytes} {e : Fin 308 → Fq} {psi : Vec 5 Fq} {psi' : Vec 6 Fq}
    (hm : r.msg1 j = some msg) (he : r.e2 j = some e) (hv : r.v3 j = none) (hp : ¬ pass3 H L a s r msg e psi psi')
    (sent : Fin N → Third L N) : dg3 H L a s (r.took3 j psi psi' sent) = dg3 H L a s r := by
  funext i
  by_cases hi : i = j
  · subst hi
    rw [dg3_of_v3 hv]
    rcases h : dg3 H L a s (r.took3 i psi psi' sent) i with _ | d
    · rfl
    · obtain ⟨⟨h1, h2, h3⟩, hp'⟩ := dg3_eq_some.1 h
      have e1 : d.1 = msg := Option.some.inj (h1.symm.trans hm)
      have e2 : d.2.1 = e := Option.some.inj (h2.symm.trans he)
      have e3 : (d.2.2.1, d.2.2.2) = (psi, psi') := Option.some.inj (h3.symm.trans (update_self ..))
      rw [e1, e2, (Prod.mk.inj e3).1, (Prod.mk.inj e3).2] at hp'
      exact absurd hp' hp
  · unfold dg3
    have : (r.took3 j psi psi' sent).v3 i = r.v3 i := update_of_ne hi _ _
    rw [this]; rfl

end GyreHelped.Layer
