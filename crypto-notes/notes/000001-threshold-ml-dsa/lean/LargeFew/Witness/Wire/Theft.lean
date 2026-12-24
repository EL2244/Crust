import LargeFew.Witness.Wire.Play
import MoulinTables.Proof.Honest.Point

/-! # With no honest signer a hand-off gives the key -/
noncomputable section
namespace LargeFew.Witness
open Common Common.KeyOnly Finset Function Classical LargeFew.Wire LargeFew.Wire.Fresh LargeFew.Plays
open MoulinTables (Name KeyTest Position committed offset)
open MoulinTables.Honest (still quiet)
open MoulinCores (signature commitment Valid)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {G : Outer R} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key}

/-- At the total noise (-o₀, 0) and the shift zero, the first candidate is zero and the signature is valid. -/
theorem point_signs (P : MoulinTables.Profile) (hP : P.rank = Moulin.ranked) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (msg : Bytes) (x : Position)
    (hx : x.commit = committed 16 key.1.2 0 [key.1.2.app (-offset 0)]) : let ct := commitment H key.pub.pk msg 0; let c := sampleInBall (H ct)
    P.chosen key.1.2 x.commit still 0 = 0 ∧ P.candidate key.1.2 x.commit still 0 = 0 ∧
      Valid H key.pub.pk msg (signature key.pub ct c 0 (modq (scale c key.2.1))) := by
  let V : MoulinTables.Vault P := { nonces := fun _ => ⟨⟨0, 0⟩, 0, 0, -offset 0⟩ }
  let l : MoulinTables.Listing P := ⟨∅, msg, 0, []⟩
  have q : (quiet key.1.2 (-offset 0)).1 = 0 := sub_self _
  have hw : x.commit = committed 16 key.1.2 (quiet key.1.2 (V.nonces x.attempt).mask).1 [key.1.2.app (-offset 0)] := by rw [hx]; exact congrArg (committed 16 _ · _) q.symm
  have hd : [key.1.2.app (-offset 0)].sum = (quiet key.1.2 (V.nonces x.attempt).mask).2 := List.sum_singleton
  obtain ⟨a, b⟩ := MoulinTables.Honest.quiet_candidate hP (r := 16) (by norm_num) (by simp) hd hw
  have v := MoulinTables.completes P H key V l x still 0 _ 16 _ hd hw (MoulinTables.Honest.quiet_formed (H := H) (l := l) hP (by norm_num) (by simp) hd hw h1 h2)
  simp only [MoulinTables.sigAt, MoulinTables.chalAt, MoulinTables.hashAt, b] at v
  rw [MoulinTables.Profile.assemble, show P.candidate key.pub.1.2 x.commit still 0 = 0 from b, show P.chosen key.pub.1.2 x.commit still 0 = 0 from a,
    MoulinTables.Honest.still_int, show (quiet key.1.2 (V.nonces x.attempt).mask).1 = 0 from q] at v
  rw [show ∀ u : Vec 5 Fq, (V.nonces x.attempt).mask + u + 0 + 0 + offset 0 = u from fun u => by show -offset 0 + u + 0 + 0 + offset 0 = u; abel] at v
  exact ⟨a, b, v⟩
theorem fixed_challenge (k : PK) (msg : Bytes) (w : High) : fixed (V := fun _ => Out) H (digest call k msg >>= fun mu => challengeOf call mu w : Common.P _) =
    .pure (commitment H k msg w, sampleInBall (H (commitment H k msg w))) := rfl
variable (C) in
/-- What the coordinator forms from the rows of a hand-off and the points of corrupt helpers. -/
def restFrom (x : p.Req) (ν : Named R) (v : p.Helper → Handed R) : Slot R → Rows R := weigh x ∅ fun a => if a ∈ C then (ν.points a).rows 0 else (v a).rows
theorem restFrom_eq (ok : R.Ok) {x : p.Req} (sz : Sized x) (J : Job R) : restFrom C x J.named (fun a => if a ∈ x.helpers \ C then handOf G C C' Cs J x a else ⟨0, 0, 0⟩) =
    rest C C' Cs J x (fun κ => G (.guards κ)) (G (.streams x)) := funext fun s => funext fun z => weigh_congr (fun _ a ha _ => by
  by_cases c : a ∈ C
  · simp only [c, if_true]
  · simp only [c, if_false, if_pos (mem_sdiff.2 ⟨(ok.senders x sz z).2 ha, c⟩), handOf]) s
variable (C) in
/-- Batches and a hand-off, and then a signature with the s₁ that the rows give in the slot s. -/
def theft (x : p.Req) (ν : Named R) (s : Slot R) (msg : Bytes) : Player R (Option Sig) := do
  let k ← prepare C x; let v ← handing C x ν
  k.elim (pure none) fun k => (fun y => some (signature k y.1 y.2 0 (scale y.2 fun i => restFrom C x ν v s (.s₁ i)))) <$>
    (digest call k.pk msg >>= fun mu => challengeOf call mu 0 : Common.P _).via hashing
/-- **Fewer than T corrupt signers are needed.** If all members of S are corrupt, the script forges at some end, under all functions for the hash and the tables. -/
theorem theft_wins (ok : Fine R C ∅ C') {x : p.Req} (fits : Fits x) (cap : #x.allAttempts ≤ Q) (corrupt : x.signers ⊆ Cs) (ν : Named R) {s : Slot R} (hs : s.val < x.slots)
    (hk : KeyTest key.2) (h1 : size key.2.1 ≤ 4) (h2 : size key.2.2 ≤ 4) (msg : Bytes) :
    ∃ r ∈ (played H G C C' Cs Q key (theft C x ν s msg) {}).support, (∃ σ ∈ r.1, Valid H key.pub.pk msg σ) ∧ r.2.book.key ≠ none ∧ msg ∉ r.2.book.signed := by
  refine reach_bind (P := fun a W => (∃ σ ∈ a, Valid H key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed) ((prepared fits hk).mono ?_)
  rintro _ W ⟨rfl, ready, -, -, signed, -⟩
  refine reach_bind ((handed_all ok.ok ok.rings fits cap ν ready 0 fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩).mono ?_)
  rintro _ W' ⟨rfl, S, D, B, K, M, e, -, -⟩
  refine reach_map (reach_hash (fixed_challenge ..) ⟨⟨_, rfl, ?_⟩, by rw [e]; simp [ready.key], by rw [e]; simp [signed]⟩)
  erw [restFrom_eq ok.rings fits.1 (jobOf key ν x 0 W.vault)]
  rw [rows_show ok fits.1 (fun n _ t => by simp [jobOf]) corrupt _ _ hs]
  have v := (point_signs (H := H) ⟨0, 0, 0, 0, 0, 0, ∅, fun _ _ => ∅, fun _ _ => ∅, (0, 0), Moulin.ranked⟩ (Eq.refl Moulin.ranked) h1 h2 msg ⟨0, _, 0⟩ (Eq.refl _)).2.2
  rw [modq_scale] at v
  dsimp only [jobOf, Key.pub] at v ⊢
  exact v

end LargeFew.Witness
