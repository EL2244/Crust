import Refine.MoulinSealedBound.Keys.Fresh.Witness
import Refine.MoulinSealedBound.Keys.Proof.Whole
import Refine.MoulinSealedBound.Keys.Witness.Run
/-! # The run to a signature copies nothing and repeats no draw -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys.Fresh
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes (Bid)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making MoulinMajority.Sealed.OnBytes.Keys.Making.Seen
open MoulinMajority.Sessions (types)
open MoulinMajority.ByteMove.Run (Tri Sit zeros lvl all_rounds lvl_out lvl_next lvl_self lvl_other)
open Moulin.Proof.Box (Ora)

theorem sound_calling {G : Setup} (l : List (Party G × (Command (types G Unit) ⊕ Bid))) (h : ∀ x ∈ l, ∀ p p', x.2 ≠ .inr (.copy p p')) :
    ∀ L, (l.flatMap (fun x => named (.step x.1 0 x.2)) ++ L).Nodup → Sound (calling l) L := by
  induction l with
  | nil => exact fun _ _ => trivial
  | cons x l ih =>
    intro L n
    rw [List.flatMap_cons, List.append_assoc] at n
    refine ⟨fun _ _ p p' e => h _ (.head _) p p' (Call.step.inj e).2.2, fun z m m' => List.disjoint_of_nodup_append n m (List.mem_append_right _ m'),
      fun _ => ih (fun y m => h y (.tail _ m)) _ ?_⟩
    exact (List.perm_append_comm_assoc ..).nodup_iff.1 n
/-- No copy, and the draws so far are those of the two starts of each party. -/
def Tidy (n : ℕ) (D : Finset Sit) (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) : Prop := (∀ x ∈ l, ∀ p p', x.2 ≠ .inr (.copy p p')) ∧
  (l.flatMap fun x => named (G := Tri) (.step x.1 0 x.2)).Nodup ∧
  ∀ z ∈ l.flatMap fun x => named (G := Tri) (.step x.1 0 x.2), z.2.1 = [1] ∧ 0 < lvl n D z.1 ∨ z.2.1 = [2] ∧ 28 < lvl n D z.1
theorem Tidy.step {S U n D l} {j : Sit} (h : Tidy n D l) (hj : j ∉ D) : Tidy n (insert j D) (l ++ [(j, moveAt S U n j)]) := by
  have d₁ : decodeParts (encode parts) = some parts := MoulinMajority.ByteMove.Run.Ideal.decode_short (by rw [parts_eq]; decide) (by rw [parts_eq]; decide)
  have d₂ : decodeParts (encode partsB) = some partsB := MoulinMajority.ByteMove.Run.Ideal.decode_short (by decide) (by decide)
  have up (i) : lvl n D i ≤ lvl n (insert j D) i := by
    by_cases e : i = j
    · rw [e, lvl_self, lvl_out hj]; omega
    · rw [lvl_other e]
  have new : named (G := Tri) (.step j 0 (moveAt S U n j)) = if n = 0 then [(j, [1], 0, 0)] else if n = 28 then [(j, [2], 0, 0)] else [] := by
    unfold moveAt bid
    split_ifs <;> first | omega | rfl | (simp only [named, Refine.Moulin.part, d₁, d₂]; rfl)
  refine ⟨fun x m p p' => (List.mem_append.1 m).elim (fun m => h.1 x m p p') fun m => ?_, ?_, fun z m => ?_⟩
  · rw [List.mem_singleton.1 m]; unfold moveAt bid; dsimp only; split_ifs <;> nofun
  · rw [List.flatMap_append, List.flatMap_singleton, new]
    refine List.nodup_append.2 ⟨h.2.1, by split_ifs <;> simp, fun z m z' m' e => ?_⟩
    subst e
    have := h.2.2 z m
    split_ifs at m' <;> simp only [List.mem_singleton, List.not_mem_nil] at m' <;> subst m' <;> rw [lvl_out hj] at this <;> simp_all
  · rw [List.flatMap_append, List.flatMap_singleton, new] at m
    refine (List.mem_append.1 m).elim (fun m => (h.2.2 z m).imp (.imp_right (·.trans_le (up _))) (.imp_right (·.trans_le (up _)))) fun m => ?_
    split_ifs at m <;> simp only [List.mem_singleton, List.not_mem_nil] at m <;> subst m <;> rw [lvl_self]
    exacts [.inl ⟨rfl, by omega⟩, .inr ⟨rfl, by omega⟩]
theorem soundSigns : SoundSigns := fun wide => by
  have wp := wishes; have us := using_holds; have mk := making_holds
  obtain ⟨S, U, ok, ok'⟩ := scriptPart
  obtain ⟨f, tb⟩ := tableNext S.g S.T U.T S.key ok.plain ok'.plain
  obtain ⟨a, q, -, st⟩ := tb 0
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tableWith S.g f U.T 0
  have all := all_rounds (N := 55) (X := fun n D => ∃ l, ((∀ x ∈ l, MoulinSealedBound.Short (Prod.snd x)) ∧ Tidy n D l) ∧ Runs S U n D (told (tableWith S.g f U.T 0) l start))
    (fun n hn D j hj ⟨l, s, h⟩ => ⟨l ++ [(j, moveAt S U n j)], ⟨fun x m => (List.mem_append.1 m).elim (s.1 x) fun m => List.mem_singleton.1 m ▸ move_short wide ok'.home hn j, s.2.step hj⟩, by
      rw [told_snoc]
      generalize told (tableWith S.g f U.T 0) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := st c j (moveAt S U n j) h.clear (h.may hj)
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := Seen.moves ok ok' formPart formNext (q j) hn dk
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃ d₄ d₅⟩)
    (fun n _ ⟨l, s, h⟩ => ⟨l, ⟨s.1, s.2.1, s.2.2.1, fun z m => by simpa only [lvl_next] using s.2.2.2 z m⟩, h.next⟩) ⟨[], ⟨nofun, nofun, List.nodup_nil, nofun⟩, runs_start⟩ 55 le_rfl
  obtain ⟨l, ⟨s, tidy⟩, h⟩ := all
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h.ends ok'
  have lv (j) : lvl 55 ∅ j = 55 := lvl_out (notMem_empty j)
  choose z hz using fun j => h.second j (by rw [lv]; omega)
  have len (x : Dig) : (kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have hT : Suits site Tri (tablesAt o).K := ⟨tri_laid, List.length_replicate, ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    fun _ => Iff.rfl⟩, len, wide⟩
  choose At _ hO hF using fun i => mk Tri (at' site (tablesAt o) (spareAt o) seed 0 0 i) hT
  have hU (i) := us Tri (at' site (tablesAt o) (spareAt o) seed 0 0 i) hT (At i)
  obtain ⟨w, mw, rel⟩ := follows_told (At := At) wp (fun i k => by cases k; exacts [(hU i).1, hO i]) (fun i k => by cases k; exacts [(hU i).2, hF i]) l s
    ⟨⟨([], ()), []⟩, seed, 0, fun _ => {}, false⟩ start ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩, rfl, rfl, rfl, rfl, fun i => ⟨rfl, .nil, rfl, fun _ => .none⟩⟩ e₄
  have lg : w.log = Seen.seen (told (tableWith S.g f U.T 0) l start) := rel.log
  have won (m) (v : fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Ora.a S.key.rho))) m U.σ) = .pure True) :
      fixed (table (tablesAt o)) (forgedFree (S.key, m, U.σ) w.read) = .pure (¬ ExcusedHere w.log S.key m) := by
    show fixed _ ((Prog.via _ _ : Prog _ _ Prop) >>= _) = _
    rw [Hop.fixed_bind, fixed_through _ S.g _ fun _ => rfl]
    erw [v]
    rw [PMF.pure_bind]
    exact congrArg PMF.pure (propext ⟨fun u => u.2.2, fun u => ⟨trivial, show Stored w.log S.key from lg ▸ e₃, u⟩⟩)
  refine ⟨Tri, site, tablesAt o, l, S.key, [], one, U.σ, seed, 0, hT, MoulinMajority.Witness.trio_on_zero, by decide, sound_calling l tidy.1 [] (by simpa using tidy.2.1), ((), w), mw,
    rel.sound, lg ▸ e₅, ⟨_, _, fun i => ⟨lg ▸ hz i, lg ▸ h.sixth i (by rw [lv]; omega)⟩, ok'.signed _ _ (fun j => ⟨_, rfl⟩) fun _ => rfl⟩, ok'.valid _, [0], ?_⟩
  rw [won _ (ok'.valid [0]), lg]
  exact congrArg PMF.pure (eq_true fun ⟨k, P, ts, v₁, v₂, _, v₃⟩ => e₆ ⟨k, P, ts, v₁, v₂, v₃⟩)
end Refine.MoulinSealedBound.Keys.Fresh
