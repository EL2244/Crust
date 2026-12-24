import Refine.MoulinSealedBound.Keys.Starts.Witness
import Refine.MoulinSealedBound.Keys.Fresh.WitnessProof
/-! # The run to a signature asks for six starts -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys.Starts
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes (Bid)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making MoulinMajority.Sealed.OnBytes.Keys.Making.Seen
open MoulinMajority.Sessions (types)
open MoulinMajority.ByteMove.Run (Tri Sit zeros lvl all_rounds lvl_out lvl_next lvl_self lvl_other)
open Moulin.Proof.Box (Ora)

open Refine.MoulinSealedBound.Keys.Fresh (Tidy sound_calling forgedFree)
abbrev low : Sit := ⟨0, by decide⟩
theorem calls_calling {G : Setup} (o : Call G → Bool) (l : List (Party G × (Command (types G Unit) ⊕ Bid))) (n) :
    Law.Calls o (calling l) n ↔ l.countP (fun x => o (.step x.1 0 x.2)) ≤ n := by
  induction l generalizing n with
  | nil => simp [calling, Law.Calls]
  | cons x l ih =>
    simp only [calling, Law.Calls, ih, List.countP_cons, forall_const]
    cases o (.step x.1 0 x.2) <;> simp
    omega
theorem d₁ : decodeParts (encode parts) = some parts := MoulinMajority.ByteMove.Run.Ideal.decode_short (by rw [parts_eq]; decide) (by rw [parts_eq]; decide)
theorem d₂ : decodeParts (encode partsB) = some partsB := MoulinMajority.ByteMove.Run.Ideal.decode_short (by decide) (by decide)
theorem shape_B : site.shape (G := Tri) partsB = some (.batch univ ⟨0, 0, 0, 0, 0⟩ ⟨4, 0, 0⟩, zeros 64) := by
  have s : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 0 :=
    filter_true_of_mem fun j _ => by rcases MoulinMajority.ByteMove.Run.Walk.sit j with rfl | rfl | rfl <;> decide
  refine (if_pos ⟨rfl, by rw [show site.home = 0 from rfl, s, sorted_points]⟩).trans ((if_pos rfl).trans ?_)
  rw [show site.home = 0 from rfl, s, MoulinMajority.Witness.trio_on_zero]; rfl
theorem leads_at {S U k} {j : Sit} : leads site (.step j 0 (moveAt S U k j)) ↔ k = 28 ∧ j = low := by
  unfold moveAt bid
  split_ifs with a b c
  · simp only [leads, d₁, Option.bind_some, shape_parts, decide_eq_true_eq]
    exact iff_of_false (fun ⟨_, _, e, v⟩ => by cases e; cases v.1) (by omega)
  · exact iff_of_false nofun (by omega)
  · simp only [leads, d₂, Option.bind_some, shape_B, decide_eq_true_eq, c, true_and]
    have : ((univ : Finset Sit) \ Tri.corrupt).min = some low := by
      rw [show Tri.corrupt = ∅ from rfl, sdiff_empty]
      exact le_antisymm (min_le (mem_univ low)) (Finset.le_min fun j _ => WithTop.coe_le_coe.2 (Nat.zero_le j.val))
    exact ⟨fun ⟨_, _, e, v⟩ => by cases e; exact Option.some.inj (v.2.symm.trans this), fun e => ⟨_, _, rfl, rfl, e ▸ this⟩⟩
  all_goals exact iff_of_false nofun (by omega)
theorem named_at {S U k} {j : Sit} : Fresh.named (G := Tri) (.step j 0 (moveAt S U k j)) = if k = 0 then [(j, [1], 0, 0)] else if k = 28 then [(j, [2], 0, 0)] else [] := by
  unfold moveAt bid
  split_ifs <;> first | omega | rfl | (simp only [Fresh.named, Refine.Moulin.part, d₁, d₂]; rfl)
theorem count_le {β γ : Type} {l : List β} {f : β → List γ} (n : (l.flatMap f).Nodup) (o : β → Bool) (I : Finset γ) (h : ∀ x ∈ l, o x → ∃ y ∈ f x, y ∈ I) : l.countP o ≤ #I := by
  induction l generalizing I with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.flatMap_cons] at n
    have n' := (List.nodup_append.1 n).2.1
    cases e : o x
    · simpa [e] using ih n' I fun y m => h y (.tail _ m)
    obtain ⟨y, my, iy⟩ := h x (.head _) e
    rw [List.countP_cons_of_pos e, ← card_erase_add_one iy]
    refine Nat.add_le_add_right (ih n' _ fun z m v => ?_) _
    obtain ⟨u, mu, iu⟩ := h z (.tail _ m) v
    exact ⟨u, mu, mem_erase.2 ⟨fun q => List.disjoint_of_nodup_append n my (q ▸ List.mem_flatMap.2 ⟨z, m, mu⟩), iu⟩⟩
theorem counted {S U} {l : List (Sit × (Command (types Tri Unit) ⊕ Bid))} (h : ∀ x ∈ l, ∃ k, x.2 = moveAt S U k x.1) (n : (l.flatMap fun x => Fresh.named (G := Tri) (.step x.1 0 x.2)).Nodup) :
    Law.Calls opens (calling l) 6 ∧ Law.Calls (leads site) (calling l) 1 := by
  refine ⟨(calls_calling ..).2 ((count_le n _ ((univ : Finset (Sit × Bool)).image fun y => (y.1, [if y.2 then 1 else 2], 0, 0)) fun x m v => ?_).trans
    (card_image_le.trans (by decide))), (calls_calling ..).2 ((count_le n _ {(low, [2], 0, 0)} fun x m v => ?_).trans (card_singleton _).le)⟩ <;> obtain ⟨k, e⟩ := h x m <;> rw [e] at v ⊢
  · rw [named_at]
    split_ifs with a b
    exacts [⟨_, .head _, mem_image.2 ⟨(x.1, true), mem_univ _, rfl⟩⟩, ⟨_, .head _, mem_image.2 ⟨(x.1, false), mem_univ _, rfl⟩⟩,
      by revert v; unfold moveAt bid; split_ifs <;> first | omega | nofun]
  · obtain ⟨rfl, q⟩ := leads_at.1 v
    exact ⟨_, by rw [named_at]; exact .head _, by rw [q]; exact mem_singleton_self _⟩
theorem led {S U} {l : List (Sit × (Command (types Tri Unit) ⊕ Bid))} (m : (low, moveAt S U 28 low) ∈ l) : ¬ Law.Calls (leads site) (calling l) 0 := fun h =>
  List.countP_eq_zero.1 (Nat.le_zero.1 ((calls_calling ..).1 h)) _ m ((leads_at (S := S) (U := U)).2 ⟨rfl, rfl⟩)
theorem sparingSigns : SparingSigns := fun wide => by
  have wp := wishes; have us := using_holds; have mk := making_holds
  obtain ⟨S, U, ok, ok'⟩ := scriptPart
  obtain ⟨f, tb⟩ := tableNext S.g S.T U.T S.key ok.plain ok'.plain
  obtain ⟨a, q, -, st⟩ := tb 0
  let o : (z : Making.Octet Tri) → Making.Octet.Ans Tri z := tableWith S.g f U.T 0
  have all := all_rounds (N := 55) (X := fun n D => ∃ l, ((∀ x ∈ l, MoulinSealedBound.Short (Prod.snd x)) ∧ Tidy n D l ∧ (∀ x ∈ l, ∃ k, x.2 = moveAt S U k x.1) ∧ (28 < lvl n D low → (low, moveAt S U 28 low) ∈ l)) ∧ Runs S U n D (told (tableWith S.g f U.T 0) l start))
    (fun n hn D j hj ⟨l, s, h⟩ => ⟨l ++ [(j, moveAt S U n j)], ⟨fun x m => (List.mem_append.1 m).elim (s.1 x) fun m => List.mem_singleton.1 m ▸ move_short wide ok'.home hn j, s.2.1.step hj,
      fun x m => (List.mem_append.1 m).elim (s.2.2.1 x) fun m => List.mem_singleton.1 m ▸ ⟨n, rfl⟩, fun v => by
        by_cases e : low = j
        · subst e
          by_cases q : n = 28
          · subst q; simp
          · rw [lvl_self] at v; exact List.mem_append_left _ (s.2.2.2 (by rw [lvl_out hj]; omega))
        · exact List.mem_append_left _ (s.2.2.2 (lvl_other e ▸ v))⟩, by
      rw [told_snoc]
      generalize told (tableWith S.g f U.T 0) l start = c at h ⊢
      obtain ⟨u, e, cl⟩ := st c j (moveAt S U n j) h.clear (h.may hj)
      have dk := h.desk j; rw [lvl_out hj] at dk
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := Seen.moves ok ok' formPart formNext (q j) hn dk
      dsimp only
      rw [e]
      exact h.step hj cl d₁ d₂ d₃ d₄ d₅⟩)
    (fun n _ ⟨l, s, h⟩ => ⟨l, ⟨s.1, ⟨s.2.1.1, s.2.1.2.1, fun z m => by simpa only [lvl_next] using s.2.1.2.2 z m⟩, s.2.2.1, by simpa only [lvl_next] using s.2.2.2⟩, h.next⟩)
    ⟨[], ⟨nofun, ⟨nofun, List.nodup_nil, nofun⟩, nofun, fun v => by rw [lvl_out (notMem_empty _)] at v; omega⟩, runs_start⟩ 55 le_rfl
  obtain ⟨l, ⟨s, tidy, shape, lead⟩, h⟩ := all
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
  refine ⟨Tri, site, tablesAt o, l, S.key, [], one, U.σ, seed, 0, hT, MoulinMajority.Witness.trio_on_zero, by decide, sound_calling l tidy.1 [] (by simpa using tidy.2.1),
    (counted shape tidy.2.1).1, (counted shape tidy.2.1).2, led (lead (by rw [lv]; omega)), ((), w), mw,
    rel.sound, lg ▸ e₅, ⟨_, _, fun i => ⟨lg ▸ hz i, lg ▸ h.sixth i (by rw [lv]; omega)⟩, ok'.signed _ _ (fun j => ⟨_, rfl⟩) fun _ => rfl⟩, ok'.valid _, [0], ?_⟩
  rw [won _ (ok'.valid [0]), lg]
  exact congrArg PMF.pure (eq_true fun ⟨k, P, ts, v₁, v₂, _, v₃⟩ => e₆ ⟨k, P, ts, v₁, v₂, v₃⟩)
theorem oneKey : OneKey := fun T R task kind => by
  intro A
  have len : (univ \ (sized R).corrupt).toList.length = 17 := by rw [length_toList]; show #((univ : Finset (Fin 25)) \ univ.filter (·.val < 8)) = 17; decide
  have few (o : Call (sized R) → Bool) (i) {n} (h : 17 ≤ n) : Law.Calls o (A i) n :=
    (calls_calling ..).2 (List.countP_le_length.trans (by rw [List.length_map, len]; exact h))
  refine ⟨fun h => ?_, fun h => ⟨⟨fun i => few _ i (by norm_num), fun i => few _ i h⟩, le_rfl, fun i => ⟨few _ i (by norm_num), few _ i (by norm_num), sound_calling _ ?_ [] ?_⟩⟩⟩
  · have := (calls_calling ..).1 (h.1.2 fun _ => none)
    rwa [List.countP_eq_length.2 fun x m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact decide_eq_true kind, List.length_map, len] at this
  · exact fun x m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; nofun
  · rw [List.append_nil, List.flatMap_map]
    exact List.nodup_flatMap.2 ⟨fun _ _ => List.nodup_singleton _, (nodup_toList _).imp fun ne => by simpa [Function.onFun, Fresh.named] using ne.symm⟩
end Refine.MoulinSealedBound.Keys.Starts
