import LargeTables.Proof.Wire.Ends.Real.MessagesValues
import LargeTables.Proof.Wire.Ends.Real.MessagesVia

/-! # The messages of the game are those of the real board -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item)
open MoulinCores (Chal)
open LargeTables.Wire.Sums
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {key : Key} {t : Stock R} {s : State R} {T : Cells R} {j : p.Party}

theorem same_covers {v : View p} {z : Covers R} (h : ∀ i : Fin 16, if i.val < v.list.positions.length then T (.cover (position v i).kit) = some (z i) else z i = 0) :
    Same T (coversWith (fun κ => cell (.cover κ)) v) (pure z) := Same.each_pure fun i => by
  have := h i
  split_ifs at this ⊢
  · exact Same.known this
  · rw [this]; exact Same.refl _
theorem runOps_covers (v : View p) : runOps (R := R) C C' (coversO v) = coversWith (fun κ => cell (.cover κ)) v := by
  simp only [coversO, coversWith, runOps_each, runOps_ite, runOps_pure]
  exact congrArg _ (funext fun _ => if_congr Iff.rfl (runOps_cell C C' (.cover _)) rfl)
/-- A message, from its parts. -/
theorem send_of {m : Mine R} {l : Label p} {J : Job R} {chals : List Chal} {A : Mat} {y : Pair} {b : Blinds R} (B : Rec R) (M : Mem R)
    (hb : Same T (runOps C C' (blindsO l)) (pure b))
    (ht : ∀ x : Finset p.Party → l.Msg R, l.gather j (fun O => m.term j A y l O + x O) = l.gather j fun O => J.term C' b j l O + x O)
    (hs : Same T (toCells g (m.shut C j chals l)) (runOps C C' (shutO C C' j J chals l))) :
    Same T ((·, M) <$> toCells g (m.send C j chals A y l)) ((fun u => (⟨l, u.1⟩, u.2)) <$> runOps C C' (realSend C C' j l J chals B M)) := by
  simp only [Mine.send, realSend, toCells_bind, runOps_bind, toCells_pure, runOps_pure, map_bind, map_pure, runOps_ops, keyed_eq, bodies_eq g C C', add_assoc, ht]
  refine Same.skip hb ?_
  erw [toCells_look, runOps_cell]
  exact (Same.refl _).bind fun _ => (Same.refl _).bind fun _ => hs.bind fun _ => Same.refl _

variable (hR : R.Ok) (K : Kept g C C' key s) (P : Points C' key t s T)
include hR K P
theorem coin_at {L : Listing p} (h : ∀ y ∈ L.all, s.desk.book.mark j y ≠ none) : (t.desk.mine j).coin L.coin = (s.listJob key L).coinAt C' L.coin j := by
  have m : Item.coin L.coin ∈ L.all := List.mem_cons_self
  rw [coin_facts K P hR (h _ m)]
  simp only [Job.coinAt, State.listJob, only, if_pos m]
theorem blind_at {v : View p} (h : ∀ y ∈ v.list.all, s.desk.book.mark j y ≠ none) {i : Fin 16} (hi : i.val < v.list.positions.length) :
    ∃ b, T (.blind (position v i).attempt) = some b ∧ ∀ (bs : Blinds R), bs i = b → ∀ O l, ((t.desk.mine j).attempt (position v i).attempt).blindOf O l =
      ranked ((s.listJob key v.list).blindAt C' bs v i j) O l := by
  obtain ⟨b, hb, e⟩ := blind_eq hR K P (h _ (names_at hi).1)
  refine ⟨b, hb, fun bs k O l => ?_⟩
  simp only [AttemptPoints.blindOf, ranked, e, Job.blindAt, k, State.listJob, only, if_pos (names_at hi).1]
theorem bit_at {v : View p} (h : ∀ y ∈ v.list.all, s.desk.book.mark j y ≠ none) {i : ℕ} (hi : i < v.list.positions.length) :
    ((t.desk.mine j).kit (position v i).kit).bit (cellOf v i) = (s.listJob key v.list).bitAt C' v i j := by
  rw [bit_eq hR K P (h _ (names_at hi).2)]
  simp only [Job.bitAt, Job.Passes, State.listJob, only, if_pos (names_at hi).2, hi, true_and]
  rfl
theorem send_number (B M chals) {v : View p} (h : ∀ y ∈ v.list.all, s.desk.book.mark j y ≠ none) (ne : v.list.positions ≠ []) :
    Same T ((·, M) <$> toCells g ((t.desk.mine j).send C j chals s.desk.matrix 0 (.number v)))
      ((fun u => (⟨.number v, u.1⟩, u.2)) <$> runOps C C' (realSend C C' j (.number v) (s.listJob key v.list) chals B M)) := by
  obtain ⟨b, hb, e⟩ := blind_at hR K P h (i := 0) (List.length_pos_iff.2 ne)
  obtain ⟨z, hz, n⟩ := numbers_eq hR K P h
  refine send_of (b := fun i => if i = 0 then b else 0) B M ?_ (fun x => ?_) ?_
  · simp only [blindsO, runOps_each, runOps_ite, runOps_pure]
    refine Same.each_pure fun i => ?_
    split_ifs with a
    · subst a; erw [runOps_cell]; exact Same.known hb
    · exact Same.refl _
  · refine funext fun l => if_congr Iff.rfl ?_ rfl
    have k := e (fun i => if i = 0 then b else 0) (if_pos rfl) v.list.signers l
    simp only [Pi.add_apply, Mine.term, Job.term, coin_at hR K P h, ← k]
    rfl
  · simp only [Mine.shut, shutO, toCells_bind, runOps_bind, toCells_pure, runOps_pure, runOps_covers, runOps_ops, macs_eq, n]
    refine Same.skip (same_covers hz) ((Same.refl _).bind fun _ => Same.of_eq ?_)
    erw [runOps_own]
    simp only [Spot.read, onTables_bind, bind_assoc]
    rfl
theorem send_release (B M chals) {v : View p} (h : ∀ y ∈ v.list.all, s.desk.book.mark j y ≠ none) (le : v.sent ≤ v.list.positions.length) :
    Same T ((·, M) <$> toCells g ((t.desk.mine j).send C j chals s.desk.matrix 0 (.release v)))
      ((fun u => (⟨.release v, u.1⟩, u.2)) <$> runOps C C' (realSend C C' j (.release v) (s.listJob key v.list) chals B M)) := by
  have one (i : Fin 16) : ∃ b, Released v i → T (.blind (position v i).attempt) = some b ∧ ∀ (bs : Blinds R), bs i = b → ∀ O l,
      ((t.desk.mine j).attempt (position v i).attempt).blindOf O l = ranked ((s.listJob key v.list).blindAt C' bs v i j) O l := by
    by_cases a : Released v i
    · exact (blind_at hR K P h (a.2.trans_le le)).imp fun _ e _ => e
    · exact ⟨0, fun e => (a e).elim⟩
  choose b hb using one
  refine send_of (b := fun i => if Released v i then b i else 0) B M ?_ (fun x => ?_) ?_
  · simp only [blindsO, runOps_each, runOps_ite, runOps_pure]
    refine Same.each_pure fun i => ?_
    split_ifs with a
    · erw [runOps_cell]; exact Same.known (hb i a).1
    · exact Same.refl _
  · refine funext fun i => Prod.ext (funext fun l => ite_congr rfl (fun a => ?_) fun _ => rfl) (funext fun l => ite_congr rfl (fun a => ?_) fun _ => rfl) <;>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Mine.term, Job.term, bit_at hR K P h (a.1.2.trans_le le),
        (hb i a.1).2 (fun i => if Released v i then b i else 0) (if_pos a.1)]
  · simp only [Mine.shut, shutO, toCells_each, runOps_each, toCells_ite, runOps_ite, toCells_pure, runOps_pure, toCells_bind, runOps_map]
    refine Same.of_eq (congrArg _ (funext fun i => ite_congr rfl (fun a => ?_) fun _ => rfl))
    have hi := a.2.trans_le le
    have r : (t.desk.mine j).response (position v i).attempt (chals.getD i 0) = (s.listJob key v.list).responseAt C' chals v i j := by
      rw [response_at hR K P (h _ (names_at hi).1)]
      simp only [Job.responseAt, State.listJob, if_pos hi, only_response (P := (· ∈ v.list.all)) (names_at hi).1]
      rfl
    erw [runOps_own]
    simp only [Spot.read, onTables_bind, map_bind, r]
    rfl

theorem shares_eq (e : t.vault = s.vault) {a m seen} (n : s.named (.attempt a) = some (m, seen)) :
    ∃ u, Named.split C C' (m, seen) = some u ∧ (∀ l, sharesAt t a l = u.shares a s.vault.nonces l) ∧
      ∀ j, s.desk.book.mark j (.attempt a) ≠ none → (t.desk.mine j).shares j a = sharesAt t a j := by
  obtain ⟨i, -⟩ := K.named _ m seen n
  obtain ⟨d, -, w, k⟩ := P.named _ m seen n
  cases m with
  | attempt a' at' x₁ x₂ u y =>
    obtain rfl : a' = a := by simpa [Named.item] using i
    refine ⟨_, rfl, fun l => ?_, fun j hj => ?_⟩
    · simp only [sharesAt, w, Option.map_some, Option.getD_some, Mine.shares, Named.learn, update_self, Split.shares]
      rfl
    · have a₁ := congrArg (·.attempt a') (k j hj)
      have a₂ := congrArg (·.places a') (k j hj)
      simp only [item, only, if_true] at a₁ a₂
      simp only [sharesAt, w, Option.map_some, Option.getD_some, Mine.shares, a₁, a₂]
  | kit => simp [Named.item] at i
  | coin => simp [Named.item] at i

omit hR K P in
theorem partMessages : PartMessages := fun p R C C' g key F =>
  { shares := fun _ _ _ K P e _ _ _ n => shares_eq F.rings K P e n
    commit := fun t s T y B M j a K P h => send_of (b := 0) B M (Same.refl _) (fun x => by
      simp only [Mine.term, Job.term, mu_eq F.rings K P h, State.commitJob, only, if_true]) (Same.refl _)
    send := fun t s T B M j l L chals K P h hl => by
      rcases hl with rfl | ⟨v, rfl, ne, -, rfl | ⟨rfl, le⟩⟩
      · exact send_of (b := 0) B M (Same.refl _) (fun x => by simp only [Mine.term, Job.term, coin_at F.rings K P h]) (Same.refl _)
      · exact send_number F.rings K P B M chals h ne
      · exact send_release F.rings K P B M chals h le
    test := fun t s T j v π chals K P h => by
      obtain ⟨z, hz, n⟩ := numbers_eq F.rings K P h
      rw [holds_eq, n]
      exact Same.skip (same_covers hz) (Same.refl _) }

end LargeTables.Wire.Ends.Real
