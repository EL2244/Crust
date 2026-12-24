import Refine.FrazilRobust.Proof.Safe.Served.Desk
import Refine.SeedEngineFirm.Proof.HonestSearch.BridgeDesk
import Refine.SeedEngineFirm.Proof.Dispute.Bounds
/-! # A desk after a failed tally, and the forms of the steps of a search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Desk Refine.SeedEngineFirm.Dispute
open seed_engine.program.firm (Test Tallied)
variable {P : Plan} {c : relay.Relay} {x : Desk}

/-! ## The log -/
theorem logOf_eq (K : Keeps P c x) : logOf c.desk.log = fun r j => (x.log.getD r []).getD j [] := by rw [← K.desk.2.1]; rfl
theorem full_of (h : FirmOk P) (b : P.run = false) (K : Keeps P c x) (F : Filled P x) (full : x.views.length = rounds P + 1) : Full P c.desk.log := by
  have two := (Bridge.batch_tally h b).2.2.1
  have nx : ∀ n ∈ x.next, 1 ≤ n ∧ (n ≤ rounds P → x.views.length = n) := fun n hn => by
    by_cases q : n ≤ rounds P + 1
    · rcases (K.turn n hn q).1 with a | a
      · rw [a.1] at full; cases full
      · omega
    · omega
  have j := F.join
  rw [if_neg (by simp [b])] at j
  obtain ⟨a, l⟩ := Bridge.Filed.logged h b ⟨⟨K.logs.1, full.le⟩, .inr ⟨List.ne_nil_of_length_pos (by omega),
    j fun e => by have := nx 0 e; omega, nx⟩, fun r a k => F.log r a (K.logs.1 ▸ k)⟩ full
  refine ⟨by simpa [K.logs.1, full] using congrArg List.length K.desk.2.1, fun m hm => ?_, logOf_eq K ▸ l⟩
  exact (List.length_map _).symm.trans (a _ (K.desk.2.1 ▸ List.mem_map_of_mem hm))
theorem eachOf_at {rings : List Batch.Ring} {b l i} (e : eachOf rings b = some l) (hi : i < rings.length) :
    eachOf [rings[i]!] (b.drop (eachBytes (rings.take i))) = some [l[i]!] := by
  induction rings generalizing b l i with
  | nil => cases hi
  | cons r rings ih =>
    obtain ⟨v, ev, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, el, rfl⟩ := Option.map_eq_some_iff.1 e
    cases i with
    | zero => simp [SeedEngineFirm.eachOf, eachBytes, ev]
    | succ i => simpa [eachBytes, Nat.add_comm] using ih el (by simpa using hi)
theorem mapM_of {α β : Type} {f : α → Option β} {g : α → β} {l : List α} (h : ∀ a ∈ l, f a = some (g a)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h a (by simp), ih fun b m => h b (by simp [m])]
/-- A tally that fails fails in one of its rings. -/
theorem failed_some (h : FirmOk P) (b : P.run = false) {log : ℕ → ℕ → Bytes} {m : List Bytes} (e : ∀ j, log (rounds P) j = m[j]!)
    (g : Good P (rounds P) m) (R : Revealed P (rounds P) m false) : ∃ i < (ringsOf P 0).length, failed P log = some i := by
  obtain ⟨k, ek, all, bad⟩ := R
  obtain rfl : k = 0 := by have := (revealIn_some h ek).1; have := (Bridge.batch_tally h b).1; omega
  cases q : failed P log with
  | some i => exact ⟨i, List.mem_range.1 (List.mem_of_find?_eq_some q), rfl⟩
  | none =>
    let f (j : ℕ) := (SeedEngineFirm.entryOf (ringsOf P 0) (tailsOf P (rounds P) m)[j]!).getD []
    have ef : ∀ j ∈ ranks P, SeedEngineFirm.entryOf (ringsOf P 0) (tailsOf P (rounds P) m)[j]! = some (f j) := fun j hj => by
      obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (all j hj); simp only [f, ey]; rfl
    have tl (j) (hj : j ∈ ranks P) : (tailsOf P (rounds P) m)[j]! = m[j]!.drop (m[j]!.length - (tails P (rounds P)).1) := by
      have lt : j < (ranks P).length := by simpa [ranks] using hj
      rw [not_not.1 (g j hj).1, sentFirm, Nat.add_sub_cancel, tailsOf, getElem!_pos _ j (by simpa using lt)]
      simp [ranks]
    refine (bad rfl ⟨(ranks P).map f, ?_, fun i hi => ?_⟩).elim
    · rw [tailsOf, List.mapM_map]
      exact mapM_of fun j hj => by rw [← ef j hj, tl j hj, comp_apply, not_not.1 (g j hj).1, sentFirm, Nat.add_sub_cancel]
    · obtain ⟨y, ey, z⟩ := not_not.1 fun n => List.find?_eq_none.1 q i (List.mem_range.2 hi) (@decide_eq_true _ (propDecidable _) n)
      rw [← ranks_card h, List.range_eq_range', show List.range' 0 (ranks P).length = ranks P by simp [ranks, List.range_eq_range'],
        mapM_of (g := fun j => [(f j)[i]!]) fun j hj => by
          have := ef j hj
          rw [SeedEngineFirm.entryOf, Option.ite_none_right_eq_some, tl j hj] at this
          rw [e, ← List.drop_drop]; exact eachOf_at this.2 hi] at ey
      cases ey
      simpa [List.foldl_map] using z 0 (by simp)

/-! ## The tests -/
/-- Each test has a blind in its ring. -/
theorem test_wire {k : Tallied} {t : Test} (h : TestIn P k t) : ∃ w, IsWire P w t.ring 1 := by
  have of {R T} [CommRing R] {C : Field R T} (o : Slots.TestOk C P t) : ∃ w, IsWire P w t.ring 1 := by
    have pick {l Part s} (B : BlindsOn P k l Part) (m : l ∈ [t.rows.val, t.gap.val]) (ps : Part s) (hs : s < P.terms.slots.val) :
        ∃ w, IsWire P w t.ring 1 := by
      have len := (o.blinds l m).1.resolve_left fun e => B.1.1 e s ps
      obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 ((B.2 s (len ▸ hs)).1.2 ps)
      exact ⟨_, o.ring ▸ (o.blinds l m).2 w (e ▸ List.getElem_mem _)⟩
    have pos : 0 < P.terms.slots.val := o.plan.1.2.2.2.2.1
    rcases h.blinds.2.2 with n | n
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ n
      refine pick h.blinds.1 (by simp) ⟨i, hi, .inl (.inl rfl)⟩ ?_
      have := (o.lines i hi).2.2.2
      split at this <;> simp [*]
    · obtain ⟨s, i, ps, -⟩ : ∃ s, GapPart P t.ring s := by simpa using mt h.blinds.2.1.1.2 n
      exact pick h.blinds.2.1 (by simp) ⟨i, ps, .inl rfl⟩ pos
  rcases h.rules with k | k | k | ⟨-, k⟩ <;> exact of k
variable {R T : Type} [CommRing R] {C : Dead R T}
theorem tested_in (draws : ∀ t n i, ∃ l j, C.draw t n i = some (l, j) ∧ l.length = n) (b : Seen) {i} (hi : i < (ringsOf b.P 0).length)
    (e : (ringsOf b.P 0)[i]! = C.whole) : Tested C (viewIn C b i) := by
  have lt : i < (SeedEngineFirm.tallies b.P)[0]!.tests.val.length := by simpa [ringsOf] using hi
  refine ⟨lt, by rw [← e, ringsOf, getElem!_pos _ i (by simpa using lt), List.getElem_map, ← getElem!_pos _ i lt]; rfl, ?_, fun l _ => ?_⟩
  · let τ := SeedEngineFirm.coinsOf (b.views (testAt b.P 0 i).weighed.val) 0 C.whole
    show ∃ j, Slots.weights C.toField b.P (testAt b.P 0 i) τ 0 = some ((Slots.weights C.toField b.P (testAt b.P 0 i) τ 0).elim [] (·.1), j)
    unfold Slots.weights
    obtain ⟨l, j, q, -⟩ := draws τ (Slots.before C.toField b.P (testAt b.P 0 i) (Slots.order (testAt b.P 0 i)).length) 0
    exact ⟨j, by rw [q]; rfl⟩
  · obtain ⟨y, j, q, n⟩ := draws (coinsOf (b.views ((testAt b.P 0 i).weighed.val + (l + 1))) 0 C.whole) 1 0
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 n
    exact ⟨j, q.trans (by simp only [viewIn]; rw [q]; rfl)⟩

/-! ## Forms of steps -/
variable {v : View R} {W : Walk R}
/-- A request on a key has its size, and accounts on a word lie in the ring of the search. -/
def Formed (C : Dead R T) (y : Out R) : Prop := match y.1 with
  | .key q => 147 ≤ q.length ∧ q.length < 2 ^ 14
  | .accounts .join _ _ => False
  | .accounts (.word r) ring _ => r = C.whole ∧ ring = C.whole
  | _ => True
theorem formed_naming {U k} (hk : Formed C k) : Formed C (Dispute.naming W U k) := by unfold Dispute.naming; split; exacts [hk, trivial]
theorem formed_reading {y forms k} (hk : ∀ c, Formed C (k c)) : Formed C (reading C W y forms k) := formed_naming (hk _)
theorem formed_elim {α : Type} {o : Option α} {f : α → Out R} (hf : ∀ x, Formed C (f x)) : Formed C (o.elim (stop W .order) f) := by
  cases o; exacts [trivial, hf _]
theorem formed_cut (k a b y) : Formed C (cut C v W k a b y) := formed_elim fun S => by dsimp only; split <;> trivial
theorem formed_descend (a y) : Formed C (descend C v W a y) := by
  unfold descend
  split
  · trivial
  · dsimp only
    split
    · trivial
    · split; exacts [trivial, formed_cut ..]
theorem formed_rows (a b y) : Formed C (onRows v W a b y) := by unfold onRows; split; trivial; split <;> trivial
theorem formed_key (p i B two a b) : Formed C (toKey v W p i B two a b) := formed_elim fun _ => trivial
theorem formed_take {a log board setup U answers} (hw : IsWalk C a v W) (ok : W.Ok C v) : Formed C (take C v W log board setup U answers) := by
  have w := ok.wait
  have iw := hw.2.2.2.2.2.2
  unfold take
  dsimp only at w ⊢
  split
  · trivial
  split
  · unfold onKey; dsimp only; split; trivial; split; trivial; split <;> trivial
  split
  · trivial
  split
  · trivial
  split <;> rename_i e <;> (try rw [e] at w iw)
  · refine formed_reading fun c => formed_naming ?_
    split
    · exact ⟨rfl, rfl⟩
    refine formed_elim fun i => ?_
    split
    · exact formed_descend ..
    · split; trivial
      split; exacts [trivial, formed_rows ..]
  · refine formed_reading fun c => formed_naming ?_
    dsimp only
    split
    · exact formed_cut ..
    split
    · trivial
    split
    · exact formed_rows ..
    · split; exacts [trivial, formed_descend ..]
  · refine formed_reading fun c => formed_naming ?_
    split
    · exact formed_elim fun _ => formed_rows ..
    split
    · exact formed_elim fun _ => by split; exacts [formed_key .., trivial]
    split
    · exact formed_elim fun _ => formed_descend ..
    · exact formed_elim fun _ => trivial
  iterate 2
    refine formed_reading fun c => formed_naming ?_
    split
    · exact formed_descend ..
    · exact formed_naming (by split; split; all_goals trivial)
  · refine formed_elim fun c => formed_naming ?_
    extract_lets parts mine claims first
    split
    · exact formed_elim fun _ => trivial
    · exact formed_elim fun _ => formed_key ..
  · refine formed_naming ?_
    dsimp only
    split
    · exact formed_cut ..
    split
    · trivial
    · exact formed_naming trivial
  · rename_i q _ _
    have hq : (spotBytes q).length = 147 := by
      cases hs : a.wait <;> rw [hs] at iw <;> simp only [IsWait] at iw
      rw [← iw.1]; simp [spotBytes, siteIn, bytes]
    unfold onSworn Dispute.naming
    dsimp only
    split
    swap; · trivial
    next z =>
    have l : (listed W.asked).length = 2 := (Batch.Proof.listed_length _).trans w.1
    obtain ⟨-, -, -, a1, a2⟩ := not_not.1 fun k => names_pos (j := 0) (by omega) k z
    obtain ⟨-, -, -, b1, b2⟩ := not_not.1 fun k => names_pos (j := 1) (by omega) k z
    have s1 := signs_length a2
    have s2 := signs_length b2
    have : valueBytes q ≤ 2000 := by
      have c : q.count ≤ 512 := w.2.1.2.2.1.trans (by split <;> omega)
      have w : valueBits q ≤ 23 := by unfold valueBits; cases q.kind <;> simp [classNo]
      have := Nat.mul_le_mul c w
      unfold valueBytes; omega
    show _ ≤ (requestOf ..).length ∧ (requestOf ..).length < _
    simp only [one_ne_zero, ↓reduceIte] at a1 b1 s1 s2
    simp only [requestOf, Entry.bytes, List.length_append, hq, le_len, a1, b1, s1, s2]
    omega
  · trivial

end Refine.FrazilRobust.Proof.Served
