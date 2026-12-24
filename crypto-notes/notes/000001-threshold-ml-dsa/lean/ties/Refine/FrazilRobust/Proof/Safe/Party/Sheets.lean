import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Account
import Refine.FrazilRobust.Proof.Certificate
/-! # Lists, accounts and answers on accounts return -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
open Refine.FrazilRobust.Proof.Sheets Refine.Frazil.Joined.Dry
open Refine.FrazilRobust.Proof.Served (try_bind map_some bind_some all_some)

/-! ## Steps on dense streams -/
section
variable {α β σ : Type}
theorem then_moves {x : Calling α} {s : σ} {f : α → Move β σ} {P : α → Prop} {Q : Except Abort β × σ → Prop} (h : Ends x P) (he : ∀ e, Q (.error e, s))
    (ho : ∀ a, P a → ∃ y, f a = .ok y ∧ Q y) : ∃ y, x.andThen s f = .ok y ∧ Q y := by
  obtain ⟨r, e, p⟩ := h
  rw [Calling.andThen, e]
  rcases r with c | a
  exacts [⟨_, bind_tc_ok .., he c⟩, let ⟨y, q, k⟩ := ho a (p a rfl); ⟨y, (bind_tc_ok ..).trans q, k⟩]
theorem try_fold {f : β → α → Try β} (h : ∀ b a, (f b a).run.isSome) (l : List α) (b : β) : (l.foldlM f b).run.isSome := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact try_bind (h b a) ih
theorem try_each {f : α → Try β} (h : ∀ a, (f a).run.isSome) (l : List α) : (l.mapM f).run.isSome := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact try_bind (h a) fun _ => try_bind ih fun _ => rfl
theorem try_if {c : Prop} [Decidable c] {x y : Try α} (h : x.run.isSome) (k : y.run.isSome) : (if c then x else y).run.isSome := by split <;> assumption
theorem turn_some {f : Opened → α → Try (Opened × Bytes)} (h : ∀ o a, (f o a).run.isSome) (o : Opened) (l) : (o.inTurn f l).run.isSome :=
  try_fold (fun _ _ => try_bind (h ..) fun _ => rfl) ..
variable (D : Joined.Dense) (aes : Cipher) (h : holder.Holder) (o : Opened)
include D
theorem padded_some (kind i x) : (drawn (o.padded h kind i x)).run.isSome := map_some _ (fold_some _ _ (fun _ _ _ => map_some _ (by
  unfold drawnAs
  split
  · exact map_some _ (map_some _ (manyLarge (D ..).1 ..).isSome)
  split
  · exact map_some _ (manyLarge (D ..).1 ..).isSome
  · rfl)) _)
theorem sketches_ends (x) : Ends (rich (o.sketches aes h x)) fun ψ => ψ.bytes.length < 2 ^ 20 := by
  refine .rich (bind_some (Served.weights_some D ..) fun _ => bind_some (all_some fun _ _ => map_some _ (Served.pads_some D ..)) fun _ => rfl) fun ψ e => ?_
  simp only [Opened.sketches, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨w, -, all, e, rfl⟩ := e
  have := (mapM_each e).length_eq
  have := (List.length_erase_le (a := h.keys.me.val)).trans (Served.rising_le o.tale.signers)
  have a := Served.flat_le (f := kBytes) (k := 32) (l := all.map (·.1)) fun _ _ => (le_length ..).le
  have b (l) := Served.flat_le (f := Large.sixBytes) (k := 37) (l := l) fun _ _ => (Large.sixBytes_length _).le
  rw [Both.bytes, List.length_append]
  refine (Nat.add_le_add a (b _)).trans_lt ?_
  unfold Opened.others at *
  split <;> simp <;> omega
end
variable [X : Ext] {aes : Cipher} (O : Outside aes) {h : holder.Holder} {u : ℕ} (L : Live h u) (hu : u < 2 ^ 62)
omit X in
theorem me_lt (L : Live h u) : h.keys.me.val < 32 := by have := L.fit.holds.keys.1.me; have := L.fit.holds.keys.1.valid.2.2.1; omega
include O L hu

section
variable {o : Opened} (F : FitList h.share.group h.keys.me.val o)
include F
theorem account_moves (i : ℕ) : ∃ x, o.account aes h i = .ok x ∧ Signed h u x.2.2 ∧ Brief x.1 := by
  have H := L.fit.holds
  unfold Opened.account
  refine then_moves (Q := fun x : Except Abort Bytes × Opened × holder.Holder => Signed h u x.2.2 ∧ Brief x.1)
    (P := fun c : Bytes × _ => Served.Shadowed h.keys.terms h.keys.me.val c.2) ?_ (fun _ => ⟨signed_same L, fun _ c => by cases c⟩) fun c q => ?_
  · exact Ends.test.bind fun _ _ => (Ends.plainly fun _ _ => trivial).bind fun _ _ => Ends.test.bind fun _ _ =>
      (Ends.rich (map_some _ (Served.chi_some O.2.2.1 ..)) fun _ _ => trivial).bind fun _ _ => Served.lanes_ends O H.share.group H.keys.1.valid (me_lt L) ..
  obtain ⟨x, e, a, b⟩ := ownAccount_ends O L hu (b := c.1) (more := []) (A := none) (fun _ c => by cases c) (.of q)
  exact ⟨_, by rw [e]; exact bind_tc_ok .., a, fun y k => (b y k).trans (by norm_num)⟩
theorem dispute_moves (b : Bytes) : ∃ x, o.dispute aes h b = .ok x ∧ Signed h u x.2.2 ∧ Brief x.1 := by
  have H := L.fit.holds
  unfold Opened.dispute
  refine then_moves (Q := fun x : Except Abort Bytes × Opened × holder.Holder => Signed h u x.2.2 ∧ Brief x.1)
    (P := fun c : Both × Bytes × _ => c.1.bytes.length < 2 ^ 20 ∧ Served.Shadowed h.keys.terms h.keys.me.val c.2.2) ?_
    (fun _ => ⟨signed_same L, fun _ c => by cases c⟩) fun c q => ?_
  · exact Ends.test.bind fun _ _ => Ends.test.bind fun _ _ => Ends.test.bind fun _ _ => (sketches_ends O.2.2.1 ..).bind fun ψ k => .map (Ends.mono
      (Served.dispute_ends O H.keys.1.valid (me_lt L) F.tale.1.toTold.toSized ..) fun _ q => ⟨k, q⟩)
  obtain ⟨⟨r, h'⟩, e, a, b⟩ := ownAccount_ends O L hu (b := c.2.1) (more := []) (A := none) (fun _ c => by cases c) (.of q.2)
  rw [e, bind_tc_ok]
  rcases r with r | r
  · exact ⟨_, rfl, a, fun _ c => by cases c⟩
  have := b r rfl
  have := q.1
  exact then_moves (Q := fun x : Except Abort Bytes × Opened × holder.Holder => Signed h u x.2.2 ∧ Brief x.1) (.demand (by omega)) (fun _ => ⟨signed_same L, fun _ c => by cases c⟩) fun _ _ =>
    ⟨_, rfl, a, fun _ c => by cases c; rw [List.length_append]; omega⟩
theorem sign_moves (l ring : ℕ) : ∃ x, o.sign aes h l ring = .ok x ∧ Signed h u x.2.2 ∧ Brief x.1 := by
  unfold Opened.sign
  refine then_moves (Q := fun x : Except Abort Bytes × Opened × holder.Holder => Signed h u x.2.2 ∧ Brief x.1)
    (P := fun c : Bytes × Bytes => c.2.length < 2 ^ 49) ?_ (fun _ => ⟨signed_same L, fun _ c => by cases c⟩) fun c q => ?_
  · refine (Ends.plainly fun _ _ => trivial).bind fun ⟨x, ψ⟩ _ => Ends.test.bind fun _ _ => Ends.test.bind fun _ _ =>
      (sketches_ends O.2.2.1 ..).bind fun _ _ => Ends.test.bind fun _ _ => .pure ?_
    dsimp only [Opened.sketchAt]
    split <;> simp [kBytes, Large.sixBytes_length]
  obtain ⟨y, e, a, b⟩ := spec_imp_exists (sign_spec O L hu h.share.group.kid (digestOf c.1) .Sketch q)
  exact ⟨_, by rw [e]; exact bind_tc_ok .., b, fun _ c => by cases c; simp [a]⟩
theorem lanesOn_some (i : ℕ) (v : Bytes) : ∃ x, (o.lanesOn h i v).run = some x ∧ Brief (x.map (·.1)) := by
  unfold Opened.lanesOn
  cases o.tale.sentUnder i with
  | none => exact ⟨_, rfl, fun _ c => by cases c⟩
  | some d =>
    by_cases c : o.bodies[i]!.asked.length ≠ 2
    swap
    · exact ⟨.error .Used, by rw [need, if_neg c]; rfl, fun _ c => by cases c⟩
    obtain ⟨χ, e⟩ := Option.isSome_iff_exists.1 (Served.chi_some O.2.2.1 h.share.group.profile d i v)
    refine ⟨.ok (_, _), by rw [need, if_pos c]; show (drawn (o.sums h i d v) >>= _).run = _; rw [Opened.sums, e]; rfl, fun _ c => ?_⟩
    cases c
    have := L.fit.holds.share.group.row.f_le
    dsimp only
    refine (Served.flat_le (k := 32) fun _ _ => (SeedEngine.Batch.fBytes_length _).le).trans_lt ?_
    rw [laneSums, List.length_map, List.length_range, L.fit.holds.share.group.row.lanes]; omega
theorem step_some (m : Shelf) (c : ℕ) (reply : Bytes) : (o.step aes h m c reply).run.isSome := by
  have D := O.2.2.1
  refine try_bind rfl fun _ => ?_
  have rest (told : List ℕ) := turn_some (f := Opened.pickAt h m) (fun o i => try_bind rfl fun _ => try_bind rfl fun _ =>
    try_bind (map_some _ (O.2.2.2.1 ..)) fun _ => try_bind rfl fun _ => rfl)
  have last (o : Opened) (told : List ℕ) := turn_some (f := fun o (_ : ℕ) => o.body aes h m) (fun o _ => try_bind rfl fun _ => try_bind rfl fun _ =>
    try_bind (padded_some D ..) fun _ => rfl) o told
  have masks (o : Opened) (i c) : (o.masks h i c).run.isSome := try_bind (try_each (fun _ => padded_some D ..) _) fun _ => rfl
  have coin (o : Opened) : (o.coinKeys h).run.isSome := try_bind (padded_some D ..) fun _ => rfl
  have keep (o : Opened) : (o.keepers aes h).run.isSome := try_bind (padded_some D ..) fun _ => rfl
  dsimp only
  split <;> refine try_bind rfl fun told => try_bind (rest told ..) fun _ => try_bind rfl fun _ => ?_ <;> split <;>
    first | refine try_bind (coin _) fun _ => ?_ | refine try_bind rfl fun _ => ?_
  all_goals split <;> first | refine try_bind (keep _) fun _ => ?_ | refine try_bind rfl fun _ => ?_
  all_goals exact try_bind (last ..) fun _ => try_bind (masks ..) fun _ => rfl
end
theorem pairOn_ends {b : Bytes} (hb : b.length < 2 ^ 40) : Ends (pairOn aes h b) fun x => x.1.length = 64 ∧ x.2.length < 2 ^ 49 := pair_ends O L hb
theorem point_ends {b : Bytes} (hb : b.length < 2 ^ 40) :
    Ends (call (seed_engine.firm.spot.point h.keys h.roster (sliceOf (bytesOf b)))) fun x => x.2.val.length < 2 ^ 49 := by
  obtain ⟨B, -, -, hB⟩ := L.roster
  refine .call (spec_mono ((SeedEngineFirm.Proof.opensKeys_holds O.1.words).2 _ _ _ _ L.fit.holds.seeded hB) fun r k a c => ?_)
  subst c
  generalize e : SeedEngineFirm.pointFor _ _ _ = y at k
  rcases y with _ | y
  · exact k.elim
  have := point_le e
  rw [← show _ = y from k, bytes_length] at this
  omega
section
variable {M : Memory} (e : M.holder = h) (R : Recalls (degreeOf h.keys.terms) M.work)
include e R
theorem valuesOn_ends {parts : List Bytes} (hp : parts.length ≤ 33 ∧ ∀ b ∈ parts, b.length < 2 ^ 40) :
    Ends (valuesOn aes M parts) (·.length < 2 ^ 49) := values_ends O L e R hp.1
theorem sealing_goes {b : Bytes} (hb : b.length < 2 ^ 40) :
    Goes (sealing aes b) M fun r N => N = { M with holder := N.holder } ∧ Signed h u N.holder ∧ Brief r := by
  have W := O.1.words
  obtain ⟨B, -, -, hB⟩ := L.roster
  obtain ⟨pen, hp, give⟩ := pours L hu
  have stop (c : Abort) : M = { M with holder := M.holder } ∧ Signed h u M.holder ∧ Brief (.error c) := ⟨rfl, by rw [e]; exact signed_same L, fun _ c => by cases c⟩
  refine .get ?_
  rw [e]
  dsimp only
  split
  · refine .inside (.plainly (P := (·.length = 3)) fun l c => ?_) (fun parts q => .inside (values_ends O L e R (by omega)) (fun v hv => .inside (.call
      (P := fun _ => True) (spec_mono (SeedEngineFirm.Proof.summaries_holds W _ _ h.share.group.kid (sliceOf (bytesOf [])) _ hB).2.2.1 fun _ _ _ _ => trivial))
      (fun rings _ => .inside (.call (P := fun _ => True) (spec_mono (SeedEngineFirm.Proof.summaries_holds W _ _ _ _ _ hB).2.1 fun _ _ _ _ => trivial))
      (fun x _ => signing_goes L e hv ?_) stop) stop) stop) stop
    · cases q : splitUp 3 b.tail <;> rw [q] at c <;> cases c
      exact splitUp_length q
    · obtain ⟨n, sig, g, len, live⟩ := give _
      exact spec_mono ((SeedEngineFirm.Proof.attests_holds W _ pen hp).1 _ _ _ _ n sig (by
        rw [← bytes_length, sliceOf_val, bytes_bytesOf (by have := SeedEngine.Batch.Proof.umax W; omega)]; omega) g) fun ⟨_, s⟩ k =>
        ⟨by rw [← bytes_length, k.1, len], live s k.2⟩
  · have k := (SeedEngineFirm.Proof.attests_holds W _ pen hp).2 h.keys h.roster _ (sliceOf (bytesOf b.tail)) L.fit.holds.seeded hB
    split at k
    · obtain ⟨⟨_, _⟩, q, rfl, rfl⟩ := spec_imp_exists k
      exact ⟨_, by show thenMap _ _ = _; rw [q]; exact bind_tc_ok .., by subst e; rfl, by subst e; exact signed_same L, fun _ c => by cases c⟩
    · rename_i y ey
      obtain ⟨n, sig, g, len, live⟩ := give _
      obtain ⟨⟨_, s⟩, q, ⟨v, rfl, ev⟩, hs⟩ := spec_imp_exists (k n sig g)
      refine ⟨_, by show thenMap _ _ = _; rw [q]; exact bind_tc_ok .., by subst e; rfl, by subst e; exact live s hs, fun _ c => ?_⟩
      cases c
      dsimp only
      rw [ev, List.length_append, point_le ey, len]; norm_num
  · exact .inside (pair_ends O L (by simp; omega)) (fun x q => signing_goes L e q.2 (sign_spec O L hu _ _ _ q.2)) stop
  · exact .throw (stop _)
end

end Refine.FrazilRobust.Proof
