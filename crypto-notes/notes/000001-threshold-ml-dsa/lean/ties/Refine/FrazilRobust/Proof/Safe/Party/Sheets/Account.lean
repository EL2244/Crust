import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Held
import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Lengths
import Refine.SeedEngineFirm.Proof.Honest.Blame.Base
import Refine.SeedEngineFirm.Proof.Sketch
import Refine.SeedEngineFirm.Proof.Spot
/-! # The own account, answers and signatures -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Sheets
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open frazil_robust.batch (Layout Opening)
open Refine.SeedEngineFirm.Proof (proves_holds summaries_holds total_holds)
variable [X : Ext] {aes : Cipher} {h : holder.Holder} {u : ℕ}

omit X in
theorem signed_same (L : Live h u) : Signed h u h := ⟨rfl, L.mono (Nat.le_add_right ..)⟩
omit X in
/-- The pen gives a signature on each text. -/
theorem pours (L : Live h u) (hu : u < 2 ^ 62) : ∃ p, IsSigner h.signer p ∧ ∀ text, ∃ n sig, p.Gives text n sig ∧ sig.length = 4627 ∧
    ∀ s, IsSigner s { p with uses := n } → Signed h u { h with signer := s } := by
  obtain ⟨p, a, b, c, d⟩ := L.signer
  refine ⟨p, a, fun text => ?_⟩
  obtain ⟨n, sig, e, g⟩ := b text p.uses (by omega)
  exact ⟨n, sig, g, SeedEngineFirm.Proof.Claims.gives_length g, fun s q =>
    ⟨rfl, ⟨L.fit.holds, L.fit.layer, L.fit.table⟩, ⟨_, q, b, by dsimp only; omega, d⟩, L.roster, L.crew⟩⟩
omit X in
theorem joinUp_le {n : ℕ} : ∀ {l : List Bytes}, (∀ v ∈ l, v.length ≤ n) → (joinUp l).length ≤ l.length * (n + 3)
  | [], _ => Nat.zero_le _
  | [x], h => by have := h x (by simp); simp [joinUp]; omega
  | x :: y :: l, h => by
    have := h x (by simp)
    have := joinUp_le (l := y :: l) fun v m => h v (by simp [m])
    simp only [joinUp, List.length_append, le_length, List.length_cons, Nat.add_mul] at *
    omega
omit X in
theorem point_le {k b x y} (e : pointFor k b x = .ok y) : y.2.length = 32 := by
  unfold pointFor at e
  dsimp only at e
  cases c : spotOf k.terms (x.take 147) <;> simp only [c, orElse, Bind.bind, Except.bind] at e
  · cases e
  split at e
  · cases e
  split at e <;> cases e
  exact le_length ..
variable (O : Outside aes) (L : Live h u)
include O L
theorem values_ends {M : Memory} (e : M.holder = h) (R : Recalls (degreeOf h.keys.terms) M.work) {parts : List Bytes} (hp : parts.length ≤ 33) :
    Ends (valuesOn aes M parts) (·.length < 2 ^ 49) := by
  subst e
  have W := O.1.words
  have H := L.fit.holds
  obtain ⟨B, -, -, hB⟩ := L.roster
  unfold valuesOn
  dsimp only
  refine Ends.bind (Ends.foldlM (fun i (l : List Usize) => l.length = i) rfl fun i hi l q => ?_) fun provers hl => ?_
  · exact (Ends.call (P := fun _ => True) (spec_mono (summaries_holds W _ _ _ _ _ hB).2.1 fun _ _ _ _ => trivial)).bind fun _ _ =>
      Ends.test.bind fun _ _ => .pure (by simp [q])
  refine (held_ends O H _ _ R).bind fun S ⟨few, hS⟩ => ?_
  rw [List.length_drop] at hl
  refine (Ends.foldlM (fun i (s : case.Sheets × List Bytes) => Stocked aes M.holder.keys i s.1 ∧ s.2.length = i ∧ ∀ v ∈ s.2, v.length ≤ 2 ^ 13)
    ⟨hS, rfl, by simp⟩ fun i hi s ⟨q1, q2, q3⟩ => ?_).bind fun x ⟨_, q2, q3⟩ => ?_
  · have lt : i < 2 ^ 10 := by simp at hi; omega
    have m := (List.of_mem_zip (List.mem_reverse.1 (List.getElem_mem hi))).1
    refine (Ends.ask (last_spec O W q1 lt (few _ (List.mem_map_of_mem m)))).bind fun y ⟨a, b⟩ =>
      (Ends.plainly (P := Roomy M.holder.keys.terms) fun v c => a v (by cases hy : y.1 <;> rw [hy] at c <;> cases c; rfl)).bind fun v ⟨j, hj, p, p1, p2, p3, p4⟩ => ?_
    obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (total_holds (Served.coined O.2.2.1) aes _ M.holder.keys _ _ _ p p).2.2
    refine (Ends.call (P := fun a => a.val.length ≤ 2 ^ 13) (spec_mono ((summaries_holds W _ _ _ _ _ hB).2.2.2 _ aes O.1.cipher _ v p z p1
      ⟨H.seeded, p2, p3⟩ (p4 ▸ hj) ez) fun r k a c => ?_)).bind fun w k => .pure ⟨b, by simp [q2], List.forall_mem_cons.2 ⟨by simpa, q3⟩⟩
    subst c
    rcases z with _ | z
    · exact k.elim
    · have := answered_le p1.book.2.1 p1.book.2.2.1 ez
      rw [← show _ = z from k, bytes_length] at this
      omega
  · have := joinUp_le q3
    have : x.2.length ≤ 31 := by simp at q2; omega
    have := Nat.mul_le_mul_right (2 ^ 13 + 3) this
    exact (Ends.demand (by omega)).bind fun _ _ => .pure (by omega)
theorem pair_ends {b : Bytes} (hb : b.length < 2 ^ 40) : Ends (pairOn aes h b) fun x => x.1.length = 64 ∧ x.2.length < 2 ^ 49 := by
  have W := O.1.words
  obtain ⟨B, -, -, hB⟩ := L.roster
  refine Ends.test.bind fun _ _ => (Ends.call (P := fun x => SeedEngineFirm.Brief x.val) (spec_mono ((SeedEngineFirm.Proof.signedLists_holds W).2.2 _ _
    (by split <;> simp)) fun r k a c => ?_)).bind fun claims q => (Ends.call (P := fun x => x.val.length = 32) (spec_mono
      ((SeedEngineFirm.Proof.showsKey_holds W _ _ _ _ _ hB (by rwa [sliceOf_val])).2 _ L.fit.holds.seeded) fun r k a c => ?_)).bind fun key k =>
    (Ends.demand (by omega)).bind fun _ _ => .pure ⟨by simp [Feud.signedOn, digest], ?_⟩
  · subst c
    generalize hq : entriesOf _ _ = o at k
    rcases o with _ | l
    · exact k.elim
    have := congrArg List.length (Honest.Blame.entries_bytes hq)
    rw [← show _ = l from k, sliceOf_val, bytes_bytesOf (by have := SeedEngine.Batch.Proof.umax W; simp; omega), List.length_flatMap, List.map_map] at this
    refine lt_of_eq_of_lt (Eq.trans (congrArg List.sum (List.map_congr_left fun x _ => ?_)) this) (by simp; omega)
    simp [Entry.bytes, entryIn, Nat.add_assoc]
  · subst c
    split at k
    · rw [← bytes_length, show bytes a.val = _ from k]; exact le_length ..
    · exact k.elim
  · split <;> simp [k, kBytes, Large.sixBytes_length]
variable (hu : u < 2 ^ 62)
include hu
theorem ownAccount_ends {b more : Bytes} {shadow : Sheet} {A} (R : Recalls (degreeOf h.keys.terms) A) {j} (S : Shadow h.keys.terms j shadow) :
    ∃ x, ownAccount aes h b more shadow A = .ok x ∧ Signed h u x.2 ∧ ∀ a, x.1 = .ok a → a.length < 2 ^ 49 := by
  have W := O.1.words
  have H := L.fit.holds
  obtain ⟨r, e, q⟩ := (held_ends (provers := [h.keys.me.val]) O H b more R).bind fun S ⟨a, c⟩ => Ends.call (x := Prod.fst <$> lastSheet h.keys S h.keys.me)
    (P := Roomy h.keys.terms) (spec_bind (last_spec O W c (by omega) (a _ (by simp))) fun x k => (spec_ok _).2 k.1)
  rw [ownAccount, e, bind_tc_ok]
  rcases r with c | own
  · exact ⟨_, rfl, signed_same L, nofun⟩
  obtain ⟨-, -, p, p1, p2, p3, -⟩ := q own rfl
  obtain ⟨p', s1, s2, s3, -⟩ := S
  obtain ⟨pen, hp, give⟩ := pours L hu
  obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (total_holds (Served.coined O.2.2.1) aes ⟨[], [], []⟩ h.keys (bytes h.share.group.kid.val)
    (bytes (sliceOf (bytesOf b)).val) [] p p').1
  have k := proves_holds W _ aes O.1.cipher _ pen _ _ _ own shadow p p' z hp p1 s1 ⟨H.seeded, p2, p3⟩ ⟨H.seeded, s2, s3⟩ ez
  rcases z with c | z
  · obtain ⟨⟨_, _⟩, ey, rfl, rfl⟩ := spec_imp_exists k
    exact ⟨_, by dsimp only; rw [ey, bind_tc_ok]; rfl, signed_same L, fun _ c => by cases c⟩
  obtain ⟨n, sig, g, len, live⟩ := give (claimText (bytes h.share.group.kid.val) .Summary pen.me z.2 [])
  obtain ⟨⟨_, s⟩, ey, ⟨v, rfl, ev⟩, hs⟩ := spec_imp_exists (k n sig g)
  refine ⟨_, by dsimp only; rw [ey, bind_tc_ok]; rfl, live s hs, fun a c => ?_⟩
  have := proved_le W p1 (by have := p3.2.1; omega) ez
  cases c
  dsimp only
  rw [ev, List.length_append]; omega
theorem sign_spec (kid on tag) {v : Bytes} (hv : v.length < 2 ^ 49) : seed_engine.firm.claims.Signer.sign h.signer kid tag on (sliceOf (bytesOf v))
    ⦃ x => x.1.val.length = 4627 ∧ Signed h u { h with signer := x.2 } ⦄ := by
  obtain ⟨pen, hp, give⟩ := pours L hu
  obtain ⟨n, sig, g, len, live⟩ := give _
  exact spec_mono (((SeedEngineFirm.Proof.signers_holds O.1.words).2 _ pen hp).2.2.2 kid on tag _ n sig
    (by rw [← bytes_length, sliceOf_val, bytes_bytesOf (by have := SeedEngine.Batch.Proof.umax O.1.words; omega)]; omega) g) fun ⟨_, s⟩ k => ⟨by rw [← bytes_length, k.1, len], live s k.2⟩
omit O hu in
theorem signing_goes {M : Memory} (e : M.holder = h) {v : Bytes} (hv : v.length < 2 ^ 49) {sign}
    (k : sign h.signer ⦃ x => x.1.val.length = 4627 ∧ Signed h u { h with signer := x.2 } ⦄) :
    Goes (signing v sign) M fun r N => N = { M with holder := N.holder } ∧ Signed h u N.holder ∧ Brief r := by
  subst e
  exact .get (.inside (.ask k) (fun x q => .inside (.demand (by omega)) (fun _ _ => .becomes (.pure ⟨rfl, q.2, fun a c => by
    cases c; simp [q.1]; omega⟩)) fun _ => ⟨rfl, signed_same L, nofun⟩) fun _ => ⟨rfl, signed_same L, nofun⟩)

end Refine.FrazilRobust.Proof.Sheets
