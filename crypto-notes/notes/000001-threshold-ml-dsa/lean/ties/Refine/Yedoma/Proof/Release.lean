import Refine.Yedoma.Proof.Release.Steps
import Refine.Yedoma.Proof.Party
import Refine.Yedoma.Proof.Batch
/-! # sign_and_tell -/
noncomputable section
namespace Refine.Yedoma.Release
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust yedoma Classical PartyProof
open Refine.SeedEngine (Matches Words64)
open Sign (Script)
open Sign.Model (present)
variable [X : Engine]

/-! ## The steps -/
theorem send_ok {h : Holder} {f out h'} (e : h.send f = some (.ok out, h')) : h'.flight = none ↔ f.script.stage = .release := by
  unfold Holder.send at e
  dsimp only at e
  split at e
  · cases e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨P, run⟩, -, ⟨_ | m, run'⟩, -, e⟩ := e
  · cases e
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    split <;> simp [*, Holder.withdraw, Holder.close]
theorem advance_holds {h : Holder} {f g reply} (e : h.advance f reply = some (.ok g)) (r : g.script.stage = .release) :
    present g.script = present f.script := by
  unfold Holder.advance at e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨_ | _, run⟩, -, e⟩ := e
  · cases e
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨_, -, ⟨_ | (_ | P) | _ | _, s⟩, hn, e⟩ := e
  · cases e
  · cases e; exact (Sign.Model.next_holds hn r).present
  · obtain ⟨⟨_ | _, _⟩, -, e⟩ := Option.map_eq_some_iff.1 e <;> cases e
    exact (Sign.Model.next_holds hn r).present
  · cases e
  · cases e
theorem open_top {h : Holder} {r places f} (e : h.open r places = some (.ok f)) : f.script.stage = .top := by
  unfold Holder.open at e
  split at e
  · cases e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_ | ⟨s, P⟩, hs, e⟩ := e
    · cases e
    · obtain ⟨_ | u, -, e⟩ := Option.map_eq_some_iff.1 e <;> cases e
      exact Sign.Model.new_top hs
theorem releases_iff {h : Holder} {m ct} : h.Releases m ct ↔ ∃ f, h.Sends m f ∧ f.script.stage = .release ∧ present f.script = some ct := by
  simp only [Holder.Releases, present, Option.map_eq_some_iff, Option.mem_def, eq_comm (a := ct)]
/-- An answer is Release exactly if it answers a reply and leaves no run, and its hash is that of the attempt that was present before. -/
theorem sign_ok {h : Holder} {a m out h'} (e : h.sign a m = some (.ok out, h')) (ct) :
    h.Releases m ct ↔ kindOf (bytes m.val) = .ok 1 ∧ h'.flight = none ∧ ∃ f ∈ h.flight, present f.script = some ct := by
  rw [releases_iff]
  by_cases one : kindOf (bytes m.val) = .ok 1
  swap
  · refine iff_of_false ?_ fun x => one x.1
    rintro ⟨f, s, r, -⟩
    cases s with
    | start _ _ o => rw [open_top o] at r; cases r
    | summed k => exact one k
    | reply k => exact one k
  unfold Holder.sign at e
  rw [one] at e
  obtain ⟨⟨o, h1⟩, run, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  change h.reply a m = _ at run
  show _ ↔ _ ∧ h1.flight = none ∧ _
  unfold Holder.reply at run
  split at run
  · cases run
  rename_i f hf
  dsimp only at run
  split at run
  · cases run
  have key (g : Flight) (alone : ∀ x, h.Sends m x → x = g) (hg : h.Sends m g) (fl : h1.flight = none ↔ g.script.stage = .release)
      (same : g.script.stage = .release → present g.script = present f.script) :
      (∃ f, h.Sends m f ∧ f.script.stage = .release ∧ present f.script = some ct) ↔
        kindOf (bytes m.val) = .ok 1 ∧ h1.flight = none ∧ ∃ f ∈ h.flight, present f.script = some ct := by
    constructor
    · rintro ⟨x, s, r, p⟩
      cases alone x s
      exact ⟨one, fl.2 r, f, hf, same r ▸ p⟩
    · rintro ⟨-, n, x, hx, p⟩
      cases hf.symm.trans hx
      exact ⟨g, hg, fl.1 n, (same (fl.1 n)).trans p⟩
  split at run
  · next asks =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, -, run⟩ := run
    split at run
    · cases run
    split at run
    · cases run
    refine key { f with asks := false } (fun x s => ?_) (.summed one hf asks) (send_ok run) fun _ => rfl
    cases s with
    | start k => cases one.symm.trans k
    | summed _ k => cases hf.symm.trans k; rfl
    | reply _ k no => cases hf.symm.trans k; exact absurd asks no
  · next no =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_ | g, adv, run⟩ := run
    · cases run
    refine key g (fun x s => ?_) (.reply one hf no adv) (send_ok run) (advance_holds adv)
    cases s with
    | start k => cases one.symm.trans k
    | summed _ k yes => cases hf.symm.trans k; exact absurd yes no
    | reply _ k _ adv' =>
      cases hf.symm.trans k
      cases (show some (Except.ok x) = some (.ok g) from adv'.symm.trans adv)
      rfl

/-! ## The code -/
theorem present_spec (c : party.Party) : party.release.Party.present_hash c ⦃ p =>
    p.map (bytes ·.val) = (c.flight.map Flight.of).bind (present ·.script) ⦄ := by
  unfold party.release.Party.present_hash
  cases c.flight with
  | none => simp
  | some f =>
    dsimp only
    split
    · have : f.script.tries.val.length ≤ f.script.current.val := by scalar_tac
      simp [present, Flight.of, Script.of, this]
    have lt : f.script.current.val < f.script.tries.val.length := by scalar_tac
    step as ⟨s, back, hs, hb⟩
    step as ⟨t, ht⟩
    step as ⟨s1, h1⟩
    step as ⟨s2, h2⟩
    simp [present, Flight.of, Script.of, Sign.Try.of, lt, hb, h2, h1, ht, bytes]
/-- sign answers only a message with a first byte, which is its kind. -/
theorem sign_kind {c a} {m : Slice U8} {v c'} (e : party.Party.sign c a m = ok (.Ok v, c')) :
    ∃ h : 0 < m.val.length, kindOf (bytes m.val) = .ok m.val[0].val := by
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (kind_spec m)
  cases ho : kindOf (bytes m.val) with
  | error w =>
    rw [ho] at hk
    cases matches_err hk
    simp only [party.Party.sign, party.Party.answer, ek, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, passed_on,
      core.result.Result.is_err, uncurry_apply_pair, if_true] at e
    cases hc : party.Party.close c <;> simp [hc] at e
  | ok n =>
    rcases hm : m.val with _ | ⟨x, rest⟩
    · simp [hm, bytes, kindOf] at ho
    · simp only [hm, bytes, List.map_cons, kindOf] at ho
      split at ho
      · cases ho
      · cases ho; exact ⟨by simp, rfl⟩
/-- What the call gives where sign returns. -/
theorem tell_spec {c a} {m : Slice U8} {r c'} (e : party.Party.sign c a m = ok (r, c')) :
    party.release.Party.sign_and_tell c a m ⦃ r' c'' => answer r' = r ∧ c'' = c' ∧ ∀ v told, r' = .Ok (v, told) → told.map (bytes ·.val) =
      if kindOf (bytes m.val) = .ok 1 ∧ c'.flight = none then (c.flight.map Flight.of).bind (present ·.script) else none ⦄ := by
  unfold party.release.Party.sign_and_tell
  step with present_spec c as ⟨p, hp⟩
  rw [e]
  cases r with
  | Err w => simp [core.result.Result.Insts.CoreOpsTry.branch, answer]
  | Ok v =>
    obtain ⟨h0, hk⟩ := sign_kind e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i, hi⟩
    have one : i = party.REPLY ↔ kindOf (bytes m.val) = .ok 1 := by
      rw [hk, UScalar.eq_equiv, hi]; simp [party.REPLY]
    by_cases k : i = party.REPLY
    · cases fl : c'.flight <;> simp [k, one.1 k, answer, hp]
    · simp [k, mt one.2 k, answer]

omit X in
theorem holds : Claim := fun w _ c a m => by
  refine ⟨fun r c' e => spec_mono (tell_spec e) fun _ x => ⟨x.1, x.2.1⟩, fun h H F out h' run => ?_⟩
  obtain ⟨⟨r, c'⟩, e, hr, H', -⟩ := spec_imp_exists (((Proof.partyFollows_of Proof.batchFollows w).2 c h H F).1 (.sign a m) _ _ run)
  obtain ⟨v, rfl, -⟩ := matches_ok hr
  refine spec_mono (tell_spec e) ?_
  rintro ⟨⟨v', told⟩ | _, _⟩ ⟨x, -, y⟩
  swap
  · cases x
  refine ⟨v', told, rfl, fun ct => ?_⟩
  have fl : c'.flight = none ↔ h'.flight = none := by rw [← H'.run.2.1]; simp
  rw [y _ _ rfl, sign_ok run, H.run.2.1]
  simp [Option.bind_eq_some_iff, and_assoc, fl]

end Refine.Yedoma.Release
