import Refine.Frazil.Proof.Party.Admits
import Refine.Frazil.Proof.List.Base
import Refine.Frazil.Proof.Second.Store
import Refine.Frazil.Proof.Party.Rules
import Refine.Frazil.Proof.Profile.Options
import Refine.SeedEngine.Proof.Name
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party Approval)
open frazil.stock (Held Ready Mark)
open seed_engine (Abort)
open Common (Bytes)

namespace Joining
theorem ok_then {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem err_then {α β : Type} (e : Abort) (f : α → Except Abort β) : (Except.error e >>= f) = .error e := rfl
theorem matches_cases {α β : Type} {rel : α → β → Prop} {r : core.result.Result α Abort} {x : Except Abort β} (h : Matches rel r x) :
    (∃ e, r = .Err e ∧ x = .error e) ∨ ∃ a b, r = .Ok a ∧ x = .ok b ∧ rel a b := by
  cases r <;> cases x <;> simp_all [Matches]
alias tryBranch := core.result.Result.Insts.CoreOpsTry.branch.eq_def
alias tryBack := core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual.eq_def
def requestOf (b : Bytes) : Except Abort seed_engine.name.Request :=
  if h : ∃ r, Formed r ∧ requestBytes r = b then .ok h.choose else .error .Malformed
theorem admitted_eq (P : Party) (b : Bytes) : admitted P b = (do
    let p := P.signer.share.group.profile
    let s ← orElse .Order P.salt
    need P.work.isNone .Order
    let r ← requestOf b
    need (SeedEngine.Admits r P.signer.keys s) .Order
    let x ← asked p (bytes r.body.val)
    let o ← orderOf x.1 x.2
    need (namedSet x.1 = 0 ∨ namedSet x.1 ∈ nats P.admitted.val) .Order
    need (r.preparers.val = everyone p ∧ r.outsiders.val = 0 ∧ P.stock.val.length < 64) .Order
    pure (s, r, o, namedSet x.1)) := by
  unfold admitted requestOf
  refine bind_congr fun s => bind_congr fun _ => ?_
  split <;> rfl
theorem request_spec (W : Words64) (b : Slice U8) : seed_engine.name.Request.decode b ⦃ r => Matches Eq r (requestOf (bytes b.val)) ⦄ := by
  unfold requestOf
  split
  · rename_i c
    exact spec_mono ((SeedEngine.Proof.requests_holds W).2.2.1 _ b c.choose_spec.1 c.choose_spec.2.symm) fun r e => by rw [e]; rfl
  · rename_i c
    refine spec_mono (SeedEngine.Proof.decodeRequest_spec b) fun r e => ?_
    cases r with
    | Ok q => exact (c ⟨q, e⟩).elim
    | Err x => exact e.1

theorem rule_ADMITTED : rule.ADMITTED ⦃ _ => True ⦄ := by unfold rule.ADMITTED; step*
theorem named_eq (p : Profile) : ∃ S, sealed.Profile.named p = ok S ∧ S.val = namedSet p := by
  unfold sealed.Profile.named namedSet; cases p.guards <;> exact ⟨_, rfl, rfl⟩
/-- The profile for a batch differs in its guards alone. -/
theorem asked_ok {p : Profile} {b x} (e : asked p b = .ok x) : (∀ o, Admits x.1 o ↔ Admits p o) ∧ 
    if Naming p then Quorum p (namedSet x.1) else namedSet x.1 = 0 := by
  unfold asked at e
  dsimp only at e
  split at e
  · cases e; exact ⟨fun _ => .rfl, (if_neg ‹_›).mpr (Proof.namedSet_zero ‹_›)⟩
  split at e
  · cases e
  split at e <;> cases e
  rename_i n l q
  have lt : number (b.drop 8) < 2 ^ 32 := by
    have := number_lt (b.drop 8); rwa [List.length_drop, not_not.1 l] at this
  exact ⟨fun _ => .rfl, (if_pos (not_not.1 n)).mpr ((u32_mk_val _ lt).symm ▸ q :)⟩
/-- A party with no batch in work names no signers that count. -/
theorem _root_.Refine.Frazil.Holder.FitParty.idle {P : Party} (h : FitParty P) : FitParty { P with work := none } :=
  ⟨h.signer, h.memory, nofun, by have := h.named; dsimp only at this ⊢; split <;> simp_all⟩
variable [X : Ext]
theorem asked_spec (W : Words64) {P : Party} (h : FitParty P) (b : Slice U8) : Party.asked P b ⦃ r => Matches Eq r (do
    let x ← asked P.signer.share.group.profile (bytes b.val)
    let o ← orderOf x.1 x.2
    need (namedSet x.1 = 0 ∨ namedSet x.1 ∈ nats P.admitted.val) .Order
    pure o) ⦄ := by
  unfold Party.asked
  refine spec_bind (((Proof.options_holds W _).2.2.2.2.2.2 h.signer.share.group.row.toTabled).1 b) fun r hr => ?_
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨⟨p, c⟩, ⟨_, _⟩, rfl, ex, rfl, tp, rfl⟩
  · simp [ex, err_then, tryBranch, tryBack, Matches]
  simp only [ex, ok_then, tryBranch, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Proof.order_decode_on _ tp) fun r hr => ?_
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨o, _, rfl, ex, rfl⟩
  · simp [ex, err_then, tryBack, Matches]
  obtain ⟨S, eS, hS⟩ := named_eq p
  obtain ⟨i, ei, -⟩ := spec_imp_exists rule_ADMITTED
  have m : S ∈ P.admitted.val ↔ S.val ∈ nats P.admitted.val :=
    ⟨List.mem_map_of_mem, fun c => by obtain ⟨y, hy, e⟩ := List.mem_map.1 c; exact UScalar.eq_of_val_eq e ▸ hy⟩
  simp only [ex, ok_then, bind_tc_ok, eS, contains_eq core.cmp.PartialEqU32 (fun _ _ => rfl), deref_val, ei, Proof.Lists.holds_eq, need, ← hS, m,
    UScalar.eq_equiv]
  by_cases y : S.val ∈ nats P.admitted.val <;> simp only [y, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, bind_tc_ok] <;>
    by_cases z : S.val = 0 <;> simp [z, Matches, ok_then, err_then, pure, Except.pure]
theorem admits_spec (W : Words64) {P : Party} (h : FitParty P) (b : Slice U8) : Party.admits P b ⦃ r => match admitted P (bytes b.val) with
    | .error e => r = .Err e
    | .ok (s, q, o, S) => P.salt = some s ∧ Admits P.signer.share.group.profile o ∧ P.stock.val.length < 64 ∧ r = .Ok (q, o) ∧
      ∃ x, asked P.signer.share.group.profile (bytes q.body.val) = .ok x ∧ namedSet x.1 = S ⦄ := by
  have row := h.signer.share.group.row
  rw [admitted_eq]
  unfold Party.admits
  cases hs : P.salt with
  | none => simp [orElse, err_then]
  | some s =>
  cases hw : P.work with
  | some w => simp [orElse, need, ok_then, err_then]
  | none =>
  simp only [orElse, need, ok_then, Option.isNone_none, if_true, core.option.Option.is_none]
  refine spec_bind (request_spec W b) fun r hr => ?_
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨q, _, rfl, ex, rfl⟩
  · simp [ex, err_then, tryBranch, tryBack]
  simp only [ex, ok_then, tryBranch, bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.admits_seeded q P.signer.keys s h.signer.keys.1) ?_
  rintro _ rfl
  by_cases c : SeedEngine.Admits q P.signer.keys s
  swap
  · simp [c, orOrder, err_then, tryBack]
  simp only [c, orOrder, if_true, ok_then, bind_tc_ok]
  refine spec_bind (asked_spec W h _) fun r hr => ?_
  rw [deref_val] at hr
  rcases ea : asked P.signer.share.group.profile (bytes q.body.val) with e | x <;> simp only [ea, ok_then, err_then, need] at hr ⊢
  · cases r <;> simp_all [Matches, tryBack]
  rcases ex : orderOf x.1 x.2 with e | o <;> simp only [ex, ok_then, err_then] at hr ⊢
  · cases r <;> simp_all [Matches, tryBack]
  by_cases z : namedSet x.1 = 0 ∨ namedSet x.1 ∈ nats P.admitted.val <;> simp only [z, if_true, if_false, ok_then, err_then] at hr ⊢
  swap
  · cases r <;> simp_all [Matches, tryBack]
  obtain rfl : r = .Ok o := by cases r <;> simp_all [Matches, pure, Except.pure]
  simp only [bind_tc_ok]
  refine spec_bind (Proof.all_on row.toTabled) fun i hi => ?_
  have m : party.MOST_HELD.val = 64 := by simp [party.MOST_HELD]
  split
  · rename_i c1
    have c1 : q.preparers.val = everyone P.signer.share.group.profile ∧ q.outsiders.val = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
      exact ⟨c1.1 ▸ hi, by rw [c1.2]; rfl⟩
    split
    · rw [if_neg (by scalar_tac)]; simp [err_then]
    · have : P.stock.val.length < 64 := by scalar_tac
      rw [if_pos ⟨c1.1, c1.2, this⟩]
      exact (spec_ok _).2 ⟨rfl, ((asked_ok ea).1 o).1 (Proof.orderOf_ok ex).1, this, rfl, x, ea, rfl⟩
  · rename_i c1
    rw [if_neg fun c => c1 (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨UScalar.eq_of_val_eq (c.1.trans hi.symm), UScalar.eq_of_val_eq c.2.1⟩)]
    simp [err_then]
end Joining
open Joining

variable [X : Ext]
theorem join_half (W : Words64) (P : Party) (h : FitParty P) (b : Slice U8) (hj : P.used.val + 128 < 2 ^ 64) :
    match admitted P (bytes b.val) with
    | .error e => Party.join P b ⦃ r P' => r = .Err e ∧ P' = P ⦄
    | .ok (s, q, o, S) => ∀ (held : Slice U8) x, bytes held.val = heldBytes P.signer →
      batch.Batch.start P.signer.share P.signer.keys s (q, held) o P.signer.without = .ok x → Party.join P b ⦃ r P' =>
        FitParty P' ∧ match x with
        | .Ok (B, out) => r = .Ok out ∧ P' = { P with salt := none, work := some B, used := P'.used, named := P'.named } ∧
            P'.used.val = P.used.val + o.attempts.val ∧ P'.named.val = S
        | .Err e => r = .Err e ∧ P' = { P with salt := none } ⦄ := by
  obtain ⟨r, er, ha⟩ := spec_imp_exists (Joining.admits_spec W h b)
  revert ha
  cases admitted P (bytes b.val) with
  | error e =>
    rintro rfl
    simp [Party.join, er, tryBranch, tryBack]
  | ok y =>
    obtain ⟨s, q, o, S⟩ := y
    rintro ⟨hs, ho, hl, rfl, z, ez, rfl⟩ held x hh hx
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (((Proof.options_holds W _).2.2.2.2.2.2 h.signer.share.group.row.toTabled).1 q.body.deref)
    rw [deref_val, ez] at ha
    obtain ⟨⟨_, c⟩, rfl, rfl, -⟩ : ∃ y, a = .Ok y ∧ y.1 = z.1 ∧ True := by cases a <;> simp_all [Matches]
    obtain ⟨S, eS, hS⟩ := named_eq z.1
    unfold heldBytes at hh
    rcases e : P.signer.second with _ | ⟨k', m⟩ <;> rw [e] at hh
    on_goal 1 =>
      have ev : (alloc.vec.Vec.new U8).deref = held := Slice.ext _ _ (bytes_injective (hh.trans rfl).symm)
      have es : ({ P.signer with second := none } : list.Signer) = P.signer := by rw [← e]
      simp only [Party.join, er, tryBranch, bind_tc_ok, hs, core.option.Option.take, uncurry_apply_pair, e, ev, hx, es]
    on_goal 2 =>
      obtain ⟨v, e2, hv⟩ := spec_imp_exists (Second.Proof.names_spec m.names)
      have ev : v.deref = held := Slice.ext _ _ (bytes_injective (by rw [hh, deref_val]; exact hv))
      have es : ({ P.signer with second := some (k', m) } : list.Signer) = P.signer := by rw [← e]
      simp only [Party.join, er, tryBranch, bind_tc_ok, hs, core.option.Option.take, uncurry_apply_pair, e, e2, ev, hx, es]
    all_goals
      cases x with
      | Err e =>
        simp only [tryBack, bind_tc_ok]
        exact (spec_ok _).2 ⟨⟨h.signer, h.memory, h.room, h.named⟩, rfl, rfl⟩
      | Ok y =>
        obtain ⟨B, out⟩ := y
        have e1 := usize_cast_u64 o.attempts
        have := ho.1
        simp only [bind_tc_ok, uncurry_apply_pair, lift, ea, eS]
        step as ⟨u, hu⟩
        exact ⟨⟨h.signer, h.memory, fun _ => hl, by simpa [hS] using (asked_ok ez).2⟩, by rw [hu, e1], hS⟩

end Refine.Frazil.Holder
