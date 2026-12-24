import Refine.Frazil.Proof.Joined.Eleven
import Refine.Frazil.Proof.Joined.Engine
import Refine.Frazil.Proof.Batch
import Refine.Frazil.Proof.Party
/-! # A holder runs on -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.party (Party)
open Refine.Frazil.Holder
variable [X : Ext] {aes : Cipher} {P Q P' : Party} {m : Memory}

omit X in
theorem alone {K} {s : list.Signer} (h : SignerOn Eleven K s) : s.second = none := by
  have := h.second
  cases e : s.second with
  | none => rfl
  | some x => rw [e] at this; exact absurd this.1 h.share.group.row.loose
theorem Running.idle (h : FitParty Q) (g : SignerOn Eleven Either Q.signer) (e : Q.work = none) : Running aes Q := ⟨h, g, fun B hB => by rw [e] at hB; cases hB⟩
theorem Running.with (h : Running aes P) (w : With Q P' m) (s : Q.signer = P.signer) (e : Q.work = P.work ∨ Q.work = none) :
    Running aes P' := by
  obtain ⟨a, -, f⟩ := w
  have e1 : P'.work = Q.work := by rw [a]
  have e2 : P'.signer = P.signer := by rw [a]; exact s
  refine ⟨f, e2 ▸ h.2.1, fun B hB => ?_⟩
  rw [e1] at hB; rw [e2]
  rcases e with e | e <;> rw [e] at hB
  exacts [h.2.2 B hB, by cases hB]

theorem runsOn_of (st : Holder.Starts) (jo : Holder.Joins) (ro : Rounds) (ta : Holder.Takes) (si : Signing) (la : Late) (fi : Batch.Finishes)
    (E : Engine) (F : Flows) : RunsOn := by
  refine fun aes R A => ⟨fun sh k hs hk => spec_mono ((st aes R).2.1 none sh k (loosened hs) (.inr ⟨rfl, hk⟩) hk.seeded') ?_, fun P h => ?_⟩
  · rintro r hr P rfl
    exact .idle hr.1 (hr.1.signer.mono (hr.2.1 ▸ hs.group.row) (hr.2.2.1 ▸ hk)) hr.2.2.2.2.2.1
  have W := R.words
  have fs := h.2.1
  have F := F aes R A _ _ fs.share fs.keys.1 fs.keys.2
  have ro := fun b fresh => ro aes R P b fresh h.1
  have none48 : Array U8 48#usize := Array.repeat 48#usize 0#u8
  let empty : Slice U8 := (alloc.vec.Vec.new U8).deref
  refine ⟨spec_mono (ro empty none48).2.1 fun _ e => e ▸ .idle (ro empty none48).1 fs rfl,
    spec_mono (si aes R P h.1).2.1 fun _ w => h.with w rfl (.inr rfl), spec_mono (si aes R P h.1).1 fun _ w => h.with w rfl (.inl rfl),
    fun sets => spec_mono (((st aes R).2.2 P h.1).2.2.1 sets) fun _ t => ⟨t.2.2, by rw [t.1]; exact fs, by rw [t.1]; exact h.2.2⟩,
    fun d => ⟨spec_mono (((la aes R).2 P h.1).2.2 d).2 fun ⟨_, _⟩ t => h.with t.2 rfl (.inl rfl),
      fun a => spec_mono ((((la aes R).2 P h.1).2.2 d).1 a) fun ⟨_, _⟩ t => h.with t.2 rfl (.inl rfl)⟩, ?_,
    fun b => ⟨fun fresh => ?_, fun u => ?_, fun wet => ?_, fun fresh hc => ?_, ?_, fun a ha => ?_, fun a ha => ?_⟩⟩
  · cases e : P.work with
    | none => exact let ⟨r, a, _⟩ := spec_imp_exists ((ro empty none48).2.2.1 e).2.2; ⟨r, a⟩
    | some B => exact ⟨_, ((ro empty none48).2.2.2 B e).1.trans (fi W P.signer.share B empty (.Err .Order) B.run).1⟩
  · obtain ⟨s, keys, hs, hk⟩ : ∃ s keys, nextSalt P.signer fresh = .ok (s, keys) ∧ Either keys := by
      unfold nextSalt
      split
      · rename_i x _
        obtain ⟨⟨s, keys⟩, e, t⟩ := spec_imp_exists (E.sealedSalts P.signer.keys P.signer.share.group.kid x.digest fresh)
        refine ⟨s, keys, e, ?_⟩
        simp only [uncurry'] at t
        split at t
        · exact t.2 ▸ fs.keys.1
        · rename_i y q
          obtain ⟨_, z, -, rfl, -⟩ := t
          have q : P.signer.keys.«seal» = some y := (Option.filter_eq_some_iff.1 q).1
          have m := fs.keys.1.marks
          exact ⟨fs.keys.1.fit, by rintro _ ⟨⟩; exact m.1 y q, fun _ => by simpa [markOf, q] using m.2⟩
      · obtain ⟨s, e, -⟩ := spec_imp_exists (E.salts.1 P.signer.keys P.signer.share.group.kid fresh)
        exact ⟨.Ok s, _, by rw [e]; exact bind_tc_ok .., fs.keys.1⟩
    refine spec_mono ((jo W P h.1).1 fresh b s keys hs) ?_
    rintro ⟨r, P'⟩ t
    change (if _ then _ else if _ then _ else _) at t
    split at t
    · exact t.2 ▸ h
    rename_i idle
    split at t
    swap
    · exact h.with t.2 rfl (.inl rfl)
    split at t
    swap
    · exact h.with t.2 rfl (.inl rfl)
    split at t <;> [obtain ⟨-, a, -, f⟩ := t; obtain ⟨_, -, -, a, -, f⟩ := t] <;>
      exact .idle f (f.signer.mono (by rw [a]; exact fs.share.group.row) (by rw [a]; exact hk)) (by rw [a]; simpa using idle)
  · have j := (jo W P h.1).2 b u
    split at j
    · exact spec_mono j fun ⟨_, _⟩ t => t.2 ▸ h
    · rename_i s q o _ _
      obtain ⟨x, hx⟩ := F.1 s q empty o P.signer.without
      refine spec_mono (j empty x (by rw [heldBytes, alone fs]; simp [empty]) hx) ?_
      rintro ⟨r, P'⟩ ⟨f, t⟩
      refine ⟨f, by cases x <;> [(rw [t.2.1]; exact fs); (rw [t.2]; exact fs)], fun B hB => ?_⟩
      obtain ⟨B', out⟩ | e := x
      · have e1 : P'.work = some B' := by rw [t.2.1]
        have e2 : P'.signer = P.signer := by rw [t.2.1]
        obtain rfl : B' = B := by rw [e1] at hB; exact Option.some.inj hB
        rw [e2]; exact .start s q _ o _ _ out hx
      · have e1 : P'.work = P.work := by rw [t.2]
        have e2 : P'.signer = P.signer := by rw [t.2]
        rw [e2]; exact h.2.2 B (e1 ▸ hB)
  · cases e : P.work with
    | none => exact spec_mono ((ro b none48).2.2.1 e).1 fun ⟨_, _⟩ t => t.2 ▸ h
    | some B =>
      obtain ⟨⟨x, B'⟩, hx⟩ := (F.2 B b (h.2.2 B e)).2.2.2.1 (wet B e)
      refine spec_mono (((ro b none48).2.2.2 B e).2.1 x B' (by rw [seedKeys_none (alone fs)]; exact hx)) ?_
      rintro ⟨r, P'⟩ ⟨-, f, t⟩
      have e2 : P'.signer = P.signer := by rw [t]
      refine ⟨f, e2 ▸ fs, fun D hD => ?_⟩
      rw [t] at hD; rw [e2]
      cases x with
      | Ok out => obtain rfl : B' = D := Option.some.inj hD; exact .step B b out B' (h.2.2 B e) (wet B e) hx
      | Err _ => cases hD
  · cases e : P.work with
    | none => exact spec_mono ((ro b fresh).2.2.1 e).2.1 fun ⟨_, _⟩ t => t.2 ▸ h
    | some B =>
      obtain ⟨x, hx, f⟩ := spec_imp_exists (F.2 B b (h.2.2 B e)).2.2.2.2
      have v := ((ro b fresh).2.2.2 B e).2.2 x hx
      cases x with
      | Err _ => exact spec_mono v fun ⟨_, _⟩ t => t.2 ▸ .idle (ro b fresh).1 fs rfl
      | Ok made =>
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hc B e made hx)
        change (if _ then _ else _) at v
        split at v
        · exact spec_mono v fun ⟨_, _⟩ t => t.2 ▸ .idle (ro b fresh).1 fs rfl
        exact spec_mono (v (f made rfl) (by rw [seedKeys_none (alone fs)]; exact fs.keys.2.2.2.2.1) (fun c => absurd c fs.share.group.row.loose) y hy) fun ⟨_, _⟩ ⟨_, _, _, _, w⟩ => h.with w rfl (.inr rfl)
  · refine spec_mono (ta W P b h.1) ?_
    rintro ⟨r, P'⟩ t
    simp only [uncurry'] at t ⊢
    split at t
    · exact t.2 ▸ h
    · split at t
      · exact let ⟨_, _, _, w⟩ := t; h.with w rfl (.inl rfl)
      · exact t.2 ▸ h
  · obtain ⟨⟨x, m⟩, hx⟩ := Option.isSome_iff_exists.1 ha
    exact spec_mono ((si aes R P h.1).2.2 a b x m hx) fun ⟨_, _⟩ t => h.with t.2 rfl (.inl rfl)
  · obtain ⟨⟨x, m⟩, hx⟩ := Option.isSome_iff_exists.1 ha
    exact spec_mono (((la aes R).2 P h.1).2.1 a b x m hx) fun ⟨_, _⟩ t => h.with t.2 rfl (.inl rfl)

theorem runsOn (E : Engine) (F : Flows) : RunsOn :=
  runsOn_of Holder.starts_holds Holder.joins_holds Holder.rounds_holds Holder.takes_holds Holder.signing_holds Holder.late_holds Batch.Proof.finishes_holds E F

end Refine.Frazil.Joined
