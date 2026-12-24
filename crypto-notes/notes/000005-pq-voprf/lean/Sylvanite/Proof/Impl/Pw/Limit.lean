import Sylvanite.Spec.Code.Pw.Limit
import Sylvanite.Proof.Impl.Pw.LimitEarly
import Sylvanite.Spec.Passwords.Limit
/-! Specifications of the ledger steps reserve and settle, and the guarded last steps of enrolling and verifying. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Limit
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK α β T : Type} {I : host.Host η K St SK} (H : HostSpec I)

variable {J : limit.Ledger T} (S : LedgerSpec J)

theorem reserve_spec (l) (i : Usize) : limit.reserve J l i ⦃ r l' =>
    match reserve (rateV l.rate) l.now.val (S.view l.ledger) i.val with
    | .ok L => r = .Ok () ∧ S.Now l l' L
    | .error e => (∃ x, r = .Err x ∧ errV x = some e) ∧ S.Now l l' (S.view l.ledger) ⦄ := by
  unfold limit.reserve reserve
  obtain ⟨⟨_, t⟩, e1, x, rfl, g1, g2⟩ := WP.spec_imp_exists (S.read l.ledger i)
  obtain ⟨c, e2, g3⟩ := WP.spec_imp_exists
    (charge_spec (Array.make 2#usize [l.rate, l.rate]) (Array.make 2#usize [x, x]) 1#u64 l.now)
  simp only [e1, bind_tc_ok, uncurry_apply_pair, branch_ok, e2]
  have g3 : resV (fun a : Array U64 2#usize => (a.val[0]!.val, a.val[1]!.val)) c =
      some (charge (rateV l.rate, rateV l.rate) (S.view l.ledger i.val, S.view l.ledger i.val) 1 l.now.val) := by
    rw [← g1]; exact g3
  rcases c with new | er
  · simp only [resV_ok, Option.some.injEq] at g3
    rw [← g3]
    step as ⟨y, hy⟩
    obtain ⟨⟨_, t'⟩, e3, rfl, g4⟩ := WP.spec_imp_exists (S.write t i y)
    simp only [e3, bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨trivial, rfl, rfl, by simp [g4, g2, hy]⟩
  · obtain ⟨e, g6, g7⟩ := resV_err_eq g3
    obtain ⟨⟨_, t'⟩, e3, rfl, g4⟩ := WP.spec_imp_exists (S.write t i x)
    simp only [e3, bind_tc_ok, uncurry_apply_pair, branch_ok, WP.spec_ok, WP.uncurry'_pair, g7]
    exact ⟨⟨_, rfl, g6⟩, rfl, rfl, by simp [g4, g2, g1]⟩

theorem settle_spec (l) (i : Usize) (b) : limit.settle J l i b ⦃ l' =>
    S.Now l l' (settle (rateV l.rate) (S.view l.ledger) i.val b) ⦄ := by
  unfold limit.settle settle limit.give_back
  cases b
  · obtain ⟨⟨_, t⟩, e1, x, rfl, g1, g2⟩ := WP.spec_imp_exists (S.read l.ledger i)
    obtain ⟨⟨_, t'⟩, e3, rfl, g4⟩ := WP.spec_imp_exists (S.write t i (core.num.U64.saturating_sub x l.rate.every_ms))
    have : (core.num.U64.saturating_sub x l.rate.every_ms).val = x.val - l.rate.every_ms.val := by
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
      have := x.bv.isLt
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [e1, e3, bind_tc_ok, uncurry_apply_pair, branch_ok, Std.lift, Bool.false_eq_true, if_false, WP.spec_ok]
    exact ⟨rfl, rfl, by simp [g4, g2, this, g1, rateV]⟩
  · exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl⟩

theorem guards {ρ σ} {x : Result (Res ρ × η)} {h p} {v : ρ → α} {ok} (hx : H.Does x h p v ok) (l) (i : Usize) (s : σ) :
    Guards H S (do
      let (r, l1) ← limit.reserve J l i
      match r with
      | .Ok _ =>
        let (r1, h1) ← x
        let b ← limit.bad r1
        let l2 ← limit.settle J l1 i b
        .ok (.Done r1, h1, l2)
      | .Err e => .ok (.Refused e s, h, l1)) h l i.val s p v ok := by
  unfold Guards guarded
  refine WP.spec_bind (reserve_spec S l i) ?_
  rintro ⟨r, l1⟩ g
  simp only [WP.uncurry'_pair] at g
  split at g <;> rename_i e <;> rw [e]
  · obtain ⟨rfl, a1, a2, a3⟩ := g
    obtain ⟨⟨r1, h1⟩, e1, ⟨o, g1, g2⟩, g3⟩ := WP.spec_imp_exists hx
    have b : limit.bad r1 = .ok (bad o) := by
      rcases r1 with _ | x
      · cases g1; rfl
      · cases x <;> cases g1 <;> rfl
    obtain ⟨l2, e2, c1, c2, c3⟩ := WP.spec_imp_exists (settle_spec S l1 i (bad o))
    simp only [e1, b, e2, bind_tc_ok, uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨⟨.ok o, _, by simp [stepV, g1], ⟨c1.trans a1, c2.trans a2, c3⟩, ?_⟩, ?_, by simp⟩
    · rw [exec_map, g2, a1, a3]; rfl
    · rintro a ⟨⟩; exact g3 a rfl
  · obtain ⟨⟨x, rfl, g1⟩, a⟩ := g
    simp only [uncurry_apply_pair, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨⟨.error _, _, by simp [stepV, g1], a, rfl⟩, by simp, by rintro _ _ ⟨⟩; rfl⟩

theorem HostSpec.calm (H : HostSpec I) : Calm I where
  rand h g e := by obtain ⟨_, e', _, z, -⟩ := WP.spec_imp_exists (H.rand h 32#usize (by simp)); cases Result.ok_injective (e.symm.trans e'); cases z
  hard h c s y g e := by obtain ⟨_, e', _, z, -⟩ := WP.spec_imp_exists (H.hard h c s y); cases Result.ok_injective (e.symm.trans e'); cases z

theorem LedgerSpec.settles (S : LedgerSpec J) (l) : ∃ l', limit.settle J l 0#usize false = .ok l' :=
  (WP.spec_imp_exists (settle_spec S l 0#usize false)).imp fun _ => And.left

theorem limit_enrolled (h l p) (secret resp : Str) (hp : WaitingWf p) (hs : Small secret.val) :
    Guards H S (limit.enrolled I J h l p secret resp) h l 0 p (Harden.enrolled (waitingV p) (sV secret) (sV resp)) bV
      fun v => v.length ≤ num(333 + digestBytes) + secret.length := by
  rw [enrolled_late H.calm S.settles]; exact guards H S (enrolled_spec H h p secret resp hp hs) l 0#usize p

theorem limit_verified (h l p) (stale : Bool) (resp : Str) (hp : WaitingWf p) :
    Guards H S (limit.verified I J h l p stale resp) h l 0 p (Harden.verified (waitingV p) stale (sV resp)) openedV
      OpenedWf := by
  rw [verified_late H.calm S.settles]; exact guards H S (verified_spec H h p stale resp hp) l 0#usize p

end Sylvanite.Impl.Pw
