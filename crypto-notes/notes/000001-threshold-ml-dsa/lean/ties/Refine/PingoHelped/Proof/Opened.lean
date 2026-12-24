import Refine.PingoHelped.Statement.Opened
import Refine.PingoHelped.Proof.Keys.Load
import Refine.PingoHelped.Proof.Record
import Refine.PingoHelped.Proof.Low
import Refine.PingoHelped.Proof.Desk.Picks
import Refine.PingoHelped.Proof.Desk.Blocks
import Refine.PingoHelped.Proof.Desk.Combine
import Refine.PingoHelped.Proof.Desk.Mu
import Refine.Pingo.Proof.Glue
import Pingo.Witness.Proper
/-! # From verify to the coordinator -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Keys)
open _root_.Pingo
open Refine.Pingo (Obeys Words64 Counts matrix flat Res)
open Refine.Glaze (Runs)
open Fips204 (ml65 real)
open Mldsa (used)
open coordinator (Coordinator)
open List (ofFn)

theorem Wh.ends {α β : Type} {a : α} {R : α → β → Prop} (h : Runs (ok a) none R) : False := by
  have k : (ok a : Result α) ⦃ _ => True ⦄ := (spec_ok _).2 trivial
  rw [show ok a = Result.div from h] at k
  exact (spec_div.1 k).elim
/-- A call that gave a value met its text with a value. -/
theorem Wh.gave {α β : Type} {a : α} {o : Option (Except pingo.Abort β)} {R : α → β → Prop}
    (h : Runs (ok (core.result.Result.Ok a)) o (Res R)) : ∃ y, o = some (.ok y) ∧ R a y := by
  rcases o with _ | _ | y
  · exact (Wh.ends h).elim
  · exact ((spec_ok (p := fun r => Res R r (.error _)) _).1 h).elim
  · exact ⟨y, rfl, (spec_ok (p := fun r => Res R r (.ok y)) _).1 h⟩

theorem families : Families := fun r hr => by
  obtain ⟨π, hπ⟩ := exists_places (T := r.T) (by have := (bounds_of hr).T; omega)
  let Γ := Pingo.Witness.zeroKey (ρ := Coin.rows[0]) (List.getElem_mem _)
  obtain ⟨x, -⟩ := Γ.deal.support_nonempty
  exact ⟨⟨r, π, Γ.tw, Γ.draws, Unit, pure (x.1, (), fun _ _ => x.2.2 ⟨0, by decide⟩ ∅), Γ.rules⟩, rfl, hπ⟩

/-- What a record gives to Combine. -/
theorem IsRecord.verifying (hw : Words64) {g x y} (rc : IsRecord g x y) (ho : x.line ∈ online) : (∃ steer, Picks g steer) ∧
    Verifies g (matrix y.rho) (flat g.fraction.val) ∧ let pk := bytes g.public.pk.val
    (matrix y.rho ∈ Fips204.expandA ml65 real used (Fips204.pkDecode ml65 pk).1 ↔ (Fips204.expandA ml65 real used y.rho).isSome) ∧
    ∀ ctx msg σ, ∀ mu ∈ muOf (bytes g.public.tr.val) ctx msg, Fips204.verifyMu ml65 real used pk mu σ = some true →
      Fips204.verify ml65 real used pk msg σ ctx = some (some true) := by
  obtain ⟨ro, -, vf, pk⟩ := glues hw _ _ _ rc ho
  obtain ⟨steer, ps, -⟩ := ownPicks hw g _ _ ro (pk 0) rc.steering
  have lr : y.rho.length = 32 := by rw [← rc.key.2.2.1]; simp [bytes]
  obtain ⟨-, t2⟩ := Fips204.pk_trip (p := ml65) y.rho (.ofFn fun j => .ofFn fun i => (y.high (256 * j + i)).1) lr fun i j => by
    simpa [Refine.Pingo.Record.high] using Refine.Pingo.Gl.high_range _
  refine ⟨⟨steer, ps⟩, vf, ?_, fun ctx msg σ mu hmu v => ?_⟩
  · rw [rc.key.2.2.2.1, Refine.Pingo.Record.pk, t2]
    refine ⟨fun e => Option.isSome_iff_exists.2 ⟨_, e⟩, fun e => ?_⟩
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 e
    have := Mldsa.expandA_total (p := ml65) (X := Fips204.real) (b := Mldsa.used) (rho := y.rho) (A := A) hA
    show _ = some _
    rw [hA, this]; rfl
  · have tr : bytes g.public.tr.val = Fips204.real.h (bytes g.public.pk.val) 64 := by rw [rc.key.2.2.2.2.1, rc.key.2.2.2.1]
    unfold muOf at hmu
    split at hmu <;> cases hmu
    rename_i l
    have f : Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ctx.length 1 ++ ctx ++ msg = format (ctx, msg) := by
      simp [Fips204.integerToBytes, format, Fin.ofNat]
    rw [Fips204.verify, if_neg (by omega), Fips204.verifyInternal, f, ← tr, v]; rfl

theorem desks : Desks := by
  intro _ C hC hw desc record cert kid g e
  have h := (Kg.loads C hC hw desc record cert).1 kid
  rw [e] at h
  obtain ⟨⟨⟨x, y⟩, t⟩, e1, rc, ek⟩ := Wh.gave h
  refine ⟨x, y, t, Refine.Pingo.Kg.under_ok e1, rc, ek, fun Γ set active ℓ co out hπ hr en => ?_⟩
  have run := opens hw Γ g x y set active ℓ hπ rc fun _ => hr
  rw [en, spec_ok] at run
  split at run
  swap
  · cases run
  rename_i c
  obtain ⟨_, _, K, ⟨⟩, eg, -, -, -, hd⟩ := run
  obtain ⟨⟨steer, ps⟩, vf, ex, fin⟩ := rc.verifying hw c.1.1
  exact ⟨K, _, steer, eg, hd, eg ▸ ps, eg ▸ vf, eg ▸ ex, by rw [← hd.group.1.names.2, eg]; exact fin⟩

/-- Blocks, KeepsMu and Combines join: after reveal, revealed, scored and proved of the code, whatever these three return, a signature
that answered gives passes from the mu of the context and message that reveal was given. -/
theorem chain (hw : Words64) {Γ : Family} (co : Coordinator) (K : Signer Γ) D (hd : IsDesk co K D) A u
    (hv : Verifies co.group.val A u) steer (hp : Picks co.group.val steer) (full : D.coins.length = K.blocks * K.size)
    c y (hc : IsSummed K c y) V ctx msg s out (e0 : Coordinator.reveal co c V ctx msg = ok (.Ok (s, out)))
    x1 r1 s1 (e1 : Coordinator.revealed co s x1 = ok (r1, s1)) x2 r2 s2 (e2 : Coordinator.scored co s1 x2 = ok (r2, s2))
    x3 r3 s3 (e3 : Coordinator.proved co s2 x3 = ok (r3, s3)) x4 σ (e4 : Coordinator.answered co s3 x4 = ok (.Ok (some σ)))
    (hA : A ∈ Fips204.expandA ml65 real used (Fips204.pkDecode ml65 (bytes co.group.val.public.pk.val)).1) :
    ∃ mu ∈ muOf K.tr (bytes ctx.val) (bytes msg.val), Fips204.verifyMu ml65 real used (bytes co.group.val.public.pk.val) mu (Glaze.text σ) = some true := by
  obtain ⟨b0, b1⟩ := blocks hw Γ co K D hd
  have a0 := b0 c y V ctx msg hc
  rw [e0, spec_ok] at a0
  rcases ea : K.asks D y V.val (bytes ctx.val) (bytes msg.val) with _ | w
  · rw [ea] at a0; exact a0.elim
  rw [ea] at a0
  have m0 := (keepsMu Γ K D []).1 _ _ _ _ _ ea
  have a1 := (b1 s w.1 x1 a0.1).2.2.1
  rw [e1, spec_ok] at a1
  have m1 := ((keepsMu Γ K D (owned x1.val)).2 w.1 steer 0).1
  have a2 := (((b1 s1 _ x2 a1.2).2.2.2.2.2 full).2 steer hp).1
  rw [e2, spec_ok] at a2
  have m2 := ((keepsMu Γ K D (owned x2.val)).2 ((K.revealed (owned x1.val) D).run.run w.1).2 steer 0).2.1
  have a3 := (b1 s2 _ x3 a2.2).2.2.2.2.1
  rw [e3, spec_ok] at a3
  have m3 := ((keepsMu Γ K D (owned x3.val)).2 ((K.scored (owned x2.val) D steer 0).run.run ((K.revealed (owned x1.val) D).run.run w.1).2).2 steer 0).2.2
  have a3' := a3.2
  generalize ((K.proved (owned x3.val) D).run.run _).2 = Y at a3' m3
  have c4 := combines hw Γ co K D s3 Y A u x4 hd a3' hv
  by_cases o : ¬ K.Owns D Y.block ∨ Y.call = none
  · have k : (ok (core.result.Result.Ok (some σ)) : Result (core.result.Result (Option (alloc.vec.Vec U8)) pingo.Abort)) ⦃ r => r = .Ok (some σ) ⦄ := (spec_ok _).2 rfl
    rw [← e4, c4.1 o, spec_ok] at k; cases k
  push_neg at o
  obtain ⟨⟨pick, call⟩, ec⟩ := Option.ne_none_iff_exists'.1 o.2
  have g := c4.2 pick call o.1 ec
  dsimp only at g
  rw [e4] at g
  obtain ⟨z, -, g⟩ := Wh.gave g
  exact ⟨w.1.mu, m0, by rw [← m1, ← m2, ← m3]; exact g.2 σ rfl hA⟩

theorem accepted : Accepted := by
  intro _ C hC hw desc record cert kid g x y t e e1 ho hA Γ co K D c z eg hd full hs V ctx msg s out x1 r1 s1 x2 r2 s2 x3 r3 s3 x4 σ e0 a1 a2 a3 a4
  obtain ⟨_, _, _, e2, rc, -⟩ := desks C hC hw desc record cert kid g e
  cases e1.symm.trans e2
  subst eg
  obtain ⟨⟨steer, ps⟩, vf, ex, fin⟩ := rc.verifying hw ho
  obtain ⟨mu, m, v⟩ := chain hw co K D hd _ _ vf steer ps full c z hs V ctx msg s out e0 x1 r1 s1 a1 x2 r2 s2 a2 x3 r3 s3 a3 x4 σ a4 (ex.2 hA)
  rw [← rc.key.2.2.2.1]
  exact fin _ _ _ mu (hd.group.1.names.2 ▸ m) v

end Refine.PingoHelped
