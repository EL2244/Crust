import Refine.Gyre.Proof.Good
import Refine.Gyre.Proof.Keygen
import Refine.Gyre.Proof.BandMain
/-! # On true values the code signs -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust Classical
open _root_.Gyre.Circuit (Circ nth nth_val pack unpack seen keyPrepare keyFinish prepare)

/-- An opening in the clear is answered by the released values. -/
theorem Opens.clear {α : Type} {c : Circ Fq α} {n : ℕ} {call P} (h : Opens c n call P) :
    call ⦃ r => ∃ v c', Holds r.val v ∧ c.run.2 = c'.run.2 ∧ P r.deref v c' ⦄ := by
  obtain ⟨v, k, rfl, hn, hc, hP⟩ := h
  exact spec_mono hc fun r hr => ⟨v, k v, hr, by simp [Circ.run, Gyre.Circuit.Round.value], hP _ v (deref_val r ▸ hr) hn⟩
theorem spec_both {α : Type} {x : Result α} {P Q : α → Prop} (h : x ⦃ P ⦄) (h' : x ⦃ Q ⦄) : x ⦃ a => P a ∧ Q a ⦄ := by
  obtain ⟨a, e, ha⟩ := spec_imp_exists h
  rw [e, spec_ok] at h' ⊢
  exact ⟨ha, h'⟩
/-- The first opening spells `w₁`. -/
theorem challenge_clear {ready : circuit.Ready} (mu : Array U8 64#usize) {d : Vec 6 Fq} {w1 : Vec 6 (ZMod 16)} {e : Vec 6 Fq}
    (he : e = fun k => (((w1 k + (d k).val - 1).val + 1 : ℕ) : Fq)) (hd : Holds ready.d.val (List.ofFn d)) {o : field.Shares}
    (ho : Has o.val 308 (pack 5 16 (e - 1))) : finish.challenge mu ready.d.deref o.deref ⦃ ch => ChallengeIs ch (bytes mu.val) w1 ⦄ := by
  have he' : e - 1 = fun k => (((w1 k + (d k).val - 1).val : ℕ) : Fq) := by
    funext k; simp only [he, Pi.sub_apply, Pi.one_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  refine spec_mono (challenge_spec mu (holds_ofFn.1 hd).reads.deref (O := seen 0 0 308 (pack 5 16 (e - 1)))
    (ho.reads.deref.congr fun i hi => by simpa using (Gyre.Circuit.seen_plain (n := 0) hi).symm)) fun ch h => ?_
  refine (congrArg (ChallengeIs ch _) (funext fun k => ?_)).mp h
  rw [he', Gyre.Circuit.unpack_pack (by norm_num) (by norm_num) (by norm_num [q]) _ (fun k => ZMod.val_lt _) k (by omega),
    ZMod.natCast_zmod_val, nth_val]
  ring
attribute [local irreducible] prepare Gyre.Band.Circuit.prepare keyPrepare keyFinish Gyre.Circuit.finish Gyre.Band.Circuit.finish
  Circ.run List.ofFn Gyre.Circuit.outcome Gyre.Band.Circuit.outcome
theorem run_ret {α : Type} (a : α) : (Circ.ret a : Circ Fq α).run.2 = a := by unfold Circ.run; rfl
theorem signs : Signs := by
  intro key rho t κ k share ready mu hk h1 h2 hs
  obtain ⟨k₀, rfl⟩ := Gyre.Circuit.material_of Gyre.Circuit.Main.generates h1
  rw [Gyre.Circuit.Main.generates.2 E k₀] at h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  have short : Gyre.Online.Short k₀.key := Gyre.Circuit.size_key k₀
  refine ⟨fun τ r hr hi => ?_, fun τ r hr hi => ?_⟩
  · obtain ⟨δ, d, rfl⟩ := Gyre.Circuit.ready_of Gyre.Circuit.Main.prepares hr
    have good σ (h : (Gyre.Circuit.finish H (E k₀.2.2) (image (E k₀.2.2) k₀.key) k₀.material.s1 (δ.ready (E k₀.2.2) d)
        (bytes mu.val)).run.2 = some σ) :=
      good_short short δ ((Prod.ext_iff.1 (Gyre.Circuit.finish_run H _ k₀.key d _ δ)).2.symm.trans h)
    unfold clear
    refine spec_bind (finishes key _ _ share _ hk hs) fun hat h => spec_bind (spec_both (h ready _ mu hi).clear
      (digits_spec (holds_ofFn.1 hi.2.2.2.2.1).reads)) fun o₁ ⟨⟨_, c₁, _, e₁, h⟩, ho⟩ =>
      spec_bind (spec_both h (challenge_clear mu rfl hi.2.2.2.2.2 ho)) fun ch ⟨h, hc⟩ =>
      spec_bind h.clear fun o₂ ⟨_, c₂, _, e₂, h⟩ => spec_bind h fun pass h => ?_
    rw [e₁, e₂] at good ⊢
    cases pass with
    | false => rw [if_neg (by simp)] at h ⊢; rw [h, run_ret]; exact (spec_ok _).2 rfl
    | true =>
      rw [if_pos rfl] at h ⊢
      refine spec_bind h.clear fun o₃ ⟨_, c₃, _, e₃, σ, e₄, h⟩ => ?_
      rw [e₃, e₄, run_ret] at good ⊢
      exact spec_mono h fun out ho hb => (good σ rfl).verifies hk hc hb ho
  · obtain ⟨δ, d, rfl⟩ := Gyre.Band.Circuit.ready_of Gyre.Band.Circuit.Main.prepares hr
    have good σ (h : (Gyre.Band.Circuit.finish H (E k₀.2.2) (image (E k₀.2.2) k₀.key) k₀.material.s1 (δ.ready (E k₀.2.2) d)
        (bytes mu.val)).run.2 = some σ) :=
      good_wide short δ ((Prod.ext_iff.1 (Gyre.Band.Circuit.finish_run H _ k₀.key d _ δ)).2.symm.trans h)
    unfold clearWide
    refine spec_bind (finishesWide key _ _ share _ hk hs) fun hat h => spec_bind (spec_both (h ready _ mu hi).clear
      (digits_spec (holds_ofFn.1 hi.2.2.2.2.1).reads)) fun o₁ ⟨⟨_, c₁, _, e₁, h⟩, ho⟩ =>
      spec_bind (spec_both h (challenge_clear mu rfl hi.2.2.2.2.2 ho)) fun ch ⟨h, hc⟩ => ?_
    have split {P : field.Shares → Prop} {Q} {f : Slice U32 → Result (Option (alloc.vec.Vec U8))}
        (h : (do let own ← finish.responses hat.deref ready ch
                 let own ← band.masked own.deref ready.m.deref ready.m2.deref
                 .ok ⟨own⟩ : Result field.Shares) ⦃ P ⦄) (hf : ∀ x, P x → f x.deref ⦃ Q ⦄) :
        (do let own ← finish.responses hat.deref ready ch
            let psi ← band.masked own.deref ready.m.deref ready.m2.deref
            f psi) ⦃ Q ⦄ := by
      have e (x : Slice U32) : alloc.vec.Vec.deref ⟨x⟩ = x := Slice.ext _ _ (deref_val _)
      have := spec_bind h hf
      simpa only [LawfulMonad.bind_assoc, bind_tc_ok, e] using this
    refine split h.clear fun o₂ ⟨_, c₂, _, e₂, h⟩ => spec_bind h fun doubt h => ?_
    obtain ⟨small, -, h⟩ := spec_imp_exists h
    obtain ⟨n, -, h⟩ := spec_imp_exists h
    rw [e₁, e₂] at good ⊢
    cases small with
    | false =>
      rw [if_neg (by simp)] at h
      obtain ⟨-, e₃, h3, h4⟩ := h
      refine spec_bind h3 fun masks _ => spec_bind (h4 _) fun pass hp => ?_
      rw [hp, if_neg (by simp), e₃, run_ret]; exact (spec_ok _).2 rfl
    | true =>
      rw [if_pos rfl] at h
      refine spec_bind h.2.clear fun o₃ ⟨_, c₃, _, e₃, h⟩ => spec_bind h fun pass h => ?_
      rw [e₃] at good ⊢
      cases pass with
      | false => rw [if_neg (by simp)] at h ⊢; rw [h, run_ret]; exact (spec_ok _).2 rfl
      | true =>
        rw [if_pos rfl] at h ⊢
        obtain ⟨_, c₄, _, e₄, σ, e₅, h⟩ := (spec_ok _).1 h.clear
        rw [e₄, e₅, run_ret] at good ⊢
        exact spec_mono h fun out ho hb => (good σ rfl).verifies hk hc hb ho
end Refine.Gyre
