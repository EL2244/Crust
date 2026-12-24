import Refine.NunatakCores.Proof.Party.Start
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores.Proof
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

omit X in
theorem FitParty.spend {P : Party} (h : FitParty P) {i : Usize} {a : pool.Open} (ha : P.pool.attempts.val[i.val]? = some a) (part : Usize)
    (hp : part.val ≤ P.share.group.profile.stages.val) :
    pool.Pool.spend P.pool i part ⦃ r pl => match (memory flying P.pool).spend i.val part.val with
      | none => r = .Err .Used ∧ pl = P.pool
      | some (k, m) => ∃ x, r = .Ok x ∧ kept x = k ∧ memory flying pl = m ∧ FitParty { P with pool := pl } ∧ pl.attempts.val[i.val]? = some a ∧
          FitItem P.share.group.profile P.share.me.val x.item ∧ x.item.part.val = part.val ∧ x.item.signers = a.signers ⦄ := by
  obtain ⟨-, -, -, h4, h5, -⟩ := h.opened ha
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  refine spec_mono (((pools_holds _ id P.pool P.limits).2.2.1 i (by rwa [memory_length])).2 part fun x hx => ?_) ?_
  · rw [memory_at id ha] at hx; cases hx
    simp only [NunatakCores.opened, List.length_map]; omega
  rintro ⟨r, pl⟩ ⟨e1, e2⟩
  rw [memory_eq_map flying, Memory.map_spend]
  cases c : (memory id P.pool).spend i.val part.val with
  | none =>
    rw [c] at e1
    cases r with
    | Ok _ => exact e1.elim
    | Err e => cases (show e = .Used from e1); exact ⟨rfl, e2 rfl⟩
  | some y =>
    rw [c] at e1
    cases r with
    | Err _ => exact e1.elim
    | Ok x =>
      cases (show (kept x, memory id pl) = y from e1)
      obtain ⟨a', j, g1, g2, -, g4, -, -⟩ := Memory.spend_some c
      rw [memory_at id ha] at g1; cases g1
      have hk := List.mem_of_getElem? g4
      have s := h5 ((kept x).id, part.val) (List.mem_zipIdx_iff_getElem?.2 g2) _ hk rfl
      refine ⟨x, rfl, rfl, memory_eq_map .., h.below (Memory.spend_below c), ?_, (h.pool.items _ hk).1, s.1, UScalar.eq_of_val_eq s.2⟩
      have e := Memory.spend_attempts c
      have : memory id ⟨P.pool.items, pl.attempts⟩ = memory id P.pool := congrArg (Memory.mk _) e
      rw [← ha, ← whole_holds this]

theorem advance_spec (W : Words64) {P : Party} (h : FitParty P) (i : Usize) (out : alloc.vec.Vec U8) {a : pool.Open} {f : pool.Flight}
    (ha : P.pool.attempts.val[i.val]? = some a) (hf : a.flight = some f) (ho : out.val.length < 2 ^ 59) (cap : ℕ) {o : Signer.Outcome}
    (e : Signer.advance P (memory flying P.pool) i.val (opened flying a) (flying f) = some o) :
    Party.next P i out ⦃ r P' out' => Did P (bytes out.val) cap o (uncounted r) P' (bytes out'.val) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.opened ha
  obtain ⟨f1, f2, f3, f4⟩ := h6 f hf
  have hs := h.row.block_eq
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  have g := h.refly ha none (by simp)
  have gm := memory_refly flying ha none
  have ga : (P.pool.attempts.set i { a with flight := none }).val[i.val]? = some { a with flight := none } := by simp [hi]
  have S := fun st : sign.Step => sends_holds W P.share P.layer.val.deref P.limits _ st out h.share h.limits (by simpa using h.layer_length)
  have N := fun d => lengths_holds P.share (Signer.layer P) a.signers.val d h.row h1
  unfold Party.next
  unfold Signer.advance at e
  have big := @usize_big
  obtain ⟨n, e1, hn⟩ := Pool.succ_eq f.sent (n := 8) (by omega) (by omega)
  obtain ⟨s1, e2, hs1⟩ := Pool.succ_eq P.share.group.profile.stages (n := 8) (by omega) (by omega)
  obtain ⟨part, e3, hpart⟩ := spec_imp_exists (Usize.rem_spec n (y := s1) (by omega))
  simp only [vec_get_mut _ _ ha, bind_tc_ok, core.option.Option.take, uncurry_apply_pair, hf, e1, e2, e3, vec_get _ _ ga,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, view.Limits.holds, if_true]
  have en : (flying f).sent + 1 = n.val := hn.symm
  simp only [en] at e
  split
  · rw [if_pos (by scalar_tac)] at e
    obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
    refine spec_bind ((S ⟨a.signers, f.d, n⟩ h1 ho).2.2.2 a.data f.u.deref x h3 (by simpa using f4 (by scalar_tac)) (by scalar_tac)
      (by simpa [Signer.layer, flying, opened] using ex)) fun o eo => ?_
    refine spec_bind (g.close i (by simpa using hi)) fun pl ⟨e1, e2⟩ => (spec_ok _).2 ⟨rfl, e2, rfl, Nat.zero_le _, eo, ?_, ?_⟩
    · exact (((N _).2.2.2 a.data _ h3 (by simpa [flying] using f4 (by scalar_tac)) x ex).trans_le (sentBytes_le h.row _).2)
    · rw [e1, gm, Memory.refly_close]
  · rw [if_neg (by scalar_tac)] at e
    have ep : n.val % (P.share.group.profile.stages.val + 1) = part.val := by rw [hpart, hs1]
    have lp : part.val ≤ P.share.group.profile.stages.val := by have := Nat.mod_lt n.val (show 0 < s1.val by omega); omega
    rw [ep] at e
    refine spec_bind (g.spend ga part lp) ?_
    rintro ⟨r, pl⟩ hr
    rw [gm, Memory.refly_spend] at hr
    cases c : (memory flying P.pool).spend i.val part.val with
    | none =>
      rw [c] at hr e
      obtain ⟨rfl, rfl⟩ := hr
      cases e
      refine spec_bind (g.close i (by simpa using hi)) fun pl ⟨e1, e2⟩ => (spec_ok _).2 ⟨rfl, e2, rfl, ?_⟩
      rw [e1, gm, Memory.refly_close]
    | some y =>
      rw [c] at hr e
      obtain ⟨x, rfl, ek, em, gp, pa, x1, x2, x3⟩ := hr
      obtain ⟨k, m'⟩ := y
      dsimp only at ek em e
      simp only [uncurry_apply_pair]
      subst ek
      split
      · rw [if_pos (by scalar_tac)] at e
        obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
        have p0 : x.item.part.val ≠ 0 := by rw [x2, ← ep, Nat.mod_eq_of_lt (by scalar_tac)]; omega
        simp only [bind_assoc]
        refine spec_bind ((S ⟨a.signers, f.d, n⟩ h1 ho).2.1 f.view x.item z f1 x1 p0 (by scalar_tac) (by scalar_tac)
          (by simpa [Signer.layer, flying, opened, kept] using ez)) fun o eo => ?_
        simp only [vec_get_mut _ _ pa, bind_tc_ok, uncurry_apply_pair]
        refine ⟨rfl, gp.refly pa _ ?_, rfl, Nat.zero_le _, eo, ?_, ?_⟩
        · rintro _ ⟨⟩
          exact ⟨f1, f2, by scalar_tac, fun e => by scalar_tac⟩
        · exact (((N _).2.1 n.val _ x.item x1 p0 (by omega) (by scalar_tac) z ez).trans_le (sentBytes_le h.row _).2)
        · rw [memory_refly flying pa, em, Memory.refly_refly, fly_eq]; rfl
      · rw [if_neg (by scalar_tac)] at e
        obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
        have en' : n.val = P.share.group.profile.stages.val + 1 := by scalar_tac
        have p0 : x.item.part.val = 0 := by rw [x2, ← ep, en', Nat.mod_self]
        simp only [bind_assoc, vec_get _ _ pa, bind_tc_ok]
        refine spec_bind ((S ⟨a.signers, f.d, n⟩ h1 ho).2.2.1 f.view a.data x.item z.1 z.2 f1 h3 x1 p0 en'
          (by simpa [Signer.layer, flying, opened, kept] using ez)) ?_
        rintro ⟨own, o⟩ ⟨eo1, eo⟩
        simp only [vec_clone, vec_get_mut _ _ pa, bind_tc_ok, uncurry_apply_pair]
        refine ⟨rfl, gp.refly pa _ ?_, rfl, Nat.zero_le _, eo, ?_, ?_⟩
        · rintro _ ⟨⟩
          exact ⟨f1, eo1.1.1, en'.le, fun _ => x1.own p0 (by rw [x3]; exact h1.2.2)⟩
        · exact (((N _).2.2.1 _ a.data x.item x1 p0 z ez).trans_le (sentBytes_le h.row _).2)
        · rw [memory_refly flying pa, em, Memory.refly_refly, fly_eq]
          simp only [Option.map_some, flying, eo1.1.2, eo1.2, kept]

end Refine.NunatakCores
