import Refine.MoulinMajorityFull.Proof.BatchLoadAttempts
import Refine.MoulinMajorityFull.Proof.BatchPure
import Refine.MoulinMajorityFull.Proof.BatchRules
import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.SteerTable
open Common Refine.MoulinMajorityFull.Online Moulin Moulin.Engine MoulinMajority
open moulin_majority_full.dist moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

structure LoadLaws (I : open.Opener Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (At : ℕ → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (keep : OutputShares)
    (serve : (y : MoulinMajority.Ask) → StateT S Prg y.Ans) (member : Bool) : Prop where
  rel : ∀ k x s, At k x s → Rel x s
  spreadList : ∀ x s (xv : OutputShares → Vals) (points : secret.Secret (alloc.vec.Vec field.Fp)), At 0 x s →
    (if member then Audit.Tab IsP points.val 2816 (fun k => (MoulinMajority.cut (2816, 0) (xv keep) k).1) else points.val = []) →
    Meets X.toTables line endKind
      (open.spread_and_list field.Fp.Insts.Moulin_majority_fullOpenOpens I x (Array.make 2#usize [wire.Name.Load, wire.Name.Loaded] (by simp))
        points COORDINATES) ((lateP p keep serve (openBatched t i (2816, 0) xv 0 .other)).run s) (line x)
      fun r x' v => At 2 x' v.2 ∧ ∃ vals y, r = .Ok vals ∧ v.1 = .done y ∧ Goods fpLaws vals.val ∧
        vals.val.map fpLaws.val = halfRow halfP y.1 2816
  matrix : ∀ s rho l, exec X.toTables ((serve (.matrix rho)).run s).run l = (.ok (.ok (X.ora (.a rho), s)), l)

theorem load_meets_gen (I : open.Opener Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (At : ℕ → Self → S → Prop) {t : MoulinMajority.Task G} {i : Party G} {keep : OutputShares} {serve : (y : MoulinMajority.Ask) → StateT S Prg y.Ans}
    (member : Bool) (hL : LoadLaws I line p Rel At t i keep serve member) {x : Self} {s : S} (hx : At 0 x s) {key : KeyInfo} {word : Vals} {told : ℕ → Option (ℕ → Fp)}
    {pk : fips.PublicKey} (hpk : PublicKeyIs pk key.rho (X.ora (.a key.rho)) key.t) {c : Params}
    (hc : ClassReads c (G.params t.committee)) {share : secret.Secret (alloc.vec.Vec field.Fp)}
    {sq : secret.Secret (alloc.vec.Vec field.Fq)} {outs : batch.Outputs}
    (hshare : if member then Audit.Tab IsP share.val 2944 (fun k => (keep .key k).1) else share.val = [])
    (hsq : if member then Audit.Tab IsQ sq.val 1280 (fun k => (keep .key k).2) else sq.val = [])
    (hm : if member then Audit.Tab IsP outs.m.val 2816 (fun k => (keep .keyMask k).1) else outs.m.val = [])
    {dz : ℕ → ℕ → Fq} {sh : ℕ → ℕ → Fp} {im : ℕ → ℕ → Fq}
    (hsum : ∀ τ y, told τ = some y → ∀ m : Fin (256 * 6), (word (1536 * τ + m)).2 + image (X.ora (.a key.rho)) (MoulinMajority.rounded t y 0) m =
      im τ m + image (X.ora (.a key.rho)) (MoulinMajority.rounded t (sh τ) 0) m)
    (hO : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
      ∃ y, told τ.val = some y ∧ Audit.Tab IsP shown.val 2816 (sh τ.val) ∧ Audit.Tab IsQ tr.image.val 1536 (im τ.val) ∧
        Audit.Tab IsQ tr.z.val (if member then 0 else 1280) (dz τ.val) ∧ (member = true → PointsIs tr τ.val keep))
    (hrise : (outs.attempts.val.map fun e => (e.map (·.1.val)).getD 0).Pairwise (· < ·))
    (hcover : ∀ τ, (told τ).isSome → ∃ k, ∃ hk : k < outs.attempts.val.length, (outs.attempts.val[k]).map (·.1.val) = some τ)
    (hpast : ∀ τ, t.attempts ≤ τ → told τ = none) (htries : t.attempts < 2 ^ 16) :
    Meets X.toTables line endKind (batch.load I x pk c share sq outs) ((lateP p keep serve (openMaskedKey t i key word told)).run s)
      (line x) fun r x' v => At 2 x' v.2 ∧ match v.1 with
        | .done pool => ∃ ts, r = .Ok ts ∧ AttemptsIs ts pool (G.params t.committee) (if member then some keep else none)
            (fun τ k => dz τ k + nth (MoulinMajority.rounded t (sh τ) 0).1 k) ∧
            ts.attempts.val.length ≤ t.attempts ∧ ∀ τ, (pool.image τ).isSome → (told τ).isSome
        | .last _ => False := by
  have hco : COORDINATES.val = 2816 := Audit.coordinates
  have hless : batch.less (alloc.vec.Vec.deref share) (alloc.vec.Vec.deref outs.m) ⦃ f =>
      if member then Audit.Tab IsP f.val 2816 (fun k => (MoulinMajority.cut (2816, 0) ((fun o : OutputShares => o .key - o .keyMask) keep) k).1) else f.val = [] ⦄ := by
    cases member
    · simp only [Bool.false_eq_true, ↓reduceIte] at hshare hm ⊢
      refine spec_mono (less_spec' (n := 0) (n₁ := 0) (sv := 0) (mv := 0) ?_ ?_ le_rfl (by scalar_tac)) fun f hf => ?_
      · rw [Audit.deref_val, hshare]; exact Audit.Tab.nil _
      · rw [Audit.deref_val, hm]; exact Audit.Tab.nil _
      · exact List.eq_nil_of_length_eq_zero hf.1
    · simp only [↓reduceIte] at hshare hm ⊢
      refine spec_mono (less_spec' (by rw [Audit.deref_val]; exact hshare) (by rw [Audit.deref_val]; exact hm)
        (by norm_num) (by scalar_tac)) fun f hf => hf.congr fun k hk => ?_
      simp [MoulinMajority.cut, hk]
  have hpastS : batch.past (alloc.vec.Vec.deref share) COORDINATES ⦃ g =>
      match (if member then some keep else none) with
      | some o => Audit.Tab IsP g.val 128 (fun j => (o .key (2816 + j)).1) | none => g.val = [] ⦄ := by
    cases member
    · simp only [Bool.false_eq_true, ↓reduceIte] at hshare ⊢
      exact past_nil (by rw [Audit.deref_val, hshare]) _
    · simp only [↓reduceIte] at hshare ⊢
      refine spec_mono (past_spec (by rw [Audit.deref_val]; exact hshare) _ (by rw [hco]; norm_num)) fun g hg => ?_
      rw [hco] at hg; exact hg
  unfold batch.load openMaskedKey
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine Check.meets_step hless fun formed hformed => ?_
  refine Check.meets_step hpastS fun gm hgm => ?_
  simp only [core.mem.drop, bind_tc_ok]
  rw [lateP_bind, StateT.run_bind]
  have h1 := hL.spreadList x s (fun o => o .key - o .keyMask) formed hx hformed
  refine meets_bind_fun h1 ?_ ?_
  · rintro r1 x2 ⟨lst, σ2⟩ ⟨hA2, vals, y, rfl, hy, hgood, hvals⟩
    simp only at hy
    subst hy
    show Meets _ _ _ (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok vals) >>= _) _ _ _
    simp only [Check.branch_ok, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    have hf := fps_of_goods hgood hvals
    refine Check.meets_step (Circ.forward_each_spec _ 2816 _ hf) fun s4 hs4 => ?_
    have hM : ∀ j (hj : j < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[j] = some (τ, shown, tr) ∧
        Audit.Tab IsP shown.val 2816 (sh τ.val) ∧ Audit.Tab IsQ tr.image.val 1536 (im τ.val) ∧
          Audit.Tab IsQ tr.z.val (if member then 0 else 1280) (dz τ.val) := by
      intro j hj
      obtain ⟨τ, shown, tr, e, y, hy, hs, hi, hz, -⟩ := hO j hj
      exact ⟨τ, shown, tr, e, hs, hi, hz⟩
    have hnum : ∀ j (hj : j < outs.attempts.val.length), numAt outs.attempts.val[j] < 2 ^ 16 := by
      intro j hj
      obtain ⟨τ, shown, tr, e, y, hy, -⟩ := hO j hj
      have hlt : τ.val < t.attempts := by
        by_contra hc; rw [hpast τ.val (by omega)] at hy; cases hy
      rw [e]; show τ.val < 2 ^ 16; omega
    refine Check.meets_step (load_loop0_rising (xs := sh) (wd := im) (dz := dz) hpk (Audit.ClassReads.is hc) (by split <;> norm_num) hM hrise hnum) fun tr htr => ?_
    simp only [fips.PublicKey.impl.matrix, bind_tc_ok]
    refine Check.meets_step (Steer.new_spec hpk.1) fun tb htb => ?_
    simp only [signing.Attempts.new, alloc.sync.Arc.new, bind_tc_ok]
    rw [lateP_ask_bind, StateT.run_bind]
    refine meets_exec_bind (a := (X.ora (.a key.rho), σ2)) (hL.matrix σ2 key.rho _) ?_
    have hsl : Audit.Tab IsP (({ slice := s4 } : alloc.vec.Vec field.Fp)).val 2816 fun n => slot (fun k => (y.1 k).1) (n / 256) (n % 256) :=
      (tab_of_fps hs4).congr fun n hn => slots_apply _ n hn
    have hsq' : match (if member then some keep else none) with
        | some o => Audit.Tab IsQ sq.val 1280 (fun j => (o .key j).2) | none => sq.val = [] := by
      cases member <;> simpa using hsq
    have hO' : ∀ j (hj : j < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[j] = some (τ, shown, tr) ∧
        (told τ.val).isSome ∧ ∀ o', (if member then some keep else none) = some o' → PointsIs tr τ.val o' := by
      intro j hj
      obtain ⟨τ, shown, tr, e, y', hy', -, -, -, hp⟩ := hO j hj
      refine ⟨τ, shown, tr, e, by rw [hy']; rfl, fun o' ho' => ?_⟩
      cases member
      · simp at ho'
      · simp only [↓reduceIte, Option.some.injEq] at ho'; subst ho'; exact hp rfl
    exact meets_pure rfl rfl ⟨hA2, _, rfl, attempts_is t hsum hpk htb hc hsl hgm hsq' htr.1 htr.2.1 hO' hcover (by cases member <;> rfl), (by
      show tr.val.length ≤ _
      rw [htr.2.2, lenAfter]
      split_ifs with c0
      · exact Nat.zero_le _
      · obtain ⟨τ, shown, tr', e, y', hy', -⟩ := hO (outs.attempts.val.length - 1) (by omega)
        rw [List.getD_eq_getElem _ _ (by omega), e]
        by_contra hc; rw [hpast τ.val (by simp only [numAt] at hc; simp at hc; omega)] at hy'; cases hy'), fun τ h => by simpa using h⟩
  · intro r1 x2 h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨.Err e, by simp [Check.branch_err, Check.residual_err], ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he

theorem load_meets (I : open.Opener Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (At : ℕ → Self → S → Prop) {t : MoulinMajority.Task G} {i : Party G} {keep : OutputShares} {serve : (y : MoulinMajority.Ask) → StateT S Prg y.Ans}
    (member : Bool) (hL : LoadLaws I line p Rel At t i keep serve member) {x : Self} {s : S} (hx : At 0 x s) {key : KeyInfo} {word : Vals} {told : ℕ → Option (ℕ → Fp)}
    {pk : fips.PublicKey} (hpk : PublicKeyIs pk key.rho (X.ora (.a key.rho)) key.t) {c : Params}
    (hc : ClassReads c (G.params t.committee)) {share : secret.Secret (alloc.vec.Vec field.Fp)}
    {sq : secret.Secret (alloc.vec.Vec field.Fq)} {outs : batch.Outputs}
    (hshare : if member then Audit.Tab IsP share.val 2944 (fun k => (keep .key k).1) else share.val = [])
    (hsq : if member then Audit.Tab IsQ sq.val 1280 (fun k => (keep .key k).2) else sq.val = [])
    (hm : if member then Audit.Tab IsP outs.m.val 2816 (fun k => (keep .keyMask k).1) else outs.m.val = [])
    {dz : ℕ → ℕ → Fq}
    (hO : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
      ∃ y, told τ.val = some y ∧ Audit.Tab IsP shown.val 2816 y ∧ Audit.Tab IsQ tr.image.val 1536 (fun j => (word (1536 * τ.val + j)).2) ∧
        Audit.Tab IsQ tr.z.val (if member then 0 else 1280) (dz τ.val) ∧ (member = true → PointsIs tr τ.val keep))
    (hrise : (outs.attempts.val.map fun e => (e.map (·.1.val)).getD 0).Pairwise (· < ·))
    (hcover : ∀ τ, (told τ).isSome → ∃ k, ∃ hk : k < outs.attempts.val.length, (outs.attempts.val[k]).map (·.1.val) = some τ)
    (hpast : ∀ τ, t.attempts ≤ τ → told τ = none) (htries : t.attempts < 2 ^ 16) :
    Meets X.toTables line endKind (batch.load I x pk c share sq outs) ((lateP p keep serve (openMaskedKey t i key word told)).run s)
      (line x) fun r x' v => At 2 x' v.2 ∧ match v.1 with
        | .done pool => ∃ ts, r = .Ok ts ∧ AttemptsIs ts pool (G.params t.committee) (if member then some keep else none)
            (fun τ k => dz τ k + nth (MoulinMajority.rounded t ((told τ).getD 0) 0).1 k) ∧
            ts.attempts.val.length ≤ t.attempts ∧ ∀ τ, (pool.image τ).isSome → (told τ).isSome
        | .last _ => False :=
  load_meets_gen I line p Rel At member hL hx hpk hc hshare hsq hm (sh := fun τ => (told τ).getD 0)
    (im := fun τ m => (word (1536 * τ + m)).2) (fun τ y h m => by simp only [h, Option.getD_some]) (fun k hk => by
      obtain ⟨τ, shown, tr, e, y, hy, hs, r⟩ := hO k hk
      exact ⟨τ, shown, tr, e, y, hy, by simp only [hy, Option.getD_some]; exact hs, r⟩) hrise hcover hpast htries
end Refine.MoulinMajorityFull.Batch
