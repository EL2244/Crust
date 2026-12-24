import Refine.Frazil.Proof.Keygen.Later
import Refine.Frazil.Proof.Keygen.Calls
/-! # The claim on step -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.profile (Profile)
open frazil.keygen (Layout Work)
open seed_engine (Abort)
open seed_engine.run (Run)
open Refine.SeedEngine (Fit Formed requestBytes)
open Refine.Frazil.Proof

variable {σ : Source} {p : Profile} {l : Layout} {r : Run} {h : Held} {w : Work}

/-- A round that brings no new value leaves the state as it is. -/
theorem mid_of {d : ℕ} (H : Holds σ p (d - 1) w h) (c : d = 0 ∨ d = 4 ∨ 7 ≤ d) : Mid σ p d w h := by
  refine ⟨H.keys, ?_, ?_, ⟨H.bits.1, H.bits.2.trans ?_⟩, H.level.1, H.level.2.trans ?_⟩
  · have := H.covers; split_ifs at this ⊢ <;> first | exact this | omega
  · have := H.masks; split_ifs at this ⊢ <;> first | exact this | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs
    · rfl
    · rcases c with rfl | rfl | c
      · rfl
      · omega
      · unfold shape; rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem values_spec [X : Ext] {aes} (R : Real X aes) (hp : Loose p) (S : Sized p l) (caps) (hc : nats caps.val = [cap 0, cap 1])
    (H : Holds σ p (r.done.val - 1) w h) (E : Serves p l r) :
    keygen.values p l caps w r ⦃ y w' r' => Did σ p r.done.val r (values σ p l r h r.done.val) y w' r' ⦄ := by
  unfold keygen.values
  simp only [Run.impl.done, bind_tc_ok]
  obtain ⟨e1, e2, e3, e4⟩ := E
  generalize r.done.val = d at *
  replace e1 := fun x hx => e1 x (List.mem_append_right _ hx)
  replace e3 := fun x hx => e3 x (List.mem_append_right _ hx)
  split
  · step with candidates_spec (l := l) H (e1 _ (by simp)) (e2 _ (by simp [sees])) as ⟨y, w', hy⟩
    exact hy
  · exact parts_spec hp S H e1 e2 e3
  · step with spread_spec R hp S H (e1 _ (by simp)) e2 e3 as ⟨w', r', hy⟩
    exact hy
  · exact pick_spec H (e1 _ (by simp)) (e1 _ (by simp)) (e2 _ (by simp [sees])) (e3 _ (by simp))
  · simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    change (Run.public_wide r l.masked.2 >>= _) ⦃ _ ⦄
    step with shows_spec r _ (e2 (l.masked.2, 2) (by simp [sees])) (by decide) as ⟨s, s1, s2, s3⟩
    step with comparisons_spec w.bits.val.deref s caps h.bits (shown r l.masked.2) (by rw [deref_val]; exact H.bits.1) H.bits.2
      (s3 ▸ hold_self s2) (by rw [← s3, residues_length, s1]) hc as ⟨t, t1, t2, t3⟩
    exact ⟨rfl, rfl, .refl r, H.keys, H.covers, H.masks, H.bits, t1, Prod.ext t2 t3⟩
  · step with verdict_spec S caps hc (e1 _ (by simp)) (e2 _ (by simp [sees])) e3 as ⟨r', A, hr⟩
    exact ⟨rfl, hr, A, mid_of H (by omega)⟩
  · change (Run.public_wide r l.verdict.2 >>= _) ⦃ _ ⦄
    step with shows_spec r _ (e2 (l.verdict.2, 1) (by simp [sees])) (by decide) as ⟨s, s1, s2, s3⟩
    step with passed_spec s s2 as ⟨y, hy⟩
    rw [hy, s3]
    simp only [values, need, orTest]
    split
    · exact ⟨rfl, rfl, .refl r, mid_of H (by omega)⟩
    · rfl
  · step with public_key_spec hp S H (e4 rfl) e3 as ⟨y, r', hy⟩
    exact hy
  · rename_i c1 c2 c3 c5 c6 c12 c13 c14
    have : values σ p l r h d = .ok (h, []) := by
      unfold values
      split <;> first | rfl | contradiction
    rw [this]
    exact (spec_ok _).2 ⟨rfl, rfl, .refl r, mid_of H (by
      have := mt (congrArg id) c1; have := mt (congrArg id) c2; have := mt (congrArg id) c3; have := mt (congrArg id) c5
      have := mt (congrArg id) c6; omega)⟩

theorem between_spec [X : Ext] {aes} (R : Real X aes) (K : keygen.Keygen) (F : FitsOn Loose K) (k) (hk : Seeded k) (hs : Frazil.Serves k.terms K.profile)
    (B : Before aes K k r σ h) (E : Serves K.profile K.layout r) : keygen.Keygen.between K k r ⦃ y K' r' =>
      match between σ K.profile K.layout r h with
      | .error e => y = .Err e ∧ K' = { K with work := none }
      | .ok x => y = .Ok () ∧ r' = x.2 ∧ ∃ w, K' = { K with work := some w } ∧ Holds σ K.profile r.done.val w x.1 ⦄ := by
  unfold keygen.Keygen.between
  simp only [Run.impl.done, Run.impl.rid, bind_tc_ok]
  refine spec_bind (Pₘ := fun K1 => ∃ w, K1 = { K with work := some w } ∧ Holds σ K.profile (r.done.val - 1) w h) ?_ ?_
  · unfold Before at B
    split
    · rename_i c
      have c' : r.done.val = 0 := by rw [c]; rfl
      rw [if_pos c'] at B
      obtain ⟨rfl, rfl⟩ := B
      step with (moves_holds X aes R _ F.1).1 k r.rid hk hs as ⟨m, m1, m2⟩
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step as ⟨z, hz⟩
      have := cands
      step as ⟨t, ht⟩
      rw [c']
      exact ⟨_, rfl, ⟨hk, hs⟩, m1, m2, ⟨hz ▸ hold_nil, rfl⟩, ht, rfl⟩
    · rename_i c
      rw [if_neg fun (e : r.done.val = 0) => c (UScalar.eq_of_val_eq e)] at B
      obtain ⟨w, e, H⟩ := B
      exact (spec_ok _).2 ⟨w, by rw [← e], H⟩
  · rintro _ ⟨w, rfl, H⟩
    simp only [core.option.Option.take]
    step with values_spec R F.1 F.2.1 K.caps F.2.2 H E as ⟨y, w1, r1, hy⟩
    simp only [between]
    rcases ev : values σ K.profile K.layout r h r.done.val with e | x <;> rw [ev] at hy
    · rw [show y = .Err e from hy]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
      exact (spec_ok _).2 ⟨rfl, rfl⟩
    · obtain ⟨rfl, e1, A, M⟩ := hy
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with level_spec F.2.1 r1 A w1.tree x.1.level M.level.1 _ rfl M.level.2
        (fun u hu => E.1 _ (List.mem_append_left _ (List.mem_map_of_mem (Option.mem_toList.2 hu))))
        (fun a ha y hy => by
          have := E.2.2.1 y (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, Option.mem_toList.2 ha, hy⟩))
          rwa [if_neg fun e => by rw [e] at ha; cases ha] at this) as ⟨t, r2, g1, g2, g3⟩
      refine ⟨?_, ⟨w1.masks, w1.bits, t⟩, rfl, ⟨M.keys, M.covers, M.masks, M.bits, g1, g2⟩⟩
      rw [g3, e1, ← List.foldl_append]

theorem is_err {T : Type} (y : Outcome T) : core.result.Result.is_err y = ok (match y with | .Ok _ => false | .Err _ => true) := by
  cases y <;> rfl
/-- step is next, and a refusal ends the holder. -/
theorem step_of [X : Ext] (W : Refine.SeedEngine.Words64) (K : keygen.Keygen) (k) {on} (hk : EitherBy on k) (b : Slice U8) (hs : Same K k) (Q : Outcome (alloc.vec.Vec U8) → keygen.Keygen → Prop)
    (h : (match K.waiting with
      | none => keygen.Keygen.round { K with waiting := none } k b
      | some p => keygen.Keygen.join { K with waiting := none } k p.1 p.2 b) ⦃ y K' => match y with
        | .Ok _ => Q y K'
        | .Err _ => Q y { K' with run := none, work := none } ⦄) : keygen.Keygen.step K k b ⦃ y K' => Q y K' ⦄ := by
  unfold keygen.Keygen.step
  refine spec_bind (Pₘ := fun x => match x.1 with | .Ok _ => Q x.1 x.2 | .Err _ => Q x.1 { x.2 with run := none, work := none }) ?_ ?_
  · unfold keygen.Keygen.next
    simp only [core.option.Option.take]
    refine same_keys W K k hk _ _ fun c hc => ?_
    rw [if_pos (hc.2 hs)]
    cases e : K.waiting <;> rw [e] at h <;> exact h
  · rintro ⟨y, K'⟩ hy
    cases y <;> simpa [is_err] using hy

theorem stepping [X : Ext] {aes} (R : Real X aes) (K : keygen.Keygen) {on} (k b) (F : FitsOn Loose K) (hk : EitherBy on k) (sk : Seeded k) :
    Stepping aes K k b := by
  refine ⟨fun hs => ?_, fun hs hv => ⟨fun s plan hw => ?_, fun hw => ⟨fun hr => ?_, fun r₀ x r hr e => ?_⟩⟩⟩
  · unfold keygen.Keygen.step keygen.Keygen.next
    simp only [core.option.Option.take]
    refine spec_bind (Pₘ := fun x => x = (.Err .Order, { K with waiting := none })) (same_keys R.words K k hk _ _ fun c hc => ?_) ?_
    · rw [if_neg fun e => hs (hc.1 e)]; exact (spec_ok _).2 rfl
    · rintro _ rfl; simp [is_err, ended]
  · obtain ⟨y, ey, hy⟩ := spec_imp_exists (Refine.SeedEngine.Proof.decodeRequest_spec b)
    unfold requestOf
    cases y with
    | Err a =>
      rw [dif_neg hy.2]
      refine step_of R.words K k hk b hs _ ?_
      simp [hw, keygen.Keygen.join, ey, core.result.Result.Insts.CoreOpsTry.branch, passed_on, hy.1, ended]
    | Ok q =>
      have ex : ∃ r, Formed r ∧ requestBytes r = bytes b.val := ⟨q, hy⟩
      have eq : ex.choose = q := (Refine.SeedEngine.Proof.requestBytes_inj (x := []) (x' := []) ex.choose_spec.1 hy.1
        (by rw [ex.choose_spec.2, hy.2])).1
      rw [dif_pos ex, eq]
      by_cases c : q.body.val = []
      · rw [if_pos c]
        intro nothing x hn e
        have : (Std.Array.empty U8).to_slice = nothing := Slice.ext _ _ (by rw [hn, to_slice_val]; exact List.length_eq_zero_iff.1 (Std.Array.empty U8).property)
        cases x with
        | Err a =>
          refine step_of R.words K k hk b hs _ ?_
          simp [hw, keygen.Keygen.join, ey, core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended, alloc.vec.Vec.is_empty, c, lift, this, e]
        | Ok x =>
          obtain ⟨r, out⟩ := x
          refine step_of R.words K k hk b hs _ ?_
          simp [hw, keygen.Keygen.join, ey, core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.is_empty, c, lift, this, e]
      · rw [if_neg c]
        refine step_of R.words K k hk b hs _ ?_
        simp [hw, keygen.Keygen.join, ey, core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.is_empty, c, ended]
  · refine step_of R.words K k hk b hs _ ?_
    simp [hw, keygen.Keygen.round, hr, core.option.Option.take, ended]
  · cases x with
    | Err a =>
      refine step_of R.words K k hk b hs _ ?_
      simp [hw, keygen.Keygen.round, hr, core.option.Option.take, e, core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended]
    | Ok u =>
      refine ⟨fun hn h0 => step_of R.words K k hk b hs _ ?_, fun σ h B E => ?_⟩
      · have : ¬ r.done = 0#usize := fun c => h0 (by rw [c]; rfl)
        simp [hw, keygen.Keygen.round, keygen.Keygen.between, Run.impl.done, this, hn, hr, core.option.Option.take, e,
          core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended]
      · obtain ⟨⟨y, K', r'⟩, eb, hb⟩ := spec_imp_exists (between_spec R { K with waiting := none, run := none } F k sk hv B E)
        simp only [uncurry'_pair, uncurry_apply_pair] at hb
        rcases ev : between σ K.profile K.layout r h with a | ⟨h', r1⟩ <;> rw [ev] at hb
        · obtain ⟨rfl, rfl⟩ := hb
          refine step_of R.words K k hk b hs _ ?_
          simp [hw, keygen.Keygen.round, hr, core.option.Option.take, e, eb, core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended]
        · obtain ⟨rfl, rfl, w, rfl, H⟩ := hb
          intro y r'' es
          cases y with
          | Err a =>
            refine step_of R.words K k hk b hs _ ?_
            simp [hw, keygen.Keygen.round, hr, core.option.Option.take, e, eb, es, core.result.Result.Insts.CoreOpsTry.branch, passed_on, ended]
          | Ok out =>
            refine step_of R.words K k hk b hs _ ?_
            simp only [hw, keygen.Keygen.round, hr, core.option.Option.take, e, eb, es, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              uncurry_apply_pair]
            exact (spec_ok _).2 ⟨rfl, w, by rw [← hw], H⟩
theorem steps_holds [X : Ext] : Steps := fun _ R K k b F hk => stepping R K k b ⟨F.1.toLoose, F.2⟩ hk.eitherBy hk.seeded
theorem laterOn_holds [X : Ext] : LaterOn := fun _ R =>
  ⟨fun K _ k b F hk => ⟨stepping R K k b F hk, fun fresh => finishing R.words K k b fresh F.1 F.1 hk⟩, grouping⟩

end Refine.Frazil.Keygen.Proof
