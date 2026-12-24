import Refine.Pingo.Statement.Whole
import Refine.Pingo.Proof.Keys
import Refine.Pingo.Proof.Store.Key
import Refine.Pingo.Proof.Store.Table
import Refine.Pingo.Proof.Glue
import Refine.Pingo.Proof.Steering.Own
import Refine.Pingo.Proof.Engine
import Refine.Pingo.Proof.Programs
import Refine.Pingo.Proof.Draws.Joined
import Refine.Pingo.Proof.Code
import Refine.Pingo.Proof.Rules
import Fips204.Proof.Model
/-! # From load to the steps -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)
open Fips204 (ml65)
namespace Wh

theorem pub_pk (x : Record) (lr : x.rho.length = 32) : x.pub.pk.encode = x.pk := by
  obtain ⟨t1, t2⟩ := Fips204.pk_trip (p := ml65) x.rho (.ofFn fun j => .ofFn fun i => (x.high (256 * j + i)).1) lr fun i j => by
    simpa [Record.high] using Gl.high_range _
  rw [← Fips204.encode_toPK (pk := x.pk) t1 (matrix x.rho)]
  congr 1
  simp only [Record.pub, Common.KeyOnly.Public.pk, Common.PK.of, Fips204.toPK, Record.pk, t2]
  congr 1
  · funext i
    rw [Fips204.pkEncode, List.getD_append _ _ _ _ (by rw [lr]; exact i.isLt)]
    simp [fix, List.getD_eq_getElem?_getD]
  · funext i
    simp only [Common.high_form, Fips204.toVec, Fin.getElem_fin, Vector.getElem_ofFn, Record.high, Fips204.power2Round, Fips204.d]
    have e : 256 * i.divNat.val + i.modNat.val = i.val := by simp [Fin.divNat, Fin.modNat, Nat.div_add_mod]
    rw [e]; rfl

theorem coins_of {Γ : Family} (W : World Γ) (l : List ℕ) (hl : l.length = W.L.blocks.val * W.L.size.val) (hb : ∀ v ∈ l, v < 2 ^ 13) :
    l = W.putCoins fun b k => (l[b.val * W.L.size.val + k.val]! : ℕ) := by
  have lb := W.L.blocks.2; have ls := W.L.size.2
  unfold World.putCoins
  generalize W.L.blocks.val = m at *
  generalize W.L.size.val = n at *
  have len (m : ℕ) (f : ℕ → List ℕ) (hf : ∀ b, (f b).length = n) : ((List.range m).flatMap f).length = m * n := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf, Nat.succ_mul]
  refine List.ext_getElem (by rw [len _ _ (by simp), hl]) fun i h1 h2 => ?_
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => by subst e; simp at hl; simp [hl] at h1
  have q : i / n < m := (Nat.div_lt_iff_lt_mul n0).2 (hl ▸ h1)
  have r := Nat.mod_lt i n0
  have e : i / n * n + i % n = i := by rw [mul_comm]; exact Nat.div_add_mod i n
  have := Pl.flat_bang (fun b => (List.range n).map fun k => (((l[(Fin.ofNat (2 ^ 16) b).val * n + (Fin.ofNat (2 ^ 16) k).val]! : ℕ) : Coin.Score)).val) n (by simp) m (i / n) (i % n) q r
  rw [e, getElem!_pos _ i h2] at this
  rw [this, getElem!_pos _ _ (by simpa using r), List.getElem_map, List.getElem_range, Fin.val_ofNat, Fin.val_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), e, getElem!_pos l i h1]
  exact (ZMod.val_natCast_of_lt (hb _ (List.getElem_mem h1))).symm
theorem of_ok {α β : Type} {a : α} {y : β} {R : α → β → Prop} (h : Glaze.Runs (ok a) (some y) R) : R a y :=
  (spec_ok (p := fun r => R r y) a).1 h
end Wh

theorem Yields.need {c : Prop} {e} : Yields (need c e) fun _ => c := fun s r h => by
  rw [run_need] at h; by_contra n; rw [if_neg n] at h; cases h
theorem loaded_did (C desc kid i cert) : Yields (loaded C desc kid i cert) fun r => r.2.1.did = didOf desc := by
  unfold loaded underKid verified
  refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .then (R := fun y => y.2.did = didOf desc)
    (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .then .need fun _ h => .pure h) ?_
  rintro ⟨ρ, x⟩ h
  refine .bind fun _ => .bind fun _ => ?_
  split
  · exact .bind fun _ => .pure h
  · exact .throw

/-- The part of Composes that starts from a store. -/
theorem from_store [Keys] [Nonempty Scores.KeptWords] (hp : Proposes) (hm : Matrices) (hq : Prompt) (hw : Words64) {s ρ x k} (st : IsStore s ρ x k)
    (h X deal) (set : Slice Usize) (y) (hy : key.Store.key s set = .ok (.Ok y)) : let Γ := coded ρ h (scaleOf ρ) X deal
    y.group = s.group ∧ ∃ (S : Place Γ ↪o Party Γ) (j : Place Γ), nats set.val = ofFn (S · |>.val) ∧ S j = k.i ∧
      let K := signerOf (Γ := Γ) k (Fips204.real.h x.pk 64) S.toEmbedding j
      ∃ O live, IsKey y K ∧ Meets y K O live ∧
        (∃ O₀ T, O = own O₀ ρ T (fun n => let z := k.part ((Γ.actives n).map S.toEmbedding)
            shapeOf ρ (Scores.scaledRest (scaleOf ρ) z) z.kappa) (Fips204.toMat (matrix x.rho)) ∧
          ∀ tr b n p, ∀ w ∈ O₀.twist tr b n p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w)) ∧ ∀ L : Layout Γ, L.S = S → 0 < L.size.val → ∃ W : World Γ,
        W.K = { K with blocks := L.blocks, size := L.size } ∧ W.O = O ∧ W.L = L ∧ W.key = x.pub ∧ W.part = k.part ∧ W.Agree := by
  intro _
  let Γ := coded ρ h (scaleOf ρ) X deal
  obtain ⟨no, yes⟩ := stores hw Γ s x k set (fun _ => rfl) st
  obtain ⟨S, j, hS, hj⟩ : ∃ (S : Place Γ ↪o Party Γ) (j : Place Γ), nats set.val = ofFn (S · |>.val) ∧ S j = k.i := by
    by_contra c
    have : key.Store.key s set ⦃ r => r = .Err .Refused ⦄ := by rw [no c]; exact (spec_ok _).2 rfl
    rw [hy, spec_ok] at this; cases this
  have ky := yes S j hS hj
  rw [hy, spec_ok] at ky
  have good : k.Good ∧ ∀ n, Γ.Active n j → k.Passes ((Γ.actives n).map S.toEmbedding) := by
    by_contra c; rw [if_neg c] at ky; cases ky
  rw [if_pos good] at ky
  obtain ⟨_, ⟨⟩, eg, hk, sh⟩ := ky
  have rc := st.1
  have hr : OnRow y.group.val.d ρ := eg ▸ rc.row.1
  rw [rc.key.2.1] at hk
  obtain ⟨-, tb, pk, -⟩ := glues _ _ _ rc
  obtain ⟨start, step, verdict, live, c1, c2, c3⟩ := Eng.ownEngine hw Γ y _ hk
  obtain ⟨twist, void, mat, steer, toW, r1, r2, r3, r4⟩ := ownRest hp hm hw y ρ x.pub hr (eg ▸ pk _) (eg ▸ tb)
  let A (n : ℕ) := (Γ.actives n).map S.toEmbedding
  let sp (n : ℕ) := shapeOf ρ (Scores.scaledRest (scaleOf ρ) (k.part (A n))) (k.part (A n)).kappa
  let O : Outside := ⟨start, step, verdict, fun _ _ => none, twist, void, mat, fun _ _ _ _ => none, fun _ _ _ _ => none, steer⟩
  have rot : ∀ tr b n p, ∀ w ∈ O.twist tr b n p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (Scores.vectors (toW w).2) :=
    fun _ _ _ _ w h => ⟨(r2 _ _ _ _ w h).1, (r2 _ _ _ _ w h).2.1⟩
  have md (n : ℕ) : (Γ.Active (n % Γ.turns) j ↔ Γ.Active n j) ∧ A (n % Γ.turns) = A n := by
    have e (p) : Γ.Active (n % Γ.turns) p ↔ Γ.Active n p := by simp only [Family.Active, Family.seat, Nat.mod_mod]
    exact ⟨e j, congrArg (Finset.map S.toEmbedding) (Finset.ext fun p => by simp only [Family.actives, Finset.mem_filter, e])⟩
  refine ⟨eg, S, j, hS, hj, own O ρ (fun w => Scores.vectors (toW w).2) sp (Fips204.toMat (matrix x.rho)), live, hk,
    joined_draws hw Γ y _ O live _ sp _ hr (r1 O live (c1 O)) rot fun n t q => ⟨hq, eg ▸ rc.group, sh n t q⟩, ⟨O, _, rfl, rot⟩, ?_⟩
  rintro L rfl hL
  let W : World Γ := ⟨{ signerOf (Γ := Γ) k (Fips204.real.h x.pk 64) L.S.toEmbedding j with blocks := L.blocks, size := L.size }, O, L, x.pub, k.part,
    toW, fun _ _ => False, fun _ _ => False, fun e => live e (L.blocks.val * L.size.val)⟩
  refine ⟨W.onPrograms (fun w => Scores.vectors w.2) sp, rfl, rfl, rfl, rfl, rfl,
    at_programs hw Γ W (scaleOf ρ) _ sp rfl ?_ rot fun n _ => by show sp _ = _; simp only [sp, (md n).2]; rfl⟩
  refine ⟨hr.2, ⟨rfl, rfl, rfl, hL⟩, ?_, fun n q => ?_, fun _ _ _ _ w h => (r2 _ _ _ _ w h).2.2, r3, fun mu l c hc n q => ?_,
    fun pid e he => (c2 pid _ _).2 e he, fun e m z he h => ?_, fun e m z he h => ?_, nofun,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ h => h.elim⟩
  · exact congrArg (Fips204.real.h · 64) (Wh.pub_pk x (by rw [← rc.more.2.1]; simp [bytes])).symm
  · show (if Γ.Active (n % Γ.turns) j then _ else _) = _
    rw [if_pos ((md n).1.2 q)]
    exact congrArg (fun B => some ((k.part B).share, (k.part B).kappa)) (md n).2
  · have ps := good.2 n q
    unfold Keyed.Passes at ps
    rcases ck : checked ρ (k.draw.rest k.i (A n)) with _ | κ
    · rw [ck] at ps; cases ps
    have e : κ = (k.part (A n)).kappa := by
      have p3 := (Sto.part_eq k hr.2 (A n) (Sto.team_card hr _ j n) (hj ▸ Finset.mem_map_of_mem _ ((Sto.mem_actives j j n).2 q))).2.2
      unfold checked at ck
      dsimp only at ck
      split_ifs at ck
      cases ck; exact p3.symm
    exact e ▸ (roomy ρ hr.2 _ κ ck).2 _ (r4 mu l c hc)
  · obtain ⟨r, hr, q⟩ := c3 e _ m he
    cases (show some r = _ from hr.symm.trans h); exact q
  · obtain ⟨r, hr, q⟩ := c3 e _ m he
    cases (show some r = _ from hr.symm.trans h)
    exact ⟨fun b k => (z.1[b.val * L.size.val + k.val]! : ℕ), fix 64 z.2, Prod.ext (Wh.coins_of W.resting z.1 q.1 q.2.1) (ofFn_fix _ _ q.2.2).symm⟩

theorem composes : Composes := by
  intro _ _ C hC hp hm hq hw desc stored cert kid i s hs
  have hl := ((loads C hC hw tabulates).2 desc stored cert).2 kid i
  rw [hs] at hl
  rcases e : (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val) (bytes stored.val)).run with _ | _ | ⟨⟨ρ, x, k⟩, t⟩ <;> rw [e] at hl
  · have : (ok (.Ok s) : Result (core.result.Result key.Store Abort)) ⦃ _ => True ⦄ := (spec_ok _).2 trivial
    rw [show (ok (.Ok s) : Result (core.result.Result key.Store Abort)) = .div from hl] at this
    simp at this
  · exact (Wh.of_ok hl).elim
  have st' := Wh.of_ok hl
  have st : IsStore s ρ x k := st'
  exact ⟨ρ, x, k, t, rfl, st, fun h X deal set y hy => And.imp_left (fun g => by rw [g, st.1.did]; exact loaded_did _ _ _ _ _ _ _ e)
    (from_store hp hm hq hw st h X deal set y hy)⟩

theorem same_parts : SameParts := fun ρ h k A hA hi => by
  obtain ⟨-, p2, p3⟩ := Sto.part_eq k h A hA hi
  have e : (k.draw.part (shapeRule ρ (scaleOf ρ)) k.i A).kappa = (k.part A).kappa := by
    rw [p3, ← p2]; rfl
  have : k.draw.part (shapeRule ρ (scaleOf ρ)) k.i A = ⟨(k.part A).share, (k.part A).rest, (k.draw.part (shapeRule ρ (scaleOf ρ)) k.i A).kappa⟩ := rfl
  rw [this, e]

theorem feeds_code : Feeds := by
  intro _ _ C hC hp hm hq hw desc stored cert ⟨kid, i⟩ s hs
  obtain ⟨ρ, x, k, t, -, st₀, H⟩ := composes C hC hp hm hq hw desc stored cert kid i s hs
  refine ⟨ρ, x, k, st₀, fun h X deal set ky hy request most fresh p r hn => ?_⟩
  obtain ⟨-, S, j, -, -, O, live, hk, hM, -, hW⟩ := H h X deal set ky.val hy
  obtain ⟨St, nm, rest⟩ := code_plays hw _ ky _ S O live rfl hk hM
  have n := nm request most fresh
  rw [hn] at n
  generalize ExceptT.run (opens _ _ _ _) = o at n
  rcases o with _ | e | o
  · have : (ok (.Ok (p, r)) : Result (core.result.Result _ Abort)) ⦃ _ => True ⦄ := (spec_ok _).2 trivial
    rw [show (ok (.Ok (p, r)) : Result (core.result.Result _ Abort)) = .div from n] at this
    simp at this
  · exact (Wh.of_ok n).elim
  obtain ⟨L, y, e, q1, pos, -, q2, q3, st, same⟩ := Wh.of_ok n
  obtain ⟨W, w1, w2, w3, w4, w5, w6⟩ := hW L e (Nat.pos_of_mul_pos_left pos)
  have sm := fun v => same W v (by rw [w1]) w3
  have es : o.1.2.2 = Stage.named (bytes request.val) (bytes r.val) := by
    have := sm (Classical.choice ⟨⟨fun _ _ => none, fun _ => 0⟩⟩)
    revert this
    generalize o.1.2.2 = z
    cases z <;> intro g <;> try exact g.elim
    obtain ⟨g1, g2⟩ := g
    have q2' : bytes r.val = ofFn y := q2.trans q3
    rw [g1, g2, q1, q2', w1, w3]; rfl
  rw [es] at sm st
  refine ⟨W, y, live, w6, w4, w5, ?_, ?_, sm, fun m v ok => ?_⟩
  · rw [w1]; exact ⟨hk.row, hk.names, hk.set, hk.seeds, hk.pairs, hk.turns⟩
  · rw [w1, w2]; exact ⟨hM.toMeetsRest, hM.fix, hM.latent, hM.nonce⟩
  have := ((rest W p _ _ v ok (by rw [w3]; exact w1) w2 w6 (by rw [w3]; exact st) (sm v)).1 m).1
  dsimp only at this
  revert this
  generalize W.step ok [] (.coins 0) (bytes m.val) _ = q
  rcases q with _ | q
  · exact id
  · exact fun t => spec_mono t fun _ h => ⟨h.1.1, h.2⟩

end Refine.Pingo
