import Refine.GlazeDealer.Proof.Keys
import Refine.GlazeDealer.Proof.Game.Pieces
import Refine.Glaze.Proof.Carried.More.Own
import Refine.Glaze.Game
/-! # The deal beside the game -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Pair)
open Fips204 (R Rq real)
open List (range Forall₂)
open _root_.Glaze.Game (Row rows Party PieceSet B32)
open Play (Flat pairOf Setup Outer)

theorem checked_each {v : key.Rest → Except key.KeyCheck (R × R)} {M κ} (h : checked v M = .ok κ) :
    Forall₂ (fun m k => ∃ g, v (restOf m) = .ok (k, g)) M κ := by
  induction M generalizing κ with
  | nil => cases h; exact .nil
  | cons m M ih =>
    rw [checked, List.mapM_cons] at h
    cases e : v (restOf m) with
    | error _ => rw [e] at h; cases h
    | ok y =>
      cases e' : checked v M with
      | error _ => rw [e, show List.mapM _ M = _ from e'] at h; cases h
      | ok z => rw [e, show List.mapM _ M = _ from e'] at h; cases h; exact .cons ⟨y.2, e⟩ (ih e')

theorem inGame : InGame := by
  intro a ea r hr tn d ed
  have row : IsRow r := .inl ⟨a, ea, hr⟩
  obtain ⟨d', e', D, z⟩ := spec_imp_exists (rowsHold.1 r row)
  obtain rfl : d' = d := by simpa using e'.symm.trans ed
  have same := Play.sameRows a ea r hr
  rw [ed, spec_ok] at same
  obtain ⟨ρ, hρ, sizes, d1, d2, m0, b, -⟩ := same
  have f : r.format = .MlDsa65 ∧ r.cell_bits.val = 10 := by
    obtain ⟨_, -, s⟩ := (Play.inGame shaped.2.2.2).1 a ea r hr d' D
    exact ⟨s.1, s.2.1⟩
  have eT : ρ.T = r.signers.val := congrArg (·.1) sizes
  have eN : ρ.N = r.n.val := congrArg (·.2.1) sizes
  have sg := z.signers
  have tn' : r.t.val = r.n.val := congrArg (·.val) tn
  have e : ρ.T = ρ.N := by omega
  have pos : 0 < ρ.N := by omega
  have S : Play.Same ρ r d' := ⟨f.1, f.2, (rows_plain row).2.2.2, eT.symm, d1, d2, m0, b⟩
  have wd : variances r = ((5184, 100), 2175625, 10 ^ 6) := by
    have t := tabled.1
    rw [ea, spec_ok] at t
    obtain ⟨y, -, ey⟩ := List.mem_map.1 (t ▸ List.mem_map_of_mem (f := printed) hr)
    exact if_pos (congrArg (·.2.1) ey).symm
  refine ⟨wd, ρ, hρ, by omega, eN, fun Dl pass U hU i _ => ?_, ?_⟩
  · obtain rfl : U = .univ := Finset.eq_univ_of_card _ (by rw [hU, e, Fintype.card_fin])
    rw [rest_eq e]
    exact passes_of hρ e row D S _ (pass _)
  intro _ π seed g K hw lv y hy ok
  have de := (deals π seed hw).1 r
  have able : Dealable r π := by_contra fun n => by rw [de.1 (.inr n)] at ok; simp at ok
  have run := de.2 row able
  rw [show deal r π.hash_bytes.val (bytes seed.val) = some y from hy] at run
  obtain ⟨p, M, held, em⟩ := run
  obtain ⟨ln, lr, shape⟩ := deal_shape (.inl row) hy
  have pk : p.pk.length < 2 ^ 30 := by rw [held.key.2.1.pk, f.1]; decide
  have spec := (assembles r π p none M).2 d' _ hw row ed ⟨fun _ => held.key.2.1, pk⟩
  rw [← em, ok, spec_ok] at spec
  obtain ⟨A', L', -, -, -, -, ready, -, -⟩ : ∃ A L, HEq A (y.matrix r.format) ∧ _ ∧ _ ∧ Made g A L ∧ Ready g A K.val ∧ _ := by
    have := dealtKeys r π seed hw row y hy
    rw [ok, spec_ok] at this
    exact this g K rfl
  cases ev : assembled r d' π p (y.matrix r.format) none M.val with
  | error _ => rw [show assembled r d' π p _ (Option.map _ none) M.val = _ from ev] at spec; exact spec.elim
  | ok κ =>
  rw [show assembled r d' π p _ (Option.map _ none) M.val = _ from ev] at spec
  obtain ⟨⟨t, s, L, eg, made⟩, keys⟩ := spec
  obtain rfl : g = group r π p none d' t s none := congrArg (·.1) eg
  obtain rfl : L = Argument.level192 := by
    have h := made.proof.1
    simp only [Argument.levels, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | rfl
    · exact h
    · exact absurd (made.proof.2.lambda.symm.trans lv.lambda) (by decide)
  rw [assembled] at ev
  split_ifs at ev
  have verdicts := checked_each ev
  have lM : M.val.length = ρ.N := by simpa [ln, eN] using congrArg List.length held.members
  have lκ : κ.length = ρ.N := verdicts.length_eq ▸ lM
  have lK : K.val.length = ρ.N := by rw [keys.length_eq, List.length_zip, lM, lκ, min_self]
  have lp : y.pieces.length = ρ.N := ln.trans eN.symm
  have eleven (i : Party ρ) : y.pieces[i.val]!.length = 11 := by
    rw [getElem!_pos y.pieces i.val (i.isLt.trans_eq lp.symm), (shape _ (List.getElem_mem _)).1, polys, f.1]; rfl
  have member (i : Party ρ) : let m := M.val[i.val]'(i.isLt.trans_eq lM.symm)
      (m.id.val, m.share.val.map ip, m.rest.val.map ip, m.scale.val, strs m.pairs.val) =
        (i.val, y.pieces[i.val]!, y.pieces[i.val]!, 1, (range r.n.val).map (y.pair i)) := by
    have := congrArg (·[i.val]?) held.members
    simp only [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem (i.isLt.trans_eq lM.symm), List.getElem?_eq_getElem (i.isLt.trans_eq lp.symm),
      Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos y.pieces i.val (i.isLt.trans_eq lp.symm)]; exact this
  have verdict (i : Party ρ) : ∃ c, Listed.check (Listed.rowOf d') y.pieces[i.val]! 1 = .ok (κ[i.val]'(i.isLt.trans_eq lκ.symm), c) := by
    obtain ⟨c, h⟩ := (List.forall₂_iff_get.1 verdicts).2 i (i.isLt.trans_eq lM.symm) (i.isLt.trans_eq lκ.symm)
    rw [Listed.designed, Listed.verdict] at h
    split_ifs at h
    have mem := member i
    simp only [Prod.mk.injEq] at mem
    exact ⟨c, by rw [← mem.2.2.1, ← mem.2.2.2.1]; exact h⟩
  have long (i j : ℕ) : (y.pair i j).length = 32 ∧ y.pair (min i j) (max i j) = y.pair i j := by
    simp only [deal, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
    obtain ⟨x, -, rfl⟩ := hy
    dsimp only
    refine ⟨by split <;> simp [Mldsa.read], ?_⟩
    rcases lt_trichotomy i j with h | rfl | h <;> simp [*, ne_of_lt, ne_of_gt, le_of_lt, min_eq_left, max_eq_right, min_eq_right, max_eq_left]
  obtain ⟨fmt, rt, rn, rs, rw', r1, r2, rb, rl, rc, rbits, rp, rnum, r0, rbar⟩ := r
  obtain rfl : fmt = .MlDsa65 := f.1
  let k := summed (fix 32 y.rho) (y.matrix .MlDsa65) y.pieces
  have er : List.ofFn (fix 32 y.rho) = y.rho := ofFn_fix _ _ lr
  have et : Common.image k.a.2 (gameDeal e pos y.pieces).secret = Fips204.toVec k.t := by rw [summed_s e pos _ _ lp]; exact k.image_eq
  have ek : k.t = image (y.matrix .MlDsa65) (total 0 none y.pieces) := summed_t ..
  have epk : text p.pk = k.pk := by
    rw [Fips204.Derived.Key.pk, Fips204.Derived.Key.t1, ek, show List.ofFn k.rho = y.rho from er]; exact held.t.1
  refine ⟨⟨rfl, rfl, _, .rfl, made⟩, gameDeal e pos y.pieces, fun i j => fix 32 (y.pair i j), k.a, fun U => ?_, rfl, fun U i hi => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (without_bijective e pos).2 U
    obtain ⟨c, h⟩ := verdict i
    beta_reduce
    rw [gameDeal_piece, polys_pairOf (eleven i), h]
    rfl
  · rw [eq_without e hi, gameDeal_piece, polys_pairOf (eleven i)]
  intro steer heavy L C n Qr Z X hH hs hp Y i
  have hi := i.isLt.trans_eq lK.symm
  refine ⟨K.val[i.val], List.getElem?_eq_getElem hi, ?_⟩
  obtain ⟨k1, k2, -, k4, k5, keeps⟩ := (List.forall₂_iff_get.1 keys).2 i hi (by rw [List.length_zip, lM, lκ, min_self]; exact i.isLt)
  simp only [List.get_eq_getElem, List.getElem_zip] at k1 k2 k4 k5 keeps
  have mem := member i
  simp only [Prod.mk.injEq] at k1 mem
  obtain ⟨c, ch⟩ := verdict i
  have pk' : text p.pk =
      (Common.KeyOnly.Public.pk (k.a, Common.image k.a.2 (gameDeal e pos y.pieces).secret)).encode := by
    rw [et, Common.KeyOnly.Public.pk, ← k.toPK_eq, Fips204.encode_toPK k.pk_trip.1]; exact epk
  have rest : (rules ρ d').rest ((gameDeal e pos y.pieces).heldBy i) .univ i = pairOf y.pieces[i.val]! := by
    rw [Glaze.Game.Dealer.rest, held_twice, held_share e, gameDeal_piece]; exact sub_zero _
  have sh : (rules ρ d').shape (pairOf y.pieces[i.val]!) = fun t => (κ[i.val]'(i.isLt.trans_eq lκ.symm))[t.val]! := by
    simp only [rules, polys_pairOf (eleven i), ch]
  have adj : κ[i.val]'(i.isLt.trans_eq lκ.symm) = .ofFn (Glaze.Game.selfAdjoint fun t => (κ[i.val]'(i.isLt.trans_eq lκ.symm))[t.val]!) := check_half ch
  obtain ⟨ρ₁, h₁, A₁, e₁, -, h⟩ := Play.sameAsOwn _ _ K.val[i.val] Z a made ea hr rfl
    ((ready.keys _ (List.getElem_mem hi)).2.2.1 _ rfl)
  obtain rfl : ρ₁ = ρ := by
    have apart : (rows.map fun ρ => (ρ.T, ρ.N)).Nodup := by simp [rows]
    have num := (h ⟨fun _ _ _ => 0, fun _ => 0, fun _ => True, fun _ => True⟩ steer
      (fun _ _ _ _ => PMF.pure (fun _ => ⟨fun _ _ => 0, 0, 0, 0⟩, 0)) (Play.shapeOf Start.reciprocal Start.root ρ) L ∅ n Qr X (_, {}, { key := ⟨0, 0⟩, pair := 0 })
      ⟨0, (by simp [rows] : ∀ ρ ∈ rows, 0 < ρ.N) _ h₁⟩ ∅ (fun _ => 0) hH hs pk').1
    exact List.inj_on_of_nodup_map apart h₁ hρ (Prod.ext ((congrArg Setting.signers num).symm.trans eT.symm)
      ((congrArg Setting.n num).symm.trans eN.symm))
  have flat : Flat (Nonce.restOf K.val[i.val].tested).x (pairOf y.pieces[i.val]!) := by
    simp only [Nonce.restOf, keeps.copied.1, restOf, mem.2.2.1]; exact flat_pairOf _
  refine ⟨hs, hp, pk', fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · show _ = (Fips204.ofVec (Common.low (Common.image k.a.2 _))).toList
    rw [et, k.low_eq, Fips204.Derived.ofVec_toVec, Fips204.Derived.Key.t0, ek]; exact held.t.2
  · refine (h _ steer heavy _ L C n Qr X (Glaze.Game.dealt (Γ := Y.G) _ _ _ i) i .univ (fun _ => 0) hH hs pk').2.2.2.2.2.2.2.2.2.1 ?_
    refine Prod.ext ((congrArg (·.val) k1.1).trans mem.1) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))))
    · show K.val[i.val].share.val.map ip = Play.polys (((gameDeal e pos y.pieces).heldBy i).share .univ i)
      rw [held_share e, gameDeal_piece, polys_pairOf (eleven i), k1.2.1, mem.2.1]
    · show K.val[i.val].scale.val = (ρ₁.D : ℤ)
      rw [k1.2.2.1, mem.2.2.2.1, one_scale e]; rfl
    · show ip K.val[i.val].tested.kappa = .ofFn (Glaze.Game.selfAdjoint ((rules ρ₁ d').shape ((rules ρ₁ d').rest ((gameDeal e pos y.pieces).heldBy i) .univ i)))
      rw [k5, rest, sh]; exact adj
    · show strs K.val[i.val].pairs.val = List.ofFn fun j : Party ρ₁ => Play.str (fix 32 (y.pair (min i j : Party ρ₁) (max i j : Party ρ₁)))
      rw [k1.2.2.2, mem.2.2.2.2]
      refine List.ext_getElem (by simp [eN]) fun j _ _ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Play.str, Fin.coe_min, Fin.coe_max, (long _ _).2,
        ofFn_fix _ _ (long _ _).1]
    · show nats K.val[i.val].set.val = ((List.finRange ρ₁.N).filter (· ∈ Finset.univ)).map (·.val)
      rw [k2, List.filter_eq_self.2 (by simp)]
      refine List.ext_getElem (by simp [ids, lM]) fun j h1 h2 => ?_
      simpa [ids] using congrArg (·.1) (member ⟨j, by simpa using h2⟩)
    · show Option.map _ K.val[i.val].list = none
      rw [k4]; rfl
    · exact (ready.keys _ (List.getElem_mem hi)).2.2.2.2
  · show let x := (rules ρ₁ d').rest ((gameDeal e pos y.pieces).heldBy i) .univ i
      Flat _ x ∧ Play.shapeOf Start.reciprocal Start.root ρ₁ x ((rules ρ₁ d').shape x) = _
    dsimp only
    rw [rest, sh]
    refine ⟨flat, ((Play.inGame shaped.2.2.2).2 ρ₁ hρ _ d' (restOf _) _ _ D S ?_ ?_).2 _ _ _ _ (k5.trans adj) keeps⟩
    · simp only [restOf, mem.2.2.1]; exact flat_pairOf _
    · simp only [restOf, mem.2.2.2.1, one_scale e]; rfl

end Refine.Glaze.Dealer
