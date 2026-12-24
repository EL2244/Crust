import Refine.Mqom.Proof.SharingDeal
import Refine.Mqom.Proof.Tagged
import Refine.Mqom.Proof.Finish
import Refine.Mqom.Proof.Verify
import Refine.Mqom.Proof.Wire
import Selection.Proof.Threshold.Combine
/-! coordinator.rs -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold Faest.Thr.Shamir Rounds
open Selection.Thr hiding det_bind det_others
open Selection.Eval mqom_threshold.sharing mqom_threshold.coordinator
variable {P : Params} {seeded : Bool} [DecidableEq (PK P)] {n t : Nat} {corrupt : List (Fin n)}

theorem valid (h : n ≤ 32) : (protocol P seeded n t corrupt).Valid where
  pos := (by decide : 0 < 128)
  field a b e := by
    by_contra hn
    exact GF.mul_ne_zero (n := 128) (fun h => hn (.inl h)) (fun h => hn (.inr h)) e
  distinct i j e := Fin.ext ((pointOf_inj (by have : i.val < n := i.isLt; omega) (by have : j.val < n := j.isLt; omega)).1 e)
  nonzero i e := by
    have := congrArg (·.val.toNat) e
    have : i.val < n := i.isLt
    simp at *
    omega
  mu_det _ := det_bind (det_hash _ _) fun _ => trivial
  digest_det := det_bound

theorem sumL_perm {ι : Type} {l l' : List ι} (h : l.Perm l') (f : ι → K) : sumL l f = sumL l' f :=
  h.foldr_eq' (fun _ _ _ _ _ => by grind) _

theorem sumL_append {ι : Type} (l l' : List ι) (f : ι → K) : sumL (l ++ l') f = sumL l f + sumL l' f := by
  induction l with
  | nil => exact (GF.zero_add _).symm
  | cons a l ih => rw [List.cons_append, sumL_cons, sumL_cons, ih, GF.add_assoc]

theorem sumL_rest {ι : Type} [DecidableEq ι] {S l : List ι} (hp : (S.filter (· ∈ l)).Perm l) (u : Nat) (f : ι → K)
    (hz : ∀ i ∈ S.take u, f i = 0) (a : ι) :
    (sumL (List.range (S.length - u)) fun k => if S.getD (u + k) a ∈ l then f (S.getD (u + k) a) else 0) = sumL l f := by
  rw [← sumL_perm hp, sumL_filter]
  conv => rhs; rw [← List.take_append_drop u S, sumL_append]
  rw [sumL_zero (l := S.take u) fun i hi => by simp [hz i hi], GF.zero_add,
    show S.drop u = (List.range (S.length - u)).map fun k => S.getD (u + k) a from
      List.ext_getElem (by simp) fun k h _ => by simp [show u + k < S.length by simp at h; omega]]
  simp only [sumL, List.foldr_map, decide_eq_true_eq]

theorem SharesOf.sum {shares l} {y : Fin n → List K} (h : SharesOf shares l y) (F : Nat × List K → K) :
    (sumL shares.val fun x => F (x.party.val, x.values.val)) = sumL l fun i => F (i.val, y i) := by
  simpa only [sumL, List.foldr_map] using congrArg (sumL · F) h

theorem SharesOf.parties {shares l} {y : Fin n → List K} (h : SharesOf shares l y) : parties shares = l.map (·.val) := by
  simpa [Mqom.parties, Function.comp_def] using congrArg (List.map (·.1)) h

theorem SharesOf.lengths {shares l len} {y : Fin n → List K} (h : SharesOf shares l y) (hy : ∀ i, (y i).length = len) :
    ∀ x ∈ shares.val, x.values.val.length = len := fun x hx => by
  obtain ⟨i, -, e⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem (f := fun x : Share => (x.party.val, x.values.val)) hx)
  rw [← hy i, (Prod.mk.inj e).2]

/-- `recover` on dealt corrections, where entry `e` of the closure's value is the linear map `φ e`. -/
theorem recover_dealt {id s m T inst L len} {f : T} {sid : Protocol.Sid (protocol P seeded n t corrupt)} (h : SidOf id s sid)
    {rows : List Nat} {x : Vector K m} {pad} {c : Slice K} (hc : Dealt sid rows x pad c.val)
    (hf : Computes inst f L rows.length len) {φ : Nat → Vector K m → K}
    (hφ : ∀ e < len, Linear (G := protocol P seeded n t corrupt) (φ e) ∧ ∀ v, (L (pick rows v)).getD e 0 = φ e v)
    {shares} {l : List (Fin n)} {y} (hy : SharesOf shares l y) (hy' : ∀ i, (y i).length = len) (hl : l.Nodup) (ht : t ≤ l.length)
    (hs : ∀ i ∈ l, i ∈ sid.signers) (weighted : Bool) :
    Sharing.recover inst s c f shares weighted ⦃ r => ∃ v, r = .Ok v ∧ v.val.length = len ∧ ∀ e < len, v.val.getD e 0 = φ e x +
      sumL l fun i => (if weighted then 1 else (protocol P seeded n t corrupt).weight l i) * (y i).getD e 0 +
        (protocol P seeded n t corrupt).weight l i * φ e (pad i) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.facts
  obtain ⟨r, hz, hc⟩ := hc
  obtain ⟨S, hS⟩ : ∃ S : List (Fin n), sid.signers = S := ⟨_, rfl⟩
  rw [hS] at h1 h2 h3 hz hc hs
  have hp : (S.filter (· ∈ l)).Perm l := (List.perm_ext_iff_of_nodup (h2.filter _) hl).2 (by simpa using fun a => hs a)
  have hm (j : Fin n) : j.val ∈ parties shares ↔ j ∈ l := by simp [hy.parties, Fin.val_inj]
  have hq : present s shares = (S.filter (· ∈ l)).map (·.val) := by
    simp [present, h1, List.filter_map, Function.comp_def, hm]
  have hw (i : Fin n) : coeff (present s shares) i.val = (protocol P seeded n t corrupt).weight l i := by
    have : (S.filter (· ∈ l)).Perm ((List.finRange n).filter (· ∈ l)) :=
      hp.trans ((List.perm_ext_iff_of_nodup hl ((List.nodup_finRange _).filter _)).2 (by simp))
    rw [hq, coeff, List.map_map, prodL_perm (this.map _)]
    refine (weight_points _ i (by omega) fun j _ => by omega).trans ?_
    simp [Protocol.weight, pointOf]
  have ll : shares.val.length = l.length := by simpa using congrArg List.length hy
  have lp (v : Vector K m) : (pick rows v).length = rows.length := by simp [pick]
  refine spec_mono (recover_spec hf s c shares weighted (by omega) (by simp [h1]; omega) ?_) fun o ho => ?_
  · rw [hc, length_flatMap' (k := rows.length) _ _ fun _ _ => lp _, h1, h4, Nat.mul_comm]
    simp; omega
  obtain ⟨v, rfl⟩ := ho.1 (by rw [hq, List.length_map, hp.length_eq]; omega) (by rw [hq, List.length_map, hp.length_eq, ll])
    (hy.lengths hy')
  refine ⟨v, rfl, (ho.2.1 v rfl).1, fun e he => ?_⟩
  obtain ⟨lin, hL⟩ := hφ e he
  have z : (L (.replicate rows.length 0)).getD e 0 = 0 := by
    have : pick rows (zeros : Vector K m) = .replicate rows.length 0 := by
      rw [← List.map_const']
      exact List.map_congr_left fun c _ => by by_cases h : c < m <;> simp [zeros, Vector.getD, h]
    rw [← this, hL, lin.zero]
  let g (i : Fin n) : K := (protocol P seeded n t corrupt).weight l i *
    φ e (plus ((protocol P seeded n t corrupt).shareOf x r i) (pad i))
  rw [(ho.2.1 v rfl).2 e he, z, GF.zero_add,
    hy.sum fun a => (if weighted then 1 else coeff (present s shares) a.1) * a.2.getD e 0,
    sumL_congr (l := List.range _) (g := fun k => if S.getD (t - 1 + k) S[t - 1] ∈ l then g (S.getD (t - 1 + k) S[t - 1]) else 0),
    h1, h4, List.length_map, show S.length + 1 - t = S.length - (t - 1) by omega,
    sumL_rest hp _ g fun i hi => by simp only [g]; rw [← hL, show pick rows _ = _ from hz i hi, List.map_const', z, GF.mul_zero]]
  · have := lin.interpolate l ((protocol P seeded n t corrupt).shareOf x r)
    rw [interpolate_shareOf (valid h6) h5 hl ht] at this
    rw [this, ← sumL_add, ← sumL_add]
    refine sumL_congr fun i _ => ?_
    simp only [g, hw]
    rw [lin.plus, GF.mul_add, ← GF.add_assoc, ← GF.add_assoc]
    exact congrArg (· + _) (GF.add_comm ..)
  · intro k hk
    have hk : t - 1 + k < S.length := by simp [h1, h4] at hk; omega
    have := flatMap_slice (fun i => pick rows (plus ((protocol P seeded n t corrupt).shareOf x r i) (pad i))) (S.drop (t - 1))
      (fun _ _ => lp _) (e := k) (by simp; omega)
    simp only [h1, h4, g, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (show t - 1 + k < (S.map (·.val)).length by simpa),
      List.getElem_map, hm, hw, chunk, hc, Nat.mul_comm k, this, List.getElem_drop, hL]

theorem evaluate_computes {k msg d Y} (h : DigestsOf P k msg d Y) (m : Nat) : Computes
    Presignature.tickets.closure.Insts.CoreOpsFunctionFnTupleSharedSliceGf128VecGf128 d (evalList · Y[0] Y[1]) (4 + 3 * m) (4 + m) := by
  intro s hs
  show sign.Digests.evaluate d s ⦃ _ ⦄
  unfold sign.Digests.evaluate
  step with halves_spec h as ⟨a, ha⟩
  refine spec_mono (Rounds.evaluate_spec s a (u := Y[0]) (v := Y[1]) ?_ (by omega)) fun r hr => ⟨hr, by simp [hr, evalList, hs]⟩
  rw [ha]; exact List.ext_getElem (by simp) fun | 0, _, _ => rfl | 1, _, _ => rfl | _ + 2, h, _ => by simp at h

theorem split_spec (v : alloc.vec.Vec K) (h : 4 ≤ v.val.length) (o) (ho : o.val = []) :
    Presignature.tickets_loop ⟨4#usize, v.len⟩ v o ⦃ r =>
      r.val.map (fun x => (x.a.val, x.mac)) = (v.val.drop 4).map (v.val.take 4, ·) ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec sign.Ticket) => 4 ≤ k ∧ r.val.length = k - 4 ∧
    r.val.map (fun x => (x.a.val, x.mac)) = ((v.val.take k).drop 4).map (v.val.take 4, ·)) _ _ _ _ (by simpa) (by simp [ho]) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [Presignature.tickets_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, by omega, by simp [*]; omega, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, List.drop_append_of_le_length (by simp; omega), List.map_append, ← h3]
    simp [*, Array.make, List.take_succ_eq_append_getElem (l := v.val)  (i := 3) (by omega), -List.take_append_getElem,
      List.take_succ_eq_append_getElem (l := v.val) (i := 2) (by omega), List.take_succ_eq_append_getElem (l := v.val) (i := 1) (by omega),
      List.take_succ_eq_append_getElem (l := v.val) (i := 0) (by omega)]
  · rintro it it' r e ⟨-, -, h⟩
    simpa [Presignature.tickets_loop.body, e] using h

theorem tickets' : Tickets := by
  intro P seeded _ n t corrupt D G k s sid tk c Q msg Y M shares l h hs hd hQ hY hM hl hy
  obtain ⟨d, e, Y', hY'⟩ := spec_imp_exists (digests_spec h msg)
  obtain rfl : Y' = Y := by rw [← hY'.gives D, ← (gives_iff (det_others (det_bound _ _))).1 hY, ev_others]
  obtain ⟨q1, q2⟩ := quorum_iff.1 hQ
  let places := (List.finRange 4).map (Fin.castAdd n) ++ sid.signers.map (Fin.natAdd 4)
  have at' (w : G.Word) (e) (he : e < 4 + sid.signers.length) :
      (wordOf sid.signers w).getD e 0 = w[places.getD e (Fin.castAdd n 0)] := by
    have : e < places.length := by simpa [places] using he
    rw [wordOf_eq, List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map]
    simp only [List.getD_eq_getElem _ _ this]
    rfl
  obtain ⟨_, e', v, rfl, lv, hv⟩ := spec_imp_exists (recover_dealt hs (c := s.shared_ticket.deref) (by rwa [deref_val])
    (by rw [ticketRows, List.length_append, length_flatMap' (k := 3) _ _ fun _ _ => rfl, List.length_range]
        exact evaluate_computes hY' _)
    (φ := fun e v => (G.eval v Y')[places.getD e (Fin.castAdd n 0)])
    (fun e he => ⟨linear_eval _ _, fun v => by rw [pick_ticketRows, evalList_ticket, at' _ e he]; rfl⟩)
    hy (fun _ => length_wordOf ..) (hl.nodup_iff.2 (members_nodup Q)) (hl.length_eq ▸ q1) (fun i hi => q2 i (hl.subset hi)) true)
  have hv : v.val = wordOf sid.signers (G.eval tk Y') := List.ext_getElem (by rw [lv, length_wordOf]) fun e h1 h2 => by
    have he := lv ▸ h1
    have hw : G.weight l = G.weight (G.members Q) := by funext i; simp only [Protocol.weight, hl.mem_iff]
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, hv e he, at' _ e he, sumL_perm hl, hw]
    simp only [at' _ e he]
    obtain ⟨j, hj⟩ : ∃ j, places.getD e (Fin.castAdd n 0) = j := ⟨_, rfl⟩
    simp only [hj]
    rw [sumL_congr (g := fun i => sumL (G.members Q) fun o => if o ≠ i then (M i o)[j] else 0), sumL_sym, GF.add_zero]
    · intro i o; rw [hM i o]; exact if_congr ne_comm rfl rfl
    · simp
    · intro i _
      have := foldr_get ((G.members Q).filter (· ≠ i)) (M i) ((G.eval (c i).s Y').map (G.weight (G.members Q) i * ·)) j
      rw [map_get, sumL_filter] at this
      rw [ite_eq_left trivial, GF.one_mul, show (G.answer ..)[j] = _ from this, GF.add_assoc, GF.add_self, GF.add_zero]
      simp
  suffices Presignature.tickets s k msg shares ⦃ o => ∃ out, o = .Ok out ∧ out.val.map (fun x => (x.a.val, x.mac)) =
      sid.signers.map fun j : Fin n => (pick (List.range 4) (G.eval tk Y'), (G.eval tk Y').getD (4 + j.val) 0) ⦄ by
    obtain ⟨_, e, out, rfl, h⟩ := spec_imp_exists this
    exact ⟨out, e, h⟩
  unfold Presignature.tickets
  simp only [e, e', bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  step with a_spec as ⟨a, ha⟩
  subst ha
  step
  step with split_spec as ⟨out, ho⟩
  · simp [alloc.vec.Vec.with_capacity]
  refine ⟨_, rfl, ?_⟩
  rw [ho, hv, wordOf, List.drop_left' (length_tab ..), List.take_left' (length_tab ..), List.map_map]
  rfl

theorem select_computes {k : mqom.keys.PublicKey} (h : Set P k.params) {id c} {ch : (scheme P).Ch} (hc : ChallengeOf id (some c) (some ch)) :
    ∃ L, Computes Presignature.assemble.closure.Insts.CoreOpsFunctionFnTupleSharedSliceGf128VecGf128 (k, c) L P.entries (P.tau * P.ell) ∧
      ∀ v, L (pick (tableRows P) v) = (scheme P).phi (some ch) v := by
  refine ⟨fun l => tab (P.tau * P.ell) fun t => l[t]! + if (ch.2.toList.map (·.toNat))[t / P.ell]!.testBit
    (P.ell - 1 - t % P.ell) then 0 else l[P.tau * P.ell]!, fun s hs => ?_, fun v => (TableOf.phi (x := v) ?_ ch).symm⟩
  · let x : Vector K P.entries := ⟨(s.val.drop (P.entries - 1) ++ s.val.take (P.entries - 1)).toArray, by
      simp [hs, Params.entries]⟩
    have hx : TableOf s.val x := (TableOf.eq (x := x) rfl).trans ?_ |>.symm
    · simp only [Presignature.assemble.closure.Insts.CoreOpsFunctionFnTupleSharedSliceGf128VecGf128.call,
        mqom.keys.PublicKey.set, mqom.challenge.Challenge.leaves, bind_tc_ok]
      exact spec_mono (select_spec h (hidden := c.hidden.deref) (by rw [deref_val, hc.2.2]) hx) fun r hr =>
        ⟨hr.trans (hx.phi ch), by rw [hr, length_phi]⟩
    · have : (s.val.drop (P.entries - 1)).length = 1 := by simp [hs, Params.entries]
      simp only [x, Vector.toList_mk, List.drop_left' this, List.take_left' this, List.take_append_drop]
  · simp only [TableOf, toList_eq_tab v 0, tab, pick, tableRows, List.rotateLeft, List.length_map]
    split <;> simp only [List.map_append, List.map_take, List.map_drop]

theorem length_tableRows : (tableRows P).length = P.entries := by
  simp only [tableRows, List.rotateLeft]; split <;> simp; omega

theorem seed_publicKey (f : Fns P) (w seed) : (ev f (publicKey w seed)).seed = seed := by
  simp only [publicKey, ev_bind, ev_pure]

theorem linear_phi (ch : (scheme P).Ch) {e} (he : e < P.tau * P.ell) :
    Linear (G := protocol P seeded n t corrupt) fun v => ((scheme P).phi (some ch) v).getD e 0 := by
  have he : e < (rows ch.2).length := by simpa [rows] using he
  have (v : Vector K P.entries) : ((scheme P).phi (some ch) v).getD e 0 = ip (rows ch.2)[e] v := by
    show ((rows ch.2).map (ip · v)).getD e 0 = _
    simp [he]
  simp only [this]
  exact linear_ip (G := protocol P seeded n t corrupt) _

attribute [local irreducible] sampleChallenge recompute deriveChallenge preFrom in
theorem combines' : Combines := by
  intro P seeded _ n t corrupt D G k s sid w seed salt roots p pad msg μ R ch ticket shares l h hs hk hp hu hd ha hμ hc hl ht hl' hy
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := hs.facts
  have hz := h.sizes
  have := usize_big
  rw [gives_iff (det_others (det_publicKey _ _)), ev_others] at hk
  rw [gives_iff (det_others (det_preFrom _ _ _ _)), ev_others] at hp
  rw [gives_iff (det_challenge _ _ _), ev_challenge] at hc
  obtain rfl : toBits (xof 3 (bits msg.val) 256) = μ := by
    have det : Deterministic (digest P (bits msg.val)) := det_bind (det_others (det_hash _ _)) fun _ => trivial
    rw [← (gives_iff det).1 hμ, digest, ev_bind, ev_others]
    exact (congrArg toBits (ev_hash (P := P) (D := D) .hash3 _)).symm
  obtain ⟨d, e1, Y, hY⟩ := spec_imp_exists (digests_spec h msg)
  obtain ⟨id, e2, hid⟩ := spec_imp_exists (signature_id_spec (D := D) hu.prefix ha d.mu)
  obtain ⟨c, e3, hch⟩ := spec_imp_exists (find_spec (D := D) h id)
  rw [← toBits_dig, hY.mu] at hid
  rw [← hid] at hc
  replace hc := (Prod.mk.inj hc).2
  rw [hc] at hch
  refine spec_imp_exists (P := fun o => (value o).map (bits ·.val) =
    (ev (standard P D) ((scheme P).fin p _)).map Signature.bits) ?_ |>.elim fun o ⟨e, h⟩ =>
    ⟨o, _, e, (gives_iff (det_fin _ _)).2 rfl, h⟩
  have ok' := correct_preFrom (standard P D) (pk := pkOf P k) (w := w)
    ((yields_iff (det_publicKey _ _)).2 (by rw [← hk, seed_publicKey])) salt roots (toBits (xof 3 (bits msg.val) 256))
  rw [show ev (othersOf (standard P D)) (preFrom (pkOf P k) w salt roots) = p from hp] at ok'
  dsimp only at ok'
  rw [ev_challenge, ← hid, hc] at ok'
  rw [ev_fin, ← hid, hc] at ok' ⊢
  simp only [Presignature.combine, sign.Digests.challenge, mqom.presignature.Public.states, mqom.keys.PublicKey.set, e1, e2, e3,
    bind_tc_ok]
  obtain _ | ch := ch <;> obtain _ | c := c <;> try exact hch.elim
  · simp [core.result.Result.Insts.CoreOpsTry.branch, value, encode_none hc,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨L, hL, hL'⟩ := select_computes h hch
  obtain ⟨_, e', v, rfl, lv, hv⟩ := spec_imp_exists (recover_dealt hs (c := s.shared_table.deref) (by rwa [deref_val])
    (length_tableRows (P := P) ▸ hL) (φ := fun e v => ((scheme P).phi (some ch) v).getD e 0) (fun e he => ⟨linear_phi ch he, fun v => by rw [hL']⟩)
    hy (fun _ => length_phi ..) hl ht hl' false)
  have hv : v.val = (scheme P).phi (some ch) p.2.2 := List.ext_getElem (by rw [lv, length_phi]) fun e h1 h2 => by
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, hv e (lv ▸ h1), sumL_zero fun _ _ => by rw [ite_eq_right Bool.false_ne_true, GF.add_self],
      GF.add_zero]
  obtain ⟨b, e4, σ, hσ, hb⟩ := spec_imp_exists (encode_preFrom hp (y := v.deref) hu ha hc hch (by rw [deref_val, hv]))
  obtain ⟨u, e5, hu'⟩ := spec_imp_exists (verify_spec (D := D) h msg b.deref)
  rw [deref_val, hv] at hσ
  rw [show ev (othersOf (standard P D)) _ = some σ from hσ] at ok' ⊢
  rw [deref_val, hb, parse_bits, show ev _ _ = true by simpa using ok'] at hu'
  have lt : s.shared_table.val.length = (sid.signers.length + 1 - t) * P.entries := by
    obtain ⟨r, -, e⟩ := hd
    rw [e, length_flatMap' (k := P.entries) _ _ fun _ _ => by simp [pick, length_tableRows], Nat.mul_comm]
    simp; omega
  have := ones_le s.sharing.holders
  have lo : (ones s.sharing.holders).length = sid.signers.length := by simp [h1]
  have : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Presignature.assemble,
    mqom.keys.PublicKey.set, e', e4, e5, hu', coordinator.ensure_valid, ensure]
  step as ⟨i1, g1, g2⟩
  step with table_rows_spec h as ⟨i2, g3⟩
  have : i1.val * i2.val ≤ 33 * 188 := Nat.mul_le_mul g2 (by omega)
  step as ⟨i3, g4⟩
  rw [ite_eq_right (by simp [UScalar.eq_equiv, lt, g4, g1, g3, lo, h4, Params.entries, Nat.add_comm])]
  simp [value, hb]

end Refine.Mqom
