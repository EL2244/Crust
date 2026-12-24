import Refine.MoulinMajority.Proof.Reshare.Steps
import Refine.MoulinMajority.Proof.Wire.Back
open Common MoulinMajority MoulinMajority.ResharingField
/-! # Rounds 6 and 7: the combinations, the tests and the new share -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Moulin.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {s : reshare.Reshare} {H : Here G}

instance : Algebra (ZMod (modulus false)) KP := inferInstanceAs (Algebra Moulin.Fp KP)
instance : Algebra (ZMod (modulus true)) ResharingField.Kq := inferInstanceAs (Algebra Fq ResharingField.Kq)
def lawsP : ElemLaws (m := modulus false) fpLaws (extension.Ext.Insts.Moulin_coreFieldElement 16#usize field.Fp.Insts.Moulin_coreFieldScalar) KP 16 := bigLaws
def lawsQ : ElemLaws (m := modulus true) fqLaws (extension.Ext.Insts.Moulin_coreFieldElement 32#usize field.Fq.Insts.Moulin_coreFieldScalar) ResharingField.Kq 32 := bigqLaws
theorem wide_eq (z : Vals) : ResharingField.wide z = (elem (h := false) lawsP z, elem (h := true) lawsQ z) := rfl
theorem fitSum_eq (a b : ℕ) (r : KP × ResharingField.Kq) (x : Vals) :
    ResharingField.fitSum (a, b) r x = ResharingField.narrow (combo (h := false) lawsP r.1 a x, combo (h := true) lawsQ r.2 b x) := rfl
theorem wide_narrow (u : KP × ResharingField.Kq) : ResharingField.wide (ResharingField.narrow u) = u := by
  refine Prod.ext (valsP.symm_apply_eq.2 (funext fun c => ?_)) (valsq.symm_apply_eq.2 (funext fun c => ?_)) <;> simp [ResharingField.narrow, nth]
theorem wide_sub (a b : Vals) : ResharingField.wide (a - b) = ResharingField.wide a - ResharingField.wide b :=
  Prod.ext (map_sub valsP.symm (fun c : Fin 16 => (a c).1) fun c : Fin 16 => (b c).1)
    (map_sub valsq.symm (fun c : Fin 32 => (a c).2) fun c : Fin 32 => (b c).2)
theorem narrow_cut (u : KP × ResharingField.Kq) : ResharingField.narrow u = cut (16, 32) (ResharingField.narrow u) := by
  funext k; simp only [ResharingField.narrow, cut, nth]; congr 1 <;> split_ifs <;> rfl
theorem narrow_p {v : List field.Fp} {u : KP × ResharingField.Kq} (g : Goods fpLaws v) (e : v.map fpLaws.val = List.ofFn (lawsP.coords u.1)) :
    HoldsIn fpLaws false v 16 (ResharingField.narrow u) :=
  (holdsIn_iff (h := false)).2 ⟨g, e.trans (List.ext_getElem (by simp) fun i h1 _ => by
    have : i < 16 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact (show nth (valsP u.1) i = valsP u.1 ⟨i, this⟩ from dif_pos this).symm)⟩
theorem narrow_q {v : List field.Fq} {u : KP × ResharingField.Kq} (g : Goods fqLaws v) (e : v.map fqLaws.val = List.ofFn (lawsQ.coords u.2)) :
    HoldsIn fqLaws true v 32 (ResharingField.narrow u) :=
  (holdsIn_iff (h := true)).2 ⟨g, e.trans (List.ext_getElem (by simp) fun i h1 _ => by
    have : i < 32 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact (show nth (valsq u.2) i = valsq u.2 ⟨i, this⟩ from dif_pos this).symm)⟩
theorem combined_spec [moulin_majority.Ext] {c x : Vals} (hc : HoldsBoth s.coins (16, 32) c) (hx : HoldsBoth s.held (2960, 1312) x) :
    reshare.Reshare.combined s ⦃ r => bytes (show alloc.vec.Vec U8 from r).val =
      MoulinMajority.pack [(false, 16), (true, 32)] (ResharingField.fitSum (2944, 1280) (ResharingField.wide c) x) ⦄ := by
  unfold reshare.Reshare.combined
  rcases h1 : s.coins with ⟨c1, c2⟩; rcases h2 : s.held with ⟨x1, x2⟩
  rw [h1] at hc; rw [h2] at hx
  simp only [uncurry_apply_pair, secret_deref, bind_tc_ok, Std.lift]
  refine spec_bind (at_holds (h := false) lawsP (z := c) (by rw [deref_val]; exact holdsIn_p.2 hc.1)) fun e ⟨g1, v1⟩ => ?_
  refine spec_bind (combo_spec (h := false) lawsP (by simp) (by simp) g1 _ (n := 2944) (z := x) (by rw [deref_val]; exact holdsIn_p.2 hx.1)) fun a ⟨a1, a2⟩ => ?_
  rw [v1] at a2
  refine spec_bind (entry_spec (b := false) side_p (v := alloc.vec.Vec.deref a) (by rw [deref_val]; exact narrow_p (u := (combo (h := false) lawsP (elem (h := false) lawsP c) 2944 x, combo (h := true) lawsQ (elem (h := true) lawsQ c) 1280 x)) a1 (by dsimp only; exact a2))
    (by scalar_tac)) fun e1 u1 => ?_
  refine spec_bind (at_holds (h := true) lawsQ (z := c) (by rw [deref_val]; exact holdsIn_q.2 hc.2)) fun e ⟨g2, v2⟩ => ?_
  refine spec_bind (combo_spec (h := true) lawsQ (by simp) (by simp) g2 _ (n := 1280) (z := x) (by rw [deref_val]; exact holdsIn_q.2 hx.2)) fun b ⟨b1, b2⟩ => ?_
  rw [v2] at b2
  refine spec_bind (entry_spec (b := true) side_q (v := alloc.vec.Vec.deref b) (by rw [deref_val]; exact narrow_q (u := (combo (h := false) lawsP (elem (h := false) lawsP c) 2944 x, combo (h := true) lawsQ (elem (h := true) lawsQ c) 1280 x)) b1 (by dsimp only; exact b2))
    (by scalar_tac)) fun e2 u2 => ?_
  exact join_spec (by simp) (by simp) u1 u2
/-- The entries of an echo of one element in each field. -/
theorem two_rows {l l' : Link G} {d x common w by' to'} (hd : LandedIs role l d x common) (hf : l.fields = [.echo w by' to' [(false, 16), (true, 32)]])
    (ht : l'.task = l.task) (u a c) {ls : List (Party G)} (hs : ls ⊆ by') (hn : ls.length ≤ 256) :
    RowsAre (h := false) fpLaws d 0#usize 0#usize l.task ls 16 (l'.common x u a c).list ∧ RowsAre (h := true) fqLaws d 0#usize 1#usize l.task ls 32 (l'.common x u a c).list ∧
      ∀ j ∈ ls, (l'.common x u a c).list j = cut (16, 32) ((l'.common x u a c).list j) := by
  obtain ⟨pv, hx, -⟩ := hd.cut
  refine ⟨fun q e => spec_mono (hd.rows_spec (b := false) side_p (by rw [hf]; rfl) rfl hs hn e (cnt := 16) (fun j _ => by rw [echo_entry]; rfl) ht u a c) fun r hr =>
    ⟨hr.1, hr.2.trans ?_⟩, fun q e => spec_mono (hd.rows_spec (b := true) side_q (by rw [hf]; rfl) rfl hs hn e (cnt := 32) (fun j _ => by rw [echo_entry]; rfl) ht u a c)
    fun r hr => ⟨hr.1, hr.2.trans ?_⟩, fun j hj => ?_⟩
  · simp only [rowsL, half_skip, echo_entry]; simp [Form.span]
  · simp only [rowsL, half_skip, echo_entry]; simp [Form.span, span]
  · rw [list_eq hd.ok hx ht u a c (by rw [hf]; exact List.mem_singleton_self _) rfl (hs hj), echo_entry]; exact Check.unpack_cut _ _
theorem not_fit {t : Finset (Party G)} {f : ℕ} {w : Party G → Vals} (hw : ∀ j ∈ t, w j = cut (16, 32) (w j))
    (h : ¬ FitsIn false t f 16 w ∨ ¬ FitsIn true t f 32 w) : fit G.point t f w = none :=
  fit_none_iff.2 fun a => h.elim (· ((fit_iff_halves hw).1 a).1) (· ((fit_iff_halves hw).1 a).2)
/-- Round 6: the coins, and each party's combination. An old party ends. -/
theorem rows_ok (h : Base X role p false s H) (h5 : H.l.n = 5) (hc : Closed s.ch) {keep : OutputShares} (hk : HeldIs role s H keep)
    {l l' : Link G} {d x common} (hd : LandedIs role l d x common) (ht : l.task = H.l.task) (ht' : l'.task = l.task)
    (hf : l.fields = [.echo "coin" l.task.partyList (partyList l.task) [(false, 16), (true, 32)]]) (u a c) :
    reshare.Reshare.rows (X := X.ext) s d ⦃ r => match fit G.point H.l.task.parties H.l.task.f (l'.common x u a c).list with
      | none => r.1 = .Err .Inconsistent ∧ Closed r.2.ch
      | some z => let y := rowing H.l.task H.l.party (ResharingField.wide (z 0)); let H' := H.sending (y.body keep) y.echo y.lists false .other
        ∃ v, bytes v.val = sentAt X role H' (y.body keep) ∧ if H.l.party ∈ H.l.task.parties then r.1 = .Ok (.Done none v) ∧ Closed r.2.ch else
          r.1 = .Ok (.Send v) ∧ Waiting' X role p false r.2 H' ∧ r.2.held = s.held ∧ r.2.sums = s.sums ∧ HoldsBoth r.2.coins (16, 32) (z 0) ⦄ := by
  letI := X.ext
  have g := h.ch.group
  obtain ⟨r1, r2, r3⟩ := two_rows hd hf ht' u a c (fun _ e => e) (by have := hd.ok.sound.olds_le; omega)
  rw [ht] at r1 r2 r3
  replace r3 := fun j (hj : j ∈ H.l.task.parties) => r3 j (mem_olds.2 hj)
  generalize (l'.common x u a c).list = w at *
  unfold reshare.Reshare.rows
  refine spec_bind (listed_spec h.sound.wide g r1 (by simp)) fun x hx => ?_
  cases x with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
    rw [not_fit r3 (.inl hx.2), hx.1]; exact ⟨rfl, hc⟩
  | Ok x =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, secret_new]
  refine spec_bind (listed_spec h.sound.wide g r2 (by simp)) fun y hy => ?_
  cases y with
  | Err e =>
    simp only [bind_tc_ok, residual_eq, spec_ok]
    rw [not_fit r3 (.inr hy.2), hy.1]; exact ⟨rfl, hc⟩
  | Ok y =>
  obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 ((fit_iff_halves r3).2 ⟨hx.1, hy.1⟩)
  have co : HoldsBoth (x, y) (16, 32) (z 0) := ⟨holdsIn_p.1 (hx.2 z (onCurve_of_fit ez _ _)), holdsIn_q.1 (hy.2 z (onCurve_of_fit ez _ _))⟩
  simp only [ez, bind_tc_ok]
  have mem : H.l.party ∈ H.l.task.parties ∪ H.l.task.receivers := mem_union.2 h.side
  refine spec_bind h.ch.is_party fun b eb => ?_
  refine spec_bind (Pₘ := fun e : alloc.vec.Vec U8 => role ≠ .follower → bytes e.val = MoulinMajority.pack [(false, 16), (true, 32)]
    (((rowing H.l.task H.l.party (ResharingField.wide (z 0))).body keep).entry H.l.party)) ?_ fun e he => ?_
  · by_cases r : role = .follower
    · rw [if_neg (by simp [eb, r]), empty_eq]; exact (spec_ok _).2 fun u => absurd r u
    · rw [if_pos (by simp [eb, r])]
      rw [HeldIs, Under, if_pos (h.live r)] at hk
      exact spec_mono (combined_spec (s := { s with coins := (x, y) }) co hk) fun e he _ => by rw [he]; simp only [rowing, if_pos mem]
  refine spec_bind g.size_spec fun i ei => spec_bind (all_spec g ei) fun all ea => spec_bind g.news_spec fun nw en => ?_
  simp only [Std.lift, bind_tc_ok]
  have f5 : H.l.fields = [.echo "rows" (partyList H.l.task) H.l.task.receiverList [(false, 16), (true, 32)]] := by rw [fields_eq h.t h.plain.2, h5]; rfl
  refine spec_bind elements_spec fun el hel => ?_
  generalize hy' : rowing H.l.task H.l.party (ResharingField.wide (z 0)) = y' at *
  refine spec_bind (h.echo (b := y'.body keep) (echo := y'.echo) (lists := y'.lists) rfl (w := "rows") f5 (.inl rfl) (by decide +kernel) (by rwa [deref_val])
    (by rwa [deref_val]) (fun _ u => List.mem_append_right _ u) (sort_nodup _ _) hel) fun f hf' => ?_
  refine spec_bind (hf' e fun r _ => he r) fun m hm => ?_
  refine spec_bind (h.send (.inl rfl) (by omega) (fun f hf _ => ?_) (fun _ => sized_of_values fun f hf => ?_) ?_ hm) fun ⟨v, c⟩ ⟨v1, v2⟩ => ?_
  · rw [f5, List.mem_singleton] at hf; subst hf
    exact ⟨by omega, fun j hj => by rw [← hy']; exact mem_union.2 (mem_partiesOf.1 hj)⟩
  · rw [show (H.sending (y'.body keep) y'.echo y'.lists false .other).l.fields = _ from f5, List.mem_singleton] at hf; subst hf; simp
  · refine back_of_cut X (roundOk_session h.sound h.plain.2) rfl (f := .echo "rows" (partyList H.l.task) H.l.task.receiverList [(false, 16), (true, 32)])
      (by rw [show (H.sending (y'.body keep) y'.echo y'.lists false .other).l.fields = _ from f5]; exact List.mem_singleton_self _) rfl (by simp)
      h.ch.member ?_
    rw [echo_entry]
    show (y'.body keep).entry H.l.party = cut (16, 32) ((y'.body keep).entry H.l.party)
    rw [← hy']; simp only [rowing, if_pos mem, fitSum_eq]; exact narrow_cut _
  dsimp only at v1 v2
  simp only [uncurry_apply_pair]
  refine spec_bind v2.base.ch.group.olds_spec fun o eo => spec_bind (v2.base.ch.among (ls := H.l.task.partyList) (fun _ u => List.mem_append_left _ u)
    (ps := o.deref) (by rwa [deref_val])) fun b1 e1 => ?_
  by_cases o : H.l.party ∈ H.l.task.parties
  · rw [if_pos (by rw [e1]; exact decide_eq_true ⟨by simp [h.live_of_old o], mem_olds.2 o⟩), close_eq, deal_none]
    simp only [bind_tc_ok, spec_ok, if_pos o]
    exact ⟨v, v1, rfl, rfl⟩
  · rw [if_neg (by rw [e1]; simp only [decide_eq_true_eq]; exact fun u => o (mem_olds.1 u.2))]
    simp only [spec_ok, if_neg o]
    exact ⟨v, v1, rfl, ⟨v2.base.congr v2.base.ch rfl rfl rfl, v2.flies, v2.waits, v2.back, v2.spread⟩, trivial, trivial, co⟩
theorem news_points (hG : Laid G) {t : MoulinMajority.Task G} {ρ : ℕ} (hn : t.receivers = G.members ρ) : t.receiverList.map G.point = (List.range #(G.members ρ)).map (· + 1) := by
  have inj := (hG.ok.2 ρ).1
  refine List.Perm.eq_of_pairwise' (r := (· < ·)) ?_ ?_ ?_
  · rw [List.pairwise_map, Task.receiverList, hn]
    exact (List.Pairwise.and_mem.1 (sortedLT_sort _).pairwise).imp fun ⟨a, b, c⟩ => inj (by simpa using a) (by simpa using b) c
  · exact List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by omega)
  · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
    · exact (sort_nodup _ _).map_on fun a ha b hb e => inj.injOn (hn ▸ mem_news.1 ha) (hn ▸ mem_news.1 hb) e
    · exact List.nodup_range.map (add_left_injective 1)
    · have := congrArg (x ∈ ·) (hG.dense ρ)
      simp only [mem_image, mem_Icc, eq_iff_iff] at this
      simp only [List.mem_map, mem_news, hn, this, List.mem_range]
      exact ⟨fun h => ⟨x - 1, by omega, by omega⟩, fun ⟨a, b, c⟩ => by omega⟩
theorem blocks_eq (y : Bytes) : ∀ n a, y.length = 64 * (a + n) → y.drop (64 * a) = (List.range n).flatMap fun k => blockAt 64 (a + k) y
  | 0, a, h => by simp [h]
  | n + 1, a, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ← List.take_append_drop 64 (y.drop (64 * a)), List.drop_drop,
      show 64 * a + 64 = 64 * (a + 1) by ring, blocks_eq y n (a + 1) (by rw [h]; ring)]
    simp only [blockAt, Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]
/-- What a new party stores. -/
def storedAt (p : Fixed G) (H : Here G) (share : Vals) : Stored := ⟨H.l.digest, p.key.rho, p.key.t, share, fun q =>
  if h : ∃ j ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point j = q then H.keys h.choose else List.replicate 64 0⟩
theorem keys_stored (hG : Laid G) (h : Base X .live p false s H) (hn : H.l.n ≠ 0) (hi : H.l.party ∈ H.l.task.receivers) (share : Vals) :
    (bytes s.ch.pair_keys.val).drop (64 * H.l.task.partyList.length) = (List.range #(G.members p.ρ)).flatMap (fun q => (storedAt p H share).keys (q + 1)) ∧
      ∀ q, ((storedAt p H share).keys q).length = 64 := by
  have nw : H.l.task.receivers = G.members p.ρ := by rw [h.t]; rfl
  have home : G.committee H.l.party = p.ρ := by rw [nw] at hi; simpa [Setup.members] using hi
  have sized (j) (hj : j ∈ (G.members p.ρ).erase H.l.party) : (H.keys j).length = 64 :=
    h.keys rfl j (mem_partiesOf.2 (.inr (nw ▸ mem_of_mem_erase hj))) (ne_of_mem_erase hj) (.inl hn)
  refine ⟨?_, fun q => by
    simp only [storedAt, home]; split_ifs with a
    exacts [sized _ a.choose_spec.1, by simp]⟩
  have k := h.ch.keys
  rw [if_pos rfl] at k
  have pts := news_points hG nw
  have nl : H.l.task.receiverList.length = #(G.members p.ρ) := by simpa using congrArg List.length pts
  rw [blocks_eq _ #(G.members p.ρ) _ (by rw [bytes_length, k.1, partyList, List.length_append, nl])]
  refine List.flatMap_congr fun q hq => ?_
  have hq : q < H.l.task.receiverList.length := nl ▸ List.mem_range.1 hq
  have pt : G.point H.l.task.receiverList[q] = q + 1 := by simpa [List.getElem?_eq_getElem hq, nl ▸ hq] using congrArg (·[q]?) pts
  have m := List.getElem_mem hq
  have pl : placeOf H.l.task H.l.task.receiverList[q] = H.l.task.partyList.length + q := by
    simpa [placesOf, List.getElem?_eq_getElem hq, hq] using congrArg (·[q]?) h.sound.places_news
  have on : H.l.task.receiverList[q] ∈ G.members p.ρ := nw ▸ mem_news.1 m
  have same {j} (hj : j ∈ G.members p.ρ) (e : G.point j = q + 1) : j = H.l.task.receiverList[q] := point_injOn hG.ok p.ρ hj on (e.trans pt.symm)
  rw [← pl]
  simp only [storedAt, home]
  by_cases a : H.l.task.receiverList[q] = H.l.party
  · rw [dif_neg fun ⟨j, hj, e⟩ => ne_of_mem_erase hj ((same (mem_of_mem_erase hj) e).trans a), a]
    exact h.ch.own rfl (h.own rfl hi)
  · have ex : ∃ j ∈ (G.members p.ρ).erase H.l.party, G.point j = q + 1 := ⟨_, mem_erase.2 ⟨a, on⟩, pt⟩
    rw [dif_pos ex, same (mem_of_mem_erase ex.choose_spec.1) ex.choose_spec.2]
    exact k.2 _ (List.mem_append_right _ m) a fun e => by have := sized _ (mem_erase.2 ⟨a, on⟩); rw [e] at this; cases this
/-- Round 7: the tests, and the share of a new party. -/
theorem store_ok (hG : Laid G) (h : Base X role p false s H) (h6 : H.l.n = 6) (hc : Closed s.ch) (hi : H.l.party ∈ H.l.task.receivers) {keep : OutputShares}
    (hk : HeldIs role s H keep) {ds cs : Vals} (h1 : HoldsBoth s.sums (2960, 1312) ds) (h2 : HoldsBoth s.coins (16, 32) cs)
    {l l' : Link G} {d x common} (hd : LandedIs role l d x common) (ht : l.task = H.l.task) (ht' : l'.task = l.task)
    (hf : l.fields = [.echo "rows" (partyList l.task) l.task.receiverList [(false, 16), (true, 32)]]) (u a c) :
    reshare.Reshare.store (X := X.ext) s d ⦃ r => let w := (l'.common x u a c).list; let H' := H.sending {} H.l.task.receivers false false .other
      if Passes H.l.task p.ρ ds (ResharingField.wide cs) w then ∃ v y, r.1 = .Ok (.Done (some y) v) ∧ bytes v.val = sentAt X role H' {} ∧ Waiting' X role p false r.2 H' ∧
        SharedIs (G := G) X y.public H.l.digest (moved p.key p.ρ) p.new ∧ (role = .live →
          ShareIs X y H.l.party { p.key with committee := p.ρ } p.new (storedAt p H (cut (2944, 1280) (keep .keyMask + ds))))
      else r.1 = .Err (if (fit G.point H.l.task.parties H.l.task.f w).isSome ∧ (fit G.point H.l.task.receivers (G.f p.ρ) w).isSome then .FalseRelation else .Inconsistent) ∧
        Closed r.2.ch ⦄ := by
  letI := X.ext
  have g := h.ch.group
  have o128 := h.sound.olds_le; have n128 := h.sound.news_le
  obtain ⟨r1, r2, r3⟩ := two_rows hd hf ht' u a c (ls := l.task.partyList) (fun _ e => List.mem_append_left _ e) (by rw [ht]; omega)
  obtain ⟨r4, r5, r6⟩ := two_rows hd hf ht' u a c (ls := l.task.receiverList) (fun _ e => List.mem_append_right _ e) (by rw [ht]; omega)
  rw [ht] at r1 r2 r3 r4 r5 r6
  have A := fit_iff_halves (f := H.l.task.f) fun j (hj : j ∈ H.l.task.parties) => r3 j (mem_olds.2 hj)
  have B := fit_iff_halves (f := G.f p.ρ) fun j (hj : j ∈ H.l.task.receivers) => r6 j (mem_news.2 hj)
  generalize (l'.common x u a c).list = w at *
  have bad (e : ¬ ((fit G.point H.l.task.parties H.l.task.f w).isSome ∧ (fit G.point H.l.task.receivers (G.f p.ρ) w).isSome)) : ¬ Passes H.l.task p.ρ ds (ResharingField.wide cs) w :=
    fun ⟨x, a, y, b, _⟩ => e ⟨by rw [a]; rfl, by rw [b]; rfl⟩
  unfold reshare.Reshare.store
  rcases e1 : s.coins with ⟨c1, c2⟩; rcases e2 : s.sums with ⟨s1, s2⟩; rcases e3 : s.held with ⟨m1, m2⟩
  have k1 := Under.inP hk; have k2 := Under.inQ hk
  rw [e1] at h2; rw [e2] at h1; rw [e3] at k1 k2
  simp only [uncurry_apply_pair, secret_deref, bind_tc_ok]
  refine spec_bind (agree_spec (h := false) lawsP (by simp) (by simp) h r1 r4 _ _ (c := cs) (z := ds) (n := 2944) (by rw [deref_val]; exact holdsIn_p.2 h2.1)
    (by rw [deref_val]; exact holdsIn_p.2 h1.1)) fun x hx => ?_
  cases x with
  | Err e =>
    have n : ¬ ((fit G.point H.l.task.parties H.l.task.f w).isSome ∧ (fit G.point H.l.task.receivers (G.f p.ρ) w).isSome) := fun u => hx.2 ⟨(A.1 u.1).1, (B.1 u.2).1⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok, if_neg (bad n), if_neg n, hx.1, true_and]; exact hc
  | Ok x =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (agree_spec (h := true) lawsQ (by simp) (by simp) h r2 r5 _ _ (c := cs) (z := ds) (n := 1280) (by rw [deref_val]; exact holdsIn_q.2 h2.2)
    (by rw [deref_val]; exact holdsIn_q.2 h1.2)) fun y hy => ?_
  cases y with
  | Err e =>
    have n : ¬ ((fit G.point H.l.task.parties H.l.task.f w).isSome ∧ (fit G.point H.l.task.receivers (G.f p.ρ) w).isSome) := fun u => hy.2 ⟨(A.1 u.1).2, (B.1 u.2).2⟩
    simp only [bind_tc_ok, residual_eq, spec_ok, if_neg (bad n), if_neg n, hy.1, true_and]; exact hc
  | Ok y =>
  have fa := A.2 ⟨hx.1.1, hy.1.1⟩; have fb := B.2 ⟨hx.1.2, hy.1.2⟩
  obtain ⟨za, ea⟩ := Option.isSome_iff_exists.1 fa; obtain ⟨zb, eb⟩ := Option.isSome_iff_exists.1 fb
  have P : Passes H.l.task p.ρ ds (ResharingField.wide cs) w ↔ (x = true ∧ y = true) := by
    rw [hx.2 za zb (onCurve_of_fit ea _ _) (onCurve_of_fit eb _ _), hy.2 za zb (onCurve_of_fit ea _ _) (onCurve_of_fit eb _ _)]
    simp only [Passes, ea, eb, Option.mem_def, Option.some.injEq, exists_eq_left', fitSum_eq, wide_narrow, wide_sub]
    simp only [wide_eq, Prod.mk_sub_mk, Prod.mk.injEq]
  simp only [bind_tc_ok]
  rw [show (if x = true then ok y else ok false : Result Bool) = ok (x && y) by cases x <;> rfl]
  simp only [bind_tc_ok, require_eq]
  by_cases ps : Passes H.l.task p.ρ ds (ResharingField.wide cs) w
  swap
  · rw [if_neg (by simpa [P] using ps)]
    simp only [bind_tc_ok, residual_eq, spec_ok, if_neg ps, if_pos (And.intro fa fb), true_and]; exact hc
  rw [if_pos (by simpa [P] using ps)]
  simp only [bind_tc_ok, if_pos ps, share_eq, len_eq]
  have no : H.l.party ∉ H.l.task.parties := fun u => h.apart u hi
  rw [held, if_neg no] at k1 k2
  refine spec_bind (plus_spec (h := false) (L := fpLaws) m1.deref s1.deref 2944#usize (n := 2960) (a := keep .keyMask) (b := ds) (by simp) (role = .live)
    (by rw [deref_val]; split_ifs at k1 ⊢; exacts [k1, List.eq_nil_of_length_eq_zero k1.length]) (by rw [deref_val]; exact holdsIn_p.2 h1.1)) fun mp hmp => ?_
  refine spec_bind (plus_spec (h := true) (L := fqLaws) m2.deref s2.deref 1280#usize (n := 1312) (a := keep .keyMask) (b := ds) (by simp) (role = .live)
    (by rw [deref_val]; split_ifs at k2 ⊢; exacts [k2, List.eq_nil_of_length_eq_zero k2.length]) (by rw [deref_val]; exact holdsIn_q.2 h1.2)) fun mq hmq => ?_
  have ol := g.old_length; have kv := key_val
  step as ⟨i3, e4⟩
  step as ⟨first, e5⟩
  step as ⟨tail, e6⟩
  refine spec_bind (to_vec_spec tail) fun keys e7 => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (g.point_spec s.ch.me) fun idx e8 => spec_bind g.news_spec fun nw en => ?_
  simp only [shared_clone, bind_tc_ok, Std.lift, empty_eq]
  have f6 : H.l.fields = [.echo "stored" H.l.task.receiverList H.l.task.receiverList] := by rw [fields_eq h.t h.plain.2, h6]; rfl
  refine spec_bind (h.echo (b := {}) (echo := H.l.task.receivers) (lists := false) rfl (w := "stored") f6 (.inl rfl) (by decide +kernel) (by rwa [deref_val])
    (by rwa [deref_val]) (fun _ u => List.mem_append_right _ u) (sort_nodup _ _) no_forms) fun f hf' => ?_
  refine spec_bind (hf' _ fun _ _ => rfl) fun m hm => ?_
  refine spec_bind (h.send (.inl rfl) (by omega) (fun f hf _ => ?_) (fun _ => sized_of_values fun f hf => ?_) (back_of_quiet X rfl) hm) fun ⟨v, c⟩ ⟨v1, v2⟩ => ?_
  · rw [f6, List.mem_singleton] at hf; subst hf; exact ⟨by omega, fun j hj => mem_news.1 hj⟩
  · rw [show (H.sending {} H.l.task.receivers false false .other).l.fields = _ from f6, List.mem_singleton] at hf; subst hf; simp
  have sh : SharedIs (G := G) X { s.next with «name» := s.ch.view } H.l.digest (moved p.key p.ρ) p.new := ⟨h.ch.view (by omega), h.next⟩
  refine (spec_ok _).2 ⟨v, _, rfl, v1, ⟨v2.base.congr v2.base.ch rfl rfl rfl, v2.flies, v2.waits, v2.back, v2.spread⟩, sh, fun lv => ?_⟩
  subst lv
  obtain ⟨q1, q2⟩ := keys_stored hG h (by omega) hi (cut (2944, 1280) (keep .keyMask + ds))
  have k := h.ch.keys
  rw [if_pos rfl] at k
  refine ⟨sh, ⟨rfl, rfl⟩, by have := hi; rw [h.t] at this; simpa [Task.receivers, Setup.members] using this, ?_,
    holdsIn_p.1 ((hmp rfl).congr fun k hk => by rw [storedAt, half_cut]; exact (if_pos hk).symm), holdsIn_q.1 ((hmq rfl).congr fun k hk => by rw [storedAt, half_cut]; exact (if_pos hk).symm),
    funext fun k => twin_ext fun b => by simp only [storedAt, half_cut]; split_ifs <;> rfl, ?_, q2⟩
  · rw [e8, h.ch.me_eq (by simp), party_at h.ch.member]; rfl
  · refine Eq.trans ?_ q1
    show bytes keys.val = _
    rw [e7, e6, bytes_drop]; congr 1
    have : s.ch.pair_keys.val.length = 64 * (H.l.task.partyList.length + H.l.task.receiverList.length) := by rw [← List.length_append]; exact k.1
    scalar_tac
end Refine.Moulin.Reshare
