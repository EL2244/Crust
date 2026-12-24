import Coordinator.LForm
/-! The replay of an honest process gives its messages. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {f : File}

theorem lr_cuts {l : List Bytes} (h : ∀ a ∈ l, Octs 64 a) (r : Bytes) {u : Nat} (hu : u < l.length) :
    cut (.replicate 64 0 ++ l.flatten ++ r) (64 + 64 * u) 64 = l[u] := by
  rw [List.append_assoc, fa_cut_add _ _ List.length_replicate]
  exact fa_cut r (List.getElem?_eq_getElem hu) fun a m => (h a m).1
theorem tell_true (h : Follows o c B P) (k : Keeps o c P f) (room : Prop) {tags binds : Bytes} (hb : 2 ≤ B.round → binds = bindsOf o c B P.i P.seeds P.rk)
    (calm : CalmT o P B.rid true (c.R.places.filter (· ≠ P.i)) tags) :
    let r := call o c.U P .close [] []; let a := outOf r.1; let g := c.R.places.length - 1; let v := tell o c B room P.i a tags binds
    r.2.2 = none ∧ (a ≠ [] → 2 ≤ B.round ∧ B.round ≤ 17) ∧ v.1 = false ∧ (∀ Y, v.2 = some Y → Y = ⟨P.i, P.seeds, P.rk, zeroOm, []⟩) ∧
      (room → tags.length = 64 * g → (o.ro (.key (tagSum g tags) (.stream B.rid P.i true))).take 64 = (a.drop (128 * g)).take 64 → v.2.isSome) := by
  intro r a g v
  obtain ⟨q, -, -, -, k10, -, kp, me, -, np, ln⟩ := h.par
  have key : r = still P ∨ 2 ≤ B.round ∧ B.round ≤ 17 ∧ r.2.2 = none ∧ r.1 = sealed o P B.rid true (c.R.places.filter (· ≠ P.i)) (c.R.places.filter (· ≠ P.i)) ({}, [])
      (P.seeds ++ P.rk.map (·.2)) := by
    by_cases r2 : 2 ≤ B.round
    · have hr := (h.ids r2).1
      unfold r call
      rw [if_neg (by rw [h.live.1]; nofun)]
      rcases h.at r2 with ⟨hc, -, l, -⟩ | ⟨cs, hc, -⟩ <;> simp only [hr, hc, if_true, r2]
      · unfold Spec.close
        dsimp only
        rw [q]
        split
        · exact .inl rfl
        · next z => have := (Classical.not_not.1 z).2.2; exact .inr ⟨trivial, by omega, rfl, rfl⟩
      · exact .inl trivial
    · have hr := h.round.2.2.1.1 (by have := h.round.2.1; omega)
      unfold r call
      rw [if_neg (by rw [h.live.1]; nofun)]
      simp only [hr]
      exact .inl trivial
  rcases key with z | ⟨r2, r17, z', z⟩
  · have e : a = [] := congrArg (outOf ·.1) z
    have w : v = (false, none) := if_pos fun u => u.2.2.2 e
    refine ⟨congrArg (·.2.2) z, fun u => absurd e u, by rw [w], by rw [w]; nofun, fun _ _ u => ?_⟩
    have := congrArg List.length u
    rw [fa_len, e, List.drop_nil] at this
    cases this
  obtain ⟨k1, k2, -⟩ := k.run _ (h.ids r2).1
  have ls : P.seeds.length = c.seedNo P.i := seeds_len h r2
  have lr : P.rk.length = g := by rw [← List.length_map (·.1), k1, ln]
  have e : a = outOf (sealed o P B.rid true _ _ ({}, []) (P.seeds ++ P.rk.map (·.2))) := congrArg outOf z
  obtain ⟨p1, p2, -⟩ := sealed_parts (o := o) (P := P) B.rid true (c.R.places.filter (· ≠ P.i)) (c.R.places.filter (· ≠ P.i)) ({}, []) (P.seeds ++ P.rk.map (·.2))
  have lk : (P.seeds ++ P.rk.map (·.2)).length = c.seedNo P.i + g := by rw [List.length_append, List.length_map, ls, lr]
  have lp : (plain ({}, []) (P.seeds ++ P.rk.map (·.2))).length = 64 + 64 * (c.seedNo P.i + g) := by
    rw [plain, List.length_append, List.length_append, List.length_replicate, fa_flat fun a m => (k2 a m).1, lk,
      show encM ({}, []) = [] by simp [encM, body, encP, encQ, Vec.nil]]; rfl
  rw [← e, ln, show 64 * (c.R.places.length - 1) + 64 * (c.R.places.length - 1) = 128 * g by omega] at p1 p2
  have hd := (plain_head ({}, []) (P.seeds ++ P.rk.map (·.2))).1
  have lb : binds.length = 192 * (c.seedNo P.i + g) := by rw [hb r2, binds_len, ls, lr]
  have main : v = (false, none) ∧ ¬ (room ∧ tags.length = 64 * g ∧ tagSum g tags = sumKey o P B.rid true (c.R.places.filter (· ≠ P.i))) ∨
      v = (false, some ⟨P.i, P.seeds, P.rk, zeroOm, []⟩) := by
    unfold v tell
    dsimp only
    rw [ln, p2]
    split
    · next u => exact .inl ⟨rfl, fun w => u ⟨w.1, r2, me, fun n => by rw [n] at p1; simp at p1; omega⟩⟩
    rw [if_neg (not_not_intro (by omega))]
    split
    · next u => exact .inl ⟨rfl, fun w => u.elim (· w.2.1) (· lb)⟩
    by_cases s : tagSum g tags = sumKey o P B.rid true (c.R.places.filter (· ≠ P.i))
    · rw [s, strip_strip, if_neg (not_not_intro hd)]
      have e1 : (tab (c.seedNo P.i) fun s => cut (plain ({}, []) (P.seeds ++ P.rk.map (·.2))) (64 + 64 * s) 64) = P.seeds :=
        List.ext_getElem (by rw [Hon.SF.ltab, ls]) fun u h1 h2 => by
          simp only [tab, List.getElem_map, List.getElem_range]
          exact (lr_cuts k2 _ (by omega)).trans (List.getElem_append_left h2)
      have e2 : ((c.R.places.filter (· ≠ P.i)).zipIdx.map fun j =>
          (j.1, cut (plain ({}, []) (P.seeds ++ P.rk.map (·.2))) (64 + 64 * (c.seedNo P.i + j.2)) 64)) = P.rk :=
        List.ext_getElem (by rw [List.length_map, List.length_zipIdx, ln, lr]) fun u h1 h2 => by
          simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, ← k1]
          refine Prod.ext rfl ((lr_cuts k2 _ (by omega)).trans ?_)
          rw [List.getElem_append_right (by omega), List.getElem_map]
          simp only [ls, Nat.add_sub_cancel_left]
      rw [e1, e2, if_neg (not_not_intro (hb r2))]
      exact .inr rfl
    · rw [if_pos fun u => s ((ln ▸ calm.1).opens hd u), decide_eq_false fun u => s (by have := calm.meets (e ▸ u); rwa [ln] at this)]
      exact .inl ⟨rfl, fun w => s w.2.2⟩
  refine ⟨z', fun _ => ⟨r2, r17⟩, ?_⟩
  rcases main with ⟨w, n⟩ | w <;> rw [w]
  · refine ⟨rfl, nofun, fun u1 u2 u3 => (n ⟨u1, u2, (ln ▸ calm.1).eq ?_⟩).elim⟩
    rw [u3, p2, strip_head _ _ _ _ hd]
  · exact ⟨rfl, fun _ u => (Option.some.inj u).symm, fun _ _ _ => rfl⟩
theorem lr_fetch (R : Par) (i : Place) (rid : Y) (pk pk' : Place → Bytes) (rk : List (Place × Bytes)) {l : E2E.Lab} (nl : l ≠ .late) (a b : Place) :
    (fetch o R i rid pk rk).p l a b = (fetch o R i rid pk' rk).p l a b ∧ (fetch o R i rid pk rk).q l a b = (fetch o R i rid pk' rk).q l a b := by
  have z : ∀ pk : Place → Bytes, (if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (pk j, E2E.Lab.late, lo i j, hi i j) else []).find?
      (fun c => c.2 = (l, a, b)) = none := fun pk => List.find?_eq_none.2 fun u m e => by
    split at m
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
      exact nl (congrArg (·.1) (of_decide_eq_true e)).symm
    · cases m
  unfold Spec.fetch
  simp only [List.find?_append, z, and_self]
/-- The messages of the engine read neither the pair keys nor the share. -/
theorem lr_send (h : Follows o c B P) (i : Place) (ω : Om) (rid : Y) (pk pk' : Place → Bytes) (rk : List (Place × Bytes)) (s s' t t' : E2E.Vec) (tr : List Reply) :
    c.R.send (view (alone c.R i).C ω i ⟨fun _ => true, fetch o c.R i rid pk rk, s⟩) t i tr =
      c.R.send (view (alone c.R i).C ω i ⟨fun _ => true, fetch o c.R i rid pk' rk, s'⟩) t' i tr := by
  have w := fun l nl => lr_fetch (o := o) c.R i rid pk pk' rk (l := l) nl
  generalize fetch o c.R i rid pk rk = k at w ⊢
  generalize fetch o c.R i rid pk' rk = k' at w ⊢
  refine SR.send_early h.par.2.1 h.par.2.2.1 (fun l a b nl u => ?_) (by rfl) _ _ _
  have v := fun J => SR.view_alone (R := c.R) (i := i) ω J l a b u
  rw [(v _).1, (v _).2, (v _).1, (v _).2]
  exact w l nl a b
/-- F is a later record. -/
theorem rerun_first (h : Follows o c B P) (k : Keeps o c P f) (e : B.round = 1) {F : Ledger} :
    let r := call o c.U P .first y []; let Y : Rerun := ⟨P.i, r.2.1.seeds, r.2.1.rk, zeroOm, []⟩
    1 < (outOf r.1).length → r.2.1.rid = some F.rid → Twin r.2.1 Y ∧ (Y.text o c F).drop 64 = coreOf c P.i 2 (outOf r.1) := by
  intro r Y l hr
  have om := k.om.2.2 (by have := h.round.1; omega)
  rcases first_shape (y := y) h e with z | ⟨rid, a1, a2, a3, a4, a5, a6, a7, z⟩
  · exact absurd l (fb_short (.inl z))
  cases a1.symm.trans hr
  refine ⟨⟨a2.symm, rfl, rfl, (a4.trans om).symm, by rw [a2]; exact a5.symm⟩, ?_⟩
  rw [show r.1 = _ from z, coreOf, if_pos rfl, outOf, List.length_append, hashes_len, a6, a7, boundOf, Nat.add_comm (c.seedNo P.i), Nat.add_sub_cancel,
    List.take_left, om, lr_send h _ _ _ _ (fun _ => zeros 64) _ _ .nil _ .nil]
  refine (plain_head ..).2.trans ?_
  rw [if_pos ((SR.send_seeds ..).resolve_right fun u => by cases u.2.2.1)]
  rfl
theorem rerun_step (h : Follows o c B P) (k : Keeps o c P f) (e : 2 ≤ B.round ∧ B.round ≤ 16) {F : Ledger} (hF : F.rid = B.rid) (h1 : F.ths B.round = P.th)
    {Y : Rerun} (t : Twin P Y) : let r := call o c.U P .step y []
    F.ths (B.round + 1) = r.2.1.th → 1 < (outOf r.1).length → ∃ aux ok Y', Y.step o c F y aux ok = some Y' ∧ Twin r.2.1 Y' ∧ Y'.tr.length + 1 = B.round ∧
      coreOf c P.i (B.round + 1) (outOf r.1) =
        strip o (sumKey o P r.2.1.th false (peers c.U c.hd P.i (B.round + 1))) r.2.1.th P.i false (Y'.text o c F) := by
  intro r h2 l
  obtain ⟨q, ok, kb, p, k10, -, kp, me, -, -, lg⟩ := h.par
  obtain ⟨hc, -, ln, rn, -⟩ := (h.at e.1).resolve_right fun ⟨_, _, _, z, _⟩ => by omega
  rcases run_shape (y := y) h k e.1 hc with z | ⟨j, -, z⟩ | ⟨g, s, z1, -, z3, -, fm, ts, af, z⟩
  · exact absurd l (fb_short (.inl z))
  · exact absurd l (fb_short (.inr ⟨j, z⟩))
  rw [if_neg (by omega)] at z
  obtain ⟨i, sd, rk, ω, tr⟩ := Y
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : i = P.i ∧ sd = P.seeds ∧ rk = P.rk ∧ ω = P.ω ∧ tr = P.t.tr P.i := t
  have th : r.2.1.th = JPf.thOf o P g := congrArg (·.2.1.th) z
  have bd := fb_bound h (by rw [RO.listed, if_neg (by rw [q]; omega), q]; exact me) z3 h1 (h2.trans th)
  let u := JPf.innerOf o c.U P B.rid g
  refine ⟨u.com.aux, u.prv.ok, ⟨P.i, P.seeds, P.rk, JPf.omOf' o P B.rid g, P.t.tr P.i ++ [u]⟩, ?_,
    by rw [show r = _ from z]; exact ⟨rfl, rfl, rfl, rfl, af.1.symm⟩, by rw [List.length_append]; exact ln, ?_⟩
  · unfold Rerun.step
    rw [if_neg (by dsimp only; omega), z1, Option.bind_some]
    extract_lets v w x
    have ex : x = u := by
      unfold x v w u JPf.innerOf Spec.innerCom Spec.innerWord
      dsimp only
      rw [q, hF]
      cases g.1.x.com.word <;> simp only [kp, true_and]
    rw [if_neg (not_not_intro (ex ▸ ⟨ln ▸ bd, fm, ts⟩)), ex]
    unfold JPf.omOf' Spec.newOm v
    rw [hF, if_neg (show ¬ (P.hd.kind = Kind.keygen ∧ _) from fun w => by rw [kp] at w; cases w.1)]
    cases g.1.x.com.word <;> simp only [kp, true_and, List.length_eq_zero_iff]
  · obtain ⟨G, eG⟩ : ∃ G, G = peers c.U c.hd P.i (B.round + 1) := ⟨_, rfl⟩
    have lG : G.length = c.R.places.length - 1 := by rw [eG, peers_eq h, if_neg (by omega), lg]
    have e1 := emit_eq (r := r) h z ⟨rfl, rfl, rfl, rn⟩
    rw [if_neg (by omega), ← eG] at e1
    rw [e1, th, ← eG]
    generalize hm : c.R.send _ P.share _ _ = m
    generalize hk : (if m.seeds = [] then [] else _ : List Bytes) = keys
    have et : Rerun.text o c F ⟨P.i, P.seeds, P.rk, JPf.omOf' o P B.rid g, P.t.tr P.i ++ [u]⟩ = plain ({ m with seeds := [] }, []) keys := by
      unfold Rerun.text Rerun.view
      dsimp only
      rw [hF, lr_send h _ _ _ _ P.pk _ _ P.share _ P.share, ← hk, ← hm, JPf.viewOf, q]
    obtain ⟨p1, p2, -⟩ := sealed_parts (o := o) (P := P) (JPf.thOf o P g) false G [] ({ m with seeds := [] }, JPf.tagsOut o c.U P (JPf.thOf o P g) ((P.t.tr P.i).length + 1) m) keys
    have lt := tags_len h (JPf.thOf o P g) m (n := (P.t.tr P.i).length + 1) (by omega)
    rw [show (P.t.tr P.i).length + 1 + 2 = B.round + 1 by omega] at lt
    rw [List.length_nil, Nat.mul_zero, Nat.add_zero, JPf.plain_tags] at p1 p2
    rw [et, coreOf, if_neg (by omega), ← lG, ← lt, List.drop_take, p2, p1, List.length_append, strip_take _ _ _ _ (by rw [List.length_append]; omega),
      List.take_left' (by omega)]
/-- A sum that opens the first bytes of the true string a gives a. -/
theorem sealed_true {Y : Rerun} {G : List Place} {sum a : Bytes} (e : Y.i = P.i ∧ Y.tr ≠ []) (calm : CalmS o P (B.ths (Y.tr.length + 2)) false G sum)
    (ha : a = strip o (sumKey o P (B.ths (Y.tr.length + 2)) false G) (B.ths (Y.tr.length + 2)) P.i false (Y.text o c B)) :
    (∀ t, Y.sealedBy o c B sum (a.take 64) = some t → t = a) ∧ (sum.length = 64 →
      (o.ro (.key sum (.stream (B.ths (Y.tr.length + 2)) P.i false))).take 64 = a.take 64 → Y.sealedBy o c B sum (a.take 64) = some a) := by
  have hd : (Y.text o c B).take 64 = zeros 64 := (plain_head ..).1
  have h1 := strip_head (o := o) (sumKey o P (B.ths (Y.tr.length + 2)) false G) (B.ths (Y.tr.length + 2)) P.i false hd
  rw [← ha] at h1
  unfold Rerun.sealedBy
  dsimp only
  rw [if_neg fun w => absurd ((fa_len ..).symm.trans (congrArg List.length (h1.symm.trans w))) (by decide), if_neg e.2, e.1, strip_head _ _ _ _ hd]
  refine ⟨fun t w => ?_, fun w1 w2 => by rw [if_pos ⟨w1, w2⟩, calm.eq (w2.trans h1), ← ha]⟩
  split at w
  · next u => rw [← Option.some.inj w, calm.eq (u.2.trans h1), ← ha]
  · cases w
end Threshold.Moulin.Out.L
