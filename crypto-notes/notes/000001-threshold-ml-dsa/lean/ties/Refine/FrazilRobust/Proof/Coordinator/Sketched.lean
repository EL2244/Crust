import Refine.FrazilRobust.Proof.Coordinator.Summed
import Refine.FrazilRobust.Proof.Coordinator.Heard
import Refine.FrazilRobust.Proof.Coordinator.Cut
/-! # The answers to (D1) -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

/-- What follows when the accounts in made are in, with the blame b and the first pair p that differs. -/
def afterSketches (g : Group) (t : Terms) (R : Roster) (O : Office) (c : Course) (x : Feud) (got : Got) (len : ℕ) (b : Blamed)
    (p : Option (ℕ × ℕ × ℕ × Bytes × Bytes)) (made : List (ℕ × Bytes × seed_engine.firm.account.sheet.Sheet)) : Turns := do
  let I := inquiryOn c.tale.signers [] (made.map (·.2))
  let pair := p.filter fun _ => b.any = 0
  if b.any = 0 ∧ pair = none then
    O.proved g t R I (.dispute c) ((List.range g.profile.n.val).map fun j => if j ∈ made.map (·.1) then some ((got.at j).drop len) else none) else
  let cut ← made.reverse.mapM fun a => Office.summary g R I a.2.2 ((got.at a.1).drop len)
  let c := { c with cut := cut.foldl (· ||| ·.2.named) 0 }
  demand (c.cut < 2 ^ g.profile.n.val)
  pure (pair.elim (O.dismiss g c b) fun (j, l, ring, u, v) => O.send (.signs c x j l ring u v) (2 ^ j ||| 2 ^ l) 16
    [nameBytes 8 c.coin ++ le 1 l ++ le 1 ring, nameBytes 8 c.coin ++ le 1 j ++ le 1 ring])
theorem sketched_eq {x : Feud} {got : Got} (w : ℕ) (h : w = (countsOf (c.tale.sheaves g.profile x.height)).2) : O.sketched g t R c x got =
    ((c.all.zip c.voices).mapM fun a => (drafts got w (c.all.length - 1) a.1).elim (pure none) fun y => (·.map (a.1, ·)) <$>
        unless' (disputeShadow g t a.1 c.tale x (c.elements g x.height a.2) y)) >>= fun made =>
      afterSketches g t R O c x got ((c.all.length - 1) * if 0 < w then 69 else 32) (got.blame c.all (drafts got w (c.all.length - 1) · = none))
        (((List.range (if 0 < w then 2 else 1)).flatMap fun ring => (pairsOf (List.range c.all.length)).map (pairAt c.all got ring)).find?
          fun a => a.2.2.2.1 ≠ a.2.2.2.2) made.reduceOption := by
  subst h; rfl
theorem sketched_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 48) (hr : IsCourse r c) (x : story.Quarrel)
    (fit : FitWork g t O.asked False (.dispute c (feud x))) (got : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (hg : FitGot g (gotIn got.val)) :
    Turns' g t B R (coordinator.after.Coordinator.sketched C r x got) (O.sketched g t R c (feud x) (gotIn got.val)) := by
  obtain rfl := h.group
  obtain ⟨hc, hx, -⟩ := fit
  have G := h.ground; have S := G.sizes; have W := G.words; have u := hc.1.sizes; have Q := hr.reads; have sn := hc.1.signers_lt
  have lg : got.val.length = C.group.profile.n.val := by simpa using hg.1
  unfold Turns' coordinator.after.Coordinator.sketched
  rw [sketched_eq _ rfl, hx.1]
  refine .step (bunches_spec G hr hc x hx) fun z hz => .step (counts_spec G hc z.deref (by rwa [deref_val])) fun n ⟨hn, _⟩ => ?_
  generalize (countsOf (c.tale.sheaves C.group.profile c.opened)).2 = w at hn
  refine .step (Array.index_usize_spec n 1#usize (by simp)) fun i hi => ?_
  have ei : i.val = w := by rw [hi]; simpa using map_at! hn 1 (by simp)
  simp only [Std.lift, bind_tc_ok]
  generalize hb : decide (i > 0#usize) = b
  have eb : (UScalar.cast_fromBool .Usize b).val = if 0 < w then 1 else 0 := by
    have : b = true ↔ 0 < w := by rw [← hb, ← ei]; scalar_tac
    cases b <;> simp_all
  refine .step (Usize.add_spec (by rw [eb]; split <;> scalar_tac)) fun rings hrings => ?_
  have er : rings.val = if 0 < w then 2 else 1 := by rw [hrings, eb]; split <;> rfl
  refine .both (hear_all_spec G rfl h.terms hr hc x hx z.deref (by rwa [deref_val]) rings w er got lg) ?_ (by rintro _ _ ⟨_, ⟨⟩, _⟩)
  rintro d made ⟨_, ⟨⟩, H⟩
  generalize made.reduceOption = made at H
  have eψ : (gotIn got.val).blame c.all _ = blamed d.blame := H.blame.symm
  unfold afterSketches
  dsimp only
  rw [eψ, ← er, ← H.inquiry, ← H.accounts]
  have bn : (blamed d.blame).any < 2 ^ C.group.profile.n.val := eψ ▸ blame_lt _ _ fun j => rising_lt sn
  have cut := cut_spec (C := C) rfl h.roster d.inquiry made (by
    rw [H.inquiry, inquiryOn, toVec_le (by have := H.order.length_le; have := G.max; simp at *; omega), List.map_map]; rfl) _ d.accounts
    ⟨(rising_sorted _).sublist H.order, fun a m => rising_lt sn (H.order.subset (List.mem_map_of_mem m))⟩ H.accounts
  have moved (U : U32) : IsCourse { r with cut := U } { c with cut := U.val } := Reads.course { Q with cut := rfl }
  refine .step (any_spec _) fun m hm => ?_
  rw [← hm]
  split
  swap
  · have c0 : m.val ≠ 0 := by scalar_tac
    rw [bind_tc_ok, if_neg fun k => c0 k.1, Option.filter_eq_none_iff.2 (by simp [c0])]
    simp only [uncurry_apply_pair]
    refine .step (any_spec _) fun m' hm' => ?_
    rw [if_neg (by scalar_tac)]
    refine .both cut ?_ (by rintro _ _ ⟨_, ⟨⟩, _⟩)
    rintro U l ⟨_, ⟨⟩, hU⟩
    rw [← hU]
    exact Tracks.demand fun k => Turns'.pure (dismiss_spec h (by omega) (moved U).ends k _ rfl bn)
  have c0 : m.val = 0 := by scalar_tac
  rw [bind_assoc]
  refine .step (members_spec _) fun all hall => ?_
  rw [Q.signers] at hall
  have long (j) (k : j ∈ c.all) : j < got.val.length ∧ (c.all.length - 1) * (32 + 37 * (rings.val - 1)) ≤ ((gotIn got.val).at j).length := by
    refine ⟨lg ▸ rising_lt sn k, ?_⟩
    have := those_zero.1 ((blame_any ..).symm.trans (eψ ▸ hm ▸ c0)) j k
    have := (drafts_some (Option.isSome_iff_ne_none.2 this)).1
    rw [er]; split <;> simp_all
  rw [bind_assoc]
  refine .step (apart_spec W all.deref (A := c.all) (by rwa [deref_val]) (by omega) rings (by rw [er]; split <;> omega) got long) fun o ho => ?_
  simp only [bind_tc_ok, uncurry_apply_pair]
  refine .step (any_spec _) fun m' hm' => ?_
  rw [if_pos (by scalar_tac), c0]
  generalize ep : List.find? _ _ = p at ho ⊢
  cases ho with
  | none =>
    rw [if_pos (by rfl), if_pos ⟨rfl, rfl⟩]
    have eU : d.inquiry.provers.val = c.tale.signers := by rw [H.inquiry, ← Q.signers]; exact congrArg _ (set_self _)
    refine proved_spec h (by omega) _ ⟨eU.trans_lt sn, by
      rw [H.inquiry]; exact case_le W fun y k => by obtain ⟨a, m, rfl⟩ := List.mem_map.1 k; exact H.cases a m⟩ (.Dispute r) (e := .dispute c) hr hc _
      ⟨by simp [H.accounts], fun y k => ?_⟩
    · obtain ⟨j, -, e⟩ := List.mem_map.1 (H.accounts ▸ k)
      have := hg.at j
      split at e <;> cases e
      simp; omega
  | @some o y ho =>
  obtain ⟨⟨j, l⟩, ring, s⟩ := o
  obtain ⟨k, hk, m⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some ep)
  obtain ⟨e, me, rfl⟩ := List.mem_map.1 m
  obtain ⟨ab, bm⟩ := mem_pairsOf List.pairwise_lt_range me
  rw [List.mem_range] at hk bm
  simp only [IsApart, pairAt, Prod.mk.injEq] at ho
  obtain ⟨e1, e2, e3, e4⟩ := ho
  have jl : j.val < l.val := by
    rw [e1, e2, getElem!_pos c.all e.2 bm, getElem!_pos c.all e.1 (ab.trans bm)]
    exact List.pairwise_iff_getElem.1 (rising_sorted _) _ _ _ _ ab
  have ln : l.val < C.group.profile.n.val := e2 ▸ rising_lt sn (mem_getElem! bm)
  have r2 : ring.val < 2 := by rw [er] at hk; split at hk <;> omega
  rw [if_neg (by simp), if_neg (by simp)]
  refine .both cut ?_ (by rintro _ _ ⟨_, ⟨⟩, _⟩)
  rintro U cuts ⟨_, ⟨⟩, hU⟩
  rw [← hU]
  refine Tracks.demand fun k => Turns'.pure ?_
  have body (i : Usize) : coordinator.body r.coin (Array.make 2#usize [UScalar.cast .U8 i, UScalar.cast .U8 ring]).to_slice (Std.Array.empty U8).to_slice
      (Std.Array.empty U8).to_slice ⦃ v => bytes v.val = nameBytes 8 c.coin ++ le 1 i.val ++ le 1 ring.val ⦄ :=
    spec_mono (body_spec W _ _ _ _ (by simp [empty_val])) fun v hv => by rw [hv.1, Q.coin, empty_val, ← low_byte, ← low_byte]; simp
  simp only [uncurry_apply_pair, Option.filter_some, decide_true, if_true, Option.elim_some, pairAt, ← e1, ← e2, ← e3] at e4 ⊢
  step with body l as ⟨v0, h0⟩
  step with body j as ⟨v1, h1⟩
  step with bit_spec j (by omega) as ⟨f0, g0⟩
  step with bit_spec l (by omega) as ⟨f1, g1⟩
  have ef : (f0 ||| f1).val = setOf [j.val, l.val] := by simp [g0, g1, setOf]
  have eo : owned (Array.make 2#usize [v0, v1]).to_slice.val =
      [nameBytes 8 c.coin ++ le 1 l.val ++ le 1 ring.val, nameBytes 8 c.coin ++ le 1 j.val ++ le 1 ring.val] := by rw [← h0, ← h1]; simp [owned]
  have := nameBytes_le 8 c.coin
  have k := send_spec (w := .signs { c with cut := U.val } (feud x) j.val l.val ring.val
    (sketchAt (c.all.length - 1) ((gotIn got.val).at j.val) ring.val (e.2 - 1)) (sketchAt (c.all.length - 1) ((gotIn got.val).at l.val) ring.val e.1)) h (by omega) (.After { r with cut := U } (.Signs x (j, l) ring s))
    (f0 ||| f1) letter.SKETCH (Array.make 2#usize [v0, v1]).to_slice ⟨moved U, by rw [e4]; rfl⟩
    ⟨⟨{ hc.1 with picks := ⟨hc.1.picks.1, or_lt_iff.2 ⟨(or_lt_iff.1 hc.1.picks.2.1).1, k⟩, hc.1.picks.2.2⟩ }, hc.2⟩, hx, jl, ln, r2,
      by simp [sketchAt]; split <;> omega, by simp [sketchAt]; split <;> omega, nofun⟩ (ef ▸ setOf_lt (by simp; omega))
    (by rw [lanes_kind.2.2.2.1]; simp [Answered]) (by
      rw [eo, ef]; exact ⟨.inr (card_setOf (by simp; omega) (by simp; omega)).le, by simp; omega⟩)
  rwa [eo, lanes_kind.2.2.2.1, UScalar.val_or, g0, g1] at k

end Refine.FrazilRobust.Proof.Bureau
