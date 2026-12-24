import Refine.Seed.Proof.Batch.Dealt

/-! # The statement on the dealings -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}
variable [varve_keys.Ext] {id : setup.Identity} {k : ext.SigningKey} {b : Slice U8} {ps : Slice log.Post}

theorem postOf_bytes {b : List ℕ} (hb : ∀ y ∈ b, y < 256) {k s j y} (h : postOf H st π m c b k s j = some y) :
    ∀ z ∈ y.part, ∀ u ∈ z, u < 256 := by
  intro z hz u hu
  unfold postOf at h
  split_ifs at h with a
  obtain ⟨x0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨ps, -, h1⟩ := Option.bind_eq_some_iff.1 h0
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h1
  have : z ∈ p.part.map (Log.within b) := by
    revert hz; split <;> exact id
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 this
  exact hb u (List.mem_of_mem_take (List.mem_of_mem_drop hu))

section Receive
open _root_.Seed.Phase (receive sharing checked)

/-- A held post as the code keeps it. -/
def viewB (q : _root_.Seed.Phase.Plan F (types st)) (A : Finset F) (run : Dig × Finset F)
    (y : F × _root_.Seed.Phase.Dealing F (types st) × Option (Bool → Places st → F)) : HeldV :=
  (y.1.val, q.id run y.1 y.2.1, (parties st).map y.2.1.1, (responses A y.1 y.2.1).map residues,
    y.2.2.map (sharesList st #A), 0, [])
/-- The verdict that the machine's reception gives. -/
def verdB (z : _root_.Seed.Phase.Dealing F (types st) × Option (Bool → Places st → F) × Bool) : ℕ :=
  if z.2.2 then (if z.2.1.isSome then 1 else 2) else 0
/-- The sums that a body gives. -/
def smB (st : setup.Setup) (b : List ℕ) : Option (List (List ℕ)) :=
  (unpackF b ((3 * st.f.val + 1) * 36)).map fun l => (chunks l (3 * st.f.val + 1)).map residues

variable (H st γ π c m) in
/-- The member's points of a part of the dealer h.1, as the machine checks them. -/
noncomputable def rcB (b : List ℕ) (h : HeldV) (p : List ℕ) : Option (List (List ℕ)) :=
  match heard H st γ π c m b .deal (h.1 : F) with
  | some (.deal d, _, _) => ((partOf st #(activeOf st m) (fun κ => (π.me : F) ∈ shownAt st (activeOf st m) (h.1 : F) κ) p).bind
      (checked (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (h.1 : F) d (π.me : F)
        (seedOf (planOf H st γ m) (env H st π) m))).map (sharesList st #(activeOf st m))
  | _ => none

theorem received_b [varve_keys.Ext] (w : World H st γ π c m t r) (hl : m.last = some .deal) {b : List ℕ} (hb : ∀ y ∈ b, y < 256)
    (hfit : Session.Proof.Fits H.S π.me (postOf H st π m c b (context (planOf H st γ m) m .deal) .deal)) {i : F}
    (hi : i ∈ activeOf st m) :
    receivedV st.n.val π.me (sharesList st #(activeOf st m) fun κ => (sharing (planOf H st γ m) (tables H st)
        (frameOf (planOf H st γ m) m) (π.me : F) (seedOf (planOf H st γ m) (env H st π) m) κ (π.me : F)).1) (smB st)
      (rcB H st γ π c m b) (postOf H st π m c b (context (planOf H st γ m) m .deal) .deal) i.val =
    (receive (planOf H st γ m) (tables H st) (env H st π) m (heard H st γ π c m b) i).map fun z =>
      (viewB (planOf H st γ m) (activeOf st m) (runOf (planOf H st γ m) m) (i, z.1, z.2.1), verdB z) := by
  have hs := w.ok
  have hn := hs.2.1
  have hA := w.many
  have mv := w.me_val
  have iv : ((i.val : ℕ) : F) = i := cast_val i
  have hp : t.posted = some .deal := (w.inv.posted (by rw [hl]; nofun)).trans hl
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (w.inv.framed (.inl hp))
  have jd := w.inv.joins J hJ
  generalize hX : postOf H st π m c b (context (planOf H st γ m) m .deal) .deal = X at hfit
  unfold receivedV holdV receive
  rw [iv, if_neg (by rw [active_planOf]; exact not_not.2 hi)]
  have hh : heard H st γ π c m b .deal i = (X i).map (bodyOf H st π m .deal i) := by rw [← hX]; rfl
  rw [hh]
  rcases e : X i with _ | y
  · rfl
  simp only [Option.bind_some, Option.map_some]
  by_cases c1 : y.parts.length = st.n.val
  swap
  · rw [if_neg c1]
    simp only [bodyOf, if_neg c1]
    rfl
  rw [if_pos c1]
  rcases eu : unpackF y.body ((3 * st.f.val + 1) * 36) with _ | l
  · simp only [smB, eu, Option.map_none]
    simp only [bodyOf, if_pos c1, eu]
    rfl
  obtain ⟨-, ll, -⟩ := unpackF_some eu
  generalize hd : ((digestsOf H st y.parts, sumsOf st (activeOf st m) i l) : _root_.Seed.Phase.Dealing F (types st)) = d
  have hb' : bodyOf H st π m .deal i y = (.deal d, y.part.elim (if d.1 π.me = H.S.part [] then some ([0], fun _ => none)
      else none) (partOf st #(activeOf st m) fun κ => (π.me : F) ∈ shownAt st (activeOf st m) i κ), none) := by
    rw [← hd]; simp only [bodyOf, if_pos c1, eu]; rfl
  have hr : (runOf (planOf H st γ m) m).2 = activeOf st m := by
    simp only [runOf, _root_.Seed.Phase.Frame.run, frameOf, hJ, Option.getD_some]; exact run_members hA jd _ _ _
  have e' : postOf H st π m c b (context (planOf H st γ m) m .deal) .deal i = some y := by rw [hX]; exact e
  have idd : (planOf H st γ m).id (runOf (planOf H st γ m) m) i d = y.id :=
    (noted_deal hs hA hi (postOf_noted hb e').2 hr (by rw [hb']) _ _).symm
  have pd : (parties st).map d.1 = y.parts := by rw [← hd]; exact map_digestsOf hs c1
  have rd : responses (activeOf st m) i d = chunks l (3 * st.f.val + 1) := by
    rw [← hd]; exact responses_sumsOf hs hA hi _ ll
  rw [hb']
  simp only [smB, eu, Option.map_some]
  have vw : ∀ sh, viewB (planOf H st γ m) (activeOf st m) (runOf (planOf H st γ m) m) (i, d, sh) =
      (i.val, y.id, y.parts, (chunks l (3 * st.f.val + 1)).map residues, sh.map (sharesList st #(activeOf st m)), 0, []) := by
    intro sh; simp only [viewB, idd, pd, rd]
  by_cases c2 : i = (π.me : F)
  · have c3 : i.val = π.me := by rw [c2, mv]
    rw [if_pos c3, if_pos (show i = (env H st π).me from c2)]
    simp only [Option.map_some, verdB, Option.isSome_some, if_true, vw]
    rw [c2]; rfl
  have c3 : i.val ≠ π.me := fun k => c2 (by rw [← k, cast_val])
  rw [if_neg c3, if_neg (show ¬ i = (env H st π).me from c2)]
  have pme : (π.me : F) ∈ parties st := (Session.Proof.mem_parties hn).2 (by rw [← committee_eq hn]; exact active_sub m w.mine)
  have dme : d.1 (π.me : F) = y.parts.getD (π.me - 1) (H.S.part []) := by
    rw [← hd]; show Session.digestsOf H.S st y.parts _ = _; rw [Session.digestsOf, if_pos pme, mv]
  have qp : ∀ z, (planOf H st γ m).part z = H.S.part (partBytes #(activeOf st m) z) := fun _ => rfl
  rcases ep : y.part with _ | p
  · have ne : ¬ (planOf H st γ m).part (if d.1 π.me = H.S.part [] then some ([0], fun _ => none) else none) =
        d.1 (env H st π).me := by
      rw [qp, show (env H st π).me = (π.me : F) from rfl]
      split
      · rename_i k; rw [k]; exact fun a => w.ready.2.2.2.2.2.1 (a.symm.trans (by rfl))
      · rename_i k; exact fun a => k a.symm
    have ne' : ¬ (planOf H st γ m).part (Option.elim none (if d.1 π.me = H.S.part [] then some ([0], fun _ => none) else none)
        (partOf st #(activeOf st m) fun κ => (π.me : F) ∈ shownAt st (activeOf st m) i κ)) = d.1 (env H st π).me := ne
    rw [ite_cond_eq_false _ _ (eq_false ne')]
    simp only [Option.map_some, vw, verdB, Bool.false_eq_true, if_false]
    rfl
  have pb := postOf_bytes hb e' p (by rw [ep]; rfl)
  have fp : y.parts[π.me - 1]? = some (H.S.part p) := hfit i y e p (by rw [ep]; rfl)
  have eq1 : (planOf H st γ m).part (partOf st #(activeOf st m) (fun κ => (π.me : F) ∈ shownAt st (activeOf st m) i κ) p) =
      d.1 (env H st π).me := by
    rw [qp, partBytes_partOf _ _ pb, show (env H st π).me = (π.me : F) from rfl, dme, List.getD_eq_getElem?_getD, fp]; rfl
  have eq1' : (planOf H st γ m).part (Option.elim (some p) (if d.1 π.me = H.S.part [] then some ([0], fun _ => none) else none)
      (partOf st #(activeOf st m) fun κ => (π.me : F) ∈ shownAt st (activeOf st m) i κ)) = d.1 (env H st π).me := eq1
  rw [ite_cond_eq_true _ _ (eq_true eq1')]
  have hr2 : heard H st γ π c m b .deal i = some (.deal d,
      partOf st #(activeOf st m) (fun κ => (π.me : F) ∈ shownAt st (activeOf st m) i κ) p, none) := by
    rw [hh, e, Option.map_some, hb', ep]; rfl
  simp only [Option.map_some, vw, verdB, if_true, rcB, hr2, withShares, iv, Option.isSome_map, Option.elim]
  rfl
end Receive

theorem state_step (w : World H st γ π c m t r) (hk : signer H st π = some k) (hl : m.last = some .deal)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .deal) .deal)) :
    varve_keys.batch.Member.state r id ps b ⦃ o => Session.Proof.Fits H.S π.me
      (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .deal) .deal) →
      Outcome H st γ π c t r id k
      (_root_.Seed.Phase.state (planOf H st γ m) (tables H st) (env H st π) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  have hs := w.ok
  have hn := hs.2.1
  have n0 : last st m = 18 := last_some hl
  obtain ⟨H', run0, step0, keys0, hR⟩ := h.reads
  have hp : t.posted = some .deal := (w.inv.posted (by rw [hl]; nofun)).trans hl
  obtain ⟨fr, efr, hf⟩ := w.frame.2 (w.inv.framed (.inl hp))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    a25, a26⟩ := w.holds
  rw [hp, if_pos rfl] at a11
  rw [hp, if_neg (by simp)] at a12
  generalize hX : postOf H st π m c (nats b.val) (context (planOf H st γ m) m .deal) .deal = X at h hR
  unfold varve_keys.batch.Member.state
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  show (do let z ← count.kem_seed r.seed; _) ⦃ _ ⦄
  (try dsimp only); refine spec_bind (kem_seed_is w (by omega)) ?_; rintro z hz
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (CallsAre.kemExpanded_is w.S _) ?_; rintro dk hdk
  rw [hz] at hdk
  rw [efr]
  simp only [core.option.Option.as_ref, varve_keys.batch.need, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  try simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  have hA := w.many
  have mem := hf.members
  have hm : ∀ j ∈ fr.members.val, j.val < 256 := fun j hj => by
    have : j.val ∈ numbers (activeOf st m) := by rw [← mem]; exact List.mem_map_of_mem hj
    have := Session.Proof.numbers_range hn (committee_eq hn ▸ active_sub m) _ this; omega
  have hnd : fr.members.val.Nodup :=
    List.Nodup.of_map (fun x : U16 => x.val) (show (nats fr.members.val).Nodup by
      rw [show nats fr.members.val = _ from mem]; exact (Session.Proof.numbers_rise _).imp ne_of_lt)
  refine spec_bind (receive_spec fr r.me _ r.own ps b (hR.came hn) hm hnd (smB st) (rcB H st γ π c m (nats b.val))
    (fun s => sums_model (hr := w.ready) hf s) ?_) ?_
  · intro x s k1 k2 k3 k4
    have hi : x.dealer.val ∈ numbers (activeOf st m) := by rw [← mem]; exact List.mem_map_of_mem k1
    have hj : r.me.val ∈ numbers (activeOf st m) := by
      rw [w.me.1]; exact (Session.Proof.mem_numbers (by have := w.me; omega)).2 w.mine
    obtain ⟨y, ey, k3⟩ := Option.bind_eq_some_iff.1 k3
    split_ifs at k3 with c1
    obtain ⟨sm, esm, k3⟩ := Option.map_eq_some_iff.1 k3
    obtain ⟨l, el, rfl⟩ := Option.map_eq_some_iff.1 esm
    have ll := (unpackF_some el).2.1
    have c1' : y.parts.length = st.n.val := by rw [c1, hf.n]
    have ptv : ((x.dealer.val : ℕ) : F) = pt x.dealer := rfl
    have iA : pt x.dealer ∈ activeOf st m := (Session.Proof.mem_numbers (by
      have := Session.Proof.numbers_range hn (committee_eq hn ▸ active_sub m) _ hi; omega)).1 hi
    simp only [heldV, Prod.mk.injEq] at k3
    obtain ⟨-, -, kp, ks, -⟩ := k3
    refine spec_mono (receive_model (hH := w.calls) (hr := w.ready) hf x.dealer r.me hi hj
      (digestsOf H st y.parts, sumsOf st (activeOf st m) (pt x.dealer) l) _ _ _ s (seedOf (planOf H st γ m) (env H st π) m)
      (by rw [deref_eq, slice_val, ← kp]; exact (map_digestsOf hs c1').symm)
      (by rw [deref_eq, slice_val, Are, ← ks, responses_sumsOf hs hA iA _ ll])
      (by rw [slice_val, w.me.1, hdk]; simp only [tables, w.me_val])) fun o ho => ho.trans ?_
    have hh : heard H st γ π c m (nats b.val) .deal (pt x.dealer) = some (.deal (digestsOf H st y.parts,
        sumsOf st (activeOf st m) (pt x.dealer) l), y.part.elim (if digestsOf H st y.parts π.me = H.S.part [] then
        some ([0], fun _ => none) else none) (partOf st #(activeOf st m) fun κ => (π.me : F) ∈ shownAt st
          (activeOf st m) (pt x.dealer) κ), none) := by
      show (postOf H st π m c (nats b.val) _ _ _).map _ = _
      rw [hX, ← ptv, ey, Option.map_some]
      simp only [bodyOf, if_pos c1', el]; rfl
    simp only [rcB, heldV, ptv, hh, w.pt_me]
  rintro ⟨held, stm⟩ ⟨g1, g2⟩
  dsimp only at g1 g2 ⊢
  have lm : fr.members.val.length = #(activeOf st m) := by
    rw [← Session.Proof.numbers_length, ← mem, Session.words, Rust.nats_length]
  have ls : stm.val.length ≤ 2 ^ 50 := by
    have := congrArg List.length g2
    rw [Rust.nats_length, List.length_flatMap] at this
    simp only [entryV_length, List.map_const', List.sum_replicate, Rust.nats_length, smul_eq_mul] at this
    have := hA.sizes hs
    omega
  have sg : r.signer = some k := by rw [a24, if_pos (by omega), hk]
  have ho : r.hedge.owner.val < 256 := by
    have := congrArg (·.2.1) a9; simp only [sourceOf] at this; have := w.me; omega
  by_cases fit : Session.Proof.Fits H.S π.me X
  swap
  · exact spec_mono (bpost_spec w.S w.laws w.big _ id .State r.context _ _ k ho (fun _ => sg) (by
      obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 hk
      exact w.laws.2.2.2.2.1 _ y e1) nofun ls
      (by simp [Std.Array.empty]) (by simp [Std.Array.empty])) fun _ _ c => absurd c fit
  have R : ∀ i ∈ rising (activeOf st m), receivedV fr.n.val r.me.val (sharesV r.own) (smB st)
      (rcB H st γ π c m (nats b.val)) X i.val = (_root_.Seed.Phase.receive (planOf H st γ m) (tables H st) (env H st π) m
        (heard H st γ π c m (nats b.val)) i).map fun z =>
        (viewB (planOf H st γ m) (activeOf st m) (runOf (planOf H st γ m) m) (i, z.1, z.2.1), verdB z) := fun i hi => by
    rw [hf.n, w.me.1, show sharesV r.own = _ from a11, ← hX]
    exact received_b w hl (nats_lt _) (by rw [hX]; exact fit) (Session.Proof.mem_rising.1 hi)
  rw [show nats fr.members.val = numbers (activeOf st m) from mem, numbers] at g1 g2
  rw [List.filterMap_map, List.filterMap_congr fun i hi => by rw [Function.comp, R i hi]] at g1
  rw [List.flatMap_map, List.flatMap_congr fun i hi => by rw [R i hi]] at g2
  generalize hrc : _root_.Seed.Phase.receive (planOf H st γ m) (tables H st) (env H st π) m
    (heard H st γ π c m (nats b.val)) = rcv at g1 g2
  unfold _root_.Seed.Phase.state
  rw [hrc]
  generalize hm2 : ({ m with held := fun i => (rcv i).map (·.1), shares := fun i => (rcv i).bind (·.2.1) } :
    Member F (types st)) = m2
  refine spec_mono (w.post hk id { m2 with last := some .state } (context (planOf H st γ m) m2 .state,
    .state (fun i => (rcv i).bind fun z => if z.2.2 then some (z.2.1.isSome, (planOf H st γ m).id
      (runOf (planOf H st γ m) m) i z.1) else none), fun _ => none, fun _ => none) _ .State r.context stm.slice
    (Std.Array.empty _).to_slice (by rw [← hm2]; exact ⟨rfl, rfl⟩) rfl rfl rfl (.inr (by omega)) rfl ?_ ?_
    (by simp [Std.Array.empty, partsBytes]) (by rw [slice_val]; exact ls) (by simp [Std.Array.empty])) ?_
  · rw [a3, hl, ← hm2]; rfl
  · rw [slice_val, g2]
    unfold bodyBytes
    rw [show activeOf st { m2 with last := some .state } = activeOf st m by rw [← hm2]; rfl]
    refine List.flatMap_congr fun i _ => ?_
    dsimp only
    rcases e : rcv i with _ | ⟨d, sh, came⟩
    · simp [entryV]
    · cases came <;> cases sh <;> simp [entryV, verdB, viewB]
  rintro o ⟨e1, e2⟩ -
  refine ⟨?_, e2⟩
  rw [e1]
  subst hm2
  have n1' : ∀ x : Member F (types st), x.last = some .state → last st x = 19 := fun x h => by rw [last, h]; rfl
  have hv0 := w.inv.unvalued (by omega)
  rw [n0] at a8 a16 a17 a22 a23 a24 a26
  simp only [after, if_neg (show ¬ some Step.state = some Step.reveal from nofun)]
  refine ⟨a1, rfl, by rw [a3, hl]; rfl, a4, a5, a6, a7, by rw [n1' _ rfl]; exact a8, a9, efr ▸ a10, by simp [alloc.vec.Vec.new],
    ?_, by rw [a13, if_neg (by simp [hv0]), if_neg (by simp [hv0])]; rfl,
    by simp [a14, hv0], a15, by rw [n1' _ rfl]; exact a16, by rw [n1' _ rfl]; exact a17, a18, a19, a20, a21, by rw [n1' _ rfl]; exact a22,
    by rw [n1' _ rfl]; exact a23, by rw [n1' _ rfl]; exact a24, a25, by rw [n1' _ rfl]; exact a26⟩
  rw [if_pos rfl, show held.val.map (fun x => (x.dealer.val, dig x.id, x.parts.val.map dig, x.sums.val.map Session.words,
    x.shares.map (·.val.map (Session.words ·.val)), x.passed.val, Session.words x.complaints)) = held.val.map heldV from rfl,
    g1, present, List.map_filterMap]
  refine List.filterMap_congr fun j _ => ?_
  dsimp only
  rcases e : rcv j with _ | z
  · rfl
  · simp only [Option.map_some, e, Option.bind_some]; rfl

end Refine.Seed.Batch.Proof
