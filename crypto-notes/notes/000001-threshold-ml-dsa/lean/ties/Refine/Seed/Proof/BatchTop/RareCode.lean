import Refine.Seed.Proof.BatchTop.RareGame
import Refine.Seed.Proof.SessionTop.RareBack

/-! # The clauses of Meets on the code's machine need a hit -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Seed.Phase (split_catchUp)
open _root_.Refine.Seed.Batch.Proof (Formed Under formed_head body_congr spread_fst read_deal dealing_fst dealing_snd
  digestsOf_map responses_length width_pos)
open _root_.Refine.Seed.BatchTop.Proof.Machine (Good Setting)

section Keys
variable {H : Calls} {γ : Ground} {π : Process} {c c' : session.Carry} (e : c.keys = c'.keys)
include e
theorem postOf_keys : (postOf H st π · c) = (postOf H st π · c') := by
  funext m b k s j; simp only [postOf, e]
theorem inboxAt_keys : (Batch.inboxAt H st π · c) = (Batch.inboxAt H st π · c') := by
  funext m t b k; simp only [Batch.inboxAt, congrFun (postOf_keys e) m]
theorem contexts_keys : (Batch.contexts H st γ π · c) = (Batch.contexts H st γ π · c') := by
  funext m t b s; simp only [Batch.contexts, congrFun (inboxAt_keys e) m]
theorem clashes_keys {m t b} (h : Clashes H st γ π m c t b) : Clashes H st γ π m c' t b := by
  simpa only [Clashes, congrFun (postOf_keys e) m, congrFun (contexts_keys e) m] using h
theorem repeats_keys {m t b} (h : Repeats H st γ π m c t b) : Repeats H st γ π m c' t b := by
  simpa only [Repeats, congrFun (postOf_keys e) m, congrFun (contexts_keys e) m] using h
theorem mimics_keys {m t b} (h : Mimics H st γ π m c t b) : Mimics H st γ π m c' t b := by
  have e1 : Batch.inboxOf H st γ π m c t b = Batch.inboxOf H st γ π m c' t b := by
    simp only [Batch.inboxOf, congrFun (contexts_keys e) m, congrFun (inboxAt_keys e) m]
  have e2 : Batch.trailTo H st γ π m c t b = Batch.trailTo H st γ π m c' t b := by
    funext n; simp only [Batch.trailTo, congrFun (postOf_keys e) m, congrFun (contexts_keys e) m]
  unfold Mimics at h ⊢
  rwa [e1, e2] at h
end Keys

theorem name_plan {H : Calls} {γ : Ground} (a b n : Member F (types st)) :
    nameOf (planOf H st γ a) n = nameOf (planOf H st γ b) n := Batch.Proof.name_width ..
theorem run_width {H : Calls} {γ : Ground} (a w a' w' : ℕ) (n : Member F (types st)) :
    runOf (plan H st γ a w) n = runOf (plan H st γ a' w') n := rfl
theorem run_plan {H : Calls} {γ : Ground} (a b n : Member F (types st)) :
    runOf (planOf H st γ a) n = runOf (planOf H st γ b) n := run_width ..
theorem read_join {H : Calls} {π r l} {x : Log.Message} {u} (e : x.body = u) (h : u.length = 1568 ∧ H.S.kemValid u) :
    (bodyOf H st π r .join l x).1 = .join u := by
  unfold bodyOf
  dsimp only
  rw [e, if_pos h]
theorem join_head (u : List ℕ) :
    [number .join, ([] : List Dig).length] ++ ([] : List Dig).flatMap Log.bytesOf ++ u = [17, 0] ++ u := rfl
theorem join_id (H : Log.Calls) (d : Dig) (j : ℕ) (u : List ℕ) : Log.idOf H d j 17 u [] = H.post d (j % 256) ([17, 0] ++ u) := rfl

variable {L : List (Cell G)} {S : Setting G} (f : S.Fine) (hit : ¬ Hit 0 (valOf S.h S.T S.Nm) L)
  (k : Known S.h S.T S.Nm L S.g) {c : Slice U8} (hb : S.b = Rust.nats c.val)
  (hc : ∀ a ∈ cells S.T S.Nm S.vk S.y S.g (.round S.j c), a ∈ L)
include f hb hc
theorem heads_in : ∀ a ∈ headCells S.h S.Nm S.m S.b S.K, a ∈ L := by
  have := (round_cells hc).2.2.1
  rwa [← hb] at this
theorem code_head {s l x} (hs : Reads S.m s) (hx : S.PA s l = some x) :
    l ∈ S.A ∧ HeadOf S.h S.T S.Nm L s S.m (ctxDig S.Nm (S.K s)) l x :=
  headOf_post (known := fresh S.T S.Nm S.vk S.j S.b S.y S.g ++ S.g.known) f.bytes (hb ▸ short c) (heads_in f hb hc) rfl
    ((Setting.context_digest f hs).trans (ctxDig_eq ..)) hx
include hit
theorem no_clash : ¬ Clashes S.H st (ground G) S.π S.d S.c S.t S.b := by
  rintro ⟨s, hs, -, l, x, hx, -, es, he, u, hu, v, hv, su, sv, ne, e1, e2⟩
  replace hs : S.m.last = some s := hs
  have hl := (code_head f hb hc ⟨s, hs, .inl rfl⟩ hx).1
  obtain ⟨l1, l2⟩ := Finset.mem_sdiff.1 hl
  have one {w} (hw : w ∈ es) (sw : w.sender = l.val) : ∃ a ∈ postCell S.h S.m (ctxDig S.Nm (S.K s)) l.val
      (Log.within S.b w.head), a ∈ L ∧ S.H.S.post (contextOf st (S.KA s)) l.val (Log.within S.b w.head) =
        valOf S.h S.T S.Nm a := by
    obtain ⟨a, ha⟩ := postCell_some (h := S.h) (m := S.m) (ctxDig S.Nm (S.K s)) l.val (u := Log.within S.b w.head) (by
      have := hb ▸ short c
      simp only [Log.within, List.length_drop, List.length_take]; omega)
    refine ⟨a, ha, heads_in f hb hc a (List.mem_flatMap.2 ⟨s, step_mem s, List.mem_filterMap.2 ⟨w, by rw [he]; exact hw, by
      rw [Nat.mod_eq_of_lt (Log.Proof.entries_sender f.bytes he w hw), sw]; exact ha⟩⟩), ?_⟩
    rw [Setting.context_digest f ⟨s, hs, .inl rfl⟩, ctxDig_eq]
    exact (post_eq S.h S.T S.Nm _ S.m _ _ _).trans (by rw [ha]; rfl)
  obtain ⟨a, a1, a2, a3⟩ := one hu su
  obtain ⟨a', b1, b2, b3⟩ := one hv sv
  obtain rfl := cell_inj hit a2 b2 (a3.symm.trans ((e1.trans e2.symm).trans b3))
  exact ne ((postCell_same f.ok.2.1 (Log.Proof.within_lt f.bytes _) (Log.Proof.within_lt f.bytes _) l1 l1 a1 b1).2.2.2 rfl
    (f.good.joined (by rw [hs]; nofun)).2.1 l2)

omit hb hc hit in
theorem body_code {r : Member F (types st)} (hr : r.out = S.m.out) {s} (hs : s.noted) (l x) :
    (bodyOf S.H st S.π r s l x).1 = (bodyOf (reading S.h S.T S.g.known S.m) st S.π (bare S.m) s l x).1 := by
  obtain ⟨ρ, e⟩ := S.H_eq
  exact (bodyOf_plain (Machine.part_nil e) rfl (r' := bare S.m) (fun _ => hr) (fun a => by subst a; cases hs) ..).trans
    (bodyOf_plain (Twins.part_nil ..) rfl (fun _ => rfl) (fun _ => rfl) ..).symm
include k
theorem no_repeat : ¬ Repeats S.H st (ground G) S.π S.d S.c S.t S.b := by
  rintro ⟨s, l, hs, x, hx, x', hx', e, ne⟩
  obtain ⟨n, a1, -, k', a2, a3, a4⟩ := k.noted S.j s l x' hx'
  have rd : Reads S.m s := hs.elim (fun a => ⟨s, a, .inl rfl⟩) fun a => ⟨_, a, .inr (.inr (.inr ⟨rfl, n⟩))⟩
  have nl : S.m.last ≠ none := by rcases hs with a | a <;> exact fun b => by cases (show S.m.last = _ from a).symm.trans b
  obtain ⟨-, b⟩ := code_head f hb hc rd hx
  obtain ⟨d1, d2, d3⟩ := a4.same f.ok.2.1 hit a1 rfl (f.good.joined nl).2.1 b e
  have c8 := (round_cells hc).2.2.2.2.2.2.2 s
  rw [← hb] at c8
  obtain rfl := (a3.inj hit c8 d1).1
  obtain ⟨-, k₀, -, -, un⟩ := (Setting.inv_round f).first s l x' hx'
  refine ne ?_
  show _ = some (S.KA s, _)
  rw [Setting.context_same f rd (by
    by_cases w : s ≠ .deal ∧ s ≠ .state
    · exact .inl w
    have j : S.m.joins.isSome := by
      have : S.d.joins.isSome := by
        rcases not_and_or.1 w with w | w <;> (obtain rfl := not_not.1 w; exact un.1)
      rwa [show S.d.joins = S.m.joins.map joinsDown from rfl, Option.isSome_map] at this
    refine .inr ?_
    split_ifs
    · obtain ⟨J, sn, tw, e, e'⟩ := split_catchUp S.q S.m S.i
      rw [e, show ({ S.m with joins := J, seen := sn, twice := tw } : Member F (τ G)).joins = J from rfl, e' j]; exact j
    · exact j), body_code f rfl n, ← body_congr e d2 d3]
  show (S.m.seen s l).bind (fun y => (S.t.first s l).map _) = _
  rw [a2, show S.t.first s l = some x' from hx']
  rfl

variable (hl : S.m.last = some .reveal)
include hl
omit hit in
/-- What the code's machine has noted in a replay has a head among the cells. -/
theorem replay_head {s l x} (hx : (Batch.trailTo S.H st (ground G) S.π S.d S.c S.t S.b (catchUp S.qA S.d S.iA)).first s l =
    some x) : l ∈ S.A ∧ ∃ k, (catchUp S.qA S.d S.iA).seen s l =
      some (k, (bodyOf S.H st S.π (catchUp S.qA S.d S.iA) s l x).1) ∧
      Under S.H (ground G) (catchUp S.qA S.d S.iA) s k ∧ HeadOf S.h S.T S.Nm L s S.m (contextOf st k) l x := by
  have gr : Grows S.qA S.iA S.d (catchUp S.qA S.d S.iA) := grows_catchUp
  obtain ⟨a1, k₀, a2, -, a3⟩ := ((Setting.inv_round f).catchUp hl f.bytes).first s l x hx
  refine ⟨by rwa [activeOf, gr.out] at a1, k₀, a2, a3, ?_⟩
  simp only [Batch.trailTo] at hx
  rcases w : S.t.first s l with _ | x₀ <;> rw [w] at hx
  · obtain ⟨-, hx⟩ := Option.ite_none_right_eq_some.1 hx
    obtain ⟨-, n, -, a, b1, -⟩ := (gr.new s l _ a2).resolve_left (by
      rw [(Setting.inv_round f).unseen s l w]; nofun)
    obtain ⟨x', -, b1⟩ := Option.map_eq_some_iff.1 b1
    have rd : Reads S.m s := ⟨_, hl, .inr (.inr (.inr ⟨rfl, n⟩))⟩
    rw [show k₀ = S.KA s from (Prod.mk.inj b1).1.symm, Setting.context_digest f rd, ctxDig_eq]
    exact (code_head f hb hc rd hx).2
  · cases hx
    obtain ⟨-, -, -, k', b2, -, b4⟩ := k.noted S.j s l x w
    have : S.d.seen s l = some (ctxDown S.Nm S.m k',
        (bodyOf (reading S.h S.T S.g.known S.m) st S.π (bare S.m) s l x).1) := by
      show (S.m.seen s l).bind (fun y => (S.t.first s l).map _) = _
      rw [b2, w]; rfl
    rw [gr.old s l _ this] at a2
    rwa [← (Prod.mk.inj (Option.some.inj a2)).1, ctxDig_eq]
omit hb hc k in
/-- A noted post with the digest of a formed head among the cells has its context, parts and body. -/
theorem formed_same {s l x d d'} (hA : l ∈ S.A) (hx : HeadOf S.h S.T S.Nm L s S.m d l x) {ds : List Dig} {rest : List ℕ}
    (hd : ds = [] ∨ ds.length = st.n.val ∧ number s ∈ [18, 20, 25]) (hr : ∀ v ∈ rest, v < 256)
    (hq : rest.length < 2 ^ 32) (e : x.id = S.H.S.post d' l.val ([number s, ds.length] ++ ds.flatMap Log.bytesOf ++ rest))
    (hi : ∀ a ∈ postCell S.h S.m d' l.val ([number s, ds.length] ++ ds.flatMap Log.bytesOf ++ rest), a ∈ L) :
    d = d' ∧ x.parts = ds ∧ x.body = rest := by
  have hn := f.ok.2.1.2.1
  have dl : ds.length ≤ 128 := by rcases hd with rfl | hd <;> simp [*]
  obtain ⟨f1, f2, f3, f4⟩ := formed_head st.n.val (number s) ds rest (hd.imp (congrArg _) (·.1))
  obtain ⟨a, ha⟩ := postCell_some (h := S.h) (m := S.m) d' l.val
    (u := [number s, ds.length] ++ ds.flatMap Log.bytesOf ++ rest) (by
      rw [List.length_append, List.length_append, Session.Proof.Params.flat_len (c := 48)
        fun _ _ => Log.Proof.bytesOf_length _]
      simp only [List.length_cons, List.length_nil]; omega)
  refine hx.same (x' := ⟨x.id, ds, rest, [], none, false⟩) f.ok.2.1 hit hA rfl (f.good.joined (by rw [hl]; nofun)).2.1
    ⟨_, ⟨fun v w => ?_, rfl, a, ha, hi a ha, ?_⟩, by rw [if_pos f1, f2, f3],
      by rw [if_pos ⟨f1, hd.symm.imp (·.2) fun z => f2.trans (congrArg _ z)⟩, f2, f4]⟩ rfl
  · rcases List.mem_append.1 w with w | w
    · rcases List.mem_append.1 w with w | w
      · have : number s < 256 := by cases s <;> decide
        simp at w; omega
      · obtain ⟨d, -, w⟩ := List.mem_flatMap.1 w
        exact bytesOf_lt d v w
    · exact hr v w
  · exact e.trans ((post_eq S.h S.T S.Nm _ S.m _ _ _).trans (by rw [ha]; rfl))

omit hit k in
theorem replay_in {l} (hp : l ∈ parties st) :
    let n := catchUp S.q S.m S.i; let sd := seedsIn S.q S.m S.X
    (∀ a ∈ ((sd l).bind fun s => tabCell G (S.Nm (S.m.batch, S.m.out)) l.val
      ([17, 0] ++ ofBlock (keyPair S.q S.tb (nameOf S.q S.m) l s).1)).toList, a ∈ L) ∧
    (∀ a ∈ ((trueDeal S.q S.tb n sd l).bind fun d => postCell S.h S.m (runOf S.q n) l.val (dealHead S.m l d)).toList,
      a ∈ L) ∧ ∀ a ∈ (tabCell G (recorded S.q n) l.val (spreadHead S.h (trueSlices S.q S.tb n sd l))).toList, a ∈ L := by
  have rc : ∀ a ∈ replayCells S.Nm S.y S.m S.i, a ∈ L := by
    have := (round_cells hc).2.2.2.2.2.1
    rwa [← hb] at this
  rw [replayCells, if_pos hl] at rc
  simp only [List.forall_mem_flatMap, List.forall_mem_append] at rc
  exact ⟨(rc l hp).1.1.2, (rc l hp).1.2, (rc l hp).2⟩
omit hit k hb hc in
theorem joins_up (a : (catchUp S.qA S.d S.iA).joins.isSome) : (catchUp S.q S.m S.i).joins.isSome := by
  rw [Setting.catchUp_seen f hl] at a
  exact Option.isSome_map.symm.trans a

theorem mimic_join {l s} (hsd : seedsIn S.qA S.d S.XA l = some s) (df : Differs st (catchUp S.qA S.d S.iA)
    (Batch.trailTo S.H st (ground G) S.π S.d S.c S.t S.b (catchUp S.qA S.d S.iA)) .join l
    (Log.idOf S.H.S.toCalls (nameOf S.qA (catchUp S.qA S.d S.iA)) l.val 17
      (keyPair S.qA (tables S.H st) (nameOf S.qA (catchUp S.qA S.d S.iA)) l s).1 [])
    (.name (nameOf S.qA (catchUp S.qA S.d S.iA)), .join (keyPair S.qA (tables S.H st) (nameOf S.qA (catchUp S.qA S.d S.iA)) l s).1)) :
    False := by
  have hs := f.ok.2.1
  have pl := Session.Proof.parties_length (st := st)
  obtain ⟨ρ, eH⟩ := S.H_eq
  have gr : Grows S.qA S.iA S.d (catchUp S.qA S.d S.iA) := grows_catchUp
  obtain ⟨x, hx, e, ne⟩ := df
  obtain ⟨hA, k', a1, a2, a3⟩ := replay_head f k hb hc hl hx
  have rc := replay_in f hb hc hl (party (Finset.mem_sdiff.1 hA).1)
  have lt := ((Batch.Proof.mem_committee' hs.2.1).1 (Finset.mem_sdiff.1 hA).1).2.trans hs.2.1
  have en : nameOf S.qA (catchUp S.qA S.d S.iA) = S.Nm (S.m.batch, S.m.out) := by
    rw [nameOf, gr.batch, gr.out]; exact Machine.name_is eH f.ok _ f.good.out.2
  have ek := Setting.trueKey_down f hl l s
  obtain ⟨-, -, b⟩ := formed_same f hit hl hA a3 (ds := []) (.inl rfl) (rest := ofBlock
    (keyPair S.q S.tb (nameOf S.q S.m) l s).1) (SessionTop.Proof.Cells.Back.ofBlock_lt _)
    (by rw [SessionTop.Proof.Cells.Back.ofBlock_length]; norm_num) (d' := S.Nm (S.m.batch, S.m.out))
    (by rw [e, join_id, join_head, Nat.mod_eq_of_lt (by omega), ek, en]) fun a ha => rc.1 a (by
      rw [join_head, postCell_tab (by simp)] at ha
      rw [← Setting.seeds_down f hl, show seedsIn S.qA S.d S.XA l = some s from hsd, Option.bind_some]
      exact Option.mem_toList.2 ha)
  refine ne ?_
  rw [a1, show k' = _ from a2, name_plan _ S.d, read_join (H := S.H) (b.trans ek.symm) (f.ok.2.2.2.2.1.1 _)]

theorem mimic_deal (ap : S.Apart) {l d}
    (hd : trueDeal S.qA (tables S.H st) (catchUp S.qA S.d S.iA) (seedsIn S.qA S.d S.XA) l = some d)
    (df : Differs st (catchUp S.qA S.d S.iA) (Batch.trailTo S.H st (ground G) S.π S.d S.c S.t S.b (catchUp S.qA S.d S.iA)) .deal l
      (S.qA.id (runOf S.qA (catchUp S.qA S.d S.iA)) l d) (.run (runOf S.qA (catchUp S.qA S.d S.iA)), .deal d)) : False := by
  have hs := f.ok.2.1
  have pl := Session.Proof.parties_length (st := st)
  obtain ⟨ρ, eH⟩ := S.H_eq
  have gr : Grows S.qA S.iA S.d (catchUp S.qA S.d S.iA) := grows_catchUp
  obtain ⟨x, hx, e, ne⟩ := df
  obtain ⟨hA, k', a1, a2, a3⟩ := replay_head f k hb hc hl hx
  have rc := replay_in f hb hc hl (party (Finset.mem_sdiff.1 hA).1)
  have gq : Grows S.q S.i S.m (catchUp S.q S.m S.i) := grows_catchUp
  have cs := Setting.catchUp_seen f hl
  have hj := joins_up f hl a2.1
  obtain ⟨r1, r2⟩ := Setting.run_dn f gq.batch gq.out (Setting.catchUp_joined f hl)
  have er : runOf S.qA (catchUp S.qA S.d S.iA) = (runOf S.q (catchUp S.q S.m S.i), S.A) := by
    rw [cs]; exact Prod.ext r1 (r2 hj)
  have ed := (Setting.trueDeal_down f ap hl hj hA).symm.trans hd
  have ea : activeOf st (catchUp S.qA S.d S.iA) = S.A := by rw [activeOf, gr.out]; rfl
  obtain ⟨-, b1, b2⟩ := formed_same f hit hl hA a3 (ds := (parties st).map d.1) (.inr ⟨by rw [List.length_map, pl], by decide⟩)
    (rest := packF (responses (st := st) S.A l d).flatten) (SessionTop.Proof.Cells.Back.packF_lt _)
    (by rw [Session.Proof.packF_length, responses_length, packedLen]; have := hs.2.1; have := hs.2.2.1; omega)
    (d' := runOf S.q (catchUp S.q S.m S.i)) (by rw [e, er, List.length_map, pl, List.flatMap_map]; rfl)
    fun a ha => rc.2.1 a (by
      rw [List.length_map, pl, List.flatMap_map] at ha
      rw [ed, Option.bind_some]
      exact Option.mem_toList.2 ha)
  refine ne ?_
  obtain ⟨sd, -, rfl⟩ := Option.map_eq_some_iff.1 hd
  have fa : (frameOf S.qA (catchUp S.qA S.d S.iA)).active = S.A := (Batch.Proof.active_eq ..).trans ea
  rw [a1, a2.2, run_plan _ S.d, read_deal hs _ (dealing_fst sd (by rw [fa]; exact Setting.many f (by rw [hl]; nofun)) l)
    (by rw [ea, ← fa]; exact dealing_snd sd l) x b1 (by rw [ea]; exact b2)]
  rfl

theorem mimic_spread (ap : S.Apart) {l} (df : Differs st (catchUp S.qA S.d S.iA)
    (Batch.trailTo S.H st (ground G) S.π S.d S.c S.t S.b (catchUp S.qA S.d S.iA)) .spread l
    (spreadId S.H st (recorded S.qA (catchUp S.qA S.d S.iA)) l fun r =>
      S.qA.slice (trueSlices S.qA (tables S.H st) (catchUp S.qA S.d S.iA) (seedsIn S.qA S.d S.XA) l r))
    (.counted (recorded S.qA (catchUp S.qA S.d S.iA)), .spread fun r =>
      S.qA.slice (trueSlices S.qA (tables S.H st) (catchUp S.qA S.d S.iA) (seedsIn S.qA S.d S.XA) l r))) : False := by
  have hs := f.ok.2.1
  have pl := Session.Proof.parties_length (st := st)
  obtain ⟨ρ, eH⟩ := S.H_eq
  have gr : Grows S.qA S.iA S.d (catchUp S.qA S.d S.iA) := grows_catchUp
  obtain ⟨x, hx, e, ne⟩ := df
  obtain ⟨hA, k', a1, a2, a3⟩ := replay_head f k hb hc hl hx
  have rc := replay_in f hb hc hl (party (Finset.mem_sdiff.1 hA).1)
  have hj := joins_up f hl a2.1
  obtain ⟨-, d', rfl⟩ := a2
  have w : S.d.went = false := by rw [(Setting.inv_round f).went, Batch.Proof.last_some (m := S.d) hl]; rfl
  have w' : S.m.went = false := w
  have eq : ∀ z, S.qA.slice z = .inl (z.elim (S.h (.part none)) fun z => S.h (.slice (some z))) := fun z => by
    show Sum.inl (S.H.S.part (sliceBytes (if S.d.went then _ else _) z)) = _
    rw [w, if_neg nofun]
    rcases z with _ | z
    · exact congrArg _ (Machine.part_nil eH)
    · exact congrArg _ (Machine.slice_is eH f.ok (by rw [hl]; exact ⟨nofun, nofun⟩) (by rw [w']; rfl)
        (width_pos f.ok.2.2.1) (fun _ => w') fun c hc => absurd c.isLt (not_lt.2 hc))
  simp only [eq, Setting.trueSlices_down f ap hl hj, Setting.recorded_down f hl] at e ne
  generalize hg : (fun r => (trueSlices S.q S.tb (catchUp S.q S.m S.i) (seedsIn S.q S.m S.X) l r).elim
    (S.h (.part none)) fun z => S.h (.slice (some z))) = u
  have hu := congrFun hg
  simp only [hu] at e ne
  have u0 : ∀ r ∉ parties st, u r = S.H.S.part [] := fun r n => by
    rw [← hu, Machine.part_nil eH]
    rcases t : trueSlices S.q S.tb (catchUp S.q S.m S.i) (seedsIn S.q S.m S.X) l r with _ | z
    · rfl
    · exact absurd (party (Finset.mem_sdiff.1 (mem_active.1 (trueSlices_active t))).1) n
  obtain ⟨b0, b1, b2⟩ := formed_same f hit hl hA a3 (ds := (parties st).map u) (.inr ⟨by rw [List.length_map, pl], by decide⟩)
    (rest := []) nofun (by norm_num) (d' := recorded S.q (catchUp S.q S.m S.i))
    (by rw [e, List.length_map, pl, List.flatMap_map, List.append_nil]; rfl) fun a ha => rc.2.2 a (by
      rw [postCell_tab (by simp [number]), List.length_map, pl, List.flatMap_map, List.append_nil, ← hg] at ha
      exact Option.mem_toList.2 ha)
  refine ne ?_
  rw [a1, show d' = _ from b0, spread_fst (by rw [b1, List.length_map, pl]), b1, b2, digestsOf_map hs u0]
  simp

theorem no_mimic (ap : S.Apart) : ¬ Mimics S.H st (ground G) S.π S.d S.c S.t S.b := by
  rintro ⟨l, ⟨s, hs, a⟩ | ⟨d, hd, a⟩ | a⟩
  exacts [mimic_join f hit k hb hc hl hs a, mimic_deal f hit k hb hc hl ap hd a, mimic_spread f hit k hb hc hl ap a]

end Refine.Seed.BatchTop.Proof.Cells
