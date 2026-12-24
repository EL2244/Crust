import Refine.MoulinMajorityFull.Proof.LinkFormStep
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def listedOf (fs : List wire.Field) (dt : List (alloc.vec.Vec U8)) (t : MoulinMajority.Task G) (seat : Party G) (game : List (MoulinMajority.Field G)) :
    List (ℕ × List U8) :=
  ((List.range fs.length).filter fun i =>
      (∃ f, game[i]? = some f ∧ seat ∈ f.senders t) ∧ ∃ c, fs[i]? = some c ∧ (c.kind.val = 0 ∨ c.kind.val = 2)).map
    fun i => (i, (dt.getD i (alloc.vec.Vec.new U8)).val)

structure FormFits (fs : alloc.vec.Vec wire.Field) (H : Here G) (step : Step) : Prop where
  (small : 32 * (allParties H.l.task).length ≤ Usize.max)
  (vecs : ∀ c ∈ fs.val, (allParties H.l.task).length * (c.entry.val.length + c.other_entry.val.length + 33) ≤ Usize.max)
  (octets : ∀ f ∈ (H.staged step).l.fields, (∀ s, f ≠ .octets s) ∨ H.l.task.receivers = ∅)
  (total : 8 * ((H.staged step).l.fields.map fun f => if H.l.party ∈ f.senders H.l.task then
    entrySize (H.staged step).l H.l.party f + 32 * tagCount H.l.task H.l.party f else 0).sum ≤ Usize.max)

omit X in
theorem form_flatten_pieces {α : Type} (p : α → Prop) [DecidablePred p] (g : α → Bytes) :
    ∀ (fs' : List α) (chs : List (List U8)), chs.length = fs'.length →
      (∀ k (h1 : k < chs.length) (h2 : k < fs'.length), (p fs'[k] → bytes chs[k] = g fs'[k]) ∧ (¬ p fs'[k] → chs[k] = [])) →
      bytes chs.flatten = (fs'.filter p).flatMap g
  | [], [], _, _ => rfl
  | f :: fs', ch :: chs, hl, h => by
    have h0 := h 0 (by simp) (by simp)
    have ih := form_flatten_pieces p g fs' chs (by simpa using hl) fun k h1 h2 => h (k + 1) (by simpa using h1) (by simpa using h2)
    simp only [List.getElem_cons_zero] at h0
    rw [List.flatten_cons, show bytes (ch ++ chs.flatten) = bytes ch ++ bytes chs.flatten by simp [bytes], ih]
    by_cases hp : p f
    · rw [List.filter_cons_of_pos (by simpa using hp), List.flatMap_cons, h0.1 hp]
    · rw [List.filter_cons_of_neg (by simpa using hp), h0.2 hp]; simp [bytes]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem Link.form_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : RoundC X.toTables fs dt H b echo lists spread step)
    (hfit : FormFits fs H step) :
    x.form (alloc.vec.Vec.deref fs) dt ⦃ r => Yields X.toTables ((H.staged step).message b) (bytes r.1.val) ∧
      r.2.val.map (fun y => (y.1.val, y.2.val)) = listedOf fs.val dt.val H.l.task H.l.party (codeFields (H.staged step).l.fields) ⦄ := by
  obtain ⟨kept, hall⟩ := hF.fields
  have hnl : (codeFields (H.staged step).l.fields).length = fs.val.length := hall.length_eq.symm
  have hc := hx.group
  have hpl := hx.place
  rw [partyOfPlace, List.getElem?_eq_some_iff] at hpl
  obtain ⟨hp, hps⟩ := hpl
  have hps' : (allParties H.l.task)[x.place.val]'hp = H.l.party := hps
  have hmode : x.mode = link.REPLAYS ↔ H.bare = true := by
    have e := hx.mode
    unfold modeOf at e
    constructor
    · intro h; rw [h] at e; by_contra hb; simp only [link.REPLAYS] at e; split_ifs at e <;> simp_all
    · intro h; rw [if_pos h] at e; simp only [link.REPLAYS]; scalar_tac
  have hdv : (alloc.vec.Vec.deref fs).val = fs.val := by simp [alloc.vec.Vec.deref]
  let lenK : ℕ → ℕ := fun k => match (codeFields (H.staged step).l.fields)[k]? with
    | some f => chunkLen (H.staged step).l H.l.party H.bare f | none => 0
  have hfield : ∀ k (hk : k < fs.val.length), ∃ f, (codeFields (H.staged step).l.fields)[k]? = some f ∧
      FieldIs H.l.task H.l.n kept (fs.val[k]) f := fun k hk =>
    ⟨_, List.getElem?_eq_getElem (hnl ▸ hk), hall.get hk (hnl ▸ hk)⟩
  have hlenK : (List.range fs.val.length).map lenK = (codeFields (H.staged step).l.fields).map (chunkLen (H.staged step).l H.l.party H.bare) := by
    refine List.ext_getElem (by simp [hnl]) fun k h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, lenK]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
  have hsum0 : ((List.range fs.val.length).map lenK).sum ≤ Usize.max := by
    rw [hlenK]
    refine le_trans ?_ (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hfit.total)
    refine le_trans (((codeFields_sub _).map _).sum_le_sum fun _ _ => Nat.zero_le _) (List.sum_le_sum fun f _ => ?_)
    unfold chunkLen; split_ifs <;> simp_all
  unfold link.Link.form
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (form_loop0_sum x x.mode (alloc.vec.Vec.deref fs) x.quorum.val ((List.range fs.val.length).map lenK)
    (by simp [hdv]) hsum0 fun k hk => ?_) fun length hlen => ?_
  · rw [hdv] at hk
    obtain ⟨f, hf, hfi⟩ := hfield k.val hk
    have e : ((List.range fs.val.length).map lenK)[k.val]'(by simpa using hk) = chunkLen (H.staged step).l H.l.party H.bare f := by
      simp [lenK, hf]
    rw [e, ← hps']
    refine chunkStep_spec hc hs ht hfit.small x hp x.mode H.bare hmode (alloc.vec.Vec.deref fs) k (by rw [hdv]; exact hk)
      (by simpa [hdv] using hfi) (H.staged step).l rfl ?_
    have hmem : f ∈ (H.staged step).l.fields := (codeFields_sub _).subset (List.mem_of_getElem? hf)
    have hcm : (alloc.vec.Vec.deref fs).val[k.val]'(by rw [hdv]; exact hk) ∈ fs.val := by
      simp only [hdv]; exact List.getElem_mem _
    have hbig : 8 * (if H.l.party ∈ f.senders H.l.task then entrySize (H.staged step).l H.l.party f + 32 * tagCount H.l.task H.l.party f
        else 0) ≤ Usize.max := by
      refine le_trans ?_ hfit.total
      refine Nat.mul_le_mul_left 8 (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hmem))
    rw [← hps'] at hbig
    exact sent_in_len ok hc hs ht (by simpa [hdv] using hfi) (H.staged step).l rfl rfl (hfit.octets f hmem)
      (hfit.vecs _ hcm) x.place hp hbig
  ·
    simp only [secret.Secret.new, bind_tc_ok, massert]
    have hlen1 : Slice.len (alloc.vec.Vec.deref fs) = alloc.vec.Vec.len dt := by
      simp [Slice.len, alloc.vec.Vec.len, hdv, hF.length]
    rw [if_pos hlen1]
    simp only [bind_tc_ok]
    let P : ℕ → List U8 → Prop := fun k ch => ∃ f, (codeFields (H.staged step).l.fields)[k]? = some f ∧ pieceOk (H.staged step) b f ch ∧
      ch.length = chunkLen (H.staged step).l H.l.party H.bare f
    let L : ℕ → Prop := fun k => ∃ f, (codeFields (H.staged step).l.fields)[k]? = some f ∧ ∃ hk : k < fs.val.length, listedAt H f (fs.val[k])
    have hP : ∀ k ch, P k ch → ch.length = lenK k := by
      rintro k ch ⟨f, hf, -, hl⟩; simp [lenK, hf, hl]
    refine spec_bind (form_loop1_gen x x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed x.deals
      (alloc.vec.Vec.deref fs) dt x.quorum.val (alloc.vec.Vec.with_capacity U8 length) (by simp [alloc.vec.Vec.with_capacity])
      P L lenK hP (by rw [hdv]; exact hsum0) fun k hk m ls hm hls => ?_) fun r hr => ?_
    · rw [hdv] at hk
      obtain ⟨f, hf, -⟩ := hfield k.val hk
      have e : lenK k.val = chunkLen (H.staged step).l H.l.party H.bare f := by simp [lenK, hf]
      rw [e] at hm
      refine spec_mono (msgStep_spec ok hx ht hnp hs hF hfit.small k hk hf m ls hm hls) fun r ⟨ch, h1, h2, h3, h4⟩ => ⟨ch, ⟨f, hf, h1, h2⟩, h3, ?_⟩
      rw [h4]
      by_cases hl : listedAt H f (fs.val[k.val])
      · rw [if_pos hl, if_pos ⟨f, hf, hk, hl⟩]
      · rw [if_neg hl, if_neg (fun ⟨f', hf', hk', hl'⟩ => hl (by rw [hf] at hf'; cases hf'; exact hl'))]
    · obtain ⟨m1, ls1⟩ := r
      obtain ⟨chs, hchl, hchp, hm1, hls1⟩ := hr
      rw [hdv] at hchl hls1
      have hflat : (chs.flatten).length = length.val := by
        rw [hlen, List.length_flatten]
        refine congrArg List.sum (List.ext_getElem (by simp [hchl]) fun k h1 h2 => ?_)
        simp only [List.getElem_map, List.getElem_range]
        exact hP k _ (hchp k (by simpa using h1))
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
        bind_tc_ok]
      have hv1 : alloc.vec.Vec.len (show alloc.vec.Vec U8 from m1) = length := by
        simp only [alloc.vec.Vec.len]; scalar_tac
      dsimp only at hv1 hm1 hls1
      show (do
        if alloc.vec.Vec.len m1 = length then Result.ok () else fail Error.assertionFailure
        let (v3, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault U8) m1
        let v4 ← link.take_listed dt (alloc.vec.Vec.deref ls1)
        Result.ok (v3, v4)) ⦃ r => Yields X.toTables ((H.staged step).message b) (bytes r.1.val) ∧
          r.2.val.map (fun y => (y.1.val, y.2.val)) = listedOf fs.val dt.val H.l.task H.l.party (codeFields (H.staged step).l.fields) ⦄
      rw [if_pos hv1]
      simp only [bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
      have hdl : dt.val.length = fs.val.length := hF.length
      have hls2 : (alloc.vec.Vec.deref ls1).val.map (·.val) = (List.range fs.val.length).filter fun k => decide (L k) := by
        simpa [alloc.vec.Vec.deref] using hls1
      have hlb : ∀ i ∈ (alloc.vec.Vec.deref ls1).val, i.val < dt.val.length := by
        intro i hi
        have : i.val ∈ (List.range fs.val.length).filter fun k => decide (L k) := hls2 ▸ List.mem_map_of_mem hi
        rw [hdl]; simpa using (List.mem_filter.1 this).1
      have hnd : ((alloc.vec.Vec.deref ls1).val.map (·.val)).Nodup := by
        rw [hls2]; exact (List.nodup_range).filter _
      refine spec_bind (link.take_listed_spec dt (alloc.vec.Vec.deref ls1) hlb hnd) fun v4 hv4 => ?_
      simp only [spec_ok]
      constructor
      ·
        let chunkFn : MoulinMajority.Field G → Bytes := fun f =>
          if h : ∃ v, Yields X.toTables ((H.staged step).msgPiece b f) v then h.choose else []
        have hchl' : chs.length = (codeFields (H.staged step).l.fields).length := by rw [hchl, hnl]
        have hget : ∀ k (h1 : k < chs.length), (codeFields (H.staged step).l.fields)[k]? = some ((codeFields (H.staged step).l.fields)[k]'(hchl' ▸ h1)) :=
          fun k h1 => List.getElem?_eq_getElem _
        have hpc : ∀ k (h1 : k < chs.length), pieceOk (H.staged step) b ((codeFields (H.staged step).l.fields)[k]'(hchl' ▸ h1)) chs[k] := by
          intro k h1
          obtain ⟨f, hf, hpk, -⟩ := hchp k h1
          rw [hget k h1] at hf; cases hf; exact hpk
        have hmsg := Here.message_gives X.toTables (H.staged step) b chunkFn fun f hf hsd => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_codeFields_sent hf hsd)
          have h := (hpc k (hchl' ▸ hk)).1 hsd
          have hex : ∃ v, Yields X.toTables ((H.staged step).msgPiece b ((codeFields (H.staged step).l.fields)[k])) v := ⟨_, h⟩
          simp only [chunkFn, dif_pos hex]; exact hex.choose_spec
        have hfl := form_flatten_pieces (fun f => (H.staged step).l.party ∈ f.senders (H.staged step).l.task) chunkFn
          (codeFields (H.staged step).l.fields) chs hchl' fun k h1 h2 => by
            refine ⟨fun hsd => ?_, fun hsd => (hpc k h1).2 hsd⟩
            have h := (hpc k h1).1 hsd
            have hex : ∃ v, Yields X.toTables ((H.staged step).msgPiece b ((codeFields (H.staged step).l.fields)[k])) v := ⟨_, h⟩
            simp only [chunkFn, dif_pos hex]
            exact Yields.unique X.toTables ⟨[], none, [], none, none, false⟩ h hex.choose_spec
        rw [hm1, hfl, filter_codeFields _ fun _ => by simp [Field.senders]]
        exact hmsg
      ·
        rw [hv4, List.map_map]
        have e2 : ∀ i ∈ (alloc.vec.Vec.deref ls1).val,
            ((fun y : Usize × alloc.vec.Vec U8 => (y.1.val, y.2.val)) ∘ (fun i => (i, dt.val.getD i.val dt.val[0]!))) i =
              (fun k => (k, (dt.val.getD k (alloc.vec.Vec.new U8)).val)) i.val := by
          intro i hi
          have := hlb i hi
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
        rw [List.map_congr_left e2]
        have e3 : (alloc.vec.Vec.deref ls1).val.map (fun a => (fun k => (k, (dt.val.getD k (alloc.vec.Vec.new U8)).val)) a.val) =
            ((alloc.vec.Vec.deref ls1).val.map (·.val)).map (fun k => (k, (dt.val.getD k (alloc.vec.Vec.new U8)).val)) := by
          rw [List.map_map]; rfl
        rw [e3, hls2, listedOf]
        congr 1
        refine List.filter_congr fun k hk => ?_
        have hk' : k < fs.val.length := by simpa using hk
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        constructor
        · rintro ⟨f, hf, hk2, hs, hkind⟩
          exact ⟨⟨f, hf, by simpa using hs⟩, fs.val[k], List.getElem?_eq_getElem hk', hkind⟩
        · rintro ⟨⟨f, hf, hs⟩, c, hc', hkind⟩
          rw [List.getElem?_eq_getElem hk'] at hc'
          cases hc'
          exact ⟨f, hf, hk', by simpa using hs, hkind⟩

theorem Link.last_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : Round X.toTables fs dt H b echo lists spread step)
    (hfit : FormFits fs H step) :
    x.last (alloc.vec.Vec.deref fs) dt ⦃ r => Yields X.toTables ((H.staged step).message b) (bytes r.val) ⦄ := by
  unfold link.Link.last
  refine spec_bind (link.entries_spec dt) fun v hv => ?_
  have e : (v : alloc.vec.Vec (alloc.vec.Vec U8)) = dt := by
    cases v; cases dt; congr; exact (Slice.eq_iff _ _).2 hv
  rw [e]
  refine spec_bind (Link.form_spec ok hx ht hnp hs hF.toC hfit) fun r hr => ?_
  obtain ⟨r1, r2⟩ := r
  exact (spec_ok _).2 hr.1
end Refine.MoulinMajorityFull
