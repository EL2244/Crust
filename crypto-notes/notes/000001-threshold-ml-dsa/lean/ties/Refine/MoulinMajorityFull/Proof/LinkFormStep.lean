import Refine.MoulinMajorityFull.Proof.LinkFormChunk
import Refine.MoulinMajorityFull.Proof.LinkFormLoop
import Refine.MoulinMajorityFull.Proof.LinkFormMessage
import Refine.MoulinMajorityFull.Proof.LinkFormTags
import Refine.MoulinMajorityFull.Proof.LinkSendC
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Refine.MoulinMajorityFull.Code (secret_extend_spec)
section
variable {G : Setup}
@[simp] theorem Here.staged_t (H : Here G) (step : Step) : (H.staged step).l.task = H.l.task := rfl
@[simp] theorem Here.staged_party (H : Here G) (step : Step) : (H.staged step).l.party = H.l.party := rfl
@[simp] theorem Here.staged_bare (H : Here G) (step : Step) : (H.staged step).bare = H.bare := rfl
@[simp] theorem Here.staged_keys (H : Here G) (step : Step) : (H.staged step).keys = H.keys := rfl
@[simp] theorem Here.staged_dg (H : Here G) (step : Step) : (H.staged step).l.digest = H.l.digest := rfl
@[simp] theorem Here.staged_n (H : Here G) (step : Step) : (H.staged step).l.n = H.l.n := rfl
theorem LinkIs.staged {x : link.Link} {H : Here G} {s : Stage} (h : LinkIs x H s) (step : Step) : LinkIs x (H.staged step) s :=
  ⟨h.group, h.place, h.keys, h.sid, h.digest, h.round, h.runs, h.erased, h.early, h.seeds, h.mode, h.showing⟩
theorem Here.staged_picks (H : Here G) (step : Step) : (H.staged step).l.picks.length ≤ 8192 := by
  cases step <;> try exact Nat.zero_le _
  case testValue y =>
    show (picksOf y).length ≤ 32 * 256
    rw [picksOf, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 256 fun n hn => ?_).trans (by rw [List.length_map, List.length_range]; rfl)
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hn
    cases y τ
    · exact Nat.zero_le _
    · simp only [Option.elim_some, List.length_ofFn, le_refl]

theorem routeOf_listed (c : wire.Field) :
    ((routeOf c matches .Listed) ∨ (routeOf c matches .Echo _)) ↔ (c.kind.val = 0 ∨ c.kind.val = 2) := by
  by_cases h8 : c.kind.val < 8
  · obtain ⟨k, hk⟩ : ∃ k, c.kind.val = k := ⟨_, rfl⟩
    have hk8 : k < 8 := hk ▸ h8
    rw [routeOf_kind hk hk8, hk]
    interval_cases k <;> simp [routeOfNat]
  · refine iff_of_false ?_ (by omega)
    have : routeOf c = .Spread c.name ∨ routeOf c = .Pack ∨ routeOf c = .Give := by
      unfold routeOf
      split <;> first | (rename_i e; rw [e] at h8; exact absurd (by decide) h8) | simp
    rcases this with e | e | e <;> simp [e]
theorem tagName_none {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} (hf : FieldIs t n kept c f)
    (h1 : ∀ w a b x y, f ≠ .echo w a b x y) (h2 : ∀ w x, f ≠ .batched w x) : tagNameOf (routeOf c) = none := by
  cases e : routeOf c <;> try rfl
  · obtain ⟨_, _, _, _, _, rfl⟩ := hf.of_echo e; exact absurd rfl (h1 _ _ _ _ _)
  · obtain ⟨_, _, rfl⟩ := hf.of_spread e; exact absurd rfl (h2 _ _)
theorem tagName_echo {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {w : String} {a b : List (Party G)} {x y : Form}
    (hf : FieldIs t n kept c (.echo w a b x y)) : tagNameOf (routeOf c) = some c.name := by
  obtain ⟨-, -, k2, -⟩ := hf; rw [routeOf_kind k2 (by norm_num)]; rfl
theorem tagName_spread {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {w : String} {x : Bool × ℕ}
    (hf : FieldIs t n kept c (.batched w x)) : tagNameOf (routeOf c) = some c.name := by
  obtain ⟨-, -, k8, -⟩ := hf; rw [routeOf_eight (by omega)]; rfl

theorem tags_length (X : Tables) (H : Here G) (w : String) (i : Party G) (l : List (Party G)) (y : Party G → Bytes) (v : Bytes)
    (hv : Yields X (List.flatten <$> l.mapM fun j => H.tag j w i j (y j)) v) : v.length = 32 * l.length := by
  have h2 := gives_map X (gives_mapM X l fun j _ => Here.tag_gives X H j w i j (y j)) List.flatten
  rw [Yields.unique X ⟨[], none, [], none, none, false⟩ hv h2, List.length_flatten, List.map_map]
  simp only [Function.comp_def, Stream.read, List.length_map, List.length_range]
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons] at ih ⊢; omega
end
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def pieceOk (H : Here G) (b : Message G) (f : MoulinMajority.Field G) (ch : List U8) : Prop :=
  (H.l.party ∈ f.senders H.l.task → Yields X.toTables (H.msgPiece b f) (bytes ch)) ∧ (H.l.party ∉ f.senders H.l.task → ch = [])
def listedAt (H : Here G) (f : MoulinMajority.Field G) (c : wire.Field) : Prop :=
  H.l.party ∈ f.senders H.l.task ∧ (c.kind.val = 0 ∨ c.kind.val = 2)

theorem msgStep_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : RoundC X.toTables fs dt H b echo lists spread step)
    (h32 : 32 * (allParties H.l.task).length ≤ Usize.max)
    (k : Usize) (hk : k.val < fs.val.length) {f : MoulinMajority.Field G} (hf : (codeFields (H.staged step).l.fields)[k.val]? = some f)
    (m : secret.Secret (alloc.vec.Vec U8)) (ls : alloc.vec.Vec Usize)
    (hm : (show alloc.vec.Vec U8 from m).val.length + chunkLen (H.staged step).l H.l.party H.bare f ≤ Usize.max)
    (hls : ls.val.length ≤ k.val) :
    msgStep x x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed x.deals
      (alloc.vec.Vec.deref fs) dt x.quorum.val k m ls ⦃ r => ∃ ch, pieceOk (H.staged step) b f ch ∧
        ch.length = chunkLen (H.staged step).l H.l.party H.bare f ∧
        (show alloc.vec.Vec U8 from r.1).val = (show alloc.vec.Vec U8 from m).val ++ ch ∧
        r.2.val = ls.val ++ (if listedAt H f (fs.val[k.val]) then [k] else []) ⦄ := by
  obtain ⟨kept, hall⟩ := hF.fields
  have hlk : k.val < (codeFields (H.staged step).l.fields).length := hall.length_eq ▸ hk
  have hfk : (codeFields (H.staged step).l.fields)[k.val] = f := by
    rw [List.getElem?_eq_some_iff] at hf; exact hf.2
  have hfi : FieldIs H.l.task H.l.n kept (fs.val[k.val]) f := hfk ▸ hall.get hk hlk
  have hpl := hx.place
  rw [partyOfPlace, List.getElem?_eq_some_iff] at hpl
  obtain ⟨hp, hps⟩ := hpl
  have hps' : (allParties H.l.task)[x.place.val]'hp = H.l.party := hps
  have hc := hx.group
  have hfrom : inSide H.l.task (fs.val[k.val]).from x.place.val ↔ H.l.party ∈ f.senders H.l.task := by
    rw [inSide_iff ht _ hp, hfi.1, hps']
  have hdk : k.val < dt.val.length := hF.length ▸ hk
  unfold msgStep
  refine spec_bind (Slice.index_usize_spec _ k (by simpa [alloc.vec.Vec.deref] using hk)) fun c hc1 => ?_
  step as ⟨e, he⟩
  have hc1' : c = fs.val[k.val] := by rw [hc1]; simp [alloc.vec.Vec.deref]
  subst hc1' he
  refine spec_bind (field_sends_spec hc hs x.place) fun bb hbb => ?_
  subst hbb
  by_cases hsd : H.l.party ∈ f.senders H.l.task
  · rw [if_pos (by simpa using hfrom.2 hsd)]
    have hsz := hF.sizes k.val hk f hf hsd
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have tail : ∀ (m3 : secret.Secret (alloc.vec.Vec U8)), (do
        let r1 ← (fs.val[k.val]).route
        let b1 ← link.is_listed r1
        let v1 ← if b1 = true then ls.push k else Result.ok ls
        Result.ok (m3, v1)) ⦃ r => r.1 = m3 ∧ r.2.val = ls.val ++ (if listedAt H f (fs.val[k.val]) then [k] else []) ⦄ := by
      intro m3
      refine spec_bind (field_route_spec _) fun r hr => ?_
      subst hr
      refine spec_bind (link.is_listed_spec _) fun b1 hb1 => ?_
      have e : b1 = true ↔ listedAt H f (fs.val[k.val]) := by
        have e1 : b1 = true ↔ ((fs.val[k.val]).kind.val = 0 ∨ (fs.val[k.val]).kind.val = 2) := by
          rw [hb1, ← routeOf_listed]; cases routeOf (fs.val[k.val]) <;> simp
        rw [e1]; exact ⟨fun h => ⟨hsd, h⟩, fun h => h.2⟩
      by_cases hl : listedAt H f (fs.val[k.val])
      · have hb : b1 = true := e.2 hl
        rw [if_pos hb, if_pos hl]
        refine spec_bind (alloc.vec.Vec.push_spec ls k (by scalar_tac)) fun v hv => ?_
        simp [spec_ok, hv]
      · have hb : ¬ b1 = true := fun h => hl (e.1 h)
        rw [if_neg hb, if_neg hl]
        simp
    have hel : (show alloc.vec.Vec U8 from m).val.length + ((dt.val[k.val]'hdk).val).length ≤ Usize.max := by
      have : entrySize (H.staged step).l H.l.party f ≤ chunkLen (H.staged step).l H.l.party H.bare f := by
        unfold chunkLen; rw [if_pos (by simpa using hsd)]; omega
      omega
    refine spec_bind (secret_extend_spec m _ (by simpa [alloc.vec.Vec.deref] using hel)) fun m2 hm2 => ?_
    refine spec_bind (field_route_spec _) fun r hr => ?_
    subst hr
    refine spec_bind (link.tag_name_spec _) fun o ho => ?_
    subst ho
    have he := hF.sent k.val hk f hf hsd
    have hmode : x.mode = link.REPLAYS ↔ H.bare = true := by
      have e := hx.mode
      unfold modeOf at e
      constructor
      · intro h; rw [h] at e; by_contra hb; simp only [link.REPLAYS] at e; split_ifs at e <;> simp_all
      · intro h; rw [if_pos h] at e; simp only [link.REPLAYS]; scalar_tac
    suffices key : (match tagNameOf (routeOf (fs.val[k.val])) with
        | none => Result.ok m2
        | some «name» =>
          if x.mode = link.REPLAYS then Result.ok m2
          else do
            let tags ← x.tags_out (fs.val[k.val]) «name» (alloc.vec.Vec.deref (dt.val[k.val]))
            secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes m2 (alloc.vec.Vec.deref tags)) ⦃ m3 =>
        ∃ ch, pieceOk (H.staged step) b f ch ∧ ch.length = chunkLen (H.staged step).l H.l.party H.bare f ∧
          (show alloc.vec.Vec U8 from m3).val = (show alloc.vec.Vec U8 from m).val ++ ch ⦄ by
      refine spec_bind key fun m3 ⟨ch, h1, h2, h3⟩ => spec_mono (tail m3) fun r ⟨e1, e2⟩ => ⟨ch, h1, h2, by rw [e1]; exact h3, e2⟩
    have hm2' : (show alloc.vec.Vec U8 from m2).val = (show alloc.vec.Vec U8 from m).val ++ (dt.val[k.val]'hdk).val := by
      simpa [alloc.vec.Vec.deref] using hm2
    have entryOnly : (∀ w a c d e, f ≠ .echo w a c d e) ∧ (∀ w y, f ≠ .batched w y) ∨ H.bare = true →
        ∃ ch, pieceOk (H.staged step) b f ch ∧ ch.length = chunkLen (H.staged step).l H.l.party H.bare f ∧
          (show alloc.vec.Vec U8 from m2).val = (show alloc.vec.Vec U8 from m).val ++ ch := by
      intro hc'
      refine ⟨(dt.val[k.val]'hdk).val, ⟨fun _ => ?_, fun h => absurd hsd (by simpa using h)⟩, ?_, hm2'⟩
      · rcases hc' with ⟨h1, h2⟩ | hb
        · exact Here.msgPiece_plain X.toTables _ b f _ h1 h2 he
        · unfold Here.msgPiece
          refine gives_bind X.toTables he ?_
          cases f <;> simp [hb] <;> exact gives_pure X.toTables _
      · unfold chunkLen; rw [if_pos (by simpa using hsd), hsz]
        rcases hc' with ⟨h1, h2⟩ | hb
        · cases f <;> simp [tagCount] <;> first | exact absurd rfl (h1 _ _ _ _ _) | exact absurd rfl (h2 _ _)
        · simp [hb]
    by_cases hte : (∃ w a c d e, f = .echo w a c d e) ∨ (∃ w y, f = .batched w y)
    · have htn : tagNameOf (routeOf (fs.val[k.val])) = some (fs.val[k.val]).name := by
        rcases hte with ⟨w, a, c, d, e, rfl⟩ | ⟨w, y, rfl⟩
        · exact tagName_echo hfi
        · exact tagName_spread hfi
      rw [htn]
      simp only
      by_cases hb : H.bare = true
      · rw [if_pos (hmode.2 hb)]
        simp only [spec_ok]
        exact entryOnly (.inr hb)
      · have hbf : H.bare = false := by simpa using hb
        rw [if_neg (fun h => hb (hmode.1 h))]
        have hn' : f.targets H.l.task H.l.party ≠ [] → H.l.n ≠ 0 := fun hne => (hF.tags f ((codeFields_sub _).subset (List.mem_of_getElem? hf)) hsd (by
          rcases hte with ⟨w, a, c, d, e, rfl⟩ | ⟨w, y, rfl⟩ <;> simp [tagCount, List.length_pos_iff, hne]) hbf).1
        have hkeys' : ∀ j ∈ f.targets H.l.task H.l.party, (H.keys j).length = 64 := fun j hj => (hF.tags f ((codeFields_sub _).subset (List.mem_of_getElem? hf)) hsd (by
          rcases hte with ⟨w, a, c, d, e, rfl⟩ | ⟨w, y, rfl⟩ <;>
            simp [tagCount, List.length_pos_iff, List.ne_nil_of_mem hj]) hbf).2 j hj
        obtain ⟨y, hy, hrow, hpiece⟩ : ∃ y : Party G → Bytes, ((routeOf (fs.val[k.val]) matches .Echo _) → ∀ j, y j = bytes (dt.val[k.val]'hdk).val) ∧
            ((routeOf (fs.val[k.val]) matches .Spread _) → SpreadRows (fs.val[k.val]) x.quorum.val (dt.val[k.val]'hdk) H.l.task y) ∧
            ∀ v, Yields X.toTables (List.flatten <$> (f.targets H.l.task H.l.party).mapM fun j =>
                (H.staged step).tag j (nameOf (fs.val[k.val]).name) H.l.party j (y j)) v →
              Yields X.toTables ((H.staged step).msgPiece b f) (bytes (dt.val[k.val]'hdk).val ++ v) := by
          rcases hte with ⟨w, a, c, d, e, rfl⟩ | ⟨w, y', rfl⟩
          · have hw : nameOf (fs.val[k.val]).name = w := hfi.2.2.2.1
            have hr : routeOf (fs.val[k.val]) = .Echo (fs.val[k.val]).name := by
              rw [routeOf_kind hfi.2.2.1 (by norm_num)]; rfl
            refine ⟨fun _ => bytes (dt.val[k.val]'hdk).val, fun _ _ => rfl, fun h => by rw [hr] at h; simp at h, fun v hv => ?_⟩
            unfold Here.msgPiece
            refine gives_bind X.toTables he ?_
            simp only [Here.staged_bare, hbf, Here.staged_t, Here.staged_party, Bool.false_eq_true, if_false]
            rw [hw] at hv
            have h3 := gives_map X.toTables hv (fun l => bytes (dt.val[k.val]'hdk).val ++ l)
            rw [Functor.map_map] at h3
            exact h3
          · have hw : nameOf (fs.val[k.val]).name = w := hfi.2.2.2.1
            have hr : routeOf (fs.val[k.val]) = .Spread (fs.val[k.val]).name := routeOf_eight (by have := hfi.2.2.1; omega)
            refine ⟨fun j => MoulinMajority.pack ((Field.batched w y' : MoulinMajority.Field G).piece H.l.task).1 (b.entry j), fun h => by rw [hr] at h; simp at h,
              fun _ => hF.rows x.quorum.val k.val hk w y' hf hsd hbf hc, fun v hv => ?_⟩
            unfold Here.msgPiece
            refine gives_bind X.toTables he ?_
            simp only [Here.staged_bare, hbf, Here.staged_t, Here.staged_party, Bool.false_eq_true, if_false]
            rw [hw] at hv
            have h3 := gives_map X.toTables hv (fun l => bytes (dt.val[k.val]'hdk).val ++ l)
            rw [Functor.map_map] at h3
            exact h3
        refine spec_bind (Link.tags_out_spec ok (hx.staged step) ht hnp hs hbf hfi hsd htn (dt.val[k.val]'hdk) y h32 hy hrow hn' hkeys'
          (hF.named k.val hk f hf (by rcases hte with ⟨w, a, c, d, e, rfl⟩ | ⟨w, y, rfl⟩ <;> rfl)) (H.staged_picks step))
          fun tags htag => ?_
        have htl := tags_length X.toTables (H.staged step) _ _ _ y _ htag
        have hlen2 : (show alloc.vec.Vec U8 from m2).val.length + (alloc.vec.Vec.deref tags).val.length ≤ Usize.max := by
          have e1 : (alloc.vec.Vec.deref tags).val.length = 32 * (f.targets H.l.task H.l.party).length := by
            simpa [alloc.vec.Vec.deref, bytes] using htl
          have e2 : chunkLen (H.staged step).l H.l.party H.bare f = entrySize (H.staged step).l H.l.party f + 32 * (f.targets H.l.task H.l.party).length := by
            unfold chunkLen; rw [if_pos (by simpa using hsd), hbf]
            rcases hte with ⟨w, a, c, d, e, rfl⟩ | ⟨w, y, rfl⟩ <;> simp [tagCount]
          rw [hm2', List.length_append, e1, hsz]; omega
        refine spec_mono (secret_extend_spec m2 _ hlen2) fun m3 hm3 => ?_
        refine ⟨(dt.val[k.val]'hdk).val ++ tags.val, ⟨fun _ => ?_, fun h => absurd hsd (by simpa using h)⟩, ?_, ?_⟩
        · rw [show bytes ((dt.val[k.val]'hdk).val ++ tags.val) = bytes (dt.val[k.val]'hdk).val ++ bytes tags.val by simp [bytes]]
          exact hpiece _ htag
        · have e1 : tags.val.length = 32 * (f.targets H.l.task H.l.party).length := by simpa [bytes] using htl
          unfold chunkLen; rw [if_pos (by simpa using hsd), hbf, List.length_append, e1, hsz]
          rcases hte with ⟨w, a, c, d, e, rfl⟩ | ⟨w, y, rfl⟩ <;> simp [tagCount]
        · rw [hm3, hm2']; simp [alloc.vec.Vec.deref]
    · have h1 : ∀ w a c d e, f ≠ .echo w a c d e := fun w a c d e h => hte (.inl ⟨w, a, c, d, e, h⟩)
      have h2 : ∀ w y, f ≠ .batched w y := fun w y h => hte (.inr ⟨w, y, h⟩)
      rw [tagName_none hfi h1 h2]
      simp only [spec_ok]
      exact entryOnly (.inl ⟨h1, h2⟩)
  · rw [if_neg (by simpa using fun h => hsd (hfrom.1 h))]
    simp only [spec_ok]
    refine ⟨[], ⟨fun h => absurd h hsd, fun _ => rfl⟩, by simp [chunkLen, hsd], by simp, ?_⟩
    rw [if_neg (fun h => hsd h.1)]; simp
end Refine.MoulinMajorityFull
