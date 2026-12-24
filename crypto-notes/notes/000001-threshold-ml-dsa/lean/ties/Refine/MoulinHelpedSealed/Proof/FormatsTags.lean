import Refine.MoulinHelpedSealed.Proof.FormatsCut
import MoulinHelped.Sealed.Proof.Inner.Eval
/-! # Tags, the tests on a reply, and the bytes of messages -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Classical Finset Function Common MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (Mac)
open Refine.Helped (Tables Here RoundOk Flies Sound isListed isTagged partyList)
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {X : Tables} {H : Here G} {f : Face G} {N : Setting G V} {t : MoulinHelped.Task G} {i j : Party G}
  {x : Cut G} {c p : Bytes} {d : ℕ} {g : MoulinHelped.Field G} {l : Link G}
open Refine.Helped (mem_olds)

theorem cut_cut (n : ℕ × ℕ) (v : Vals) : cut n (cut n v) = cut n v := by funext k; simp only [cut]; split_ifs <;> rfl
theorem back_form {nm : Bytes} {F : MoulinHelped.Form} (h : formOf nm F.size = F) (e : Vals) :
    MoulinHelped.unpack (formOf nm (MoulinHelped.pack F e).length) (MoulinHelped.pack F e) = cut (Form.span F) e := by
  rw [Byte.pack_length, h, Byte.unpack_pack]
theorem form_plain {nm : Bytes} (a : nm ≠ text "T" ∧ nm ≠ text "gate") (b : nm.take 1 ≠ text "w") (n : ℕ)
    (c : ¬ (nm = text "coin" ∨ nm.take 3 = text "tag") := by decide) : formOf nm (Form.size [(false, n)]) = [(false, n)] := by
  rw [formOf, if_neg a.1, if_neg a.2, if_neg b, if_neg c, show 8 * Form.size [(false, n)] / 44 = n by simp [Form.size, width]; omega]
theorem back_nil {nm : Bytes} (a : nm ≠ text "T" ∧ nm ≠ text "gate") (b : nm.take 1 ≠ text "w") (e : Vals) (c : ¬ (nm = text "coin" ∨ nm.take 3 = text "tag")) :
    MoulinHelped.unpack (formOf nm (MoulinHelped.pack [] e).length) (MoulinHelped.pack [] e) = cut (Form.span []) e := by
  have := back_form (form_plain a b 0 c) e
  simp only [MoulinHelped.pack, Form.size, Form.span, span, le, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
  simpa [Prod.mk_zero_zero] using this
/-- The fields with tags of a batch. -/
def Named (t : MoulinHelped.Task G) (g : MoulinHelped.Field G) : Prop := g = .batched "load" (false, 2816) ∨
  ∃ W, (W = t.partyList ∨ W = Packed.dealtTo t true) ∧ ((∃ w ∈ ["dealt", "locked", "held"], g = .echo w t.partyList W) ∨
    g = .echo "gate" t.partyList W [(false, 8), (true, 16)] [(false, 24), (false, 8)] ∨
    g = .echo "gate" t.partyList W [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)] ∨ ∃ n, g = .echo "loaded" t.partyList W [(false, n)])
theorem rounds_named (hb : t matches .batch ..) (n : ℕ) : let F := t.rounds.getD n []
    (∀ g ∈ F, isTagged g → Named t g) ∧ (F.filter isTagged).length ≤ 1 ∧ (n ≠ 0 → ∀ g ∈ F, ¬ (g matches .nonces) ∧ ¬ (g matches .ciphertexts ..)) := by
  intro F
  by_cases c : t.rounds.length ≤ n
  · rw [show F = [] from List.getD_eq_default _ _ c]; simp
  rcases et : t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  · rw [et] at hb; cases hb
  rotate_left 2
  · rw [et] at hb; cases hb
  all_goals
    have e : F = t.rounds.getD n [] := rfl
    clear_value F
    rw [← et]
    rw [et] at c e
    simp only [Task.rounds, checkRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil, ← et] at c e
    have : n < 20 := by omega
    interval_cases n <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at e <;> subst e <;> simp [Named, isTagged, List.filter_cons]
theorem knows_batch (hb : l.task matches .batch ..) (hz : l.attempts = 0) (hp : l.picks = []) : Knows l := by
  obtain ⟨a, b, -⟩ := rounds_named hb l.n
  rw [show l.task.rounds.getD l.n [] = l.fields from (if_pos hz).symm] at a b
  have t1 : ∀ w ∈ ["dealt", "locked", "held", "loaded", "load"], (text w ≠ text "T" ∧ text w ≠ text "gate") ∧ (text w).take 1 ≠ text "w" ∧ (text w).length < 2 ^ 64 := by decide
  have t2 : (text "gate").length < 2 ^ 64 := by decide
  refine ⟨fun g hg g' hg' u u' => Refine.Helped.only_one b hg hg' u u', fun g hg u j e => ?_, fun g hg => ?_, fun g hg u i hi j _ ne => ?_, fun g hg u => ?_,
    by revert hb; cases l.task <;> simp [Task.receivers]⟩
  · rw [hp, List.append_nil]
    rcases a g hg u with rfl | ⟨W, -, ⟨w, hw, rfl⟩ | rfl | rfl | ⟨n, rfl⟩⟩
    · exact back_form (form_plain (t1 "load" (by simp)).1 (t1 "load" (by simp)).2.1 _) e
    · have := t1 w (by simp at hw ⊢; tauto)
      simpa [formAt, Field.entry, nameOf] using back_nil this.1 this.2.1 e (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> decide)
    · simp only [formAt, Field.entry, nameOf]; split_ifs <;> exact back_form (by rw [formOf, if_neg (by decide)]; simp [Form.size, width]) e
    · simp only [formAt, Field.entry, nameOf]; split_ifs <;> exact back_form (by rw [formOf, if_neg (by decide)]; simp [Form.size, width]) e
    · simpa [formAt, Field.entry, nameOf] using back_form (form_plain (t1 "loaded" (by simp)).1 (t1 "loaded" (by simp)).2.1 n) e
  · rw [hp, List.append_nil]
    by_cases u : isTagged g
    · rcases a g hg u with rfl | ⟨W, -, ⟨w, hw, rfl⟩ | rfl | rfl | ⟨n, rfl⟩⟩
      exacts [(t1 "load" (by simp)).2.2, (t1 w (by simp at hw ⊢; tauto)).2.2, t2, t2, (t1 "loaded" (by simp)).2.2]
    · have : nameOf g = "" := by cases g <;> first | rfl | exact absurd rfl u
      rw [this]; decide
  · have m1 : i ∈ l.task.partyList := mem_olds.2 (Task.holders_subset _ hi)
    have m2 : i ∈ Packed.dealtTo l.task true := (mem_sort _).2 hi
    rcases a g hg u with rfl | ⟨W, hW, ⟨w, hw, rfl⟩ | rfl | rfl | ⟨n, rfl⟩⟩
    · exact (List.mem_erase_of_ne ne.symm).2 m1
    all_goals exact (List.mem_erase_of_ne ne.symm).2 (by rcases hW with rfl | rfl <;> assumption)
  · rcases a g hg u with rfl | ⟨W, hW, ⟨w, hw, rfl⟩ | rfl | rfl | ⟨n, rfl⟩⟩ <;> exact sort_toFinset ..
theorem tags_eq (g : MoulinHelped.Field G) : Linking.Field.Tags g = isTagged g := by cases g <;> rfl
theorem shaped_at {O : Type} {tidy : O → Prop} {s : Outgoing G O} (kn : Knows l) (sh : Linking.Shaped l.task l.party tidy l.fields s)
    (hg : g ∈ l.fields) (tg : isTagged g) : s.echo = Linking.echoOf l.task l.party g ∧ s.spread = isSpread g ∧ ∀ o j, tidy o → l.party ∈ g.senders l.task →
      (s.body o).entry j = if s.spread then cut (Form.span (g.piece l.task).1) ((s.body o).entry j)
        else cut (Form.span (g.entry l.task l.party)) ((s.body o).entry l.party) := by
  unfold Linking.Shaped at sh
  rcases e : l.fields.find? Linking.Field.Tags with _ | g'
  · exact absurd (tags_eq g ▸ tg) (List.find?_eq_none.1 e g hg)
  · rw [e] at sh
    obtain rfl := kn.one g hg g' (List.mem_of_find?_eq_some e) tg (tags_eq g' ▸ List.find?_some e)
    cases g <;> exact sh
theorem mem_sources (tg : isTagged g) : j ∈ g.sources t i ↔ j ∈ g.senders t ∧ i ∈ g.targets t j := by
  cases g <;> first | exact Bool.noConfusion tg | simp [Field.sources]
/-- The step s, which fits the round, has left the state H. -/
theorem fitted_of {O : Type} {tidy : O → Prop} {s : Outgoing G O} (kn : Knows H.l) (old : H.l.party ∈ H.l.task.parties)
    (sh : Linking.Shaped H.l.task H.l.party tidy H.l.fields s) (ls : Lists H.l.task H.l.party H.l.fields s)
    (e : H.echo = s.echo) (a : H.lists = s.lists) (b : H.spread = s.spread) : Fitted H := by
  refine ⟨fun j hj => ?_, fun g hg tg sn => ?_, fun g hg tg => ?_, fun g hg u sn ne => a ▸ b ▸ ls g hg u sn ne⟩
  · rcases c : H.l.fields.find? Linking.Field.Tags with _ | g
    · unfold Linking.Shaped at sh; rw [c] at sh; rw [e, show s.echo = ∅ from sh] at hj; simp at hj
    · have hg := List.mem_of_find?_eq_some c; have tg : isTagged g := tags_eq g ▸ List.find?_some c
      rw [e, (shaped_at kn sh hg tg).1, Linking.echoOf] at hj
      split at hj
      · simp at hj
      · next h =>
        have sn := List.mem_toFinset.1 (mem_of_mem_erase hj)
        exact ⟨g, hg, tg, (mem_sources tg).2 ⟨sn, kn.heard g hg tg _ (by_contra fun u => h (mem_sdiff.2 ⟨old, u⟩)) j sn (ne_of_mem_erase hj)⟩⟩
  · rw [e, (shaped_at kn sh hg tg).1, Linking.echoOf]
    split
    exacts [mem_singleton_self _, List.mem_toFinset.2 sn]
  · rw [b, (shaped_at kn sh hg tg).2.1]
theorem canon_of {O : Type} {tidy : O → Prop} {s : Outgoing G O} {o : O} (kn : Knows l) (sh : Linking.Shaped l.task l.party tidy l.fields s) (ho : tidy o) :
    Canon l (s.body o) := fun g hg tg sn j => by
  obtain ⟨-, a, b⟩ := shaped_at kn sh hg tg
  rw [← a]; exact b o j ho sn
theorem said_eq {e : Vals} (fc : Facing f H) (kn : Knows H.l) (hg : g ∈ H.l.fields) (tg : isTagged g) (he : cut (Form.span (formAt H.l.task g j)) e = e) :
    N.wire.said f j e = .inl (text (nameOf g) ++ H.l.picks, MoulinHelped.pack (formAt H.l.task g j) e) := by
  have a : N.wire.tagged f j e = (text (nameOf g) ++ H.l.picks, MoulinHelped.pack (formAt H.l.task g j) e) := by
    show taggedAt f j e = _
    unfold taggedAt
    dsimp only
    rw [linkOf_fields f H.l.party, linkOf_picks f H.l.party, linkOf_task, fc.fields, fc.picks, fc.task,
      Refine.Helped.findSome_only hg fun g' hg' ne => by cases g' <;> first | rfl | exact absurd (kn.one _ hg' _ hg rfl tg) ne]
    cases g <;> first | rfl | exact Bool.noConfusion tg
  rw [Wire.said, a, if_pos]
  exact (kn.back g hg tg j e).trans he
/-- The fields of a round after the first. -/
def Later (l : Link G) : Prop := ∀ g ∈ l.fields, ¬ (g matches .nonces) ∧ ¬ (g matches .ciphertexts ..)
theorem later_batch (hb : l.task matches .batch ..) (hz : l.attempts = 0) (n0 : l.n ≠ 0) : Later l := by
  have := (rounds_named hb l.n).2.2 n0
  rwa [show l.task.rounds.getD l.n [] = l.fields from (if_pos hz).symm] at this
theorem entry_short (ok : RoundOk l) (hg : g ∈ l.fields) (tg : isTagged g) (j : Party G) (e : Vals) : (MoulinHelped.pack (formAt l.task g j) e).length ≤ 2 ^ 32 := by
  rw [Byte.pack_length]
  have := ok.small g hg j
  cases g <;> first | exact Bool.noConfusion tg | skip
  · have h := this.2.1; rwa [Refine.Helped.entryShape, Refine.Helped.shapeSize_inl] at h
  · exact (Nat.le_add_right ..).trans this.2.2.2
/-- What a source of tags has sent: its entry in canonical bytes, and its tag. -/
theorem source_at (ft : Fitted H) (kn : Knows H.l) (ok : RoundOk H.l) (hx : H.l.cut c p = some x) (hg : g ∈ H.l.fields) (tg : isTagged g)
    (hj : j ∈ g.sources H.l.task H.l.party) : let e := (H.landingAt X x c).lst j
    cut (Form.span (formAt H.l.task g j)) e = e ∧
    (j ∈ H.spoiledAt X x ↔ List.ofFn (tagIn x j) ≠ H.tagAt X (nameOf g) j H.l.party (MoulinHelped.pack (formAt H.l.task g j) e)) := by
  intro e
  have fit := Refine.Helped.piece_fits ok hx hg hj
  have tin : tagIn x j = block 32 ((x.pieceOf g j).drop ((x.pieceOf g j).length - 32)) 0 := by
    rw [tagIn, Refine.Helped.find_piece ok hx hg hj (fun g' hg' ne i _ y => ?_) fun i y => ?_]
    · rfl
    · cases g' <;> first | simp; done | exact absurd (kn.one _ hg' _ hg rfl tg) ne
    · cases g <;> first | exact Bool.noConfusion tg | simp
  have sp (P : Prop) (h : P ↔ match g with
      | .echo w .. => x.pieceOf g j ≠ H.tagAt X w j H.l.party (x.bytes j)
      | .batched w _ => let y := x.pieceOf g j; y.drop (y.length - 32) ≠ H.tagAt X w j H.l.party (y.take (y.length - 32))
      | _ => False) : j ∈ H.spoiledAt X x ↔ P := by
    rw [h, Here.spoiledAt, List.mem_toFinset, List.mem_map, Refine.Helped.cut_ps ok hx]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨m, u⟩ := List.mem_filter.1 hy
      obtain ⟨g', hg', m⟩ := List.mem_flatMap.1 m
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
      have : g' = g := kn.one _ hg' _ hg (by cases g' <;> first | rfl | cases u) tg
      subst this
      cases g' <;> first | exact Bool.noConfusion tg | simpa using u
    · intro u
      refine ⟨((g, j), x.pieceOf g j), List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨j, hj, rfl⟩⟩, ?_⟩, rfl⟩
      cases g <;> first | exact Bool.noConfusion tg | simpa using u
  have kd := ft.kind g hg tg
  cases g <;> first | exact Bool.noConfusion tg | skip
  case echo w S T F M =>
    have sn := ((mem_sources tg).1 hj).1
    obtain ⟨v, hv⟩ := Refine.Helped.bytes_pack ok hx hg rfl (by simp) sn
    have he : e = cut (Form.span ((Field.echo w S T F M).entry H.l.task j)) v := by
      show (H.landingAt X x c).lst j = _
      rw [landing_lst, if_neg (by simp [kd, isSpread])]
      exact (Refine.Helped.list_eq ok hx (l' := H.linkAt X x c) rfl _ _ _ hg rfl sn).trans (by rw [hv, Byte.unpack_pack])
    have ln : (x.pieceOf (.echo w S T F M) j).length = 32 := by simpa [Field.pieceAt, Field.piece, Form.size] using fit.length
    refine ⟨by rw [he]; exact cut_cut .., sp _ ?_⟩
    dsimp only
    rw [tin, ln, Nat.sub_self, List.drop_zero, ofFn_block ln, he]
    show _ ≠ H.tagAt X w j H.l.party (MoulinHelped.pack ((Field.echo w S T F M).entry H.l.task j) _) ↔ _
    rw [Byte.pack_cut, ← hv]
  case batched w y =>
    obtain ⟨v, z, hv, hz⟩ := fit
    have he : e = cut (Form.span [(y.1, H.l.task.groups y.2)]) v := by
      show (H.landingAt X x c).lst j = _
      rw [landing_lst, if_pos (by simp [kd, isSpread]), Refine.Helped.handed_spread ok hx (l' := H.linkAt X x c) rfl rfl hg hj, hv]
      exact (Byte.unpack_append ..).trans (Byte.unpack_pack ..)
    have hz : z.length = 32 := hz
    refine ⟨by rw [he]; exact cut_cut .., sp _ ?_⟩
    dsimp only
    rw [tin, hv, List.length_append, hz, Nat.add_sub_cancel, List.drop_left, List.take_left, ofFn_block hz, he]
    show _ ≠ H.tagAt X w j H.l.party (MoulinHelped.pack [(y.1, H.l.task.groups y.2)] _) ↔ _
    rw [Byte.pack_cut]; rfl
/-- The tests of the inner step give the outcome of the tests on bytes. τ j is the tag of party j on what it covers. -/
theorem took_eq {O Q β : Type} {R : Q → Type} {a : Run G O O Q R β} {k s b r handed} {τ : Party G → Tagged → Mac}
    (fc : Facing f H) (kn : Knows H.l) (ft : Fitted H) (ok : RoundOk H.l) (bk : H.ReadsBack X) (lt : Later H.l) (z : H.l.task.attempts ≠ 0)
    (w : a.wait = some k) (hd : a.log.head? = some (s, b)) (pa : a.party = H.l.party) (last : b.entry a.party = H.l.last.entry a.party)
    (se : s.echo = H.echo ∧ s.lists = H.lists ∧ s.spread = H.spread) (hx : H.l.cut c p = some x)
    (lst : (if s.spread then handed false else r.list) = (H.landingAt X x c).lst)
    (hτ : ∀ j ∈ H.echo.erase H.l.party, ∀ g ∈ H.l.fields, isTagged g → ∀ y : Bytes, y.length ≤ 2 ^ 32 →
      List.ofFn (τ j (.inl (text (nameOf g) ++ H.l.picks, y))) = H.tagAt X (nameOf g) j H.l.party y) :
    let o := Sessions.took a r handed fun j e => decide (tagIn x j = τ j (N.wire.said f j e))
    match H.testAt X c p with
    | .ok x' => x' = x ∧ o = some (.inr (k r (H.landingAt X x c).lst))
    | .error (h, v) => h = .changed ∧ v = none ∧ o = some (.inl .quiet) ∨
        ∃ j ∈ H.l.task.parties.erase H.l.party, h = .blame ∧ v = some (le 1 (H.l.task.number j)) ∧ o = some (.inl (.complaint j)) := by
  intro o
  have eo : o = some (if H.lists ∧ (H.landingAt X x c).lst H.l.party ≠ H.l.last.entry H.l.party then .inl .quiet else
      ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min.elim (.inr (k r (H.landingAt X x c).lst)) (.inl <| .complaint ·)) := by
    simp only [o, Sessions.took, w, hd]
    rw [lst, last, pa, se.1, se.2.1, filter_congr (q := (· ∈ H.spoiledAt X x)) fun j hj => ?_]
    obtain ⟨g, hg, tg, sr⟩ := ft.sources j hj
    obtain ⟨cn, sp⟩ := source_at (X := X) ft kn ok hx hg tg sr
    rw [sp, said_eq fc kn hg tg cn, ← hτ j hj g hg tg _ (entry_short ok hg tg ..), decide_eq_false_iff_not, Ne, List.ofFn_inj]
  clear_value o
  unfold Here.testAt
  rw [hx]
  dsimp only
  by_cases u : ∃ y ∈ x.listed H.l.party, y.2 ≠ H.entryAt X H.l.last y.1
  · rw [if_pos u]
    obtain ⟨⟨g, y⟩, hy, ne⟩ := u
    obtain ⟨hg, li, sn⟩ := Refine.Helped.listed_mem ok hx hy
    have nn : g ≠ .nonces := fun e => (lt g hg).1 (by rw [e])
    obtain ⟨v, hv⟩ := Refine.Helped.bytes_pack ok hx hg li nn sn
    have ey : y = x.bytes H.l.party := by rw [Cut.bytes, Option.mem_def.1 hy]; rfl
    have en : H.entryAt X H.l.last g = MoulinHelped.pack (g.entry H.l.task H.l.party) (H.l.last.entry H.l.party) := by
      cases g <;> first | rfl | exact absurd rfl nn | cases li
    dsimp only at ne hg li sn hv
    rw [ey, hv, en] at ne
    obtain ⟨l1, l2⟩ := ft.own g hg li sn fun e => ne (by rw [e]; rfl)
    refine .inl ⟨rfl, rfl, eo.trans (congrArg some (if_pos ⟨l1, fun e => ne ?_⟩))⟩
    rw [landing_lst, if_neg l2] at e
    rw [← e, show (H.landingAt X x c).r.list H.l.party = _ from Refine.Helped.list_eq ok hx (l' := H.linkAt X x c) rfl _ _ _ hg li sn, hv,
      Byte.unpack_pack, Byte.pack_cut]
  · rw [if_neg u]
    rw [if_neg fun h => h.2 (bk x c p hx (by simpa using u) h.1)] at eo
    rcases m : ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min with _ | j <;> rw [m] at eo
    · exact ⟨rfl, eo⟩
    · dsimp only
      rw [if_neg z]
      have hj := (mem_filter.1 (mem_of_min m)).1
      obtain ⟨g, hg, tg, sr⟩ := ft.sources j hj
      exact .inr ⟨j, mem_erase.2 ⟨ne_of_mem_erase hj, kn.sent g hg tg ▸ List.mem_toFinset.2 ((mem_sources tg).1 sr).1⟩, rfl, rfl, eo⟩
theorem test_none (hx : H.l.cut c p = none) : H.testAt X c p = .error (.malformed, none) := by unfold Here.testAt; rw [hx]
/-- The bytes of a message, where o stands in the field of bytes for the coordinator. -/
theorem body_octets {b : Message G} {o : Bytes} {tags : Party G → Mac} {τ : Party G → Tagged → Mac}
    (same : l.task = H.l.task ∧ l.party = H.l.party ∧ l.fields = H.l.fields) (fc : Facing f H) (kn : Knows H.l) (ft : Fitted H) (ok : RoundOk H.l)
    (lt : Later H.l) (cn : Canon H.l b) (made : H.l.party ∈ f.echo → ∀ j, tags j = τ j (N.wire.said f H.l.party (b.entry j)))
    (hτ : ∀ g ∈ H.l.fields, isTagged g → ∀ j ∈ g.targets H.l.task H.l.party, ∀ y : Bytes, y.length ≤ 2 ^ 32 →
      List.ofFn (τ j (.inl (text (nameOf g) ++ H.l.picks, y))) = H.tagAt X (nameOf g) H.l.party j y) :
    body l b o tags = (H.l.fields.filter (H.l.party ∈ ·.senders H.l.task)).flatMap fun g =>
      (if g matches .octets _ then o else H.entryAt X b g) ++ H.tagsAt X b g := by
  unfold body
  rw [same.1, same.2.1, same.2.2]
  refine List.flatMap_congr fun g hg => ?_
  obtain ⟨hg, sn⟩ := List.mem_filter.1 hg
  have sn : H.l.party ∈ g.senders H.l.task := of_decide_eq_true sn
  have tag (tg : isTagged g) (j) (hj : j ∈ g.targets H.l.task H.l.party) (h : cut (Form.span (formAt H.l.task g H.l.party)) (b.entry j) = b.entry j) :
      List.ofFn (tags j) = H.tagAt X (nameOf g) H.l.party j (MoulinHelped.pack (formAt H.l.task g H.l.party) (b.entry j)) := by
    rw [made (fc.echo ▸ ft.sends g hg tg sn), said_eq fc kn hg tg h, hτ g hg tg j hj _ (entry_short ok hg tg ..)]
  have := lt g hg
  cases g <;> first | (simp at this; done) | skip
  case echo w S T F M =>
    refine congrArg _ (List.flatMap_congr fun j hj => ?_)
    have e := cn _ hg rfl sn j
    rw [if_neg (by simp [isSpread])] at e
    rw [tag rfl j hj (by rw [e]; exact cut_cut ..), e]
    exact congrArg _ (Byte.pack_cut ..)
  case batched w y =>
    refine congrArg _ (List.flatMap_congr fun j hj => ?_)
    have e := cn _ hg rfl sn j
    rw [if_pos (by simp [isSpread])] at e
    exact tag rfl j hj e.symm
  case sum S y => simp [Here.entryAt, Here.tagsAt, kn.plain]
  all_goals exact (List.append_nil _).symm
theorem body_message {b : Message G} {o : Bytes} {tags : Party G → Mac} {τ : Party G → Tagged → Mac}
    (same : l.task = H.l.task ∧ l.party = H.l.party ∧ l.fields = H.l.fields) (fc : Facing f H) (kn : Knows H.l) (ft : Fitted H) (ok : RoundOk H.l)
    (lt : Later H.l) (cn : Canon H.l b) (made : H.l.party ∈ f.echo → ∀ j, tags j = τ j (N.wire.said f H.l.party (b.entry j)))
    (hτ : ∀ g ∈ H.l.fields, isTagged g → ∀ j ∈ g.targets H.l.task H.l.party, ∀ y : Bytes, y.length ≤ 2 ^ 32 →
      List.ofFn (τ j (.inl (text (nameOf g) ++ H.l.picks, y))) = H.tagAt X (nameOf g) H.l.party j y)
    (oct : ∀ S, .octets S ∈ H.l.fields → H.l.party ∈ S → o = H.entryAt X b (.octets S)) : body l b o tags = H.messageAt X b := by
  rw [body_octets same fc kn ft ok lt cn made hτ, Here.messageAt]
  refine List.flatMap_congr fun g hg => ?_
  obtain ⟨hg, sn⟩ := List.mem_filter.1 hg
  cases g <;> first | rfl | exact congrArg (· ++ _) (oct _ hg (of_decide_eq_true sn))
theorem body_seeds (l : Link G) (b : Message G) (y o tags) : body l { b with seeds := y } o tags = body l b o tags := rfl
end Refine.MoulinHelpedSealed
