import Refine.MoulinSealedBound.Keys.Proof.RepliesFormats
import Refine.MoulinMajority.Proof.Reshare.Flow
/-! # The formats of the rounds of a resharing -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves.Rounds
open Classical Finset Function Common MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinMajority.Sessions (Mac)
open Refine.Moulin (Tables Here RoundOk Flies Sound isListed isTagged partyList mem_olds mem_news)
open Refine.Moulin.Reshare (dealing locking summing coining rowing storing')
open MoulinMajority.Linking MoulinMajority.Linking.Core
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {X : Tables} {H : Here G} {f : Face G} {N : Setting G V} {t : MoulinMajority.Task G} {i j : Party G} {ρ : ℕ}
  {x : Cut G} {c p : Bytes} {d : ℕ} {g : MoulinMajority.Field G} {l : Link G} {S : Finset (Party G)} {key : KeyInfo}
/-- The round has one field with tags at most, and its name and the length tell the form. -/
structure Knows' (l : Link G) : Prop where
  one : ∀ g ∈ l.fields, ∀ g' ∈ l.fields, isTagged g → isTagged g' → g = g'
  back : ∀ g ∈ l.fields, isTagged g → ∀ j e, let y := MoulinMajority.pack (formAt l.task g j) e
    MoulinMajority.unpack (formOf (text (nameOf g) ++ l.picks) y.length) y = cut (Form.span (formAt l.task g j)) e
  short : ∀ g ∈ l.fields, (text (nameOf g) ++ l.picks).length < 2 ^ 64
theorem said_eq' {e : Vals} (fc : Facing f H) (kn : Knows' H.l) (hg : g ∈ H.l.fields) (tg : isTagged g) (he : cut (Form.span (formAt H.l.task g j)) e = e) :
    N.wire.said f j e = .inl (text (nameOf g) ++ H.l.picks, MoulinMajority.pack (formAt H.l.task g j) e) := by
  have a : N.wire.tagged f j e = (text (nameOf g) ++ H.l.picks, MoulinMajority.pack (formAt H.l.task g j) e) := by
    show taggedAt f j e = _
    unfold taggedAt
    dsimp only
    rw [linkOf_fields f H.l.party, linkOf_picks f H.l.party, linkOf_task, fc.fields, fc.picks, fc.task,
      Refine.Moulin.findSome_only hg fun g' hg' ne => by cases g' <;> first | rfl | exact absurd (kn.one _ hg' _ hg rfl tg) ne]
    cases g <;> first | rfl | exact Bool.noConfusion tg
  rw [Wire.said, a, if_pos]
  exact (kn.back g hg tg j e).trans he
theorem source_at' (ft : Fitted H) (kn : Knows' H.l) (ok : RoundOk H.l) (hx : H.l.cut c p = some x) (hg : g ∈ H.l.fields) (tg : isTagged g)
    (hj : j ∈ g.sources H.l.task H.l.party) : let e := (H.landingAt X x c).lst j
    cut (Form.span (formAt H.l.task g j)) e = e ∧
    (j ∈ H.spoiledAt X x ↔ List.ofFn (tagIn x j) ≠ H.tagAt X (nameOf g) j H.l.party (MoulinMajority.pack (formAt H.l.task g j) e)) := by
  intro e
  have fit := Refine.Moulin.piece_fits ok hx hg hj
  have tin : tagIn x j = block 32 ((x.pieceOf g j).drop ((x.pieceOf g j).length - 32)) 0 := by
    rw [tagIn, Refine.Moulin.find_piece ok hx hg hj (fun g' hg' ne i _ y => ?_) fun i y => ?_]
    · rfl
    · cases g' <;> first | simp; done | exact absurd (kn.one _ hg' _ hg rfl tg) ne
    · cases g <;> first | exact Bool.noConfusion tg | simp
  have sp (P : Prop) (h : P ↔ match g with
      | .echo w .. => x.pieceOf g j ≠ H.tagAt X w j H.l.party (x.bytes j)
      | .batched w _ => let y := x.pieceOf g j; y.drop (y.length - 32) ≠ H.tagAt X w j H.l.party (y.take (y.length - 32))
      | _ => False) : j ∈ H.spoiledAt X x ↔ P := by
    rw [h, Here.spoiledAt, List.mem_toFinset, List.mem_map, Refine.Moulin.cut_ps ok hx]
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
    obtain ⟨v, hv⟩ := Refine.Moulin.bytes_pack ok hx hg rfl (by simp) sn
    have he : e = cut (Form.span ((Field.echo w S T F M).entry H.l.task j)) v := by
      show (H.landingAt X x c).lst j = _
      rw [landing_lst, if_neg (by simp [kd, isSpread])]
      exact (Refine.Moulin.list_eq ok hx (l' := H.linkAt X x c) rfl _ _ _ hg rfl sn).trans (by rw [hv, Byte.unpack_pack])
    have ln : (x.pieceOf (.echo w S T F M) j).length = 32 := by simpa [Field.pieceAt, Field.piece, Form.size] using fit.length
    refine ⟨by rw [he]; exact cut_cut .., sp _ ?_⟩
    dsimp only
    rw [tin, ln, Nat.sub_self, List.drop_zero, ofFn_block ln, he]
    show _ ≠ H.tagAt X w j H.l.party (MoulinMajority.pack ((Field.echo w S T F M).entry H.l.task j) _) ↔ _
    rw [Byte.pack_cut, ← hv]
  case batched w y =>
    obtain ⟨v, z, hv, hz⟩ := fit
    have he : e = cut (Form.span [(y.1, H.l.task.groups y.2)]) v := by
      show (H.landingAt X x c).lst j = _
      rw [landing_lst, if_pos (by simp [kd, isSpread]), Refine.Moulin.handed_spread ok hx (l' := H.linkAt X x c) rfl rfl hg hj, hv]
      exact (Byte.unpack_append ..).trans (Byte.unpack_pack ..)
    have hz : z.length = 32 := hz
    refine ⟨by rw [he]; exact cut_cut .., sp _ ?_⟩
    dsimp only
    rw [tin, hv, List.length_append, hz, Nat.add_sub_cancel, List.drop_left, List.take_left, ofFn_block hz, he]
    show _ ≠ H.tagAt X w j H.l.party (MoulinMajority.pack [(y.1, H.l.task.groups y.2)] _) ↔ _
    rw [Byte.pack_cut]; rfl
theorem body_octets' {b : Message G} {o : Bytes} {tags : Party G → Mac} {τ : Party G → Tagged → Mac}
    (same : l.task = H.l.task ∧ l.party = H.l.party ∧ l.fields = H.l.fields) (fc : Facing f H) (kn : Knows' H.l) (ft : ∀ g ∈ H.l.fields, isTagged g → H.l.party ∈ g.senders H.l.task → H.l.party ∈ H.echo) (ok : RoundOk H.l)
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
      List.ofFn (tags j) = H.tagAt X (nameOf g) H.l.party j (MoulinMajority.pack (formAt H.l.task g H.l.party) (b.entry j)) := by
    rw [made (fc.echo ▸ ft g hg tg sn), said_eq' fc kn hg tg h, hτ g hg tg j hj _ (entry_short ok hg tg ..)]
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
  all_goals exact (List.append_nil _).symm
theorem body_message' {b : Message G} {o : Bytes} {tags : Party G → Mac} {τ : Party G → Tagged → Mac}
    (same : l.task = H.l.task ∧ l.party = H.l.party ∧ l.fields = H.l.fields) (fc : Facing f H) (kn : Knows' H.l) (ft : ∀ g ∈ H.l.fields, isTagged g → H.l.party ∈ g.senders H.l.task → H.l.party ∈ H.echo) (ok : RoundOk H.l)
    (lt : Later H.l) (cn : Canon H.l b) (made : H.l.party ∈ f.echo → ∀ j, tags j = τ j (N.wire.said f H.l.party (b.entry j)))
    (hτ : ∀ g ∈ H.l.fields, isTagged g → ∀ j ∈ g.targets H.l.task H.l.party, ∀ y : Bytes, y.length ≤ 2 ^ 32 →
      List.ofFn (τ j (.inl (text (nameOf g) ++ H.l.picks, y))) = H.tagAt X (nameOf g) H.l.party j y)
    (oct : ∀ S, .octets S ∈ H.l.fields → H.l.party ∈ S → o = H.entryAt X b (.octets S)) : body l b o tags = H.messageAt X b := by
  rw [body_octets' same fc kn ft ok lt cn made hτ, Here.messageAt]
  refine List.flatMap_congr fun g hg => ?_
  obtain ⟨hg, sn⟩ := List.mem_filter.1 hg
  cases g <;> first | rfl | exact congrArg (· ++ _) (oct _ hg (of_decide_eq_true sn))
theorem took_move {O Q β : Type} {R : Q → Type} {a : Run G O O Q R β} {k s b r handed} {τ : Party G → Tagged → Mac}
    (fc : Facing f H) (kn : Knows' H.l) (ft : Fitted H) (ok : RoundOk H.l) (bk : H.ReadsBack X) (lt : Later H.l)
    (w : a.wait = some k) (hd : a.log.head? = some (s, b)) (pa : a.party = H.l.party) (last : b.entry a.party = H.l.last.entry a.party)
    (se : s.echo = H.echo ∧ s.lists = H.lists ∧ s.spread = H.spread) (hx : H.l.cut c p = some x)
    (lst : (if s.spread then handed false else r.list) = (H.landingAt X x c).lst)
    (hτ : ∀ j ∈ H.echo.erase H.l.party, ∀ g ∈ H.l.fields, isTagged g → ∀ y : Bytes, y.length ≤ 2 ^ 32 →
      List.ofFn (τ j (.inl (text (nameOf g) ++ H.l.picks, y))) = H.tagAt X (nameOf g) j H.l.party y) :
    let o := Sessions.took a r handed fun j e => decide (tagIn x j = τ j (N.wire.said f j e))
    match H.testAt X c p with
    | .ok x' => x' = x ∧ o = some (.inr (k r (H.landingAt X x c).lst))
    | .error _ => ∃ z, o = some (.inl z) := by
  intro o
  have eo : o = some (if H.lists ∧ (H.landingAt X x c).lst H.l.party ≠ H.l.last.entry H.l.party then .inl .quiet else
      ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min.elim (.inr (k r (H.landingAt X x c).lst)) (.inl <| .complaint ·)) := by
    simp only [o, Sessions.took, w, hd]
    rw [lst, last, pa, se.1, se.2.1, filter_congr (q := (· ∈ H.spoiledAt X x)) fun j hj => ?_]
    obtain ⟨g, hg, tg, sr⟩ := ft.sources j hj
    obtain ⟨cn, sp⟩ := source_at' (X := X) ft kn ok hx hg tg sr
    rw [sp, said_eq' fc kn hg tg cn, ← hτ j hj g hg tg _ (entry_short ok hg tg ..), decide_eq_false_iff_not, Ne, List.ofFn_inj]
  clear_value o
  unfold Here.testAt
  rw [hx]
  dsimp only
  by_cases u : ∃ y ∈ x.listed H.l.party, y.2 ≠ H.entryAt X H.l.last y.1
  · rw [if_pos u]
    obtain ⟨⟨g, y⟩, hy, ne⟩ := u
    obtain ⟨hg, li, sn⟩ := Refine.Moulin.listed_mem ok hx hy
    have nn : g ≠ .nonces := fun e => (lt g hg).1 (by rw [e])
    obtain ⟨v, hv⟩ := Refine.Moulin.bytes_pack ok hx hg li nn sn
    have ey : y = x.bytes H.l.party := by rw [Cut.bytes, Option.mem_def.1 hy]; rfl
    have en : H.entryAt X H.l.last g = MoulinMajority.pack (g.entry H.l.task H.l.party) (H.l.last.entry H.l.party) := by
      cases g <;> first | rfl | exact absurd rfl nn | cases li
    dsimp only at ne hg li sn hv
    rw [ey, hv, en] at ne
    obtain ⟨l1, l2⟩ := ft.own g hg li sn fun e => ne (by rw [e]; rfl)
    refine ⟨.quiet, eo.trans (congrArg some (if_pos ⟨l1, fun e => ne ?_⟩))⟩
    rw [landing_lst, if_neg l2] at e
    rw [← e, show (H.landingAt X x c).r.list H.l.party = _ from Refine.Moulin.list_eq ok hx (l' := H.linkAt X x c) rfl _ _ _ hg li sn, hv,
      Byte.unpack_pack, Byte.pack_cut]
  · rw [if_neg u]
    rw [if_neg fun h => h.2 (bk x c p hx (by simpa using u) h.1)] at eo
    rcases m : ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min with _ | j <;> rw [m] at eo
    · exact ⟨rfl, eo⟩
    · dsimp only
      by_cases z : H.l.task.attempts = 0
      · rw [if_pos z]; exact ⟨_, eo⟩
      · rw [if_neg z]; exact ⟨_, eo⟩


/-! ## The rounds -/
/-- The fields of round n + 1. -/
def fieldsAt (t : MoulinMajority.Task G) : ℕ → List (MoulinMajority.Field G)
  | 0 => [.nonces, .ciphertexts t.partyList t.receiverList, .ciphertexts t.receiverList (partyList t)] | 1 => [.deal false, .deal true]
  | 2 => [.echo "dealt" (partyList t) (partyList t)] | 3 => [.sum t.partyList [(false, 2960), (true, 1312)]]
  | 4 => [.echo "coin" t.partyList (partyList t) [(false, 16), (true, 32)]] | 5 => [.echo "rows" (partyList t) t.receiverList [(false, 16), (true, 32)]]
  | 6 => [.echo "stored" t.receiverList t.receiverList] | _ => []
theorem rounds_move (ht : t = .reshare S key ρ) (n : ℕ) : t.rounds.getD n [] = fieldsAt t n := by
  subst ht
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl
theorem fields_move (ht : l.task = .reshare S key ρ) (hz : l.attempts = 0) : l.fields = fieldsAt l.task l.n := (if_pos hz).trans (rounds_move ht _)
theorem later_move (ht : l.task = .reshare S key ρ) (hz : l.attempts = 0) (n0 : l.n ≠ 0) : Later l := by
  rw [Later, fields_move ht hz]
  generalize l.n = n at n0
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [fieldsAt] at n0 ⊢
theorem no_octets (n S) : .octets S ∉ fieldsAt t n := by rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [fieldsAt]
theorem form_rows {nm : Bytes} (a : nm ≠ text "T" ∧ nm ≠ text "gate") (b : nm.take 1 ≠ text "w") : formOf nm (Form.size [(false, 16), (true, 32)]) = [(false, 16), (true, 32)] := by
  rw [formOf, if_neg a.1, if_neg a.2, if_neg b, if_pos (by simp [Form.size, width])]
theorem knows_move (ht : l.task = .reshare S key ρ) (hz : l.attempts = 0) (hp : l.picks = []) : Knows' l := by
  have t1 : ∀ w ∈ ["dealt", "stored", "coin", "rows"], (text w ≠ text "T" ∧ text w ≠ text "gate") ∧ (text w).take 1 ≠ text "w" ∧ (text w).length < 2 ^ 64 := by decide
  have t0 : (text "").length < 2 ^ 64 := by decide
  have e := fields_move ht hz
  generalize l.n = n at e
  refine ⟨fun g hg g' hg' u u' => ?_, fun g hg u j y => ?_, fun g hg => ?_⟩ <;> rw [e] at hg
  · rw [e] at hg'
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp only [fieldsAt, List.mem_cons, List.not_mem_nil, or_false] at hg hg' <;>
      first | exact hg.trans hg'.symm | (rcases hg with rfl | rfl | rfl <;> cases u)
  · rw [hp, List.append_nil]
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp only [fieldsAt, List.mem_cons, List.not_mem_nil, or_false] at hg
    · rcases hg with rfl | rfl | rfl <;> cases u
    · rcases hg with rfl | rfl <;> cases u
    · subst hg; simpa [formAt, Field.entry, nameOf] using back_nil (t1 "dealt" (by simp)).1 (t1 "dealt" (by simp)).2.1 y
    · subst hg; cases u
    · subst hg; simpa [formAt, Field.entry, nameOf] using back_form (form_rows (t1 "coin" (by simp)).1 (t1 "coin" (by simp)).2.1) y
    · subst hg; simpa [formAt, Field.entry, nameOf] using back_form (form_rows (t1 "rows" (by simp)).1 (t1 "rows" (by simp)).2.1) y
    · subst hg; simpa [formAt, Field.entry, nameOf] using back_nil (t1 "stored" (by simp)).1 (t1 "stored" (by simp)).2.1 y
  · rw [hp, List.append_nil]
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp only [fieldsAt, List.mem_cons, List.not_mem_nil, or_false] at hg
    · rcases hg with rfl | rfl | rfl <;> exact t0
    · rcases hg with rfl | rfl <;> exact t0
    · subst hg; exact (t1 "dealt" (by simp)).2.2
    · subst hg; exact t0
    · subst hg; exact (t1 "coin" (by simp)).2.2
    · subst hg; exact (t1 "rows" (by simp)).2.2
    · subst hg; exact (t1 "stored" (by simp)).2.2
theorem round_move (ht : t = .reshare S key ρ) (d : ℕ) : roundAt t d = (t, fieldsAt t d) := by rw [← rounds_move ht]; subst ht; simp [roundAt, Task.slots]
theorem rounding_move (ht : t = .reshare S key ρ) (e : H.l.task = t) (hn : H.l.n = d) (hz : H.l.attempts = 0) : Rounding t d H :=
  rounding_early e hn hz (.inl (by rw [ht]; rfl))
theorem fits_move (h : Sound t) {n : ℕ} (hn : 2 ≤ n) (i : Party G) (o : ℕ) : ((fieldsAt t n).map (partSize t i o)).sum ≤ 2 ^ 25 - 48 := by
  have e1 : ((partyList t).erase i).length ≤ 256 := List.length_erase_le.trans h.size_le
  have e2 : (t.receiverList.erase i).length ≤ 128 := List.length_erase_le.trans h.news_le
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> first | omega | skip
  all_goals simp only [fieldsAt, partSize, Field.entry, Field.targets, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.append_nil, if_true, Bool.false_eq_true, if_false, ite_self]
  all_goals omega
theorem code_move {past : List (Broadcast G)} (ht : t = .reshare S key ρ) (h : Sound t) (hd : past ≠ []) (y : Inner G) :
    List.ofFn (N.wire.code t i past y) = body (linkAt t (past.length + 1) i) y.1 [] y.2.2 ∧ 48 + (List.ofFn (N.wire.code t i past y)).length ≤ 2 ^ 25 := by
  refine ⟨?_, by rw [List.length_ofFn]; exact N.wire.fits ..⟩
  have no : ∀ S, .octets S ∉ (linkAt t (past.length + 1) i).fields := fun S => by rw [linkAt_fields, round_move ht]; exact no_octets _ S
  have fit : (body (linkAt t (past.length + 1) i) {} (List.replicate (64 * t.audits) 0) 0).length ≤ 2 ^ 25 - 48 := by
    rw [body_size, linkAt_task, linkAt_party, linkAt_fields, round_move ht]
    exact (sum_filter_le ..).trans (fits_move h (by have := List.length_pos_iff.2 hd; omega) i _)
  have e : N.wire.size t i past = (body (linkAt t (past.length + 1) i) y.1 [] y.2.2).length :=
    (min_eq_left fit).trans (body_length _ _ _ _ _ fun S a => absurd a (no S))
  refine List.ext_getElem (by rw [List.length_ofFn, e]) fun k h1 h2 => ?_
  rw [List.getElem_ofFn]
  exact (congrArg (List.getD · k 0) (Keys.body_free no ..)).trans (List.getD_eq_getElem _ _ h2)

/-! ## The steps against their rounds -/
/-- The step with these senders of its echo and this message fits round n + 1. A party that goes on hears each sender. -/
structure Fit (t : MoulinMajority.Task G) (i : Party G) (n : ℕ) (echo : Finset (Party G)) (lists : Bool) (b : Message G) : Prop where
  sends : ∀ g ∈ fieldsAt t n, isTagged g → i ∈ g.senders t → i ∈ echo
  canon : ∀ g ∈ fieldsAt t n, isTagged g → i ∈ g.senders t → ∀ j, b.entry j = cut (Form.span (g.entry t i)) (b.entry i)
  own : ∀ g ∈ fieldsAt t n, isListed g → i ∈ g.senders t → g.entry t i ≠ [] → lists
  sources : n ≠ 5 ∨ i ∈ t.receivers → ∀ j ∈ echo.erase i, ∃ g ∈ fieldsAt t n, isTagged g ∧ j ∈ g.sources t i
theorem flat (n) : ∀ g ∈ fieldsAt t n, isSpread g = false := by rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [fieldsAt, isSpread]
theorem Fit.canon' {echo lists b} (h : Fit l.task l.party l.n echo lists b) (e : l.fields = fieldsAt l.task l.n) : Canon l b := fun g hg tg sn j => by
  rw [e] at hg; rw [flat _ g hg]; exact h.canon g hg tg sn j
theorem Fit.fitted (h : Fit H.l.task H.l.party H.l.n H.echo H.lists H.l.last) (e : H.l.fields = fieldsAt H.l.task H.l.n) (sp : H.spread = false)
    (go : H.l.n ≠ 5 ∨ H.l.party ∈ H.l.task.receivers) : Fitted H := by
  refine ⟨?_, ?_, fun g hg _ => ?_, fun g hg u v w => ?_⟩ <;> try rw [e] at *
  exacts [h.sources go, h.sends, sp.trans (flat _ g hg).symm, ⟨h.own g hg u v w, by simp [sp]⟩]
theorem zero_cut (n : ℕ × ℕ) : (0 : Vals) = cut n 0 := by funext k; simp [cut, Prod.ext_iff]
theorem narrow_cut (x) : ResharingField.narrow x = cut (16, 32) (ResharingField.narrow x) := funext fun k => by
  refine Prod.ext ?_ ?_ <;> simp only [cut] <;> split_ifs with c <;> first | rfl | exact dif_neg c
theorem all_mem : j ∈ partyList t ↔ j ∈ t.parties ∪ t.receivers := by rw [Refine.Moulin.mem_partiesOf, mem_union]
theorem fit_plain (n) (hn : n = 1 ∨ n = 3) (b) : Fit t i n ∅ false b := by
  rcases hn with rfl | rfl <;> refine ⟨fun g hg u => ?_, fun g hg u => ?_, fun g hg u => ?_, fun _ j m => by simp at m⟩ <;>
    simp only [fieldsAt, List.mem_cons, List.not_mem_nil, or_false] at hg <;> rcases hg with rfl | rfl <;> cases u
theorem fit_echo {n w} {A B : List (Party G)} {F : MoulinMajority.Form} {echo : Finset (Party G)} {lists : Bool} {b} (e : fieldsAt t n = [.echo w A B F]) (a : ∀ j, j ∈ A ↔ j ∈ echo)
    (hb : n ≠ 5 ∨ i ∈ t.receivers → i ∈ B) (cn : i ∈ A → ∀ j, b.entry j = cut (Form.span F) (b.entry i)) (li : i ∈ A → F ≠ [] → lists) : Fit t i n echo lists b := by
  have en : (Field.echo w A B F).entry t i = F := by simp [Field.entry]
  refine ⟨fun g hg _ m => ?_, fun g hg _ m => ?_, fun g hg _ m => ?_, fun go j m => ⟨_, by rw [e]; exact List.mem_singleton_self _, rfl, ?_⟩⟩
  rotate_left 3
  · exact (mem_sources rfl).2 ⟨(a j).2 (mem_of_mem_erase m), (List.mem_erase_of_ne (ne_of_mem_erase m).symm).2 (hb go)⟩
  all_goals rw [e] at hg; obtain rfl := List.mem_singleton.1 hg
  exacts [(a i).1 m, en.symm ▸ cn m, en.symm ▸ li m]
variable (hi : i ∈ t.parties ∪ t.receivers)
include hi
theorem fit_lock (o) : Fit t i 2 (locking t).echo (locking t).lists ((locking t).body o) :=
  fit_echo rfl (fun _ => all_mem) (fun _ => all_mem.2 hi) (fun _ _ => zero_cut _) fun _ u => (u rfl).elim
theorem fit_coin {o} (td : Tidy o) : Fit t i 4 (coining t i).echo (coining t i).lists ((coining t i).body o) :=
  fit_echo rfl (fun _ => mem_olds) (fun _ => all_mem.2 hi) (fun m _ => by
    show (if i ∈ t.parties then _ else _) = cut _ (if i ∈ t.parties then _ else _)
    rw [if_pos (mem_olds.1 m)]; exact td.2.symm) fun m _ => decide_eq_true (mem_olds.1 m)
theorem fit_rows (r o) : Fit t i 5 (rowing t i r).echo (rowing t i r).lists ((rowing t i r).body o) :=
  fit_echo rfl (fun _ => all_mem) (fun u => mem_news.2 (u.resolve_left (by simp))) (fun m _ => by
    show (if i ∈ _ then _ else _) = cut _ (if i ∈ _ then _ else _)
    rw [if_pos hi]; exact narrow_cut _) fun m _ => decide_eq_true hi
omit hi in
theorem fit_store (hn : i ∈ t.receivers) (o) : Fit t i 6 (storing' t).echo (storing' t).lists ((storing' t).body o) :=
  fit_echo rfl (fun _ => mem_news) (fun _ => mem_news.2 hn) (fun _ _ => zero_cut _) fun _ u => (u rfl).elim
end Refine.MoulinSealedBound.ChosenMoves.Rounds
