import Refine.Freshet.Proof.Links.Strip
/-! # Tags, columns and dealings on states without secrets -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid Oracle
open Refine.RangeKeys.Bridge (ofFn_get cut_flatten flatten_length)
variable {g : Group} {κ : Fin Y.U} {l j : Party Y} {R : Fresh Y} {t : Kept Y} {c : Ask} {s : Session} {O O' : Oracles}

section General
omit [Lock]
variable {Q α β : Type} {V : Q → Type}
theorem each_map {n : ℕ} (φ : Fin n → α → β) (f : Fin n → Prog Q V α) : each n (fun i => φ i <$> f i) = (fun v i => φ i (v i)) <$> each n f := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim ..)
  | succ n ih =>
    simp only [each_succ, ih, bind_map_left, _root_.map_bind, map_pure]
    exact congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg _ (funext fun i => by cases i using Fin.cases <;> rfl)))
theorem comm_each {γ δ : Type} {n : ℕ} (φ : Fin n → α → β) {f : Fin n → Prog Q V α} {f' : Fin n → Prog Q V β} {k : (Fin n → α) → Prog Q V γ}
    {k' : (Fin n → β) → Prog Q V δ} {F : γ → δ} (h : ∀ i, f' i = φ i <$> f i) (h' : ∀ w, k' (fun i => φ i (w i)) = F <$> k w) :
    each n f' >>= k' = F <$> (each n f >>= k) := by
  rw [funext h, each_map, bind_map_left, _root_.map_bind]; exact congrArg _ (funext h')
theorem leaves_each {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Prog Q V α} (h : ∀ i, Leaves (P i) (f i)) : Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact leaves_bind (h 0) fun a ha => leaves_bind (ih fun i => h i.succ) fun v hv i => by cases i using Fin.cases; exacts [ha, hv _]
theorem vec_val {l : List α} (h : l.length ≤ Usize.max) : (vec l).deref.val = l := by
  simp [alloc.vec.Vec.deref, vec, dif_pos h]
theorem vec_val' {l : List α} (h : l.length ≤ Usize.max) : (vec l).val = l := by simp [vec, dif_pos h]
theorem tag_length (b k d) : (tagOf O b k d).length = 32 := by unfold tagOf stamp echoTag; split <;> exact Echo.dig_length ..
theorem stamp_length (k d) : (stamp O k d).length = 32 := Echo.dig_length ..
theorem spoiled {y : Bytes} (h : y.length = 32) : y.map (· + 1) ≠ y := fun e => by
  obtain ⟨u, y, rfl⟩ := List.exists_cons_of_length_eq_add_one h
  exact absurd (List.cons.inj e).1 (by simp)
theorem tail_stamp (y z : Bytes) (h : z.length = 32) : (y ++ z).take ((y ++ z).length - 32) = y ∧ (y ++ z).drop ((y ++ z).length - 32) = z := by
  have : (y ++ z).length - 32 = y.length := by simp [h]
  rw [this]; simp
end General
theorem bare_out (k : Links) (hj : j ∈ Y.C) : (bareLinks (Y := Y) s k).out[j.val]! = k.out[j.val]! := by
  have f : ¬ Fair Y j := by rw [fair_iff]; exact not_not.2 hj
  by_cases c : j.val < k.out.length
  · rw [bareLinks, idx_get c, if_neg f]
  · simp [bareLinks, c]
theorem bare_back (k : Links) {i : ℕ} (hj : ¬ (Fair Y i ∧ k.heard[i]! = true)) : (bareLinks (Y := Y) s k).back[i]! = k.back[i]! := by
  by_cases c : i < k.back.length
  · rw [bareLinks, idx_get c, if_neg hj]
  · simp [bareLinks, c]

/-- The string that stands for x under the keys without secrets. -/
def turn (s : Session) (l : Party Y) (k : Links) (b : Bool) (j : Party Y) (d x : Bytes) : Bytes :=
  if j ∉ Y.C ∧ j ≠ l ∧ k.heard[j.val]! = true then
    let y := tagOf Y.O b (bareLinks (Y := Y) s k).back[j.val]! d; if x = tagOf Y.O b k.back[j.val]! d then y else y.map (· + 1) else x
theorem turn_iff {k : Links} {b d x} (hl : j ≠ l) (h : k.heard[j.val]! = true) :
    turn s l k b j d x = tagOf Y.O b (bareLinks (Y := Y) s k).back[j.val]! d ↔ x = tagOf Y.O b k.back[j.val]! d := by
  unfold turn
  split
  · dsimp only; split
    · exact iff_of_true rfl ‹_›
    · exact iff_of_false (spoiled (tag_length ..)) ‹_›
  · rename_i c
    rw [bare_back k fun e => c ⟨(fair_iff j).1 e.1, hl, h⟩]
theorem hold_turn (ok : Y.Ok) (hg : g.s = Y.s) {k : Links} (me : k.me = l + 1) (d : Bytes) (tags : Slice U8) :
    (bareLinks (Y := Y) s k).hold Y.O g d (bytes (if tags.val.length = 32 * Y.s.n then
      (vec (unbytes (List.ofFn fun j => turn s l k false j d (cut (bytes tags.val) (32 * j.val) 32)).flatten)).deref else tags).val) =
      k.hold Y.O g d (bytes tags.val) := by
  split
  swap
  · rename_i c
    rw [Links.hold, Links.hold, if_pos (by simpa [hg, bytes] using c), if_pos (by simpa [hg, bytes] using c)]
  rename_i c
  have len (j : Party Y) : (turn s l k false j d (cut (bytes tags.val) (32 * j.val) 32)).length = 32 := by
    unfold turn; split
    · dsimp only; split <;> simp [tag_length]
    · have := j.isLt
      simp only [cut, bytes, List.length_take, List.length_drop, List.length_map, c]; omega
  have all := flatten_length _ len
  rw [vec_val (by rw [unbytes_length, all, ← c]; exact tags.property), bytes_unbytes, Links.hold, Links.hold, all, hg,
    show (bytes tags.val).length = 32 * Y.s.n by simpa [bytes] using c]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine ite_congr (congrArg (fun L : List ℕ => _ ≤ 1 + L.length) (List.filter_congr fun i hi => ?_)) (fun _ => rfl) fun _ => rfl
  have := cut_flatten _ len ⟨i, List.mem_range.1 hi⟩
  refine decide_eq_decide.2 (and_congr_right fun ne => and_congr_right fun h => ?_)
  rw [this]
  exact turn_iff (b := false) (fun e => ne (by rw [show (bareLinks (Y := Y) s k).me = _ from me, ← e])) h

/-- The columns with the stamps of the keys k. -/
def restamp (k : Links) (r : List Bytes) : List Bytes := r[0]! :: .ofFn fun j : Party Y => let c := r[j.val + 1]!; let y := c.take (c.length - 32)
  if j ∈ Y.C ∨ c = [] then c else y ++ stamp Y.O k.out[j.val]! y
theorem shows_strip {x : DealEchoed} {tags tags' : Slice U8}
    (h : (bareLinks (Y := Y) x.session x.held.links).hold Y.O g x.deal (bytes tags'.val) = x.held.links.hold Y.O g x.deal (bytes tags.val)) :
    serves g κ l R (strip t) (stripL (Y := Y) (.echoed x)) (.spares tags') =
      (fun v => retold (restamp (Y := Y) (bareLinks (Y := Y) x.session x.held.links)) (stripV v)) <$> serves g κ l R t (.echoed x) (.spares tags) := by
  have gt (lo hi) : Spares.gate Y.O g { stripE (Y := Y) x with held := { (stripE (Y := Y) x).held with low := lo, high := hi } } (bytes tags'.val) =
      Spares.gate Y.O g { x with held := { x.held with low := lo, high := hi } } (bytes tags.val) := congrArg (fun u => x.session.on g >>= fun _ => u) h
  cases e : Spares.gate Y.O g x (bytes tags.val) with
  | error =>
    simp only [serves, shows, stripL, Spares.spares_eq, e, show Spares.gate Y.O g (stripE (Y := Y) x) _ = _ from (gt x.held.low x.held.high).trans e]
    rfl
  | ok _ =>
    have A (lo hi) : Spares.gate Y.O g { x with held := { x.held with low := lo, high := hi } } (bytes tags.val) = _ := e
    simp only [serves, shows, stripL, under, step, Spares.spares_eq, e, A, fun lo hi => (gt lo hi).trans e,
      show Spares.gate Y.O g (stripE (Y := Y) x) _ = _ from (gt x.held.low x.held.high).trans e, Except.map]
    refine comm_bind fun v => ?_
    let φ (j : Party Y) (c : Bytes) := let y := c.take (c.length - 32)
      if j ∈ Y.C ∨ c = [] then c else y ++ stamp Y.O (bareLinks (Y := Y) x.session x.held.links).out[j.val]! y
    refine comm_each φ (fun j => ?_) fun w => ?_
    · refine comm_ite (fun _ => by rw [map_pure]; simp [φ]) fun _ => comm_bind fun w => ?_
      rw [map_pure]
      refine congrArg pure ?_
      by_cases c : j ∈ Y.C
      · simp only [φ, c, true_or, if_true, stripE, bare, bare_out _ c]
      · simp only [φ, c, false_or, if_false]
        rw [if_neg (List.append_ne_nil_of_right_ne_nil _ (List.ne_nil_of_length_pos (by rw [stamp, Echo.dig_length]; decide))),
          (tail_stamp _ _ (stamp_length ..)).1]; rfl
    · rw [map_pure]
      refine congrArg pure ?_
      simp only [retold, stripV, restamp, Option.map_some, Except.map, List.getElem!_cons_zero, List.getElem!_cons_succ, ofFn_get]
      rfl
theorem shows_stamped (x : DealEchoed) (tags) : Leaves (fun v => (v.1 = .gone ∧ ∃ e, v.2.1 = some (.error e)) ∨
    (∃ z, v.1 = .spared z) ∧ ∃ r, v.2.1 = some (.ok (r, none)) ∧ restamp (Y := Y) x.held.links r = r) (serves g κ l R t (.echoed x) (.spares tags)) := by
  simp only [serves, shows]
  split
  · exact .inl ⟨rfl, _, rfl⟩
  refine leaves_any _ fun v => leaves_bind (leaves_each (P := fun j c => c = [] ∨ ∃ y, c = y ++ stamp Y.O x.held.links.out[j.val]! y) fun j => ?_)
    fun w hw => .inr ⟨⟨_, rfl⟩, _, rfl, ?_⟩
  · split
    · exact .inl rfl
    · exact leaves_any _ fun _ => .inr ⟨_, rfl⟩
  · simp only [restamp, List.getElem!_cons_zero, List.getElem!_cons_succ, ofFn_get]
    refine congrArg (_ :: List.ofFn ·) (funext fun j => ?_)
    split
    · rfl
    · rename_i c
      obtain ⟨y, e⟩ := (hw j).resolve_left fun e => c (.inr e)
      rw [e, (tail_stamp _ _ (stamp_length ..)).1]

/-! ## Showing -/
theorem show_strip (ok : Y.Ok) (hg : g.s = Y.s) (hl : l ∉ Y.C) {z : Spared} (d) (k : Sieved t κ l z) (len : ∀ j, ∀ e ∈ ends t κ j l, e.1.length = 64)
    (ses : z.earlier.session.me = l + 1) (some : ∀ j : Party Y, j.val + 1 ∈ z.earlier.counted → j ∉ Y.C → ∃ e ∈ (t.notes κ j).links l,
      e.sid = z.earlier.session.sid ∧ (z.earlier.held.links.heard[j.val]! = true ∨ j = l))
    (none : ∀ j ∈ Y.C, (t.notes κ j).links l = none) (size : z.earlier.held.sieves.length = Y.s.n) :
    serves g κ l R (strip t) (stripL (Y := Y) (.spared z)) (.show d) = stripV <$> serves g κ l R t (.spared z) (.show d) := by
  have e : (filledIn t κ l (stripS (Y := Y) z)).show (shower (fun j => ((strip t).notes κ j).links l) l) g (bytes d.val) =
      (filledIn t κ l z).show (shower (fun j => (t.notes κ j).links l) l) g (bytes d.val) := by
    have len₁ : ∀ j, ∀ e ∈ (t.notes κ j).links l, e.sid.length = 64 := fun j e he =>
      len j (e.sid, e.secret) (by rw [ends, Option.mem_def.1 he]; rfl)
    have len₂ : ∀ j, ∀ e ∈ ((strip t).notes κ j).links l, e.sid.length = 64 := fun j e he => by
      obtain ⟨e', he', rfl⟩ := Option.mem_map.1 he; exact len₁ j e' he'
    unfold Spared.show
    refine congrArg _ (funext fun _ => ite_congr rfl (fun _ => rfl) fun p => congrArg _ (List.flatMap_congr fun i hi => ?_))
    have hc := not_not.1 (not_or.1 p).2 hi
    obtain ⟨j, rfl, small, key, off⟩ := k.2 i hc
    simp only [filledIn, Nat.add_sub_cancel, stripS, stripE, k.1]
    have sv : (bare (Y := Y) z.earlier.session z.earlier.held).sieves[j.val]! = _ := idx_get (by rw [size]; exact j.isLt)
    by_cases hj : j ∈ Y.C
    · have he := none j hj
      rw [sv, if_neg fun c => (fair_iff j).1 c.1 hj]
      obtain ⟨sid, hs, pre⟩ := off (by rw [ends, he]; rfl)
      have tk : (z.earlier.held.sieves[j.val]!).take 66 = pair sid (j + 1) (l + 1) := by
        obtain ⟨u, e⟩ := pre; rw [← e]; exact List.take_left' (by simp [pair, hs])
      have miss {E : Party Y → Option (Link Y)} (hE : ∀ j, ∀ e ∈ E j, e.sid.length = 64) (c : E j = .none) :=
        leaves_same (O := shower E l) (O' := Y.O) (g := g) (sh := shapeOf (Y.sh κ)) (key := z.earlier.held.sieves[j.val]!) fun s hs' x hx =>
          marked_miss (only_shower _ l).mono (shower_off ok hE l c hs (tk ▸ hx))
            (by revert hs'; generalize s = s; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> decide)
      have he' : ((strip t).notes κ j).links l = .none := by simp only [strip, stripN, wiped, he]; rfl
      rw [(miss len₁ he).1, (miss len₁ he).2, (miss len₂ he').1, (miss len₂ he').2]
    · obtain ⟨e, he, es, heard⟩ := some j hc hj
      have he' : ((strip t).notes κ j).links l = .some { e with secret := [] } := by simp only [strip, stripN, wiped, Option.mem_def.1 he]; rfl
      have r₁ := leaves_read (g := g) ok κ (sizes ok hg κ).lots e j l (len₁ j e he) (leaves_marked (O := Y.O) (only_shower _ l).mono (shower_leaves ok len₁ l he))
      have r₂ := leaves_read (g := g) ok κ (sizes ok hg κ).lots _ j l (len₂ j _ he') (leaves_marked (O := Y.O) (only_shower _ l).mono (shower_leaves ok len₂ l he'))
      rw [sv, if_pos ⟨(fair_iff j).2 hj, heard.imp_right fun c => by rw [ses, c]⟩, key (e.sid, e.secret) (by rw [ends, Option.mem_def.1 he]; rfl), ses, ← es]
      refine congrArg₂ _ ((r₂ _).1.trans (r₁ _).1.symm) (List.flatMap_congr fun b hb => ?_)
      exact ((r₂ _).2 ⟨b, small b hb⟩).trans ((r₁ _).2 ⟨b, small b hb⟩).symm
  simp only [serves, stripL, Show.under_show]
  exact congrArg (fun w : Except Spec.Abort Bytes =>
    (pure (plainly (.spared (stripS (Y := Y) z), .some (w.map fun y => ([y], .none))) (strip t)) : Below Y _)) e

/-! ## The vouch -/
def stripO (x : Prepare.Opened) : Prepare.Opened := { x with links := bareLinks (Y := Y) x.session x.links }
theorem closing_strip {x : Prepare.Opened} {req : Slice U8} {cols cols' : Strings} {keys tb} (ag : Agree O' O (fixedLabels ++ formLabels))
    (h : Vouch.sent O' (stripO (Y := Y) x) (owned cols'.val) = Vouch.sent O x (owned cols.val)) :
    Vouch.closing g κ l (stripO (Y := Y) x) (bytes req.val) (strip t) R (.vouch req cols') (owned cols'.val) O' keys tb =
      stripV <$> Vouch.closing g κ l x (bytes req.val) t R (.vouch req cols) (owned cols.val) O keys tb := by
  have dec (seed) : (stripO (Y := Y) x).decodeRows O' g (owned cols'.val) seed = x.decodeRows O g (owned cols.val) seed := by
    rw [Vouch.decodeRows_eq, Vouch.decodeRows_eq, h, ag.coins]; rfl
  have tab : Vouch.tabulate O' g (stripO (Y := Y) x) (bytes req.val) = Vouch.tabulate O g x (bytes req.val) := by
    unfold Vouch.tabulate tableFrom Plan.keys
    rw [ag.commit, ag.readTable]; rfl
  have st : under g κ l R O' (.opened (stripO (Y := Y) x)) (.vouch req cols') = under g κ l R O (.opened x) (.vouch req cols) := by
    simp only [under, Vouch.step_eq, tab, Vouch.rowsFor, dec, ag.onceSeed]; rfl
  have fin : stripL (Y := Y) (under g κ l R O (.opened x) (.vouch req cols)).1 = (under g κ l R O (.opened x) (.vouch req cols)).1 := by
    simp only [under, step, next]; split <;> rfl
  unfold Vouch.closing
  simp only [st, dec]
  generalize under g κ l R O (.opened x) (.vouch req cols) = y at fin
  split
  · refine comm_ite (fun _ => rfl) fun _ => comm_bind fun _ => comm_bind fun _ => comm_bind fun _ => comm_bind fun _ => ?_
    rw [map_pure, stripV, fin]; rfl
  · rw [map_pure, stripV, plainly, plainly, fin]
theorem vouches_strip {x : Prepare.Opened} {req : Slice U8} {cols cols' : Strings} (h : ∀ T pd, let n := t.notes κ l
      Vouch.sent (tabled g.a T κ n.sid [] pd (Vouch.keptPads (strip t) κ l (stripO (Y := Y) x))) (stripO (Y := Y) x) (owned cols'.val) =
        Vouch.sent (tabled g.a T κ n.sid [] pd (Vouch.keptPads t κ l x)) x (owned cols.val)) :
    serves g κ l R (strip t) (stripL (Y := Y) (.opened x)) (.vouch req cols') = stripV <$> serves g κ l R t (.opened x) (.vouch req cols) := by
  show vouches g κ l R (strip t) (stripO (Y := Y) x) _ _ _ = stripV <$> vouches g κ l R t x _ _ _
  cases hπ : (t.notes κ l).plan with
  | none => unfold vouches; simp only [hπ, show ((strip t).notes κ l).plan = _ from hπ]; rfl
  | some π =>
  rw [Vouch.vouches_eq hπ, Vouch.vouches_eq (t := strip t) hπ]
  refine comm_bind fun T₁ => comm_bind fun T₂ => comm_bind fun T₃ => ?_
  exact closing_strip (tabled_forms (only_pads _ _).mono (only_pads _ _).mono) (h T₃ _)
theorem sent_turn (ok : Y.Ok) {x : Prepare.Opened} {cols : Strings} (short : ∀ c ∈ cols.val, Short c.val) (me : x.session.me = l + 1)
    (len : x.links.back.length = Y.s.n ∧ x.links.heard.length = Y.s.n) (linked : ∀ i : Party Y, if x.links.heard[i.val]! = true then
      i ≠ l ∧ pair x.session.sid (i + 1) (l + 1) <+: x.links.back[i.val]! else x.links.back[i.val]! = zeros 98) (T pd sid) :
    Vouch.sent (tabled g.a T κ sid [] pd (Vouch.keptPads (strip t) κ l (stripO (Y := Y) x))) (stripO (Y := Y) x)
      (owned (vec (cols.val.mapIdx fun i c => ((partyAt Y (i + 1)).map fun j => vec (unbytes (
        let c := (owned cols.val)[j.val]!; let y := c.take (c.length - 32)
        if j.val < cols.val.length then y ++ turn x.session l x.links true j y (c.drop (c.length - 32)) else []))).getD c)).deref.val) =
      Vouch.sent (tabled g.a T κ sid [] pd (Vouch.keptPads t κ l x)) x (owned cols.val) := by
  funext i
  rw [vec_val (by rw [List.length_mapIdx]; exact cols.property)]
  unfold Vouch.sent
  refine ite_congr rfl (fun _ => rfl) fun ne => ite_congr (by simp [owned, stripO, bareLinks]) (fun h => ?_) fun _ => rfl
  obtain ⟨lt, heard⟩ := h
  have big : i - 1 < Y.s.n := by by_contra c; simp [len.2, c] at heard
  obtain ⟨j, hj⟩ : ∃ j : Party Y, i - 1 = j := ⟨⟨_, big⟩, rfl⟩
  have fx (k) (hk : Oracle.Fair k) := (tabled_fixed (a := g.a) (T := T) (κ := κ) (sid := sid) (own := []) (pd := pd) hk).stamp
  rw [hj] at heard
  have lj := linked j
  rw [if_pos heard] at lj
  simp only [Opened.uncover, hj, fx (Vouch.keptPads t κ l x) (only_pads _ _).mono, fx (Vouch.keptPads (strip t) κ l (stripO (Y := Y) x)) (only_pads _ _).mono]
  by_cases out : j.val < cols.val.length
  swap
  · have e (L : List (alloc.vec.Vec U8)) (h : L.length = cols.val.length) : (owned L)[j.val]! = [] := by simp [owned, h, out]; rfl
    have z (k : Bytes) : List.drop (([] : Bytes).length - 32) [] ≠ stamp Y.O k (List.take (([] : Bytes).length - 32) []) := fun c => by
      have := congrArg List.length c; rw [stamp_length] at this; cases this
    rw [e _ List.length_mapIdx, e _ rfl, if_pos (z _), if_pos (z _)]
  have sh : ((owned cols.val)[j.val]!).length < 2 ^ 61 := by
    have := short _ (List.getElem_mem out)
    simpa [owned, out, bytes, Short] using this
  generalize hc : (owned cols.val)[j.val]! = c at sh
  have tl : (turn x.session l x.links true j (c.take (c.length - 32)) (c.drop (c.length - 32))).length ≤ 32 := by
    unfold turn; split
    · dsimp only; split <;> simp [tag_length]
    · simp only [List.length_drop]; omega
  have e : (owned (cols.val.mapIdx fun i c => ((partyAt Y (i + 1)).map fun j => vec (unbytes (
      let c := (owned cols.val)[j.val]!; let y := c.take (c.length - 32)
      if j.val < cols.val.length then y ++ turn x.session l x.links true j y (c.drop (c.length - 32)) else []))).getD c))[j.val]! =
      c.take (c.length - 32) ++ turn x.session l x.links true j (c.take (c.length - 32)) (c.drop (c.length - 32)) := by
    rw [owned, getElem!_pos _ _ (by simpa using out), List.getElem_map, List.getElem_mapIdx, Vouch.partyAt_succ, Option.map_some, Option.getD_some, hc,
      vec_val' (by
        have : 2 ^ 62 ≤ Usize.max := ok.wide
        simp only [if_pos out, unbytes_length, List.length_append, List.length_take]; omega), bytes_unbytes]
    exact if_pos out
  rw [e]
  have lk : ∀ i : Party Y, if (bareLinks (Y := Y) x.session x.links).heard[i.val]! = true then
      i ≠ l ∧ pair x.session.sid (i + 1) (l + 1) <+: (bareLinks (Y := Y) x.session x.links).back[i.val]!
      else (bareLinks (Y := Y) x.session x.links).back[i.val]! = zeros 98 := fun i => by
    have := linked i
    by_cases f : Links.Fair Y i ∧ x.links.heard[i.val]! = true
    · rw [if_pos f.2] at this
      rw [if_pos (by exact f.2), bareLinks, idx_get (by rw [len.1]; exact i.isLt), if_pos f, me]
      exact ⟨this.1, List.prefix_append ..⟩
    · rwa [bare_back _ f]
  have r₁ := tabled_hit (a := g.a) (T := T) (κ := κ) (sid := sid) (own := []) (pd := pd) (k := Vouch.keptPads t κ l x) (only_pads _ _).mono
    (pads_hit (j := j) rfl fun j' v' hv e => by cases Vouch.back_inj ok linked heard e; exact (Option.some.inj hv).symm)
  have r₂ := tabled_hit (a := g.a) (T := T) (κ := κ) (sid := sid) (own := []) (pd := pd) (k := Vouch.keptPads (strip t) κ l (stripO (Y := Y) x)) (only_pads _ _).mono
    (pads_hit (j := j) rfl fun j' v' hv e => by cases Vouch.back_inj ok lk heard e; exact (Option.some.inj hv).symm)
  simp only [columnPad, valsG, r₁.values, r₂.values]
  by_cases f : j ∈ Y.C
  · have b : (stripO (Y := Y) x).links.back[j.val]! = x.links.back[j.val]! := bare_back _ fun c => (fair_iff j).1 c.1 f
    rw [show turn x.session l x.links true j _ (c.drop (c.length - 32)) = c.drop (c.length - 32) from if_neg fun c => c.1 f, List.take_append_drop, b]; rfl
  · have tl : (turn x.session l x.links true j (c.take (c.length - 32)) (c.drop (c.length - 32))).length = 32 := by
      rw [turn, if_pos ⟨f, lj.1, heard⟩]; dsimp only; split <;> simp [tag_length]
    rw [(tail_stamp _ _ tl).1, (tail_stamp _ _ tl).2]
    simp only [if_neg f]
    exact ite_congr (propext (not_congr (turn_iff (b := true) lj.1 heard))) (fun _ => rfl) fun _ => rfl

end Refine.Freshet.Whole.Links
