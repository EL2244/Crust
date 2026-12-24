import Refine.Freshet.Proof.Links.Base
/-! # The steps on states without secrets -/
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
open Whole.Frame Hid Oracle Take
variable {g : Group} {κ : Fin Y.U} {l j : Party Y} {R : Fresh Y} {t : Kept Y} {c : Ask} {s : Session} {O O' : Oracles}

omit [Lock] in
theorem idx_get {α : Type} [Inhabited α] {L : List α} {f : ℕ → α → α} {i : ℕ} (h : i < L.length) : (L.mapIdx f)[i]! = f i L[i]! := by
  simp [h]
theorem veil_at {L : List Bytes} {i : ℕ} (h : ¬ Fair Y i) : (veil (Y := Y) L)[i]! = L[i]! := by
  by_cases c : i < L.length
  · rw [veil, idx_get c, if_neg h]
  · simp [veil, c]
theorem veil_nil {L : List Bytes} : veil (Y := Y) L = [] ↔ L = [] := by simp [veil]
theorem bare_idem (h : Held) : bare (Y := Y) s (bare (Y := Y) s h) = bare (Y := Y) s h := by
  simp only [bare, bareLinks, List.mapIdx_mapIdx]
  congr 1
  · congr 1 <;> (congr 1; funext i x; simp only [Function.comp]; split <;> rfl)
  · congr 1; funext i x; simp only [Function.comp]; split <;> rfl
omit [Lock] in
theorem idx_set {L : List Bytes} {p p' : ℕ → Prop} [DecidablePred p] [DecidablePred p'] {u : ℕ → Bytes} {i : ℕ} {x x' : Bytes}
    (h : ∀ n ≠ i, p' n ↔ p n) (hi : ¬ p' i → x' = x) : ((L.mapIdx fun n y => if p n then u n else y).set i x').mapIdx (fun n y => if p' n then u n else y) =
      (L.set i x).mapIdx fun n y => if p' n then u n else y := by
  refine List.ext_getElem (by simp) fun n _ _ => ?_
  simp only [List.getElem_mapIdx, List.getElem_set]
  split
  · rfl
  · rename_i c
    split
    · rename_i e; exact hi (e ▸ c)
    · rename_i e; rw [if_neg fun d => c ((h n (Ne.symm e)).2 d)]
theorem bare_keeps (h : Held) {i d hd} {r r' : Received} (e : r'.low = r.low ∧ r'.high = r.high)
    (hi : (Fair Y i ∧ i < h.links.heard.length) ∨ r' = r) :
    bare (Y := Y) s (Take.keeps (bare (Y := Y) s h) i d hd r') = bare (Y := Y) s (Take.keeps h i d hd r) := by
  have away (n) (hn : n ≠ i) : (h.links.heard.set i true)[n]! = h.links.heard[n]! := by simp [List.getElem?_set, hn.symm]
  have own : (Fair Y i ∧ i < h.links.heard.length) → Fair Y i ∧ (h.links.heard.set i true)[i]! = true := fun c => ⟨c.1, by simp [c.2]⟩
  simp only [bare, bareLinks, Take.keeps, e.1, e.2, List.mapIdx_mapIdx]
  congr 1
  · congr 1
    · congr 1; funext i x; simp only [Function.comp]; split <;> rfl
    · exact idx_set (fun n hn => by rw [away n hn]) fun c => hi.elim (fun d => (c (own d)).elim) (congrArg _)
  · exact idx_set (fun n hn => by rw [away n hn]) fun c => hi.elim (fun d => (c ⟨d.1, .inl (own d).2⟩).elim) (congrArg _)
theorem keeps_bare (h : Held) {i d hd} {r : Received} (hi : ¬ Fair Y i) : Take.keeps (bare (Y := Y) s h) i d hd r = bare (Y := Y) s (Take.keeps h i d hd r) := by
  have away (n) (hn : Fair Y n) : (h.links.heard.set i true)[n]! = h.links.heard[n]! := by
    have : i ≠ n := fun e => hi (e ▸ hn)
    simp [List.getElem?_set, this]
  simp only [bare, bareLinks, Take.keeps]
  congr 1
  · congr 1
    refine List.ext_getElem (by simp) fun n _ _ => ?_
    simp only [List.getElem_mapIdx, List.getElem_set]
    split
    · rename_i e; rw [if_neg fun d => hi (e ▸ d.1)]
    · exact ite_congr (propext (and_congr_right fun d => by rw [away n d])) (fun _ => rfl) fun _ => rfl
  · refine List.ext_getElem (by simp) fun n _ _ => ?_
    simp only [List.getElem_mapIdx, List.getElem_set]
    split
    · rename_i e; rw [if_neg fun d => hi (e ▸ d.1)]
    · exact ite_congr (propext (and_congr_right fun d => by rw [away n d])) (fun _ => rfl) fun _ => rfl

/-! ## Votes -/
theorem cast_strip (τ h final p M v first) : Whole.cast g κ l (strip t) τ h final p M v first = stripV <$> Whole.cast g κ l t τ h final p M v first := by
  unfold Whole.cast
  split
  · rfl
  dsimp only [strip]
  split
  · split <;> rfl
  · rw [Functor.map_map]; rfl
theorem notarizes_strip (τ h M) : notarizes g κ l (strip t) τ h M = stripV <$> notarizes g κ l t τ h M := by
  unfold notarizes
  split
  · rfl
  · exact comm_bind fun _ => comm_bind fun _ => cast_strip ..
theorem finalizes_strip (τ h M b) : finalizes g κ l (strip t) τ h M b = stripV <$> finalizes g κ l t τ h M b := by
  unfold finalizes
  dsimp only
  refine comm_bind fun _ => comm_bind fun _ => ?_
  split
  · rfl
  rw [show forgedIn g (strip t) = forgedIn g t from rfl]
  split
  · rfl
  refine comm_bind fun _ => comm_bind fun _ => comm_bind fun _ => comm_bind fun _ => ?_
  split
  · rfl
  · exact cast_strip ..
theorem voter_strip (τ h c) : serves g κ l R (strip t) (.voter τ h) c = stripV <$> serves g κ l R t (.voter τ h) c := by
  cases c <;> try rfl
  · exact notarizes_strip ..
  · exact finalizes_strip ..
  · rename_i final view
    refine congrArg pure ?_
    have : stripL (Y := Y) (under g κ l R Y.O (.voter τ h) (.pass final view)).1 = (under g κ l R Y.O (.voter τ h) (.pass final view)).1 := by
      simp only [under, step, next]; split <;> rfl
    generalize under g κ l R Y.O (.voter τ h) (.pass final view) = y at this
    unfold passes
    dsimp only [strip]
    split
    · rw [apply_ite stripV]; exact ite_congr rfl (fun _ => by simp only [stripV, plainly, this]; rfl) fun _ => rfl
    · simp only [stripV, plainly, this]; rfl

/-! ## Dealings that are taken -/
def stripD (x : Dealt) : Dealt := { x with seeds := veil (Y := Y) x.seeds, held := bare (Y := Y) x.session x.held }
theorem take_strip {x : Dealt} (hon : x.session.group = g.mark) {i front pc} (h : ¬ Fair Y (i - 1) ∨ ¬ Take.Opens O g x i front pc) :
    (stripD (Y := Y) x).take O g i front pc = (fun y => (y.1, stripD (Y := Y) y.2)) <$> x.take O g i front pc := by
  rw [take_eq O hon, take_eq O (x := stripD (Y := Y) x) hon]
  split
  · rfl
  refine congrArg Except.ok ?_
  by_cases c : Take.Opens O g x i front pc
  · have f := h.resolve_right (not_not.2 c)
    rw [if_pos c, if_pos (by exact c), show (stripD (Y := Y) x).seeds[i - 1]! = _ from veil_at f]
    dsimp only [stripD]
    split
    · simp only [Take.good, keeps_bare _ f]
    · rfl
  · rw [if_neg c, if_neg (by exact c)]; rfl
def rebare (v : Served Y) : Served Y := match v.1 with | .dealt y => (.dealt { y with held := bare (Y := Y) y.session y.held }, v.2) | _ => v
theorem rebare_strip (v : Served Y) : rebare (stripV v) = stripV v := by
  obtain ⟨x, _⟩ := v
  cases x <;> try rfl
  simp only [rebare, stripV, stripL, bare_idem]
theorem under_strip {x : Dealt} (hon : x.session.group = g.mark) {i front pc} (h : ¬ Fair Y (i.val - 1) ∨ ¬ Take.Opens O g x i.val (bytes front.val) (bytes pc.val)) :
    under g κ l R O (.dealt (stripD (Y := Y) x)) (.take i front pc) =
      (stripL (Y := Y) (under g κ l R O (.dealt x) (.take i front pc)).1, (under g κ l R O (.dealt x) (.take i front pc)).2) := by
  rw [under_take, under_take, take_strip hon h]
  cases x.take O g i.val (bytes front.val) (bytes pc.val) <;> rfl
/-- The test by which the reduction sees that a dealing is taken. -/
theorem pass_iff (hg : g.s = Y.s) {x : Dealt} (hon : x.session.group = g.mark) {i front pc} (hi : partyAt Y i.val = some j) :
    (x.verdicts[j.val]! = 1 ∧ ∃ v ≠ 1, (under g κ l R O (.dealt x) (.take i front pc)).2 = some (.ok ([[v]], none))) ↔
      Take.Opens O g x (j + 1) (bytes front.val) (bytes pc.val) := by
  rcases under_cases (κ := κ) (l := l) (R := R) O hg hon hi with ⟨c, e⟩ | ⟨c, ⟨-, e⟩ | ⟨_, -, e⟩⟩ <;> have e := congrArg Prod.snd (e x.held)
  · exact iff_of_false (fun ⟨h, v, ne, d⟩ => ne (h ▸ say_inj (d.symm.trans e))) c
  · exact iff_of_true ⟨c.1, 2, by decide, e⟩ c
  · exact iff_of_true ⟨c.1, 0, by decide, e⟩ c
theorem takes_strip (hg : g.s = Y.s) {x : Dealt} (hon : x.session.group = g.mark) (len : x.held.links.heard.length = Y.s.n) (i front pc) :
    rebare <$> serves g κ l R (strip t) (.dealt (stripD (Y := Y) x)) (.take i front pc) = stripV <$> serves g κ l R t (.dealt x) (.take i front pc) := by
  have fix {p p' : Below Y (Served Y)} (h : p' = stripV <$> p) : rebare <$> p' = stripV <$> p := by
    rw [h, Functor.map_map]; simp only [rebare_strip]
  simp only [serves, takes]
  cases hi : partyAt Y i.val with
  | none =>
    refine fix (congrArg pure ?_)
    rw [under_take, under_take, take_eq _ hon, take_eq _ (x := stripD (Y := Y) x) hon, if_pos (hg ▸ partyAt_none hi), if_pos (hg ▸ partyAt_none hi)]; rfl
  | some j =>
    have e := partyAt_some hi
    dsimp only
    by_cases hj : j ∈ Y.C
    · have f : ¬ Fair Y (i.val - 1) := by rw [e, Nat.add_sub_cancel, fair_iff]; exact not_not.2 hj
      have sd : ((strip t).notes κ l).seeds[j.val]! = (t.notes κ l).seeds[j.val]! := veil_at (by rwa [e] at f)
      rw [if_pos hj, if_pos hj, sd]
      refine fix (comm_bind fun _ => comm_bind fun T => ?_)
      have mk (u v w) : corruptMark g T κ j l ((strip t).notes κ l) u v w = corruptMark g T κ j l (t.notes κ l) u v w := by
        unfold corruptMark rootOf; rw [sd]; rfl
      rw [mk, under_strip hon (.inl f)]
      exact comm_ite (fun _ => comm_bind fun _ => comm_bind fun _ => rfl) fun _ => rfl
    · rw [if_neg hj, if_neg hj]
      by_cases c : Take.Opens Y.O g x (j + 1) (bytes front.val) (bytes pc.val)
      · rw [if_pos ((pass_iff hg hon hi).2 c), if_pos ((pass_iff (x := stripD (Y := Y) x) hg hon hi).2 c), _root_.map_bind, _root_.map_bind]
        refine congrArg _ (funext fun _ => ?_)
        show (pure (rebare _) : Below Y _) = pure (stripV _)
        refine congrArg _ ?_
        have := bare_keeps (Y := Y) (s := x.session) x.held (i := j) (d := (bytes front.val).drop (g.headerLen + 7219))
          (hd := headerDig Y.O x.session.sid (j + 1) ((bytes front.val).take g.headerLen))
          (r := (fun z => ⟨.replicate (x.session.shape.low g) 0, .replicate (x.session.shape.high g) 0, link Y.O x.session.sid (j + 1) x.session.me z,
            sieve Y.O x.session.sid (j + 1) x.session.me z⟩) (Y.O.decaps x.seeds[j.val]! ((bytes pc.val).take 1568)))
          (r' := (fun z => ⟨.replicate (x.session.shape.low g) 0, .replicate (x.session.shape.high g) 0, link Y.O x.session.sid (j + 1) x.session.me z,
            sieve Y.O x.session.sid (j + 1) x.session.me z⟩) (Y.O.decaps (veil (Y := Y) x.seeds)[j.val]! ((bytes pc.val).take 1568)))
          ⟨rfl, rfl⟩ (.inl ⟨(fair_iff j).2 hj, by rw [len]; exact j.isLt⟩)
        exact congrArg (fun h => ((.dealt { x with seeds := veil (Y := Y) x.seeds, verdicts := x.verdicts.set j 0, held := h }, _) : Served Y)) this
      · rw [if_neg (mt (pass_iff hg hon hi).1 c), if_neg (mt (pass_iff (x := stripD (Y := Y) x) hg hon hi).1 c)]
        refine fix (congrArg pure ?_)
        rw [under_strip hon (.inr (e ▸ c))]; rfl
theorem check_strip {x : Dealt} (calm : ∀ j ∉ Y.C, x.verdicts[j.val]! ≠ 2) :
    serves g κ l R (strip t) (.dealt (stripD (Y := Y) x)) .check = stripV <$> serves g κ l R t (.dealt x) .check := by
  have : (stripD (Y := Y) x).check.2 = x.check.2 := congrArg (x.verdicts ++ ·) (List.flatMap_congr fun i _ => ite_congr rfl (fun c => congrArg (· ++ x.complaints[i]!)
    (veil_at fun ⟨j, hj, e⟩ => calm j hj (e ▸ c))) fun _ => rfl)
  show pure (plainly (_, some (.ok ([(stripD (Y := Y) x).check.2], none))) _) = _
  rw [this]; rfl

/-! ## Echoes -/
/-- The reply with other strings. -/
def retold (r : List Bytes → List Bytes) (v : Served Y) : Served Y := (v.1, v.2.1.map (·.map fun y => (r y.1, y.2)), v.2.2)
theorem echo_strip {x : Checked} (req) : serves g κ l R (strip t) (stripL (Y := Y) (.checked x)) (.echoDeal req) =
    (fun v => match v.1 with
      | .echoed y => retold (fun _ => [(bareLinks (Y := Y) x.session x.held.links).echo Y.O y.deal]) (stripV v)
      | _ => stripV v) <$> serves g κ l R t (.checked x) (.echoDeal req) := by
  have e : Checked.echo Y.O g { x with held := bare (Y := Y) x.session x.held } (bytes req.val) = (fun y => (stripE (Y := Y) y.1,
      (bareLinks (Y := Y) x.session x.held.links).echo Y.O y.1.deal)) <$> x.echo Y.O g (bytes req.val) := by
    unfold Checked.echo
    cases x.session.on g with
    | error e => rfl
    | ok u => simp only [Bind.bind, Except.bind, bare]; split_ifs with c d <;> first | rfl | (erw [if_pos d]; rfl) | (erw [if_neg d]; rfl)
  simp only [serves, under, step, stripL, e]
  cases x.echo Y.O g (bytes req.val) with
  | error => rfl
  | ok y => simp only [next, Functor.map, Except.map]; rw [Law.bind_assoc]; rfl
theorem plan_strip {x : Spared} (req) : serves g κ l R (strip t) (stripL (Y := Y) (.spared x)) (.echoPlan req) =
    (fun v => match v.1 with
      | .planned y => retold (fun _ => [(bareLinks (Y := Y) x.earlier.session x.earlier.held.links).echo Y.O y.digest]) (stripV v)
      | _ => stripV v) <$> serves g κ l R t (.spared x) (.echoPlan req) := by
  have e : Spared.echo Y.O g (stripS (Y := Y) x) (bytes req.val) = (fun y => ({ y.1 with earlier := stripS (Y := Y) y.1.earlier },
      (bareLinks (Y := Y) x.earlier.session x.earlier.held.links).echo Y.O y.1.digest)) <$> x.echo Y.O g (bytes req.val) := by
    unfold Spared.echo
    dsimp only [stripS, stripE]
    cases x.earlier.session.on g with
    | error e => rfl
    | ok u => cases readPlan g x.earlier.session.shape x.earlier.counted (bytes req.val) <;> rfl
  simp only [serves, under, step, stripL, e]
  cases x.echo Y.O g (bytes req.val) with
  | error => rfl
  | ok y => simp only [next, Functor.map, Except.map]; rw [Law.bind_assoc]; rfl
theorem open_strip {x : PlanEchoed} {tags tags' : Slice U8} (h : let e := x.earlier.earlier
      (bareLinks (Y := Y) e.session e.held.links).hold Y.O g x.digest (bytes tags'.val) = e.held.links.hold Y.O g x.digest (bytes tags.val)) :
    serves g κ l R (strip t) (stripL (Y := Y) (.planned x)) (.open tags') = stripV <$> serves g κ l R t (.planned x) (.open tags) := by
  simp only [serves, under, step, stripL, Echo.open_eq]
  simp only [show (stripS (Y := Y) x.earlier).earlier.held.links = bareLinks x.earlier.earlier.session x.earlier.earlier.held.links from rfl,
    show (stripS (Y := Y) x.earlier).earlier.session = x.earlier.earlier.session from rfl, show Links.hold _ _ (bareLinks _ _) _ _ = _ from h]
  cases (x.earlier.earlier.session.on g >>= fun _ => x.earlier.earlier.held.links.hold Y.O g x.digest (bytes tags.val)) with
  | error => rfl
  | ok y => exact comm_bind fun _ => comm_bind fun _ => rfl

end Refine.Freshet.Whole.Links
