import Refine.RangeKeys.Proof.Game.Noted
import Refine.RangeKeys.Proof.Game.Vouched
/-! # The reduction deals as a dealer does -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {T : Table Y.sam} {a : Rho × Mat} {k : Fin Y.n → Bytes × Y.SK} {grp : shape.Group}

variable {W : World (frame Y (groupOf a k))} {κ : Fin Y.U} {l : Fin Y.n} {m : Model Y} {s : State Y} {R : Fresh Y}

/-- The item of an honest receiver in place of its stream. -/
def turn (T : Table Y.sam) (a : Rho × Mat) (κ : Fin Y.U) (l : Fin Y.n) (R : Fresh Y) : Fresh Y := (R.1, R.2.1, R.2.2.1, fun j =>
  if j ∉ Y.C ∧ ¬ (Y.group a fun _ => []).Streams (l.val + 1) (j.val + 1) then (fun i => (holding T κ l j)[i.val]!) - R.2.2.2 j
  else R.2.2.2 j)
theorem turn_turn : Involutive (turn T a κ l) := fun R => by
  simp only [turn]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)))
  dsimp only; split <;> simp
theorem parties_flat {α : Type} {g : Group} (hn : g.n = Y.n) (f : ℕ → List α) :
    g.parties.flatMap f = (List.ofFn fun j : Fin Y.n => f (j.val + 1)).flatten := by
  rw [Group.parties, List.range'_eq_map_range, List.flatMap_map, hn, flatMap_range]; simp only [add_comm]
theorem parties_get {α : Type} [Inhabited α] {g : Group} (f : ℕ → α) {j : ℕ} (h : j < g.n) : (g.parties.map f)[j]! = f (j + 1) := by
  rw [getElem!_pos _ j (by simpa [Group.parties] using h)]; simp [Group.parties, add_comm]
theorem seal_facts {O : Oracles} {g : Group} (L : Lengths O) {P parts coins keys} (h : sealAll O g P parts coins = .ok keys) {j : ℕ}
    (hj : j < g.n) (ne : keys[j]!.1 ≠ []) : j + 1 ∈ P ∧ keys[j]!.1.length = 1568 := by
  unfold sealAll at h
  split at h <;> cases h
  rw [parties_get _ hj, sealFor] at ne ⊢
  by_cases c : j + 1 ∈ P
  · refine ⟨c, ?_⟩
    rw [if_pos c] at ne ⊢
    cases e : O.encaps (keyFor g P parts (j + 1)) (cut coins (32 * (j + 1 - 1)) 32) with
    | none => rw [e] at ne; exact absurd rfl ne
    | some y => exact (L.encaps _ _ y e).1
  · rw [if_neg c] at ne; exact absurd rfl ne

theorem deals_yields (h : Ready T a k grp) (hW : W.T = T) (hl : l ∉ Y.C) {x : Joined} (hs : x.sid.length = 64)
    (plays : Plays W κ l m (.joined x)) {t : Notes} (noted : Noted W κ l m t (.joined x)) (req : Slice U8) (lasting : Bytes) :
    let O := oraclesFor T a k s κ l R (.joined x) (.deal req); let g := groupOf a k
    let y := step O g (.joined x) (.deal (bytes req.val) (.ofFn R.1) lasting (.ofFn R.2.1))
    ∃ y' m', Yields W (deals g κ l (turn T a κ l R) x (bytes req.val)) m (y', y.2, fun j => match y.2 with
        | some (.ok _) => if j ∈ Y.C then streamsOf T a κ l R (j.val + 1) else [] | _ => []) m' ∧
      (Moved (F := frame Y g) κ l m m' ∧ m'.1.vouched = m.1.vouched) ∧ Plays W κ l m' y.1 ∧ Blind W κ l m' y.1 y' ∧
      Noted W κ l m' (t.after O g (.ofFn R.1) lasting (streamsOf T a κ l R) (.joined x) (.deal req) y.1 y.2) y.1 := by
  intro O g
  have hF := frame_ok h
  have p : Plain Y g.a O := plain_for s κ l R _ _
  have L := p.lengths h.ok
  have pre : List.ofFn R.1 <+: List.ofFn R.1 ++ x.rest lasting (bytes req.val) := List.prefix_append ..
  have co : first (O.g (label "range-keys/dealer") (List.ofFn R.1 ++ x.rest lasting (bytes req.val))) (32 * g.n) =
      (turn T a κ l R).coins := dealer_coins pre
  have sa : sealAll O = sealAll (based Y g.a) := by funext _ _ _ _; simp only [sealAll, sealFor, p.encaps]; rfl
  have off : ∀ {m'}, Moved (F := frame Y g) κ l m m' → (m'.1.proc κ l).req = (m.1.proc κ l).req → Noted W κ l m' t .gone :=
    fun mv rq => noted.grow rfl mv.le (List.Subset.refl _) trivial (fun _ => .inl) rfl rfl rq nofun
  have stop : ∀ e, x.deal O g (bytes req.val) (.ofFn R.1) lasting (.ofFn R.2.1) = .error e → (do
      let P ← x.admit O g (bytes req.val)
      pure (P, ← sealAll O g P ((bytes req.val).drop g.n) (turn T a κ l R).coins, ← oneTime O x.once) :
        Except range_keys.Abort _) = .error e → _ := fun e e1 e2 => by
    rw [p.admit_eq, sa, p.oneTime_eq] at e2
    have y : step O g (.joined x) (.deal (bytes req.val) (.ofFn R.1) lasting (.ofFn R.2.1)) = (.gone, some (.error e)) := congrArg (next _) e1
    have d : deals g κ l (turn T a κ l R) x (bytes req.val) = pure (.gone, some (.error e), nothing) := by simp only [deals, e2]
    exact (show ∃ y' m', Yields W (deals g κ l (turn T a κ l R) x (bytes req.val)) m (y', some (.error e), nothing) m' ∧
      (Moved (F := frame Y g) κ l m m' ∧ m'.1.vouched = m.1.vouched) ∧ True ∧ y' = .gone ∧ Noted W κ l m' t .gone from
        ⟨_, m, d ▸ yields_pure _, ⟨.refl (F := frame Y g) m, rfl⟩, trivial, rfl, off (.refl (F := frame Y g) m) rfl⟩)
  cases hP : x.admit O g (bytes req.val) with
  | error e =>
    have e1 : x.deal O g (bytes req.val) (.ofFn R.1) lasting (.ofFn R.2.1) = .error e := by rw [Joined.deal, hP]; rfl
    simp only [step, e1]; exact stop e e1 (by rw [hP]; rfl)
  | ok P =>
  cases hd : dealing O g x.shape x.sid x.me P ((bytes req.val).drop g.n) (.ofFn R.1) (x.rest lasting (bytes req.val)) with
  | error e =>
    have e1 : x.deal O g (bytes req.val) (.ofFn R.1) lasting (.ofFn R.2.1) = .error e := by
      simp only [Joined.deal, hP, Bind.bind, Except.bind, hd]
    have : sealAll O g P ((bytes req.val).drop g.n) (turn T a κ l R).coins = .error e := by
      unfold dealing at hd; dsimp only at hd; rw [co] at hd
      cases e' : sealAll O g P _ _ <;> rw [e'] at hd <;> cases hd; rfl
    simp only [step, e1]; exact stop e e1 (by simp only [hP, Bind.bind, Except.bind, this])
  | ok d =>
  obtain ⟨ks, -, ek, -⟩ := dealing_ok hd
  cases ho : oneTime O x.once with
  | error e =>
    have e1 : x.deal O g (bytes req.val) (.ofFn R.1) lasting (.ofFn R.2.1) = .error e := by
      simp only [Joined.deal, hP, Bind.bind, Except.bind, hd, ho]
    simp only [step, e1]; exact stop e e1 (by simp only [hP, Bind.bind, Except.bind, ← co, ks, ho])
  | ok once =>
  obtain ⟨by', -, st⟩ := dealtBy_for h W hW s κ l R req hs plays.1 plays.2.1 hP hd
  obtain ⟨m', cm, da, mv, hc, ⟨dl, hcm⟩, hp⟩ := dealsAs hF hl plays (reads_for h W hW s κ l R (.joined x) (.deal req)) hd by'
  have vo := dealsAs_vouched da
  obtain ⟨o, s₁, u, sc, s₂, a1, a2, a3, a4, cms, bod, pts, rows⟩ := da
  have me := plays.2.1; have sh : x.shape = shapeOf Y.sh := plays.1
  have r0 : d.rows[0]!.length = (shapeOf Y.sh).values g := sh ▸ (rows_facts hF.1 hd).2 0 (by omega)
  have hold : ∀ j : Fin Y.n, pointsAt g x.me d.rows (j.val + 1) = holding T κ l j := fun j => by rw [me, ← hW]; exact by'.2 j
  have str : ∀ j : Fin Y.n, streamsOf T a κ l R (j.val + 1) = if g.Streams x.me (j.val + 1) then holding T κ l j else
      List.ofFn (R.2.2.2 j) := fun j => by rw [streamsOf, dif_pos (show j.val + 1 - 1 < Y.n from j.isLt), me]; rfl
  have sent : ∀ j : Fin Y.n, (if d.keys[j.val]!.1 = [] ∨ g.Streams x.me (j.val + 1) then d.keys[j.val]!.1 else d.keys[j.val]!.1 ++
      pack (if j ∈ Y.C then subVals (flat (u j).1 (o.2 · j) ++ List.ofFn (u j).2) (List.ofFn ((turn T a κ l R).2.2.2 j))
        else List.ofFn ((turn T a κ l R).2.2.2 j))) = d.sent O g x.sid x.me (j.val + 1) := fun j => by
    simp only [Dealing.sent, parcel, Nat.add_sub_cancel, r0]
    by_cases c : d.keys[j.val]!.1 = []
    · simp only [c, true_or, if_true]
    by_cases c' : g.Streams x.me (j.val + 1)
    · simp only [c, c', or_true, if_true, if_false]
    rw [if_neg (not_or.2 ⟨c, c'⟩), if_neg c, if_neg c', me, st j, str, if_neg c', ← me]
    refine congrArg (_ ++ pack ·) ?_
    split <;> rename_i b
    · rw [← pts j b, show (turn T a κ l R).2.2.2 j = R.2.2.2 j from if_neg fun k => k.1 b]
    · rw [show (turn T a κ l R).2.2.2 j = _ from if_pos ⟨b, me ▸ c'⟩, hold]
      have len : (holding T κ l j).length = 1314 * Y.G.Λ + 8 := hW ▸ holding_length hF ..
      exact List.ext_getElem (by simp only [subVals, List.length_zipWith, List.length_ofFn, len, min_self]) fun i h1 _ => by
        simp only [subVals, List.getElem_zipWith, List.getElem_ofFn, Pi.sub_apply]
        rw [getElem!_pos]
  have front : dig (based Y g.a) "range-keys/digests" (joinDigs fun b => (o.1 b).1) ++ dig (based Y g.a) "range-keys/bodies"
      (List.ofFn fun b => bodyOfLot b.val (o.1 b).2).flatten ++ (List.ofFn fun j : Fin Y.n => if d.keys[j.val]!.1 = [] then zeros 64 else
        leaf (based Y g.a) (keyDig (based Y g.a) (keyFor g P ((bytes req.val).drop g.n) (j.val + 1))) (d.sent O g x.sid x.me (j.val + 1))).flatten =
      d.front O g x.sid x.me := by
    rw [Dealing.front, cms, bod, p.dig_eq "range-keys/digests", p.dig_eq "range-keys/bodies", parties_flat (Y := Y) rfl, p.leaf_eq]
    refine congrArg _ (congrArg _ (congrArg _ (funext fun j => ?_)))
    simp only [Nat.add_sub_cancel]
    split
    · rfl
    · rename_i c; rw [ek, parties_get _ j.isLt, if_pos (seal_facts L ks j.isLt c).1, p.keyDig_eq]
  have head : d.front O g x.sid x.me ++ pack (atBase g x.me sc).flatten = d.header O g x.shape x.sid x.me := by
    rw [Dealing.header, List.flatMap_def, sh]; exact congrArg (fun z : List Vals => _ ++ pack z.flatten) rows.symm
  have w : testWeights (based Y g.a) g x.shape = testWeights O g (shapeOf Y.sh) := by rw [p.weights_eq, sh]
  have run : Yields W (deals g κ l (turn T a κ l R) x (bytes req.val)) m (match Identity.sign O once "range-keys/deal"
      (headerDig O x.sid x.me (d.header O g x.shape x.sid x.me)) (List.ofFn R.2.1) with
      | .error e => (.gone, some (.error e), nothing)
      | .ok σ => (.dealt (x.close O g P d.keys (.replicate (x.shape.values g) 0) d.cms (d.header O g x.shape x.sid x.me)),
        some (.ok (d.header O g x.shape x.sid x.me ++ once.pub ++ σ ++ d.cms ++ d.bodies ++ g.parties.flatMap (d.sent O g x.sid x.me))),
        fun j => if j ∈ Y.C then streamsOf T a κ l R (j.val + 1) else [])) m' := by
    simp only [deals, ← p.admit_eq, ← sa, ← p.oneTime_eq, hP, ← co, ks, ho, Bind.bind, Except.bind, pure, Except.pure]
    refine (yields_ask a1).bind ((yields_move a2).bind ?_)
    simp only [sent, front, w]
    refine Yields.bind (v := some sc) (m₁ := s₂) (yields_move (by convert a3 using 3; simp only [sent, front, w]; rfl)) ?_
    refine Yields.bind (yields_ask a4) ?_
    simp only [head, ← cms, ← bod, ← parties_flat (Y := Y) (g := g) rfl, ← p.sign_eq, ← p.headerDig_eq, ← p.close_eq,
      show (turn T a κ l R).2.1 = R.2.1 from rfl]
    cases Identity.sign O once _ _ _ with
    | error e => exact yields_pure _
    | ok σ =>
      refine (congrArg (fun z => Yields W (pure (_, _, z)) m' _ m') (funext fun j => ?_)).mpr (yields_pure _)
      rw [str]
      by_cases c : j ∈ Y.C
      · simp only [c, not_true_eq_false, if_false, if_true, ← hold, show pointsAt g x.me d.rows (j.val + 1) = _ from pts j c,
          show (turn T a κ l R).2.2.2 j = R.2.2.2 j from if_neg fun k => k.1 c]
      · simp only [c, not_false_eq_true, if_false, if_true]
  simp only [step, Joined.deal, hP, hd, ho, Bind.bind, Except.bind, pure, Except.pure]
  cases hσ : Identity.sign O once "range-keys/deal" (headerDig O x.sid x.me (d.header O g x.shape x.sid x.me)) (List.ofFn R.2.1) with
  | error e => rw [hσ] at run; exact ⟨_, m', run, ⟨mv, vo⟩, trivial, rfl, off mv (by rw [hp])⟩
  | ok σ =>
  rw [hσ] at run
  have own : pointsAt g x.me d.rows x.me = holding W.T κ l l := by rw [me]; exact by'.2 l
  have hn : l.val < g.n := l.isLt
  refine ⟨_, m', run, ⟨mv, vo⟩, by rw [own, hc]; exact plays_close hF hl plays hp .., ?_, ?_⟩
  · simp only [next, Blind, Joined.close, hide, own, me, Nat.add_sub_cancel]
    congr 3
    refine list_ext! (by simp) fun i _ => ?_
    refine Eq.trans ?_ (hide_get (Y := Y) ⟨_, [], []⟩ i).symm
    simp only [set_get _ _ _ hn]
    split <;> rename_i b
    · rw [b, if_pos ((honest_iff l).2 hl), sh, ← holding_length hF (W := W) (κ := κ) l l, by'.2 l]; simp
    · split <;> rfl
  have h1 : (d.header O g x.shape x.sid x.me).length = g.headerLen := header_length hF.1 hd
  have h2 : d.cms.length = 64 * x.shape.lots g := (lots_lengths hF.1 hd).1
  have h4 : (once.pub ++ σ).length = 7219 := by
    unfold oneTime at ho; split at ho <;> cases ho
    unfold Identity.sign at hσ; split at hσ <;> cases hσ
    rename_i hq _ hσ
    rw [List.length_append, (L.once _ _ hq).1, L.full _ _ _ (L.once _ _ hq).2 _ hσ]
  simp only [next]
  generalize hr : Dealing.header _ _ _ _ _ _ ++ once.pub ++ σ ++ d.cms ++ d.bodies ++ List.flatMap _ _ = r
  have e : r = d.header O g x.shape x.sid x.me ++ (once.pub ++ σ) ++ d.cms ++ (d.bodies ++ g.parties.flatMap (d.sent O g x.sid x.me)) := by
    rw [← hr]; simp only [List.append_assoc]
  have tk : r.take g.headerLen = d.header O g x.shape x.sid x.me := by simp only [e, List.append_assoc]; exact List.take_left' h1
  have dg : dealingOf O g x (bytes req.val) (List.ofFn R.1) lasting = some d := by
    simp only [dealingOf, hP, hd, Except.toOption, Option.bind_some]
  simp only [Notes.after, dg, Option.map_some, tk]
  refine ⟨fun i hi ne => ?_, fun z hz => (noted.echoed z hz).mono (List.subset_append_right ..) mv.le, fun j z hz => ?_,
    by rw [hp]; exact noted.asked, fun z => nomatch noted.signer z⟩
  · simp only [Joined.close, me, Nat.add_sub_cancel, set_get _ _ _ hn] at ne ⊢
    obtain rfl : i = l.val := not_not.1 fun b => ne (if_neg b)
    rw [if_pos rfl, get_set! _ _ _ _ (by simpa using hn), if_pos rfl]
    refine ⟨_, List.mem_cons_self .., by simp only [headerDig, p.dig_fixed "range-keys/header"], ?_,
      List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    rw [← p.dig_fixed "range-keys/digests", Dealing.header, Dealing.front, List.append_assoc, List.append_assoc]
    exact List.take_left' (dig_length ..)
  · cases hz
    have shown : shownTo O g x d r (j.val + 1) = d.header O g x.shape x.sid x.me ++ (once.pub ++ σ) ++ d.cms ++
        d.sent O g x.sid x.me (j.val + 1) := by
      rw [shownTo, e, List.take_left' (by simp only [List.length_append, h1, h2, h4, b0_eq])]
    refine ⟨dl, fun len => ⟨?_, fun O' p' st' => ?_⟩, ?_⟩
    · rw [shown, ← hcm, ← hc]; exact cut_append _ _ _ (by rw [List.length_append, h1, h4]; rfl) (by rw [h2, sh]; rfl)
    · have ne : d.keys[j.val]!.1 ≠ [] := fun c => by
        change (shownTo O g x d r (j.val + 1)).length = shownLen g _ _ _ at len
        rw [shown, List.length_append, List.length_append, List.length_append, h1, h2, h4, shownLen, Dealing.sent,
          if_pos (by exact c), sh, parcelLen, List.length_nil] at len
        split at len <;> omega
      have rc := (receives O g x.shape hF.1 (sh ▸ hF.2.1) x.sid x.me P _ _ _ d (by rw [hd]; rfl)
        (List.mem_range'_1.2 ⟨by omega, by omega⟩) (j.val + 1) (List.mem_range'_1.2 ⟨by omega, by have : j.val < g.n := j.isLt; omega⟩)
        (seal_facts L ks j.isLt ne).2).1
      rw [shown, List.append_assoc, List.append_assoc, List.take_left' h1, ← List.append_assoc, ← List.append_assoc,
        List.drop_left' (by rw [List.length_append, List.length_append, h1, h2, h4, b0_eq, sh]), hW, ← hold, ← rc]
      have s1 : stream O' x.sid (l.val + 1) (j.val + 1) d.keys[j.val]!.2 ((shapeOf Y.sh).values g) = _ := st'.trans (st j).symm
      show receive O' g _ _ _ _ _ _ _ = _
      simp only [receive, p.weights_eq, show testWeights O' = testWeights (based Y g.a) from p'.weights_eq, Nat.add_sub_cancel, sh, me, s1]
      rfl
    · rw [str]; split
      · exact hW ▸ holding_length hF ..
      · exact List.length_ofFn

end Refine.RangeKeys.Code
