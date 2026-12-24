import Refine.RangeKeys.Proof.Game.BlindKeys
/-! # The reduction in rounds 8 and 9 -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {g : Group} {W : World (frame Y g)} {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {O : Oracles}

theorem open_plain (p : Plain Y g.a O) (x : PlanEchoed) (tags : Bytes) : x.open O g tags = x.open (based Y g.a) g tags := by
  have : Holdings.nonce O = Holdings.nonce (based Y g.a) := by
    funext _ _ _ _ _; simp only [Holdings.nonce, p.dig_eq "range-keys/group"]
  simp only [PlanEchoed.open, this, p.hold_eq, p.sort_eq, p.layout_eq]
theorem sharesAt_honest {π : GamePlan (frame Y g)} {w : Option ℕ} {j : Fin Y.G.D} (h : (π.place w j).1 ∉ Y.C) :
    theirs W κ l π w j = 0 := if_neg h
/-- The hidden holdings give the corrupt dealers' part at each place. -/
theorem gather_hide (hF : (frame Y g).Ok) {x : DealEchoed} {π : GamePlan (frame Y g)} (h : EchoedIn W κ l m x π.deal) (ok : π.Ok)
    (w : Option ℕ) : (hide Y x.held).gather (List.ofFn fun j => ((π.place w j).1.val + 1, (π.place w j).2.val)) =
      (List.ofFn (theirSum W κ l π w), opVals fun j => (theirs W κ l π w j).1, digsAt π w) := by
  refine gather_of hF w fun j => ?_
  have is := (h.2.2.2.1.2 _).2.1 (place_counted ok w j)
  have got := h.2.1 _ is.1
  rw [hide_get]
  by_cases c : (π.place w j).1 ∈ Y.C
  · rw [if_neg fun n => (honest_iff _).1 n c]
    exact ⟨got.2.1, by rw [got.1]; unfold theirs; rw [if_pos c]; rfl, is.2⟩
  · rw [if_pos ((honest_iff _).2 c)]
    refine ⟨by rw [List.length_map]; exact got.2.1, ?_, is.2⟩
    rw [sharesAt_honest c]
    have len := got.2.1
    have a := (π.place w j).2.isLt
    have hΛ := hF.2.2.2.2.2.2.1
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · show (List.map _ _)[_]! = 0
      rw [getElem!_pos _ _ (by rw [List.length_map, len, Shape.values]; have := k.isLt; omega), List.getElem_map]
    · show (List.map _ _)[_]! = 0
      rw [getElem!_pos _ _ (by rw [List.length_map, len, Shape.values]; have := k.isLt; omega), List.getElem_map]

theorem mirrors_openKey (hF : (frame Y g).Ok) {x : PlanEchoed} (plays : Plays W κ l m (.planned x)) (p : Plain Y g.a O) {tags : Bytes}
    (t : Told' W κ l m m' O (.planned x) (.openKey tags)) :
    Mirrors W κ l m m' O (.planned x) (.planned { x with earlier := { x.earlier with held := hide Y x.earlier.held } }) (.openKey tags) := by
  obtain ⟨π, hπ, ech, pl, un⟩ := plays
  obtain ⟨inn, got, ris, is, hd⟩ := id ech
  have q := plain_tabled (blank Y) g.a κ x.earlier.session.sid
  obtain ⟨lots, zip, size, place⟩ := plan_places hF is pl
  set L := List.ofFn fun j => ((π.place none j).1.val + 1, (π.place none j).2.val)
  set y := layout (based Y g.a) g (shapeOf Y.sh) x.earlier.deal x.plan.passing
  /- the step on any holdings -/
  have op : ∀ h : Holdings, PlanEchoed.open (based Y g.a) g { x with earlier := { x.earlier with held := h } } tags = (do
      x.earlier.session.on g
      x.earlier.session.links.hold (based Y g.a) g x.digest tags
      pure (⟨x.earlier.session, x.plan, x.digest, List.ofFn fun j => (π.place none j).2.val, (h.gather L).2.2, (h.gather L).1, y,
        (List.range π.size).map (h.nonce (based Y g.a) g y x.plan.marks)⟩, pack (h.gather L).2.1) : Except Spec.Abort _) := fun h => by
    simp only [PlanEchoed.open, inn.1, lots, zip, ← size]; rfl
  have e1 : x.open O g tags = PlanEchoed.open (based Y g.a) g { x with earlier := { x.earlier with held := x.earlier.held } } tags :=
    open_plain p x tags
  have e2 : PlanEchoed.open (tabled (based Y g.a) (blank Y) κ x.earlier.session.sid) g
      { x with earlier := { x.earlier with held := hide Y x.earlier.held } } tags =
      PlanEchoed.open (based Y g.a) g { x with earlier := { x.earlier with held := hide Y x.earlier.held } } tags := open_plain q _ tags
  rw [op] at e1 e2
  have refuse : ∀ c, x.open O g tags = .error c → PlanEchoed.open (tabled (based Y g.a) (blank Y) κ x.earlier.session.sid) g
      { x with earlier := { x.earlier with held := hide Y x.earlier.held } } tags = .error c →
      Mirrors W κ l m m' O (.planned x) (.planned { x with earlier := { x.earlier with held := hide Y x.earlier.held } }) (.openKey tags) :=
    fun c r1 r2 => mirrors_refused nofun (congrArg (next _) r1) (by simp only [acts, step, Local.sid, r2, next]) t
  cases e_on : x.earlier.session.on g with
  | error c => exact refuse c (by rw [e1, e_on]; rfl) (by rw [e2, e_on]; rfl)
  | ok _ =>
  cases e_h : x.earlier.session.links.hold (based Y g.a) g x.digest tags with
  | error c => exact refuse c (by rw [e1, e_on]; simp only [Bind.bind, Except.bind, e_h]) (by rw [e2, e_on]; simp only [Bind.bind, Except.bind, e_h])
  | ok _ =>
    simp only [e_on, e_h, Bind.bind, Except.bind, Pure.pure, Except.pure] at e1 e2
    have h1 : step O g (.planned x) (.openKey tags) = _ := congrArg (next .opened) e1
    simp only [Told', Mirrors, h1, next] at t ⊢
    obtain ⟨rfl, π', hπ', o, sv, hr⟩ := t
    obtain rfl : π = π' := Option.some.inj (hπ.symm.trans hπ')
    rw [gather_eq hF ech pl.1] at hr ⊢
    obtain ⟨z, e3⟩ : ∃ z, PlanEchoed.open (tabled (based Y g.a) (blank Y) κ x.earlier.session.sid) g
        { x with earlier := { x.earlier with held := hide Y x.earlier.held } } tags = .ok z := ⟨_, e2⟩
    have hz := Except.ok.inj (e2.symm.trans e3)
    refine ⟨.opened z.1, ?_, π, hπ, ?_⟩
    · simp only [acts, step, Local.sid, e3, next]
      refine (yields_ask sv).bind ?_
      show Yields W (pure _) _ _ _
      rw [← hz, hr, gather_hide hF ech pl.1, plus_pack (by rw [opVals_length, opVals_length]) (List.ne_nil_of_length_pos (by
        rw [opVals_length]; exact Nat.mul_pos (by norm_num) (Nat.succ_pos _))), opVals_add]
      simp only [sharesAt_eq, Prod.fst_add]
      exact yields_pure _
    · rw [← hz]
      simp only [World.after, gather_hide hF ech pl.1]
      refine congrArg Local.opened ?_
      rw [show (hide Y x.earlier.held).gather L = _ from gather_hide hF ech pl.1 none]
      congr 1
      refine List.ext_getElem (by simp) fun v h1 h2 => ?_
      have hv : v < π.size := by simpa using h1
      rw [List.getElem_mapIdx, List.getElem_map, List.getElem_map, List.getElem_range]
      simp only [Holdings.nonce, (place v hv).2, gather_eq hF ech pl.1, gather_hide hF ech pl.1, hideNonce, (un.2 v).2,
        Option.elim_none, add_zero]
      rw [if_neg (List.ne_nil_of_length_pos (by rw [List.length_ofFn]; norm_num)),
        if_neg (List.ne_nil_of_length_pos (by rw [opVals_length]; exact Nat.mul_pos (by norm_num) (Nat.succ_pos _)))]

end Refine.RangeKeys.Code
