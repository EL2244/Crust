import MoulinCores.Proof.Engine.First.CoreRight
import MoulinCores.Proof.Engine.First.TauValues
import MoulinCores.Proof.Engine.First.Tau

/-! # The translator's own copy: one move with uniform values at loose places -/
noncomputable section
namespace MoulinCores.Run.TauRight
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread LateRight
variable [D : Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} (X : F.Rules C C') {β : Type}

/-- The place is loose in the batch with this name. -/
def Lo (f : (F.setting C C').Func) (rid : F.Dg) (y : F.Spot) : Prop := ∃ o, inputs f rid = some (.inl o) ∧ (o.program' (X.layout o)).Loose y
abbrev Cells (F : Frame p) := F.Dg → F.Values × F.Values
/-- The hidden streams with other pieces of loose masks. -/
def hidS (f : (F.setting C C').Func) (m : Cells F) : Hid F := fun rid => ((f.hid rid).1, fun y => if Lo X f rid y then (m rid).1 y else (f.hid rid).2 y)
/-- The known streams under a name, for the program of its input. -/
def knownAt (k : (F.setting C C').Program → F.Dg → F.Streams) (x : Option (F.Order ⊕ Bytes)) (rid : F.Dg) : F.Streams := match x with
  | some (.inl o) => k (o.program' (X.layout o)) rid
  | _ => fun _ => (default, 0)
/-- All streams under a name. -/
def allAt (f : (F.setting C C').Func) (rid : F.Dg) : F.Streams := fun U =>
  if U = C' then f.hid rid else knownAt X (f.known.getD fun _ _ _ => (default, 0)) (inputs f rid) rid U
/-- The values that the copy shows, and uniform ones elsewhere. -/
def tauS (f : (F.setting C C').Func) (m : Cells F) : F.Dg → F.Values := fun rid y => if Lo X f rid y then -∑ U, (allAt X f rid U).2 y else (m rid).2 y
/-- All tag keys are zero. -/
structure Zero (f : (F.setting C C').Func) : Prop where
  store : Bare (f.store.at none)
  records : ∀ rid B, f.records rid = some B → Bare B.las
/-- The step keeps inputs, known streams and masks. -/
structure Steady (f f' : (F.setting C C').Func) : Prop where
  (inputs : inputs f' = inputs f) (known : f.known.isSome → f'.known = f.known) (masks : ∀ rid, (f'.hid rid).2 = (f.hid rid).2)
variable {X}
theorem Steady.refl (f : (F.setting C C').Func) : Steady f f := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
theorem Steady.lo {f f' : (F.setting C C').Func} (h : Steady f f') : Lo X f' = Lo X f := by unfold Lo; rw [h.inputs]
theorem lo_record {f : (F.setting C C').Func} (h : Inv X f) {rid B} (hB : f.records rid = some B) (y) : Lo X f rid y ↔ B.req.prog.Loose y := by
  obtain ⟨-, o, hx, -, hr⟩ := h.records rid B hB
  have e : inputs f rid = some (.inl o) := by simp only [inputs, hB, Option.map_some, hx]
  rw [hr]
  exact ⟨fun ⟨o', a, b⟩ => by cases e.symm.trans a; exact b, fun b => ⟨o, e, b⟩⟩
theorem lo_none {f : (F.setting C C').Func} {rid} (hB : f.records rid = none) (y) : ¬ Lo X f rid y := fun ⟨_, a, _⟩ => by
  simp [inputs, hB] at a
theorem lo_known {f : (F.setting C C').Func} (h : Inv X f) {rid y} (l : Lo X f rid y) : f.known.isSome := by
  cases hB : f.records rid with
  | none => exact absurd l (lo_none hB y)
  | some B => exact (h.records rid B hB).1
theorem streams_eq {f : (F.setting C C').Func} {k} (h : f.known = some k) (rid U) {P} : f.streams P rid U = if U = C' then f.hid rid else k P rid U := by
  simp only [Func.streams, pick, plus_eq, h, Option.getD_some]
theorem allAt_record {f : (F.setting C C').Func} (h : Inv X f) {rid B} (hB : f.records rid = some B) : allAt X f rid = f.streams B.req.prog rid := by
  obtain ⟨hk, o, hx, -, hr⟩ := h.records rid B hB
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have e : inputs f rid = some (.inl o) := by simp only [inputs, hB, Option.map_some, hx]
  funext U
  rw [streams_eq hk, allAt, e, hk, hr]; rfl
theorem Steady.tau {f f' : (F.setting C C').Func} (h : Steady f f') (i : Inv X f) (m) : tauS X f' m = tauS X f m := funext₂ fun rid y => by
  unfold tauS
  rw [h.lo]
  split_ifs with l
  · refine congrArg _ (sum_congr rfl fun U _ => ?_)
    rw [allAt, allAt, h.inputs, h.known (lo_known i l)]
    split_ifs
    exacts [congrFun (h.masks rid) y, rfl]
  · rfl
theorem Steady.hid {f f' : (F.setting C C').Func} (h : Steady f f') (e : f'.hid = f.hid) (m) : hidS X f' m = hidS X f m := by
  unfold hidS; rw [h.lo, e]
theorem src_of {f : (F.setting C C').Func} (h : f.known.isSome) (m rid) {P} : Src C' ((withHid (hidS X f m) f).streams P rid) (f.streams P rid) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  refine ⟨fun U => ?_, streams_off h _ rid⟩
  rw [streams_eq hk, streams_eq (f := withHid (hidS X f m) f) hk]
  split_ifs <;> rfl
/-- The fitted stream is that of the translator's own copy. -/
theorem loosened_eq {f : (F.setting C C').Func} (h : Inv X f) (z : Zero f) (m rid) :
    loosened (withHid (hidS X f m) f) rid (tauS X f m rid) = f.hid rid := by
  unfold loosened
  rw [show (withHid (hidS X f m) f).records = f.records from rfl]
  split
  · rename_i B hB
    obtain ⟨hk, o, -, -, hr⟩ := h.records rid B hB
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
    have s (U) := streams_eq (f := withHid (hidS X f m) f) hk rid U (P := B.req.prog)
    have al := allAt_record h hB
    refine Prod.ext (by dsimp only; rw [s, if_pos rfl]; rfl) (funext fun y => ?_)
    dsimp only
    split_ifs with l
    · have l' := (lo_record h hB y).2 l
      rw [show B.req.prog = o.program' (X.layout o) from congrArg (·.prog) hr] at l al ⊢
      rw [truth_bare (z.records rid B hB) l, tauS, if_pos l', al, ← add_sum_erase _ _ (mem_univ C'), ← add_sum_erase _ _ (mem_univ C'),
        streams_eq hk, if_pos rfl]
      have : ∑ U ∈ univ.erase C', ((B.hand ((withHid (hidS X f m) f).streams (o.program' (X.layout o)) rid)).t U).2 y =
          ∑ U ∈ univ.erase C', (f.streams (o.program' (X.layout o)) rid U).2 y :=
        sum_congr rfl fun U hU => congrArg (·.2 y) (streams_off (hk ▸ rfl) _ rid U (ne_of_mem_erase hU))
      rw [this]
      simp only [Record.hand]
      abel
    · rw [s, if_pos rfl]; exact if_neg fun c => l ((lo_record h hB y).1 c)
  · rename_i hB
    exact Prod.ext rfl (funext fun y => if_neg (lo_none hB y))

/-! ## The adversary's side -/
theorem adversary_steady {f : (F.setting C C').Func} (z : Zero f) (x) :
    Leaves (fun r => Zero r.2 ∧ (f.known.isSome → r.2.known = f.known)) (adversary X.matching x f) := by
  have stay : Zero f ∧ (f.known.isSome → f.known = f.known) := ⟨z, fun _ => rfl⟩
  have note {rid B'} (e : Bare B'.las) : ∀ rid' B₁, update f.records rid (some B') rid' = some B₁ → Bare B₁.las :=
    fun rid' B₁ a => by
      by_cases c : rid' = rid
      · subst c; rw [update_self] at a; cases a; exact e
      · exact z.records _ _ ((update_of_ne c ..).symm.trans a)
  cases x with
  | hash y => exact leaves_map (leaves_all _ fun _ => stay)
  | fix k => exact ⟨⟨z.1, z.2⟩, fun a => by obtain ⟨k', e⟩ := Option.isSome_iff_exists.1 a; simp only [e, Option.getD_some]⟩
  | points => exact stay
  | «show» rid places => exact stay
  | enter i n e offset =>
    simp only [adversary]
    (repeat' split) <;> first | exact stay | exact leaves_map (leaves_all _ fun _ => ⟨⟨z.1, note (by have := z.records _ _ ‹f.records _ = some _›; exact this)⟩, fun _ => rfl⟩)
  | spoil rid =>
    show Zero (Prod.snd _) ∧ (_ → (Prod.snd _ : (F.setting C C').Func).known = _)
    (repeat' split) <;> first | exact stay | exact ⟨⟨z.1, note (by have := z.records _ _ ‹f.records _ = some _›; exact this)⟩, fun _ => rfl⟩
  | _ =>
    show Zero _ ∧ (_ → (_ : (F.setting C C').Func).known = _)
    dsimp only
    (repeat' split) <;> first | exact ⟨⟨z.1, z.2⟩, fun _ => rfl⟩ | exact ⟨⟨z.1, note (by have := z.records _ _ ‹f.records _ = some _›; exact this)⟩, fun _ => rfl⟩
theorem judge_at {f : (F.setting C C').Func} {t} {i n} (ht : ∀ rid r, f.stand i n = .going rid r → t rid = f.hid rid) (o) :
    adversary X.matching (.judge i n o) (withHid t f) = (fun r => (r.1, withHid t r.2)) <$> adversary X.matching (.judge i n o) f := by
  simp only [adversary, map_pure]
  congr 2
  split
  · rename_i rid r g' e got y hs
    simp only [streams_born (ht rid r hs)]
    (repeat' split) <;> rfl
  all_goals rfl
/-- On the other masks, with the shown values fixed, the adversary gets what the translator's own copy gives. -/
theorem adv_own (g : Given X) {f : (F.setting C C').Func} (h : Inv X f) (z : Zero f) (m) (x) :
    @adv (D.withTau F (tauS X f m)) p F C C' X x (withHid (hidS X f m) f) = (fun r => (r.1, withHid (hidS X f m) r.2)) <$> adversary X.matching x f := by
  have fit (rid) : update (hidS X f m) rid (loosened (withHid (hidS X f m) f) rid ((D.withTau F (tauS X f m)).tau F rid)) rid = f.hid rid := by
    rw [update_self, Draws.withTau_tau, loosened_eq h z]
  cases x with
  | hash z => simp only [adv, adversary, Functor.map_map]
  | fix k => rfl
  | points => rfl
  | go i n => simp only [adv, adversary, map_pure]; congr 2; (repeat' split) <;> rfl
  | name rid e => simp only [adv, adversary, map_pure]; congr 2; (repeat' split) <;> rfl
  | «show» rid places =>
    simp only [adv, adversary, map_pure]
    simp only [streams_born (fit rid)]
  | judge i n o =>
    have e : @fitted (D.withTau F (tauS X f m)) p F C C' (withHid (hidS X f m) f) i n =
        withHid (@fitted (D.withTau F (tauS X f m)) p F C C' (withHid (hidS X f m) f) i n).hid f := @fitted_eq (D.withTau F _) _ _ _ _ _ i n
    simp only [adv]
    rw [e, judge_at fun rid r hs => ?_, Functor.map_map]
    unfold fitted
    rw [show (withHid (hidS X f m) f).stand i n = .going rid r from hs]
    exact fit rid
  | spoil rid =>
    simp only [adv, adversary, map_pure]
    congr 1
    split
    · rename_i B hB
      obtain ⟨-, o, -, -, hr⟩ := h.records rid B hB
      rw [if_neg fun c => c.1 (hr ▸ g.sealed o), if_neg fun c => c.1 (hr ▸ g.sealed o)]
    · rfl
  | enter i n e offset =>
    simp only [adv, adversary]
    split
    · split
      · rename_i B hB
        obtain ⟨hk, o, -, -, hr⟩ := h.records _ B hB
        split
        · split_ifs
          · simp only [Functor.map_map, enter_src (src_of hk m _) (congrArg (·.prog) hr)]; rfl
          · rfl
        · rfl
      · rfl
    · rfl

/-! ## Steps of the translator -/
theorem under_record {c : F.Copy C C'} {rid B} (hB : c.func.records rid = some B) : c.under rid = c.func.streams B.req.prog rid := by
  simp only [Copy.under, hB, Option.map_some, Option.getD_some]
theorem enter_own {c : F.Copy C C'} (h : Inv X c.func) {rid B o} (hB : c.func.records rid = some B) (m j n e offset) :
    Copy.enter (setH (hidS X c.func m) c) j n rid B o e offset = (fun r => (r.1, setH (hidS X c.func m) r.2)) <$> Copy.enter c j n rid B o e offset := by
  obtain ⟨hk, o', -, -, hr⟩ := h.records _ B hB
  have s : Src C' ((setH (hidS X c.func m) c).func.streams B.req.prog rid) (c.func.streams B.req.prog rid) := src_of hk m rid
  have q : B.req.prog = o'.program' (X.layout o') := congrArg (·.prog) hr
  unfold Copy.enter
  generalize (setH (hidS X c.func m) c).func.streams B.req.prog rid = t at s
  generalize c.func.streams B.req.prog rid = t' at s
  generalize hidS X c.func m = u
  have e₁ : B.enter t = B.enter t' := by funext x i r v y a b; exact enter_src s q ..
  have e₂ : B.shownTerms t = B.shownTerms t' := by funext x i r v a b; exact shownTerms_src s q ..
  dsimp only
  rw [privately_src s q, show o.others (C' := C') t = o.others (C' := C') t' from funext₃ (others_src s), e₁, e₂]
  simp only [_root_.map_bind, map_pure]
  exact congrArg₂ _ (congrArg (forEach o) (funext fun a => by rw [dealt_src s a]; rfl)) (funext fun d => rfl)
theorem make_own {c : F.Copy C C'} (h : Inv X c.func) (m o rid) :
    Copy.make (setH (hidS X c.func m) c) o rid = (fun c' => setH (hidS X c'.func m) c') <$> Copy.make c o rid := by
  have e : (∃ B, (setH (hidS X c.func m) c).func.records rid = some B ∧ B.Joined) = ∃ B, c.func.records rid = some B ∧ B.Joined := rfl
  unfold Copy.make
  simp only [e]
  split_ifs with J
  · obtain ⟨B, hB, -⟩ := J
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h.records _ B hB).1
    have s : Src C' ((setH (hidS X c.func m) c).func.streams B.req.prog rid) (c.func.streams B.req.prog rid) := src_of (hk ▸ rfl) m rid
    have a₁ : ((setH (hidS X c.func m) c).func.streams B.req.prog rid C').2 = (hidS X c.func m rid).2 := by
      rw [streams_eq (f := (setH (hidS X c.func m) c).func) hk, if_pos rfl]; rfl
    have a₂ : (c.func.streams B.req.prog rid C').2 = (c.func.hid rid).2 := by rw [streams_eq hk, if_pos rfl]
    rw [show (setH (hidS X c.func m) c).under rid = (setH (hidS X c.func m) c).func.streams B.req.prog rid from under_record hB,
      show c.under rid = c.func.streams B.req.prog rid from under_record hB]
    generalize (setH (hidS X c.func m) c).func.streams B.req.prog rid = t at s a₁
    generalize c.func.streams B.req.prog rid = t' at s a₂
    obtain ⟨v, rfl⟩ : ∃ v : _ → F.Values, t = fun U => ((t' U).1, v U) := ⟨fun U => (t U).2, funext fun U => Prod.ext (s.1 U) rfl⟩
    dsimp only at a₁ ⊢
    split
    · simp only [_root_.map_bind, map_pure]
      refine congrArg _ (funext fun v => congrArg _ ?_)
      show setH _ c = setH _ c
      congr 1
      funext rid'
      by_cases a : rid' = rid
      · subst a
        simp only [update_self, hidS, a₁, a₂]
        rfl
      · simp only [update_of_ne a, hidS, setH]; rfl
    · simp only [Functor.map_map]; rfl
    · rfl
  · rfl
theorem make_steady {c : F.Copy C C'} (h : Inv X c.func) (o rid) : Leaves (fun c' => ∃ t, c' = setH t c ∧ ∀ rid, (t rid).2 = (c.func.hid rid).2) (Copy.make c o rid) := by
  have same : ∃ t, c = setH t c ∧ ∀ rid, (t rid).2 = (c.func.hid rid).2 := ⟨c.func.hid, rfl, fun _ => rfl⟩
  simp only [Copy.make]
  split_ifs with J
  · obtain ⟨B, hB, -⟩ := J
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h.records _ B hB).1
    split
    · refine leaves_bind (leaves_true _) fun _ _ => ⟨_, rfl, fun rid' => ?_⟩
      by_cases a : rid' = rid
      · subst a; rw [update_self, under_record hB, streams_eq hk, if_pos rfl]
      · rw [update_of_ne a]
    · exact leaves_map (leaves_all _ fun _ => same)
    · exact same
  · exact same

end MoulinCores.Run.TauRight
