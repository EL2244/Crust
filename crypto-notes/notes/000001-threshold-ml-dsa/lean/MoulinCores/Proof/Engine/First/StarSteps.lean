import MoulinCores.Proof.Engine.First.StarOff
import MoulinCores.Proof.Engine.First.StarPlan
import MoulinCores.Proof.Engine.Unread

/-! # The pieces of loose masks in the state of the functionality: what a step reads and keeps -/
noncomputable section
namespace MoulinCores.Run.Star
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Unread Proof.Plain
variable [D : Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C')
set_option linter.unusedSectionVars false

/-- The functionality as code on its hash. -/
def code : (x : (F.setting C C').Both) → (F.setting C C').Func → Prog (F.setting C C').Hash (Hash.Ans _) (Both.Ans _ x × (F.setting C C').Func)
  | .inl c => user X.profile c | .inr c => adversary X.matching c
/-- The programs are wired, on sources that hold no loose mask. -/
def WiredFor : Prop := ∀ o : F.Order, ∃ L : (F.setting C C').Layout, (o.program' (X.layout o)).Wired L ∧
  ∀ a b : F.Sources × F.Values, a.1 = b.1 → (∀ y, ¬ (o.program' (X.layout o)).Loose y → a.2 y = b.2 y) → L.src a = L.src b
structure Inv (u : (F.setting C C').Func) : Prop where
  salt : ∀ j, (u.salt j).isSome → u.known.isSome
  records : ∀ rid r, u.records rid = some r → u.known.isSome ∧ ∃ o : F.Order, o.size ≤ F.most ∧ r.req = o.request (X.layout o)
  went : ∀ i n y, u.went i n = some y → ∃ o : F.Order, y.1 = o.program' (X.layout o)
variable {X}
section Sets
variable (u : (F.setting C C').Func)
/-- A tag that is or may become loose. -/
def Junk (rid : F.Dg) (y : F.Spot) : Prop := IsTag y ∧ ∀ r, u.records rid = some r → r.req.prog.Loose y
/-- A loose place whose earlier rounds are named. -/
def Ready (rid : F.Dg) (y : F.Spot) : Prop := ∃ r, u.records rid = some r ∧ r.req.prog.Loose y ∧ r.req.prog.round y ≤ r.stage + 1
def Open (rid : F.Dg) (y : F.Spot) : Prop := Junk u rid y ∧ ¬ Ready u rid y
def mix (S : F.Dg → F.Spot → Prop) (m m' : F.Dg → F.Values) : F.Dg → F.Values := fun rid y => if S rid y then m rid y else m' rid y
def pieces : F.Dg → F.Values := fun rid => (u.hid rid).2
/-- The state with other hidden pieces of masks. -/
abbrev setP (m : F.Dg → F.Values) : (F.setting C C').Func := { u with hid := fun rid => ((u.hid rid).1, m rid) }
def truthAt (rid : F.Dg) : F.Values := (u.records rid).elim 0 fun r => r.req.prog.truth (r.hand (u.streams r.req.prog rid)) 0 (r.run (u.streams r.req.prog rid) 0)
end Sets
variable {u u' : (F.setting C C').Func} {rid : F.Dg} {r : (F.setting C C').Record} {m : F.Dg → F.Values} {y : F.Spot}

theorem Inv.setP (h : Inv X u) (m) : Inv X (setP u m) := ⟨h.1, h.2, h.3⟩
theorem Inv.tag (h : Inv X u) (e : u.records rid = some r) (l : r.req.prog.Loose y) : IsTag y := by
  obtain ⟨-, o, -, hr⟩ := h.records rid r e
  rw [hr] at l; exact (loose_tag l).1
theorem Inv.two (h : Inv X u) (e : u.records rid = some r) (l : r.req.prog.Loose y) : 2 ≤ r.req.prog.round y := by
  obtain ⟨-, o, -, hr⟩ := h.records rid r e
  rw [hr] at l ⊢
  have t := (loose_tag l).1
  obtain ⟨S, φ, w, l⟩ := l
  have l' : o.role (X.layout o) y = .loose S φ w := l
  show 2 ≤ match o.role (X.layout o) y with | .idle => 0 | _ => o.round y
  rw [l']
  have : 1 ≤ o.ready := le_max_of_le_right (Nat.le_add_left ..)
  cases y <;> first | exact t.elim | (show 2 ≤ o.ready + _ + 1; omega)
theorem Inv.junk (h : Inv X u) (e : u.records rid = some r) : Junk u rid y ↔ r.req.prog.Loose y :=
  ⟨fun j => j.2 r e, fun l => ⟨h.tag e l, fun _ e' => by cases e.symm.trans e'; exact l⟩⟩
theorem Inv.ready_junk (h : Inv X u) (a : Ready u rid y) : Junk u rid y := let ⟨_, e, l, _⟩ := a; (h.junk e).2 l
theorem streams_setP (hk : u.known.isSome) (m rid U) {P} : (setP u m).streams P rid U = if U = C' then ((u.hid rid).1, m rid) else u.streams P rid U := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  simp only [Func.streams, pick, plus_eq, hk, Option.getD_some]
  split_ifs <;> rfl
theorem mask_setP (h : Inv X u) (e : u.records rid = some r) (hm : m rid y = pieces u rid y) (U) :
    r.req.prog.mask y ((setP u m).streams r.req.prog rid U) = r.req.prog.mask y (u.streams r.req.prog rid U) := by
  obtain ⟨hk, o, -, hr⟩ := h.records rid r e
  rw [hr, streams_setP hk m]
  split_ifs with hU
  · rw [hU, streams_plus]; exact hm
  · rfl
theorem off_setP (w : WiredFor X) (h : Inv X u) (e : u.records rid = some r) (hm : ∀ y, ¬ Junk u rid y → m rid y = pieces u rid y) :
    ∃ L, r.req.prog.Wired L ∧ Off r.req.prog L ((setP u m).streams r.req.prog rid) (u.streams r.req.prog rid) := by
  have mk (y) (l : ¬ r.req.prog.Loose y) := hm y fun j => l ((h.junk e).1 j)
  have ms (U y) (k : Keeps r.req.prog y) := mask_setP h e (mk y k.2) U
  obtain ⟨hk, o, -, hr⟩ := h.records rid r e
  obtain ⟨L, W, s⟩ := w o
  refine ⟨L, hr ▸ W, fun U => ?_, ms⟩
  rw [streams_setP hk m]
  split_ifs with hU
  · rw [hU, streams_plus]; exact s _ _ rfl fun y l => mk y (hr ▸ l)
  · rfl
/-- At a loose place the true reply moves with the hidden piece. -/
theorem truth_setP (h : Inv X u) (e : u.records rid = some r) (hm : ∀ y, ¬ Junk u rid y → m rid y = pieces u rid y) (l : r.req.prog.Loose y) :
    truthAt (setP u m) rid y = truthAt u rid y + pieces u rid y - m rid y := by
  obtain ⟨hk, o, -, hr⟩ := h.records rid r e
  have al {P} (U) : Alike (u.streams P rid U) ((setP u m).streams P rid U) := by
    rw [streams_setP hk m]
    split_ifs with hU
    · rw [hU, streams_plus]; exact ⟨rfl, fun y z => (hm y fun j => z j.1).symm⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  have hp : r.req.prog = o.program' (X.layout o) := by rw [hr]; rfl
  simp only [truthAt, e, Option.elim_some, Record.run, Record.hand]
  rw [hp] at l ⊢
  rw [truth_loose (loose_tag l).2 al _ _ _ (fun U hU => by rw [streams_setP hk m, if_neg hU]) _ _ l, ← run_alike (loose_tag l).2 al, streams_setP hk m,
    if_pos rfl, streams_plus]
  rfl

/-! ## What a step keeps -/
variable (X) in
structure Step (u u' : (F.setting C C').Func) : Prop where
  inv : Inv X u'
  hid : u'.hid = u.hid
  known : u.known.isSome → u'.known = u.known
  old : ∀ rid r, u.records rid = some r → ∃ r', u'.records rid = some r' ∧ r'.req = r.req ∧ r'.car = r.car ∧ r'.las = r.las ∧ r.stage ≤ r'.stage ∧
    ∀ y, r.req.prog.round y ≤ r.stage → r'.named y = r.named y
  new : ∀ rid r', u.records rid = none → u'.records rid = some r' → r'.stage = 0
theorem Inv.same (h : Inv X u) (hid : u'.hid = u.hid) (known : u'.known = u.known) (rec : u'.records = u.records)
    (salt : ∀ j, (u'.salt j).isSome → u.known.isSome)
    (went : ∀ i n y, u'.went i n = some y → ∃ o : F.Order, y.1 = o.program' (X.layout o) := by exact h.went) : Step X u u' :=
  ⟨⟨fun j a => known ▸ salt j a, fun rid r e => known ▸ h.records rid r (rec ▸ e), went⟩, hid, fun _ => known,
    fun _ r e => ⟨r, rec ▸ e, rfl, rfl, rfl, le_rfl, fun _ _ => rfl⟩, fun _ _ a b => by rw [rec, a] at b; cases b⟩
theorem Inv.refl (h : Inv X u) : Step X u u := h.same rfl rfl rfl h.salt
theorem Inv.note (h : Inv X u) (e : u.records rid = some r) {r'} (hid : u'.hid = u.hid) (known : u'.known = u.known)
    (rec : u'.records = update u.records rid (some r')) (salt : ∀ j, (u'.salt j).isSome → u.known.isSome) (a : r'.req = r.req) (b : r'.car = r.car)
    (c : r'.las = r.las) (d : r.stage ≤ r'.stage) (n : ∀ y, r.req.prog.round y ≤ r.stage → r'.named y = r.named y)
    (went : ∀ i n y, u'.went i n = some y → ∃ o : F.Order, y.1 = o.program' (X.layout o) := by exact h.went) : Step X u u' := by
  refine ⟨⟨fun j a => known ▸ salt j a, fun g z e' => known ▸ ?_, went⟩, hid, fun _ => known, fun g z e' => ?_, fun g z e₁ e₂ => ?_⟩
  · rw [rec] at e'
    by_cases hg : g = rid
    · subst hg; rw [update_self] at e'; cases e'; exact a ▸ h.records _ _ e
    · rw [update_of_ne hg] at e'; exact h.records _ _ e'
  · by_cases hg : g = rid
    · subst hg; cases e.symm.trans e'; exact ⟨r', by rw [rec, update_self], a, b, c, d, n⟩
    · exact ⟨z, by rw [rec, update_of_ne hg, e'], rfl, rfl, rfl, le_rfl, fun _ _ => rfl⟩
  · by_cases hg : g = rid
    · subst hg; rw [e] at e₁; cases e₁
    · rw [rec, update_of_ne hg, e₁] at e₂; cases e₂

theorem Inv.fresh (h : Inv X u) (e : u.records rid = none) (hk : u.known.isSome) {r'} (hid : u'.hid = u.hid) (known : u'.known = u.known)
    (rec : u'.records = update u.records rid (some r')) (z : r'.stage = 0) (q : ∃ o : F.Order, o.size ≤ F.most ∧ r'.req = o.request (X.layout o))
    (went : ∀ i n y, u'.went i n = some y → ∃ o : F.Order, y.1 = o.program' (X.layout o) := by exact h.went) :
    Step X u u' := by
  refine ⟨⟨fun _ _ => known ▸ hk, fun g y e' => ⟨known ▸ hk, ?_⟩, went⟩, hid, fun _ => known, fun g y e' => ?_, fun g y e₁ e₂ => ?_⟩
  · rw [rec] at e'
    by_cases hg : g = rid
    · subst hg; rw [update_self] at e'; cases e'; exact q
    · rw [update_of_ne hg] at e'; exact (h.records _ _ e').2
  · have hg : g ≠ rid := fun z => by rw [z, e] at e'; cases e'
    exact ⟨y, by rw [rec, update_of_ne hg, e'], rfl, rfl, rfl, le_rfl, fun _ _ => rfl⟩
  · rw [rec] at e₂
    by_cases hg : g = rid
    · subst hg; rw [update_self] at e₂; cases e₂; exact z
    · rw [update_of_ne hg, e₁] at e₂; cases e₂

theorem keeps (h : Inv X u) (x) : Leaves (fun z => Step X u z.2) (code X x u) := by
  rcases x with (⟨k, l, v, y⟩ | i | ⟨i, x, w⟩ | ⟨i, n, y⟩ | ⟨i, n⟩ | ⟨i, n, l⟩) |
    (z | k | _ | ⟨i, n⟩ | ⟨rid, e⟩ | ⟨rid, s⟩ | ⟨i, n, e, o⟩ | rid | ⟨i, n, o⟩) <;> simp only [code, user, adversary]
  · exact h.same rfl rfl rfl h.salt
  · split_ifs with c
    · exact leaves_map (leaves_all _ fun a => h.same rfl rfl rfl fun _ _ => c.2)
    · exact h.refl
  · split
    · exact h.refl
    next y hy =>
    split_ifs with c
    swap
    · exact h.refl
    have hk : u.known.isSome := h.salt i (by rw [c.2.1]; rfl)
    refine leaves_bind (leaves_true _) fun rid _ => ?_
    show Step X u _
    split_ifs with d
    · rcases e : u.records rid with _ | r
      · refine h.fresh e hk rfl rfl rfl rfl ?_
        rcases x with o | x
        · change ite _ _ _ = _ at hy
          split_ifs at hy with ho
          exact ⟨o, ho, (Option.some.inj hy).symm⟩
        · cases hy
      · exact h.note e rfl rfl rfl (fun _ _ => hk) rfl rfl rfl le_rfl fun _ _ => rfl
    · exact h.same rfl rfl rfl fun _ _ => hk
  · exact h.same rfl rfl rfl h.salt
  · exact h.refl
  · exact h.refl
  · exact leaves_map (leaves_all _ fun _ => h.refl)
  · refine ⟨⟨fun _ _ => rfl, fun g z e => ⟨rfl, (h.records g z e).2⟩, h.went⟩, rfl, fun a => ?_,
      fun _ r e => ⟨r, e, rfl, rfl, rfl, le_rfl, fun _ _ => rfl⟩, fun _ _ a b => by cases a.symm.trans b⟩
    obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 a
    simp only [hk, Option.getD_some]
  · exact h.refl
  · show Step X u _
    split
    · split
      · next r e =>
        split_ifs
        · refine h.same rfl rfl rfl h.salt fun j k y a => ?_
          by_cases c : j = i ∧ k = n
          · obtain ⟨rfl, rfl⟩ := c
            obtain ⟨-, o, -, q⟩ := h.records _ r e
            change put u.went j k _ j k = _ at a
            simp only [Setting.put, update_self, Option.some.injEq] at a
            exact ⟨o, by rw [← a, q]; rfl⟩
          · exact h.went j k y ((show put u.went i n _ j k = u.went j k by
              unfold Setting.put
              by_cases d : j = i
              · subst d; rw [update_self, update_of_ne fun z => c ⟨rfl, z⟩]
              · rw [update_of_ne d]).symm.trans a)
        · exact h.refl
      · exact h.refl
    · exact h.refl
  · show Step X u _
    split
    · next r e =>
      split_ifs
      · exact h.note e rfl rfl rfl h.salt rfl rfl rfl (Nat.le_succ _) fun y hy => if_neg fun z => by omega
      · exact h.refl
    · exact h.refl
  · exact h.refl
  · repeat' split
    any_goals exact h.refl
    next r e _ _ _ _ => exact leaves_map (leaves_all _ fun _ => h.note e rfl rfl rfl h.salt rfl rfl rfl le_rfl fun _ _ => rfl)
  · show Step X u _
    split
    · next r e =>
      split_ifs
      · exact h.note e rfl rfl rfl h.salt rfl rfl rfl le_rfl fun _ _ => rfl
      · exact h.refl
    · exact h.refl
  · show Step X u _
    split
    · split
      · next r e =>
        repeat' split
        any_goals exact h.same rfl rfl rfl h.salt
        all_goals exact h.note e rfl rfl rfl h.salt rfl rfl rfl le_rfl fun _ _ => rfl
      · exact h.same rfl rfl rfl h.salt
    all_goals exact h.same rfl rfl rfl h.salt

theorem Step.ready (s : Step X u u') (a : Ready u rid y) : Ready u' rid y := by
  obtain ⟨r, e, l, n⟩ := a
  obtain ⟨r', e', q, -, -, st, -⟩ := s.old rid r e
  exact ⟨r', e', q ▸ l, q ▸ n.trans (by omega)⟩
theorem Step.junk (s : Step X u u') (a : Junk u' rid y) : Junk u rid y := ⟨a.1, fun r e => by
  obtain ⟨r', e', q, -⟩ := s.old rid r e
  exact q ▸ a.2 r' e'⟩
/-- A place is not ready in the step that makes its record. -/
theorem Step.had (s : Step X u u') (a : Ready u' rid y) : ∃ r, u.records rid = some r := by
  obtain ⟨r', e', l, n⟩ := a
  rcases e : u.records rid with _ | r
  · have := s.inv.two e' l; have := s.new rid r' e e'; omega
  · exact ⟨r, rfl⟩
theorem Step.junk' (s : Step X u u') (e : u.records rid = some r) (a : Junk u rid y) : Junk u' rid y := by
  obtain ⟨r', e', q, -⟩ := s.old rid r e
  exact (s.inv.junk e').2 (q ▸ a.2 r e)
theorem Step.truth (h : Inv X u) (s : Step X u u') (a : Ready u rid y) : truthAt u' rid y = truthAt u rid y := by
  obtain ⟨r, e, l, n⟩ := a
  obtain ⟨r', e', q, c, d, st, nm⟩ := s.old rid r e
  obtain ⟨hk, o, -, hr⟩ := h.records rid r e
  have t : u'.streams r.req.prog rid = u.streams r.req.prog rid := by simp only [Func.streams, s.hid, s.known hk]
  have hp : r.req.prog = o.program' (X.layout o) := by rw [hr]; rfl
  simp only [truthAt, e, e', Option.elim_some, Record.run, Record.hand, t, q, c, d]
  refine truth_congr _ ((run_before _ _ _ _ (r' := r.stage) (by omega) n).trans (congrArg _ ?_))
  rw [hp] at nm ⊢
  rw [run_priv _ (r'.privs 0) (r.privs 0)]
  generalize r.stage = k at nm
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z
    rw [run_succ, run_succ, ih fun y hy => nm y (by omega)]
    split_ifs with b
    exacts [rfl, nm z b.le, rfl]

end MoulinCores.Run.Star
