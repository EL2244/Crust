import MoulinCores.Proof.Engine.Basic
import SeedEngine.Proof.PlainSeparates

/-! # A start in the functionality keeps its invariant -/
noncomputable section
namespace MoulinCores.Run.Over.Start
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}
  {s₁ : Vec 5 ℤ} {f : (F.setting C C').Func} {T T' : Tab (ZV F C C')} {j : p.Party} {o : F.Order} {rid : F.Dg}

variable (X) in
/-- The record that a start finds or makes. -/
def found (f : (F.setting C C').Func) (o : F.Order) (rid : F.Dg) : (F.setting C C').Record :=
  let y := o.request (X.layout o)
  (f.records rid).getD ⟨.inl o, y,
    fun k c => ((y.prog.reads k c).bind fun _ => ((f.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
    f.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
variable (X) in
def joinedRecord (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) (rid : F.Dg) : (F.setting C C').Record :=
  { found X f o rid with priv := update (found X f o rid).priv j (some 0) }
def unsalted (f : (F.setting C C').Func) (j : p.Party) : (F.setting C C').Func := { f with salt := update f.salt j none }
variable (X) in
/-- The state after a start that was taken, with the hidden streams `hid`. -/
def after (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) (rid : F.Dg) (hid : F.Dg → F.Sources × F.Values) : (F.setting C C').Func :=
  { f with
    hid := hid, salt := update f.salt j none, records := update f.records rid (some (joinedRecord X f j o rid))
    stand := put f.stand j (f.count j) (.joined rid) }
variable (X) in
def Fits (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) : Prop :=
  (o.request (X.layout o)).Fits j (f.salt j) 0 (fun g k n => if f.holds j g then ((f.made g).bind (· k n)).bind (·.1) else none) (f.stood j)
variable (X) in
def Takes (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) (rid : F.Dg) : Prop :=
  (found X f o rid).x = .inl o ∧ (found X f o rid).priv j = none

theorem user_start (f : (F.setting C C').Func) (j : p.Party) (o : F.Order) : user X.profile (.start j (.inl o) 0) f =
    (if o.size ≤ F.most ∧ Fits X f j o then (fun rid : F.Dg =>
      if Takes X f j o rid then (some (rid, f.count j), after X f j o rid f.hid) else (none, unsalted f j)) <$>
        (call (Setting.Hash.name (G := F.setting C C') (.inl o)) : Prog _ (Hash.Ans _) F.Dg)
    else pure (none, f) : Prog _ (Hash.Ans _) (Option (F.Dg × ℕ) × (F.setting C C').Func)) := by
  by_cases h : o.size ≤ F.most
  · have e : X.profile.parse (.inl o) = some (o.request (X.layout o)) := if_pos h
    simp only [user, e, h, true_and]
    split_ifs with a b b
    · rw [← bind_pure_comp]
      refine congrArg _ (funext fun rid => congrArg pure ?_)
      by_cases t : Takes X f j o rid
      · exact (if_pos t).trans (if_pos t).symm
      · exact (if_neg t).trans (if_neg t).symm
    · exact absurd a b
    · exact absurd b a
    · rfl
  · have e : X.profile.parse (.inl o) = none := if_neg h
    simp only [user, e, h, false_and, if_false]

theorem Sound.unsalt (h : Sound X s₁ f T) (j : p.Party) : Sound X s₁ (unsalted f j) T :=
  have old (l) (e : ((unsalted f j).salt l).isSome) : (f.salt l).isSome := by
    by_cases c : l = j
    · subst c; simp [unsalted] at e
    · simpa [unsalted, update_of_ne c] using e
  { h with salt := fun l e => h.salt l (old l e), counted := fun l e => h.counted l (old l e) }

theorem put_self {β : Type} (s : p.Party → ℕ → β) (j m) (b : β) : put (G := F.setting C C') s j m b j m = b := by simp [Setting.put]
theorem put_ne {β : Type} (s : p.Party → ℕ → β) {j m l n} (b : β) (h : ¬ (l = j ∧ n = m)) : put (G := F.setting C C') s j m b l n = s l n := by
  unfold Setting.put
  by_cases c : l = j
  · subst c; rw [update_self, update_of_ne fun e => h ⟨rfl, e⟩]
  · rw [update_of_ne c]

/-- All that a start which is taken rests on. -/
structure Taken (X : F.Rules C C') (s₁ : Vec 5 ℤ) (f : (F.setting C C').Func) (T : Tab (ZV F C C')) (j : p.Party) (o : F.Order) (rid : F.Dg) :
    Prop where
  sound : Sound X s₁ f T
  size : o.size ≤ F.most
  fits : Fits X f j o
  takes : Takes X f j o rid
  name : T (.inl (.inl (.name (.inl o)))) = some rid

namespace Taken
variable (h : Taken X s₁ f T j o rid)
include h
theorem salted : (f.salt j).isSome := by have := h.fits.2.1; simp [this]
theorem honest : j ∉ C := (h.sound.salt j h.salted).1
theorem idle : f.stand j (f.count j) = .idle := (h.sound.salt j h.salted).2.2.1
theorem prepares : j ∈ F.preparers o.crew := h.fits.1
/-- An earlier record under this name has not been joined by all. -/
theorem old {B} (e : f.records rid = some B) : found X f o rid = B ∧ B.x = .inl o ∧ B.req = o.request (X.layout o) ∧ B.priv j = none ∧
    ¬ B.Joined ∧ B.first = none ∧ ∀ l r, B.given l r = none := by
  have a : found X f o rid = B := by simp [found, e]
  have x := h.takes; rw [Takes, a] at x
  obtain ⟨o', b, -, c, -⟩ := h.sound.request rid B e
  obtain rfl : o' = o := Sum.inl.inj (b.symm.trans x.1)
  have n : ¬ B.Joined := fun J => by
    have := J j (by rw [c]; exact h.prepares) h.honest
    simp [x.2] at this
  refine ⟨a, x.1, c, x.2, n, ?_, fun l r => by_contra fun z => n ((h.sound.given rid B _ e b l).1 r (Option.ne_none_iff_isSome.1 z)).1⟩
  rcases z : B.first with _ | ⟨g, y⟩
  · rfl
  · exact (n (h.sound.first rid B _ g y e b z).1.born.1).elim
theorem found_facts : (found X f o rid).x = .inl o ∧ (found X f o rid).req = o.request (X.layout o) ∧ (found X f o rid).first = none ∧
    (∀ l r, (found X f o rid).given l r = none) ∧ (found X f o rid).priv j = none := by
  rcases e : f.records rid with _ | B
  · simp [found, e]
  · obtain ⟨a, b, c, d, -, g, i⟩ := h.old e
    rw [a]; exact ⟨b, c, g, i, d⟩
theorem not_first {B g y} (e : f.records rid = some B) : B.first ≠ some (g, y) := by rw [(h.old e).2.2.2.2.2.1]; simp
/-- A batch of attempts is not born at a start. -/
theorem born (b : Born (joinedRecord X f j o rid) o) : o.program ≠ .attempts := fun a => b.2 a fun l _ => h.found_facts.2.2.2.1 l _
end Taken

section After
variable {hid : F.Dg → F.Sources × F.Values}
theorem after_records (rid') : (after X f j o rid hid).records rid' =
    if rid' = rid then some (joinedRecord X f j o rid) else f.records rid' := by
  by_cases c : rid' = rid
  · subst c; simp [after]
  · simp [after, c]
theorem after_streams (hh : ∀ r, r ≠ rid → hid r = f.hid r) {rid'} (e : rid' ≠ rid) {P} :
    (after X f j o rid hid).streams P rid' = f.streams P rid' := by
  unfold Func.streams
  rcases k : f.known with _ | k' <;> simp [after, k, hh _ e]
/-- A record after the start is the new one, or an old one under another name. -/
theorem after_cases {rid' B} (e : (after X f j o rid hid).records rid' = some B) :
    (rid' = rid ∧ B = joinedRecord X f j o rid) ∨ (rid' ≠ rid ∧ f.records rid' = some B) := by
  rw [after_records] at e
  split_ifs at e with c
  · exact .inl ⟨c, (Option.some.inj e).symm⟩
  · exact .inr ⟨c, e⟩
theorem after_old {rid' B} (c : rid' ≠ rid) (e : f.records rid' = some B) : (after X f j o rid hid).records rid' = some B := by
  rw [after_records, if_neg c, e]
theorem after_new : (after X f j o rid hid).records rid = some (joinedRecord X f j o rid) := by rw [after_records, if_pos rfl]
theorem after_stand {l m} (c : ¬ (l = j ∧ m = f.count j)) : (after X f j o rid hid).stand l m = f.stand l m := put_ne _ _ c
theorem after_stand_self : (after X f j o rid hid).stand j (f.count j) = .joined rid := put_self ..
theorem Taken.runs_iff (h : Taken X s₁ f T j o rid) {l m rid'} (c : ¬ (l = j ∧ m = f.count j)) :
    RunsOn (after X f j o rid hid) l m rid' ↔ RunsOn f l m rid' := by
  unfold RunsOn
  rw [after_stand c]
  refine or_congr_right (or_congr_right ⟨fun z => ?_, fun z => ?_⟩) <;> obtain ⟨out, B, y, a, b, d⟩ := z
  · rcases after_cases b with ⟨-, rfl⟩ | ⟨-, b⟩
    · exact absurd (h.found_facts.2.2.1.symm.trans d) (by simp)
    · exact ⟨out, B, y, a, b, d⟩
  · exact ⟨out, B, y, a, after_old (fun e => h.not_first (e ▸ b) d) b, d⟩
theorem runs_self {rid'} : RunsOn (after X f j o rid hid) j (f.count j) rid' ↔ rid' = rid := by
  unfold RunsOn
  rw [after_stand_self]
  exact ⟨fun a => by rcases a with a | ⟨_, a⟩ | ⟨_, _, _, a, -⟩ <;> cases a; rfl, fun e => .inl (e ▸ rfl)⟩
theorem Taken.no_run (h : Taken X s₁ f T j o rid) (m) : ¬ RunsOn f j m rid := by
  rintro (a | ⟨r, a⟩ | ⟨_, B, _, -, b, d⟩)
  · obtain ⟨B, b, c, -⟩ := h.sound.joined j m rid a
    simp [(h.old b).2.2.2.1] at c
  · obtain ⟨-, B, b, c, -⟩ := h.sound.going j m rid r a
    simp [(h.old b).2.2.2.1] at c
  · exact h.not_first b d
theorem priv_some {l} (e : ((found X f o rid).priv l).isSome) : ((joinedRecord X f j o rid).priv l).isSome := by
  by_cases c : l = j
  · subst c; simp [joinedRecord]
  · simpa [joinedRecord, update_of_ne c] using e
theorem priv_ne {l} (c : l ≠ j) : (joinedRecord X f j o rid).priv l = (found X f o rid).priv l := update_of_ne c ..
theorem priv_self : (joinedRecord X f j o rid).priv j = some 0 := update_self ..

theorem storeOf_mem (short : Stored F) (s l) :
    Store.at (G := F.setting C C') (storeOf s₁ short) none s l ∈ (F.kind s).W := by
  cases s with
  | short n =>
    by_cases c : n.val = 16
    · simp only [Store.at, storeOf, if_pos c]; exact ⟨_, rfl⟩
    · simp only [Store.at, storeOf, if_neg c]; exact zero_mem _
  | low => trivial
  | high => trivial
  | _ => exact Empty.elim l
theorem Taken.fair (h : Taken X s₁ f T j o rid) (t) : Fair (found X f o rid).req.prog s₁ ((found X f o rid).hand t) := by
  rcases e : f.records rid with _ | B
  · obtain ⟨short, st⟩ := (h.sound.salt j h.salted).2.2.2.2
    unfold found
    rw [e, Option.getD_none]
    refine ⟨⟨fun s c => ⟨?_, rfl⟩, fun s l => ?_⟩, fun i => ?_⟩
    · have gen {R : Type} [CommRing R] (W : Subring R) (u : Option R) (k : ∀ v, u = some v → v ∈ W) : u.getD 0 ∈ W := by
        cases u with | none => exact W.zero_mem | some v => exact k v rfl
      refine gen _ _ fun v z => ?_
      · obtain ⟨_, -, z₁⟩ := Option.bind_eq_some_iff.1 z
        obtain ⟨w, z, hw⟩ := Option.map_eq_some_iff.1 z₁
        rw [← hw]
        obtain ⟨m, hm, z⟩ := Option.bind_eq_some_iff.1 z
        obtain ⟨rid', B', y, b, d⟩ := h.sound.made _ (by rw [hm]; rfl)
        obtain ⟨o', x, -, -, -, -, fair, -⟩ := h.sound.request rid' B' b
        have := (h.sound.first rid' B' o' _ y b x d).2.1 0
        obtain rfl := Option.some.inj (hm.symm.trans this)
        obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 z
        exact Proof.Plain.Sep.wire_mem (fair _).1 _ _
    · show Store.at f.store none s l ∈ _
      rw [st]; exact storeOf_mem short s l
    · show Store.at f.store none (Sort'.short ⟨16, by omega⟩) i = _
      rw [st]; rfl
  · obtain ⟨o', -, -, -, -, -, fair, -⟩ := h.sound.request rid B e
    rw [(h.old e).1]; exact fair t

theorem Taken.after_sound (h : Taken X s₁ f T j o rid) (hh : ∀ r, r ≠ rid → hid r = f.hid r) : Sound X s₁ (after X f j o rid hid) T := by
  have S := h.sound
  obtain ⟨fx, fr, ff, fg, fp⟩ := h.found_facts
  have keep {l m st} (e : (after X f j o rid hid).stand l m = st) (n : st ≠ .joined rid) : f.stand l m = st := by
    by_cases c : l = j ∧ m = f.count j
    · obtain ⟨rfl, rfl⟩ := c; exact absurd (e.symm.trans after_stand_self) n
    · rwa [after_stand c] at e
  refine ⟨fun _ _ _ => (S.salt j h.salted).2.1, fun l e => ?_, fun l m e => ?_, fun rid' B e => ?_, fun l m rid' e => ?_, fun l m rid' r e => ?_,
    fun l m m' rid' a b => ?_, fun rid' B o' e x l => ?_, fun rid' B o' g y e x z => ?_, fun g e => ?_, S.holds, fun rid' B e y z => ?_,
    fun l m out e => ?_, fun _ _ => S.counted j h.salted, fun rid' B e => ?_⟩
  · have c : l ≠ j := by rintro rfl; simp [after] at e
    obtain ⟨a, b, d, r⟩ := S.salt l (by simpa [after, update_of_ne c] using e)
    exact ⟨a, b, (after_stand fun z => c z.1).trans d, r⟩
  · rw [after_stand (by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ e)]; exact S.later l m e
  · rcases after_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · refine ⟨o, fx, h.size, fr, ?_, by rw [show (joinedRecord X f j o rid').x = .inl o from fx]; exact h.name, h.fair, ?_, fun l z => ?_⟩
      · rcases e' : f.records rid' with _ | B
        · show ¬ (found X f o rid').spoiled
          simp [found, e']
        · obtain ⟨_, -, -, -, d, -⟩ := S.request _ B e'
          show ¬ (found X f o rid').spoiled
          rwa [(h.old e').1]
      · rcases e' : f.records rid' with _ | B
        · show (found X f o rid').stage ≤ _
          simp [found, e']
        · obtain ⟨o', x, -, -, -, -, -, d, -⟩ := S.request _ B e'
          obtain rfl : o' = o := Sum.inl.inj (x.symm.trans (h.old e').2.1)
          show (found X f o' rid').stage ≤ _
          rwa [(h.old e').1]
      · by_cases c : l = j
        · subst c; exact ⟨h.honest, h.prepares⟩
        · rw [priv_ne c] at z
          rcases e' : f.records rid' with _ | B
          · simp [found, e'] at z
          · obtain ⟨o', x, -, -, -, -, -, -, d⟩ := S.request _ B e'
            obtain rfl : o' = o := Sum.inl.inj (x.symm.trans (h.old e').2.1)
            exact d l (by rwa [(h.old e').1] at z)
    · exact S.request rid' B e
  · by_cases c : l = j ∧ m = f.count j
    · obtain ⟨rfl, rfl⟩ := c
      obtain rfl : rid = rid' := by rw [after_stand_self] at e; cases e; rfl
      exact ⟨_, after_new, by simp [priv_self], fg l⟩
    · rw [after_stand c] at e
      obtain ⟨B, a, b, d⟩ := S.joined l m rid' e
      by_cases z : rid' = rid
      · subst z; exact ⟨_, after_new, priv_some (by rwa [(h.old a).1]), fg l⟩
      · exact ⟨B, after_old z a, b, d⟩
  · obtain ⟨a, B, b, d⟩ := S.going l m rid' r (keep e (by simp))
    exact ⟨a, B, after_old (fun z => (h.old (z ▸ b)).2.2.2.2.1 d.2.1) b, d⟩
  · by_cases c : l = j ∧ m = f.count j <;> by_cases c' : l = j ∧ m' = f.count j
    · exact c.2.trans c'.2.symm
    · obtain ⟨rfl, rfl⟩ := c
      obtain rfl := runs_self.1 a
      exact (h.no_run _ ((h.runs_iff c').1 b)).elim
    · obtain ⟨rfl, rfl⟩ := c'
      obtain rfl := runs_self.1 b
      exact (h.no_run _ ((h.runs_iff c).1 a)).elim
    · exact S.once l m m' rid' ((h.runs_iff c).1 a) ((h.runs_iff c').1 b)
  · rcases after_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · refine ⟨fun r z => by simp [joinedRecord, fg] at z, fun a => ?_⟩
      rcases e' : f.records rid' with _ | B
      · simp [joinedRecord, found, e']
      · have := (S.given _ B o' e' ((h.old e').1 ▸ x) l).2 a
        rw [← (h.old e').1] at this; exact this
    · exact S.given rid' B o' e x l
  · rcases after_cases e with ⟨rfl, rfl⟩ | ⟨c, e⟩
    · exact absurd (ff.symm.trans z) (by simp)
    · rw [after_streams hh c]
      obtain ⟨a, b, d⟩ := S.first rid' B o' g y e x z
      refine ⟨a, b, fun r B' y' e' z' => ?_⟩
      rcases after_cases e' with ⟨rfl, rfl⟩ | ⟨-, e'⟩
      · exact absurd (ff.symm.trans z') (by simp)
      · exact d r B' y' e' z'
  · obtain ⟨r, B, y, a, b⟩ := S.made g e
    exact ⟨r, B, y, after_old (fun z => h.not_first (z ▸ a) b) a, b⟩
  · rcases after_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · rcases e' : f.records rid' with _ | B
      · simp [joinedRecord, found, e'] at z
      · have := S.own _ B e' y
        rw [← (h.old e').1] at this; exact this z
    · exact S.own rid' B e y z
  · obtain ⟨r, B, y, got, a, b, d⟩ := S.passed l m out (keep e (by simp))
    have c : r ≠ rid := fun z => h.not_first (z ▸ a) b
    exact ⟨r, B, y, got, after_old c a, b, by rwa [after_streams hh c]⟩
  · rcases after_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · rcases e' : f.records rid' with _ | B
      · refine ⟨show (found X f o rid').las = _ by simp [found, e', after], S.counted j h.salted, fun k l n => ?_⟩
        have := h.fits.2.2.2.1 k l (fr ▸ n)
        rwa [(S.salt j h.salted).2.2.2.1] at this
      · have := S.las _ B e'
        rwa [← (h.old e').1] at this
    · exact S.las rid' B e
end After

/-! ## The functionality and the copy take the same starts -/
section Twin
variable {f' : (F.setting C C').Func} {hid hid' : F.Dg → F.Sources × F.Values}
theorem stood_iff (S : Sound X s₁ f T) (S' : Sound X 0 f' T) (tw : Twin s₁ f f') (e : (f.salt j).isSome) (s l) :
    (f.stood j s l).isSome ↔ (f'.stood j s l).isSome := by
  rw [(S.salt j e).2.2.2.1, (S'.salt j (tw.salt ▸ e)).2.2.2.1]
  rcases tw.store with ⟨a, b⟩ | ⟨z, a, b⟩ <;> rw [a, b]
  cases s with
  | short m => by_cases c : m.val = 16 <;> simp only [storeOf, c, if_true, if_false, Option.isSome_some]
  | low => simp only [storeOf, Stored.blank, Option.isSome_map]
  | high => simp only [storeOf, Stored.blank, Option.isSome_map]
  | _ => exact Empty.elim l
theorem address_eq (tw : Twin s₁ f f') (g k n) : ((f.made g).bind (· k n)).bind (·.1) = ((f'.made g).bind (· k n)).bind (·.1) := by
  have := congrArg (fun z => (z.bind (· k n)).bind id) (tw.made g)
  rcases a : f.made g with _ | m <;> rcases b : f'.made g with _ | m' <;> simp only [a, b] at this ⊢
  · have := tw.made g; simp [a, b] at this
  · have := tw.made g; simp [a, b] at this
  · simpa [Option.bind_map, comp_def] using this
theorem fits_iff (S : Sound X s₁ f T) (S' : Sound X 0 f' T) (tw : Twin s₁ f f') : Fits X f j o ↔ Fits X f' j o := by
  unfold Fits Request.Fits
  simp only [tw.holds, address_eq tw]
  rw [← tw.salt]
  refine and_congr_right fun _ => and_congr_right fun e => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall₃_congr fun s l _ => stood_iff S S' tw (by simp [e]) s l
theorem found_rel (tw : Twin s₁ f f') : RecRel (found X f o rid) (found X f' o rid) := by
  have := tw.records rid
  unfold found
  rcases a : f.records rid with _ | B <;> rcases b : f'.records rid with _ | B' <;> rw [a, b] at this <;> cases this
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  · assumption
theorem takes_iff (tw : Twin s₁ f f') : Takes X f j o rid ↔ Takes X f' j o rid := by
  have r := found_rel (X := X) (o := o) (rid := rid) tw
  unfold Takes
  rw [r.x, r.priv, Option.map_eq_none_iff]
theorem joined_rel (tw : Twin s₁ f f') : RecRel (joinedRecord X f j o rid) (joinedRecord X f' j o rid) :=
  let r := found_rel (X := X) (o := o) (rid := rid) tw
  { r with
    priv := fun l => by
      by_cases c : l = j
      · subst c; rw [priv_self, priv_self]; rfl
      · rw [priv_ne c, priv_ne c, r.priv] }
theorem Twin.unsalt (tw : Twin s₁ f f') : Twin s₁ (unsalted f j) (unsalted f' j) := { tw with salt := congrArg (fun s : p.Party → Option F.Dg => update s j none) tw.salt }
theorem Twin.after (tw : Twin s₁ f f') (hh : ∀ r, r ≠ rid → hid r = f.hid r) (hh' : ∀ r, r ≠ rid → hid' r = f'.hid r)
    (x : (found X f o rid).x = .inl o) (link : Born (joinedRecord X f j o rid) o →
      Link C' o ((after X f j o rid hid).streams (found X f o rid).req.prog rid) s₁
        ((after X f' j o rid hid').streams (found X f o rid).req.prog rid)) :
    Twin s₁ (after X f j o rid hid) (after X f' j o rid hid') := by
  refine { tw with
    salt := congrArg (fun s : p.Party → Option F.Dg => update s j none) tw.salt, stand := fun l m => ?_, records := fun r => ?_, link := fun r B o' e z b => ?_ }
  · by_cases c : l = j ∧ m = f.count j
    · obtain ⟨rfl, rfl⟩ := c
      rw [after_stand_self, tw.count, after_stand_self]; rfl
    · rw [after_stand c, after_stand (tw.count ▸ c)]; exact tw.stand l m
  · rw [after_records, after_records]
    split_ifs
    exacts [.some (joined_rel tw), tw.records r]
  · rcases after_cases e with ⟨rfl, rfl⟩ | ⟨c, e⟩
    · obtain rfl : o' = o := Sum.inl.inj (z.symm.trans x)
      exact link b
    · rw [after_streams hh c, after_streams hh' c]; exact tw.link r B o' e z b
end Twin

end MoulinCores.Run.Over.Start
