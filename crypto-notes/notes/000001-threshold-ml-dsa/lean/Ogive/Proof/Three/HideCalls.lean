import Ogive.Proof.Three.HidePrice
/-! # Three signers on the box of terms: single calls of the box -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
open scoped ENNReal
variable {Γ : Setting} {G : Tb Γ} {β β' : Books Γ} {e e' : Extra Γ} {s s' s'' : St Γ} {h : Hd Γ} {l : List (Hd Γ)} {z : Cell Γ}

variable (G β e s) in
/-- Guard, but for the reasons why handles are shut. -/
structure Core : Prop where
  facts : Facts β e s.facts
  unknown : ∀ h ∈ s.shut, ¬ h.Known
  shape : ∀ h ∈ s.made, h.Shape
  lean : Sparse s.made
  tame : ∀ z ∈ s.asked, Tame z
  toks : ∀ pid a K i, (Hd.sd pid a K i ∈ s.made → Hd.tok pid a K i ∈ s.made) ∧
    (Hd.tok pid a K i ∈ s.made → Fact.has (𝒯 := box Γ) (.tok pid a K i) (G.pub (atH (.token pid a K i))) ∈ s.facts)
theorem Guard.core (g : Guard G β e s) : Core G β e s := ⟨g.facts, fun h m => (g.shut h m).1, g.shape, g.lean, g.tame, g.toks⟩
theorem Core.guard (c : Core G β e s) (k : ∀ h ∈ s.shut, Hid e h) : Guard G β e s := ⟨c.facts, fun h m => ⟨c.unknown h m, k h m⟩, c.shape, c.lean, c.tame, c.toks⟩
theorem Core.mono (c : Core G β e s) (o : ∀ h, Open β e h → Open β' e' h) (k : ∀ b, Seen β b → Seen β' b) : Core G β' e' s :=
  ⟨fun φ m => (c.facts φ m).imp (fun r h x => o h (r h x)) fun ⟨b, y, x, r⟩ => ⟨b, y, x, k b r⟩, c.unknown, c.shape, c.lean, c.tame, c.toks⟩
variable (s s') in
/-- Only facts, tests and the charge have changed. -/
structure Still : Prop where (later : s.Later s') (made : s'.made = s.made) (shut : s'.shut = s.shut) (asked : s'.asked = s.asked)
theorem Still.refl : Still s s := ⟨.refl s, rfl, rfl, rfl⟩
theorem Still.trans (a : Still s s') (b : Still s' s'') : Still s s'' := ⟨a.later.trans b.later, b.made.trans a.made, b.shut.trans a.shut, b.asked.trans a.asked⟩
theorem Core.still (c : Core G β e s) (k : Still s s') (f : Facts β e s'.facts) : Core G β e s' :=
  ⟨f, k.shut ▸ c.unknown, k.made ▸ c.shape, k.made ▸ c.lean, k.asked ▸ c.tame, fun pid a K i =>
    ⟨k.made ▸ (c.toks pid a K i).1, fun m => k.later.facts _ ((c.toks pid a K i).2 (k.made ▸ m))⟩⟩

/-! ## get, look, test and note -/
theorem run_fetch (c : Core G β e s) (m : h ∈ s.made) (o : Open β e h) : Run G (fetch h) s fun y s' => y = vl G h ∧ Core G β e s' ∧ Still s s' :=
  run_put (fun _ _ => ⟨m, c.lean⟩) fun _ _ => have k : Still s _ := ⟨s.later_next .., rfl, rfl, rfl⟩
    ⟨rfl, c.still k (List.forall_mem_cons.2 ⟨.inl (List.forall_mem_singleton.2 o), c.facts⟩), k⟩
theorem run_look {b : Gated Γ} (c : Core G β e s) (m : ∀ h ∈ b.reads, h ∈ s.made) (o : Seen β b) :
    Run G (put' (.look b)) s fun y s' => y = b.view (vl G) ∧ Core G β e s' ∧ Still s s' :=
  run_put (fun _ _ => ⟨m, c.lean⟩) fun _ _ => have k : Still s _ := ⟨s.later_next .., rfl, rfl, rfl⟩
    ⟨rfl, c.still k (List.forall_mem_cons.2 ⟨.inr ⟨b, _, rfl, o⟩, c.facts⟩), k⟩
/-- A test that passes is a hit. -/
theorem run_test {t : Test Γ} (c : Core G β e s) (m : ∀ h ∈ t.uses, h ∈ s.made) (p : price s.facts t.holds ≤ κ) :
    Run G (put' (.test t)) s fun y s' => y = false ∧ Core G β e s' ∧ Still s s' :=
  run_put (fun _ _ => ⟨⟨m, p⟩, c.lean⟩) fun _ n => have k : Still s _ := ⟨s.later_next .., rfl, rfl, rfl⟩
    ⟨decide_eq_false fun x => n (.inr (.inl x)), c.still k c.facts, k⟩
theorem run_note {d} (c : Core G β e s) : Run G (put' (.note d)) s fun _ s' => d ∈ s'.noted ∧ Core G β e s' ∧ Still s s' :=
  run_put (fun _ _ => ⟨trivial, c.lean⟩) fun _ _ => have k : Still s _ := ⟨s.later_next .., rfl, rfl, rfl⟩
    ⟨List.mem_cons_self .., c.still k c.facts, k⟩

/-! ## ask -/
variable (G s s' z) in
/-- What a public call that does not hit shows. -/
structure Asked : Prop where
  (later : s.Later s') (made : s'.made = s.made) (shut : s'.shut = s.shut) (asked : s'.asked = z :: s.asked)
  off : ∀ h ∈ s.shut, h.point (vl G) ≠ z
  fresh : z ∉ s.asked → (∀ h ∈ s.made, h.point (vl G) ≠ z) → ∀ d, mark z (G.pub z) = some d → d ∉ s.noted
theorem run_ask (g : Guard G β e s) (bl : Blocks β e) (t : Tame z) : Run G (ask z) s fun y s' => y = G.pub z ∧ Guard G β e s' ∧ Asked G s s' z :=
  run_put (fun b _ => ⟨⟨fun h m => price_shut g.facts bl (g.shape h (b.paid.tidy.sub.subset m)) (g.shut h m).1 (g.shut h m).2 t, peak_mark z⟩, g.lean⟩) fun _ n =>
    ⟨rfl, ⟨g.facts, g.shut, g.shape, g.lean, List.forall_mem_cons.2 ⟨t, g.tame⟩, g.toks⟩, s.later_next .., rfl, rfl, rfl,
      fun h m x => n (.inr (.inl ⟨h, m, x⟩)), fun a b _ x y => State.fresh_ask n ⟨a, b⟩ x (State.noted_marks y)⟩

/-! ## make, bind and unlock -/
variable (β e h) in
/-- The handle may be named. -/
structure Good : Prop where
  shape : h.Shape
  known : h.Known → Open β e h ∧ ∀ d ∈ h.needs, Open β e d
  hidden : ¬ h.Known → h.face ≠ none → ∀ F, Facts β e F → ∀ z, price F (h.point · = z) ≤ κ
/-- Each handle comes after those that it needs. -/
def Ordered : List (Hd Γ) → List (Hd Γ) → Prop | _, [] => True | M, h :: l => (∀ d ∈ h.needs, d ∈ M) ∧ Ordered (h :: M) l
theorem Ordered.mono {M M' : List (Hd Γ)} (o : Ordered M l) (k : ∀ d ∈ M, d ∈ M') : Ordered M' l := by
  induction l generalizing M M' with
  | nil => trivial
  | cons h l ih => exact ⟨fun d m => k d (o.1 d m), ih o.2 fun d m => (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self ..) fun m => List.mem_cons_of_mem _ (k d m)⟩
theorem ordered_of {M : List (Hd Γ)} (k : ∀ h ∈ l, ∀ d ∈ h.needs, d ∈ M) : Ordered M l := by
  induction l generalizing M with
  | nil => trivial
  | cons h l ih => exact ⟨k h (List.mem_cons_self ..), ih fun x m d r => List.mem_cons_of_mem _ (k x (List.mem_cons_of_mem _ m) d r)⟩
theorem Ordered.append {M l' : List (Hd Γ)} (o : Ordered M l) (o' : ∀ h ∈ l', ∀ d ∈ h.needs, d ∈ M ∨ d ∈ l) : Ordered M (l ++ l') := by
  induction l generalizing M with
  | nil => exact ordered_of (by simpa using o')
  | cons h l ih => exact ⟨o.1, ih o.2 fun x m d r => by have := o' x m d r; simp only [List.mem_cons] at this ⊢; tauto⟩
theorem Sparse.mono {l' : List (Hd Γ)} (k : Sparse l') (m : ∀ h ∈ l, h ∈ l') : Sparse l := fun h a h' b => k h (m h a) h' (m h' b)
/-- The face of the handle names it. -/
def Hd.Named : Hd Γ → Prop | shf .. | msk .. | bld .. => False | _ => True
theorem lean_named {M : List (Hd Γ)} (k : Sparse M) (n : ∀ h ∈ l, h.Named) : Sparse (l ++ M) := by
  have key (h h' : Hd Γ) (n : h.Named) (f) (a : f ∈ h.face) (b : f ∈ h'.face) : h = h' := by
    cases h <;> cases a <;> first | exact n.elim | (cases h' <;> cases b <;> rfl)
  intro h a h' b f x y
  rcases List.mem_append.1 a with a | a
  · exact key h h' (n h a) f x y
  rcases List.mem_append.1 b with b | b
  exacts [(key h' h (n h' b) f y x).symm, k h a h' b f x y]
theorem own_known (k : h.Known) : ¬ h.own := by
  cases h <;> first | exact k.elim | exact Bool.false_ne_true | exact fun m => of_decide_eq_true m k
theorem price_pair (b : Base G s) (n : ¬ s.hit) (c : Core G β e s) (sh : h.Shape) (new : h ∉ s.made) (nd : ∀ d ∈ h.needs, d ∈ s.made) (le : Sparse (h :: s.made))
    {h' : Hd Γ} (m : h' ∈ s.made) : (price s.facts fun a => h.point a = h'.point a) ≤ 0 := price_le_of_zero fun a f x => by
  rcases point_cases sh (c.shape h' m) x with rfl | ⟨y, p, q⟩ | ⟨pid, i, K, j, pid', i', K', rfl, rfl, p⟩
  · exact new m
  · exact new (le h (List.mem_cons_self ..) h' (List.mem_cons_of_mem _ m) y p q ▸ m)
  · have t := nd _ (List.mem_singleton_self _); have t' := (c.toks _ _ _ _).1 m
    have v : a (.tok pid i K j) = _ := f _ ((c.toks _ _ _ _).2 t); have v' : a (.tok pid' i' K' j) = _ := f _ ((c.toks _ _ _ _).2 t')
    have := (b.sound n).made_apart t t' (congrArg (some ∘ Sum.inl) (val_tok ..)) (congrArg (some ∘ Sum.inl) ((val_tok ..).trans (v'.symm.trans (p.symm.trans v))))
    simp only [Hd.point, Cell.ora.injEq, Sum.inr.injEq, Sum.inl.injEq, Point.token.injEq] at this
    obtain ⟨rfl, rfl, rfl, -⟩ := this
    exact new m
variable (s s' l) in
/-- The handles of l were named. -/
structure Entered : Prop where
  (later : s.Later s') (asked : s'.asked = s.asked)
  made : ∀ h, h ∈ s'.made ↔ h ∈ s.made ∨ h ∈ l
  shut : ∀ h, h ∈ s'.shut ↔ h ∈ s.shut ∨ (h ∈ l ∧ h ∉ s.made ∧ ¬ h.Known)
theorem run_one (c : Core G β e s) (g : h ∈ s.made ∨ Good β e h) (nd : ∀ d ∈ h.needs, d ∈ s.made) (le : Sparse (h :: s.made)) :
    Run G (if h.Known then put' (.bind h) else put' (.make h) : X Γ Unit) s fun _ s' => Core G β e s' ∧ Entered s s' [h] := by
  by_cases m : h ∈ s.made
  · have k : Entered s s [h] := ⟨.refl s, rfl, by simp [m], by simp +contextual [m]⟩
    refine run_ite (fun _ => run_put (fun _ _ => ⟨fun x => (x m).elim, ?_⟩) fun _ _ => ?_) fun _ => run_put (fun _ _ => ⟨fun x => (x m).elim, ?_⟩) fun _ _ => ?_
    all_goals first | (rw [step_snd, State.next_bind_old _ _ m]) | (rw [step_snd, State.next_make_old _ _ m])
    exacts [c.lean, ⟨c, k⟩, c.lean, ⟨c, k⟩]
  have g := g.resolve_left m
  have toks (F : List (box Γ).Fact) (sub : ∀ φ ∈ s.facts, φ ∈ F) (new : h.Known → Fact.has (𝒯 := box Γ) h (vl G h) ∈ F) (pid a K i) :
      (Hd.sd pid a K i ∈ h :: s.made → Hd.tok pid a K i ∈ h :: s.made) ∧
      (Hd.tok pid a K i ∈ h :: s.made → Fact.has (𝒯 := box Γ) (.tok pid a K i) (G.pub (atH (.token pid a K i))) ∈ F) := by
    refine ⟨fun x => List.mem_cons_of_mem _ ?_, fun x => ?_⟩ <;> rcases List.mem_cons.1 x with rfl | x
    exacts [nd _ (List.mem_singleton_self _), (c.toks _ _ _ _).1 x, val_tok G pid a K i ▸ new trivial, sub _ ((c.toks _ _ _ _).2 x)]
  refine run_ite (fun k => run_put (fun b n => ⟨fun _ => ⟨own_known k, nd, fun h' x _ => price_pair b n c g.shape m nd le x, peak_stamp h⟩, ?_⟩)
    fun _ _ => ?_) fun k => run_put (fun b n => ⟨fun _ => ⟨nd, fun z x => price_ask g.shape k (c.tame z x) fun f => g.hidden k f _ c.facts z,
      fun h' x => price_pair b n c g.shape m nd le x, peak_stamp h⟩, ?_⟩) fun _ _ => ?_
  · simpa [m] using le
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, s.later_next .., by simp, by simp [m, or_comm], by simp [k]⟩ <;>
      simp only [step_snd, State.facts_bind, State.shut_bind, State.made_bind, State.asked_bind, if_neg m]
    exacts [List.forall_mem_cons.2 ⟨.inl (List.forall_mem_singleton.2 (g.known k).1), List.forall_mem_cons.2 ⟨.inl (g.known k).2, c.facts⟩⟩, c.unknown,
      List.forall_mem_cons.2 ⟨g.shape, c.shape⟩, le, c.tame, toks _ (fun _ x => by simp [x]) fun _ => List.mem_cons_self ..]
  · simpa [m] using le
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, s.later_next .., by simp, by simp [m, or_comm], fun x => by
      simp only [step_snd, State.shut_make, if_neg m, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun r => r.elim (fun r => .inr ⟨r, r ▸ m, r ▸ k⟩) .inl, fun r => r.elim .inr fun r => .inl r.1⟩⟩ <;>
      simp only [step_snd, State.facts_make, State.shut_make, State.made_make, State.asked_make, if_neg m]
    exacts [c.facts, List.forall_mem_cons.2 ⟨k, c.unknown⟩, List.forall_mem_cons.2 ⟨g.shape, c.shape⟩, le, c.tame, toks _ (fun _ x => x) fun x => (k x).elim]
theorem run_enter (c : Core G β e s) (g : ∀ h ∈ l, h ∈ s.made ∨ Good β e h) (o : Ordered s.made l) (le : Sparse (l ++ s.made)) :
    Run G (enter l) s fun _ s' => Core G β e s' ∧ Entered s s' l := by
  induction l generalizing s with
  | nil => exact run_pure fun _ _ => ⟨c, .refl s, rfl, by simp, by simp⟩
  | cons h l ih =>
    refine run_bind (run_one c (g h (List.mem_cons_self ..)) o.1 (le.mono (by simp +contextual))) fun _ s' _ _ ⟨c', k⟩ =>
      (ih c' (fun x m => (g x (List.mem_cons_of_mem _ m)).imp_left (k.later.made x)) (o.2.mono fun d m => (k.made d).2 (by simpa [or_comm] using m))
        (le.mono fun d m => ?_)).mono fun _ s'' _ _ ⟨c'', k'⟩ => ⟨c'', k.later.trans k'.later, k'.asked.trans k.asked, fun x => ?_, fun x => ?_⟩
    · simp only [List.mem_append, k.made, List.mem_cons, List.not_mem_nil, or_false] at m ⊢; tauto
    · simp only [k'.made, k.made, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
    · simp only [k'.shut, k.shut, k.made, List.mem_cons, List.not_mem_nil, or_false]; tauto
variable (s s' l) in
/-- The handles of l were named and unlocked. -/
structure Unlocked : Prop where
  (later : s.Later s') (asked : s'.asked = s.asked)
  made : ∀ h, h ∈ s'.made ↔ h ∈ s.made ∨ h ∈ l
  shut : ∀ h, h ∈ s'.shut ↔ h ∈ s.shut ∧ h ∉ l
/-- The handles are priced on the books β and e, and after the unlock the facts lie in β' and e'. -/
theorem run_opens (c : Core G β e s) (g : ∀ h ∈ l, h ∈ s.made ∨ Good β e h) (o : Ordered s.made l) (le : Sparse (l ++ s.made))
    (mo : ∀ h, Open β e h → Open β' e' h) (ms : ∀ b, Seen β b → Seen β' b) (op : ∀ h ∈ l, Open β' e' h ∧ ∀ d ∈ h.needs, Open β' e' d) :
    Run G (opens l) s fun _ s' => Core G β' e' s' ∧ Unlocked s s' l := by
  refine run_bind (run_enter c g o le) fun _ s' _ _ ⟨c', k⟩ => run_put (fun _ _ => ⟨trivial, c'.lean⟩) fun _ _ => ?_
  have c'' := c'.mono mo ms
  refine ⟨⟨fun φ m => ?_, fun h m => c'.unknown h (List.mem_filter.1 m).1, c'.shape, c'.lean, c'.tame, fun pid a K i =>
    ⟨(c'.toks pid a K i).1, fun m => List.mem_append_right _ ((c'.toks pid a K i).2 m)⟩⟩, k.later.trans (s'.later_next ..), k.asked, k.made, fun h => ?_⟩
  · simp only [step_snd, State.facts_unlock, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at m
    rcases m with (⟨h, x, rfl⟩ | ⟨h, x, rfl⟩) | m
    exacts [.inl (List.forall_mem_singleton.2 (op h x.2).1), .inl (op h x.2).2, c''.facts φ m]
  · simp only [step_snd, State.shut_unlock, List.mem_filter, k.shut, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    tauto
end Ogive.Three.Proof.Hide
