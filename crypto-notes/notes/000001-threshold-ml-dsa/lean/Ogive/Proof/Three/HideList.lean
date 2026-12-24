import Ogive.Proof.Three.HideListBase
import Ogive.Proof.Three.HideAnswersSpares
/-! # Three signers on the box of terms: List and the opening -/
noncomputable section
namespace Ogive.Three.Proof.Hide
namespace Lists
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s s' : St Γ} {a : Rho × Mat}

/-! ## One digest d₁ names one list -/
theorem held_eq (t : TidyBlocks β e) {i i' x x'} (h : Held β e i x) (h' : Held β e i' x') (j : x.j = x'.j) (c : x.ct = x'.ct) : x = x' := by
  obtain ⟨b, o, w, P, u, -, ho, hw, hP, -, hx⟩ := h; obtain ⟨b', o', w', P', u', -, ho', hw', hP', -, hx'⟩ := h'
  have c₁ : x.ct = o.ct := congrArg Attempt.ct hx; have c₂ : x'.ct = o'.ct := congrArg Attempt.ct hx'
  have j₁ : x.j = b + u := congrArg Attempt.j hx; have j₂ : x'.j = b' + u' := congrArg Attempt.j hx'
  obtain ⟨k, rfl⟩ := t.contents _ _ _ _ ho ho' (c₁.symm.trans (c.trans c₂))
  obtain ⟨k', rfl⟩ := Prod.mk.inj k
  rw [← k'] at hw' hP'
  obtain rfl : w = w' := (Prod.mk.inj (Option.some.inj (hw.symm.trans hw'))).2
  obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
  obtain rfl : u = u' := Fin.ext (by omega)
  rw [hx, hx', k']
theorem eq_of_map {α γ : Type} {f : α → γ} {l l' : List α} (m : l.map f = l'.map f) (k : ∀ x ∈ l, ∀ y ∈ l', f x = f y → x = y) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons x l ih =>
    cases l' with
    | nil => cases m
    | cons y l' =>
      simp only [List.map_cons, List.cons.injEq] at m
      rw [k x (by simp) y (by simp) m.1, ih m.2 fun x a y b => k x (by simp [a]) y (by simp [b])]
variable {i : Γ.Party} {r : Ask .three Γ} {places : List Attempt} {k : (Γ.Party → Pair) × Vec 6 Fq} {mu : Bytes} {d₁ : Hash}
theorem same_list (b : Base G s) (n : ¬ s.hit) (t : Tidy late β e) (o : MarksStep.Once β e) (p : Pre β e (.list i r places)) (w : WiredLists G β e s a)
    (key : β.key = some k) (nm : Named G s (.of a k.2) r places (mu, d₁)) : SameList β i d₁ ⟨r.pid, mu, places, r⟩ := by
  obtain ⟨P, -, -, -, one, -, keys, -, all⟩ := id p
  have same (i' l') (h : β.lists (i', d₁) = some l') : l' = ⟨r.pid, mu, places, r⟩ := by
    obtain ⟨x, y, u, v⟩ := w.lists _ _ _ h key
    obtain ⟨x', y', u', v'⟩ := nm
    have e₁ := Has.apart b n x x' rfl rfl
    simp only [Cell.ora.injEq, Sum.inr.injEq, Sum.inl.injEq, Point.list.injEq] at e₁
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := e₁
    have e₂ := Has.apart b n u u' rfl (congrArg (some ∘ Sum.inr) (v'.trans (h₅.symm.trans v.symm)))
    simp only [Cell.ora.injEq, Sum.inl.injEq, List.append_cancel_left_eq] at e₂
    obtain ⟨_, -, -, g₁, -, -, -, -, g₂, -, g₃⟩ := t.lists.lists _ _ _ h
    have pl : l'.places = places := eq_of_map h₆ fun x m y m' c =>
      held_eq t.blocks (g₃ x m).1 (t.blocks.mark _ _ _ (all y m').1).2 (Prod.mk.inj c).1 (Prod.mk.inj c).2
    obtain ⟨pid, mu', pls, ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩⟩ := l'
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := r
    simp_all
  refine ⟨?_, same⟩
  cases h : β.lists (i, d₁) with
  | none => rfl
  | some l =>
    obtain rfl := same _ _ h
    have len : 0 < r.places.length := by rw [← keys, List.length_map]; exact one
    exact absurd (o.marked i _ d₁ _ 0 (MarksStep.marked_of_pre p _ (List.getElem_mem len)) h (List.getElem?_eq_getElem len)).2.2 (Nat.not_lt_zero _)

/-! ## The books after a List -/
theorem blocks_unlocked {l : List (Hd Γ)} (w : WiredBlocks G β e s) (k : Unlocked s s' l) (n : ∀ pid a K i, Hd.cmt pid a K i ∉ l) : WiredBlocks G β e s' where
  sent i pid a K x m := ⟨k.later.made _ (w.sent i pid a K x m).1, (w.sent i pid a K x m).2⟩
  opens i pid a o P m m' := ⟨(w.opens i pid a o P m m').1.later k.later, fun l => k.later.noted _ ((w.opens i pid a o P m m').2 l)⟩
  unlocked pid a K i m x := w.unlocked pid a K i (((k.made _).1 m).resolve_right (n _ _ _ _)) fun y => x ((k.shut _).2 ⟨y, n _ _ _ _⟩)
  reads y m := (w.reads y m).later k.later
  read pid a K i sd m := w.read pid a K i sd (k.asked ▸ m)
  plan pid a K x P cm sum m m' m'' := by
    obtain ⟨pad, p, q⟩ := w.plan pid a K x P cm sum m m' m''
    exact ⟨pad, p, fun l => ⟨(q l).1, fun c sd y h => (q l).2 c sd y ⟨k.asked ▸ h.1, h.2⟩⟩⟩
theorem lists_noted (t : TidyLists late β e) (w : WiredLists G β e s a) (key : β.key = some k) (nm : Named G s (.of a k.2) r places (mu, d₁))
    (new : β.lists (i, d₁) = none) : WiredLists G (noteList β i d₁ ⟨r.pid, mu, places, r⟩) e s a := by
  obtain ⟨-, -, -, -, z₁, z₂, -⟩ := t.empty _ new
  refine ⟨fun y l k' m m' => ?_, fun y l k' u z m m' m'' => ?_, w.pbs, w.gave, w.lbs, fun j d c y l P m₁ m₂ m₃ m₄ => ?_⟩
  · rcases update_some m with ⟨rfl, rfl⟩ | ⟨-, m⟩
    · obtain rfl : k = k' := Option.some.inj (key.symm.trans m'); exact nm
    · exact w.lists y l k' m m'
  · rcases update_some m with ⟨rfl, rfl⟩ | ⟨-, m⟩
    · rw [z₁] at m''; cases m''
    · have := w.digs y l k' u z m m' m''
      cases u <;> exact this
  · obtain ⟨m, m'⟩ := at_iff.1 m₃
    rcases update_some m with ⟨x, rfl⟩ | ⟨-, m⟩
    · rw [x, z₂] at m₁; cases m₁
    · exact w.masked j d c y l P m₁ m₂ (at_iff.2 ⟨m, m'⟩) m₄
/-- The own halves, after the list is noted. -/
theorem run_mine {β' : Books Γ} {e' : Extra Γ} {P : Pool Γ} (n : Inv G β' e' s a) (bl : Blocks β' e') (f : ¬ e'.odd) (hp : P.S P.p = i) (h : (β'.lists (i, d₁)).isSome) :
    Run G (((·, β', e') <$> run (own P.p fun g => halfOf r.pid P.S d₁ g P.p) : C Γ (Both Γ (Fin 3 → Key))).via tr) s
      fun y s' => ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a) := by
  rw [Common.via_map]
  exact run_map ((run_run (A := a.2) n.guard bl (only_own fun g _ => may_half (.inr (hp ▸ h)))).mono fun _ _ _ _ k => ⟨f, fun _ => n.mild k.2.1 k.2.2⟩)
theorem good_shf {pid : Hash} {S : Seats Γ} {p : Fin 3} (st : Seated .three S) (hp : S p ≠ Γ.u) (new : β.lists (S p, d₁) = none) (j : ℕ) :
    Good β e (.shf pid S d₁ j) := by
  refine ⟨trivial, False.elim, fun _ _ F f z => ?_⟩
  obtain ⟨g, hg, pg⟩ := own_hidden st hp
  by_cases x : ∃ c, z = atH (.shift c d₁ j)
  · obtain ⟨c, rfl⟩ := x
    exact price_coin (pid := pid) f st hg pg new (c g) fun v m => congrFun (by simpa [Hd.point] using m) g
  · exact price_le_of_zero fun v _ m => x ⟨_, m.symm⟩
/-- **The opening.** It is priced on the books before the List. -/
theorem run_opening {β' : Books Γ} {e' : Extra Γ} {pid : Hash} {S : Seats Γ} {p : Fin 3} (n : Inv G β e s a) (st : Seated .three S) (hp : S p ≠ Γ.u)
    (new : β.lists (S p, d₁) = none) (dark : β.live d₁ = none) (m : More β e β' e') (h₁ : e'.plan = e.plan) (h₂ : e'.lbs = e.lbs) (op : β'.Opens S d₁)
    (fl : Filed β' e' (.shf pid S d₁ 0)) (L : ℕ) : Run G (tr (.opening pid S d₁ L)) s fun _ s' =>
      Guard G β' e' s' ∧ (∀ h ∈ s'.made, Filed β' e' h) ∧ WiredBlocks G β e s' ∧ s.Later s' := by
  simp only [tr]
  refine run_bind (run_halves n.guard pid S d₁) fun _ s₁ _ _ ⟨g₁, m₁, x₁⟩ => ?_
  have n₁ := n.mild g₁ m₁
  have mem {h : Hd Γ} (x : h ∈ (List.range L).map (Hd.shf pid S d₁)) : ∃ j, h = .shf pid S d₁ j := by obtain ⟨j, -, rfl⟩ := List.mem_map.1 x; exact ⟨j, rfl⟩
  refine (run_opens g₁.core (fun h x => ?_) (ordered_of fun h x => ?_) ?_ m.open m.seen fun h x => ?_).mono fun _ s₂ _ _ ⟨c₂, u⟩ =>
    ⟨c₂.guard fun h x => hid_congr h₁ h₂ (g₁.shut h ((u.shut h).1 x).1).2, fun h x => ((u.made h).1 x).elim (fun x => m.filed (n₁.filed h x)) fun x => ?_,
      blocks_unlocked n₁.blocks u fun _ _ _ _ x => ?_, m₁.later.trans u.later⟩
  · obtain ⟨j, rfl⟩ := mem x; exact .inr (good_shf st hp new j)
  · obtain ⟨j, rfl⟩ := mem x; exact fun d y => (x₁.made d).2 (.inr (List.mem_append_right _ y))
  · have old {j h'} (y : h' ∈ s₁.made) (z : Face.shf d₁ j ∈ h'.face) : False := by
      have := n₁.filed h' y
      cases h' <;> cases z
      have := this.1; rw [dark] at this; cases this
    intro h x h' y f u v
    rcases List.mem_append.1 x with x | x <;> rcases List.mem_append.1 y with y | y
    · obtain ⟨j, rfl⟩ := mem x; obtain ⟨j', rfl⟩ := mem y
      cases u; cases v; rfl
    · obtain ⟨j, rfl⟩ := mem x; cases u; exact (old y v).elim
    · obtain ⟨j, rfl⟩ := mem y; cases v; exact (old x u).elim
    · exact g₁.lean h x h' y f u v
  · obtain ⟨j, rfl⟩ := mem x
    refine ⟨trivial, fun d y => ?_⟩
    simp only [Hd.needs, Hd.halves, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at y
    obtain ⟨g, -, rfl | rfl⟩ := y
    exacts [open_half (.inl rfl) (op _), open_half (.inr rfl) (op _)]
  · obtain ⟨j, rfl⟩ := mem x; exact fl
  · obtain ⟨j, x⟩ := mem x; cases x

theorem keeps_list (x₀) (f : e.Fine) (t : Tidy late β e) (p : Pre β e (.list i r places)) (o : MarksStep.Once β e) (n : Inv G β e s a) :
    Run G ((step late a x₀ (.list i r places) β e).via tr) s fun y s' => ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a) := by
  simp only [step]
  split
  swap
  · exact run_pure fun _ _ => ⟨f.1, fun _ => n⟩
  rename_i k P key seat
  obtain ⟨P₀, pool, sits, rS, -⟩ := id p
  have eS := (seat_eq seat pool).1
  have hp : P.S P.p = i := seat_place seat (eS ▸ sits.2)
  have st : Seated .three P.S := eS ▸ (t.blocks.pools _ _ pool).1
  have bl := blocks_of t.blocks
  simp only [Proof.list, flags, Bool.false_eq_true, if_false, Common.via_bind]
  refine run_bind (run_naming n.guard bl _ r places) ?_
  rintro ⟨mu, d₁⟩ s₁ b₁ h₁ ⟨g₁, m₁, nm⟩
  have n₁ := n.mild g₁ m₁
  have same := same_list b₁ h₁ t o p n₁.lists key nm
  have dark := live_none t.lists same sits.1 (rS ▸ sits.2)
  have listed : ((noteList β i d₁ ⟨r.pid, mu, places, r⟩).lists (i, d₁)) = some ⟨r.pid, mu, places, r⟩ := update_self ..
  dsimp only
  rw [if_pos same, Common.via_ite]
  refine run_ite (fun op => ?_) fun _ => ?_
  · simp only [pure_bind, Common.via_bind]
    let β' : Books Γ := { noteList β i d₁ ⟨r.pid, mu, places, r⟩ with live := update β.live d₁ (some []) }
    have lv : Ext β.live β'.live := by simp only [β']; exact Ext.update dark _
    have m : More β e β' (e.unmark i r.places) := ⟨.rfl, .rfl, .update same.1 _, .rfl, fun _ => lv.isSome, .rfl, .rfl⟩
    have run := run_opening (pid := r.pid) n₁ st (hp ▸ sits.1) (hp ▸ same.1) dark m rfl rfl (by simpa only [Books.Opens, β', noteList] using op)
      ⟨by simp only [β', update_self, Option.isSome_some], i, _, listed, rfl, rS.trans eS.symm⟩ places.length
    refine run_bind ((via_sec (.opening r.pid P.S d₁ places.length)).symm ▸ run :) fun _ s₂ _ _ ⟨g₂, fl, w, la⟩ => ?_
    exact run_mine (β' := β') ⟨g₂.more .of_eq, fun h x => More.filed .of_eq (fl h x), w.congr,
      (lists_noted t.lists (n₁.lists.later la) key ⟨nm.1.later la, nm.2.imp fun _ x => ⟨x.1.later la, x.2⟩⟩ same.1).congr⟩ bl.congr f.1 hp (listed ▸ rfl)
  · simp only [pure_bind]
    have m : More β e (noteList β i d₁ ⟨r.pid, mu, places, r⟩) (e.unmark i r.places) := ⟨.rfl, .rfl, .update same.1 _, .rfl, fun _ => id, .rfl, .rfl⟩
    exact run_mine (β' := noteList β i d₁ ⟨r.pid, mu, places, r⟩) (e' := e.unmark i r.places) ⟨g₁.more m, fun h x => m.filed (n₁.filed h x), n₁.blocks.congr,
      (lists_noted t.lists n₁.lists key nm same.1).congr⟩ bl.congr f.1 hp (listed ▸ rfl)
end Lists
theorem keeps_listing : Keeps listing := fun Γ G a x₀ x β e s c f t p o n => by
  cases x <;> first | exact c.elim | skip
  exacts [Lists.keeps_name x₀ _ _ f t n, Lists.keeps_list x₀ f t p o n, Lists.keeps_coin x₀ _ _ _ f t n, Lists.keeps_shows x₀ _ _ _ f t p n]
end Ogive.Three.Proof.Hide
