import NunatakCores.Proof.Reader.Items
/-! # The steps after the message, on the book alone -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {pk : PK} {B : Book p Γ} {s : Seen p} {V : Vault p}

/-- An open attempt moves to another phase. -/
theorem Inv.moves (i : Inv Q g key B s V) {j a x₀ ph v} (old : B.phase j a = some x₀)
    (new : ∀ r, B.Stands g key.pub.pk j a r x₀.2 x₀.1 → B.Stands g key.pub.pk j a r v ph) :
    Inv Q g key (B.setPhase j a (some (ph, v))) s V := by
  refine ⟨i.wf, i.pub, { i.sound with phase := fun l a' x w e => ?_ }, { i.linked with }, ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  rw [Book.setPhase_phase] at e
  split_ifs at e with z
  · obtain ⟨rfl, rfl⟩ := z; cases e
    obtain ⟨b, r, c, d, f⟩ := i.sound.phase _ _ x₀.1 x₀.2 old
    exact ⟨b, r, c, d, by have := new r f; cases ph <;> exact this⟩
  · obtain ⟨b, r, c, d, f⟩ := i.sound.phase l a' x w e
    exact ⟨b, r, c, d, by cases x <;> exact f⟩
theorem Inv.hear (i : Inv Q g key B s V) {j a v} (old : B.phase j a = some (.topped, v)) (w : High) {c : Chal}
    (hc : c = chalOf g key.pub.pk v.msg w) : Inv Q g key (B.setPhase j a (some (.before 0, { v with top := w, chal := c }))) s V :=
  i.moves old fun _ f => ⟨⟨f.1, hc, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun l _ => congrFun f.2.1 l⟩, fun s _ => f.2.2 s⟩
theorem Inv.tell (i : Inv Q g key B s V) {j a v st} (old : B.phase j a = some (.after st, v)) {ψ' : Vec 6 Fq}
    (h : ∀ l, p.slot l = st → p.Inside l (ψ' l)) :
    Inv Q g key (B.setPhase j a (some (.before (st + 1), { v with low := fun l => if p.slot l = st then ψ' l else v.low l }))) s V := by
  refine i.moves old fun _ f => ?_
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, -⟩ := i.sound.opens a st j v f.1
  refine ⟨⟨a1, a2, fun s' hs => ?_, fun l hl => ?_, fun l hl => ?_⟩, fun s' hs => f.2 s' hs⟩
  · rcases (Nat.lt_succ_iff.1 hs).eq_or_lt with rfl | hs
    · refine f.1.trans (congrArg some ?_)
      obtain ⟨m, w, c, lo⟩ := v
      simp only [Told.cut, Told.mk.injEq, true_and]
      funext l; split_ifs with x y
      exacts [absurd y x.ne, rfl, a5 l (not_lt.1 x)]
    · refine (a3 s' hs).trans (congrArg some ?_)
      simp only [Told.cut, Told.mk.injEq, true_and]
      funext l; split_ifs with x y
      exacts [absurd y (x.trans hs).ne, rfl, rfl]
  · dsimp only; split_ifs with x
    exacts [h l x, a4 l (by omega)]
  · dsimp only; rw [if_neg (by omega)]; exact a5 l (by omega)

/-- The book after a call of Top. -/
def Book.topped (B : Book p Γ) (j : Γ.Party) (a : Name) (msg : Bytes) : Book p Γ :=
  { B.setPhase j a (some (.topped, { msg })) with tops := update B.tops a (update (B.tops a) j (some msg)) }
theorem Book.topped_tops (j a msg a' l) : (B.topped j a msg).tops a' l = if a' = a ∧ l = j then some msg else B.tops a' l := by
  by_cases e : a' = a <;> simp [Book.topped, e, update_apply]
theorem Book.Sound.ready (h : B.Sound g pk) {j a v} (old : B.phase j a = some (.ready, v)) {r} (hr : B.At a.1 r) :
    B.status j a.1 = .passed ∧ a.2 < r.size ∧ B.tops a j = none ∧ (∀ s, B.opens a s j = none) ∧
      ∀ y, r.Names a.1 a.2 y → B.kept j y = some (.bound a) := by
  obtain ⟨b, r', c, d, f⟩ := h.phase _ _ _ _ old
  cases hr.unique c; exact ⟨b, d, f⟩
theorem Book.Sound.topped (h : B.Sound g pk) {j a v} (old : B.phase j a = some (.ready, v)) (msg : Bytes) (T S) :
    Book.Sound { B.topped j a msg with truth := T, signed := S } g pk := by
  obtain ⟨b, r, c, d, f⟩ := h.phase _ _ _ _ old
  have tops (a' l) := B.topped_tops j a msg a' l
  refine { h with phase := fun l a' x w e => ?_, tops := fun a' l e => ?_, opens := fun a' st l w e => ?_ }
  · replace e : (B.setPhase j a (some (.topped, { msg }))).phase l a' = _ := e
    rw [Book.setPhase_phase] at e
    split_ifs at e with z
    · obtain ⟨rfl, rfl⟩ := z; cases e
      exact ⟨b, r, c, d, (tops _ _).trans (if_pos ⟨rfl, rfl⟩), rfl, f.2.1⟩
    · obtain ⟨b, r, c, d, f⟩ := h.phase l a' x w e
      have : (B.topped j a msg).tops a' l = B.tops a' l := (tops _ _).trans (if_neg fun u => z u.symm)
      refine ⟨b, r, c, d, ?_⟩
      cases x
      exacts [⟨this.trans f.1, f.2⟩, ⟨this.trans f.1, f.2⟩, ⟨⟨this.trans f.1.1, f.1.2⟩, f.2⟩, f]
  · replace e : (B.topped j a msg).tops a' l ≠ none := e
    rw [tops] at e; split_ifs at e with z
    exacts [by obtain ⟨rfl, rfl⟩ := z; exact b, h.tops a' l e]
  · obtain ⟨x, z⟩ := h.opens a' st l w e
    refine ⟨⟨((tops _ _).trans (if_neg ?_)).trans x.1, x.2⟩, z⟩
    rintro ⟨rfl, rfl⟩; exact absurd ((f.2.1 st).symm.trans e) nofun
/-- A call of Top that settles nothing. -/
theorem Inv.top (i : Inv Q g key B s V) {j a v r msg} (hr : B.At a.1 r) (old : B.phase j a = some (.ready, v))
    (no : ¬ ∀ l ∈ Γ.honest r.crew, update (B.tops a) j (some msg) l = some msg) : Inv Q g key (B.topped j a msg) s V := by
  obtain ⟨b, -, c, -⟩ := i.sound.ready old hr
  have hj := i.sound.honest hr (l := j) (by simp [b])
  refine ⟨i.wf, i.pub, i.sound.topped old msg _ _, { i.linked with settled := fun a' c' e => ?_, settles := fun a' r' m e x => ?_ },
    ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  · obtain ⟨r', m, x, z, u⟩ := i.linked.settled a' c' e
    refine ⟨r', m, x, fun l hl => ((B.topped_tops ..).trans (if_neg ?_)).trans (z l hl), u⟩
    rintro ⟨rfl, rfl⟩; simp [z l hl] at c
  · by_cases z : a' = a
    · subst z; cases hr.unique e
      have : msg = m := by simpa [Book.topped_tops] using x j hj
      exact absurd (fun l hl => by simpa [Book.topped, this] using x l hl) no
    · exact i.linked.settles a' r' m e fun l hl => by simpa [Book.topped_tops, z] using x l hl

theorem Book.calls_opens (j a st v y a' s' l) :
    (B.calls j a st v y).opens a' s' l = if a' = a ∧ s' = st ∧ l = j then some v else B.opens a' s' l := by
  by_cases e : a' = a <;> by_cases e' : s' = st <;> simp [Book.calls, e, e', update_apply]
theorem Book.calls_kept (j a st v y l z) : (B.calls j a st v y).kept l z = if l = j ∧ z = y then some .spent else B.kept l z :=
  B.mark_kept ..
/-- A signer marks an item spent and calls step 7. -/
theorem Book.Sound.calls (h : B.Sound g pk) {j a v st r} (hr : B.At a.1 r) (old : B.phase j a = some (.before st, v))
    (bound : B.kept j ((r.plan a.1 a.2).at st) = some (.bound a)) (T) :
    Book.Sound { B.calls j a st v ((r.plan a.1 a.2).at st) with truth := T } g pk := by
  obtain ⟨b, r', c, d, f⟩ := h.phase _ _ _ _ old
  cases hr.unique c
  let y := (r.plan a.1 a.2).at st
  have opens := B.calls_opens j a st v y
  have kept := B.calls_kept j a st v y
  have same {l z} (e : B.kept l z ≠ some (.bound a)) : (B.calls j a st v y).kept l z = B.kept l z := by
    rw [kept, if_neg]; rintro ⟨rfl, rfl⟩; exact e bound
  have heard {l a' s' w} (x : B.Heard g pk l a' s' w) (z : a' = a → l = j → s' ≤ st) : (B.calls j a st v y).Heard g pk l a' s' w :=
    ⟨x.1, x.2.1, fun s'' u => ((opens ..).trans (if_neg fun o => by have := z o.1 o.2.2; omega)).trans (x.2.2.1 s'' u), x.2.2.2⟩
  refine { h with
    kept := fun l z e => ?_, locked := fun l z n e => ?_, pending := fun l n r' z x u w => ?_, phase := fun l a' x w e => ?_
    opens := fun a' s' l w e => ?_, locks := fun l z n r' e => ?_ }
  · replace e : (B.calls j a st v y).kept l z ≠ none := e
    rw [kept] at e; split_ifs at e with x
    exacts [by obtain ⟨rfl, rfl⟩ := x; exact h.kept _ y (by simp [y, bound]), h.kept l z e]
  · replace e : (B.calls j a st v y).kept l z = _ := e
    rw [kept] at e; split_ifs at e
    exacts [by simp at e, h.locked l z n e]
  · obtain ⟨x1, x2⟩ := h.pending l n r' z x u w
    have ne : B.kept l z ≠ some (.bound a) := by rcases x1 with x | x | x <;> simp [x]
    refine ⟨by show (B.calls j a st v y).kept l z = _ ∨ _; rw [same ne]; exact x1, fun a' r'' s' e e' => ?_⟩
    refine ((opens ..).trans (if_neg ?_)).trans (x2 a' r'' s' e e')
    rintro ⟨rfl, rfl, rfl⟩
    cases hr.unique e; exact ne (e' ▸ bound)
  · replace e : ((B.mark j (· = y) .spent).setPhase j a (some (.after st, v))).phase l a' = _ := e
    rw [Book.setPhase_phase] at e
    split_ifs at e with z
    · obtain ⟨rfl, rfl⟩ := z; cases e
      exact ⟨b, r, hr, d, (opens ..).trans (if_pos ⟨rfl, rfl, rfl⟩),
        fun s' u => ((opens ..).trans (if_neg fun o => by omega)).trans (f.2 s' u.le)⟩
    · obtain ⟨b', r', c', d', f'⟩ := h.phase l a' x w e
      have o (s') : (B.calls j a st v y).opens a' s' l = B.opens a' s' l := (opens ..).trans (if_neg fun u => z ⟨u.2.2, u.1⟩)
      refine ⟨b', r', c', d', ?_⟩
      cases x with
      | ready =>
        refine ⟨f'.1, fun s' => (o s').trans (f'.2.1 s'), fun z' hz => ?_⟩
        refine ((kept ..).trans (if_neg ?_)).trans (f'.2.2 z' hz)
        rintro ⟨rfl, rfl⟩
        exact z ⟨rfl, by simpa [y, bound] using (f'.2.2 _ hz).symm⟩
      | topped => exact ⟨f'.1, f'.2.1, fun s' => (o s').trans (f'.2.2 s')⟩
      | before => exact ⟨heard f'.1 fun x u => absurd ⟨u, x⟩ z, fun s' u => (o s').trans (f'.2 s' u)⟩
      | after => exact ⟨(o _).trans f'.1, fun s' u => (o s').trans (f'.2 s' u)⟩
  · replace e : (B.calls j a st v y).opens a' s' l = _ := e
    rw [opens] at e; split_ifs at e with z
    · obtain ⟨rfl, rfl, rfl⟩ := z; cases e
      exact ⟨heard f.1 fun _ _ => le_rfl, r, hr, d, h.kept _ y (by simp [y, bound]), .inr (.inl ((kept ..).trans (if_pos ⟨rfl, rfl⟩)))⟩
    · obtain ⟨x, r', c', d', f1, f2⟩ := h.opens a' s' l w e
      refine ⟨heard x fun u o => by_contra fun n => ?_, r', c', d', f1, ?_⟩
      · subst u o; exact absurd ((f.2 s' (by omega)).symm.trans e) nofun
      · show (B.calls j a st v y).kept l _ = _ ∨ _
        rw [same (by rcases f2 with x | x | x <;> simp [x])]; exact f2
  · replace e : (B.calls j a st v y).kept l z = _ := e
    rw [kept] at e; split_ifs at e
    exacts [by simp at e, h.locks l z n r' e]
/-- A call of step 7 that opens nothing. -/
theorem Inv.calls (i : Inv Q g key B s V) {j a v st r} (hr : B.At a.1 r) (old : B.phase j a = some (.before st, v))
    (bound : B.kept j ((r.plan a.1 a.2).at st) = some (.bound a))
    (no : ¬ ∀ l ∈ Γ.honest r.crew, (B.calls j a st v ((r.plan a.1 a.2).at st)).opens a st l = some v) :
    Inv Q g key (B.calls j a st v ((r.plan a.1 a.2).at st)) s V := by
  have hj := i.sound.honest hr (l := j) (by simp [(i.sound.phase _ _ _ _ old).1])
  refine ⟨i.wf, i.pub, i.sound.calls hr old bound _, { i.linked with
    free := fun l y e => ?_, bound := fun l y a' e => ?_, complete := fun a' r' s' w e x => ?_ },
    ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  · rw [Book.calls_kept] at e; split_ifs at e
    exacts [by simp at e, i.linked.free l y e]
  · rw [Book.calls_kept] at e; split_ifs at e
    exacts [by simp at e, i.linked.bound l y a' e]
  · by_cases z : a' = a ∧ s' = st
    · obtain ⟨rfl, rfl⟩ := z; cases hr.unique e
      obtain rfl : v = w := by simpa [Book.calls_opens] using x j hj
      exact absurd x no
    · exact i.linked.complete a' r' s' w e fun l hl => by
        have := x l hl; rwa [Book.calls_opens, if_neg fun u => z ⟨u.1, u.2.1⟩] at this
end NunatakCores
