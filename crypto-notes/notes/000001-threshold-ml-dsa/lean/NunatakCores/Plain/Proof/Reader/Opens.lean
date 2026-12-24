import NunatakCores.Plain.Proof.Reader.Steps
/-! # The calls that settle an attempt, open an item and release the masks -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {ω : Widths} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {s : Seen p} {V : Vault p}

theorem Inv.plan (i : Inv ω Q g key B s V) {j a r} (hr : B.At a.1 r) (h : B.status j a.1 = .passed) (hi : a.2 < r.size) :
    (s.tries a).plan = r.plan a.1 a.2 := i.linked.plan a r (i.sound.entered_of_passed hr h hi) hr

/-- The last call of Top settles the attempt. -/
theorem Inv.settle (i : Inv ω Q g key B s V) {j a v r msg κ} (hr : B.At a.1 r) (old : B.phase j a = some (.ready, v))
    (hρ : B.rounds a = some κ) (all : ∀ l ∈ Γ.honest r.crew, update (B.tops a) j (some msg) l = some msg) :
    s.Allows ω Q (.settle a msg κ.known) ∧ ∀ o ∈ (truly ω g key (.settle a msg κ.known) s V).support,
      Inv ω Q g key { B.topped j a msg with truth := update B.truth a (o.1.1, 0, 0), signed := msg :: B.signed }
        (s.note (.settle a msg κ.known) o.1) o.2 := by
  have t := i.linked
  obtain ⟨b, c, d, -, f⟩ := i.sound.ready old hr
  have hj := i.sound.honest hr (l := j) (by simp [b])
  have fresh : (s.tries a).chal = none := by
    by_contra e
    obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨r', m, x, z, -⟩ := t.settled a c' e
    cases hr.unique x; simp [z j hj] at d
  have h : s.Allows ω Q (.settle a msg κ.known) := ⟨fresh,
    fun y hy => (t.bound j y a (f y ⟨c, i.plan hr b c ▸ hy⟩)).1, by rw [(i.pub.rounds a κ hρ).2.2.1]; nofun, (i.pub.rounds a κ hρ).1⟩
  refine ⟨h, fun o ho => ?_⟩
  obtain ⟨cp, dr⟩ := draw_stays i.wf i.exact.copies h ho
  have chal : o.1.2 = chalOf g key.pub.pk msg o.1.1 ∧ o.1.1 = (s.scene ω key.1.2 a κ.known).top (s.draw V a) := by
    rw [truly, direct_settle] at ho; rw [(PMF.mem_support_pure_iff _ _).1 ho]; simp only [and_self]
  let s' := s.note (.settle a msg κ.known) o.1
  have other {a'} (e : a' ≠ a) : s'.tries a' = s.tries a' := update_of_ne e ..
  have same : s'.tries a = { s.tries a with known := κ.known, chal := o.1.2 } := update_self ..
  have keep (a') : (s'.tries a').number = (s.tries a').number ∧ (s'.tries a').own = (s.tries a').own ∧
      (s'.tries a').plan = (s.tries a').plan := by
    by_cases e : a' = a
    · rw [e, same]; exact ⟨rfl, rfl, rfl⟩
    · rw [other e]; exact ⟨rfl, rfl, rfl⟩
  have takes {y} (x : s.Takes y) : s'.Takes y := x
  have ne {y a' c'} (e : s.hold y = .read a' c') : a' ≠ a := by rintro rfl; exact (i.wf.read y _ c' e).1 fresh
  have sc (a' ν) : s'.scene ω key.1.2 a' ν = s.scene ω key.1.2 a' ν := by simp only [Seen.scene, (keep a').2.1, (keep a').2.2]; rfl
  have pub : Scenes ω key B.arcs B.rounds (update B.truth a (o.1.1, 0, 0)) s' o.2 := by
    refine ⟨i.pub.arcs, fun a' κ' e => ?_, fun a' e => ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := i.pub.rounds a' κ' e
      refine ⟨a1, (keep a').1 ▸ a2, (keep a').2.2 ▸ a3, (keep a').2.1 ▸ a4, ?_⟩
      by_cases z : a' = a
      · subst z; cases hρ.symm.trans e; rw [same]; exact fun _ => rfl
      · rw [other z]; exact a5
    · by_cases z : a' = a
      · subst z; rw [update_self, sc, dr _ (i.pub.rounds _ κ hρ).2.1, same]; exact chal.2
      · rw [other z] at e ⊢; rw [update_of_ne z, sc, dr _ (i.wf.numbered e)]; exact i.pub.top a' e
  refine ⟨i.wf.note h _, pub, i.sound.topped old msg _ _,
    ⟨t.made, fun a' => (keep a').1 ▸ t.number a', fun a' => (keep a').2.1 ▸ t.own a', fun a' => (keep a').2.2 ▸ t.plan a', t.count,
      congrArg (msg :: ·) t.signed, fun l y e => takes (t.free l y e), fun l y a' e => (keep a').1 ▸ t.bound l y a' e,
      fun l n r' y x1 x2 x3 x4 x5 => ⟨(t.waiting l n r' y x1 x2 x3 x4 x5).1, fun o => takes ((t.waiting l n r' y x1 x2 x3 x4 x5).2 o)⟩,
      fun a' c' => ?_, fun a' r' m e x => ?_, t.complete⟩,
    ⟨fun a' => cp ▸ i.exact.copies a', fun a' l => ?_, fun a' l c' e => ?_, fun a' c' e => ?_⟩⟩
  · by_cases e : a' = a
    · subst e; rw [same]; rintro ⟨⟩
      exact ⟨r, msg, hr, fun l hl => by simpa [Book.topped] using all l hl, by simpa only [update_self] using chal.1⟩
    · rw [other e]; intro x
      obtain ⟨r', m, x1, x2, x3⟩ := t.settled a' c' x
      exact ⟨r', m, x1, fun l hl => by simpa [Book.topped, e] using x2 l hl, by simpa only [update_of_ne e] using x3⟩
  · by_cases z : a' = a
    · rw [z, same]; nofun
    · rw [other z]; exact t.settles a' r' m e fun l hl => by simpa [Book.topped, z] using x l hl
  · by_cases z : a' = a
    · subst z; simp only [update_self]; exact fun _ _ => rfl
    · rw [other z]; simp only [update_of_ne z]; exact i.exact.unread a' l
  · have z := ne e
    rw [other z] at e ⊢; simp only [update_of_ne z]
    rw [dr a' (i.wf.numbered (i.wf.read _ a' c' e).1), sc]; exact i.exact.low a' l c' e
  · have z := ne e
    rw [other z] at e; simp only [update_of_ne z]
    rw [dr a' (i.wf.numbered (i.wf.read _ a' c' e).1)]; exact i.exact.resp a' c' e

/-- The last call of step 7 on one view reads the item. -/
theorem Inv.reads (i : Inv ω Q g key B s V) {j a v st r} (hr : B.At a.1 r) (old : B.phase j a = some (.before st, v))
    (bound : B.kept j ((r.plan a.1 a.2).at st) = some (.bound a))
    (all : ∀ l ∈ Γ.honest r.crew, (B.calls j a st v ((r.plan a.1 a.2).at st)).opens a st l = some v) :
    ((s.tries a).plan = r.plan a.1 a.2 ∧ (s.tries a).chal ≠ none ∧ s.hold ((r.plan a.1 a.2).at st) = .held a) ∧
    ∀ T : View, T.1 = (B.truth a).1 → Book.Linked { B.calls j a st v ((r.plan a.1 a.2).at st) with truth := update B.truth a T }
      g key.pub.pk (s.mark (· = (r.plan a.1 a.2).at st) (.read a v.chal)) := by
  have t := i.linked
  let y := (r.plan a.1 a.2).at st
  have h := i.sound.calls hr old bound B.truth
  obtain ⟨b, r', c, d, -⟩ := i.sound.phase _ _ _ _ old
  cases hr.unique c
  have has : r.Has a.1 y := Request.Names.has ⟨d, Plan.names_at ..⟩
  have held := (t.bound j y a bound).1
  have settled : (s.tries a).chal ≠ none := t.settles a r v.msg hr fun l hl => (h.opens a st l v (all l hl)).1.1
  refine ⟨⟨i.plan hr b d, settled, held⟩, fun T hT => ?_⟩
  have same {z} (e : z ≠ y) : (s.mark (· = y) (.read a v.chal)).hold z = s.hold z := if_neg e
  have takes {z} (e : z ≠ y) (u : s.Takes z) : (s.mark (· = y) (.read a v.chal)).Takes z := by rw [Seen.Takes, same e]; exact u
  have dead {l} (e : (B.calls j a st v y).kept l y ≠ none) : (B.calls j a st v y).Dead l y := by
    obtain ⟨-, r', c, -, x⟩ := h.opens a st l v (all l (h.holder hr (l' := j) (show B.status j a.1 ≠ .idle by simp [b]) has (h.kept l y e)))
    cases hr.unique c; exact x
  have kept {l z k} (e : (B.calls j a st v y).kept l z = some k) (hk : k ≠ .spent ∧ k ≠ .dropped) : B.kept l z = some k ∧ z ≠ y := by
    refine ⟨by rw [Book.calls_kept] at e; split_ifs at e; exacts [absurd (Option.some.inj e).symm hk.1, e], ?_⟩
    rintro rfl
    have := (dead (l := l) (by simp [e])).2
    simp [e, hk] at this
  refine ⟨fun z => ?_, t.number, t.own, t.plan, t.count, t.signed, fun l z e => ?_, fun l z a' e => ?_,
    fun l n r' z x1 x2 x3 x4 x5 => ?_, fun a' c' e => ?_, t.settles, fun a' r' s' w e x => ?_⟩
  · by_cases e : z = y
    · subst e
      exact ⟨fun _ => by simp [Seen.mark, y], fun _ => (t.made _).2 (by rw [held]; nofun)⟩
    · rw [same e]; exact t.made z
  · obtain ⟨x, ne⟩ := kept e (by simp); exact takes ne (t.free l z x)
  · obtain ⟨x, ne⟩ := kept e (by simp); rw [same ne]; exact t.bound l z a' x
  · have ne : z ≠ y := by
      rintro rfl
      have hl : l ∈ Γ.honest r.crew := i.sound.crew x1 x2.ne_idle x3 hr (l' := j) (by simp [b]) has ▸ i.sound.honest x1 x2.ne_idle
      exact absurd (((h.pending l n r' y x1 x2 x3).2 a r st hr rfl).symm.trans (all l hl)) nofun
    obtain ⟨u, w⟩ := t.waiting l n r' z x1 x2 x3 x4 x5
    exact ⟨fun i x o => (same ne).trans (u i x o), fun o => takes ne (w o)⟩
  · obtain ⟨r', m, x1, x2, x3⟩ := t.settled a' c' e
    refine ⟨r', m, x1, x2, x3.trans ?_⟩
    by_cases z : a' = a
    · subst z; simp only [update_self, hT]
    · simp only [update_of_ne z]
  · by_cases z : a' = a ∧ s' = st
    · obtain ⟨rfl, rfl⟩ := z; cases hr.unique e
      obtain rfl : v = w := by simpa [Book.calls_opens] using x j (i.sound.honest hr (by simp [b]))
      exact if_pos rfl
    · have := t.complete a' r' s' w e fun l hl => by
        have : (B.calls j a st v y).opens a' s' l = _ := x l hl
        rwa [Book.calls_opens, if_neg fun u => z ⟨u.1, u.2.1⟩] at this
      rw [same (by intro u; simp [u, held] at this), this]

theorem opened_true {β : Type} [Fintype β] [Nonempty β] (h : ∀ a, V.copies a = none) (a c) (v : β) : s.opened V a c v = .pure v :=
  if_neg fun e => e.1 (h a)
theorem Inv.low (i : Inv ω Q g key B s V) {j a v r} {b : p.Slot} (hr : B.At a.1 r) (old : B.phase j a = some (.before b, v))
    (bound : B.kept j ((r.plan a.1 a.2).at b) = some (.bound a))
    (all : ∀ l ∈ Γ.honest r.crew, (B.calls j a b v ((r.plan a.1 a.2).at b)).opens a b l = some v) :
    s.Allows ω Q (.low a b v.chal) ∧ ∀ o ∈ (truly ω g key (.low a b v.chal) s V).support,
      Inv ω Q g key { B.calls j a b v ((r.plan a.1 a.2).at b) with
          truth := update B.truth a ((B.truth a).1, (B.truth a).2.1 + o.1, (B.truth a).2.2) } (s.note (.low a b v.chal) o.1) o.2 := by
  obtain ⟨⟨e1, e2, e3⟩, link⟩ := i.reads hr old bound all
  have y : (r.plan a.1 a.2).at b = .block ((s.tries a).plan.block b) := by rw [e1, Plan.at_slot]
  have h : s.Allows ω Q (.low a b v.chal) := ⟨e2, y ▸ e3⟩
  refine ⟨h, fun o ho => ?_⟩
  have pub := i.pub.step (T' := update B.truth a ((B.truth a).1, (B.truth a).2.1 + o.1, (B.truth a).2.2)) i.wf i.exact.copies h ho nofun
    i.pub.arcs fun a' => by by_cases x : a' = a <;> simp [x]
  rw [truly, direct_low, opened_true i.exact.copies, PMF.pure_map] at ho
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
  have hold (z) : (s.note (.low a b v.chal) 0).hold z = if z = .block ((s.tries a).plan.block b) then .read a v.chal else s.hold z := rfl
  refine ⟨i.wf.note h _, pub, i.sound.calls hr old bound _, ?_,
    i.exact.copies, fun a' l u w => ?_, fun a' l c w => ?_, fun a' c w => ?_⟩
  · have := link ((B.truth a).1, (B.truth a).2.1 + onSlot b ((s.scene ω key.1.2 a (s.tries a).known).low (s.draw V a) key.2 v.chal), (B.truth a).2.2) rfl
    rw [y] at this ⊢; exact this
  · replace w := (hold _).symm.trans w
    split_ifs at w with z
    by_cases x : a' = a
    · subst x
      have : p.slot l ≠ b := fun e => z (by rw [← e]; rfl)
      simp only [update_self, Pi.add_apply, onSlot, if_neg this, add_zero]; exact i.exact.unread _ l u w
    · simp only [update_of_ne x]; exact i.exact.unread a' l u w
  · replace w := (hold _).symm.trans w
    split_ifs at w with z
    · cases w
      have : p.slot l = b := congrArg Prod.snd (Item.block.inj z)
      simp only [update_self, Pi.add_apply, onSlot, if_pos this]
      rw [i.exact.unread a l e2 (this ▸ h.2), zero_add]; rfl
    · by_cases x : a' = a
      · subst x
        have : p.slot l ≠ b := fun e => z (by rw [← e]; rfl)
        simp only [update_self, Pi.add_apply, onSlot, if_neg this, add_zero]; exact i.exact.low _ l c w
      · simp only [update_of_ne x]; exact i.exact.low a' l c w
  · replace w := (hold _).symm.trans w
    rw [if_neg nofun] at w
    by_cases x : a' = a
    · subst x; simp only [update_self]; exact i.exact.resp _ c w
    · simp only [update_of_ne x]; exact i.exact.resp a' c w
theorem Inv.resp (i : Inv ω Q g key B s V) {j a v r} (hr : B.At a.1 r) (old : B.phase j a = some (.before p.slots, v))
    (bound : B.kept j ((r.plan a.1 a.2).at p.slots) = some (.bound a))
    (all : ∀ l ∈ Γ.honest r.crew, (B.calls j a p.slots v ((r.plan a.1 a.2).at p.slots)).opens a p.slots l = some v) :
    s.Allows ω Q (.resp a v.chal) ∧ ∀ o ∈ (truly ω g key (.resp a v.chal) s V).support,
      Inv ω Q g key { B.calls j a p.slots v ((r.plan a.1 a.2).at p.slots) with
          truth := update B.truth a ((B.truth a).1, (B.truth a).2.1, o.1) } (s.note (.resp a v.chal) o.1) o.2 := by
  obtain ⟨⟨e1, e2, e3⟩, link⟩ := i.reads hr old bound all
  have y : (r.plan a.1 a.2).at p.slots = .nonce (s.tries a).plan.nonce := by rw [e1, Plan.at_last]
  have h : s.Allows ω Q (.resp a v.chal) := ⟨e2, y ▸ e3⟩
  refine ⟨h, fun o ho => ?_⟩
  have pub := i.pub.step (T' := update B.truth a ((B.truth a).1, (B.truth a).2.1, o.1)) i.wf i.exact.copies h ho nofun
    i.pub.arcs fun a' => by by_cases x : a' = a <;> simp [x]
  rw [truly, direct_resp, opened_true i.exact.copies, PMF.pure_map] at ho
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
  have hold (z) : (s.note (.resp a v.chal) 0).hold z = if z = .nonce (s.tries a).plan.nonce then .read a v.chal else s.hold z := rfl
  have low (a') : (update B.truth a ((B.truth a).1, (B.truth a).2.1, (s.draw V a).resp key.2 v.chal) a').2.1 = (B.truth a').2.1 := by
    by_cases x : a' = a
    · subst x; rw [update_self]
    · rw [update_of_ne x]
  have := link ((B.truth a).1, (B.truth a).2.1, (s.draw V a).resp key.2 v.chal) rfl
  refine ⟨i.wf.note h _, pub, i.sound.calls hr old bound _, by rw [y] at this ⊢; exact this,
    i.exact.copies, fun a' l u w => ?_, fun a' l c w => ?_, fun a' c w => ?_⟩ <;> simp only [Seen.note, Seen.mark] at w
  · rw [if_neg nofun] at w; exact (congrFun (low a') l).trans (i.exact.unread a' l u w)
  · rw [if_neg nofun] at w; exact (congrFun (low a') l).trans (i.exact.low a' l c w)
  · split_ifs at w with z
    · cases w; simp only [update_self]; rfl
    · have x : a' ≠ a := by rintro rfl; exact z rfl
      simp only [update_of_ne x]; exact i.exact.resp a' c w

/-- A release comes after true values that passed Test. -/
theorem Inv.release (ok : Γ.Ok) (i : Inv ω Q g key B s V) {a v r ψ κ} (hρ : B.rounds a = some κ) (hr : B.At a.1 r)
    (all : ∀ l ∈ Γ.honest r.crew, B.opens a p.slots l = some v) (tr : (v.top, v.low, ψ) = B.truth a)
    (test : κ.Test ω key.pub.2 v.chal (v.top, v.low, ψ)) : Safe ω Q key (.release a) s V := by
  have t := i.linked
  have heard (l hl) := (i.sound.opens a _ l v (all l hl)).1
  obtain ⟨-, r', c, d, -⟩ := i.sound.opens a _ _ v (all _ (ok.hidden _))
  cases hr.unique c
  have plan := i.plan hr (i.sound.opens_passed (a := a) (by rw [all _ (ok.hidden _)]; nofun)) d
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (t.settles a r v.msg hr fun l hl => (heard l hl).1)
  obtain ⟨r', m, x1, x2, x3⟩ := t.settled a c e
  cases hr.unique x1
  obtain rfl : m = v.msg := Option.some.inj ((x2 _ (ok.hidden _)).symm.trans (heard _ (ok.hidden _)).1)
  obtain rfl : c = v.chal := by rw [x3, (heard _ (ok.hidden _)).2.1, ← tr]
  have nonce : s.hold (.nonce (s.tries a).plan.nonce) = .read a v.chal := by
    rw [plan, ← Plan.at_last]; exact t.complete a r _ v hr all
  have block (b : p.Slot) : s.hold (.block ((s.tries a).plan.block b)) = .read a v.chal := by
    rw [plan, ← Plan.at_slot]; exact t.complete a r b (v.cut p b) hr fun l hl => (heard l hl).2.2.1 b b.2
  refine ⟨⟨_, e, ?_⟩, ?_⟩
  · rintro y (rfl | ⟨b, rfl⟩)
    exacts [nonce, block b]
  · rintro a' ⟨⟩
    obtain ⟨-, -, a3, a4, a5⟩ := i.pub.rounds a κ hρ
    have D : (s.scene ω key.1.2 a (s.tries a).known).D = κ.D := by simp only [Seen.scene, a3, a4, a5 (by simp [e]), Option.getD_some]
    have view : (s.scene ω key.1.2 a (s.tries a).known).view (s.draw V a) key.2 v.chal = (v.top, v.low, ψ) := by
      rw [tr]
      exact Prod.ext (i.pub.top a (by simp [e])).symm (Prod.ext (funext fun l => (i.exact.low a l _ (block _)).symm) (i.exact.resp a _ nonce).symm)
    simp only [released, e, Option.getD_some, view]
    exact if_pos (by simpa only [Scene.Test, D] using test)
end NunatakCores.Plain
