import HelpersCores.Proof.Goes
/-! # Further steps on the book of `NunatakCores/Plain` -/
noncomputable section
namespace HelpersCores
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Block Name Hold View onSlot)
open NunatakCores.Plain (Widths Ask Seen Safe Inv truly released draw_stays direct_low direct_resp opened_true)
variable {p : Profile} {Γ : Parties} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : NunatakCores.Plain.Book p Γ} {s : Seen p} {V : Vault p}

/-- A release that is safe stays safe. -/
theorem safe_note (i : Inv ω Q g key B s V) {a} (h : Safe ω Q key (.release a) s V) {x : Ask p} (hx : s.Allows ω Q x) {r}
    (hr : r ∈ (truly ω g key x s V).support) : Safe ω Q key (.release a) (s.note x r.1) r.2 := by
  obtain ⟨⟨c, e, all⟩, rel⟩ := h
  have set : (s.tries a).chal ≠ none := by simp [e]
  obtain ⟨t, sc⟩ := NunatakCores.Plain.Late.scene_note i.wf hx r.1 set key.1.2
  refine ⟨⟨c, t ▸ e, fun y hy => s.read_stays hx r.1 (all y (t ▸ hy))⟩, ?_⟩
  rintro _ ⟨⟩
  have := rel a rfl
  simp only [released, t, sc, (draw_stays i.wf i.exact.copies hx hr).2 a (i.wf.numbered set)] at this ⊢
  exact this
theorem safe_mark {a} (h : Safe ω Q key (.release a) s V) {P : Item p → Prop} (hP : ∀ y, P y → s.Takes y) (k) :
    Safe ω Q key (.release a) (s.mark P k) V := by
  obtain ⟨⟨c, e, all⟩, rel⟩ := h
  refine ⟨⟨c, e, fun y hy => (if_neg fun z => ?_).trans (all y hy)⟩, rel⟩
  rcases (hP y z).cases with u | ⟨_, u⟩ <;> simp [all y hy] at u

/-- A signer marks items spent that are bound to an attempt after its reply. -/
theorem inv_spend (i : Inv ω Q g key B s V) (quiet : B.opens = fun _ _ _ => none) {j a st v} (old : B.phase j a = some (.before st, v))
    (P : Item p → Prop) : Inv ω Q g key (B.mark j (fun y => P y ∧ B.kept j y = some (.bound a)) .spent) s V := by
  let B' := B.mark j (fun y => P y ∧ B.kept j y = some (.bound a)) .spent
  have h := i.sound; have t := i.linked
  have kept (l y) : B'.kept l y = B.kept l y ∨ l = j ∧ B.kept l y = some (.bound a) ∧ B'.kept l y = some .spent := by
    rw [NunatakCores.Plain.Book.mark_kept]; split_ifs with e
    exacts [.inr ⟨e.1, e.1 ▸ e.2.2, rfl⟩, .inl rfl]
  have same {l y k} (e : B'.kept l y = some k) (hk : k ≠ .spent) : B.kept l y = some k := by
    rcases kept l y with x | ⟨-, -, x⟩
    exacts [x ▸ e, absurd (Option.some.inj (e.symm.trans x)) hk]
  refine ⟨i.wf, i.pub, { h with
    kept := fun l y e => ?_, locked := fun l y n e => h.locked l y n (same e nofun), pending := fun l n r y x u w => ?_
    phase := fun l a' x w e => ?_, opens := fun a' s' l w e => ?_, locks := fun l y n r e => h.locks l y n r (same e nofun) },
    { t with free := fun l y e => t.free l y (same e nofun), bound := fun l y a' e => t.bound l y a' (same e nofun) },
    ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  · rcases kept l y with x | ⟨-, x, -⟩
    exacts [h.kept l y (x ▸ e), h.kept l y (by simp [x])]
  · obtain ⟨x1, x2⟩ := h.pending l n r y x u w
    rcases kept l y with z | ⟨-, z, -⟩
    exacts [⟨by show B'.kept l y = _ ∨ _; rw [z]; exact x1, x2⟩, by simp [z] at x1]
  · obtain ⟨b, r, c, d, f⟩ := h.phase l a' x w e
    refine ⟨b, r, c, d, ?_⟩
    cases x with
    | ready =>
      refine ⟨f.1, f.2.1, fun y hy => ?_⟩
      rcases kept l y with z | ⟨rfl, z, -⟩
      · exact z.trans (f.2.2 y hy)
      · obtain rfl : a' = a := by simpa [z] using (f.2.2 y hy).symm
        exact absurd (old.symm.trans e) nofun
    | _ => exact f
  · exact absurd (show B.opens a' s' l = some w from e) (by simp [quiet])

variable (B) in
/-- No honest signer will use the item again. -/
def Loose (y : Item p) : Prop :=
  ∀ l, B.kept l y ≠ some .free ∧ (∀ a, B.kept l y ≠ some (.bound a)) ∧ ∀ n r, B.At n r → B.Pending l n → ¬ r.Has n y
theorem linked_mark (ok : Γ.Ok) (i : Inv ω Q g key B s V) (quiet : B.opens = fun _ _ _ => none) {P : Item p → Prop} {k : Hold} (hk : k ≠ .unborn)
    (hP : ∀ y, P y → s.Takes y ∧ Loose B y) {T : Name → View} (hT : ∀ a, (T a).1 = (B.truth a).1) :
    NunatakCores.Plain.Book.Linked { B with truth := T } g key.pub.pk (s.mark P k) := by
  have t := i.linked
  have same {y} (z : ¬ P y) : (s.mark P k).hold y = s.hold y := if_neg z
  have takes {y} (z : ¬ P y) (u : s.Takes y) : (s.mark P k).Takes y := by rw [Seen.Takes, same z]; exact u
  refine ⟨fun y => ?_, t.number, t.own, t.plan, t.count, t.signed, fun l y u => takes (fun z => ((hP y z).2 l).1 u) (t.free l y u),
    fun l y a u => ?_, fun l n r y a b c d u => ?_, fun a c e => ?_, t.settles, fun a r st w b c => ?_⟩
  · by_cases z : P y
    · exact ⟨fun _ => by simpa [Seen.mark, z] using hk, fun _ => (t.made y).2 (by rcases (hP y z).1.cases with u | ⟨_, u⟩ <;> simp [u])⟩
    · rw [same z]; exact t.made y
  · rw [same fun z => ((hP y z).2 l).2.1 a u]; exact t.bound l y a u
  · have z : ¬ P y := fun z => ((hP y z).2 l).2.2 n r a b c
    obtain ⟨v, w⟩ := t.waiting l n r y a b c d u
    exact ⟨fun i x o => (same z).trans (v i x o), fun o => takes z (w o)⟩
  · obtain ⟨r, m, x1, x2, x3⟩ := t.settled a c e
    exact ⟨r, m, x1, x2, x3.trans (by rw [show ({ B with truth := T } : NunatakCores.Plain.Book p Γ).truth a = T a from rfl, hT])⟩
  · exact absurd (show B.opens a st _ = some w from c _ (ok.hidden _)) (by simp [quiet])
theorem sound_truth {pk} (h : B.Sound g pk) (T : Name → View) : NunatakCores.Plain.Book.Sound { B with truth := T } g pk :=
  { h with phase := h.restate }

/-- Items are shown, since `V` shows. -/
theorem inv_shown (ok : Γ.Ok) (i : Inv ω Q g key B s V) (quiet : B.opens = fun _ _ _ => none) {P : Item p → Prop}
    (hP : ∀ y, P y → s.Takes y ∧ Loose B y) : Inv ω Q g key B (s.mark P .shown) V := by
  have w := i.wf
  have old {y k} (e : (s.mark P .shown).hold y = k) (hk : k ≠ .shown) : s.hold y = k := by
    simp only [Seen.mark] at e; split_ifs at e
    exacts [absurd e.symm hk, e]
  refine ⟨{ w with
      held := fun y a e => w.held y a (old e nofun), read := fun y a c e => w.read y a c (old e nofun)
      spoiled := fun y a e => ?_, born := fun a y n hy => ?_ }, ⟨i.pub.arcs, i.pub.rounds, i.pub.top⟩, i.sound,
    linked_mark ok i quiet (k := .shown) nofun hP fun _ => rfl,
    ⟨i.exact.copies, fun a l u e => i.exact.unread a l u (old e nofun), fun a l c e => i.exact.low a l c (old e nofun),
      fun a c e => i.exact.resp a c (old e nofun)⟩⟩
  · obtain ⟨a1, a2, a3⟩ := w.spoiled y a (old e nofun)
    refine ⟨a1, a2, fun z hz => (if_neg fun u => ?_).trans (a3 z hz)⟩
    rcases (hP z u).1.cases with u | ⟨_, u⟩ <;> simp [a3 z hz] at u
  · simp only [Seen.mark]; split_ifs
    exacts [by simp, w.born a y n hy]

/-- The sum on a block shows. -/
theorem inv_low (ok : Γ.Ok) (i : Inv ω Q g key B s V) (quiet : B.opens = fun _ _ _ => none) {a b c} (h : s.Allows ω Q (.low a b c))
    (loose : Loose B (.block ((s.tries a).plan.block b))) : ∀ o ∈ (truly ω g key (.low a b c) s V).support,
      Inv ω Q g key { B with truth := update B.truth a ((B.truth a).1, (B.truth a).2.1 + o.1, (B.truth a).2.2) } (s.note (.low a b c) o.1) o.2 := by
  intro o ho
  have first (a') : (update B.truth a ((B.truth a).1, (B.truth a).2.1 + o.1, (B.truth a).2.2) a').1 = (B.truth a').1 := by
    by_cases x : a' = a <;> simp [x]
  have pub := i.pub.step i.wf i.exact.copies h ho nofun i.pub.arcs first
  have link := linked_mark ok i quiet (k := .read a c) nofun (P := (· = .block ((s.tries a).plan.block b)))
    (by rintro _ rfl; exact ⟨.inr ⟨a, h.2⟩, loose⟩) first
  rw [truly, direct_low, opened_true i.exact.copies, PMF.pure_map] at ho
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
  have hold (z) : (s.note (.low a b c) 0).hold z = if z = .block ((s.tries a).plan.block b) then .read a c else s.hold z := rfl
  refine ⟨i.wf.note h _, pub, sound_truth i.sound _, link, i.exact.copies, fun a' l u w => ?_, fun a' l c w => ?_, fun a' c w => ?_⟩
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
      rw [i.exact.unread a l h.1 (this ▸ h.2), zero_add]; rfl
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
/-- The sum on the nonce shows. -/
theorem inv_resp (ok : Γ.Ok) (i : Inv ω Q g key B s V) (quiet : B.opens = fun _ _ _ => none) {a c} (h : s.Allows ω Q (.resp a c))
    (loose : Loose B (.nonce (s.tries a).plan.nonce)) : ∀ o ∈ (truly ω g key (.resp a c) s V).support,
      Inv ω Q g key { B with truth := update B.truth a ((B.truth a).1, (B.truth a).2.1, o.1) } (s.note (.resp a c) o.1) o.2 := by
  intro o ho
  have first (a') : (update B.truth a ((B.truth a).1, (B.truth a).2.1, o.1) a').1 = (B.truth a').1 := by
    by_cases x : a' = a <;> simp [x]
  have pub := i.pub.step i.wf i.exact.copies h ho nofun i.pub.arcs first
  have link := linked_mark ok i quiet (k := .read a c) nofun (P := (· = .nonce (s.tries a).plan.nonce))
    (by rintro _ rfl; exact ⟨.inr ⟨a, h.2⟩, loose⟩) first
  rw [truly, direct_resp, opened_true i.exact.copies, PMF.pure_map] at ho
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
  have low (a') : (update B.truth a ((B.truth a).1, (B.truth a).2.1, (s.draw V a).resp key.2 c) a').2.1 = (B.truth a').2.1 := by
    by_cases x : a' = a
    · subst x; rw [update_self]
    · rw [update_of_ne x]
  refine ⟨i.wf.note h _, pub, sound_truth i.sound _, link,
    i.exact.copies, fun a' l u w => ?_, fun a' l c w => ?_, fun a' c w => ?_⟩ <;> simp only [Seen.note, Seen.mark] at w
  · rw [if_neg nofun] at w; exact (congrFun (low a') l).trans (i.exact.unread a' l u w)
  · rw [if_neg nofun] at w; exact (congrFun (low a') l).trans (i.exact.low a' l c w)
  · split_ifs at w with z
    · cases w; simp only [update_self]; rfl
    · have x : a' ≠ a := by rintro rfl; exact z rfl
      simp only [update_of_ne x]; exact i.exact.resp a' c w

/-- True values that passed Test make a release safe. -/
theorem safe_release (i : Inv ω Q g key B s V) {a c κ} {u : View} (hρ : B.rounds a = some κ) (e : (s.tries a).chal = some c)
    (all : s.All a (.read a c)) (tr : u = B.truth a) (test : κ.Test ω key.pub.2 c u) : Safe ω Q key (.release a) s V := by
  refine ⟨⟨c, e, all⟩, ?_⟩
  rintro a' ⟨⟩
  obtain ⟨-, -, a3, a4, a5⟩ := i.pub.rounds a κ hρ
  have D : (s.scene ω key.1.2 a (s.tries a).known).D = κ.D := by simp only [Seen.scene, a3, a4, a5 (by simp [e]), Option.getD_some]
  have view : (s.scene ω key.1.2 a (s.tries a).known).view (s.draw V a) key.2 c = u := by
    rw [tr]
    exact Prod.ext (i.pub.top a (by simp [e])).symm (Prod.ext (funext fun l => (i.exact.low a l _ (all _ (.inr ⟨_, rfl⟩))).symm)
      (i.exact.resp a _ (all _ (.inl rfl))).symm)
  simp only [released, e, Option.getD_some, view]
  exact if_pos (by simpa only [NunatakCores.Plain.Scene.Test, D] using test)
end HelpersCores
