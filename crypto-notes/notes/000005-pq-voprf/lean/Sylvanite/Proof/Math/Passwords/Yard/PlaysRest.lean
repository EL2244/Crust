import Sylvanite.Proof.Math.Passwords.Yard.PlaysDoor
/-! The calls that do not run the machine. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}
  [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}
  {s : State K St SK} {w : Ways K St} {t : Hall K St SK} (h : Rel tenant s w t)

omit [Raid.Channel] in
/-- Only the shared part has changed, or the password was drawn. -/
theorem Rel.shared (h : Rel tenant s w t) {b u : Raid.Site K St SK} {ks rs bs dr} (ag : Agree b u)
    (e : u = { u.share t.site with pw := u.pw }) (hp : t.site.pw.isSome → u.pw = t.site.pw) (sm : ∀ d ∈ u.pw, d.2.length < 2 ^ 20)
    (ew : ks = u.keys ∧ rs = u.secrets.map Prod.fst ∧ bs = u.corrupt.map Prod.fst ∧ dr = u.pw.isSome) :
    Rel tenant { s with book := b } { w with keys := ks, refs := rs, bad := bs, drawn := dr } { t with site := u } := by
  have l : Later none t.site u := ⟨by rw [e]; exact List.prefix_rfl, by rw [e]; exact fun _ _ _ x => x, hp, by rw [e]; exact List.prefix_rfl⟩
  have m : u.made = t.site.made := by rw [e]; rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ew
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_, by rw [e]; exact h.core.opened, sm, m ▸ h.core.made, fun x => ?_, ?_, m ▸ h.core.known⟩, ag, m ▸ h.records, m ▸ h.past,
    h.jobs.later l fun _ _ _ _ _ => nofun, Renews.later h.renewals l, h.stops⟩
  · rw [e]; exact h.core.calls
  · have := h.core.some (m ▸ x); rw [hp this]; exact this
  · rw [e]; exact h.core.stolen

omit [Raid.Channel] in
theorem Rel.slip (h : Rel tenant s w t) (x) : Rel tenant s w { t with slipped := t.slipped || x } :=
  { h with stops := h.stops.imp_left fun e => by simp [e] }

omit [Raid.Channel] in
theorem Agree.by {b u : Raid.Site K St SK} (h : Agree b u) (v : Raid.Site K St SK) : Agree (v.share b) (v.share u) :=
  ⟨rfl, h.pw, h.mine, h.exposed, h.stolen, h.tried, h.lost⟩

theorem hall_call {q} {u : Hall K St SK} {Φ : α → q.Ans → Hall K St SK → Prop} {c : Hon K St SK α}
    (x : Pad (fun a o => o.2.opened = u.site.opened ∧ Φ a o.1 { u with site := o.2 }) c (Raid.Site.step shape rates false q u.site)) :
    Over (hall shape rates true @win) Φ c (Ways.game q) u := by
  refine Over.mapR (Over.game (g := hall shape rates true @win) (q := .call q) (Φ := fun a b => Φ a b.1) ?_)
  have := x.map (f := id) (Ψ := fun a o => ∀ _ : ℕ, Φ a o.1 o.2) (f' := fun o => (o.1, ({ u with
      site := o.2
      slipped := u.slipped || (o.2.opened.drop u.site.opened.length).any fun y =>
        u.site.made.any fun m => u.checked q = some m.record ∧ m.secret ≠ y.secret } : Hall K St SK)))
    fun a o y _ => by simpa [y.1] using y.2
  rwa [id_map] at this

include h

theorem send_pad (x m n) : Pad (fun o o' => o.1 = o'.1 ∧ Rel tenant o.2 w { t with site := o'.2 } ∧
      o.2 = { s with book := o.2.book } ∧ o'.2.share t.site = o'.2)
    (s.raid shape rates (.send x m n)) (t.site.send shape rates x m n) := by
  rw [← id_map (t.site.send ..)]
  have := Raid.Site.send_share shape rates t.site s.book x m n
  rw [h.agree.share] at this
  refine (Pad.of_bis this).map ?_
  rintro ⟨r, b⟩ ⟨_, u⟩ ⟨⟨⟩, ⟨⟩, y, k₁, k₂, k₃⟩
  dsimp only at y k₁ k₂ k₃
  refine ⟨rfl, h.shared (y ▸ h.agree.by u) (by rw [y]; rfl) (fun _ => by rw [y]; rfl) (by rw [y]; exact h.core.small) ?_, rfl, y.symm⟩
  exact ⟨k₁ ▸ h.core.keys, k₂ ▸ h.core.refs, k₃ ▸ h.core.bad, by rw [y]; exact h.core.drawn⟩

theorem send_over (x m n) : Over (hall shape rates true @win)
    (fun o r u => o.1 = r ∧ Rel tenant o.2 w u ∧ o.2 = { s with book := o.2.book } ∧ u.site.share t.site = u.site)
    (s.raid shape rates (.send x m n)) (Ways.game (.send x m n)) t :=
  hall_call (q := .send x m n) ((send_pad h x m n).mono fun _ _ y => ⟨by rw [← y.2.2.2]; rfl, y⟩)

theorem rest_over (q : Op) (hq : q.runs = 0) : Over (hall shape rates true @win) (Step tenant)
    (State.step shape rates tenant q s) (Ways.step shape tenant q w) t := by
  have eb := h.agree.share
  have ⟨c₁, c₂, c₃, c₄⟩ := (⟨h.core.keys, h.core.refs, h.core.bad, h.core.drawn⟩ : _ ∧ _ ∧ _ ∧ _)
  have ⟨b₁, b₂, b₃⟩ : s.book.secrets = t.site.secrets ∧ s.book.keys = t.site.keys ∧ s.book.corrupt = t.site.corrupt := by
    rw [← eb]; exact ⟨rfl, rfl, rfl⟩
  cases q <;> try cases hq
  case key =>
    refine .query _ ?_
    rintro (_ | ⟨sk, pk, kref⟩) -
    · exact .pure ⟨rfl, h.slip _⟩
    refine .again pk kref (k' := fun r r' => .pure _) fun r => .pure ⟨rfl, ?_⟩
    let u := { t.site with secrets := t.site.secrets ++ [(kref, sk)], keys := t.site.keys ++ r.toList.map (kref, ·) }
    have := h.shared (h.agree.by u) rfl (fun _ => rfl) h.core.small (ks := w.keys ++ r.toList.map (kref, ·)) (rs := w.refs ++ [kref])
      ⟨by rw [c₁]; rfl, by simp [c₂, u, Raid.Site.share], c₃, c₄⟩
    rw [show u.share s.book = { s.book with
      secrets := s.book.secrets ++ [(kref, sk)], keys := s.book.keys ++ r.toList.map (kref, ·) } by rw [← eb]; rfl] at this
    exact this.slip _
  case load pk kref =>
    refine .again pk kref (k' := fun r r' => .pure _) fun r => .pure ⟨rfl, ?_⟩
    let u := { t.site with keys := t.site.keys ++ r.toList.map (kref, ·) }
    have := h.shared (h.agree.by u) rfl (fun _ => rfl) h.core.small (ks := w.keys ++ r.toList.map (kref, ·)) ⟨by rw [c₁]; rfl, c₂, c₃, c₄⟩
    rw [show u.share s.book = { s.book with keys := s.book.keys ++ r.toList.map (kref, ·) } by rw [← eb]; rfl] at this
    exact this.slip _
  case corrupt i =>
    refine Over.mapL (Over.mapR (hall_call (q := .corrupt i) ?_))
    simp only [Raid.Site.step, b₁, show w.refs[i]? = _ by rw [c₂, List.getElem?_map]]
    rcases t.site.secrets[i]? with _ | x
    · exact .pure ⟨rfl, rfl, h⟩
    refine .query _ fun _ _ => .pure ⟨rfl, rfl, ?_⟩
    have := h.shared (h.agree.by { t.site with corrupt := (x.1, 0) :: t.site.corrupt }) rfl (fun _ => rfl) h.core.small
      (bs := x.1 :: w.bad) ⟨c₁, c₂, by rw [c₃]; rfl, c₄⟩
    rw [show Raid.Site.share _ s.book = { s.book with
      secrets := t.site.secrets, corrupt := (x.1, 0) :: s.book.corrupt } by rw [← eb]; rfl] at this
    exact this
  case draw D =>
    simp only [State.step, Ways.step]
    split
    swap
    · exact .pure ⟨rfl, h⟩
    rename_i sm
    refine Over.mapL (Over.mapR (hall_call (q := .draw D) ?_))
    simp only [Raid.Site.step, h.agree.pw]
    split
    · exact .pure ⟨rfl, rfl, h.shared h.agree rfl (fun _ => rfl) h.core.small ⟨c₁, c₂, c₃, Eq.symm ‹_›⟩⟩
    · refine .sample _ fun x hx => .pure ⟨rfl, rfl, h.shared (u := { t.site with pw := some (D, x) })
        { h.agree with pw := rfl, share := ?_ } rfl (fun x => absurd x ‹_›) (by rintro _ ⟨⟩; exact sm x hx) ⟨c₁, c₂, c₃, rfl⟩⟩
      rw [← eb]; rfl
  case send x m n => exact Over.mapR ((send_over h x m n).mono fun _ _ _ y => ⟨y.1, y.2.1⟩)
  case plant a y =>
    refine .pure ⟨rfl, { h with core := { h.core with }, records := fun x => ?_ }⟩
    by_cases e : x = a
    · subst e; cases y <;> simp [Holds]
    · simpa [Function.update_of_ne e] using h.records x
  case restore i =>
    have := Obl.forall₂_get h.past i
    simp only [State.step, Ways.step]
    generalize s.past[i]? = a, w.past[i]? = b at this
    cases this with
    | none => exact .pure ⟨rfl, h⟩
    | @some a b y =>
      refine .pure ⟨rfl, { h with core := { h.core with }, records := fun x => ?_ }⟩
      by_cases e : x = a.1
      · subst e; simpa [← y.1] using y.2
      · simpa [← y.1, Function.update_of_ne e] using h.records x
  case steal a =>
    have := h.records a
    simp only [State.step, Ways.step]
    revert this
    rcases w.records a with _ | b | i
    · rintro ⟨p, q⟩; rw [p, q]; exact .pure ⟨rfl, h⟩
    · rintro ⟨p, q⟩; rw [p, q]; exact .pure ⟨rfl, h⟩
    rintro ⟨m, hm, rfl, p, q⟩
    have := Obl.forall₂_get h.core.made i
    rw [hm] at this
    rw [p, q]
    dsimp only
    generalize w.made[i]? = o at this
    obtain ⟨e₀, -, ht, R, hR, -, -, -, e₃, e₄⟩ := this
    refine Over.mapR (hall_call (q := .steal i) ?_)
    simp only [Raid.Site.step, hm, Option.elim, hR, Except.toOption, Option.bind_some, e₄]
    refine .pure ⟨rfl, rfl, { h with
      core := { h.core with stolen := by simp [h.core.stolen, ht], known := ?_ }
      agree := ⟨?_, h.agree.pw, h.agree.mine, by simp [h.agree.exposed, e₃], by simp [h.agree.stolen, ht], h.agree.tried, ?_⟩
      jobs := h.jobs.later ⟨List.prefix_rfl, fun _ _ _ x => x, fun _ => rfl, List.prefix_rfl⟩ fun _ _ _ _ _ => Option.some_ne_none _ }⟩
    · simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons]
      exact ⟨⟨m, List.mem_of_getElem? hm, rfl, e₀.symm⟩, h.core.known⟩
    · rw [← eb]; rfl
    · simp only [h.agree.lost]

end Sylvanite.Pw.Yard
