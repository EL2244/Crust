import Model.TR.LaB
import Model.TR.RpDefs
import Model.TR.Rules
import Model.TR.Frame
import Model.TR.Ideal
import Model.TR.TwB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
set_option linter.unusedVariables false
variable {K : Kem1} [Tb K] {c : Cx} {x : SB K} {z : RW K} {σ : Sh K} {s : RWorld K} {P Q : RProc K} {m : Inner} {ρ ρ' : Rec K} {u : Msg}
  {y : RReply} {sum : Bytes} {rc : List Y} {th : Y}

theorem la_six (R : Par) : 6 ≤ lastRound R := (last_mid R).1
theorem Got.opened (G : Got c x P y sum rc th) (h : 3 ≤ P.round) : Sealed c.U x P ∧ (look x.1.opened (x.1.name P.sk)).isSome :=
  G.sum.resolve_left (by omega)
theorem la_twin (I : Inv c none s x σ z) (co : Core c s x P u ρ) (sl : Sealed c.U x P) (ho : (look x.1.opened (x.1.name P.sk)).isSome) :
    ∃ Q m ρ', Open c s x σ Q m ρ' ∧ Twin c.U x.1 Q P ∧ ρ'.rid = ρ.rid ∧ ρ'.x = ρ.x ∧ m.1.ent = u.ent := by
  obtain ⟨Q, m, hs, ρ', r, n, ei, et⟩ := I.toInv0.reg_of co sl
  obtain ⟨ids, l, nm, _⟩ := SealedAt.isVk sl
  obtain ⟨u', cq, em, _⟩ := r.sent.core
  obtain ⟨T, e1, e2, e3, _⟩ := I.toInv0.base.twinC cq co ei et
  exact ⟨Q, m, ρ', r.open I.toInv0 (by rw [n, nm]; exact (I.msgs _ _ _ _).2 (nm ▸ ho)), T, e2, e3, by rw [em, e1]⟩
theorem la_top (I : Inv0 c none s x σ z) (o : Open c s x σ Q m ρ) (hx : ρ.x ≠ none) (hr : Q.round = lastRound (c.U.par Q.hd)) :
    Top c s x σ Q m ρ := by
  refine ⟨o, hx, fun T m' ρ' o' n e _ => ?_⟩
  obtain ⟨_, a⟩ := o.core; obtain ⟨_, b⟩ := o'.core
  rw [hr, (a.same_rid I.sound b e.symm).1]
  rcases b.shape with q | q | q
  · exact absurd q.2.1 n
  · exact q.2.1
  · exact absurd q.2.1 n
theorem la_unburnt (I : Inv c none s x σ z) (o : Open c s x σ Q m ρ) (hr : lastRound (c.U.par Q.hd) ≤ Q.round) : ρ.rid ∉ σ.burnt := fun b => by
  obtain ⟨T, l, t1, t2, _⟩ := I.burnt _ b
  obtain ⟨_, a⟩ := o.core
  obtain ⟨P₀, _, ρ₀, c₀, _, e, eq⟩ := I.toInv0.two_core t1
  have eh : Q.hd = T.hd := by rw [(a.same_rid I.sound c₀ e.symm).1, eq]; rfl
  have k : Q.hd.kind = .batch := eh ▸ t2
  have lb : lastRound (c.U.par Q.hd) = (c.U.par Q.hd).k + 10 := last_ba k
  have kk := k_batchL (R := c.U.par Q.hd) k
  rw [← eh] at l
  have hm : ∀ {t : Y} th i ids l, th ≠ t → (look x.1.opened (.vk th i false ids l)).isSome → (look σ.msgs (.vk th i false ids l)).isSome :=
    fun th i ids l _ => (I.msgs th i ids l).2
  have r : Q.round = (c.U.par Q.hd).k + 10 := by
    rcases a.shape with q | q | q
    · have := q.1; omega
    · have := q.2.1; omega
    · exact absurd k q.2.2.1
  obtain ⟨Q₁, _, ρ₁, _, _, _, o₁, _, e₁, _, r₁, _⟩ := I.toInv0.prev a (by omega) hm
  obtain ⟨_, a₁⟩ := o₁.core
  obtain ⟨Q₂, m₂, ρ₂, _, _, _, o₂, n₂, e₂, _, r₂, _⟩ := I.toInv0.prev a₁ (by omega) hm
  rw [(I.line _ _ _).2 ⟨Q₂, m₂, ρ₂, o₂, n₂, e₂.trans e₁, by omega, rfl⟩] at l; cases l
structure LPartySlot (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (u : Msg) (rid : Y) (Q : RProc K) (m : Inner)
    (ρ' : Rec K) (A : Proc) : Prop where
  top : Top c s x σ Q m ρ'
  twin : Twin c.U x.1 Q P
  rid : ρ'.rid = rid
  ent : m.1.ent = u.ent
  nb : ρ'.rid ∉ σ.burnt
  here : z.w.1.procs[σ.proc ρ'.rid Q.i]? = some A
  cur : Cur c s x σ z Q ρ'.rid A
theorem la_partySlot (I : Inv c none s x σ z) (co : Core c s x P u ρ) (G : Got c x P y sum rc th) (hr : P.round = lastRound (c.U.par P.hd)) :
    ∃ Q m ρ' A, LPartySlot c s x σ z P u ρ.rid Q m ρ' A := by
  have := la_six (c.U.par P.hd)
  obtain ⟨sl, ho⟩ := G.opened (by omega)
  obtain ⟨Q, m, ρ', o, T, e1, e2, e3⟩ := la_twin I co sl ho
  have hx : ρ.x ≠ none := by
    rcases co.shape with q | q | q
    · omega
    · exact q.2.2.1
    · omega
  have hq : Q.round = lastRound (c.U.par Q.hd) := by rw [T.rest] at hr; exact hr
  have t := la_top I.toInv0 o (e2 ▸ hx) hq
  have nb := la_unburnt I o (Nat.le_of_eq hq.symm)
  obtain ⟨_, A, a, C⟩ := I.top _ _ _ t nb
  exact ⟨Q, m, ρ', A, t, T, e1, e3, nb, a, C⟩
theorem la_at (I : Inv0 c none s x σ z) (co : Core c s x P u ρ) {A : Proc} (al : Alike c σ ρ.rid P A) (n : Nat) (t : Th) :
    A.at c.W n t = ⟨n, P.i, (P.at c.U).G, (P.at c.U).f, (c.U.par P.hd).C, fun _ => true, t⟩ := by
  obtain ⟨_, a2, a3, _, _, _, a7⟩ := al
  unfold Proc.at; dsimp only
  rw [a2, a3, a7, av_parI I co]; rfl
theorem la_sender (I : Inv c none s x σ z) (co : Core c s x P u ρ) (G : Got c x P y sum rc th) (hr : 4 ≤ P.round) {nm snd e ok}
    (ck : Checked x.1 P P.th nm snd e ok) {j : Id} (hj : j ∈ snd) (ne : j ≠ P.i) (pl : j ∈ others c.U P) (hc : (c.U.par P.hd).C j = false) :
    ∃ Q m' ρ', Open c s x σ Q m' ρ' ∧ ρ'.rid = ρ.rid ∧ Q.hd = P.hd ∧ Q.i = j ∧ Q.round = P.round ∧ csOf Q = csOf P ∧ Q.th = P.th ∧
      (nm, P.i) ∈ ρ'.tl ∧ e j = tval (P.at c.U).f nm m'.1.ent P.i := by
  obtain ⟨sl, ho⟩ := G.opened (by omega)
  have k := (I.shown_run co sl ho pl (ck.2 j hj ne (av_nonval I.toInv0 co pl hc))).2
  obtain ⟨Q, m', ρ', o, a1, a2, a3, a4⟩ : ∃ Q m' ρ', Open c s x σ Q m' ρ' ∧ Q.i = j ∧ Q.th = P.th ∧ (nm, P.i) ∈ ρ'.tl ∧
      e j = tval (P.at c.U).f nm m'.1.ent P.i := k (.inl hr)
  obtain ⟨_, cq⟩ := o.core
  obtain ⟨b1, b2, _, b4, _⟩ := cq.same_th I.sound co a2
  exact ⟨Q, m', ρ', o, b1, b2, a1, b4, cq.same_cs I.sound co a2, a2, a3, a4⟩
theorem la_judge {a : At} {tags nm} {pre : Prop} {ok e len} (hp : pre) (hf : FitV a.f a.G e len)
    (h : ∀ j ∈ a.G, j ≠ a.i → ok j = true ∧ (a.C j = true ∨ (a.link j = true ∧ ⟨a.n, nm, j, a.i, a.th, e j⟩ ∈ tags))) :
    a.judge tags nm pre ok e len = .ok e := by
  unfold At.judge
  rw [if_neg (not_not_intro hp), List.filter_eq_nil_iff.2 fun j hj => by
    simp only [decide_eq_true_eq]; exact fun q => q.2 (h j hj q.1)]
  exact if_pos hf
theorem la_judged {a : At} {nm pre ok e len e'} (hC : ∀ j, a.C j = true) (h : a.judge [] nm pre ok e len = .ok e') :
    pre ∧ (∀ j ∈ a.G, j ≠ a.i → ok j = true) ∧ FitV a.f a.G e len ∧ e' = e := by
  unfold At.judge at h
  split at h
  · cases h
  rename_i p
  split at h
  · cases h
  rename_i fa
  split at h
  case isFalse => cases h
  rename_i ft
  cases h
  exact ⟨Classical.not_not.1 p, fun j hj ne => byContradiction fun n =>
    List.filter_eq_nil_iff.1 fa j hj (decide_eq_true ⟨ne, fun v => n v.1⟩), ft, rfl⟩
theorem la_nil {v : Vec} (h : v.Len (0, 0)) : v = .nil := by
  obtain ⟨p, q⟩ := v
  have a := List.eq_nil_of_length_eq_zero h.1; have b := List.eq_nil_of_length_eq_zero h.2
  dsimp only at a b; subst a b; rfl
theorem EchoOk.says {nm sent len ok e t} (E : EchoOk c x P t nm sent len y ok e) : y.x.com.sum = .nil ∧ y.x.com.word = .none ∧
    (∀ j ∈ (P.at c.U).G, (y.x.com.ents j).Len len) ∧ y.x.com.ents P.i = sent ∧ FitV (P.at c.U).f (P.at c.U).G y.x.com.ents len ∧
    e = y.x.com.ents ∧ ∀ j ∈ (P.at c.U).G, j ≠ P.i → ok j = true := by
  obtain ⟨⟨a1, a2, a3, a4⟩, b, d, f⟩ := la_judged (fun _ => rfl) E.2.2
  exact ⟨la_nil a1, a2, a3, a4, d, f, b⟩
theorem la_echo {nm sent len ok e t} (E : EchoOk c x P t nm sent len y ok e) {n : Nat} {cs : List Common} {tags : List PTag}
    (h : ∀ j ∈ (P.at c.U).G, j ≠ P.i → (c.U.par P.hd).C j = false → (⟨n, nm, j, P.i, (cs, none), y.x.com.ents j⟩ : PTag) ∈ tags) :
    At.echo ⟨n, P.i, (P.at c.U).G, (P.at c.U).f, (c.U.par P.hd).C, fun _ => true, (cs, none)⟩ tags nm sent len (· = .none)
      ⟨bare y.x.com, { y.x.prv with ok := ok }⟩ = .ok e := by
  obtain ⟨a1, a2, a3, a4, a5, rfl, a7⟩ := E.says
  refine la_judge ⟨by show y.x.com.sum.Len _; rw [a1]; exact ⟨rfl, rfl⟩, a2, a3, a4⟩ a5 fun j hj ne => ⟨a7 j hj ne, ?_⟩
  cases b : (c.U.par P.hd).C j with
  | true => exact .inl b
  | false => exact .inr ⟨rfl, h j hj ne b⟩
theorem la_lists (I : Inv c none s x σ z) (co : Core c s x P u ρ) (G : Got c x P y sum rc th) (hr : P.round = lastRound (c.U.par P.hd))
    (hk : P.hd.kind ≠ .reshare) (hs : u.ent = P.sent) {nm len ok e} (hn : nm = .T ∨ nm = .loaded)
    (E : EchoOk c x P P.th nm P.sent len y ok e) :
    Lists c s x σ ρ.rid P.hd P.round (c.U.par P.hd).S (c.U.par P.hd).f len y.x.com.ents ∧ Clean (c.U.par P.hd).S (bare y.x.com) ∧
      ∀ j ∈ (P.at c.U).G, j ≠ P.i → (c.U.par P.hd).C j = false →
        (⟨σ.num ρ.rid, nm, j, P.i, (csOf P, none), y.x.com.ents j⟩ : PTag) ∈ z.w.1.tags := by
  have six := la_six (c.U.par P.hd)
  obtain ⟨a1, a2, a3, a4, a5, _, a7⟩ := E.says
  have eG : (P.at c.U).G = (c.U.par P.hd).S := if_neg hk
  have ef : (P.at c.U).f = (c.U.par P.hd).f := if_neg hk
  have tv : ∀ f v j, tval f nm v j = v := fun f v j => by rcases hn with rfl | rfl <;> rfl
  have snd := fun j (hj : j ∈ (P.at c.U).G) ne hc => la_sender I co G (by omega) E.1 hj ne (at_others hj ne) hc
  refine ⟨⟨fun j hj => ?_, eG ▸ a3, by rw [← eG, ← ef]; exact a5⟩, fun j hj => E.2.1 j fun q => hj (eG ▸ q),
    fun j hj ne hc => ?_⟩
  · by_cases q : j = P.i
    · obtain ⟨sl, ho⟩ := G.opened (by omega)
      obtain ⟨Q, m, ρ', o, T, e1, _, e3⟩ := la_twin I co sl ho
      exact ⟨Q, m, ρ', o, e1, by rw [q, T.rest], by rw [T.rest], by rw [q, a4, e3, hs]⟩
    · obtain ⟨Q, m', ρ', o, b1, _, b3, b4, _, _, _, b8⟩ := snd j (eG ▸ (tw_mem_hon.1 hj).1) q (tw_mem_hon.1 hj).2
      exact ⟨Q, m', ρ', o, b1, b3, b4, by rw [b8, tv]⟩
  · obtain ⟨Q, m', ρ', o, b1, b2, b3, b4, b5, _, b7, b8⟩ := snd j hj ne hc
    obtain ⟨_, cq⟩ := o.core
    have nx : ρ'.x ≠ none := by
      rcases cq.shape with q | q | q
      · omega
      · exact q.2.2.1
      · have := q.1; rw [b2] at this; omega
    have := (I.logged Q m' ρ' o _ b7).2 nx (la_unburnt I o (by rw [b2]; omega))
    unfold Logged at this
    rw [if_neg (by rcases hn with rfl | rfl <;> exact Bool.false_ne_true), b1, b3, b5, tv] at this
    rw [b8, tv]; exact this
theorem la_once {rid : Y} {i : Id} {r : Reply} (S : Sh K → RW K → Prop) (h1 : (rid, i) ∈ σ.fin → S σ z)
    (h2 : (rid, i) ∉ σ.fin → ∀ ω, ∃ a W' u', S { σ with fin := (rid, i) :: σ.fin } { z with w := (W', u') } ∧
      Steps c (.pure ω) z.w.1 z.w.2 (.reply (σ.proc rid i) r) a W' u') :
    Tri c No (.ret ()) (once σ rid i r) x z fun _ y b v => y = x ∧ S b v := by
  unfold once; split
  · rename_i a; exact Tri.ret ⟨rfl, h1 a⟩
  · rename_i a
    refine Tri.bindR (R := fun _ v => S { σ with fin := (rid, i) :: σ.fin } v) ((Tri.steps
      (R := fun _ W' u' => S { σ with fin := (rid, i) :: σ.fin } { z with w := (W', u') }) fun ω => h2 a ω).mono ?_ fun _ _ q => q)
      fun _ v q => Tri.ret ⟨rfl, q⟩
    rintro _ y b v ⟨e, e', q⟩; exact ⟨e, by rw [e']; exact q⟩

end E2E.TR
