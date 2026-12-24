import Gyre.Records.Proof.FollowPlain
import Gyre.Records.Proof.FollowGifted
/-! # A newcomer takes the share that the ideal game gives it -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick node pointsOf tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}
variable (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) [Countable π.kem.EK]
include T in
/-- At an earlier transcript, the ideal member stands where the true one stood. -/
theorem node_at (sh : s.entries.length < q ^ 16) {n x a W M U V W' k} (m : Mirrors g ω s t n x a W) (hM : x.members = some M)
    (hU : x.script = some U) (past : Script.Past V U k) (hv : trView s (x.job, M.1) V = some W') :
    node Γ H E ω t (a, M.1) x.party W' = place Γ H E s.state { x with script := some V } := by
  obtain ⟨hu, -, h', rfl, r⟩ := m.script U hU M hM
  obtain rfl : .dealt V.D h' :: V.rest = W' := by
    unfold trView at hu hv
    split at hu <;> [skip; cases hu]; split at hv <;> [skip; cases hv]
    rw [past.2.1] at hu
    rw [← Option.some.inj hv, (Event.dealt.inj (List.cons.inj (Option.some.inj hu)).1).2]
  rw [past.1] at r
  simp only [place, hM, node]
  rw [size_eq m.task, program_tr m.task, trTask_com m.task, tape_congr (v' := x.points) fun i hi => (r i hi).1.symm]
  obtain ⟨e, k⟩ := trTask_name m.task
  have : a.name.bind (t.stored x.party) = x.job.name.bind (s.state.stored x.party) := by
    rw [e]; cases hn : x.job.name with
    | none => rfl
    | some b => obtain ⟨b', hb⟩ := Option.isSome_iff_exists.1 (k b hn); simp only [Option.bind_some, hb, stored_eq T sh hb]
  rw [this]
include T in
/-- What an honest member has claimed translates. -/
theorem said_tr {sid i V v} (h : ∃ y ∈ s.state.dealer sid i, .shares V v ∈ y.2.said) : ∃ a b, trSid s sid = some a ∧ trView s sid V = some b := by
  obtain ⟨⟨n, x⟩, hw, hx⟩ := h
  obtain ⟨-, h2, rfl, h4, h5⟩ := State.dealer_iff.1 hw
  obtain ⟨M, hM, e⟩ := Option.map_eq_some_iff.1 h5
  obtain ⟨A, W, m⟩ := T.procs n x h2
  obtain rfl : sid = (x.job, M.1) := Prod.ext h4.symm e.symm
  obtain ⟨y, hy, -⟩ := m.said M hM _ hx
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 hy
  exact ⟨(A, M.1), b, trSid_iff.2 ⟨m.task, rfl⟩, hb⟩
include T in
/-- From an honest giver, the newcomer reads the share that the ideal game computes. -/
theorem got_honest (sh : s.entries.length < q ^ 16) (Gd : Gifted g z enc Γ H E s gf) {j i old R r M V gifts a W} {b : Slot π}
    (hb : s.state.seeds[b.val]? = some (j, (some old, R.label, R.com), R.keys j)) (hj : j ∉ p.C) (hm : j ∈ R.com.members) (hi : i ∉ p.C)
    (ha : trSid s (.reshare old R r, M) = some a) (hv : trView s (.reshare old R r, M) V = some W) {v}
    (h : gotOf g z enc gf s.book b j (.reshare old R r, M) V gifts i = some v) (k : Fin (5 * 256)) :
    v.getD k 0 = (slice (node Γ H E ω t a i W).1.sent j).getD k 0 := by
  obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> [rename_i c; cases h]
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  have sg : (i, enc (.gift (.reshare old R r, M) V y.1)) ∈ s.book.signed := by
    have := c.2; rw [verifies, if_neg hi] at this; exact this.2 trivial
  obtain ⟨⟨n, x⟩, hd, said, _, _, _, ⟨⟩, all⟩ := T.good.signed i (.gift _ V y.1) sg
  obtain ⟨w', hw', sec⟩ := all j hm hj
  obtain rfl : w = w' := Option.some.inj (hw.symm.trans hw')
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 sec
  obtain ⟨h1, h2, rfl, h4, h5⟩ := State.dealer_iff.1 hd
  obtain ⟨M', hM, rfl⟩ := Option.map_eq_some_iff.1 h5
  obtain ⟨⟨U, hU, past⟩, vec, _, pl, gn⟩ := Gd.noted n x h2 old R r h4 V said
  obtain ⟨A, W₀, m⟩ := T.procs n x h2
  dsimp only at h1 h4; rw [← h4] at ha hv
  obtain rfl : (A, M'.1) = a := Option.some.inj ((trSid_iff.2 ⟨m.task, rfl⟩).symm.trans ha)
  rw [node_at T sh m hM hU past hv, pl, show opened z b w.1 = K by rw [opened, ← T.good.secret_seed hb, hK]; rfl]
  simp only [List.getD_eq_getElem?_getD (l := List.ofFn _), List.getElem?_ofFn, k.2, dif_pos, Option.getD_some]
  rw [giftRead_link hi hK, Gd.sealed _ _ _ _ sg j hj w hw K hK]
  dsimp only; rw [h1, Option.getD_some, gn j hj]
  exact sub_sub_cancel _ _
theorem got_some {bk b j sid V gifts i} : (gotOf g z enc gf bk b j sid V gifts i).isSome = (gotOf g z enc 0 bk b j sid V gifts i).isSome := by
  unfold gotOf; rcases gifts i with _ | y
  · rw [Option.bind_none, Option.bind_none]
  · rw [Option.bind_some, Option.bind_some]; split
    · rw [Option.isSome_map, Option.isSome_map]
    · rfl
theorem got_corrupt {bk b j sid V gifts i} (h : i ∈ p.C) : gotOf g z enc gf bk b j sid V gifts i = gotOf g z enc 0 bk b j sid V gifts i := by
  simp only [gotOf, giftRead_zero (gf := gf) (.inl h)]
include inj T in
theorem step_receive (Gd : Gifted g z enc Γ H E s gf) (j sid V links gifts) :
    Couples g z keys ω gf enc Γ H E s s' t (.receive j sid V links gifts) := by
  unfold Couples mimic
  rw [host_other (by simp [Move.kind])]; unfold driveSim
  rw [lft_get, show ahead (.receive j sid V links gifts) = (fun _ => ()) <$> (do pure (← batch sid, ← view sid V) : OptionT (Sim p π) _).run from rfl,
    bind_map_left, lft_bind, rgt_bind]
  have := couple_blind (ω := ω) (Γ := Γ) (H := H) (E := E) (t := t) (Blind.pair sid V s _ T.same).1 (Tri.pair T.listed sid V)
  rw [← T.twin] at this
  refine coupled_bind this ?_
  rintro ⟨o, u⟩ _ ⟨rfl, ⟨m, ho, hs⟩, -⟩
  dsimp only at m ho hs ⊢
  have T' := T.grown m
  have Gu : Gifted g z enc Γ H E u gf := ⟨by rw [m.eq]; exact Gd.sealed, m.state ▸ Gd.noted⟩
  rw [show sieved s (.receive j sid V links gifts) = .receive j sid V links gifts from sieved_eq (by simp) (by simp) (by simp), ← m.state,
    drive_receive, trueRun_map, bind_map_left, lft_bind, rgt_get, rgt_bind, T'.seeds]
  obtain ⟨_ | _ | ⟨old, R, r⟩, M⟩ := sid
  · exact coupled_bind (Coupled.pure (Rel := fun a b => a = (none, u) ∧ b = (none, u.on s'.state, t)) ⟨rfl, rfl⟩) fun _ _ ⟨a, b⟩ =>
      a ▸ b ▸ Coupled.pure (.inr ⟨rfl, T'⟩)
  · exact coupled_bind (Coupled.pure (Rel := fun a b => a = (none, u) ∧ b = (none, u.on s'.state, t)) ⟨rfl, rfl⟩) fun _ _ ⟨a, b⟩ =>
      a ▸ b ▸ Coupled.pure (.inr ⟨rfl, T'⟩)
  have st := still_arrive (g := g) (z := z) (wd := widthOf Γ H E) (ω := ω) (gf := gf) (enc := enc) (s := u) u.state.seeds j old R r M V links gifts
  rw [lft_still st, PMF.pure_bind, rgt_still (st := s'.state) (plain_arrive ..) (still_arrive _ _ _ _ _ _ _ _ _) T'.listed T'.shows T'.same, PMF.pure_bind]
  cases hb : admitted z enc u.book u.state.seeds j old R links with
  | none => exact Coupled.pure (.inr ⟨rfl, T'⟩)
  | some b =>
  rw [hb] at st
  have run := st.runs
  dsimp only [Option.map] at run ⊢
  rw [lft_modify, if_neg (by simp)]
  by_cases bad : u.Bad
  · exact coupled_left _ fun y hy => by cases (PMF.mem_support_pure_iff ..).1 hy; exact bad
  have short : u.entries.length < q ^ 16 := not_le.1 fun c => bad (.inl c)
  generalize hp : pick old.record.com {i | (gotOf g z enc gf u.book b j (.reshare old R r, M) V gifts i).isSome}
    (fun i => (gotOf g z enc gf u.book b j (.reshare old R r, M) V gifts i).getD []) = pk
  have st : settle u.state j (.reshare old R r, M) V (some (gotOf g z enc gf u.book b j (.reshare old R r, M) V gifts)) = pk.elim ({}, u.state)
      fun v => ({ stored := true }, { u.state with disk := u.state.disk ++ [(j, .moved old R r M V, v)] }) := by rw [← hp]; rfl
  rcases o with _ | ⟨a, W⟩
  · rcases pk with _ | v
    · rw [st]; exact Coupled.pure (.inr ⟨rfl, T'⟩)
    · obtain ⟨i, -, -, -, y⟩ := arrive_giver T'.good run rfl hp
      obtain ⟨a, W, h1, h2⟩ := said_tr T (m.state ▸ y)
      cases (hs a W h1 h2).2
  obtain ⟨ha, hv⟩ := ho _ rfl
  obtain ⟨_, _, _, _, ⟨⟩, -, hj, hm, ok, -, cov, all⟩ := arrive_runs T'.good run
  have sl := Drawn.slot_eq (Option.filter_eq_some_iff.1 hb).1
  obtain ⟨a, M'⟩ := a
  obtain ⟨ta, rfl⟩ : trTask u (.reshare old R r) = some a ∧ M' = M := trSid_iff.1 ha
  obtain ⟨o', ho', rfl⟩ := trTask_reshare.1 ta
  have com := trName_com ho'
  have said (i) (hi : (gotOf g z enc gf u.book b j (.reshare old R r, M') V gifts i).isSome) :
      i ∈ p.C ∨ (i, (⟨.reshare o' R.com, Nat.pair r R.number⟩, M'), Statement.shares W []) ∈ t.said := by
    obtain ⟨-, _, _, -, -, src⟩ := all i hi
    refine or_iff_not_imp_left.2 fun c => ?_
    obtain ⟨y, hy, said, -⟩ := src c
    exact said_ideal T' ha ⟨y, hy, said⟩ (by simp [trClaim, hv])
  have io : idealOn g ω Γ H E (.receive j (⟨.reshare o' R.com, Nat.pair r R.number⟩, M') W
      {i | (gotOf g z enc 0 u.book b j (.reshare old R r, M') V gifts i).isSome}
      fun i => (gotOf g z enc 0 u.book b j (.reshare old R r, M') V gifts i).getD []) t = pk.elim ([], t) fun x =>
        ([1], { t with disk := t.disk ++ [(j, .moved o' R.com (Nat.pair r R.number) M' W, x)] }) := by
    simp only [idealOn, moveOn, Reshare.answer, ev_pure, ← got_some (gf := gf)]
    rw [if_pos ⟨hj, hm, ⟨show o'.com.Ok from com ▸ ok, cov.1⟩, fun i hi => com ▸ (all i (mem_filter.1 hi).2).1, fun i hi => said i (mem_filter.1 hi).2⟩, com, ← hp, pick_congr _ _ fun i hi k => ?_]
    · cases pick .. <;> rfl
    · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hi).2
      split <;> rename_i c
      · rw [got_corrupt (gf := gf) c]
      · rw [e]; exact (got_honest T' short Gu sl hj hm c ha hv e k).symm
  dsimp only
  rw [rgt_bind, rgt_ideal, PMF.pure_bind, io, st]
  rcases pk with _ | v
  · exact Coupled.pure (.inr ⟨rfl, T'⟩)
  have whole : (reader g z (widthOf Γ H E) ω gf).Runs (drive enc Γ H E (.receive j (.reshare old R r, M') V links gifts) u.state) u
      (settle u.state j (.reshare old R r, M') V (some (gotOf g z enc gf u.book b j (.reshare old R r, M') V gifts))) u := by
    rw [drive_receive, map_eq_pure_bind]; exact run.seq .ret
  obtain ⟨gd, l⟩ := drive_good inj T'.good (by simp [Move.kind]) whole
  have gd' := good_on gd rfl (frame_dealer (whole.leaves (drive_frame enc Γ H E _ (by simp) u.state)))
  rw [st] at gd' l
  rw [if_neg (by exact List.cons_ne_nil _ _), rgt_modify]
  refine Coupled.pure (.inr ⟨rfl, T'.side (Grown.refl T'.listed).moved
    (st := { u.state with disk := u.state.disk ++ [(j, .moved old R r M' V, v)] })
    (st' := { s'.state with disk := s'.state.disk ++ [(j, .moved old R r M' V, 0)] })
    (d := t.disk ++ [(j, Name.moved o' R.com (Nat.pair r R.number) M' W, v)]) rfl rfl gd' l ⟨?_, T'.bare.2⟩ fun w =>
    List.rel_append (T'.diskW w) (.cons ⟨rfl, trName_moved.2 ⟨arrive_depth T'.good run rfl hp, _, _, w.name ho', w.view hv, rfl⟩, rfl⟩ .nil)⟩)
  have := T'.bare.1; simp only [State.bare, Shadow.on, State.mk.injEq, List.map_append, Option.elim_some] at this ⊢
  exact ⟨this.1, by rw [this.2.1]; rfl, trivial, this.2.2.2⟩
end Gyre.Records
