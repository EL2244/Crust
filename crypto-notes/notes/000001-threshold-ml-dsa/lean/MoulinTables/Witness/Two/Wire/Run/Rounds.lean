import MoulinTables.Witness.Two.Wire.Run.Late

/-! # Lists are served alike on messages: the answer and the later requests -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical Book
open MoulinCores (Chal)
open Honest (Guide Ext parties)
open MoulinCores.Wire.Witness.Run (Joint)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {key : Key} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {V₀ : Vault p}
  {e : Name → Vec 5 Fq}

section Acts
variable {B : Book p} {F : Finset p.Party} {k : Public} {j : p.Party} {n : Name} {o : Open p} {toss : Toss} {more : ℕ}
theorem ask_no (h : ∀ r, B.records n = some r → ¬ (r.asked < r.ready.length ∧ ¬ r.passed)) : B.act C F Q k (.ask n) = pure (none, B) := by
  rw [Book.act]
  cases hr : B.records n with
  | none => rfl
  | some r =>
    simp only [Option.elim_some]; split; swap; · rfl
    next x c hx hc => exact if_pos (by_contra fun z => h r hr ⟨(List.getElem?_eq_some_iff.1 hc).1, z⟩)
theorem ask_yes {r x c} (hr : B.records n = some r) (hx : r.list.positions[r.asked]? = some x) (hc : r.ready[r.asked]? = some c) (hp : ¬ r.passed) :
    B.act C F Q k (.ask n) = (fun z => (some z, { B.note n { r with asked := r.asked + 1, passed := z.2.isSome } with
      passed := if z.2.isSome then insert x.attempt B.passed else B.passed })) <$> vault (.answer x.attempt c) := by
  simp only [Book.act, hr, hx, hc, Option.elim_some]; exact if_neg hp
def Steps (o : Open p) (more : ℕ) : Prop := o.sent + more ≤ o.view.list.positions.length ∧ 0 < more
theorem step_no (h : ∀ o, B.lists j n = some o → ¬ Steps o more) : B.act C F Q k (.step j n toss more) = pure (none, B) := by
  rw [Book.act]
  cases ho : B.lists j n with
  | none => rfl
  | some o => exact if_neg (h o ho)
/-- The book after a later request with the challenges `chals`. -/
def filed (C : Finset p.Party) (B : Book p) (j : p.Party) (n : Name) (o : Open p) (toss : Toss) (more : ℕ) (chals : List Chal) : Book p :=
  let B' := B.send j n ⟨next o toss more, o.sent + more⟩
  (B'.records n).elim B' fun r => if B'.Agreed C (next o toss more) ∧ (next o toss more).toss = r.toss then
    B'.note n { r with ready := r.ready ++ chals } else B'
/-- A later request, after its picks. -/
def afterPicks (C : Finset p.Party) (B : Book p) (j : p.Party) (n : Name) (o : Open p) (toss : Toss) (more : ℕ) (picks : List (Option Chal)) :
    Option Unit × Book p :=
  if none ∈ picks then (none, B.leave j n fun _ => False) else (some (), filed C B j n o toss more (picks.filterMap id))
theorem step_yes (ho : B.lists j n = some o) (c : Steps o more) : B.act C F Q k (.step j n toss more) =
    (List.range' o.sent more).mapM (pick k o.view.list (next o toss more).toss) >>= fun picks => pure (afterPicks C B j n o toss more picks) := by
  rw [Book.act, ho]
  refine (if_pos c).trans (congrArg _ (funext fun picks => ?_))
  by_cases b : none ∈ picks
  · rw [afterPicks, if_pos b, if_pos b]
  · rw [afterPicks, if_neg b, if_neg b]; rfl
theorem filed_eq {chals} : ∃ ρ, filed C B j n o toss more chals = { B.send j n ⟨next o toss more, o.sent + more⟩ with records := ρ } ∧
    ∀ m, ρ m = none ↔ B.records m = none := by
  simp only [filed]
  cases hr : (B.send j n ⟨next o toss more, o.sent + more⟩).records n with
  | none => exact ⟨_, rfl, fun _ => .rfl⟩
  | some r =>
    simp only [Option.elim_some]; split_ifs
    · refine ⟨_, rfl, fun m => ?_⟩
      rw [update_apply]; split_ifs with u
      exacts [by subst u; exact iff_of_false nofun (by rw [show B.records m = _ from hr]; nofun), .rfl]
    · exact ⟨_, rfl, fun _ => .rfl⟩
end Acts
theorem wide_lock {B l} (wide : Wide C C' g B) (v : View p) (hv : v ∈ B.called l) (i : Fin 16) (hi : Released v i) (h : #v.list.signers = p.T) : 2 ^ 21 ≤ size (centred (decode (R := R) C v.list.signers
    fun j => lockAt g v i j (keyOf g C C' (attemptAt v i) j true) - lockAt g v i j (wrong C C' g (attemptAt v i) j))) := by
  unfold lockAt keyOf
  exact wide l v hv i hi h
theorem picks_eq {W : Desk R} (hW : W.book.key = some key.pub) (v : View p) :
    W.picks (.step v) = (List.range v.steps.sum).mapM fun i => (·.getD 0) <$> pick key.pub v.list v.toss i := by rw [Desk.picks, hW]; rfl

variable (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f)
include hp hR hC hf
theorem alike_ask (pan : ∀ a, R.panel a ⊆ p.preparers) (short : size key.2.1 ≤ 4)
    (tame : ∀ a, size (centred (e a + (V₀.attempts a).mask)) < 2 ^ 20 - 196) (n) :
    AlikeIf H g key C C' Q V₀ e (Wide C C' g) (.ask n) := alike_if fun T ρ π nm cm sh t wide => by
  have k : T.book.key = _ := t.keyed
  obtain ⟨G, hG⟩ := exists_ext ({ V₀ with shifts := sh } : Vault p)
  have tG := t.told G hG
  rw [clerk]
  by_cases c : ∃ r, T.book.records n = some r ∧ r.asked < r.ready.length ∧ ¬ r.passed
  · obtain ⟨r, hr, c⟩ := c
    have y := tG.records n r hr
    have w := y.good _ c.1
    rw [hr, Option.filter_some, if_pos (by simpa using c)]
    dsimp only
    generalize T.views n r.asked = v at w ⊢
    obtain ⟨rn, va, -, fits⟩ := tG.sound.records n r hr
    obtain ⟨j, hj, -, hj'⟩ := common hp hf.le va va
    have hj : j ∈ v.list.signers \ C := mem_sdiff.2 ⟨w.list ▸ hj, fun x => hj' (hC x)⟩
    have hd := tG.heard w.agreed hj
    have fit : Fit (chalOf H key G v r.asked) := fits _ (List.mem_of_getElem? w.ready)
    have ne : v.steps ≠ [] := fun x => by have := w.released.2; simp [x] at this
    have lp : r.asked < v.list.positions.length := w.list ▸ w.inside
    have i16 : (Fin.ofNat 16 r.asked).val = r.asked := Nat.mod_eq_of_lt (lp.trans_le (w.list ▸ va.short))
    have at' (m) (hm : m < v.list.positions.length) : At r.list (attemptAt v m) m :=
      ⟨v.list.positions[m], by rw [← w.list]; exact List.getElem?_eq_getElem hm, by simp [attemptAt, List.getD, hm]⟩
    obtain ⟨x, hx, xa⟩ := at' _ lp
    obtain ⟨keys, k₁, k₂, op⟩ := law_opens hp hR hC hf hd ne Q tG.stored (i := .ofNat 16 r.asked) (i16.symm ▸ w.released)
      (by rw [i16, ← xa]; exact y.committed x (List.mem_of_getElem? hx)) (pan _)
      (fun l hl => by rw [w.list, rn]; exact y.gate (List.ne_nil_of_length_pos (by omega)) l (w.list ▸ hl))
      (fun m hm l => by rw [y.keys m (i16 ▸ hm) _ (at' m (by omega)) l, decide_eq_false fun z => c.2 z.1])
      (⟨{ T.book with records := ρ, passed := π }, nm, cm⟩, { V₀ with shifts := sh })
    simp only [i16] at k₁ k₂ op
    rw [lawWith_seq, op, PMF.pure_bind, law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), ask_yes hr hx w.ready c.2]
    simp only [lawWith_map, vault, lawWith_call, heard, told, Honest.beside, Vault.answer, pure, PMF.pure_map, xa,
      leftInverse_invFun residues_injective _]
    generalize ha : attemptAt v r.asked = a at *
    set z := (V₀.attempts a).mask + scale (chalOf H key G v r.asked) (modq key.2.1) with hz
    have sz : size (centred (z + e a)) < 2 ^ 20 := by
      have a₁ := size_add (e a + (V₀.attempts a).mask) (scale (chalOf H key G v r.asked) (modq key.2.1))
      have b := size_centred_scale (w := 49) fit.2.2 (modq key.2.1)
      have d := size_centred_modq key.2.1
      have := tame a
      rw [show z + e a = _ by rw [hz, add_comm, ← add_assoc]]
      omega
    have tw (b : Bool) := t.twin.change (B' := { T.book.note n { r with asked := r.asked + 1, passed := b } with
        passed := if b then insert a T.book.passed else T.book.passed }) (ρ' := ρ) (π' := π) rfl rfl fun m => by
      show _ ↔ (T.book.note _ _).records m = none
      rw [note_records]; split_ifs with u; exacts [by simp [u, t.twin.records n |>.not.2 (by simp [hr])], t.twin.records m]
    by_cases b : (V₀.attempts a).Passes (arc p.row p.digit ((V₀.attempts a).value (chalOf H key G v r.asked)))
    · simp only [b, decide_true] at k₁
      have d : decode (R := R) C v.list.signers (fun j => lockAt g v (.ofNat 16 r.asked) j (keyOf g C C' a j true) -
          lockAt g v (.ofNat 16 r.asked) j (keys true j)) = 0 := by
        rw [decode_congr (Z' := fun _ => 0) fun j _ => by rw [k₁ j, sub_self]]
        funext i; simp [decode]
      simp only [d, add_zero, if_pos b, decide_eq_true (show Clerk.Short _ from sz), if_true, modq_scale]
      exact Joint.pure ⟨rfl, rfl, rfl, tw true, rfl, k, t.drawn, fun G' h' => (t.told G' h').ask hr c.2 ⟨x, hx, xa⟩ true k₁ rfl⟩
    · simp only [b, decide_false] at k₁
      have d : 2 ^ 21 ≤ size (centred (decode (R := R) C v.list.signers fun j => lockAt g v (.ofNat 16 r.asked) j (keyOf g C C' a j true) -
          lockAt g v (.ofNat 16 r.asked) j (keys true j))) := by
        have := wide_lock wide v (w.agreed j hj) (.ofNat 16 r.asked) (i16.symm ▸ w.released) hd.size
        rw [i16, ha] at this
        rwa [funext (k₂ b)]
      have s : ¬ Clerk.Short (z + decode (R := R) C v.list.signers (fun j => lockAt g v (.ofNat 16 r.asked) j (keyOf g C C' a j true) -
          lockAt g v (.ofNat 16 r.asked) j (keys true j)) + e a) := fun s => by
        generalize decode (R := R) C v.list.signers _ = J at s d
        have := size_sub (z + J + e a) (z + e a)
        rw [show z + J + e a - (z + e a) = J by abel] at this
        unfold Clerk.Short at s
        omega
      simp only [if_neg b, decide_eq_false s, Bool.false_eq_true, if_false]
      exact Joint.pure ⟨rfl, rfl, rfl, tw false, rfl, k, t.drawn, fun G' h' => (t.told G' h').ask hr c.2 ⟨x, hx, xa⟩ false k₁ rfl⟩
  · have no := ask_no (C := C) (F := ∅) (Q := Q) (k := key.pub) fun r hr x => c ⟨r, hr, x⟩
    rw [show (T.book.records n).filter _ = none from Option.filter_eq_none_iff.2 fun r hr x => c ⟨r, hr, by simpa using x⟩]
    dsimp only
    rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), no, lawWith_pure, lawWith_pure, PMF.pure_map]
    exact Joint.pure ⟨rfl, t⟩

theorem alike_step (j n toss more) : Alike H g key C C' Q V₀ e (.step j n toss more) := alike_of fun T ρ π nm cm sh t => by
  have k : T.book.key = _ := t.keyed
  rw [clerk, lawWith_seq, wire_call H g key C C' Q (.step j n toss more) _ _ trivial, PMF.bind_bind, step_act (by exact k)]
  by_cases c : ∃ o, T.book.lists j n = some o ∧ Steps o more
  swap
  · have no {B : Book p} {F} (h : B.lists = T.book.lists) : B.act C F Q key.pub (.step j n toss more) = pure (none, B) :=
      step_no fun o ho x => c ⟨o, h ▸ ho, x⟩
    rw [no rfl, no (by rfl)]
    simp only [lawWith_pure, PMF.pure_bind, Desk.note, Option.elim_none]
    rw [lawWith_seq, law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (by rfl), step_act (by exact k), no (by rfl), lawWith_pure, PMF.pure_map, PMF.pure_bind, lawWith_pure]
    exact Joint.pure ⟨rfl, t⟩
  obtain ⟨o, ho, c⟩ := c
  have yes {B : Book p} {F} (h : B.lists = T.book.lists) := step_yes (C := C) (Q := Q) (F := F) (k := key.pub) (toss := toss) (B := B) (h ▸ ho) c
  rw [yes rfl, yes (by rfl), lawWith_seq, lawWith_seq, law_picks plain_beside, law_picks plain_faint, PMF.bind_bind]
  refine joint_bind ?_
  rintro ⟨picks, V⟩ ha
  obtain ⟨gr, pk, again⟩ := picked_facts _ _ _ _ _ ha
  have dr := picked_drawn _ _ _ (fun i hi => by have := c.1; simp at hi; omega) _ _ ha
  have sec : V = { V₀ with shifts := V.shifts } := gr.1
  generalize V.shifts = sh' at sec
  subst sec
  have copy (T' : Tally R) (hT : T'.book = T.book) (r) (W : Desk R) (hW : W.book.key = T.book.key) :
      lawWith (wire H g key C C' Q) (mirror C Q T' (0, none) (.step j n toss more) r) (W, { V₀ with shifts := sh' }) =
      .pure (((afterPicks C T.book j n o toss more picks).1, { T' with book := (afterPicks C T.book j n o toss more picks).2 }), W,
        { V₀ with shifts := sh' }) := by
    rw [law_mirror _ _ _ _ _ _ _ _ _ _ _ _ (hW.trans (by rw [hT])), hT, step_act k, yes rfl, lawWith_seq, law_picks (plain_heard _), again _ (.refl _),
      PMF.pure_bind, lawWith_pure, PMF.pure_map]
  have old (G) (hG : Ext G ({ V₀ with shifts := sh' } : Vault p)) := t.told G (gr.ext hG)
  simp only [lawWith_pure, PMF.pure_bind]
  by_cases bad : none ∈ picks
  · simp only [afterPicks, if_pos bad, Desk.note, Option.elim_none, PMF.pure_bind] at copy ⊢
    rw [lawWith_seq, copy (T.add j none) rfl _ _ rfl, PMF.pure_bind, lawWith_pure]
    exact Joint.pure ⟨rfl, rfl, rfl, t.twin.change rfl rfl t.twin.records, rfl, k, t.drawn.grow (fun _ _ _ => leave_lists _) gr,
      fun G h => (old G h).same ((old G h).sound.close ..) ((old G h).views.leave ..) rfl rfl rfl (fun _ _ _ => leave_lists _) rfl⟩
  have ch (G) (hG : Ext G ({ V₀ with shifts := sh' } : Vault p)) :
      picks.filterMap id = (List.range' o.sent more).map (chalOf H key G (next o toss more)) ∧
      ∀ i ∈ List.range' o.sent more, pickOf H key G o.view.list (next o toss more).toss i ≠ none := by
    have := pk G hG
    dsimp only at this
    rw [this] at bad ⊢
    exact ⟨filterMap_pickOf (v := next o toss more) bad, fun i hi x => bad (List.mem_map.2 ⟨i, hi, x⟩)⟩
  obtain ⟨G, hG⟩ := exists_ext ({ V₀ with shifts := sh' } : Vault p)
  obtain ⟨-, os, -⟩ := (old G hG).views.opened j n o ho
  have oi := ((old G hG).sound.lists j n o ho).1
  have all (i) (hi : i < o.sent + more) : i < o.view.list.positions.length ∧ sh' ((next o toss more).toss, o.view.list, i) ≠ none := by
    refine ⟨hi.trans_le c.1, ?_⟩
    by_cases x : i < o.sent
    · have : o.view.steps ≠ [] := fun z => by simp [os, z] at x
      simpa [next, this] using ((t.drawn.grow (fun _ _ _ => id) gr) j n o ho i x).2
    · exact dr i (by simp; omega)
  have tot : (next o toss more).steps.sum = o.sent + more := by simp [next, os]
  have je (G') (h : Ext G' ({ V₀ with shifts := sh' } : Vault p)) : jobOf R H key G V₀ (next o toss more) = jobOf R H key G' V₀ (next o toss more) :=
    job_congr (List.map_congr_left fun i hi => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (all i (tot ▸ List.mem_range.1 hi)).2
      simp only [chalOf, pickOf]
      rw [show G ((next o toss more).toss, (next o toss more).list, i) = y from hG _ _ hy,
        show G' ((next o toss more).toss, (next o toss more).list, i) = y from h _ _ hy])
  simp only [afterPicks, if_neg bad] at copy ⊢
  obtain ⟨ρ₁, e₁, n₁⟩ := filed_eq (C := C) (B := T.book) (j := j) (n := n) (o := o) (toss := toss) (more := more) (chals := picks.filterMap id)
  obtain ⟨ρ₂, e₂, n₂⟩ := filed_eq (C := C) (B := { T.book with records := ρ, passed := π }) (j := j) (n := n) (o := o) (toss := toss) (more := more)
    (chals := picks.filterMap id)
  have tw := t.twin.change (B' := filed C T.book j n o toss more (picks.filterMap id)) (ρ' := ρ₂) (π' := π) (by rw [e₁]; rfl) (by rw [e₁]; rfl)
    fun m => by rw [n₂, e₁]; exact (t.twin.records m).trans (n₁ m).symm
  have kf : (filed C T.book j n o toss more (picks.filterMap id)).key = some key.pub := by rw [e₁]; exact k
  have e₃ : filed C { T.book with records := ρ, passed := π } j n o toss more (picks.filterMap id) =
      { filed C T.book j n o toss more (picks.filterMap id) with records := ρ₂, passed := π } := by rw [e₂, e₁]; rfl
  have lf : (filed C T.book j n o toss more (picks.filterMap id)).lists = (T.book.send j n ⟨next o toss more, o.sent + more⟩).lists := by rw [e₁]
  rw [e₃]
  have lj : (filed C T.book j n o toss more (picks.filterMap id)).lists j n = some ⟨next o toss more, o.sent + more⟩ := by
    rw [lf, send_lists, if_pos ⟨rfl, rfl⟩]
  simp only [Desk.note, lj, Option.map_some, Option.elim_some]
  rw [picks_eq (by exact kf), law_again plain_faint hG _ fun i hi => (all i (tot ▸ List.mem_range.1 hi)).2, PMF.pure_map, PMF.pure_bind]
  erw [mailed_eq (g := g) (H := H) (C' := C') (V₀ := V₀) (G := G) tw kf sh' j (.step (next o toss more)) (next o toss more)]
  rw [lawWith_seq, copy (T.add j _) rfl _ _ (by exact kf.trans k.symm), PMF.pure_bind, lawWith_pure]
  refine Joint.pure ⟨rfl, rfl, rfl, tw, ?_, kf, fun i m u x => ?_, fun G' h' => ?_⟩
  · simp only [Tally.noteView]; split_ifs <;> rfl
  · rw [lf, send_lists] at x
    split_ifs at x
    exacts [Option.some.inj x ▸ all, (t.drawn.grow (fun _ _ _ => id) gr) i m u x]
  · simp only [Tally.noteView, show (next o toss more).list.coin = n from oi, je G' h']
    by_cases a : ∃ r, T.book.records n = some r ∧ (T.book.send j n ⟨next o toss more, o.sent + more⟩).Agreed C (next o toss more) ∧
        (next o toss more).toss = r.toss
    · obtain ⟨r, hr, a⟩ := a
      have f : filed C T.book j n o toss more (picks.filterMap id) = (T.book.send j n ⟨next o toss more, o.sent + more⟩).note n
          { r with ready := r.ready ++ (List.range' o.sent more).map (chalOf H key G' (next o toss more)) } := by
        simp only [filed, show (T.book.send j n _).records n = some r from hr, Option.elim_some, if_pos a, (ch G' h').1]
      rw [f, if_pos ⟨a.1, _, (note_records ..).trans (if_pos rfl), a.2⟩]
      exact (old G' h').agreed ho c.2 hp hR hC hf c.1 hr a.1 a.2 (ch G' h').2
        (T₁ := { T.add j (some (stepMsg H g key G' V₀ C C' j (next o toss more))) with book := _ }) rfl rfl
    · have f : filed C T.book j n o toss more (picks.filterMap id) = T.book.send j n ⟨next o toss more, o.sent + more⟩ := by
        simp only [filed]
        cases hr : (T.book.send j n ⟨next o toss more, o.sent + more⟩).records n with
        | none => rfl
        | some r => exact if_neg fun z => a ⟨r, hr, z⟩
      rw [f, if_neg fun ⟨x, r, y, z⟩ => a ⟨r, y, x, z⟩]
      exact (old G' h').step ho c.2 (fun r hr z => a ⟨r, hr, z⟩) rfl

end MoulinTables.Two.Wire.Witness
