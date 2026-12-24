import LargeTables.Proof.Wire.Ends.Relay.Asks
import LargeTables.Proof.Wire.Ends.Relay.Twins
import LargeTables.Proof.Wire.Ends.StrictlyFresh

/-! # The release on both sides -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares Position)
open MoulinCores (Chal)
open LargeTables.Wire.Ends.Laws (afterRelease step_release)
open LargeTables.Signer.Using (baseOf tossed exists_common send_called)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
  {s : State R} {B : Rec R} {N : Mem R} {M : Notes R} {ρ : Name → Option (Record p)} {j : p.Party} {n : Name} {numbers : List Long} {count : ℕ} {o : Open p}

section Facts
variable (F : Fine (R := R) C C') (i : Inv g C C' key s B) (e : s.desk.book.next j n numbers count = some o)
  (a : B.Allows C (.send j (.release o.view) (s.listJob key o.view.list) o.chals)) {toss : Name → Option p.Toss} (h : Recs C B toss ρ)
include i e
theorem next_facts : o.view.list.coin = n ∧ j ∈ o.view.list.signers \ C ∧ Signer.Using.Valid o.view.list ∧ numbered o.view ∈ s.desk.book.called j ∧
    before o.view ∈ s.desk.book.called j ∧ o.view.toss ≠ none ∧ o.view.counts ≠ [] ∧ s.desk.book.key ≠ none ∧ o.chals.length = o.view.list.positions.length ∧
    ∀ u ∈ s.desk.book.called j, u.list = o.view.list → u.counts ≠ [] → u.sent ≤ o.view.counts.dropLast.sum := by
  obtain ⟨o₀, t, ho, ht, l, ch, c⟩ := i.1.loc.next_later e
  obtain ⟨oc, oi, -⟩ := i.1.loc.opened j n o₀ ho
  obtain ⟨c₁, c₂, c₃, -, -, -, c₇⟩ := i.1.loc.called j _ oc
  have ne : o.view.counts ≠ [] := by simp [c]
  refine ⟨l.list ▸ oi, l.list ▸ mem_sdiff.2 ⟨c₁, c₂⟩, l.list ▸ c₃, by rw [numbered, l.list, l.toss]; exact c₇ t ht, (l.form.2 ne).2.2.2 ▸ oc, by simp [l.toss], ne,
    (i.1.of_named (i.1.called_named oc _ List.mem_cons_self)).2.2, by rw [ch, l.list]; exact (i.1.picks.2 j n o₀ t ho ht).1, fun u hu x y => ?_⟩
  obtain ⟨-, b, d⟩ := l.chain u hu (by rw [x, l.list])
  obtain ⟨w, hw⟩ := (b y).1
  have lt := d ne
  rw [View.sent, ← hw, List.dropLast_append_of_ne_nil (by rintro rfl; simp [← hw] at lt), List.sum_append]
  exact Nat.le_add_right ..
theorem last_iff : B.Last C (.release o.view) o.view.list.signers j ↔ (s.desk.book.send j n o).Agreed C o.view := by
  have ne := (next_facts i e).2.2.2.2.2.2.1
  refine ⟨fun x l hl => (send_called ..).2 ?_, fun x l hl => ?_⟩
  · by_cases z : l = j
    exacts [.inl ⟨z, rfl⟩, .inr ((i.2.releases l _).1 (x (mem_erase.2 ⟨z, hl⟩))).1]
  · exact (i.2.releases l _).2 ⟨((send_called ..).1 (x l (mem_of_mem_erase hl))).resolve_left fun z => ne_of_mem_erase hl z.1, ne⟩
/-- A complete step 2 on this list is that of the view. -/
theorem number_one {u} (d : Done C B (.number u)) (x : u.list = o.view.list) : u = numbered o.view := by
  obtain ⟨-, f₂, -, f₄, -, f₆, -⟩ := next_facts i e
  have := (i.2.numbers j u).1 (d.1 (show j ∈ u.list.signers \ C from x ▸ f₂))
  exact i.1.loc.number_eq this.1 f₄ x this.2 ⟨f₆, rfl⟩
include F a in
theorem ends_of (l : B.Last C (.release o.view) o.view.list.signers j) (t : True' B o.view) {r : Record p} (hl : r.list = o.view.list)
    (op : ∀ u ∈ B.opened, Done C B (.number u)) : Ends C B j (s.listJob key o.view.list) o.chals o.view r := by
  obtain ⟨-, f₂, f₃, f₄, f₅, -, ne, -, -, f₉⟩ := next_facts i e
  refine ⟨a, l, t, hl, (Always.base_eq i f₄ :), f₃.2.2.1.trans (by unfold Profile.most; split_ifs <;> omega), fun u x d => ?_, fun z => ?_,
    fun u hu x => number_one i e (op u hu) x⟩
  · have := (i.2.releases j u).1 (d.1 (show j ∈ u.list.signers \ C from x ▸ f₂))
    exact f₉ u this.1 x this.2
  · have b : before o.view = { o.view with counts := o.view.counts.dropLast } := if_neg (by omega)
    have bn : (before o.view).counts ≠ [] := by rw [b]; exact List.ne_nil_of_length_pos (by simp; omega)
    have w (k) (hk : k ∈ o.view.list.signers \ C) : k ∈ B.who (.release (before o.view)) := by
      refine (i.2.releases k _).2 ⟨?_, bn⟩
      by_cases q : k = j
      · exact q ▸ f₅
      · exact ((i.1.loc.form k _ ((i.2.releases k _).1 (l (mem_erase.2 ⟨q, hk⟩))).1).2.2 ne).2.2.2.2
    exact ⟨fun k hk => w k (by rwa [b] at hk), ne_empty_of_mem (w j f₂)⟩
include F a h in
/-- The guard of the ideal book is the last message on a true view. -/
theorem readies {r} (hr : ρ n = some r) (z : Readies C s.desk.book j n o r) : B.Last C (.release o.view) o.view.list.signers j ∧ True' B o.view := by
  obtain ⟨f₁, f₂, f₃, f₄, -, -, ne, -, len, -⟩ := next_facts i e
  obtain ⟨J, k⟩ := h.known n r hr
  have l := (last_iff i e).2 z.1
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 k.done.2
  obtain ⟨w, w₁, w₂, w₃⟩ := exists_common F.ok ((card_le_card F.sub).trans F.card.le) (i.1.loc.called q _ ((i.2.lists q _).1 hq)).2.2.1 f₃
  have cw : ∃ u ∈ s.desk.book.called w, u.list = o.view.list := by
    by_cases x : w = j
    exacts [⟨numbered o.view, x ▸ f₄, rfl⟩, ⟨_, ((i.2.releases w _).1 (l (mem_erase.2 ⟨x, mem_sdiff.2 ⟨w₂, w₃⟩⟩))).1, rfl⟩]
  obtain ⟨u, hu, ul⟩ := cw
  have hl : r.list = o.view.list := (i.1.loc.once w _ ((i.2.lists w _).1 (k.done.1 (mem_sdiff.2 ⟨w₁, w₃⟩))) u hu (by rw [ul, f₁]; exact k.coin)).trans ul
  have op := k.true.1 z.2.1
  have d := (h.opens _ op).1
  have nu := number_one i e d hl
  have jb : B.jobs (.number (numbered o.view)) = some (s.listJob key o.view.list, o.chals) := a.2.2.2.2.2.2.2.2.2.1
  refine ⟨l, nu ▸ op, _, jb, ?_⟩
  rw [z.2.2, k.numbers _ _ d (nu ▸ jb), List.map_snd_zip (by simp [Job.numbers])]
include F a h in
theorem readied (l : B.Last C (.release o.view) o.view.list.signers j) (t : True' B o.view) : ∃ r, ρ n = some r ∧ Readies C s.desk.book j n o r ∧
    Ends C B j (s.listJob key o.view.list) o.chals o.view r ∧ Known C B toss o.view.list.coin r (s.listJob key o.view.list) ∧
    r.numbers = o.chals.zip ((s.listJob key o.view.list).numbers o.chals) := by
  obtain ⟨f₁, f₂, -, f₄, -⟩ := next_facts i e
  obtain ⟨d, -, J', b, tc⟩ := h.opens _ t.1
  have dl : Done C B (.list o.view.list) := by
    have w (k) (hk : k ∈ o.view.list.signers \ C) : k ∈ B.who (.list o.view.list) :=
      (i.2.lists k _).2 (i.1.loc.called k _ ((i.2.numbers k _).1 (d.1 hk)).1).2.2.2.1
    exact ⟨w, ne_empty_of_mem (w j f₂)⟩
  obtain ⟨r, hr, hl⟩ := h.complete _ dl
  have en := ends_of F i e a l t hl fun u hu => (h.opens u hu).1
  obtain ⟨J, k⟩ := h.known _ r hr
  obtain rfl : s.listJob key o.view.list = J := Option.some.inj (en.base.symm.trans (hl ▸ k.base))
  obtain rfl : s.listJob key o.view.list = J' := Option.some.inj (en.base.symm.trans b)
  have nu : tossed r.list r.toss = numbered o.view := by rw [k.toss.1, hl, numbered, show o.view.toss = _ from tc]
  have num := k.numbers r.toss _ (nu ▸ d) (nu ▸ en.job)
  exact ⟨r, f₁ ▸ hr, ⟨(last_iff i e).1 l, k.true.2 (nu ▸ t.1), by rw [num, List.map_snd_zip (by simp [Job.numbers])]; exact en.numbers⟩, en, k, num⟩
include F a h in
/-- The ideal side up to the asks. -/
theorem ideal_side (T : Tbl R) {L : Prop} (hL : L ↔ B.Last C (.release o.view) o.view.list.signers j) : ∃ ρ', Recs C (B.sent C j (.release o.view) (s.listJob key o.view.list) o.chals) toss ρ' ∧
    ∀ {α : Type} (f : (Fin 16 → Option (Option (Vec 5 Fq))) → Relay R α), lawWith (above g C Q ν key) (do
      let _ ← pass (.release j n numbers count)
      f (← each 16 fun k => if Released o.view k ∧ L then pass (.ask n) else pure none)) (T, swap s.desk.book ρ, vaultOf s) =
      lawWith (above g C Q ν key) (f (replies C B (s.listJob key o.view.list) o.chals j o.view)) (T, swap (released s.desk.book j n o) ρ', vaultOf s) := by
  obtain ⟨f₁, -, -, -, -, -, -, hk, len, -⟩ := next_facts i e
  have st := above_pure (g := g) (ν := ν) (key := key) (T := T) (V := vaultOf s) (step_release (C := C) (Q := Q) (B := swap s.desk.book ρ) hk e)
  rw [after_swap] at st
  by_cases z : B.Last C (.release o.view) o.view.list.signers j ∧ True' B o.view
  · obtain ⟨r, hr, rd, en, k, num⟩ := readied F i e a h z.1 z.2
    subst f₁
    refine ⟨_, h.shows en hr, fun f => ?_⟩
    rw [hr, Option.elim, if_pos rd] at st
    rw [lawWith_seq, st, PMF.pure_bind, lawWith_seq]
    exact (congrArg (PMF.bind · _) (asks_shown en k num len (by rwa [released_key]) ρ T (hL.2 z.1))).trans (PMF.pure_bind ..)
  · obtain ⟨ns, rc⟩ := h.silent a z
    refine ⟨ρ, rc, fun f => ?_⟩
    have same : ((ρ n).elim ρ fun r => if Readies C s.desk.book j n o r then update ρ n (some { r with ready := o.view.sent }) else ρ) = ρ := by
      cases hr : ρ n with
      | none => rfl
      | some r => exact if_neg fun x => z (readies F i e a h hr x)
    rw [same] at st
    rw [lawWith_seq, st, PMF.pure_bind, lawWith_seq]
    refine (congrArg (PMF.bind · _) (asks_silent (K := swap (released s.desk.book j n o) ρ) (fun r hr => (h.known n r hr).elim fun _ k => k.asked) _ T _)).trans
      ((PMF.pure_bind ..).trans ?_)
    exact congrArg (fun y => lawWith _ (f y) _) (funext fun k => (if_neg (ns k)).symm)
end Facts

variable (F : Fine (R := R) C C') (i : Inv g C C' key s B) (t : Tied C s B N M ρ) {S : Side R} {T : Cells R} {T' : Tbl R} (c : Same T T')
include F i t c
/-- The message of a release. -/
theorem send_release (e : s.desk.book.next j n numbers count = some o) (clr : j ∈ keepers o.view.list.signers → o.view.counts.length = 1 → (j, o.view) ∈ B.cleared) :
    Coupled (fun (a : (Option (Message R) × State R) × _) (b : (Option (Message R) × Notes R) × _) => a.1.1 = b.1.1 ∧ Near C (a.1.2, a.2) (b.1.2, b.2)) 1 0
      (lawWith (below C C') ((fun u => (some ⟨.release o.view, u⟩, s.onBook (still C Q s.desk.book (.release j n numbers count)))) <$>
        post (.send j (.release o.view) (s.listJob key o.view.list) o.chals)) ((B, N), S, T))
      (lawWith (above g C Q ν key) (do
        let _ ← pass (.release j n numbers count)
        tailRelease C C' (M.copy C Q (.release j n numbers count)) j o
          (← each 16 fun k => if Released o.view k ∧ M.Last C (.release o.view) o.view.list.signers j then pass (.ask n) else pure none))
        (T', swap s.desk.book ρ, vaultOf s)) := by
  have a := (Always.release_ok (Q := Q) i e clr).1
  obtain ⟨-, -, f₃, -, -, -, -, hk, -⟩ := next_facts i e
  obtain ⟨ρ', rc, law⟩ := ideal_side (Q := Q) (ν := ν) F i e a t.recs T' (L := M.Last C (.release o.view) o.view.list.signers j)
    (by rw [Notes.Last, t.alike.who]; rfl)
  obtain ⟨ρ₀, T₀, d⟩ := t.desk
  have bk : M.desk.book = swap s.desk.book ρ₀ := by rw [d]
  have cp : ∃ ρ₁, M.copy C Q (.release j n numbers count) = M.onBook (swap (released s.desk.book j n o) ρ₁) :=
    ⟨_, copy_eq (by rw [bk, step_release (C := C) (Q := Q) (B := swap s.desk.book ρ₀) hk e, after_swap]; rfl)⟩
  have st : ∃ ρ₂, still C Q s.desk.book (.release j n numbers count) = swap (released s.desk.book j n o) ρ₂ :=
    ⟨_, by rw [still, step_release hk e]; exact after_swap (K := s.desk.book) s.desk.book.records⟩
  obtain ⟨ρ₁, cp⟩ := cp; obtain ⟨ρ₂, st⟩ := st
  have s16 : o.view.sent ≤ 16 := a.2.2.2.2.2.2.1.trans (f₃.2.2.1.trans (by unfold Profile.most; split_ifs <;> omega))
  rw [law, cp, st, lawWith_map, below_send N a, PMF.map_comp, ← PMF.map_id (lawWith (above g C Q ν key) _ _)]
  refine Coupled.map ((twin_release (M := M.onBook (swap (released s.desk.book j n o) ρ₁)) ⟨t.alike.who, t.alike.sent, t.alike.shut, t.alike.opened, t.alike.set⟩
    ⟨?_, fun _ => ?_⟩ a.2.2.2.2.2.2.1 (fun _ => rfl) g Q ν key S T T' _ c).mono (fun x y ⟨z, sm, u⟩ => ?_) le_rfl le_rfl)
  · simp only [State.listJob, Notes.onBook, Desk.matrix, swap, released_key]
  · simp only [State.listJob, Notes.onBook, d]
  · refine ⟨z.message.symm, sm, by simp only [id, u]; rfl, ρ', by simp only [id, u]; rfl, z.alike, ?_, ⟨ρ₁, T₀, ?_⟩, z.shared.trans t.shared, z.named.trans t.named,
      fun b hb => ?_, z.toss ▸ rc⟩
    · refine z.passed.trans (Set.ext fun w => or_congr (by rw [← t.passed]; rfl) ⟨fun ⟨k, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨⟨k, h.1.1.2.trans_le s16⟩, h⟩⟩)
    · refine z.desk.trans ?_
      simp only [Notes.onBook, d]; rfl
    · have := t.sums b (by rwa [← released_committed (j := j) (n := n) (o := o)])
      refine (congrFun z.sums b).trans (this.trans ?_)
      simp only [State.commitJob, State.onBook, Desk.matrix, swap, released_key, comp_apply]

theorem turn_release (j n numbers count π) : Turns g C C' Q ν key (.move (.release j n numbers count π)) s B N M ρ S T T' := by
  obtain ⟨ρ₀, T₀, d⟩ := t.desk
  have nx : M.desk.book.next j n numbers count = s.desk.book.next j n numbers count := by rw [d]; rfl
  have near {B'} (t : Tied C s B' N M ρ) {S T T'} (c : Same T T') : Near C (s, (B', N), S, T) (M, T', swap s.desk.book ρ, vaultOf s) := ⟨c, rfl, ρ, rfl, t⟩
  simp only [Turns, outerTurn, outerMove, Notes.turn, Notes.move, nx]
  cases e : s.desk.book.next j n numbers count with
  | none => exact .pure ⟨rfl, near t c⟩
  | some o =>
    dsimp only [Option.elim]
    by_cases k : j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1
    · rw [if_pos k, if_pos k, lawWith_seq, lawWith_seq, below_post]
      simp only [leanO, board, if_pos (Always.test_ok i e π k), lawWith_map, PMF.map_comp, PMF.bind_map]
      refine bind_rel (twin_test t.alike o.view π g Q ν key S T T' _ c) ?_
      rintro ⟨r, S₁, T₁⟩ ⟨_, T₁', _⟩ ⟨rfl, c₁, rfl⟩
      have t' : Tied C s (B.after C (.test j o.view π) r) N M ρ := { t with alike := { t.alike with }, recs := t.recs.test .. }
      simp only [comp_apply]
      split_ifs with hr
      · exact send_release F ⟨i.1, Always.follows_test i.2 ..⟩ t' c₁ e fun _ _ => .inr ⟨hr, rfl⟩
      · exact .pure ⟨rfl, near t' c₁⟩
    · rw [if_neg k, if_neg k, pure_bind, pure_bind, if_pos trivial, if_pos trivial]
      exact send_release F i t c e fun a b => (k ⟨a, b⟩).elim

end LargeTables.Wire.Ends.Relay
