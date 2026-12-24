import Refine.Freshet.Proof.Carry.Met.Kept
/-! # The whole run of the reduction keeps its marks tied to the tables -/
noncomputable section
namespace Refine.Freshet.Whole.Met
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
variable [Lock] {Y : Setting}
variable {S S' : Seen Y} {t : Kept Y} {κ : Fin Y.U} {l : Party Y} {a : Rho × Mat} {k : Pairs Y} {g : Group} {R : Fresh Y}

theorem deals_early {x : Joined} (f : Formed κ (.joined x)) (req) : Goes a k (deals g κ l R t x req) S (Early t κ) := by
  unfold deals
  dsimp only
  split
  · exact .pure (.plain trivial)
  refine .skip fun o _ _ => ?_
  split
  swap; · exact .pure (.plain trivial)
  refine .skip fun _ _ _ => ?_
  split
  · exact .pure (.plain trivial)
  · exact .pure ⟨f, rfl, rfl, rfl⟩
theorem takes_early (ok : Y.Ok) (hg : g.s = Y.s) {x : Dealt} (f : Formed κ (.dealt x)) (c i front pc) :
    Goes a k (takes g κ l R t x c i front pc) S (Early t κ) := by
  have fy {O} : Formed κ (under g κ l R O (.dealt x) c).1 := step_formed ok O hg _ _ _ _ f
  unfold takes
  dsimp only
  split
  · exact .pure (.plain fy)
  refine .ite (fun _ => .skip fun _ _ _ => .skip fun _ _ _ => .ite (fun _ => .skip fun _ _ _ => .skip fun _ _ _ => ?_) fun _ => ?_)
    fun _ => .ite (fun _ => .skip fun _ _ _ => .pure ⟨f, rfl, rfl, rfl⟩) fun _ => .pure (.plain fy)
  all_goals exact .pure ⟨fy, rfl, rfl, rfl⟩
theorem shows_early {x : DealEchoed} (f : Formed κ (.echoed x)) (c tags) : Goes a k (shows g κ l R t x c tags) S (Early t κ) := by
  unfold shows
  split
  · exact .pure (.plain trivial)
  rename_i z _ e
  exact .skip fun _ _ _ => .skip fun _ _ _ =>
    .pure ⟨(congrArg (fun x : DealEchoed => x.session.shape) (spares_earlier e)).trans f, rfl, rfl, rfl⟩
theorem serves_early (ok : Y.Ok) (hg : g.s = Y.s) {x : Local} (f : Formed κ x) (hx : (∀ y, x ≠ .opened y) ∧ ∀ τ h, x ≠ .voter τ h) (c) :
    Goes a k (serves g κ l R t x c) S (Early t κ) := by
  have fy : Formed κ (under g κ l R Y.O x c).1 := step_formed ok _ hg _ _ _ _ f
  unfold serves
  dsimp only
  split
  · cases forgedJoin ..; exacts [deals_early f _, .pure ⟨trivial, rfl, rfl, rfl⟩]
  · exact takes_early ok hg f _ _ _ _
  · exact .map (.any fun _ _ _ => .plain fy)
  · exact shows_early f _ _
  · exact .pure (.plain f)
  · exact .map (.any fun _ _ _ => .plain fy)
  · rename_i e
    rw [e] at fy
    exact .skip fun _ _ _ => .skip fun _ _ _ => .pure (.plain fy)
  · exact (hx.1 _ rfl).elim
  · exact (hx.2 _ _ rfl).elim
  · exact (hx.2 _ _ rfl).elim
  · exact (hx.2 _ _ rfl).elim
  · exact .pure (.plain fy)
theorem pass_marked {τ : Table} {h h' : Holding} {sent} (m : Marked S (.voter τ h) sent) {final : Bool} {view}
    (e : (if final then h.passFinal τ view else h.pass τ view) = .ok h') : Marked S (.voter τ h') sent := by
  cases final
  all_goals
    obtain ⟨_, -, e⟩ := Laying.bind_ok e
    split at e
    · obtain ⟨_, e', e⟩ := Laying.bind_ok e
      cases e
      first | exact m.mark (b := false) e' | exact m.mark (b := true) e'
    · cases e; exact m
omit [Lock] in
theorem pass_ok {τ : Table} {h h' : Holding} {final : Bool} {view p} (hp : τ.terms.place view = .ok p)
    (e : (if final then h.passFinal τ view else h.pass τ view) = .ok h') : ∃ f, mark (if final then h.second else h.first) p plain = .ok f ∧
      h' = if final then { h with second := f } else { h with first := f } := by
  cases final
  all_goals
    obtain ⟨_, -, e⟩ := Laying.bind_ok e
    rw [hp] at e
    obtain ⟨f, e', e⟩ := Laying.bind_ok e
    cases e
    exact ⟨f, e', rfl⟩
theorem passes_post (ok : Y.Ok) (hg : g.s = Y.s) {τ : Table} {h : Holding} (f : Formed κ (.voter τ h)) (m : Marked S (.voter τ h) (t.sent κ l))
    (b : Base t S) (final view) : Post t κ l (passes κ l t τ final view.val (under g κ l R Y.O (.voter τ h) (.pass final view))) S := by
  have fy : Formed κ (under g κ l R Y.O (.voter τ h) (.pass final view)).1 := step_formed ok _ hg _ _ _ _ f
  have my : Marked S (under g κ l R Y.O (.voter τ h) (.pass final view)).1 (t.sent κ l) :=
    next_fst (P := (Marked S · _)) m fun _ e => pass_marked m e
  unfold passes
  split
  swap; · exact .plain fy my b
  rename_i p w hp hw
  obtain ⟨h', e, ey⟩ : ∃ h', (if final then h.passFinal τ view.val else h.pass τ view.val) = .ok h' ∧
      (under g κ l R Y.O (.voter τ h) (.pass final view)).1 = .voter τ h' := by
    revert hw; rw [under, step]
    cases (if final then h.passFinal τ view.val else h.pass τ view.val) with
    | error => nofun
    | ok h' => exact fun _ => ⟨h', rfl, rfl⟩
  obtain ⟨marks, hm, rfl⟩ := pass_ok hp e
  split
  · refine ⟨fy, ?_, b, fun κ' l' ne => ?_⟩
    · simp only [plainly, update_self]
      rw [ey] at my ⊢
      exact my.send (by cases final <;> exact (mark_ok hm).2.1) (.inl rfl)
    · simp only [plainly]
      by_cases c : κ' = κ
      · subst c; rw [update_self, update_of_ne (ne.resolve_left (· rfl))]
      · rw [update_of_ne c]
  · rename_i c
    obtain ⟨u, hu, ne⟩ : ∃ u ∈ t.sent κ l final p, u ≠ ([], plain, []) := by simpa using c
    obtain ⟨old, was⟩ := m.voter hu
    have named := (was.resolve_left ne).named
    refine .meet b (.inr ?_)
    rcases old with q | q
    · exact .inl (q ▸ named)
    · rcases (mark_ok hm).1 with z | z <;> rw [q] at z <;> rw [z] at named
      exacts [.inl named, .inr named]
theorem serves_post (ok : Y.Ok) (hg : g.s = Y.s) {x : Local} (f : Formed κ x) (m : Marked S x (t.sent κ l)) (b : Base t S) (c) :
    Goes a k (serves g κ l R t x c) S (Post t κ l) := by
  by_cases hx : (∀ y, x ≠ .opened y) ∧ ∀ τ h, x ≠ .voter τ h
  · by_cases gone : x = .gone
    · subst gone
      cases c <;> exact .pure (.plain trivial .gone b)
    refine (serves_early ok hg f hx c).mono fun r S' gr ⟨f', s, u, v⟩ => ⟨f', s ▸ m.quiet ⟨gone, hx.2⟩ _, ?_, fun _ _ _ => by rw [s]⟩
    rw [Base, u, v]; exact b.mono gr
  cases x
  case opened x =>
    cases c
    case vouch req columns => exact vouches_post ok hg f m b req columns
    all_goals exact .pure (.plain f m b)
  case voter τ h =>
    cases c
    case notarize M => exact notarizes_post f m b _
    case finalize M x => exact finalizes_post ok f m b _ _
    case pass final view =>
      exact .pure (passes_post ok hg f m b final view)
    all_goals exact .pure (.plain f m b)
  all_goals exact (hx ⟨nofun, nofun⟩).elim

/-- The waiting processes have greeted, and each process of a session has its shape and its marks. -/
def Inv (t : Kept Y) (S : Seen Y) : Prop := (∀ e ∈ t.hall.pool, e.2 = .gone ∨ ∃ x, e.2 = .greeted x) ∧
  (∀ κ l, Formed κ (t.hall.proc κ l) ∧ Marked S (t.hall.proc κ l) (t.sent κ l)) ∧ Base t S
theorem Inv.mono (h : Inv t S) (gr : Grown S S') : Inv t S' := ⟨h.1, fun κ l => ⟨(h.2.1 κ l).1, (h.2.1 κ l).2.mono gr⟩, h.2.2.mono gr⟩
theorem Inv.put (h : Inv t S) {x : Local} {sent : Fin Y.U → Party Y → Sent} (f : Formed κ x) (m : Marked S x (sent κ l))
    (o : ∀ κ' l', κ' ≠ κ ∨ l' ≠ l → sent κ' l' = t.sent κ' l') (κ' l') :
    Formed κ' (update t.hall.proc κ (update (t.hall.proc κ) l x) κ' l') ∧
      Marked S (update t.hall.proc κ (update (t.hall.proc κ) l x) κ' l') (sent κ' l') := by
  by_cases c : κ' = κ
  · subst c
    rw [update_self]
    by_cases d : l' = l
    · subst d; rw [update_self]; exact ⟨f, m⟩
    · rw [update_of_ne d, o _ _ (.inr d)]; exact h.2.1 _ _
  · rw [update_of_ne c, o _ _ (.inl c)]; exact h.2.1 _ _
theorem Inv.relay (ok : Y.Ok) (h : Inv t S) (pub) (y : Move Y) : Goes a k (relay a pub y t) S fun r => Inv r.2 := by
  cases y with
  | point z => exact .ite (fun _ => .map (.any fun _ _ gr => h.mono gr)) fun _ => .pure h
  | parcel κ i l pc =>
    rw [Whole.relay]; split
    · exact .ite (fun _ => .skip fun _ _ g₁ => .skip fun _ _ g₂ => .pure (h.mono (g₁.trans g₂))) fun _ => .pure h
    · exact .pure h
  | enrol keys =>
    refine .pure ?_
    split
    · split <;> exact h
    · exact h
  | sign i b => exact .ite (fun _ => .map (.any fun _ _ gr => h.mono gr)) fun _ => .pure h
  | guess x => exact .pure h
  | ask κ l c =>
    rw [Whole.relay]; split
    swap; · exact .pure h
    rename_i m _
    refine .ite (fun _ => .pure h) fun _ => .skip fun R S₁ g₁ => ?_
    replace h := h.mono g₁
    suffices key : Goes a k (serves (Y.group m a) κ l R t (t.hall.enter id .idle .gone κ l c) c) S₁ fun r S₂ => ∀ notes signed,
        Inv { r.2.2.2.2 with hall := t.hall.leave id .gone κ l r.1 c, notes := notes, signed := signed } S₂ from
      .bind (key.mono fun r S₂ g₂ hr => .ite (fun _ => .pure (h.mono g₂)) fun _ => .map (.any fun _ _ g₃ => (hr _ _).mono g₃))
    have inner : Goes a k (serves (Y.group m a) κ l R t (t.hall.proc κ l) c) S₁ fun r S₂ => ∀ notes signed,
        Inv { r.2.2.2.2 with hall := t.hall.put κ l r.1, notes := notes, signed := signed } S₂ :=
      (serves_post ok rfl (h.2.1 κ l).1 (h.2.1 κ l).2 h.2.2 c).mono fun r S₂ g₂ p _ _ =>
        ⟨h.1, (h.mono g₂).put p.formed p.marked p.others, p.base⟩
    cases c with
    | hello =>
      refine .pure fun _ _ => ⟨fun e he => ?_, h.2⟩
      rcases List.mem_append.1 he with he | he
      · exact h.1 e he
      · cases List.mem_singleton.1 he
        exact next_fst (P := fun y => y = .gone ∨ ∃ x, y = .greeted x) (.inl rfl) fun _ _ => .inr ⟨_, rfl⟩
    | join j lives =>
      have hx : ∀ x, x = t.hall.enter id .idle .gone κ l (.join j lives) → x = .gone ∨ ∃ y, x = .greeted y := by
        rintro _ rfl
        unfold Hall.enter
        dsimp only
        split
        · generalize e : Option.filter _ _ = o
          rcases o with _ | y
          · exact .inl rfl
          · exact h.1 y (List.mem_of_getElem? (Option.filter_eq_some_iff.1 e).1)
        · exact .inl rfl
      have leave {y : Local} (f : Formed κ y) (notes signed) :
          Inv { t with hall := t.hall.leave id .gone κ l y (.join j lives), notes := notes, signed := signed } S₁ := by
        unfold Hall.leave
        dsimp only
        split
        swap; · exact h
        rename_i c
        have pool : ∀ e ∈ t.hall.pool.set j (l, .gone), e.2 = .gone ∨ ∃ x, e.2 = .greeted x := fun e he =>
          (List.mem_or_eq_of_mem_set he).elim (h.1 e) fun q => .inl (q ▸ rfl)
        split
        · exact ⟨pool, h.put f ((h.2.1 κ l).2.quiet (by rw [show t.hall.proc κ l = _ from c.1]; exact ⟨nofun, nofun⟩) _) fun _ _ _ => rfl, h.2.2⟩
        · exact ⟨pool, h.2⟩
      obtain e | ⟨y, e⟩ := hx _ rfl <;> rw [e]
      · exact .pure (leave trivial)
      · exact .pure (leave (step_formed ok _ rfl _ _ _ _ trivial))
    | _ => exact inner
theorem Inv.serve {α : Type} (ok : Y.Ok) (pub) (p : Prog (Move Y) Move.Reply α) (h : Inv t S) :
    Goes a k (p.serve (Whole.relay a pub) t) S fun r => Inv r.2 := by
  induction p using Prog.induction_do generalizing t S with
  | hp v => exact .pure h
  | hs β l f ih => rw [serve_seq, serve_sample]; exact .bind (.map (.any fun b _ g => ih b (h.mono g)))
  | hc x f ih => rw [serve_seq, serve_call]; exact .bind fun m r hr => ih _ (h.relay ok pub x m r hr)
/-- A meeting at the end of a run shows a collision or a mark of zeros or ones. -/
theorem finish_met (ok : Y.Ok) (pub E) (A : Adversary Y) (S : Seen Y) :
    Goes a k (finish a pub E A) S fun r S => r.2.met → Collide S ∨ Odd S := by
  refine .bind fun m r hr => ?_
  have h := (Inv.serve (t := .start) ok pub _ ⟨nofun, fun _ _ => ⟨trivial, nofun⟩, False.elim, nofun⟩ m r hr).2.2
  dsimp only
  split
  · refine .ite (fun _ => .pure h.1) fun _ => ?_
    split
    · split
      · exact .skip fun _ _ gr => .pure (h.mono gr).1
      · exact .pure h.1
    · exact .pure h.1
  · exact .pure h.1

end Refine.Freshet.Whole.Met
