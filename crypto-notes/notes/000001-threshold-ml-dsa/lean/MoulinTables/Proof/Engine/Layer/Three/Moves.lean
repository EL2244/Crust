import MoulinTables.Proof.Engine.Layer.Three.Ideal

/-! # The two games move by move -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame
open Layers hiding lift turn
open MoulinCores.Run.Swap (lift aside_serve)
open Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite leaves_via bind_leaves)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
variable (N : ℕ) (key : Key) (υ : F.Dg → F.Rounds) (W : Env V.Call (Outer.Ans V.O.Ans)) (κ : Keys L) {α β : Type}

/-- A move of the program over the tables. -/
def stepT (x : Move L) (u : (F.Home × L.Rings) × Set p.Party × W.σ) := (stepD L ν N key W x u).via (scheme L ν).ideal
theorem stepT_eq (x u) : stepT L ν N key W x u =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((hostD L ν N key x u.1).via (tabled L ν)).serve (low L W (Classical.arbitrary _)) u.2 := by
  rw [stepT, stepD, via_map, mid_ideal]
/-- Commit and the later calls on the oracles alone, with a way `σ` to send. -/
def commitC (σ : Pair → Prog (Cells L) (Cells.Ans L) (Label.Msg F.R (.commit 0) × (Fin 16 → Vec 5 Fq))) (t : Prog (Cells L) (Cells.Ans L) Unit) (j : p.Party) (a : Name)
    (s : F.Home) : Prog (Cells L) (Cells.Ans L) (Option (Message F.R) × F.Home) :=
  if s.desk.Waits j a ∧ (a ∈ s.desk.book.committed ∨ s.desk.book.tries < N) then
    sample (ν ((s.mine j).shares j a)) >>= fun y => t >>= fun _ => (fun u => (some ⟨.commit a, u⟩, committing s j a)) <$> σ y
  else pure (none, s)
@[inherit_doc commitC] def lateC (σ : (j : p.Party) → (l : Label p) → List MoulinCores.Chal → Prog (Cells L) (Cells.Ans L) (l.Msg F.R × (Fin 16 → Vec 5 Fq)))
    (x : MoulinTables.Call p) (s : F.Home) : Prog (Cells L) (Cells.Ans L) ((x.Reply × Option (Message F.R)) × F.Home) :=
  if Frame.Late x ∧ s.desk.Admits x then booking N key C C' x s >>= fun r =>
    let o := s.desk.note (fun _ => {}) r.1.2 x r.1.1
    match o.2 with
    | some (j, l, chals) => (fun u => ((r.1.1, some ⟨l, u⟩), { s with desk := o.1, shifts := r.2.shifts })) <$> σ j l chals
    | none => pure ((r.1.1, none), { s with desk := o.1, shifts := r.2.shifts })
  else pure ((x.refuse, none), s)
theorem commit_tabled (j a s k) : (turnD L ν N key (.commit j a) (s, k)).via (tabled L ν) = ((fun r => (r.1, r.2, k)) <$>
    commitC L ν N (fun y => sendK L (s.mine j) (k j) j [] key.1.2 y (.commit a)) ((fun _ => ()) <$> call (R := Cells.Ans L) (.inr (.pads (.commit a)))) j a s).via (emb L) := by
  simp only [turnD, commitC]
  split_ifs
  · simp only [via_bind, via_map, want, via_call, tabled, Scheme.ideal, via_sample, map_bind, LawfulMonad.bind_assoc, bind_map_left, Functor.map_map]
    exact congrArg _ (funext fun y => congrArg _ (funext fun _ => congrArg _ (send_tabled ..)))
  · rfl
theorem late_tabled (x s k) : (turnD L ν N key (.late x) (s, k)).via (tabled L ν) = ((fun r => (r.1, r.2, k)) <$>
    lateC L N key (fun j l c => sendK L (s.mine j) (k j) j c key.1.2 0 l) x s).via (emb L) := by
  simp only [turnD, lateC]
  split_ifs
  · simp only [via_bind, up_tabled, map_bind, booking_via (g := emb L) _ _ fun _ => rfl]
    refine congrArg _ (funext fun r => ?_)
    generalize s.desk.note (fun _ => {}) r.1.2 x r.1.1 = o
    obtain ⟨D, _ | ⟨j, l, c⟩⟩ := o <;> simp only [via_map, send_tabled, Functor.map_map, map_pure, via_pure]
  · rfl
theorem send_up (m : Mine F.R) (j c A y l) : (m.send C j c A y l : Frame.Code F V.Call (Outer.Ans V.O.Ans) _).via (upV L) =
    (m.send C j c A y l : Prog (Cells L) (Cells.Ans L) _).via (emb L) := by
  rw [send_via (g := upV L) fun _ => rfl, send_via (g := emb L) fun _ => rfl]
theorem commit_ideals (j a h s k) : hostI L ν N key υ (.inr ⟨.commit j a, h⟩) (k, s) = ((fun r => (r.1, k, r.2)) <$>
    commitC L ν N (fun y => sendI L (s.mine j) (k.at j) j [] key.1.2 y (.commit a)) (pure ()) j a s).via (emb L) := by
  simp only [hostI, relay, serve_seq, serve_pure, map_bind, map_pure]
  rw [out_ideals L ν N key υ (.commit j a) trivial s]
  simp only [turnWith, commitC]
  split_ifs <;> simp only [via_bind, via_sample, via_pure, send_up, LawfulMonad.bind_assoc, pure_bind, padded_ideals, sendI, map_bind, via_map, bind_map_left,
    Functor.map_map, committing, *, if_true, if_false] <;> rfl
theorem late_ideals (x h s k) : hostI L ν N key υ (.inr ⟨.late x, h⟩) (k, s) = ((fun r => (r.1, k, r.2)) <$>
    lateC L N key (fun j l c => sendI L (s.mine j) (k.at j) j c key.1.2 0 l) x s).via (emb L) := by
  simp only [hostI, relay, serve_seq, map_bind]
  rw [out_ideals L ν N key υ (.late x) trivial s]
  have e : turnWith ν N (keyedPorts V) key υ (.late x) s = if Frame.Late x ∧ s.desk.Admits x then booking N key C C' x s >>= fun r =>
      let o := s.desk.note (fun _ => {}) r.1.2 x r.1.1
      match o.2 with
      | some (j, l, chals) => (fun u => ((r.1.1, some ⟨l, u⟩), { s with desk := o.1, shifts := r.2.shifts })) <$> (s.mine j).send C j chals key.1.2 0 l
      | none => pure ((r.1.1, none), { s with desk := o.1, shifts := r.2.shifts })
    else pure ((x.refuse, none), s) := rfl
  have quiet (r : x.Reply) (t : F.Home) : (fun r => (r.1.1, r.1.2, r.2)) <$> ((sender x).elim (pure ((r, none), k)) fun j =>
      (fun m => ((r, m), k)) <$> padded L (k.at j) j none).serve (ideals L ν N key υ) t = pure ((r, none), k, t) := by cases sender x <;> rfl
  rw [e, lateC]
  split_ifs with c
  · simp only [via_bind, map_bind, LawfulMonad.bind_assoc, booking_via (g := emb L) _ _ fun _ => rfl, booking_via (g := upV L) _ _ fun _ => rfl]
    refine bind_leaves (leaves_first (step_calm (.inl c.1) _) _ _) fun r hr => ?_
    have := hr.2 _ s.desk fun _ => {}
    generalize s.desk.note (fun _ => {}) r.1.2 x r.1.1 = o at this ⊢
    obtain ⟨D, _ | ⟨j, l, c⟩⟩ := o
    · exact quiet ..
    · simp only [(this _ _ _ rfl).1, Option.elim_some, via_map, send_up, bind_map_left, serve_map, padded_ideals, sendI, map_bind, via_bind, Functor.map_map]
  · exact quiet ..

theorem stepT_commit (j a h s k u) : stepT L ν N key W (.inr ⟨.commit j a, h⟩) ((s, k), u) = (fun r => (r.1, (r.2, k), u)) <$>
    commitC L ν N (fun y => sendK L (s.mine j) (k j) j [] key.1.2 y (.commit a)) ((fun _ => ()) <$> call (R := Cells.Ans L) (.inr (.pads (.commit a)))) j a s :=
  (stepT_eq ..).trans ((congrArg (fun x => _ <$> Prog.serve _ x u) (commit_tabled L ν N key j a s k)).trans (by rw [serve_emb, Functor.map_map, Functor.map_map]))
theorem stepT_late (x h s k u) : stepT L ν N key W (.inr ⟨.late x, h⟩) ((s, k), u) = (fun r => (r.1, (r.2, k), u)) <$>
    lateC L N key (fun j l c => sendK L (s.mine j) (k j) j c key.1.2 0 l) x s :=
  (stepT_eq ..).trans ((congrArg (fun x => _ <$> Prog.serve _ x u) (late_tabled L ν N key x s k)).trans (by rw [serve_emb, Functor.map_map, Functor.map_map]))
theorem step_eq (g : (z : Cells L) → Cells.Ans L z) (x : Move L) (u) (i : Inv L W u) :
    fixed g (stepI L ν N key υ W κ x (toI L W u)) = (fixed g (stepT L ν N key W x u)).map fun r => (r.1, toI L W r.2) := by
  obtain ⟨⟨s, k⟩, u⟩ := u
  rw [← fixed_map, stepI]
  rcases x with z | ⟨x, a⟩
  · simp only [stepT_eq, hostI, relay, toI, hostD, serve_map, serve_call, ideals, via_map, up_tabled, hashed, low_hash, Functor.map_map]
  by_cases hx : Plain x
  · rw [stepT_eq, Functor.map_map]
    by_cases d : ∀ j, x ≠ .draw j
    · simp only [toI, host_plain L ν N key υ x a hx d, hostD, turn_plain L ν N key x hx d, via_map, up_tabled, serve_map, Functor.map_map,
        serve_plain L W κ (Classical.arbitrary _) (turn_hid L N key x hx a s)]
    obtain ⟨j, rfl⟩ : ∃ j, x = .draw j := by simpa using d
    refine congrArg (fixed g) ?_
    simp only [toI, hostI, relay, hostD, turnD, serve_seq, map_bind, via_bind, up_tabled]
    rw [out_ideals L ν N key υ (.draw j) trivial s, draw_up, serve_plain L W κ (Classical.arbitrary _) (turn_hid L N key _ hx a s)]
    refine bind_leaves (draw_leaves L W _ N key j s u) fun r hr => ?_
    have n : cut L k j = none ↔ k j = none := Option.map_eq_none_iff
    by_cases c : Option.isSome (α := F.Dg) r.1.1 ∧ k j = none
    · erw [if_pos c, if_pos (show _ ∧ cut L k j = none from ⟨c.1, n.2 c.2⟩)]
      simp only [serve_seq, reads_ideals, bind_map_left, serve_pure, map_bind, map_pure, via_map, up_tabled, serve_map, Functor.map_map,
        reading_eq L W κ (Classical.arbitrary _) j r.2 (by rw [hr, if_pos c.1]; exact Set.mem_insert ..), map_eq_pure_bind (x := Prog.serve _ (reading L j) _),
        LawfulMonad.bind_assoc, pure_bind]
      refine congrArg _ (funext fun y => congrArg (fun k => (pure (r.1.1, (k, r.1.2), y.2) : Prog _ _ _)) (funext fun l => ?_))
      by_cases e : l = j
      · subst e
        simp only [cut, update_self, Option.map_some, filled]
        refine congrArg some (funext fun i => ?_)
        split_ifs with a b
        exacts [(b.2.1 a).elim, rfl, rfl]
      · simp only [cut, update_of_ne e]
    · erw [if_neg c, if_neg fun e : _ ∧ cut L k j = none => c ⟨e.1, n.1 e.2⟩]; rfl
  cases x <;> first | exact (hx trivial).elim | exact a.elim | skip
  · rename_i j b
    rw [stepT_commit]
    simp only [toI, commit_ideals, serve_emb, Functor.map_map, fixed_map, commitC]
    split_ifs with c
    · have r := i.2 j fun e => by have := c.1.1; rw [e.1] at this; cases this
      simp only [fixed_bind, fixed_map, fixed_call, fixed_pure, PMF.pure_map, PMF.pure_bind, send_fixed L g _ (mem_sdiff.1 r.1).2 r.2]
    · rfl
  · rename_i x
    rw [stepT_late]
    simp only [toI, late_ideals, serve_emb, Functor.map_map, fixed_map, lateC]
    split_ifs with c
    · congr 1
      rw [fixed_bind, fixed_bind]
      refine bind_congr_support _ fun r hr => ?_
      have := fixed_leaves g (leaves_first (step_calm (.inl c.1) _) _ _) r hr
      have o := this.2 _ s.desk fun _ => {}
      generalize s.desk.note (fun _ => {}) r.1.2 x r.1.1 = y at o ⊢
      obtain ⟨D, _ | ⟨j, l, c⟩⟩ := y
      · rfl
      · have r := i.2 j (o _ _ _ rfl).2
        simp only [fixed_map, send_fixed L g _ (mem_sdiff.1 r.1).2 r.2]
    · rfl

theorem step_keeps (x : Move L) (u) (i : Inv L W u) : Leaves (fun r => Inv L W r.2) (stepT L ν N key W x u) := by
  obtain ⟨⟨s, k⟩, u⟩ := u
  have stay {s' : F.Home} {u' : Set p.Party × W.σ} (e : u'.1 = u.1) (h : ∀ l, Idle s.desk.book l → Idle s'.desk.book l) : Inv L W ((s', k), u') :=
    ⟨fun j hj => i.1 j (e ▸ hj), fun j n => i.2 j fun d => n (h j d)⟩
  rcases x with z | ⟨x, a⟩
  · simp only [stepT_eq, hostD, via_map, up_tabled, serve_map, hashed, serve_call, low_hash, Functor.map_map]
    exact leaves_map _ fun _ => i
  by_cases hx : Plain x
  · rw [stepT_eq]
    have t := leaves_first (turn_desk L.ports key 0 (N := N) x hx s) (low L W (Classical.arbitrary _)) u
    by_cases d : ∀ j, x ≠ .draw j
    · simp only [hostD, turn_plain L ν N key x hx d, via_map, up_tabled, serve_map, Functor.map_map]
      have t := leaves_and t (serve_still' L W (Classical.arbitrary _) (turn_salted L N key x hx d s) u)
      by_cases c : ∀ j n, x ≠ .collect j n
      · exact leaves_map' t fun r e => stay e.2 (e.1.2.2 c)
      obtain ⟨j, n, rfl⟩ : ∃ j n, x = .collect j n := by simpa using c
      refine leaves_map' (leaves_and t (collect_leaves L W _ N key j n s u)) fun r e => e.2.elim (fun all => ⟨fun l hl => i.1 l (e.1.2 ▸ hl), fun l n => ?_⟩)
        fun same => stay e.1.2 fun l h => same ▸ h
      by_cases m : l ∈ p.preparers \ C
      exacts [⟨m, i.1 l (all m)⟩, i.2 l fun h => n (e.1.1.2.1 l m h)]
    obtain ⟨j, rfl⟩ : ∃ j, x = .draw j := by simpa using d
    simp only [hostD, turnD, via_bind, up_tabled, serve_seq, map_bind]
    refine leaves_bind (leaves_and t (draw_leaves L W _ N key j s u)) fun r e => ?_
    have idle := e.1.2.2 fun _ _ h => by cases h
    by_cases c : Option.isSome (α := F.Dg) r.1.1 ∧ k j = none
    · rw [if_pos c]
      simp only [via_map, up_tabled, serve_map, Functor.map_map]
      refine leaves_map' (serve_still' L W _ (reading_still L j) r.2) fun y hy => ?_
      have more (l) (h : (k l).isSome ∨ l = j) : (update k j (some fun l => if Hid C j l then none else y.1 l) l).isSome := by
        by_cases d : l = j
        · subst d; simp
        · rw [update_of_ne d]; exact h.resolve_right d
      refine ⟨fun l hl => more l ?_, fun l n => (i.2 l fun h => n (idle l h)).imp_right fun h => more l (.inl h)⟩
      rw [show y.2.1 = _ from hy, e.2, if_pos c.1] at hl
      exact hl.symm.imp_left (i.1 l)
    · rw [if_neg c]
      refine ⟨fun l hl => ?_, fun l n => i.2 l fun h => n (idle l h)⟩
      rw [show r.2.1 = _ from e.2] at hl
      split_ifs at hl with b
      · refine hl.elim (fun d => ?_) (i.1 l)
        subst d
        exact Option.isSome_iff_ne_none.2 fun z => c ⟨b, z⟩
      · exact i.1 l hl
  cases x <;> first | exact (hx trivial).elim | exact a.elim | skip
  · rw [stepT_commit, commitC]
    refine leaves_map' (J := fun r => ∀ l, Idle s.desk.book l → Idle r.2.desk.book l) (leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ =>
      leaves_map _ fun _ l h => ?_) fun _ h => h) fun _ h => stay rfl h
    simp only [committing]
    split_ifs <;> exact h
  · rename_i x
    rw [stepT_late, lateC]
    refine leaves_map' (J := fun r => ∀ l, Idle s.desk.book l → Idle r.2.desk.book l) ?_ fun _ h => stay rfl h
    split_ifs with c
    · refine leaves_bind (leaves_first (step_calm (.inl c.1) _) _ _) fun r e => ?_
      have (l) (h : Idle s.desk.book l) : Idle (s.desk.note (fun _ => {}) r.1.2 x r.1.1).1.book l := (note_committed ..).2.symm ▸ e.1 l h
      dsimp only
      split
      exacts [leaves_map _ fun _ => this, this]
    · exact fun _ h => h

/-- **The program over the tables is at most the game behind the translator.** -/
theorem ideal_le (P : KeyShown → L.Player (Bytes × Sig)) : lazy (scheme L ν).ν ((whole L ν N W P).via (scheme L ν).ideal) (fun _ => none) True ≤
    W.law (shielded V L.label (p.preparers \ C) κ (onKeysShown N ν fun w => L.unpadded (P w))) True := by
  haveI : ∀ z, Countable (Cells.Ans L z) := by
    rintro (((_ | _ | _) | _) | (_ | _) | (_ | _ | _) | _ | _) <;> infer_instance
  rw [ideal_eq, ← lazy_sample]
  refine lazy_le (laws L) fun g => le_of_eq (congrFun (congrArg DFunLike.coe ?_) True)
  have e (key m B) : (ending L ν key m B).via (scheme L ν).ideal = last key m B := by
    simp only [ending, via_via, via_call, Scheme.ideal, via_self]
  simp only [whole, gameI, via_bind, via_sample, via_serve, e, fixed_bind, fixed_sample]
  refine congrArg _ (funext fun s => congrArg _ (funext fun key => congrArg _ (funext fun w => ?_)))
  have t (υ) := fixed_through g (toI L W) (Inv L W) (step_eq L ν N key υ W κ g) (step_keeps L ν N key W) (P w)
    (({ fixed := True }, fun _ => none), ∅, s) ⟨fun _ h => h.elim, fun _ n => (n ⟨fun _ => rfl, fun _ => rfl⟩).elim⟩
  refine Eq.trans ?_ (congrArg _ (funext fun υ => congrArg (PMF.bind · _) (t υ).symm))
  rw [PMF.bind_const, PMF.bind_map]; rfl

end MoulinTables.Run.Keyed
