import Rime.Turns.Proof.Late.Release
import Rime.Turns.Proof.Plain.Step
/-! # Rime in turns: Approve and Reveal under the layer late -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {t : Lo ρ W} {ts : Si ρ W T} {form : Form} {pts : Pts ρ W T} {S S' : Sh ρ W T}
  {a : Above ρ W T} {d : DS ρ W} {g : Group (setting ρ W)} {L : Place ρ → Link ρ W T} {C' : PieceSet (setting ρ W)}
  {k : Fin ρ.n → Key} {i : Fin ρ.n} {l : ℕ × ℕ} {E}
/-- The layer holds an opening of a state below that has committed and not revealed. -/
def WonAt (t : Lo ρ W) (a : Above ρ W T) (d : DS ρ W) : Prop := ∃ p g k u salt, a.early = some p ∧ Seat d g p.1.1 k ∧
  (d.links p.1).other = some ((u, salt), none) ∧ (t (.s (.commit g.gid p.1.1 p.2))).1 = (vals t g p.1.1 k u salt).commit ∧
  ¬ d.lost ∧ ∀ i ∉ W.C, (d.shares i).isSome
def LatePost (form : Form) (t : Lo ρ W) (ts : Si ρ W T) (L : Place ρ → Link ρ W T) (pts : Pts ρ W T) (a : Above ρ W T) (d : DS ρ W)
    (i : Fin ρ.n) (l : ℕ × ℕ) {Y : Type} (r : ((Option Y × Link ρ W T × List (Note (setting ρ W))) × Pts ρ W T) × Gates.Sent ρ × Sh ρ W T)
    (y : ((Option Y × List (Note (setting ρ W))) × Above ρ W T) × DS ρ W × Sh ρ W T) : Prop :=
  ¬ Clear t ts (r.1.2 ++ pts) ∨ (form = .gates ∧ WonAt t y.1.2 y.2.1) ∨ (y.1.1 = (r.1.1.1, r.1.1.2.2) ∧ r.2.1 = y.1.2.sent ∧
    Base t ts (update L (i, l) r.1.1.2.1) (y.1.2.logged i r.1.1.2.2 a) y.2.1 ∧ Still d y.2.1 ∧
    Extra t ts form (r.1.2 ++ pts) r.2.2 (y.1.2.logged i r.1.1.2.2 a) y.2.1 y.2.2)
theorem Passes.late {Y : Type} {r y} (h : Passes t ts L a d S' i l (Y := Y) r y) (X : Extra t ts form pts S a d S') :
    LatePost form t ts L pts a d i l ((r, []), a.sent, S) y := by
  obtain ⟨⟨y₁, a'⟩, d', S₁⟩ := y
  obtain ⟨e₁, e₂, e₃, B, st, pl, kp, hd⟩ := h
  dsimp only at e₂ e₃ st pl kp hd
  subst e₂
  refine .inr (.inr ⟨e₁, by rw [e₃], B, st, X.1.step (fun _ => id) (List.subset_append_right ..) (by rw [e₃]; exact X.1.early)
    (by rewrite [e₃]; exact fun _ => id) (by rw [e₃]; exact fun _ => .inl) (by rw [e₃]; rfl) (by rw [e₃]; rfl) (by rewrite [st]; exact fun _ => id)
    (fun _ _ _ => st.seat.2) kp (fun x b q g hg => X.1.held x b (hd x b q) g (by rw [st] at hg; exact hg))
    (fun _ _ _ _ m => .inl ((pl _ m).resolve_right (by simp))) fun _ _ _ _ m => .inl ((pl _ m).resolve_right (by simp)), ?_⟩)
  rw [e₃]; exact X.2
theorem late_approve (h : Base t ts L a d) (X : Extra t ts form pts S a d S') (hg : d.group = some g) (free room Wk ctx M) :
    Cpl (lawWith (semL t ts) (midStep form g ⟨i, d.ks i, E⟩ k room (.approve Wk ctx M) (L (i, l))) (a.sent, S))
      (lawWith (semR C' t ts) (lateStep form g i l free k a (.approve Wk ctx M)) (d, S')) (LatePost form t ts L pts a d i l) := by
  rw [midStep, lateStep]
  split_ifs with c
  swap
  · exact Cpl.pure ((Passes.idle h).late X)
  rw [law_then (law_then_map (left_f _) _), law_then (law_digest (f := t.f) left_f ..), law_then (left_ap ..),
    law_then (left_gives ..), law_then (run_approval ..)]
  let msg := format ctx M; let ap := apAt t ts g msg
  let s : Above ρ W T := { a with waiting := [], sent := fun z =>
    if z.1 = i ∧ z.2.1 ∈ Wk.1 \ W.C ∧ z.2.2 = ap then some (keysAt ts i k Wk ap z.2.1) else a.sent z }
  let pts' : Pts ρ W T := digests g (take 64 (t.f g.pk.encode)) msg (muAt t g msg) ++ pts
  obtain ⟨s', d', e₁, e₂, e₃, e₄, e₅⟩ := release_run (C' := C') (form := form) (pts := pts') (S := S) (S' := S') ((i, approved msg) :: a.log)
    a.waiting [] s d rfl (h.note i (ns := [approved msg]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (by simp [approved]))
    (X.1.step (List.subset_append_right ..) (List.subset_cons_self ..) X.1.early (fun z hz => by dsimp only [Above.as, s]; split_ifs <;> simp [hz])
      (fun z hz => by
        by_cases q : z.1 = i ∧ z.2.1 ∈ Wk.1 \ W.C ∧ z.2.2 = ap
        · exact .inr ⟨g, msg, hg, q.1 ▸ List.mem_cons_self, q.2.2, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact .inl (by simpa only [Above.as, s, if_neg q] using hz))
      rfl rfl (fun _ => id) (fun _ _ _ => id) (fun _ _ => rfl) (fun x b q g hg => (X.1.held x b q g hg).mono (List.subset_append_right ..))
      (fun _ _ _ _ => .inl) fun _ _ _ _ => .inl) (by simp)
  rw [law_then_map e₁]
  exact Cpl.pure (.inr (.inr ⟨rfl, e₅.symm, by rw [update_eq_self]; exact e₂, e₄, e₃⟩))
theorem late_reveal (h : Base t ts L a d) (X : Extra t ts form pts S a d S') (hg : d.group = some g) (hs : d.shares i = some (E, k))
    (free u Q Wk cms sum ctx M) :
    Cpl (lawWith (semL t ts) (midStep form g ⟨i, d.ks i, E⟩ k (roomAt a.log g.gid free) (.reveal u Q Wk cms sum ctx M) (L (i, l))) (a.sent, S))
      (lawWith (semR C' t ts) (lateStep form g i l free k a (.reveal u Q Wk cms sum ctx M)) (d, S')) (LatePost form t ts L pts a d i l) := by
  rw [midStep, lateStep]
  by_cases sub : Wk.1 ⊆ Q.1
  swap
  · rw [if_neg sub, law_then (binding_out Q Wk sub ..)]; exact Cpl.pure ((Passes.idle h).late X)
  rw [if_pos sub, lawWith_seq]
  erw [left_midRime]
  rcases reveal_cases (C' := C') (S := S') (l := l) h hg hs free u Q Wk cms sum ctx M sub with ⟨er, eo⟩ | ⟨er, eo, n⟩ | ⟨salt, cm, er, eo, G, m, o, r⟩
  all_goals rw [er, PMF.pure_map, PMF.pure_bind, law_then eo]
  · exact Cpl.pure ((Passes.idle h).late X)
  · exact Cpl.pure ((Passes.drop h (.inl n)).late X)
  have st : Seat d g (i, l).1 k := ⟨hg, E, hs⟩
  set b := heldAt t ts g i k u Q Wk cms sum ctx M with hb
  set sd := (vals t g i k u salt).sd with hsd
  let new : Pts ρ W T := .inl (.s (.commit g.gid i sd)) :: .inl (.s (.session g.gid b.x.mu b.x.Wk (b.cms ·) b.sum)) ::
    digests g (take 64 (t.f g.pk.encode)) (format ctx M) b.x.mu
  have nt : Noted t g (new ++ pts) b := ⟨⟨by simp [new, digests, Share.muIn, hb, heldAt], by simp [new, digests, hb, heldAt]⟩, by simp [new]⟩
  dsimp only
  rw [law_then (law_then_map (left_f _) _), law_then (left_ap ..)]
  by_cases c : form = .tags ∨ a.Sent b.x b.ap
  · obtain ⟨o', r', B⟩ := h.opens (a' := (a.put i l (some b)).logged i [b.note] a) st G m o r ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
    have X' : Extra t ts form (new ++ pts) S ((a.put i l (some b)).logged i [b.note] a)
        (d.after (i, l) { d.links (i, l) with other := some ((b.u, salt), some b.session) } [b.note]) S' := by
      refine ⟨X.1.step (List.subset_append_right ..) (List.subset_cons_self ..) X.1.early (fun _ => id) (fun _ => .inl) rfl rfl (fun _ => id)
        (fun _ _ _ => id) (fun y hy => after_keep d _ _ fun e => h.not_waiting (.inr (by rw [m]; simp)) (e ▸ hy)) (fun y b' q g' hg' => ?_)
        (fun j _ _ _ z => ?_) fun _ _ _ _ z => .inl ((List.mem_cons.1 z).resolve_left (by simp [Held.note])), X.2⟩
      · by_cases e : y = (i, l)
        · subst e; simp only [Above.logged, Above.put, update_self, Option.some.injEq] at q; subst q; cases hg.symm.trans hg'; exact nt
        · simp only [Above.logged, Above.put, update_of_ne e] at q; exact (X.1.held y b' q g' hg').mono (List.subset_append_right ..)
      · refine (List.mem_cons.1 z).symm.imp_right fun z => ?_
        cases (Prod.mk.inj z).1
        exact ⟨g, b, hg, ⟨k, salt, G, List.mem_cons_self, nt, h.seated st⟩, (Prod.mk.inj z).2.symm, fun f =>
          (G.sent (a := a)).1 (c.resolve_left (by simp [f]))⟩
    rw [if_pos c, law_then (run_opened st G o' r' S')]
    cases form
    · rw [if_pos rfl, if_neg (by simp), lawWith_seq, lawWith_seq]
      erw [left_shut]
      rw [show blank g ⟨i, d.ks i, E⟩ k Q b.session (ts (.ap g.gid b.session.mu)) = b.x from rfl, G.blank]
      split_ifs
      · erw [run_gate]
        rw [PMF.pure_bind, PMF.pure_bind]
        exact Cpl.pure (.inr (.inr ⟨rfl, rfl, B, rfl, X'⟩))
      · refine (cpl_shaded (C' := C') X' ((G.sent (a := a)).1 (c.resolve_left (by simp)))).bind fun ⟨v, σ, S₁⟩ ⟨v', d', S₁'⟩ ⟨e₁, e₂, e₃, e₄⟩ => ?_
        cases e₁; cases e₂; cases e₃
        exact Cpl.pure (.inr (.inr ⟨rfl, rfl, B, rfl, e₄⟩))
    · rw [if_neg (by simp), if_pos rfl]
      exact Cpl.pure (.inr (.inr ⟨rfl, rfl, B, rfl, X'⟩))
  obtain rfl : form = .gates := by cases form; exacts [rfl, (c (.inl rfl)).elim]
  have n : ¬ SentAll ts a.sent b.x := fun z => c (.inr ((G.sent (a := a)).2 z))
  have o' : (d.links (i, l)).other = some ((b.u, salt), none) := by
    obtain ⟨-, _, _, _, -, o₁, o₂, -⟩ := (h.slot _).made _ _ m; exact o₂.trans (o₁.symm.trans o)
  have B (r₀ : Seed) := h.waits (r₀ := r₀) (a' := Above.logged { a.put i l (some b) with waiting := ((i, l), b, r₀) :: a.waiting } i [b.note] a)
    st G m o r ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  rw [if_neg c, if_pos rfl, lawWith_seq, lawWith_map]
  erw [left_shut, run_shade]
  rw [show blank g ⟨i, d.ks i, E⟩ k Q b.session (ts (.ap g.gid b.session.mu)) = b.x from rfl, G.blank,
    if_neg fun z => n fun p hp => by simp [z] at hp, shadeAt]
  dsimp only
  rcases X.1.shade b.x with ⟨w, hw, e⟩ | ⟨v, -, -, z⟩ | ⟨-, e, z⟩
  · obtain ⟨-, p, g', k', salt', st', o₁, v, cp, nt'⟩ := X.1.wait w hw
    obtain ⟨g₂, k₂, salt₂, st₂, G₂, o₂, -⟩ := h.wait w hw
    obtain ⟨rfl, rfl⟩ := st'.eq st₂
    rw [o₁] at o₂; cases (Prod.mk.inj (Prod.mk.inj (Option.some.inj o₂)).1).2
    cases st₂.1.symm.trans hg
    have ei : w.1.1 = i := G₂.note.1.symm.trans (e ▸ G.note.1)
    rw [e] at p v
    rw [p, v]
    simp only [Share.peek, Option.elim, PMF.pure_bind, PMF.pure_map]
    refine Cpl.pure (or_iff_not_imp_left.2 fun cl => .inr ?_)
    replace cl : Clear t ts (new ++ pts) := not_not.1 cl
    have es : (vals t g w.1.1 k₂ w.2.1.u salt').sd = sd := by
      refine cl.seed (g := g) (i := i) (ei ▸ List.mem_append_right _ cp) (by simp [new]) ?_
      have := (cl.session G₂ G (nt'.mono (List.subset_append_right ..)) nt (by rw [e])).2.2 _ G₂.mem
      have x₁ : w.2.1.cms w.1.1 = (t (.s (.commit g.gid w.1.1 (vals t g w.1.1 k₂ w.2.1.u salt').sd))).1 :=
        G₂.cm.trans (val_commit t g ⟨w.1.1, 0, 0⟩ k₂ _ _)
      have x₂ : b.cms i = (t (.s (.commit g.gid i sd))).1 := G.cm.trans (val_commit t g ⟨i, 0, 0⟩ k _ _)
      generalize (vals t g w.1.1 k₂ w.2.1.u salt').sd = s₀ at x₁ ⊢
      rw [ei] at x₁ this
      exact x₁.symm.trans (this.trans x₂)
    rw [es] at v ⊢
    exact ⟨by rw [xor_comm w.2.2, xor_xor_left], rfl, B _, rfl,
      X.waits rfl st o' n (List.subset_append_right ..) List.mem_cons_self nt v p (.inl ⟨rfl, rfl⟩) rfl⟩
  · exact (n z).elim
  · have e₀ : S b.x = none := Option.not_isSome_iff_eq_none.1 fun q => n (z q)
    rw [← e, e₀]
    simp only [Share.peek, Option.elim]
    conv => enter [2]; rw [← unif_xor_left sd]
    simp only [PMF.map_comp, PMF.bind_map]
    refine Cpl.maps (unif Seed) fun v _ => .inr (.inr ⟨rfl, rfl, B _, rfl, X.waits (r := xor sd v) (S₁ := update S b.x (some v)) (S₁' := update S' b.x (some (xor sd v))) rfl st o' n
      (List.subset_append_right ..) List.mem_cons_self nt ?_ (update_self ..) (.inr ⟨fun w hw q => ?_, fun y q => update_of_ne q .., fun y q => update_of_ne q ..⟩) rfl⟩)
    · rw [update_self, xor_comm sd]; exact congrArg some (xor_xor v sd).symm
    · have := (X.1.wait w hw).2.1
      rw [q, ← e, e₀] at this; cases this
end Rime.Turns
