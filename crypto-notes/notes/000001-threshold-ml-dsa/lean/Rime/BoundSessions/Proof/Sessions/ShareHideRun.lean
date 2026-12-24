import Rime.BoundSessions.Proof.Sessions.ShareHideStep
open Common Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
open scoped ENNReal
variable {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : Host R σ} {h' : Host R' σ'} {ρ : Row} {W : World ρ.n}
variable {m : Sim ρ W R} {m' : Sim ρ W R'} {I : Tie ρ σ σ'}
def unshown (s s' : State ρ W) : Set (Wait ρ) := {w | ∃ G ∈ s.base.group, ∃ i l u, (s.links (i, l)).other = some ((u, w.a), none) ∧
  (s'.links (i, l)).other = some ((u, w.a'), none) ∧ w.A = G.A ∧ w.st = (G.gid, i)}
structure Both (I : Tie ρ σ σ') (s : State ρ W) (t : σ) (s' : State ρ W) (t' : σ') : Prop where
  base : s'.base = s.base
  kept : s'.kept = s.kept
  link : ∀ x, (s.links x).Rel (s'.links x)
  fresh : s.base.group = none → ∀ x, (s.links x).other = none
  num : ∀ x u a, (s.links x).other = some ((u, a), none) → a.n < commits s.base.log ∧
    ∀ y u' b, (s.links y).other = some ((u', b), none) → b.n = a.n → y = x
  tie : I s.kept.cells (commits s.base.log) (unshown s s') t t'
theorem commits_append_seal (i : Fin ρ.n) (N : List (Note (Gs ρ W))) (l) : commits (N.map (i, ·) ++ l) = commits l + commitsIn N := by
  simp only [commits, commitsIn, List.countP_append, List.countP_map, Nat.add_comm]; rfl
theorem room_commit_seal (s : Dealt.State (Sg ρ W)) (gid free) (e : (roomOf s gid free).commit) : commits s.log < W.qC := by
  have u : under (G := Gs ρ W) (s.log.map (gid, ·)) gid = s.log := by simp [under, List.filter_map, Function.comp_def]
  simp only [roomOf, room, u, decide_eq_true_eq] at e
  refine lt_of_eq_of_lt (List.countP_congr fun x _ => ?_) e
  rcases x with ⟨i, _ | _ | _ | _⟩ <;> rfl
variable (C' : PieceSet (Gs ρ W))
theorem plain_keeps (x : Dealt.Call (Sg ρ W)) (s : Dealt.State (Sg ρ W)) (hx : ∀ i l f y, x ≠ .request i l f y) :
    Leaves (fun r => r.2.log = s.log ∧ (s.group = none ∨ r.2.group = s.group)) (Dealt.answer C' x s) := by
  cases x with
  | s x => exact fun _ => ⟨rfl, .inr rfl⟩
  | f y => exact fun _ => ⟨rfl, .inr rfl⟩
  | tries => simp only [Dealt.answer]; split <;> first | exact fun _ => ⟨rfl, .inr rfl⟩ | exact ⟨rfl, .inr rfl⟩
  | deal img => simp only [Dealt.answer]; split <;> exact ⟨rfl, .inr rfl⟩
  | load i E k => simp only [Dealt.answer]; repeat' split
                  all_goals exact ⟨rfl, .inr rfl⟩
  | name gid vs =>
    simp only [Dealt.answer]
    split
    · split
      · rename_i c; exact ⟨rfl, .inl c.1⟩
      · exact ⟨rfl, .inr rfl⟩
    · exact ⟨rfl, .inr rfl⟩
  | request i l f y => exact (hx i l f y rfl).elim
theorem Le.viaLeaves {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {P : α → Prop} {p : Prog Z V α} (l : Leaves P p) {t t'} :
    Le h h' (p.via fun z => Common.sample (ν z)) t (p.via fun z => Common.sample (ν z)) t'
      fun a u a' u' => a' = a ∧ u = t ∧ u' = t' ∧ P a := by
  induction p with
  | ret a => exact .pure ⟨rfl, rfl, rfl, l⟩
  | draw q k ih => exact Le.draw q fun b => ih b (l b)
  | ask z k ih => exact Le.draw (ν z) fun b => ih b (l b)
variable {s s' : State ρ W} {t : σ} {t' : σ'}
theorem Both.plain (F : Fits h h' m m' I) (b : Both I s t s' t') (x : Dealt.Call (Sg ρ W)) (hx : ∀ i l f y, x ≠ .request i l f y) :
    Le h h' ((fun r => (r.1, { s with base := r.2 })) <$> (Dealt.answer C' x s.base).via fun z => sample z.law) t
      ((fun r => (r.1, { s' with base := r.2 })) <$> (Dealt.answer C' x s'.base).via fun z => sample z.law) t'
      fun r u r' u' => r'.1 = r.1 ∧ Both I r.2 u r'.2 u' := by
  rw [b.base]
  refine (Le.viaLeaves _ (plain_keeps C' x s.base hx)).map fun r u r' u' ⟨e, e1, e2, lg, gr⟩ => ?_
  subst e e1 e2
  refine ⟨rfl, rfl, b.kept, b.link, fun e => b.fresh (gr.elim id fun g => g.symm.trans e), by simpa only [lg] using b.num, ?_⟩
  refine F.mono _ _ _ _ _ _ _ b.tie (by simp only [lg, le_refl]) fun w ⟨G, hG, i, l, v, e, rest⟩ => ?_
  rcases gr with gr | gr
  · rw [b.fresh gr] at e; cases e
  · exact ⟨G, gr ▸ hG, i, l, v, e, rest⟩
theorem Both.request (F : Fits h h' m m' I) (b : Both I s t s' t') (i l free x) :
    Le h h' (Share.answer C' m (.request i l free x) s) t (Share.answer C' m' (.request i l free x) s') t'
      fun r u r' u' => r'.1 = r.1 ∧ Both I r.2 u r'.2 u' := by
  simp only [Share.answer, b.base, b.kept]
  split
  · rename_i G E k hG _
    refine (F.step G i E k (roomOf s.base G.gid free) b.tie (fun w ⟨_, _, j, l, v, e, _⟩ => (b.num _ _ _ e).1)
      (room_commit_seal _ _ _) (b.link (i, l)) (fun v a a' e e' => ⟨G, hG, i, l, v, e, e', rfl, rfl⟩) x).map
      fun r u r' u' ⟨e1, e2, e3, lk, nw, S', j, old, new⟩ => ⟨by rw [e1, e2], by rw [e2], e3, fun y => ?_, fun e => ?_, ?_, ?_⟩
    · by_cases e : y = (i, l)
      · subst e; simpa only [update_self] using lk
      · simpa only [update_of_ne e] using b.link y
    · rw [hG] at e; cases e
    · have ca := commits_append_seal i r.1.2.2 s.base.log
      show ∀ y v a, (update s.links (i, l) r.1.2.1 y).other = some ((v, a), none) →
        a.n < commits (r.1.2.2.map (i, ·) ++ s.base.log) ∧ ∀ z v' a', (update s.links (i, l) r.1.2.1 z).other = some ((v', a'), none) → _
      rw [ca]
      have one (y v a) (e : (update s.links (i, l) r.1.2.1 y).other = some ((v, a), none)) :
          (s.links y).other = some ((v, a), none) ∨ y = (i, l) ∧ a.n = commits s.base.log ∧ 0 < commitsIn r.1.2.2 := by
        by_cases c : y = (i, l)
        · subst c; rw [update_self] at e; exact (nw _ _ e).imp id fun n => ⟨rfl, n⟩
        · rw [update_of_ne c] at e; exact .inl e
      intro y v a e
      rcases one y v a e with e0 | ⟨c, en, p⟩
      · refine ⟨Nat.lt_add_right _ (b.num _ _ _ e0).1, fun z v' a' e' en => ?_⟩
        rcases one z v' a' e' with e1 | ⟨c', en', _⟩
        · exact (b.num _ _ _ e0).2 _ _ _ e1 en
        · have := (b.num _ _ _ e0).1; omega
      · refine ⟨by omega, fun z v' a' e' en' => ?_⟩
        rcases one z v' a' e' with e1 | ⟨c', _⟩
        · have := (b.num _ _ _ e1).1; omega
        · rw [c, c']
    · refine F.mono _ _ _ _ _ _ _ j (commits_append_seal i r.1.2.2 s.base.log).ge fun w ⟨G', hG', j, l', v, e, e', eA, es⟩ => ?_
      obtain rfl : G' = G := Option.some.inj (hG'.symm.trans hG)
      by_cases c : (j, l') = (i, l)
      · cases c
        simp only [update_self] at e e'
        have := new _ _ _ e e'
        rwa [← eA, ← es] at this
      · simp only [update_of_ne c] at e e'
        exact old w ⟨G', hG, j, l', v, e, e', eA, es⟩ fun v' a e0 en => c ((b.num _ _ _ e0).2 _ _ _ e en)
  · exact Le.pure ⟨rfl, b⟩
theorem Both.answer (F : Fits h h' m m' I) (b : Both I s t s' t') (x) :
    Le h h' (Share.answer C' m x s) t (Share.answer C' m' x s') t' fun r u r' u' => r'.1 = r.1 ∧ Both I r.2 u r'.2 u' := by
  have keep {u u'} (j : I s.kept.cells (commits s.base.log) (unshown s s') u u') : Both I s u s' u' :=
    ⟨b.base, b.kept, b.link, b.fresh, b.num, j⟩
  cases x with
  | s x => simp only [Share.answer, b.kept]; exact (F.read x _ _ _ _ _ b.tie).map fun _ _ _ _ j => ⟨j.1, keep j.2⟩
  | f y => exact (F.f y _ _ _ _ _ b.tie).map fun _ _ _ _ j => ⟨j.1, keep j.2⟩
  | request i l free x => exact b.request C' F i l free x
  | tries => exact b.plain C' F _ fun _ _ _ _ e => by cases e
  | deal img => exact b.plain C' F _ fun _ _ _ _ e => by cases e
  | load i E k => exact b.plain C' F _ fun _ _ _ _ e => by cases e
  | name gid vs => exact b.plain C' F _ fun _ _ _ _ e => by cases e
theorem Both.run (F : Fits h h' m m' I) (p : Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output) :
    ∀ s t s' t', Both I s t s' t' → Le h h' (p.serve (Share.answer C' m) s) t (p.serve (Share.answer C' m') s') t'
      fun r u r' u' => r'.1 = r.1 ∧ Both I r.2 u r'.2 u' := by
  induction p with
  | ret a => exact fun _ _ _ _ b => Le.pure ⟨rfl, b⟩
  | draw l k ih => exact fun _ _ _ _ b => Le.draw l fun y => ih y _ _ _ _ b
  | ask x k ih =>
    exact fun _ _ _ _ b => Le.bind (b.answer C' F x) fun r u r' u' j => by rw [j.1]; exact ih _ _ _ _ _ j.2
theorem Both.final (F : Fits h h' m m' I) (b : Both I s t s' t') (weak sharp o) :
    Le h h' (Share.final m weak sharp o s) t (Share.final m' weak sharp o s') t' fun r _ r' _ => r' = r := by
  simp only [Share.final, b.base, b.kept]
  split
  · exact Le.pure rfl
  · cases s.base.group with
    | none => exact Le.pure rfl
    | some G => exact (F.onF _ _ _ _ b.tie).map fun _ _ _ _ j => by rw [j.1]
theorem Fits.play (F : Fits h h' m m' I) (i : I (fun _ => none) 0 ∅ t t') (weak sharp) (B : Player ρ W) :
    Le h h' (Hop.play begin (answer C' m) (final m weak sharp) B) t (Hop.play begin (answer C' m') (final m' weak sharp) B) t'
      fun r _ r' _ => r' = r := by
  refine Le.bind (J := fun y u y' u' => y'.1 = y.1 ∧ Both I y.2 u y'.2 u') ?_ fun y u y' u' j => ?_
  · refine Le.map (J := fun y u y' u' => y' = y ∧ y.2.group = none ∧ y.2.log = [] ∧ u = t ∧ u' = t')
      (Le.draw _ fun _ => Le.draw _ fun _ => Le.draw _ fun _ => Le.pure ⟨rfl, rfl, rfl, rfl, rfl⟩) fun y u y' u' ⟨e, g, l, e1, e2⟩ => ?_
    subst e e1 e2
    refine ⟨rfl, rfl, rfl, fun _ => ⟨rfl, .inl rfl⟩, fun _ _ => rfl, fun _ _ _ e => (by cases e), ?_⟩
    exact F.mono _ _ _ _ _ _ _ i (Nat.zero_le _) fun w ⟨_, _, _, _, _, e, _⟩ => by cases e
  · rw [j.1]
    exact Le.bind (Both.run C' F _ _ _ _ _ j.2) fun r v r' v' j => by rw [j.1]; exact j.2.final F weak sharp _
end Rime.BoundSessions.Share
