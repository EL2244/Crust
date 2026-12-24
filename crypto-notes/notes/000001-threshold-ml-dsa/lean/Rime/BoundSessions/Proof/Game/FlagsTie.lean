import Rime.BoundSessions.Proof.Game.FlagsEval
import Rime.BoundSessions.Proof.Game.Sessions.FlagsTie
import Rime.BoundSessions.Proof.KeyGeneration.DrawLogic
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Couple.val_bind calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Couple
export Rime.Keygen.Couple (val_bind)
end Rime.BoundSessions.Keygen.Couple
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Flags

end Rime.BoundSessions.Model.Flags
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type} (x : Tests) {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (g : (z : Φ.Z) → Φ.V z)

def onAsk (a : Held (setting ρ W)) (q : Ask (setting ρ W) (Masked.Point ρ W)) : Ask.Reply Masked.Point.Ans q :=
  Hop.eval (fun z => Hop.eval g (Φ.text z)) (a.answer (T := signer ρ W) q)
def responses (a : Held (setting ρ W)) (e : Flagged ρ W) (k : Fin ρ.K) : Option (Vec 5 Fq) :=
  (e.c k).map fun c => Hop.eval (onAsk g a) (respond a.toShare e.S e.v e.lb k c)
def Agree (s : State ρ W) (l : Kept ρ) : Prop := ∀ m hd, (s.base.processes[m]? = none → s.flagged m hd = none) ∧
  l (m, hd) = s.base.processes[m]?.bind fun p => (s.flagged m hd).map (responses g p.2)
abbrev masked (y : Φ.O ⊕ Model.Move ρ W) (t : Model.State ρ W) := fixed g (Model.host x Φ y t)
theorem fixed_process (st : Φ.Steady) (a : Held (setting ρ W)) {β γ : Type} (f : β → γ) {p : Masked.Z ρ W β} (h : NoDraw p) :
    fixed g ((f <$> p.via (a.answer (T := signer ρ W))).via Φ.text) = .pure (f (Hop.eval (onAsk g a) p)) := by
  rw [fixed_eval g (noDraw_via (noDraw_map f (noDraw_via h (still_held a))) fun z => noDraw_of (st.2.2 z)),
    eval_via, eval_map, eval_via]
  rfl
variable {g}
theorem Agree.grow {s : State ρ W} {l : Kept ρ} (h : Agree g s l) {t : Model.State ρ W}
    (e : ∃ new, t.processes = s.base.processes ++ new) : Agree g { s with base := t } l := fun m hd => by
  obtain ⟨new, e⟩ := e
  obtain ⟨a, b⟩ := h m hd
  rcases o : s.base.processes[m]? with _ | p
  · exact ⟨fun _ => a o, by rw [b, o, show ({ s with base := t } : State ρ W).flagged m hd = none from a o]; simp⟩
  · have n : t.processes[m]? = some p := by
      rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 o).1, o]
    exact ⟨fun c => absurd (n.symm.trans c) nofun, by rw [b, o]; exact congrArg (Option.bind · _) n.symm⟩
theorem Agree.put {s : State ρ W} {l : Kept ρ} (h : Agree g s l) {t : Model.State ρ W} (e : t.processes = s.base.processes) {m p}
    (o : s.base.processes[m]? = some p) (hd : Dig) (v : Option (Flagged ρ W)) :
    Agree g ⟨t, update s.flagged m (update (s.flagged m) hd v)⟩ (update l (m, hd) (v.map (responses g p.2))) := fun m' hd' => by
  obtain ⟨a, b⟩ := h m' hd'
  show (t.processes[m']? = none → _) ∧ _ = t.processes[m']?.bind _
  rw [e]
  by_cases i : m' = m
  · subst i
    refine ⟨fun c => absurd (o.symm.trans c) nofun, ?_⟩
    by_cases j : hd' = hd
    · subst j; simp [o]
    · simpa [j] using b
  · simp only [ne_eq, i, not_false_eq_true, update_of_ne, Prod.mk.injEq, false_and]
    exact ⟨a, b⟩

section
variable {β : Type}
  {F' : β × Kept ρ → Model.State ρ W → ℝ≥0∞}
theorem val_send (y : Model.Move ρ W) (f : y.Reply → β × Kept ρ) (t) :
    Hop.val (masked x g) F' (.ask (.inr y) fun r => .ret (f r)) t =
      avg (fixed g ((Model.answer x y t).via Φ.text)) fun r => F' (f r.1) r.2 := by
  rw [val_ask]; simp only [val_ret]; rfl
end
theorem step_base (y : Model.Move ρ W) {s : State ρ W} {l : Kept ρ} (h : Agree g s l) {F : y.Reply × State ρ W → ℝ≥0∞}
    {F' : y.Reply × Kept ρ → Model.State ρ W → ℝ≥0∞} (k : ∀ r s' l', Agree g s' l' → F (r, s') = F' (r, l') s'.base) :
    avg (fixed g ((onBase (Model.answer x y) s).via Φ.text)) F =
      Hop.val (masked x g) F' (.ask (.inr y) fun r => .ret (r, l)) s.base := by
  rw [val_send, onBase, Hop.via_map, fixed_map, avg_map]
  exact avg_same fun r hr => k _ _ _ (h.grow (leaves_fixed (leaves_via (grows x y s.base)) g r hr))
theorem step_sign (st : Φ.Steady) (m hd sd t) {s : State ρ W} {l : Kept ρ} (h : Agree g s l) {F F'}
    (k : ∀ r s' l', Agree g s' l' → F (r, s') = F' (r, l') s'.base) :
    avg (fixed g ((answer x (.request m (.sign hd sd t)) s).via Φ.text)) F =
      Hop.val (masked x g) F' (served Φ.Rep α (.inr (.request m (.sign hd sd t))) l) s.base := by
  refine Eq.trans ?_ (val_send x (.request m (.sign hd sd t)) (fun r : Option (Fin ρ.K → Option (Vec 5 Fq)) =>
    (r.map fun z k => (z k).isSome, r.elim l fun z => update l (m, hd) (some z))) s.base).symm
  dsimp only [answer, Model.answer]
  rcases o : s.base.processes[m]? with _ | ⟨gr, a⟩
  · exact (avg_pure _ _).trans ((k _ _ _ h).trans (Eq.trans (by rfl) (avg_pure _ _).symm))
  · dsimp only
    rw [fixed_process g st a _ (still_signStep gr a.toShare hd sd t _ _), fixed_process g st a _ (still_sign gr a.toShare hd sd t _),
      avg_pure, avg_pure]
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := eval_sign (onAsk g a) gr a.toShare hd sd t (s.base.kept m) (s.flagged m)
    rw [e₁, e₂, e₃]
    refine k _ _ _ ?_
    rcases r : (Hop.eval (onAsk g a) (session gr a.toShare (.sign hd sd t) (s.base.kept m))).1 with _ | z
    · rw [e₄ r, update_eq_self]
      exact h.grow ⟨[], (List.append_nil _).symm⟩
    · obtain ⟨e, u, rfl⟩ := e₅ z r
      rw [u]
      exact h.put rfl o hd (some e)
theorem step_answer (st : Φ.Steady) (m hd want) {s : State ρ W} {l : Kept ρ} (h : Agree g s l) {F F'}
    (k : ∀ r s' l', Agree g s' l' → F (r, s') = F' (r, l') s'.base) :
    avg (fixed g ((answer x (.request m (.answer hd want)) s).via Φ.text)) F =
      Hop.val (masked x g) F' (served Φ.Rep α (.inr (.request m (.answer hd want))) l) s.base := by
  refine Eq.trans ?_ (val_ret (masked x g) F' ((l (m, hd)).bind fun z =>
    if #{k | want k} ≤ 4 then some fun k => if want k then z k else none else none, update l (m, hd) none) s.base).symm
  have b := (h m hd).2
  dsimp only [answer]
  rcases o : s.base.processes[m]? with _ | ⟨gr, a⟩
  · rw [o] at b
    rw [← show l (m, hd) = none from b, update_eq_self, show l (m, hd) = none from b]
    exact (avg_pure _ _).trans (k _ _ _ h)
  · rw [o] at b
    dsimp only
    rw [fixed_process g st a _ (still_answerStep a.toShare hd want _), avg_pure, eval_answer, b]
    exact k _ _ _ (h.put rfl o hd none)
theorem step (st : Φ.Steady) (y) {s : State ρ W} {l : Kept ρ} (h : Agree g s l) {F F'}
    (k : ∀ r s' l', Agree g s' l' → F (r, s') = F' (r, l') s'.base) :
    avg (fixed g (host x Φ y s)) F = Hop.val (masked x g) F' (served Φ.Rep α y l) s.base := by
  rcases y with o | p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt, S', hds⟩ | ⟨hd, S, cms, sum, ctx, msg⟩ | _ | _⟩
  · refine Eq.trans ?_ (val_ask (masked x g) F' (.inl o) (fun r => .ret (r, l)) s.base).symm
    simp only [val_ret, host, masked, Model.host, fixed_map, avg_map]
    exact avg_same fun r _ => k _ _ _ h
  · exact step_base x (.name p) h k
  · exact step_base x (.start j) h k
  · exact step_base x (.deliver m r) h k
  · exact step_base x (.recover j r) h k
  · exact step_base x (.ack j gid) h k
  · exact step_base x (.request m .offer) h k
  · exact step_base x (.request m (.commit hd salt S' hds)) h k
  · exact step_base x (.request m (.reveal hd S cms sum ctx msg)) h k
  · exact step_sign x st _ _ _ _ h k
  · exact step_answer x st _ _ _ h k
theorem val_tie (st : Φ.Steady) (fin : α → Model.State ρ W → ℝ≥0∞) (p : Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α) :
    ∀ s l, Agree g s l → Hop.val (fun y s => fixed g (host x Φ y s)) (fun a s => fin a s.base) p s =
      Hop.val (masked x g) fin (p.serve (served Φ.Rep α) l >>= fun r => .ret r.1) s.base := by
  induction p with
  | ret a => exact fun s l _ => (val_ret ..).trans (val_ret (masked x g) fin a s.base).symm
  | draw q k ih =>
    exact fun s l h => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s l h)).trans
      (val_draw (masked x g) fin q (fun b => (k b).serve (served Φ.Rep α) l >>= fun r => .ret r.1) s.base).symm)
  | ask y k ih =>
    intro s l h
    rw [val_ask, show (Prog.ask y k).serve (served Φ.Rep α) l =
      served Φ.Rep α y l >>= fun r => (k r.1).serve (served Φ.Rep α) r.2 from rfl, LawfulMonad.bind_assoc,
      Keygen.Couple.val_bind]
    exact step x st y h fun r s' l' h' => ih r s' l' h'
theorem tie : Tie := by
  intro ρ W Φ x α last A st
  have := st.1
  have mono {p p' : Prog Φ.Z Φ.V Bool} (h : ∀ g, fixed g p true = fixed g p' true) :
      lazy Φ.ν p (fun _ => none) true ≤ lazy Φ.ν p' (fun _ => none) true := by
    have z : lazy Φ.ν (pure false : Prog Φ.Z Φ.V Bool) (fun _ => none) true = 0 := PMF.pure_apply_of_ne _ _ nofun
    simpa only [z, one_mul, add_zero] using lazy_le Φ.ν p p' (pure false) 1 0 fun g => by
      rw [one_mul, add_zero]; exact (h g).le.trans le_self_add
  have same (g : (z : Φ.Z) → Φ.V z) : fixed g (play (opening.via Φ.text) (host x Φ) (fun f s => last f s.base) A) true =
      fixed g (play (setup.via Φ.text) (Model.host x Φ) last (lifted A)) true := by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, opening, Hop.via_map, fixed_map, avg_map]
    refine avg_same fun y _ => ?_
    simp only [comp_apply, fixed_run, lifted, run_lift]
    exact (fixed_run g (host x Φ) (fun a s => last a s.base) (A y.1) _).trans (val_tie x st (fun a s => fixed g (last a s) true)
      (A y.1) ⟨y.2, fun _ _ => none⟩ (fun _ => none) fun m hd => ⟨fun _ => rfl, by simp⟩)
  rw [chance_on, chance_on, le_antisymm (mono same) (mono fun g => (same g).symm)]
end Rime.BoundSessions.Model.Flags
