import RobustTables.Proof.Batches.Over.Local.Core
import RobustTables.Proof.Batches.Over.Local.Claims

/-! # The order of acts on two such states -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables.Run.Local (flat onto)
open RobustTools RobustTools.Extra
open MoulinTables.Run.Local
section General
variable {G : Setting} [G.Chosen] {E : Extra G} (X : G.Profile) (M : G.Program → G.Matching) {as : Tags G} {k k' : Known G} {s s' : E.Sim} {i : G.H} {n : ℕ}
  {m : E.Mem} {Q : Type} {R : Q → Type} {ok : Q → Prop} {up : (c : G.Both) → Prog Q R (Both.Ans G c)} {hash' : E.Hash → Prog Q R G.Dg}
  (hup : ∀ c, (∀ j x y, c ≠ .inl (.start j x y)) → Par ok Eq (up c) (up c)) (hh : ∀ z, Par ok Eq (hash' z) (hash' z)) (hM : Meet as k k')

/-- All runs in the public memory have their tags. -/
def Marked (as : Tags G) (m : E.Mem) : Prop := ∀ i n c, m.runs i n = some c → as i n = some (c.view.rid, c.req.prog)
theorem Marked.put (h : Marked as m) {m' : E.Mem} {u : Course G} (e : m'.runs = put m.runs i n (some u)) (a : as i n = some (u.view.rid, u.req.prog)) :
    Marked as m' := fun j l c hc => by
  rw [e, put_at] at hc
  split_ifs at hc with b
  · cases hc; rw [b.1, b.2]; exact a
  · exact h j l c hc
/-- Equal answers, and related states. -/
def Same (as : Tags G) (k k' : Known G) {β : Type} (a b : β × E.Mem × E.Sim) : Prop := a.1 = b.1 ∧ Pair as k k' a.2 b.2
include hh
theorem latches_par (a : E.locks.Act) : Par ok (fun x y => x = y ∧ x.2.runs = m.runs) (latches hash' True m a) (latches hash' True m a) :=
  ((Par.refl _).via fun _ _ => hh _).map fun _ _ e => ⟨e ▸ rfl, rfl⟩
variable (H : Sims as k k' s s') (hm : Marked as m)
include hup hM H hm
theorem commits_par {u : Course G} (a : as i n = some (u.view.rid, u.req.prog)) (check : Bool) : Par ok (Same as k k')
    (commits' X hash' (Extra.simulator X M up) m i n check u s) (commits' X hash' (Extra.simulator X M up) m i n check u s') := by
  unfold commits'
  refine .ite .rfl (fun _ => (entry_par X M H hM a hup m check).bind ?_) fun _ => .pure ⟨rfl, rfl, hm.put rfl a, H⟩
  rintro ⟨y, t⟩ ⟨_, t'⟩ ⟨rfl, r⟩
  exact Par.seq ((Par.refl _).via fun _ _ => hh _) fun _ => .pure ⟨rfl, rfl, hm.put rfl a, r⟩
theorem front_par (z : E.Ask) (q : match z with | .fix .. | .draw _ | .start .. | .result .. => False | _ => True) : Par ok (Same as k k')
    (front X (fun z => up (.inr (.hash z))) hash' (Extra.simulator X M up) True (.inr z) (m, s))
    (front X (fun z => up (.inr (.hash z))) hash' (Extra.simulator X M up) True (.inr z) (m, s')) := by
  have no : Par ok (Same as k k') (pure (Answer.refused, m, s) : Prog Q R (E.Answer × E.Mem × E.Sim)) (pure (Answer.refused, m, s')) := .pure ⟨rfl, rfl, hm, H⟩
  have run (i n) {f f' : Course G → Prog Q R (E.Answer × E.Mem × E.Sim)} (h : ∀ u, as i n = some (u.view.rid, u.req.prog) → Par ok (Same as k k') (f u) (f' u)) :
      Par ok (Same as k k') ((m.runs i n).elim (pure (.refused, m, s)) f) ((m.runs i n).elim (pure (.refused, m, s')) f') := by
    rcases e : m.runs i n with _ | u
    exacts [no, h u (hm _ _ _ e)]
  cases z with
  | fix | draw | start | result => exact q.elim
  | root i n ρ => exact run i n fun u a => .ite .rfl (fun _ => .pure ⟨rfl, rfl, hm, H⟩) fun _ => no
  | list i n l =>
    refine run i n fun u a => .ite .rfl (fun _ => Par.seq ((Par.refl _).via fun _ _ => hh _) fun r => ?_) fun _ => no
    have hm' : Marked as { m with tally := r.2 } := hm
    refine .ite .rfl (fun _ => .pure ⟨rfl, rfl, hm', H⟩) fun _ => .ite .rfl (fun _ => .pure ⟨rfl, rfl, hm'.put rfl a, H⟩) fun _ =>
      .ite .rfl (fun _ => (latches_par hh _).map ?_) fun _ => (latches_par hh _).bind ?_
    · rintro y _ ⟨rfl, e⟩
      exact ⟨rfl, rfl, hm'.put (congrArg (put · i n _) e) a, H⟩
    · rintro y _ ⟨rfl, e⟩
      refine (go_par X M H hM hup).bind ?_
      rintro ⟨x, t⟩ ⟨_, t'⟩ ⟨rfl, r⟩
      exact .pure ⟨rfl, rfl, hm'.put (congrArg (put · i n _) e) a, r⟩
  | reply i n e =>
    refine run i n fun u a => .ite .rfl (fun _ => .ite .rfl (fun _ => .pure ⟨rfl, rfl, hm.put rfl a, H⟩) fun _ => (reply_par X M H hM hup e).bind ?_) fun _ => no
    rintro ⟨x, t⟩ ⟨_, t'⟩ ⟨rfl, r, tag⟩
    rcases x with _ | ⟨v, _ | y⟩
    · exact .pure ⟨rfl, rfl, hm.put rfl a, r⟩
    all_goals
      obtain ⟨P, b⟩ := tag _ rfl
      have a' : as i n = some (v.rid, u.req.prog) := by rw [a, (Prod.mk.inj (Option.some.inj (a.symm.trans b))).1]
    · exact (commits_par X M hup hh hM r hm (u := { u with view := v, phase := .closing, notes := _ }) a' true).map fun _ _ c => ⟨by rw [c.1], c.2⟩
    · exact .pure ⟨rfl, rfl, hm.put rfl a', r⟩
  | ready i n pre =>
    refine run i n fun u a => .ite .rfl (fun _ => (latches_par hh _).bind ?_) fun _ => no
    rintro y _ ⟨rfl, e⟩
    exact .ite .rfl (fun _ => (finish_par X M H hM hup).map fun _ _ r => ⟨rfl, rfl, hm.put (congrArg (put · i n _) e) a, r⟩)
      fun _ => .pure ⟨rfl, rfl, fun j l c hc => hm j l c (e ▸ hc), H⟩
  | «open» i n =>
    exact run i n fun u a => .ite .rfl (fun _ => (shows_par X M H hM a hup m).map fun _ _ r => ⟨by rw [r.1], rfl, hm.put rfl a, r.2⟩) fun _ => no
  | pads i n r => exact run i n fun u a => .ite .rfl (fun _ => .pure ⟨by rw [pads_eq X M H hM a], rfl, hm, H⟩) fun _ => no
  | entry i n => exact run i n fun u a => .ite .rfl (fun _ => .pure ⟨rfl, rfl, hm, H⟩) fun _ => no
omit hup hh hM hm in
/-- A new tag for a run that had none. -/
theorem Sims.tag (e : as i n = none) (x) : Sims (put as i n x) k k' s s' := by
  have keep {j l y} (h : as j l = some y) : put as i n x j l = some y := by
    rw [put_at, if_neg, h]
    rintro ⟨rfl, rfl⟩; rw [e] at h; cases h
  exact ⟨H.known, H.same, H.world, fun j l c h => keep (H.base j l c h), fun j l c h => keep (H.live j l c h), H.verdict⟩
end General

open MoulinTables MoulinTables.Run
section
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
theorem up_par (c : (F.setting C C').Both) (h : ∀ j x y, c ≠ .inl (.start j x y)) : Par NoStart Eq (up (E := E) c) (up c) := by
  have : NoStart (E := E) (Sum.inl c) := by
    rcases c with c | c
    · cases c <;> first | exact True.intro | exact h _ _ _ rfl
    · exact True.intro
  exact Par.call this
theorem hash_call (z : E.Hash) : Par NoStart Eq (call (R := Lower.Ans) (Sum.inr z : Lower E)) (call (R := Lower.Ans) (Sum.inr z : Lower E)) :=
  Par.call (z := (Sum.inr z : Lower E)) True.intro
end
theorem quietPar : QuietPar := by
  rintro p F C C' E X z as k k' ⟨m, s⟩ ⟨m', s'⟩ q hM ⟨e, hm, H⟩
  obtain rfl : m = m' := e.symm
  rcases z with (z | z) | z
  · exact (up_par (.inr (.hash z)) nofun).map fun _ _ e => ⟨e, rfl, hm, H⟩
  · exact (hash_call z).map fun _ _ e => ⟨e, rfl, hm, H⟩
  · exact front_par X.profile matching up_par hash_call hM H hm z (by cases z <;> exact q)
theorem joinPar : JoinPar := by
  rintro p F C C' E X j t rid n y as k k' ⟨m, s⟩ ⟨m', s'⟩ py e hM ⟨e', hm, H⟩
  obtain rfl : m = m' := e'.symm
  have H' := H.tag e (some (rid, y.prog))
  have a : put as j n (some (rid, y.prog)) j n = some (rid, y.prog) := by rw [put_at, if_pos ⟨rfl, rfl⟩]
  have hm' : Marked (put as j n (some (rid, y.prog))) m := fun i l c h => by
    have := hm i l c h
    rw [put_at, if_neg, this]
    rintro ⟨rfl, rfl⟩; rw [e] at this; cases this
  simp only [joinCode, py, Option.elim_some]
  rw [H'.base_eq]
  refine (adv_par up_par (started_par X.profile matching H'.tagged py a (H'.meet hM _ _ _ _ a))).bind fun o o' r => ?_
  exact commits_par X.profile matching up_par hash_call hM (H'.rebase' r) hm' a false

end RobustTables.Batch.Over.Near
