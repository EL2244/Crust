import Glaze.Game.Quantum.Proof.Tosses.Plan
import MoulinUnaided.Proof.EngineWire.RealStreams
import Common.Tools.Same
import Common.Tools.OracleTable
/-! # The tables of `G` move from the state of the real host to an oracle -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open scoped ENNReal

/-! ## A host with a table in its state, and a host on private oracles -/
section
variable {Q Q' Z σ τ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem back {h : (x : Q) → σ → PMF (R x × σ)} {a : α} {s : σ} {f : α × σ → β} {x : PMF β} (e : x = .pure (f (a, s))) :
    x = (lawWith h (pure a) s).map f := e.trans (PMF.pure_map ..).symm
/-- Calls of private oracles alone do not reach the host below. -/
theorem lawWith_kept (g : (y : Q') → σ → PMF (R' y × σ)) (p : Prog Z V β) (T : Tab V) (s : σ) :
    lawWith g ((p.via fun z => call (R := Two R' V) (.inr z)).serve (keeps ν) T) s = (lawWith (ro ν) p T).map (·, s) := by
  induction p generalizing T with
  | ret a => exact back rfl
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show lawWith g (keeps ν (.inr z) T >>= fun r => ((k r.1).via _).serve (keeps ν) r.2) s = PMF.map _ (PMF.bind _ _)
    rw [PMF.map_bind, keeps]
    cases h : T z with
    | some v => rw [ro_some ν h, PMF.pure_bind]; exact ih v T
    | none => rw [ro_none ν h, PMF.bind_map]; exact congrArg (ν z).bind (funext fun v => ih v _)
theorem leaves_via {P : β → Prop} {p : Prog Z V β} (h : Leaves P p) (r : (z : Z) → Prog Q' R' (V z)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    show Leaves P (r z >>= fun v => (k v).via r)
    generalize r z = q
    induction q with
    | ret v => exact ih v (h v)
    | draw l f ih' => exact ih'
    | ask y f ih' => exact ih'
theorem leaves_serve {P : β → Prop} {p : Prog Q R β} (h : Leaves P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (P ·.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask z f ih =>
    show Leaves _ (k z s >>= fun v => (f v.1).serve k v.2)
    generalize k z s = q
    induction q with
    | ret v => exact ih v.1 (h v.1) v.2
    | draw l f ih' => exact ih'
    | ask y f ih' => exact ih'
/-- A simulation by steps. The state of `h` is `abs` of the state of `h'` and of the table of its private oracles. -/
theorem same_of_steps (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)) (abs : τ → Tab V → σ)
    (Inv : τ → Prop) (keep : ∀ x t, Inv t → Leaves (Inv ·.2) (h' x t))
    (step : ∀ x t T, Inv t → (h x (abs t T)).Same ((fun r => (r.1.1, abs r.1.2 r.2)) <$> (h' x t).serve (keeps ν) T))
    (p : Prog Q R α) (t : τ) (T : Tab V) (i : Inv t) :
    (p.serve h (abs t T)).Same ((fun r => (r.1.1, abs r.1.2 r.2)) <$> (p.serve h' t).serve (keeps ν) T) := by
  induction p generalizing t T with
  | ret a => exact .refl _
  | draw l k ih => exact fun _ g s => congrArg l.bind (funext fun b => ih b t T i _ g s)
  | ask x k ih =>
    intro κ g s
    show lawWith g (h x (abs t T) >>= fun r => (k r.1).serve h r.2) s =
      lawWith g (_ <$> Prog.serve (keeps ν) (h' x t >>= fun r => (k r.1).serve h' r.2) T) s
    rw [serve_seq, _root_.map_bind, lawWith_seq, lawWith_seq, step x t T i, lawWith_map, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1.1.1 _ _ (lawWith_leaves (leaves_serve (keep x t i) _ _) s r hr) _ g _
end

variable {P : Plan}
/-- The state `w` with the table `T` as its tables of `G`. -/
def merged (w : State P) (T : Tab (Hash.Ans P)) : State P :=
  { w with com := fun a => T (.commit a.1 a.2.1 a.2.2), toss := fun a => T (.toss a.1 a.2), crs := fun m => T (.crs m) }
/-- Nothing is written, and no opening is pending. -/
structure Blank (w : State P) : Prop where
  (com : w.com = fun _ => none) (toss : w.toss = fun _ => none) (crs : w.crs = fun _ => none) (calm : ∀ a c, w.vowed a ≠ some (c, none))
theorem blank_init : Blank (State.init P) := ⟨rfl, rfl, rfl, nofun⟩
theorem merged_init : merged (State.init P) (fun _ => none) = .init P := rfl
variable {w u : State P} (T : Tab (Hash.Ans P))
theorem Blank.answer (b : Blank w) (x : Hash P) : answer (direct P) w x = call x := by
  cases x <;> simp only [Tossing.answer, b.com, b.toss, b.crs] <;> rfl
theorem moved_hash (x : Hash P) : Tosses.hash x (merged u T) = (ro (hashLaw P) x T).map fun r => (r.1, merged u r.2) := by
  cases h : T x with
  | some v =>
    rw [ro_some _ h, PMF.pure_map]
    cases x <;> rw [Tosses.hash, value_some_r _ (by exact h), PMF.pure_map] <;> rfl
  | none =>
    rw [ro_none _ h, PMF.map_comp]
    cases x <;> rw [Tosses.hash, value_none_r _ (by exact h), PMF.map_comp] <;> refine congrArg (PMF.map · _) (funext fun v => ?_) <;>
      simp only [Function.comp, merged, Prod.mk.injEq, State.mk.injEq, true_and, and_true]
    · refine ⟨funext fun a => ?_, funext fun a => (update_of_ne (by simp) ..).symm, funext fun a => (update_of_ne (by simp) ..).symm⟩
      rename_i s j r
      by_cases e : a = (s, j, r)
      · subst e; simp
      · exact (update_other _ e _).trans (update_of_ne (by simpa [Prod.ext_iff] using e) ..).symm
    · refine ⟨funext fun a => (update_of_ne (by simp) ..).symm, funext fun a => ?_, funext fun a => (update_of_ne (by simp) ..).symm⟩
      rename_i s m
      by_cases e : a = (s, m)
      · subst e; simp
      · exact (update_other _ e _).trans (update_of_ne (by simpa [Prod.ext_iff] using e) ..).symm
    · refine ⟨funext fun a => (update_of_ne (by simp) ..).symm, funext fun a => (update_of_ne (by simp) ..).symm, funext fun a => ?_⟩
      rename_i m
      by_cases e : a = m
      · subst e; simp
      · rw [update_of_ne e, update_of_ne (by simpa using e)]
theorem moved_total (b : Blank w) (s k r) : ∀ (l m) (T : Tab (Hash.Ans P)), Tosses.total s k r l m (merged u T) =
    (lawWith (ro (hashLaw P)) (total (direct P) w s k r l m) T).map fun r => (r.1, merged u r.2)
  | [], _, _ => back rfl
  | j :: l, m, T => by
    rw [Tosses.total, total, moved_hash, b.answer, PMF.bind_map]
    erw [lawWith_call_seq, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    dsimp only [Function.comp]
    split_ifs
    exacts [moved_total b s k r l _ _, back rfl]
theorem moved_expand (b : Blank w) (s m) : Tosses.expand s m (merged u T) =
    (lawWith (ro (hashLaw P)) (some <$> expand (direct P) w s m) T).map fun r => (r.1, merged u r.2) := by
  rw [Tosses.expand, expand, moved_hash, b.answer, b.answer, PMF.bind_map, _root_.map_bind]
  erw [lawWith_call_seq, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  dsimp only [Function.comp]
  split_ifs
  · rw [moved_hash, lawWith_map, lawWith_map]
    erw [lawWith_call]
    simp only [PMF.map_comp]; rfl
  · exact back rfl
/-- **One step of the real host**, with its tables in the oracle. -/
theorem moved_host (b : Blank w) (x : Call P) : Tosses.host true x (merged w T) =
    (lawWith (ro (hashLaw P)) (host (direct P) true x w) T).map fun r => (r.1.1, merged r.1.2 r.2) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · rw [Tosses.host, host, moved_hash, b.answer, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [Tosses.host, host, true_or, if_true, show (merged w T).vowed = w.vowed from rfl]
    rcases w.vowed (s, j) with _ | c
    · simp only [Tosses.vow, vow, b.answer, lawWith_sample_seq, PMF.map_bind, moved_hash, PMF.map_comp]
      refine congrArg _ (funext fun x => congrArg _ (funext fun r => ?_))
      erw [lawWith_call_seq, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun y => back rfl)
    · exact back rfl
  · simp only [Tosses.host, host, show (merged w T).vowed = w.vowed from rfl]
    rcases e : w.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [back rfl, absurd e (b.calm _ _), back rfl]
  · rw [Tosses.host, host, moved_total b, PMF.bind_map, lawWith_map, PMF.map_comp, lawWith_seq, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    obtain ⟨_ | m, T'⟩ := y
    · exact back rfl
    dsimp only [Function.comp]
    rw [show (merged w T').done = w.done from rfl]
    rcases w.done s with _ | ⟨k', v⟩
    · exact moved_expand T' b s m
    · dsimp only; split_ifs
      exacts [back rfl, moved_expand T' b s m]
theorem leaves_map {Z β γ : Type} {V : Z → Type} {Q : γ → Prop} {f : β → γ} (h : ∀ a, Q (f a)) (p : Prog Z V β) : Leaves Q (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem blank_host {Z : Type} {V : Z → Type} (σ : Source P V) (b : Blank w) (x : Call P) : Leaves (Blank ·.2) (host σ true x w) := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, r⟩
  · exact leaves_map (Q := fun y : _ × State P => Blank y.2) (f := (·, w)) (fun _ => b) _
  · simp only [host, true_or, if_true]
    rcases w.vowed (s, j) with _ | c
    · refine fun x r => leaves_map (f := fun y : P.Fp × P.W => ((y.1, y.2 + P.enc x),
        { w with vowed := update w.vowed (s, j) (some ((y.1, y.2 + P.enc x), some r)) })) (fun y => ⟨b.com, b.toss, b.crs, fun a c => ?_⟩) _
      by_cases e : a = (s, j)
      · subst e; simp
      · simpa [e] using b.calm a c
    · exact b
  · simp only [host]
    rcases e : w.vowed (s, j) with _ | ⟨c, _ | r⟩
    exacts [b, absurd e (b.calm _ _), b]
  · exact leaves_map (Q := fun y : _ × State P => Blank y.2) (f := (·, w)) (fun _ => b) _
section
variable {Q' α : Type} {R' : Q' → Type}
/-- The real host on `G` as a private oracle, beside calls of another kind. -/
def besides (R' : Q' → Type) (x : Call P) (w : State P) : Prog (Q' ⊕ Hash P) (Two R' (Hash.Ans P)) (x.Ans × State P) :=
  (host (direct P) true x w).via fun y => call (R := Two R' (Hash.Ans P)) (.inr y)
theorem blank_besides (b : Blank w) (x : Call P) : Leaves (Blank ·.2) (besides R' x w) := leaves_via (blank_host _ b x) _
/-- The step in the form that `same_of_steps` takes. -/
theorem moved_step (b : Blank w) (x : Call P) : (sample (Tosses.host true x (merged w T)) : Prog Q' R' _).Same
    ((fun r => (r.1.1, merged r.1.2 r.2)) <$> (besides R' x w).serve (keeps (hashLaw P)) T) := fun _ g s => by
  rw [lawWith_sample, lawWith_map, besides, lawWith_kept, moved_host T b, PMF.map_comp, PMF.map_comp]; rfl
theorem moved_same (p : Prog (Call P) (Call.Ans P) α) :
    (Prod.fst <$> p.serve (fun x z => (sample (Tosses.host true x z) : Prog Q' R' _)) (.init P)).Same
      (aside (hashLaw P) (Prod.fst <$> p.serve (besides R') (.init P))) := by
  have := (same_of_steps (hashLaw P) (fun x z => (sample (Tosses.host true x z) : Prog Q' R' _)) (besides R') merged Blank
    (fun x _ b => blank_besides b x) (fun x _ T b => moved_step T b x) p _ (fun _ => none) blank_init).map Prod.fst
  rw [aside, Common.serve_map, Functor.map_map]
  rwa [Functor.map_map] at this
end
theorem moved_run {α : Type} (p : Prog (Call P) (Call.Ans P) α) (b : Blank w) : lawWith (Tosses.host true) p (merged w T) =
    (lawWith (ro (hashLaw P)) (p.serve (host (direct P) true) w) T).map fun r => (r.1.1, merged r.1.2 r.2) := by
  induction p generalizing w T with
  | ret a => exact back rfl
  | draw l k ih => exact (congrArg l.bind (funext fun y => ih y T b)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show PMF.bind _ _ = PMF.map _ (lawWith _ (host (direct P) true x w >>= _) T)
    rw [moved_host T b, PMF.bind_map, lawWith_seq, PMF.map_bind]
    exact bind_congr_support _ fun r hr => ih _ _ (lawWith_leaves (blank_host _ b x) T r hr)
theorem lazy_ro {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V β) (T : Tab V) :
    lazy ν p T = (lawWith (ro ν) p T).map Prod.fst := lazy_eq_lawWith ..
theorem moved : Moved := fun P B => by
  have e := moved_run (fun _ => none) (B ()) (blank_init (P := P))
  rw [merged_init] at e
  rw [realGame, Moment.chance_box, wins, lazy_ro, lawWith_map, e, Moment.rest, bind_pure_comp]
  refine congrArg ENNReal.toReal ?_
  erw [lawWith_map]
  simp only [PMF.map_comp]
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun r => ?_
  obtain ⟨⟨_ | _, _⟩, _⟩ := r <;> simp

theorem steady : Steady := fun P real => by
  refine ⟨?_, ?_, ?_⟩ <;> rintro (x | _ | _ | _) z hx <;> try cases hx
  all_goals
    refine ⟨answer _ z x, ?_, rfl⟩
    cases x <;> simp only [answer]
    · cases z.com _
      exacts [by first | exact ⟨rfl, Nat.one_pos, fun _ => trivial⟩ | exact ⟨rfl, Nat.two_pos, fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩, trivial]
    · cases z.toss _
      exacts [⟨rfl, Nat.succ_pos _, fun _ => trivial⟩, trivial]
    · cases z.crs _
      exacts [⟨rfl, Nat.succ_pos _, fun _ => trivial⟩, trivial]
end Glaze.Game.Quantum.Tossing
