import MoulinMajority.Sealed.Adaptive.Late.Proof.Sane
import MoulinMajority.Adaptive.Proof.Wrap
/-! # The calls of the static adversary that name nothing -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap.Named
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {τ α β : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

/-- The host of the static game with late names. -/
def staticLate (K : Kit G τ) (g : Oracles) (C : Finset (Party G)) (x : Move G) (y : World G × Held G × τ) : PMF (x.Reply × World G × Held G × τ) :=
  K.static g C x (@World.late G (Bad.of C) Task.plan y.1 x, y.2)
/-- The move names nothing. -/
def Mute : Move G → Prop | .reply _ _ p => p.named = fun _ => none | _ => True
theorem rename_same [Bad] {ρ : Task G → Plan} {a : PrepRun G} {n : Names G} (h : Late.renamed a.own.1.named n = a.own.1.named) : a.rename ρ n = a := by
  unfold PrepRun.rename
  dsimp only
  split_ifs
  swap; · rfl
  obtain ⟨i, d, ⟨⟨nm, rc, sp⟩, v⟩, log, wait, res⟩ := a
  dsimp only at h ⊢
  rw [h]
  rcases log with _ | ⟨y, l⟩
  · rfl
  · simp only [sub_self, add_zero, List.modifyHead_cons]
theorem late_same [Bad] {ρ : Task G → Plan} {w : World G} {c r} {p : Private G} (h : ∀ a ∈ w.runs[c]?, a.rename ρ p.named = a) :
    w.late ρ (.reply c r p) = w := by
  have : w.runs.modify c (·.rename ρ p.named) = w.runs := List.ext_getElem? fun n => by
    rw [List.getElem?_modify]
    rcases e : w.runs[n]? with _ | a
    · rfl
    · show some (if c = n then _ else a) = some a
      split_ifs with u
      · rw [h a (u ▸ e)]
      · rfl
  simp only [World.late, this]
theorem late_mute [Bad] {ρ : Task G → Plan} {w : World G} {x : Move G} (h : Mute x) : w.late ρ x = w := by
  cases x with
  | reply c r p =>
    refine late_same fun a _ => rename_same (funext fun j => ?_)
    rw [Late.renamed, show p.named = _ from h]
    simp
  | _ => rfl
/-- All calls of the program name nothing. -/
def Calm : Calls G α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Calm (k b)
  | .ask x k => Mute x ∧ ∀ r, Calm (k r)
theorem Calm.law {p : Calls G α} (h : Calm p) (y) : lawWith (staticLate K g C) p y = lawWith (K.static g C) p y := by
  induction p generalizing y with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b) y)
  | ask x k ih =>
    have e : staticLate K g C x y = K.static g C x y := by rw [staticLate, @late_mute G (Bad.of C) _ _ _ h.1]
    show (staticLate K g C x y).bind _ = (K.static g C x y).bind _
    rw [e]
    exact congrArg _ (funext fun r => ih r.1 (h.2 _) _)
theorem Calm.pure (a : α) : Calm (pure a : Calls G α) := trivial
theorem Calm.bind {p : Calls G α} {f : α → Calls G β} (h : Calm p) (hf : ∀ a, Calm (f a)) : Calm (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Calm.map {p : Calls G α} (f : α → β) (h : Calm p) : Calm (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => trivial
theorem Calm.call {x : Move G} (h : Mute x) : Calm (call x : Calls G x.Reply) := ⟨h, fun _ => trivial⟩
theorem Calm.sample (p : PMF α) : Calm (sample p : Calls G α) := fun _ => trivial
theorem Calm.elim {o : Option β} {p : Calls G α} {f : β → Calls G α} (h : Calm p) (hf : ∀ b, Calm (f b)) : Calm (o.elim p f) := by
  cases o; exacts [h, hf _]
theorem Calm.ite {c : Prop} {_ : Decidable c} {p q : Calls G α} (h : Calm p) (h' : Calm q) : Calm (if c then p else q) := by
  split; exacts [h, h']
theorem calm_drive {s c a p} {x : Calls G (Response G)} (h : Calm x) : Calm (drive g C s c a p x) := h.bind fun _ => trivial
theorem calm_enter {s e i r} : Calm (enterB g C s e i r) := by
  unfold enterB
  dsimp only
  split_ifs
  · exact (Calm.sample _).bind fun _ => calm_drive (.call trivial)
  · exact (Calm.pure _).bind fun _ => calm_drive (.call trivial)
theorem calm_draws {w d} : Calm (draws C w d) := Calm.elim trivial fun _ => .ite trivial ((Calm.sample _).map _)
theorem calm_pass {b w c a κ r} : Calm (passB g C b w c a κ r) := by
  refine Calm.elim trivial fun I => ?_
  have one (n) : Calm (call (Move.reply n r blank) : Calls G _) := .call (x := Move.reply n r blank) rfl
  dsimp only
  split_ifs
  all_goals first
    | exact (Calm.pure _).bind fun _ => trivial
    | exact (Calm.pure _).bind fun _ => calm_enter.map _
    | exact ((one _).map _).bind fun _ => trivial
    | exact ((one _).map _).bind fun _ => calm_enter.map _
theorem calm_play {x : Act G} (h : ∀ c r p, x ≠ .move (.reply c r p)) (b : Mind G) : Calm (play g C x b) := by
  match x with
  | .fall j => trivial
  | .move (.reply c r p) => exact (h c r p rfl).elim
  | .move .look => trivial
  | .move (.online (.ora _)) => trivial
  | .move (.online .look) => trivial
  | .move (.start j t) =>
    refine Calm.map _ (.ite (.ite trivial (.map _ ?_)) trivial)
    refine ⟨?_, fun _ => trivial⟩
    split_ifs <;> trivial
  | .move (.abort c) => exact Calm.map _ (.elim trivial fun _ => .ite (.ite trivial (.map _ (.call trivial))) trivial)
  | .move (.online (.next c r p)) =>
    refine Calm.map _ (.elim trivial fun _ => .elim trivial fun y => ?_)
    cases y
    exacts [.ite trivial (.map _ (.call trivial)), calm_drive (.call trivial)]
  | .move (.online (.sign c ts msg)) =>
    exact Calm.map _ (.elim trivial fun _ => .elim trivial fun _ => .ite (.ite trivial (.map _ (calm_drive (.call trivial)))) trivial)
/-- What follows the reply to the static run. -/
def goRest (g : Oracles) (C F : Finset (Party G)) (b : Mind G) (a : PrepRun G) (c : ℕ) (r : Broadcast G) (p : Private G)
    (q : PreCommit G (PrepResult G)) (w : World G) (v : ℕ → Common.Pair) (ρ : Response G) : Calls G (Option (Response G × Mind G)) :=
  let a' := @heard (Bad.of F) G a r p v
  match q with
  | .send s k =>
    let m := if a.party ∈ C then s.body (ownAt F w a') else body ρ
    let y := a'.send s m k w.tags
    pure (some (.sent m, { b with z := { b.z with w := { w with runs := w.runs.set c y.1, tags := y.2 } } }))
  | .done κ => passB g C b w c a' κ r
  | _ => pure (some (.quiet, { b with z := { b.z with w := { w with runs := w.runs.set c a' } } }))
theorem calm_rest {b a c r p q w v ρ} : Calm (goRest g C F b a c r p q w v ρ) := by
  unfold goRest
  cases q
  exacts [calm_pass, trivial, trivial, trivial]
theorem goB_parts {w₀ b a c r p q} : goB g C F w₀ b a c r p q = draws C w₀ (took a r).transcript >>= fun w =>
    (if a.party ∈ C ∧ Draws a then nth <$> sample (each 64 fun _ => dither a.transcript.task.roundingRow) else pure a.own.2) >>= fun v =>
    (if a.party ∉ C ∧ c ∉ b.slots then call (Move.reply c r (told C (ownAt F w (@heard (Bad.of F) G a r p v)) p)) else pure Response.quiet) >>=
      goRest g C F b a c r p q w v := by
  unfold goB goRest
  congr 1; funext w
  cases q <;> dsimp only <;> split_ifs <;> rfl
theorem calm_go {w₀ b a c r p q} (h : a.party ∈ C ∨ c ∈ b.slots) : Calm (goB g C F w₀ b a c r p q) := by
  rw [goB_parts]
  refine calm_draws.bind fun w => Calm.bind (.ite ((Calm.sample _).map _) (.pure _)) fun v => ?_
  rw [if_neg fun u => h.elim u.1 u.2]
  exact (Calm.pure _).bind fun _ => calm_rest
end MoulinMajority.Adaptive.Wrap.Named
