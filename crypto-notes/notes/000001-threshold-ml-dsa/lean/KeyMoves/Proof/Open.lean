import KeyMoves.Proof.OpenDid
import KeyMoves.Proof.Top

/-! # An environment can keep the veiled state itself, so showing it gives nothing -/
noncomputable section
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {σ α β : Type}

/-- The veiled state after an act and its reply. -/
def trackReply (D : Design T) (x : Act T) (b : State T) : Reply T → State T
  | none => b
  | some r => { track D x { b with logs := {} } with logs := r.2 }
/-- The environment that adds the veiled state to each reply. -/
def adding (D : Design T) (x : Act T) (b : State T) : Environment T (Shown T × State T) :=
  .ask x fun r => .ret ((r, trackReply D x b r), trackReply D x b r)
theorem adding_calls {m : Act T → Bool} {A : Watcher T α} {q} (h : Law.Calls m A q) (b) : Law.Calls m (Prod.fst <$> A.serve (adding D) b) q := by
  induction A generalizing q b with
  | ret a => trivial
  | draw p f ih => exact fun y hy => ih y (h y hy) b
  | ask x f ih => exact ⟨h.1, fun r => ih _ (h.2 _) _⟩
theorem tab_congr {p : Tab T α} {f g : α → Tab T β} (h : ∀ a, TabCan p a → f a = g a) : p.bind f = p.bind g := by
  induction p with
  | ret a => exact h a rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b fun a e => h a ⟨b, e⟩)
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b fun a e => h a ⟨b, e⟩)
theorem serve_adding {view : σ → State T} {h : Act T → σ → Tab T (Reply T × σ)}
    (hh : ∀ x s r, TabCan (h x s) r → (view r.2).veil = trackReply D x (view s).veil r.1) (A : Watcher T α) (s : σ) :
    A.serve (showing view h) s = (Prod.fst <$> A.serve (adding D) (view s).veil).serve h s := by
  induction A generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (Law.map_bind ..).trans (tab_congr fun r hr => ?_)
    rw [ih, hh x s r hr]; rfl

theorem host_tracks {logs : σ → Logs T} {view : σ → State T} {f : (ℕ → T.V) → Act T → σ → Code T (List (Val T) × σ)} (hl : ∀ s, logs s = (view s).logs)
    (hf : ∀ k x s r, Can (f k x s) r → (view r.2).mute = track D x (view s).mute) (x z r) (e : TabCan (keyed (fun k => host logs (f k)) x z) r) :
    (view r.2.1).veil = trackReply D x (view z.1).veil r.1 := by
  obtain ⟨b, hb, rfl⟩ := (tabCan_bind ..).1 e
  obtain ⟨_ | y, h, rfl⟩ := (tabCan_bind ..).1 hb
  · rfl
  · refine Eq.trans ?_ (congrArg (fun s : State T => ({ s with logs := logs y.2 } : State T)) (hf _ x z.1 y h))
    rw [hl]; rfl
theorem ideal_mute (k : ℕ → T.V) (x : Act T) (z : State T × Named T) : ∀ r, Can (idealStep D C k x z) r → r.2.1.mute = track D x z.1.mute := by
  cases x
  case point | piece | stream | link =>
    simp only [idealStep]
    repeat' first | exact ends_pure rfl | with_reducible refine ends_bind fun _ => ?_ | split
  all_goals exact ends_map fun _ h => h.mute

theorem realizesOpen : RealizesOpen := fun T D C e₁ e₂ e₃ q₁ q₂ q₃ A hD hC h₁ h₂ h₃ => by
  have := realizes T D C e₁ e₂ e₃ q₁ q₂ q₃ (Prod.fst <$> A.serve (adding D) ({} : State T).veil) hD hC (adding_calls h₁ _) (adding_calls h₂ _) (adding_calls h₃ _)
  have a := serve_adding (D := D) (view := fun z : State T × (ℕ → T.V) => z.1) (h := keyed (real D C))
    (host_tracks (view := id) (f := step D C) (fun _ => rfl) fun _ _ _ _ h => h.mute) A ({}, 0)
  have b := serve_adding (D := D) (view := fun z : (State T × Named T) × (ℕ → T.V) => z.1.1) (h := keyed (ideal D C))
    (host_tracks (view := Prod.fst) (f := idealStep D C) (fun _ => rfl) ideal_mute) A (({}, {}), 0)
  rwa [watch, watch, realOpen, idealOpen, a, b]

end KeyMoves
