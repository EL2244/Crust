import Rime.Proof.Identity.Game.ShakeFlat
import Rime.Proof.Identity.Game.ShakeTokenHeld
open Rime.Model
noncomputable section
namespace Rime.Shake.Identity.Token
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge Rime.Shake.Swing
variable {ρ : Row} {σ α β VK Z : Type} {V : Z → Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
theorem cp_serve {Q τ : Type} {R : Q → Type} {g : (z : Z) → V z} {c : Q → Prop} {h : (x : Q) → τ → Prog Z V (R x × τ)} {I : τ → τ → Prop}
    (e : ∀ x t t', c x → I t t' → Cp g (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (h x t) (h x t')) {p : Prog Q R α} (a : Swing.Asks c p) :
    ∀ t t', I t t' → Cp g (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (p.serve h t) (p.serve h t') := by
  induction p with
  | ret b => exact fun t t' i => cp_pure ⟨rfl, i⟩
  | draw q k ih => exact fun t t' i => cp_draw fun b => ih b (a b) t t' i
  | ask x k ih => exact fun t t' i => (e x t t' a.1 i).bind fun r r' u => u.1 ▸ ih r.1 (a.2 _) r.2 r'.2 u.2
theorem Less.trans {s t u : Now (Tm W₀ lab σ)} (h : Less s t) (h' : Less t u) : Less s u := fun m z e => h m z (h' m z e)
def Still : Model.Move ρ (marked W₀ lab σ) → Prop | .deliver .. | .ack .. => False | _ => True
def Sends' {O : Type} : (O ⊕ Send ρ (marked W₀ lab σ)) ⊕ _root_.Empty → Prop | .inl (.inr y) => Quiet y.call | _ => False
theorem still_asks {O : Type} {Rep : O → Type} {y : Model.Move ρ (marked W₀ lab σ)} (n : Still y) (L : Links) :
    Swing.Asks Sends' (Model.relay (Rep := Rep) y L) := by
  have f (m s) : Swing.Asks Sends' (fresh (ρ := ρ) (W := marked W₀ lab σ) (Rep := Rep) m s) := ⟨trivial, fun _ => trivial⟩
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | _ | _⟩
  · rw [Model.relay]; split; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  · exact ⟨trivial, fun _ => trivial⟩
  · exact n.elim
  · exact ⟨trivial, fun _ => trivial⟩
  · exact n.elim
  · exact ⟨trivial, fun _ => trivial⟩
  · rw [Model.relay]; split
    · refine ⟨trivial, fun r => ?_⟩
      cases r with
      | none => trivial
      | some y => exact (f ..).bind fun _ => trivial
    · trivial
  all_goals rw [Model.relay]; split; exacts [⟨trivial, fun _ => trivial⟩, trivial]
abbrev St (W₀ : World ρ.n) (lab : Key ↪ VK) (σ : Type) := (Fin ρ.n → Key) × All ρ (marked W₀ lab σ)
abbrev St.now (t : St W₀ lab σ) : Now (Tm W₀ lab σ) := t.2.2.2.2.2
def Upper (t t' : St W₀ lab σ) : Prop := t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ t.2.2.2.2.1 = t'.2.2.2.2.1
def runAt : Model.Move ρ (marked W₀ lab σ) → St W₀ lab σ → ℕ | .start _, s => s.now.1.runs.length | .deliver m _, _ => m | _, _ => 0
variable (C : Whole.Coding (Tm W₀ lab σ)) (S : Coded C.L VK σ) (use : Bool)
def pHost (new : Bool) : (c : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → St W₀ lab σ →
    Prog Ground (GroundAns C) (Mid ρ (marked W₀ lab σ) σ C.L c × St W₀ lab σ)
  | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> flatBy C.L (readingAt C (runAt y s)) y s.2
  | .inr c, s => (·, s) <$> want C S new s.1 c
def pFirst : Prog Ground (GroundAns C) (Keys ρ (marked W₀ lab σ) × St W₀ lab σ) := do
  let xi ← sample (unif (Fin ρ.n → Key))
  let vks ← hashes C (each ρ.n fun j => if j ∈ W₀.C then pure (lab 0) else S.key (xi j))
  pure ((Shell.begin (T := Tm W₀ lab σ) fun j => vks j.1).1, xi, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, (), (), none,
    (Shell.begin fun j => vks j.1).2)
theorem probe_eq (i new) : probe C S use i new = .on (groundLaw C) (pFirst C S) (pHost C S new) fun f s => Swing.ends C use i f s.2 := by
  unfold probe
  congr 1
  · funext c s
    rcases c with (z | y) | c
    · rfl
    · refine congrArg (Functor.map fun r => (r.1, s.1, r.2)) ((moving_flat C use y s.2).trans ?_)
      cases y <;> rfl
    · rfl
  · exact funext₂ fun f s => found_ends use i f s.2
theorem stamps (m : ℕ) : Stamps (readingAt C m) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
variable {C S use} {g : (z : Ground) → GroundAns C z} {t t' : St W₀ lab σ}
theorem cp_still {y : Model.Move ρ (marked W₀ lab σ)} (n : Still y) (u : Upper t t') (h : en t.now = en t'.now) :
    Cp g (fun r r' => r.1 = r'.1 ∧ Upper r.2 r'.2 ∧ Keeps t.now t'.now r.2.now r'.2.now)
      (pHost C S false (.inl (.inr y)) t) (pHost C S true (.inl (.inr y)) t') := by
  have run : runAt y t' = runAt y t := by
    cases y <;> try rfl
    simp only [runAt]
    simpa [en, er] using (congrArg (·.1.runs.length) h).symm
  obtain ⟨xi, L, a⟩ := t; obtain ⟨xi', L', a'⟩ := t'
  obtain ⟨rfl, rfl, u⟩ : xi = xi' ∧ L = L' ∧ _ := u
  rw [pHost, pHost, run]
  refine ((cp_serve (I := fun b b' : Rest ρ (marked W₀ lab σ) => b.2.2.1 = b'.2.2.1 ∧ Keeps a.2.2.2 a'.2.2.2 b.2.2.2 b'.2.2.2) ?_
    (still_asks n L) a a' ⟨u, h, Less.refl _, Less.refl _⟩).map (S := fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧
      r.2.2.2.2.1 = r'.2.2.2.2.1 ∧ Keeps a.2.2.2 a'.2.2.2 r.2.2.2.2.2 r'.2.2.2.2.2)
    fun _ _ e => ⟨congrArg (·.1) e.1, congrArg (·.2) e.1, e.2⟩).map fun _ _ e => ⟨e.1, ⟨rfl, e.2.1, e.2.2.1⟩, e.2.2.2⟩
  rintro ((_ | x) | _) b b' q i <;> try exact q.elim
  exact (cp_quiet q i.2.1).map fun r r' e => ⟨e.1, by dsimp only; rw [e.1, i.1], e.2.1, i.2.2.1.trans e.2.2.1, i.2.2.2.trans e.2.2.2⟩
abbrev St.put (t : St W₀ lab σ) (s : Now (Tm W₀ lab σ)) : St W₀ lab σ := (t.1, t.2.1, (), (), t.2.2.2.2.1, s)
theorem host_deliver (new m r) : pHost C S new (.inl (.inr (.deliver m r))) t =
    (fun o => (o.1.bind seen, t.put o.2)) <$> (Shell.serve (.step m r) t.now).via (readingAt C m) := by
  refine (Functor.map_map ..).trans ((_root_.map_bind ..).trans ((bind_map_left ..).trans ?_))
  exact bind_pure_comp _ _
theorem host_ack (new j gid) : pHost C S new (.inl (.inr (.ack j gid))) t = .draw (unif Key) fun x =>
    (fun o => (o.1, t.put o.2)) <$> (Shell.serve (.away j (.ack gid x)) t.now).via (readingAt C 0) := by
  refine (Functor.map_map ..).trans (congrArg (Prog.draw _) (funext fun x => ?_))
  refine (_root_.map_bind (m := Prog Ground (GroundAns C)) ..).trans ((bind_map_left (m := Prog Ground (GroundAns C)) ..).trans ?_)
  exact bind_pure_comp _ _
theorem cp_want {R : α → β → Prop} (xi j) {y : Rime.Signed} (l : y.1.length < 256) {k : Key → Option σ → Prog Ground (GroundAns C) α}
    {k' : Key → Option σ → Prog Ground (GroundAns C) β} (h : ∀ x x' w, Cp g R (k x w) (k' x' w)) :
    Cp g R (.draw (unif Key) fun x => want C S false xi (j, y, x) >>= k x) (.draw (unif Key) fun x => want C S true xi (j, y, x) >>= k' x) := by
  simp only [want, not_le.2 l, and_false, or_false, Bool.false_eq_true, if_false, if_true]
  split_ifs
  · exact cp_draw fun x => h x x none
  · exact cp_token (k' := fun x r => hashes C (S.sign (xi j) y.1 y.2 r) >>= k' x) fun x x' => cp_both _ (h x x')
theorem cp_found (i f) (u : Upper t t') (h : en t.now = en t'.now) : Cp g (· = ·) (Swing.ends C use i f t.2) (Swing.ends C use i f t'.2) := by
  rw [Swing.ends, Swing.ends, ← u.2.2]
  change en t.2.2.2.2.2 = en t'.2.2.2.2.2 at h
  generalize t.2.2.2.2.2 = s at h
  generalize t'.2.2.2.2.2 = s' at h
  obtain ⟨I, P', f', rfl, -, j⟩ := en_form h
  obtain ⟨s, P, u, y⟩ := s
  rcases y with _ | y <;> rcases f' with _ | y' <;> try cases j
  · exact cp_refl _
  · have : y.1 = y'.1 := congrArg (·.1) (Option.some.inj j)
    exact cp_pure (by simp [this])
end Rime.Shake.Identity.Token
