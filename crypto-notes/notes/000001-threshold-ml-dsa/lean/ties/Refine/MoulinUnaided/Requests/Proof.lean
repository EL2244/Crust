import Refine.MoulinUnaided.Requests.Statement
import Refine.MoulinUnaided.Active.Proof
import MoulinUnaided.Requests.Plain.Main
/-! # The machines with lists on code follow the model's -/
noncomputable section
namespace Refine.MoulinUnaided.Requests
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided _root_.MoulinUnaided.Joined Classical Function
open _root_.MoulinUnaided.Lists (τ' rounds' Party' Order Reply turns placeOf sends follows wide hold plain run)
open _root_.MoulinUnaided.Requests (Tools Player Stream Want Storing plan asked pass second)
open _root_.MoulinUnaided.Requests.Tries (heard board logged upward screened Always reduce lattices collisions)
open _root_.MoulinUnaided.Active (Ora)
open OneKey (AtCaps)
open IdealSigner (Oracle)
open Refine.Feed
variable (S : Setup) (G : ℕ) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : EngineWire.Limits) (n : ℕ) {α K₀ X : Type}
abbrev E : Env Oracle Oracle.Answer := .random Oracle.law
def Link (i : ℕ) (s : Lists.State) (s' : Held) : Prop := Played.Link i s.1 s'.1 ∧ s.2 = s'.2
section
variable {i k : ℕ} {s : Lists.State} {s' : Held}
theorem one (ok : S.lenient) {m : Machine} {m' : State} (h : Played.Link i m m') (k x) :
    Near E (fun z => .ask (.inl (.inl z)) .ret) (fun y y' => y.1 = y'.1 ∧ Played.Link i y.2 y'.2) (m.step i k x) (Played.step S i k m'.1 m'.2 x) := by
  obtain ⟨m', κ⟩ := m'; obtain ⟨rfl, h⟩ := h; exact Played.near_step S (fun h => near_fed _ h) h ok x
def catcher : (x : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → List (Act rounds Val F) →
    Prog Oracle Oracle.Answer (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) x × List (Act rounds Val F))
  | .inl (.inl z), l => (·, l) <$> call z
  | .inl (.inr (.name ..)), l => pure ((), l)
  | .inl (.inr (.fetch ..)), l => pure (none, l)
  | .inr y, l => pure (Act.idle (τ := τ) y, l ++ [y])
theorem held_eq (p : Stepped) : caught p = (fun r => (r.2, r.1.2)) <$> p.serve catcher [] :=
  congrArg (fun h => _ <$> Prog.serve h p []) (funext₂ fun x _ => by rcases x with (_ | _ | _) | _ <;> rfl)
theorem caught_eq (p : Machine.Result) : Lists.caught p = (fun r => (r.2, r.1.2)) <$> p.serve catcher [] :=
  congrArg (fun h => _ <$> Prog.serve h p []) (funext₂ fun x _ => by rcases x with (_ | _ | _) | _ <;> rfl)
theorem near_round (ok : S.lenient) (h : Link i s s') (o x notes) : Near E (fun z => .ask (.inl (.inl z)) .ret) (fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2)
    (Lists.round i k s o x notes) (round S i k s' o x notes) := by
  have t (l) {m m'} (h : Played.Link i m m') : Near E call (fun y y' => y.1 = y'.1 ∧ Played.Link i y.2 y'.2)
      (turns (fun a m => Lists.caught (m.step i (run k a) (x a))) l m) (turns (fun a m => caught (Played.step S i (run k a) m.1 m.2 (x a))) l m') := by
    induction l generalizing m m' with
    | nil => exact .pure ⟨rfl, h⟩
    | cons a l ih =>
      refine Near.bind (Rel := fun y y' => y.1 = y'.1 ∧ Played.Link i y.2 y'.2) ?_ ?_
      · dsimp only
        rw [caught_eq, held_eq]
        exact ((one S ok h _ (x a)).serve catcher (ora' := call) (fun _ _ => rfl) []).bind fun _ _ r => .pure ⟨r.2, r.1.2⟩
      rintro ⟨y, m⟩ ⟨_, m'⟩ ⟨rfl, h⟩
      refine (ih h).bind ?_
      rintro ⟨z, m⟩ ⟨_, m'⟩ ⟨rfl, h⟩
      exact .pure ⟨rfl, h⟩
  unfold Lists.round round
  refine Near.bind ((t o.list h.1).via (ora' := fun z => (.ask (.inl (.inl z)) .ret : Party' _)) _ fun _ => rfl) ?_
  rintro ⟨l, m⟩ ⟨_, m'⟩ ⟨rfl, e⟩
  dsimp only
  cases placeOf o (sends l)
  · exact .pure ⟨rfl, e, h.2⟩
  · cases follows l
    exacts [.ask _ fun _ => .pure ⟨rfl, e, by rw [h.2]⟩, .ask _ fun _ => .ask _ fun _ => .pure ⟨rfl, e, by rw [h.2]⟩]
theorem near_aside (ok : S.lenient) (h : Link i s s') (x) : Near E (fun z => .ask (.inl (.inl z)) .ret) (fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2)
    (Lists.aside i k s x) (aside S i k s' x) :=
  ((one S ok h.1 _ x).via wide fun _ => rfl).bind fun _ _ r => .pure ⟨by dsimp only; rw [r.1], r.2, h.2⟩
theorem near_listed (ok : S.lenient) (h : Link i s s') (x) : Near E (fun z => .ask (.inl (.inl z)) .ret) (fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2)
    (Lists.step i k s x) (listed S i k s' x) := by
  have still := Near.pure (E := E) (ora := fun z => (.ask (.inl (.inl z)) .ret : Party' _)) (Rel := fun y y' => y.1 = y'.1 ∧ Link i y.2 y'.2)
    (a := (((none : Option (ℕ × LateSeed × (Fin 21 → Fq))), ([] : List (Note τ'))), s)) (a' := ((none, []), s')) ⟨rfl, h⟩
  rcases x with (⟨c, x | x⟩ | ⟨a, c, x | x⟩ | ⟨a, U, msg, x | ⟨sid, l⟩⟩ | r | r | (x | x)) | x | y
  any_goals exact still
  any_goals exact near_aside S ok h _
  · simp only [Lists.step, listed, h.1.1]
    split_ifs
    exacts [near_round S ok h _ _ _, still]
  · simp only [Lists.step, listed, ← h.2]
    cases s.2 k
    exacts [still, near_round S ok h _ _ _]
end
def Rel (i : ℕ) (m : Lists.State × Set ℕ) (s : Held × Set ℕ) : Prop := Link i m.1 s.1 ∧ m.2 = s.2
theorem step_near (ok : S.lenient) (i k x r m s) (e : Rel i m s) :
    Near E (fun z => .ask (.inl (.inl (.inl z))) .ret) (fun y y' => y.1 = y'.1 ∧ Rel i y.2 y'.2) ((heard G Q T L n).step i k x r m) (step S Q T i k x s) := by
  obtain ⟨m, u⟩ := m; obtain ⟨m', _⟩ := s; obtain ⟨h, e⟩ := e; obtain rfl : u = _ := e
  refine Active.near_via (Q := (Oracle ⊕ Want Q T.engine) ⊕ Act rounds' rounds'.V F)
    (R := Two (Two Oracle.Answer (Want.Ans Q T.engine)) (Act.Ans rounds')) (ora := fun z => .ask (.inl (.inl z)) .ret) ?_ (fun _ => rfl)
    fun x => by rcases x with (_ | _) | _ <;> rfl
  refine Near.ite (fun _ => .pure ⟨rfl, h, rfl⟩) fun _ => Near.right _ fun b => Near.ite (fun _ => ?_) fun _ => .pure ⟨rfl, h, rfl⟩
  exact ((near_listed S ok h x).via (pass Q T.engine) fun _ => rfl).bind fun _ _ e => .pure ⟨e.1, e.2, rfl⟩
theorem rules : modelWith (machines S G Q T L n) (wired (board G Q T L n)) = counted S G Q T L n := by
  simp only [modelWith, wired, _root_.MoulinUnaided.Requests.Tries.board, counted, started_plain, started_back]
  congr 1
  funext w i n x
  cases x <;> simp
theorem sameGame : SameGame := fun S G Q Z C R T L n α K₀ X κ σ _ party F₀ Ψ win A ok => by
  have a : Near E (fun z => .ask (.inl (.inl z)) .ret) Eq (_root_.MoulinUnaided.Requests.Tries.game win (screened party A)) (game S win (screened party A)) := by
    unfold game _root_.MoulinUnaided.Requests.Tries.game
    rw [← rules]
    exact (readGame_near (E := E) (Rel := Rel) (fun z => .ask (.inl z) .ret) (step_near S G Q T L n ok)
      (fun _ _ => ⟨⟨⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩, rfl⟩, rfl⟩) (board G Q T L n) C (logged win) (upward G _)).via _ fun _ => rfl
  have b := (a.serve (Crossed.gate party) (ora' := fun z => .ask (.inl (.inl z)) .ret) (fun _ _ => rfl) (fun _ => none, False)).bind
    (f := fun r => pure r.1) (f' := fun r => pure r.1) (Rel' := Eq) fun _ _ e => .pure e.1
  exact (Near.pr (Near.right _ fun ⟨keys, cap⟩ => b.via _ fun _ => rfl)).symm
theorem figured : Figured := fun G Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w q d b S ε ε' ok h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ => by
  rw [sameGame S G Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ A ok]
  exact (_root_.MoulinUnaided.Requests.Tries.Plain.Main.figure G Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w q d b ε ε' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁).2
end Refine.MoulinUnaided.Requests
