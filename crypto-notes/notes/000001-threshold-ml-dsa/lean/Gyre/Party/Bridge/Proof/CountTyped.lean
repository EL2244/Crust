import Gyre.Keyed.Statement.Typed
import Common.Tools.Calls
/-! # The calls of the oracle that the parties with typed inputs make in one move -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- At most `n` calls of the oracle. -/
abbrev Asks (c : Code p π α) (n : ℕ) : Prop := c.Calls Sum.isRight n
namespace Asks
theorem pure (a : α) (n : ℕ) : Asks (Pure.pure a : Code p π α) n := trivial
theorem bind {c : Code p π α} {f : α → Code p π β} {a b : ℕ} (h : Asks c a) (hf : ∀ x, Asks (f x) b) : Asks (c >>= f) (a + b) :=
  Prog.Calls.bind_le h hf le_rfl
theorem mono {c : Code p π α} {a b : ℕ} (h : Asks c a) (l : a ≤ b := by omega) : Asks c b := Prog.Calls.mono h l
theorem map {c : Code p π α} {f : α → β} {a : ℕ} (h : Asks c a) : Asks (f <$> c) a := Prog.Calls.map h
theorem ask (x : In p π) : Asks (Typed.ask x) 1 := Prog.Calls.call_one _
theorem hash (x : Node p π) : Asks (Typed.hash x) 1 := ask _
theorem use (x : Service p.N π) (n : ℕ) : Asks (Typed.use x) n := Prog.Calls.call_zero rfl n
theorem sample (q : PMF α) (n : ℕ) : Asks (Common.sample q : Code p π α) n := Prog.Calls.sample q n
theorem closed (c : Prog Empty Nil α) (n : ℕ) : Asks (Keyed.closed c : Code p π α) n := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem each {m : ℕ} {f : Fin m → Code p π α} {a : ℕ} (h : ∀ i, Asks (f i) a) : Asks (Common.each m f) (m * a) := Prog.Calls.each h
theorem elim {γ : Type} (x : Option γ) {c : Code p π α} {f : γ → Code p π α} {a : ℕ} (h : Asks c a) (hf : ∀ y, Asks (f y) a) :
    Asks (x.elim c f) a := by cases x; exacts [h, hf _]
theorem ite {q : Prop} [Decidable q] {c c' : Code p π α} {a : ℕ} (h : Asks c a) (h' : Asks c' a) : Asks (if q then c else c') a :=
  Prog.Calls.ite h h'
theorem mapM {γ : Type} {f : γ → Code p π α} {a : ℕ} (h : ∀ y, Asks (f y) a) (l : List γ) : Asks (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons y l ih => rw [List.mapM_cons, List.length_cons, add_mul, one_mul, add_comm]; exact (h y).bind fun _ => (ih.bind (b := 0) fun _ => Asks.pure _ _).mono
theorem foldlM {γ : Type} {f : α → γ → Code p π α} {a : ℕ} (h : ∀ x y, Asks (f x y) a) (l : List γ) (x : α) :
    Asks (l.foldlM f x) (l.length * a) := by
  induction l generalizing x with
  | nil => trivial
  | cons y l ih => rw [List.foldlM_cons, List.length_cons, add_mul, one_mul, add_comm]; exact (h x y).bind fun _ => ih _
end Asks

section Pieces
theorem card_le (G : Finset (Party p)) : G.card ≤ p.N := (Finset.card_le_univ G).trans (by simp)
theorem asks_checked (i u d s) (n : ℕ) : Asks (checked (p := p) (π := π) enc i u d s) n := by
  cases s; exacts [Asks.pure _ _, Asks.use _ _]
theorem asks_signedBy (i u x s) : Asks (signedBy (p := p) (π := π) enc i u x s) 1 := (Asks.hash x).bind (b := 0) fun _ => asks_checked enc ..
theorem asks_signOn (i u x) : Asks (signOn (p := p) (π := π) enc i u x) 1 := (Asks.hash x).bind (b := 0) fun _ => Asks.use _ _
theorem asks_tagsOn (x : Proc p π) (sid y) : Asks (tagsOn x sid y) (p.N * 2) :=
  Asks.each fun _ => Asks.elim _ (Asks.pure _ _) fun _ => (Asks.ask _).bind (b := 1) fun _ => (Asks.ask _).map
theorem asks_valid (x : Proc p π) (b : Batch p π) (y τ) : Asks (valid enc x b y τ) (p.N * 2) := Asks.map (Asks.each fun i => by
  split
  · exact (Asks.ask _).bind (b := 1) fun _ => (Asks.ask _).map
  · exact asks_checked enc ..
  · exact Asks.pure _ _)
theorem asks_part (x : Proc p π) (sid group G b a) : Asks (part x sid group G b a) (p.N * 3) := by
  have hl := (Finset.length_toList (G.erase x.party)).le.trans (card_le (G.erase x.party))
  exact (Asks.foldlM (a := 3) (fun _ _ => ((Asks.ask _).bind fun _ => (Asks.ask _).bind fun _ =>
    (Asks.ask _).bind (b := 0) fun _ => Asks.pure _ _).mono) _ _).mono (by nlinarith)
theorem asks_masked (sp c sid i l κ k) : Asks (masked (p := p) (π := π) sp c sid i l κ k) 1 := (Asks.ask _).map
theorem asks_gamma (sid i d) : Asks (gamma (p := p) (π := π) sid i d) 2 := (Asks.hash _).bind (a := 1) (b := 1) fun _ => Asks.ask _
theorem asks_vetted (c task M hs os) : Asks (vetted (p := p) (π := π) enc c task M hs os) (p.N * 1 + p.N * (p.N * 1)) :=
  (Asks.each fun _ => Asks.elim _ (Asks.pure _ _) fun _ => asks_signedBy enc ..).bind fun _ =>
    (Asks.each fun _ => Asks.each fun _ => Asks.elim _ (Asks.pure _ _) fun _ => (asks_signedBy enc ..).map).bind (b := 0) fun _ => Asks.pure _ _
theorem asks_unmask (x : Proc p π) (b i w a) : Asks (unmask x b i w a) 2 := by
  unfold unmask; dsimp only
  split
  · exact Asks.mono (a := 0 + (1 + (1 + 0))) ((Asks.pure _ 0).bind fun _ => (Asks.ask _).bind (b := 1) fun _ =>
      (Asks.ask _).bind (b := 0) fun _ => Asks.pure _ _) (by norm_num)
  · exact Asks.mono (a := 0 + (1 + (1 + 0))) ((Asks.use _ 0).bind fun _ => (Asks.ask _).bind (b := 1) fun _ =>
      (Asks.ask _).bind (b := 0) fun _ => Asks.pure _ _) (by norm_num)
theorem asks_signed (sid h s) : Asks (signed (p := p) (π := π) enc sid h s) (p.N * 1) :=
  (Asks.each fun _ => Asks.elim _ (Asks.pure _ _) fun _ => asks_signedBy enc ..).map
theorem asks_opened (j r b D h w) : Asks (opened (p := p) (π := π) j r b D h w) (p.N * 1 + p.N * 2) :=
  (Asks.each fun _ => Asks.hash _).bind fun _ => (Asks.each fun _ => Asks.elim _ (Asks.pure _ _) fun _ => asks_gamma ..).bind (b := 0) fun _ => Asks.pure _ _
theorem asks_vouching (l sid V) : Asks (vouching (p := p) (π := π) l sid V) 1 := Asks.hash _
theorem asks_sharing (l k sid V v) : Asks (sharing (p := p) (π := π) l k sid V v) 2 := (Asks.hash _).bind (a := 1) fun _ => Asks.hash _
theorem asks_allowed (a k m σ) : Asks (allowed (p := p) (π := π) enc a k m σ) 1 := by
  cases σ
  · exact (Asks.hash _).map
  · exact (Asks.hash _).bind (b := 0) fun _ => (Asks.each (a := 0) fun _ => asks_checked enc ..).map |>.mono
theorem asks_naming (c job k) : Asks (naming (p := p) (π := π) c job k) 2 := by
  cases job
  · exact ((Asks.hash _).map).mono
  · exact (Asks.hash _).bind (a := 1) fun _ => (Asks.hash _).map
theorem asks_linksSigned (c) : Asks (linksSigned (p := p) (π := π) enc c) (p.N * 1) := Asks.each fun _ => asks_signedBy enc ..
theorem asks_deal (c : Record p π) (x : Proc p π) (M hs os) : Asks (deal enc c x M hs os) (p.N ^ 2 + 5 * p.N + 4) := by
  unfold deal; dsimp only
  refine Prog.Calls.bind_le (asks_vetted enc ..) (fun v => ?_) (b := p.N * 4 + 4) (by nlinarith)
  split
  · exact Asks.pure _ _
  refine Prog.Calls.bind_le (Asks.hash _) (fun sid => ?_) (b := p.N * 4 + 3) (by omega)
  refine Prog.Calls.bind_le (Asks.sample _ 0) (fun kc => ?_) (b := p.N * 4 + 3) (by omega)
  refine Prog.Calls.bind_le (Asks.each (a := 0) fun l => by split <;> first | exact Asks.pure _ _ | exact Asks.use _ _) (fun links => ?_)
    (b := p.N * 4 + 3) (by simp)
  split
  · exact Asks.pure _ _
  refine Prog.Calls.bind_le (Asks.each (a := 1) fun l => Asks.ask _) (fun κ => ?_) (b := p.N * 3 + 3) (by nlinarith)
  refine Prog.Calls.bind_le (Asks.each (a := 1) fun l => (Asks.ask _).map) (fun s => ?_) (b := p.N * 2 + 3) (by nlinarith)
  refine Prog.Calls.bind_le (Asks.each (a := 1) fun l => Asks.elim _ (Asks.pure _ _) fun e => (asks_masked ..).map) (fun w => ?_)
    (b := p.N * 1 + 3) (by nlinarith)
  refine Prog.Calls.bind_le (Asks.mapM (a := 1) (fun l => Asks.hash _) _) (fun d => ?_) (b := 3) ?_
  · refine Prog.Calls.bind_le (asks_gamma ..) (fun γ => ?_) (b := 1) (by omega)
    exact Prog.Calls.bind_le (asks_signOn enc ..) (fun _ => Asks.pure _ _) (b := 0) (by omega)
  · have : (roll (listed M)).length ≤ p.N := (List.length_filter_le _ _).trans (by simp)
    nlinarith
theorem asks_test (c : Record p π) (x : Proc p π) (b D h w s a) : Asks (test enc mat c x b D h w s a) (7 * p.N + 2) := by
  unfold test; dsimp only
  refine Prog.Calls.bind_le (asks_signed enc ..) (fun v => ?_) (b := 6 * p.N + 2) (by omega)
  split
  · exact Asks.pure _ _
  refine Prog.Calls.bind_le (asks_opened ..) (fun v => ?_) (b := 3 * p.N + 2) (by omega)
  rcases v with ⟨ok, γ⟩
  dsimp only
  split
  · exact Asks.pure _ _
  refine Prog.Calls.bind_le (Asks.each (a := 2) fun i => Asks.elim _ (Asks.pure _ _) fun _ => asks_unmask ..) (fun keys => ?_)
    (b := p.N + 2) (by omega)
  split
  · exact Prog.Calls.bind_le (Asks.each (a := 1) fun i => Asks.ite (asks_signOn enc ..) (Asks.pure _ _)) (fun _ => Asks.pure _ _) (b := 0)
      (by omega)
  refine Prog.Calls.bind_le (a := p.N * 1) (Asks.each (a := 1) fun i => by split; exacts [(Asks.ask _).map, Asks.pure _ _]) (fun pts => ?_) (b := 2) (by omega)
  split
  · split
    · exact Prog.Calls.bind_le (a := 0) (b := 1) (Asks.pure _ _) (fun m => (Asks.hash _).map) (by omega)
    · exact Prog.Calls.bind_le (a := 1) (b := 1) (Asks.hash _).map (fun m => (Asks.hash _).map) le_rfl
  · exact Asks.pure _ _
end Pieces
/-- The calls of the oracle in one move of the parties. -/
def hon : Move p π → ℕ
  | .link .. => 1 | .record _ => 0 | .start .. => p.N * 1 + 4 | .deal .. => p.N ^ 2 + 5 * p.N + 4
  | .test .. => 7 * p.N + 2 | .answer .. => 2 | .parts .. => p.N * 1 + p.N * (p.N * 3) | .sums .. => 1 | .coin _ => 2
  | .vouch _ => 1 + p.N * 2 | .pass .. => 1 + (p.N * 2 + 1) | .release _ => 2 + (p.N * 2 + 1) | .take .. => p.N * 2 + (p.N * 2 + 3)
  | .message .. => 2 | .vote _ => 1 + p.N * 2 | .disclose .. => 1 + p.N * 2 | .attest .. => 0 | .approve .. => 1 | .endorse .. => 2
  | .certify .. => 0 | .status _ => 0
theorem asks_step (c₀ : Record p π) (n : ℕ) (x : Proc p π) (b : Batch p π) (mv : Move p π) (s : State p π) :
    Asks (step enc mat Γ H E c₀ n x b mv s) (hon mv) := by
  cases mv
  case answer _ l t =>
    simp only [step]; split
    · exact Prog.Calls.bind_le (a := 1) (b := 1) (asks_signedBy enc ..) (fun ok => by
        split; exacts [Asks.pure _ _, Prog.Calls.bind_le (a := 1) (b := 0) (asks_masked ..) (fun _ => Asks.pure _ _) le_rfl]) le_rfl
    · exact Asks.pure _ _
  case attest _ y => simp only [step]; split; exacts [(Asks.use _ _).map, Asks.pure _ _]
  case vote _ =>
    simp only [step]
    exact Prog.Calls.bind_le (Asks.hash _) (fun y => by split; exacts [Asks.pure _ _, (asks_tagsOn ..).map]) le_rfl
  case disclose _ τ =>
    simp only [step]
    exact Prog.Calls.bind_le (Asks.hash _) (fun y => Prog.Calls.bind_le (asks_valid enc ..) (fun _ => Asks.pure _ _) (b := 0) le_rfl) le_rfl
  case test _ D h w t a =>
    simp only [step]; split; exacts [Asks.pure _ _, (asks_test enc mat ..).map]
  case parts _ g =>
    have hD (V : Seen p) : (List.range #V.D).length ≤ p.N := by simpa using card_le V.D
    simp only [step]; split
    · rename_i V _ _
      refine Prog.Calls.bind_le (a := p.N * 1) ((Asks.mapM (a := 1) (fun k => Asks.elim _ (Asks.pure _ _) fun _ => Asks.hash _) _).mono
        (by nlinarith [hD V])) (fun d => ?_) le_rfl
      split
      · split
        · exact Asks.pure _ _
        · refine Prog.Calls.bind_le (a := p.N * (p.N * 3)) (b := 0) ((Asks.mapM (a := p.N * 3) (fun k => ?_) _).mono
            (by nlinarith [hD V])) (fun _ => Asks.pure _ _) (by omega)
          split
          · split; exacts [asks_part .., Asks.pure _ _]
          · exact Asks.pure _ _
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case sums _ o =>
    simp only [step]; split
    · split
      · split; exacts [(Asks.hash _).map.map, Asks.pure _ _]
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case coin _ =>
    simp only [step]; split
    · split
      · exact Prog.Calls.bind_le (a := 1) (b := 1) (Asks.ask _) (fun _ => (Asks.hash _).map.map) le_rfl
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case vouch _ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (asks_vouching ..) (fun y => ?_) le_rfl
      split; exacts [(asks_tagsOn ..).map, Asks.pure _ _]
    · exact Asks.pure _ _
  case pass _ τ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (asks_vouching ..) (fun y => ?_) le_rfl
      split
      · exact Prog.Calls.bind_le (asks_valid enc ..) (fun _ => by split; exacts [(Asks.hash _).map.map, Asks.pure _ _]) le_rfl
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case message _ m σ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (b := 1) (asks_allowed enc ..) (fun ok => ?_) le_rfl
      split
      · split; exacts [(Asks.hash _).map.map, Asks.pure _ _]
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case release _ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (asks_sharing ..) (fun y => ?_) le_rfl
      split
      · exact Prog.Calls.bind_le (asks_tagsOn ..) (fun _ => Asks.pure _ _) (b := 0) (by omega)
      · exact Prog.Calls.bind_le (a := 1) (b := 0) (Asks.hash _).map (fun _ => Asks.pure _ _) (by omega)
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case take _ P τ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (Asks.each (a := 2) fun _ => asks_sharing ..) (fun y => ?_) le_rfl
      split
      · refine Prog.Calls.bind_le (asks_valid enc ..) (fun A => ?_) le_rfl
        split
        · exact Asks.pure _ _
        · refine Prog.Calls.bind_le (a := 1) (b := 2) (Asks.hash _).map (fun x' => ?_) (by omega)
          split
          · exact Prog.Calls.bind_le (a := 1) (b := 1) (Asks.hash _) (fun _ => Prog.Calls.bind_le (a := 1) (b := 0) (Asks.hash _)
              (fun _ => Asks.pure _ _) le_rfl) le_rfl
          · exact Asks.pure _ _
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  all_goals (simp only [step]; split <;> exact Asks.pure _ _)
theorem asks_each_use {m : ℕ} (a : Fin m → Party p) (b : Fin m → π.sig.PK) (c : Fin m → π.kem.EK) :
    Asks (Common.each m fun i => Typed.use (Service.enrol (a i) (b i) (c i))) 0 := by
  simpa using Asks.each (a := 0) fun i => Asks.use (Service.enrol (a i) (b i) (c i)) 0
theorem asks_drive (keys : Public p.N π) (mv : Move p π) (s : State p π) : Asks (drive enc mat Γ H E keys mv s) (hon mv) := by
  unfold drive
  split
  · split; exacts [(asks_signOn enc ..).map, Asks.pure _ _]
  · split; exacts [(asks_each_use _ _ _).map, Asks.pure _ _]
  · exact (Asks.use _ _).map
  · exact Asks.elim _ (Asks.pure _ _) fun k => Prog.Calls.bind_le (a := 1) (b := 1) (Asks.hash _) (fun _ =>
      Prog.Calls.bind_le (a := 1) (b := 0) (asks_signOn enc ..) (fun _ => Asks.pure _ _) le_rfl) le_rfl
  · refine Prog.Calls.bind_le (asks_linksSigned enc ..) (fun ok => ?_) le_rfl
    dsimp only
    repeat' (first | exact Asks.pure _ _ | split |
      exact Prog.Calls.bind_le (a := 2) (b := 2) (asks_naming ..) (fun _ => Prog.Calls.bind_le (a := 0) (b := 2) (Asks.closed _ 0)
        (fun _ => Prog.Calls.bind_le (a := 1) (b := 1) (Asks.ask _) (fun _ => Prog.Calls.bind_le (a := 1) (b := 0) (asks_signOn enc ..)
          (fun _ => Asks.pure _ _) le_rfl) le_rfl) le_rfl) le_rfl)
  · exact Asks.pure _ _
  · split; exacts [(Asks.hash _).map, Asks.pure _ _]
  · exact (asks_deal enc ..).map
  · exact Asks.elim _ (Asks.pure _ _) fun b => asks_step enc mat Γ H E ..
  · exact Asks.pure _ _
theorem asks_answer (keys : Public p.N π) (x : In p π ⊕ Move p π) (s : State p π) :
    Asks (answer enc mat Γ H E keys x s) (Sum.elim (fun _ => 1) hon x) := by
  unfold answer; split
  · exact Asks.pure _ _
  · exact (Asks.ask _).map
  · exact asks_drive enc mat Γ H E ..
end Gyre.Keyed.Typed
