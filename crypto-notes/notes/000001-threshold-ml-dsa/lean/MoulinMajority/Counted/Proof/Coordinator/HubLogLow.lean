import MoulinMajority.Counted.Proof.Coordinator.HubRep
import MoulinMajority.Counted.Proof.Programs.GameBill
open Common Cost MoulinMajority.Approvals MoulinMajority.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.OnBytes (Log)
open MoulinMajority.Counted.Programs.Safe (exLe)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ}

abbrev downPort (G : Setup) (β : ℕ) (φ : Fees) : Port (Approvals.Call G) Approvals.Reply := Safe.raised (dutyPort β φ)
def lifted (φ : Fees) (F : ℕ) : Fees := ⟨F, 0, φ.sec + 70, φ.ora + 70⟩
def Kin (s s' : Log G) : Prop := s'.parties = s.parties ∧ s'.dead = s.dead ∧ s'.cut = s.cut
theorem log.kin {s s' : Log G} (h : log k n s w) (e : Kin s s') : log k n s' w := by
  unfold log at *; rw [e.1, e.2.1, e.2.2]; exact h
theorem log.mono {s : Log G} (h : log k n s w) (e : n ≤ m) : log k m s w :=
  let ⟨t, p, q⟩ := h; ⟨t, ⟨⟨p.1.1, p.1.2.trans e⟩, p.2⟩, q⟩
theorem mine.mono {x : ByteBlame.CoordRuns G} (h : mine n x w) (e : n ≤ m) : mine m x w := ⟨h.1.le (h.1.1.trans e), h.2⟩
theorem wired_total (E : Library) : (wiredPort (G := G) β φ).Total := by
  rintro x _ ⟨u, rfl, h, -⟩
  rcases x with (y | y | _) | (y | _ | _) | _ | _ | _ | _ | _ | _ | _ | _
  · exact ⟨0, _, rfl, (Small.out (α := Fin 256 → Fin 256) _).trans (by decide)⟩
  · exact ⟨0, _, rfl, (by decide +kernel : (code (0 : Mat)).size ≤ 2 ^ 18)⟩
  · exact h.2.elim
  · exact ⟨0, _, rfl, (Small.out (α := Dig) _).trans (by decide)⟩
  · exact let ⟨w, _, _, p, _⟩ := (zero_made.spec E (num 0)).out; ⟨0, w, p⟩
  · exact h.2.elim
  all_goals exact ⟨none, _, rfl, (by decide : 1 ≤ 2 ^ 38)⟩
theorem noted_ora {x : ByteMove G} (h : x.isOra) (y : x.Reply) (s : Log G) : Kin s (noted k x y s) := by
  cases x <;> first | (cases h; done) | exact ⟨rfl, rfl, by simp [noted, Holds]⟩
theorem Sim.quiet (E : Library) {γ : Type} {F : ℕ} {P : X → γ → ℕ → Prop} {q : Acts G X} {M : Cost.Run γ} (h : Sim δ (wiredPort β (lifted φ F)) P q M) :
    ∀ s, (∀ a y g, P a y g → g < F) → Sim δ (downPort G β φ) (fun r y g => P r.1 y g ∧ Kin s r.2) (q.serve (logged k) s) M := by
  induction h with
  | ret h => exact fun s _ => .ret ⟨h, rfl, rfl, rfl⟩
  | @ask P x u f f' hc hk ih =>
    intro s e
    have o : x.isOra := by
      by_contra o
      obtain ⟨r, w, p⟩ := wired_total E _ _ hc; obtain ⟨a, y, g, p⟩ := (hk r w p).leaf (wired_total E)
      have := e _ _ _ p
      have : (wiredPort β (lifted φ F)).fee x = F := by cases x <;> first | rfl | exact absurd rfl o
      omega
    have fee : (downPort G β φ).fee (.inr x) = (wiredPort β (lifted φ F)).fee x := by
      rcases x with _ | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases o
    refine .ask (x := (.inr x : Approvals.Call G)) hc fun r w p => ?_
    rw [fee]
    exact (ih r w p _ fun a y g t => by have := e _ _ _ t; omega).mono fun a y g t =>
      let n := noted_ora (k := k) o r s; ⟨t.1, t.2.1.trans n.1, t.2.2.1.trans n.2.1, t.2.2.2.trans n.2.2⟩
  | draw C b hC _ ih => exact fun s e => .draw C b hC fun z hz => ih z hz s fun a y g t => by have := e _ _ _ t; omega
  | alike h h' _ ih => exact fun s e => .alike (h.serve_left _ _) h' (ih s e)
theorem exQuiet {q : Acts G X} {r : Cost.Rep X} (s : Log G) (h : Cost.Ex E δ (wiredPort β (lifted φ (n + 1))) v q r c n) :
    Cost.Ex E δ (downPort G β φ) v (q.serve (logged k) s) (fun y w => r y.1 w ∧ Kin s y.2) c n :=
  ⟨(Sim.quiet E h.out s fun _ _ _ t => by have := t.2; omega).mono fun _ _ _ t => ⟨⟨t.1.1, t.2⟩, t.1.2⟩⟩

def numOf : ByteMove G → Option ℕ | .reply c .. | .abort c | .sign c _ => some c | _ => none
def grown (s : Log G) : (x : ByteMove G) → x.Reply → Option (Party G)
  | .start j _, some _ => some j | .sign c _, some _ => s.parties[c]? | _, _ => none
def said : (x : ByteMove G) → x.Reply → Option Bytes
  | .ora _, _ | .fn _, _ => none | .committee .., y | .outside .., y | .start .., y | .reply .., y | .abort _, y | .sign .., y | .hedge .., y
  | .refused .., y => y
def pushed (s : Log G) (o : Option (Party G)) : Log G := { s with parties := s.parties ++ o.toList }
def cutAt (s : Log G) (o : Option ℕ) : Log G := { s with cut := s.cut ∪ univ.filter fun j => ∃ c ∈ o, c ∈ s.dead ∧ s.parties[c]? = some j }
theorem after_eq (s : Log G) (x : ByteMove G) (y : x.Reply) : s.after k (.inr x) y = pushed s (grown s x y) := by
  cases x <;> first | (cases y <;> simp [Log.after, pushed, grown]) | simp [Log.after, pushed, grown]
theorem noted_kin (s : Log G) (x : ByteMove G) (y : x.Reply) : Kin (pushed (cutAt s (numOf x)) (grown s x y)) (noted k x y s) := by
  refine ⟨by rw [noted, after_eq]; rfl, by rw [noted, after_eq]; rfl, ?_⟩
  cases x <;> simp [noted, pushed, cutAt, numOf, Holds]
theorem holds_iff (l : List ℕ) (x : ByteMove G) : Holds l x ↔ ∃ c ∈ numOf x, c ∈ l := by
  cases x <;> simp [numOf, Holds]
theorem said_reply {x : ByteMove G} (o : ¬ x.isOra) {y : x.Reply} (h : realReply x y w) : sized (2 ^ 38) (said x y) w := by
  cases x <;> first | exact h | exact absurd rfl o
theorem exMove {x : ByteMove G} (o : ¬ x.isOra) (h : Ev E v x (sized β) c m) : Cost.Ex E δ (downPort G β φ) v
    (call (.inr x : Approvals.Call G)) (realReply x) (.comp .ask (.pair (.num 2) c)) (m + β + φ.move + 80) :=
  exLe (Safe.asked (J := downPort G β φ) (x := .inr x) (s := β + 4) (f := φ.move + 70) ((evTag 2).two h) (by
    rintro _ ⟨_, _, rfl, rfl, rfl, p⟩
    change (code x).size ≤ β at p
    refine ⟨⟨_, rfl, ⟨by rw [if_neg o], ?_⟩, by simpa [Val.fst, isOra] using o⟩, by simp only [Val.size, sizes]; omega, ?_⟩ <;>
      cases x <;> first | exact p | exact le_rfl | exact absurd rfl o)) (by simp only [sizes]; omega)
abbrev byMove (d c₄ c₅ c₆ c₇ : Code) : Code := Cost.pick (.comp .fst .snd) [d, d, d, d, c₄, c₅, c₆, c₇, d, d, d, d, d, d, d] 0
def tagOf : ByteMove G → ℕ
  | .ora _ => 0 | .fn _ => 1 | .committee .. => 2 | .outside .. => 3 | .start .. => 4 | .reply .. => 5 | .abort _ => 6 | .sign .. => 7 | .hedge .. => 8
  | .refused .. => 14
theorem run_tag (x : ByteMove G) : run E (.comp .fst .snd) (pair v (code x)) = pure (num (tagOf x), 3) := by cases x <;> rfl
theorem evByMove {x : ByteMove G} {e : X} {r : Cost.Rep X} {d c₄ c₅ c₆ c₇ : Code}
    (h : Ev E (pair v (code x)) e r ([d, d, d, d, c₄, c₅, c₆, c₇, d, d, d, d, d, d, d].getD (tagOf x) d) m) :
    Ev E (pair v (code x)) e r (byMove d c₄ c₅ c₆ c₇) (m + 320) :=
  (Ev.pick (run_tag x) (by cases x <;> rfl) h).le (by cases x <;> simp only [tagOf] <;> exact Nat.add_le_add_left (by decide) _)
abbrev second : Code := .comp .fst (.comp .snd .snd)
theorem numOf_made : Made 400 fun g => ∀ (G : Setup) E v b (x : ByteMove G), (code x).size ≤ b →
    Ev E (pair v (code x)) (numOf x) (maybe (sized b)) g 330 :=
  ⟨byMove (.num 0) (.num 0) (.pair (.num 1) second) (.pair (.num 1) (.comp .snd .snd)) (.pair (.num 1) second), fun G E v b x h =>
    evByMove (m := 10) (by
      cases x
      case reply | sign => exact ⟨_, 8, rfl, ⟨rfl, rfl, (le_pair (le_pair h).2).1⟩, by omega⟩
      case abort => exact ⟨_, 6, rfl, ⟨rfl, rfl, (le_pair h).2⟩, by omega⟩
      all_goals exact ⟨_, 1, rfl, rfl, by omega⟩), by decide +kernel⟩
end MoulinMajority.Counted.Cheaters.Coordinator
