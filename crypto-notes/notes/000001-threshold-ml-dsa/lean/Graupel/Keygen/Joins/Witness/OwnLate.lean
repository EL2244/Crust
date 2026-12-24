import Graupel.Keygen.Joins.Witness.OwnSpec
import Graupel.Keygen.Joins.Witness.WireRun
import Graupel.Keygen.Joins.Proof.Many.Guess
import Graupel.Keygen.Links.Witness.JoinedOwn
/-! # The relay of rounds 23 to 32 and the last program, under any host that follows the answers of the game -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Control
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins Links.Many
open Keygen.Joins.Control (Closer)
open MoulinUnaided.Played (Walk still atop)
open MoulinUnaided.EngineWire.Single (walk_only)
open Links.Control (near walk_of_sure sim_each asks_fold sums)
variable {Λ : Tools} {T N : ℕ} {α : Type} {F : After Λ.Hist α}

theorem asks_both {Q β : Type} {R : Q → Type} {ok ok' : Q → Prop} {p : Prog Q R β} (h : Many.Asks ok p) (h' : Many.Asks ok' p) :
    Many.Asks (fun x => ok x ∧ ok' x) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact ⟨⟨h.1, h'.1⟩, fun r => ih r (h.2 r) (h'.2 r)⟩
/-- The parties sit at their places in the session n. -/
def Sat (n : Λ.Name) (y : (wire Λ T N ∅ (fun _ => True) F).S) : Prop := (∀ i, Sits n (y.1.1 i)) ∧ ∀ i, (y.1.1 i).me = i
theorem sat_answer (hT : T ≤ N) {n} (x : Call Λ F) (y : (wire Λ T N ∅ (fun _ => True) F).S) (f : ∀ i m a b c, x = .inr (.inr (.inr (i, .begin m a b c))) → m = n)
    (h : Sat n y) : Only (fun z => Under n z ∧ Many.Apart N z) (fun r => Sat n r.2) ((wire Λ T N ∅ (fun _ => True) F).answer x y) := by
  obtain ⟨⟨s, g, l⟩, w⟩ := y
  refine Only.map (Only.serve (ok := fun z => Serves n z ∧ Between N z) (P := fun r : _ × Floor Λ F => (∀ i, Sits n (r.2.1 i)) ∧ ∀ i, (r.2.1 i).me = i) ?_
    (fun x w e => asks_both (under_below x w e.1) (apart_below x w e.2)) w) fun _ u => u
  rcases x with x | z | x | ⟨i, o⟩
  · exact Only.map ((asks_all _).via fun _ _ => ⟨⟨trivial, trivial⟩, fun _ => trivial⟩) fun _ _ => h
  · exact ⟨⟨trivial, trivial⟩, fun _ => h⟩
  · exact ⟨⟨trivial, trivial⟩, fun _ => h⟩
  refine Only.ite (fun _ => h) fun m => (Links.Control.Only.both (serves_step (h.1 i) o ?_)
    (between_step hT ((h.2 i).symm ▸ (mem_filter.1 (not_not.1 m)).2.1) o)).map fun y u => ⟨fun j => ?_, fun j => ?_⟩
  · rintro m a b c rfl; exact f _ _ _ _ _ rfl
  all_goals rcases eq_or_ne j i with rfl | e
  · simpa using u.1
  · simpa [e] using h.1 j
  · simpa using u.2.trans (h.2 j)
  · simpa [e] using h.2 j
/-- All calls but the order to begin and the naming of shares. -/
def Going : Call Λ F ⊕ Names → Prop | .inl (.inr (.inr (.inr (_, .begin ..)))) | .inr _ => False | _ => True
theorem going (p : Table → Closer F) (m) : Many.Asks Going ((List.range' 23 9).foldlM (fun y ι => common F (sums ι) y) ([], m) >>= fun y =>
    Relay.closer F p y.1) := by
  refine (asks_fold (fun _ _ => Many.Asks.map (asks_each fun _ => by exact ⟨trivial, fun _ => trivial⟩)) _ _).bind fun _ =>
    (asks_fold (fun _ _ => (asks_all _).via fun _ _ => by exact ⟨trivial, fun _ => trivial⟩) _ _).bind fun _ => (asks_all _).via ?_
  rintro (_ | _) _ <;> exact ⟨trivial, fun _ => trivial⟩
theorem late {W : Links.Relay.Walk Λ} {F : After Λ.Hist α} (h : W.Tied) (mark : W.mark = fun _ => False) (pads : W.pads = True) (bit : W.d.made.bit = 1)
    (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P) (hd : W.d ∈ Whole.Drawn.law.support) (keys : Party → Party → Key)
    {y₀ : (wire Λ W.T W.N ∅ (fun _ => True) F).S} (waits : Relay.Walk.At W W.start (true, y₀)) (sat : Sat W.name y₀)
    {σ : Type} {H : MoulinUnaided.Played.Host (Tamper.Named (Call.Ans Λ F) Names) σ} {I : (wire Λ W.T W.N ∅ (fun _ => True) F).S → σ → Prop}
    (names : ∀ x u, H (.inr x) u () u)
    (other : ∀ x y r y' u, Going (.inl x) → I y u → Walk (near W) ((wire Λ W.T W.N ∅ (fun _ => True) F).answer x y) () (r, y') () →
      ∃ u', H (.inl x) u r u' ∧ I y' u')
    (first : ∀ i y r y' u, I y u → Walk (near W) ((wire Λ W.T W.N ∅ (fun _ => True) F).answer
      (.inr (.inr (.inr (i, .begin W.name W.past (W.names i) (keys i))))) y) () (r, y') () →
      ∃ u', H (.inl (.inr (.inr (.inr (i, .begin default [] default 0))))) u r u' ∧ I y' u') {u₀} (i₀ : I y₀ u₀) {p}
    (sure : Keygen.Joins.Control.SureAll F W.N p) :
    ∃ a y u, Walk H (winning F p ()) u₀ a u ∧ I y u ∧ Walk (near W) ((wire Λ W.T W.N ∅ (fun _ => True) F).last a y) () True () := by
  obtain ⟨⟨a, b, y⟩, m, last⟩ := walk_of_sure (Relay.Walk.sure_winning (keys := keys) (w := 0) h mark pads bit sizes hd waits sure)
  obtain ⟨q, last, hp⟩ := walk_of_sure last
  cases eq_true hp
  let K (s : (Bool × (wire Λ W.T W.N ∅ (fun _ => True) F).S) × Unit) (u : σ) := Sat W.name s.1.2 ∧ I s.1.2 u
  have step {x s r s'} (f : ∀ i m a b c, x = .inr (.inr (.inr (i, .begin m a b c))) → m = W.name) (k : Sat W.name s.1.2)
      (m : atop (still W.g) (Early.known W.N ∅ (wire Λ W.T W.N ∅ (fun _ => True) F) 0) (.inl x) s r s') :
      Sat W.name s'.1.2 ∧ Walk (near W) ((wire Λ W.T W.N ∅ (fun _ => True) F).answer x s.1.2) () (r, s'.1.2) () := by
    obtain ⟨⟨_, _⟩, _⟩ := s'
    obtain ⟨_, _, m, e⟩ := Walk.split (p := (wire Λ W.T W.N ∅ (fun _ => True) F).answer x s.1.2) m
    cases e
    exact walk_only m (sat_answer h.room x _ f k)
  rw [Relay.begun, LawfulMonad.bind_assoc] at m
  obtain ⟨v, s₁, m₁, m₂⟩ := m.unserve.split
  obtain ⟨u₁, k₁, i₁⟩ := sim_each (h' := H) (I := K) (f' := fun i => order F i (.begin default [] default 0)) (fun i s a s' u k m => by
    cases m with | ask r s₁ m e =>
    cases e
    obtain ⟨k', m⟩ := step (by rintro _ _ _ _ _ ⟨⟩; rfl) k.1 m
    exact (first i _ _ _ u k.2 m).imp fun _ q => ⟨.ask r _ q.1 (.ret _ _), k', q.2⟩) ⟨sat, i₀⟩ m₁
  obtain ⟨u₂, k₂, i₂⟩ := (walk_only m₂ (going p v)).2.sim (h' := H) (I := K) (by
    rintro (x | x) s r s' u k ⟨go, m⟩
    swap; · exact go.elim
    obtain ⟨k', m⟩ := step (by rintro _ _ _ _ _ rfl; exact go.elim) k.1 m
    exact (other x _ _ _ u go k.2 m).imp fun _ q => ⟨q.1, k', q.2⟩) u₁ i₁
  have pub : Many.Asks (·.isLeft) ((wire Λ W.T W.N ∅ (fun _ => True) F).last a y) := Many.Asks.map ((asks_all _).via fun _ _ => ⟨rfl, fun _ => trivial⟩)
  refine ⟨a, y, u₂, ?_, i₂.2, (walk_only last pub).2.mono ?_⟩
  · rw [winning, upTo, LawfulMonad.bind_assoc]
    exact .ask () u₀ (names _ _) (Eq.mpr (congrArg (Walk H · u₀ a u₂) (LawfulMonad.bind_assoc ..)) (k₁.bind k₂))
  · rintro (z | z) _ _ _ ⟨left, e⟩
    exacts [⟨⟨trivial, trivial⟩, e⟩, nomatch left]
end Graupel.Keygen.Links.Joins.Control
