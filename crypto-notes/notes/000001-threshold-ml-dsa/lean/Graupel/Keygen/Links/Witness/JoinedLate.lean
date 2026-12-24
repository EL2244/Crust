import Graupel.Keygen.Links.Witness.JoinedPairs
import Graupel.Keygen.Links.Witness.JoinedNames
import Graupel.Keygen.Links.Witness.Run
/-! # The relay of rounds 23 to 32 and the forgery, under any host that follows the answers of the game -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Whole Many
open MoulinUnaided.Played (Walk still atop)
open MoulinUnaided.EngineWire.Single (walk_only)
open Graupel.Control (Sure)

section
variable {Q Q' α β ι σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem walk_of_sure {g : (x : Q) → R x} {p : Prog Q R α} {P : α → Prop} (h : Sure g p P) : ∃ a, Walk (still g) p () a () ∧ P a := by
  induction p with
  | ret a => exact ⟨a, .ret _ _, h⟩
  | draw μ k ih => obtain ⟨b, m⟩ := μ.support_nonempty; exact (ih b (h b m)).imp fun _ q => ⟨.draw b m q.1, q.2⟩
  | ask x k ih => exact (ih _ h).imp fun _ q => ⟨.ask _ () rfl q.1, q.2⟩
theorem carry {h : MoulinUnaided.Played.Host R σ} {h' : MoulinUnaided.Played.Host R τ} (φ : σ → τ) {p : Prog Q R α} {s a s'} (m : Walk h p s a s')
    (step : ∀ x s r s', h x s r s' → h' x (φ s) r (φ s')) : Walk h' p (φ s) a (φ s') := by
  induction m with
  | ret => exact .ret _ _
  | draw b hb _ ih => exact .draw b hb ih
  | ask r s₁ hx _ ih => exact .ask r _ (step _ _ _ _ hx) ih
theorem sim_each {h : MoulinUnaided.Played.Host R σ} {h' : MoulinUnaided.Played.Host R' τ} {I : σ → τ → Prop} : ∀ {n : ℕ} {f : Fin n → Prog Q R β}
    {f' : Fin n → Prog Q' R' β}, (∀ i s a s' u, I s u → Walk h (f i) s a s' → ∃ u', Walk h' (f' i) u a u' ∧ I s' u') →
    ∀ {s v s' u}, I s u → Walk h (each n f) s v s' → ∃ u', Walk h' (each n f') u v u' ∧ I s' u'
  | 0, _, _, _, _, _, _, u, i, m => by cases m; exact ⟨u, .ret _ _, i⟩
  | _ + 1, f, _, step, _, _, _, u, i, m => by
    obtain ⟨a, s₁, m₁, m⟩ := Walk.split (p := f 0) m
    obtain ⟨v, s₂, m₂, m⟩ := m.split
    cases m
    obtain ⟨u₁, k₁, i₁⟩ := step 0 _ _ _ _ i m₁
    obtain ⟨u₂, k₂, i₂⟩ := sim_each (fun i => step i.succ) i₁ m₂
    exact ⟨u₂, k₁.bind (k₂.bind (.ret _ _)), i₂⟩
theorem asks_fold {ok : Q → Prop} {f : β → ι → Prog Q R β} (h : ∀ z x, Many.Asks ok (f z x)) : ∀ (l : List ι) z, Many.Asks ok (l.foldlM f z)
  | [], _ => trivial
  | x :: l, z => by rw [List.foldlM_cons]; exact (h z x).bind (asks_fold h l)
theorem Only.both {ok ok' : Q → Prop} {P P' : α → Prop} {p : Prog Q R α} (h : Only ok P p) (h' : Only ok' P' p) :
    Only (fun x => ok x ∧ ok' x) (fun a => P a ∧ P' a) p := by
  induction p with
  | ret => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact ⟨⟨h.1, h'.1⟩, fun r => ih r (h.2 r) (h'.2 r)⟩
end

variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E}
/-- Fixed answers, at the streams that two parties of the committee read in the session. -/
def near (W : Relay.Walk Λ) : MoulinUnaided.Played.Host (Two Public.Ans (Tools.Secret.Ans (S := Λ.Name) (D := Λ.Hist) Λ)) Unit :=
  fun z _ r _ => (Under W.name z ∧ Apart W.N z) ∧ r = W.g z
/-- All calls but the order to begin and the naming of shares. -/
def Going : Call Λ T N F ⊕ Names → Prop | .inl (.inr (.inr (.inr (_, .begin ..)))) | .inr _ => False | _ => True
theorem going (msg m) : Many.Asks (Going (F := F)) ((List.range' 23 9).foldlM (fun y ι => common Λ T N F (sums ι) y) ([], m) >>= fun y =>
    Relay.breaking T N F msg y.1) := by
  refine (asks_fold (fun _ _ => Many.Asks.map (asks_each fun _ => by exact ⟨trivial, fun _ => trivial⟩)) _ _).bind fun _ =>
    (asks_fold (fun _ _ => (asks_all _).via ?_) _ _).bind fun _ => (asks_all _).via fun _ _ => ⟨trivial, fun _ => trivial⟩
  rintro (_ | _) _ <;> exact ⟨trivial, fun _ => trivial⟩
theorem late {W : Relay.Walk Λ} (h : W.Tied) (mark : W.mark = fun _ => False) (pads : W.pads = True) (bit : W.d.made.bit = 1)
    (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P) (hd : W.d ∈ Whole.Drawn.law.support) (keys : Party → Party → Key)
    {y₀ : (wire Λ W.T W.N ∅ (fun _ => True) F).S} (waits : W.At (W.log F) W.start (true, y₀)) (seated : Seated W.name y₀) (placed : Placed y₀)
    {σ : Type} {H : MoulinUnaided.Played.Host (Tamper.Named (Call.Ans Λ W.T W.N F) Names) σ} {I : (wire Λ W.T W.N ∅ (fun _ => True) F).S → σ → Prop}
    (names : ∀ x u, H (.inr x) u () u)
    (other : ∀ x y r y' u, Going (.inl x) → I y u → Walk (near W) ((wire Λ W.T W.N ∅ (fun _ => True) F).answer x y) () (r, y') () →
      ∃ u', H (.inl x) u r u' ∧ I y' u')
    (first : ∀ i y r y' u, I y u → Walk (near W) ((wire Λ W.T W.N ∅ (fun _ => True) F).answer
      (.inr (.inr (.inr (i, .begin W.name W.past (W.names i) (keys i))))) y) () (r, y') () →
      ∃ u', H (.inl (.inr (.inr (.inr (i, .begin default [] default 0))))) u r u' ∧ I y' u') {u₀} (i₀ : I y₀ u₀) (msg) :
    ∃ a y u, Walk H (forging Λ W.T W.N F msg ()) u₀ a u ∧ I y u ∧ Walk (near W) ((wire Λ W.T W.N ∅ (fun _ => True) F).last a y) () True () := by
  obtain ⟨⟨a, b, y⟩, m, last⟩ := walk_of_sure (Relay.Walk.sure_forging (keys := keys) (w := 0) h mark pads bit sizes hd waits msg)
  obtain ⟨p, last, hp⟩ := walk_of_sure last
  cases eq_true hp
  let K (s : (Bool × (wire Λ W.T W.N ∅ (fun _ => True) F).S) × Unit) (u : σ) := (Seated W.name s.1.2 ∧ Placed s.1.2) ∧ I s.1.2 u
  have step {x s r s'} (f : x.Fits W.name) (k : Seated W.name s.1.2 ∧ Placed s.1.2)
      (m : atop (still W.g) (Early.known W.N ∅ (wire Λ W.T W.N ∅ (fun _ => True) F) 0) (.inl x) s r s') :
      (Seated W.name s'.1.2 ∧ Placed s'.1.2) ∧ Walk (near W) ((wire Λ W.T W.N ∅ (fun _ => True) F).answer x s.1.2) () (r, s'.1.2) () := by
    obtain ⟨⟨_, _⟩, _⟩ := s'
    obtain ⟨_, _, m, e⟩ := Walk.split (p := (wire Λ W.T W.N ∅ (fun _ => True) F).answer x s.1.2) m
    cases e
    exact walk_only m (Only.both (under_answer x _ f k.1) (apart_answer h.room x _ k.2))
  rw [Relay.begun, LawfulMonad.bind_assoc] at m
  obtain ⟨v, s₁, m₁, m₂⟩ := m.unserve.split
  obtain ⟨u₁, k₁, i₁⟩ := sim_each (h' := H) (I := K) (f' := fun i => order Λ W.T W.N F i (.begin default [] default 0)) (fun i s a s' u k m => by
    cases m with | ask r s₁ m e =>
    cases e
    obtain ⟨k', m⟩ := step (by exact rfl) k.1 m
    exact (first i _ _ _ u k.2 m).imp fun _ q => ⟨.ask r _ q.1 (.ret _ _), k', q.2⟩) ⟨⟨seated, placed⟩, i₀⟩ m₁
  obtain ⟨u₂, k₂, i₂⟩ := (walk_only m₂ (going msg v)).2.sim (h' := H) (I := K) (by
    rintro (x | x) s r s' u k ⟨go, m⟩
    swap; · exact go.elim
    obtain ⟨k', m⟩ := step (by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact go.elim | trivial) k.1 m
    exact (other x _ _ _ u go k.2 m).imp fun _ q => ⟨q.1, k', q.2⟩) u₁ i₁
  refine ⟨a, y, u₂, ?_, i₂.2, (walk_only last (public_last a y)).2.mono ?_⟩
  · rw [forging, relay, upTo, LawfulMonad.bind_assoc]
    exact .ask () u₀ (names _ _) (Eq.mpr (congrArg (Walk H · u₀ a u₂) (LawfulMonad.bind_assoc ..)) (k₁.bind k₂))
  · rintro (z | z) _ _ _ ⟨left, e⟩
    exacts [⟨⟨trivial, trivial⟩, e⟩, nomatch left]
end Graupel.Keygen.Links.Control
