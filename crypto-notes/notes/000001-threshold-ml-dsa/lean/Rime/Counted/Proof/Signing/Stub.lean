import Rime.Counted.Proof.Signing.Join
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Steering (hashAt)
variable {Q : Type} {R : Q → Type} {J : Port Q R} {x : Caps} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {φ φ' : Fees} {v : Val}
  {c c' c'' ct ch : Code} {a b j m m' m'' n B f g : ℕ}

theorem Ex.step (L : Lends E x φ') {G : Group x.G} {s : Rime.Share x.G} {r : Room} {y : Masked.Req x.ρ x.W} {l ρ}
    (h : Ev E v (G, s, r, y, l) ρ c m) [t : _root_.Cost.Sub ρ (stepIn φ'.β)] :
    _root_.Cost.Ex E δ (askPort θ φ') v (Masked.step G s r y l) (stepped φ'.β y) (.comp (step_made x).code c) (m + (stepPrice x.ρ).at φ' + 1) :=
  Ex.from h fun w p => (step_made x).spec E φ' δ θ (G, s, r, y, l) w (t.out _ _ p)
instance exStep [L : Lends E x φ] {p : Rates} {G : Group x.G} {s : Rime.Share x.G} {r : Room} {y : Masked.Req x.ρ x.W} {l ρ}
    [h : Ev E v (G, s, r, y, l) ρ c m] [t : _root_.Cost.Sub ρ (stepIn φ.β)] : _root_.Cost.Ex E δ (askPort θ (p.at φ)) v (Masked.step G s r y l) (stepped φ.β y)
      (.comp (step_made x).code c) (m + (stepPrice x.ρ).at (p.at φ) + 1) := Ex.step (L.rates p) h (t := t)
instance evToShare {s : Rime.Held x.G} [h : Ev E v s holder c m] : Ev E v s.toShare share (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, ⟨by rw [p.1]; rfl, p.2⟩, le_rfl⟩
instance evShareOf {i : Party x.G} {k : Key} {e : PieceSet x.G → Pair} {r r' r''} [h : Ev E v i r c m] [_root_.Cost.Sub r exact] [h' : Ev E v k r' c' m']
    [_root_.Cost.Sub r' exact] [h'' : Ev E v e r'' c'' m''] [t : _root_.Cost.Sub r'' pieces] :
    Ev E v (⟨i, k, e⟩ : Rime.Share x.G) share (.pair c (.pair c' c'')) (m + (m' + m'' + 1) + 1) :=
  (Ev.codes h (Ev.codes h' (h''.into (r' := pieces)))).as fun _ p => ⟨p, let ⟨_, _, _, q, _⟩ := h''.out; (t.out _ _ q).2⟩

theorem Vias.ora {Q₀ : Type} {R₀ : Q₀ → Type} {J₀ : Port Q₀ R₀} {t} {p : (z : Q₀) → X x.T (R₀ z)}
    (h : Vias E δ J₀ (textPort θ { φ with op := 0 }) t p c) : Vias E δ J₀ (oraPort θ φ) t p c :=
  have H : ∀ z u, (textPort θ { φ with op := 0 }).call z u → (oraPort θ φ).call z u ∧
      (oraPort θ φ).fee z = (textPort θ { φ with op := 0 }).fee z ∧ ∀ r w, (oraPort θ φ).reply z r w → (textPort θ { φ with op := 0 }).reply z r w :=
    fun z u e => ⟨e.1, by simp only [oraPort, textPort, ite_self]; rfl, fun _ _ => id⟩
  ⟨fun z u e => (h.call z u e).port le_rfl H, fun z u e => (h.pass z u e).port le_rfl H⟩
instance viaAnswer [Lends E x φ] {s : Rime.Held x.G} [h : Ev E v s holder c m] :
    Via E δ (oraPort θ φ) v (s.answer (T := x.T)) (askPort θ (answering.at φ)) c (answer_made x).code m :=
  Via.of h fun t p => Vias.ora ((answer_made x).spec E φ δ θ 0 s t p)
instance viaAnswerText [Lends E x φ] {s : Rime.Held x.G} [h : Ev E v s holder c m] :
    Via E δ (textPort θ φ) v (s.answer (T := x.T)) (askPort θ (answering.at φ)) c (answer_made x).code m :=
  Via.of h fun t p => (answer_made x).spec E φ δ θ φ.op s t p

instance joinRecords [Lends E x φ] {i : Party x.G} {ns r} {l : Records x} [h : Ev E v i r c m] [s : _root_.Cost.Sub r exact]
    [h' : Ev E v ns (fine b) c' m'] [h'' : Ev E v l (recordAt j) c'' m''] :
    Ev E v (ns.map (fun n => (i, n)) ++ l) (recordAt (j + 2)) (.comp (recorded_made x).code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + (7300000 + 8 * b + 6 * wd j) + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ =>
    (recorded_made x).spec E φ j b (i, ns, l) _ (e ▸ e' ▸ ⟨s.out _ _ p, p', p''⟩)
theorem via_verdict (hash : Bytes → Prog Q R Out) (T : Signer x.G) (p k l y₁ y₂ y₃ y₄) :
    (verdict T p call k l y₁ y₂ y₃ y₄).via hash = verdict T p hash k l y₁ y₂ y₃ y₄ := by
  simp only [verdict, Common.via_bind, via_pure, Steering.via_pointOf]
instance exVerdict [Lends E x φ] {hash : Bytes → Prog Q R Out} [H : Via E δ J v hash (hashAt B f g) ct ch n] {G : Group x.G} {l o r}
    [h : Ev E v G r c m] [s : _root_.Cost.Sub r group] [h' : Ev E v l (recordAt j) c' m'] [h'' : Ev E v o (strings φ') c'' m'']
    [e : Le 15618 B] [e' : Le (φ'.β + 600) B] [e'' : Fact (j < 2 ^ 300)] :
    _root_.Cost.Ex E δ J v (verdict x.T (Model.claim x.weak) hash G.pk l o.1 o.2.1 o.2.2.1 o.2.2.2) (sized 2)
                  (viaCode (.comp (verdict_made x).code (.pair c (.pair c' c''))) ct ch)
                  (m + (m' + m'' + 1) + 1 + verdictSteps φ'.β j f g + 1 + n + 6) :=
  via_verdict hash _ _ _ _ _ _ _ _ ▸ Ex.via (h := Ex.from (h.two (h'.two h'')) fun _ ⟨_, _, e₁, p, _, _, e₂, p', p''⟩ =>
    (verdict_made x).spec E φ δ B f g j φ' (G, l, o) _ e.out e'.out e''.out (e₁ ▸ e₂ ▸ ⟨s.out _ _ p, p', p''⟩))
end Rime.Counted
