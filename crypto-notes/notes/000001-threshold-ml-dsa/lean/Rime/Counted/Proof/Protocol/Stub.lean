import Rime.Counted.Proof.Protocol.Step
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

theorem piece_made (x : Caps) : Made 100000 fun c => ∀ E φ [Lends E x φ] θ δ (seed : Key) (sid : Dig) (C : PieceSet x.G),
    _root_.Cost.Ex E δ (textPort θ φ) (code (seed, sid, C)) (piece seed sid C).run (maybe (both (sized 7) (pairs 9))) c ((piecePrice x).at φ) := piece_made' x
theorem check_made (x : Caps) : Made 1200 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (r : RecoveryData x.G) u b, named θ φ p u →
    (code r).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code r)) (check p r).run (maybe fun g w => group g w ∧ RecOk r) c (checkPrice.at φ + 11 * b) := check_made' x
theorem recover_made (x : Caps) : Made 145000 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) (r : RecoveryData x.G) u b,
    named θ φ p u → (code r).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, r))) (recover p seed i r).run
      (maybe (both group holder)) c ((recoverPrice x).at φ + 11 * b) := recover_made' x
theorem unboxed_made (x : Caps) : Made 2600 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) (r : RecoveryData x.G) u b,
    named θ φ p u → (code r).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, r))) (unboxed p seed i r).run
      (maybe (sized 3842)) c (unboxedPrice.at φ + 11 * b) := unboxed_made' x
theorem start_made (x : Caps) : Made 2100 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) u,
    named θ φ p u → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i))) (start p seed i).run (maybe (both message inst)) c ((startPrice x).at φ) := start_made' x
theorem step_made (x : Caps) : Made 292000 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) (a : Run x.G)
    (r : Rime.Reply x.G) u b, named θ φ p u → InstOk a → (code r).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, a, r)))
      (a.step p seed i r).run (maybe (both message (maybe inst))) c ((stepPrice x).at φ + 5 * b) := step_made' x
theorem spill_made (x : Caps) : Made 5000 fun c => ∀ E φ [Lends E x φ] θ δ (i : Party x.G) (a : Run x.G) (r : Rime.Reply x.G),
    InstOk a → _root_.Cost.Ex E δ (textPort θ φ) (code (i, a, r)) (a.spill i r).run (maybe message) c ((spillPrice x).at φ) := spill_made' x

theorem ex_on [Data α] {y : α} {Q R} {J : Port Q R} {q : Prog Q R β} {r} (h : Ev E v y (sized a) c m) (g : _root_.Cost.Ex E δ J (code y) q r c' n) :
    _root_.Cost.Ex E δ J v q r (.comp c' c) (m + n + 1) := Ex.from h fun _ u => u.1 ▸ g
theorem ex_two [Data α] {γ} {y : α} {z : γ} {Q R} {J : Port Q R} {q : Prog Q R β} {r t d} (h : Ev E v z t c m) (h' : Ev E v y (sized a) c' m')
    (g : ∀ u, t z u → _root_.Cost.Ex E δ J (pair u (code y)) q r d n) : _root_.Cost.Ex E δ J v q r (.comp d (.pair c c')) (m + m' + 1 + n + 1) :=
  Ex.from (h.two h') fun _ ⟨u, _, e, g₁, g₂⟩ => e ▸ g₂.1 ▸ g u g₁
variable [L : Lends E x φ] {p : Description x.G} {K : Key} {d : Dig} {i : Party x.G} {c'' : Code} {m'' : ℕ}
instance exPiece {C : PieceSet x.G} [h : Field E v (K, d, C) s c m] : _root_.Cost.Ex E δ (textPort θ φ) v (piece K d C).run
    (maybe (both (sized 7) (pairs 9))) (.comp (piece_made x).code c) (m + (piecePrice x).at φ + 1) :=
  ex_on h.out ((piece_made x).spec E φ θ δ K d C)
variable [h : Ev E v p (named θ φ) c m]
include h in
theorem exCheck' {r : RecoveryData x.G} (h' : Ev E v r (sized b) c' m') : _root_.Cost.Ex E δ (textPort θ φ) v (check p r).run
    (maybe fun g w => group g w ∧ RecOk r) (.comp (check_made x).code (.pair c c')) (m + m' + 1 + (checkPrice.at φ + 11 * b) + 1) :=
  let ⟨_, g⟩ := held_of h'; ex_two h h' fun u t => (check_made x).spec E φ θ δ p r u b t (g.1 ▸ g.2)
instance exRecover {r : RecoveryData x.G} [h' : Field E v (K, i) s c' m'] [h'' : Ev E v r (sized b) c'' m''] :
    _root_.Cost.Ex E δ (textPort θ φ) v (recover p K i r).run (maybe (both group holder))
                  (.comp (recover_made x).code (.pair c (.comp regroup (.pair c' c'')))) (m + (m' + m'' + 12) + 1 + ((recoverPrice x).at φ + 11 * b) + 1) :=
  let ⟨_, g⟩ := held_of h''; ex_two h (ev_regroup h'.out h'') fun u t => (recover_made x).spec E φ θ δ p K i r u b t (g.1 ▸ g.2)
instance exUnboxed {r : RecoveryData x.G} [h' : Field E v (K, i) s c' m'] [h'' : Ev E v r (sized b) c'' m''] :
    _root_.Cost.Ex E δ (textPort θ φ) v (unboxed p K i r).run (maybe (sized 3842))
                  (.comp (unboxed_made x).code (.pair c (.comp regroup (.pair c' c'')))) (m + (m' + m'' + 12) + 1 + (unboxedPrice.at φ + 11 * b) + 1) :=
  let ⟨_, g⟩ := held_of h''; ex_two h (ev_regroup h'.out h'') fun u t => (unboxed_made x).spec E φ θ δ p K i r u b t (g.1 ▸ g.2)
instance exStart [h' : Field E v (K, i) s c' m'] : _root_.Cost.Ex E δ (textPort θ φ) v (start p K i).run (maybe (both message inst))
    (.comp (start_made x).code (.pair c c')) (m + m' + 1 + (startPrice x).at φ + 1) :=
  ex_two h h'.out fun u t => (start_made x).spec E φ θ δ p K i u t
instance exStep {y : Run x.G} {r : Rime.Reply x.G} {c₁ m₁} [h' : Field E v (K, i) s c' m'] [h₁ : Ev E v y inst c₁ m₁] [h'' : Ev E v r (sized b) c'' m''] :
    _root_.Cost.Ex E δ (textPort θ φ) v (y.step p K i r).run (maybe (both message (maybe inst)))
                  (.comp (step_made x).code (.pair c (.comp regroup (.pair c' (.pair c₁ c'')))))
                  (m + (m' + (m₁ + m'' + 1) + 12) + 1 + ((stepPrice x).at φ + 5 * b) + 1) :=
  let ⟨_, g⟩ := held_of h''; let ⟨_, g₁⟩ := held_of h₁
  ex_two h (ev_regroup h'.out (codePair (h := sizedInst) (h' := h''))) fun u t => (step_made x).spec E φ θ δ p K i y r u b t g₁.2 (g.1 ▸ g.2)
omit h in
instance exSpill {y : Run x.G} {r : Rime.Reply x.G} [h : Ev E v i (sized a) c m] [h' : Ev E v y inst c' m'] [h'' : Ev E v r (sized b) c'' m''] :
    _root_.Cost.Ex E δ (textPort θ φ) v (y.spill i r).run (maybe message) (.comp (spill_made x).code (.pair c (.pair c' c'')))
                  (m + (m' + m'' + 1) + 1 + (spillPrice x).at φ + 1) :=
  let ⟨_, g₁⟩ := held_of h'
  ex_on (codePair (h := h) (h' := codePair (h := sizedInst) (h' := h''))) ((spill_made x).spec E φ θ δ i y r g₁.2)
end Rime.Counted.Protocol
