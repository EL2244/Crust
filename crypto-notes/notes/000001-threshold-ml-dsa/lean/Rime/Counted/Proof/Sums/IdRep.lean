import Rime.Counted.Proof.Library.Programs.Plan
import Rime.Counted.Proof.Sums.Base
open Cost Rime.Core.Many Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Core Rime.Core.Many
open Rime.Counted.Library.Programs (atop)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' d d' : Code} {a b j j' k m m' n N : ℕ} {ρ : Row} {W : World ρ.n} {x : Caps} {φ : Fees}

theorem bothOf {y : α} {z : β} {r r'} (h : Ev E v y r c m) (h' : Ev E v z r' c' m') : Ev E v (y, z) (both r r') (.pair c c') (m + m' + 1) :=
  inferInstance
theorem maybe_code [Data α] {r : _root_.Cost.Rep α} (h : ∀ a w, r a w → w = code a) : ∀ {o w}, maybe r o w → w = code o
  | none, _, g => g
  | some _, .pair _ _, g => by obtain ⟨rfl, g⟩ := g; obtain rfl := h _ _ g; rfl
  | some _, .num _, g => nomatch g.1
theorem code_maybe [Data α] {r : _root_.Cost.Rep α} : ∀ {o : Option α}, (∀ a ∈ o, r a (code a)) → maybe r o (code o)
  | none, _ => rfl | some a, h => ⟨rfl, h a rfl⟩
theorem maybe_mem {r : _root_.Cost.Rep α} {o : Option α} {a : α} (h : maybe r o w) (e : a ∈ o) : r a w.snd := by cases e; exact h.2
instance subMaybe [Data α] {r : _root_.Cost.Rep α} [s : _root_.Cost.Sub r exact] : _root_.Cost.Sub (maybe r) exact := ⟨fun _ _ => maybe_code s.out⟩
def out (f : Fin n → α) : Fin n → α := f
instance evOut [Data α] {f : Fin n → α} {r} [h : Ev E v f (table r) c m] [Up E v n N d j] [Encodes (many r N) b d' j'] :
    Ev E v (out f) (sized b) (.comp d' (.comp (upToBy .snd (.num 0) storeRound) (.pair c d)))
      (m + j + 1 + (N * (5 * N.size + 30 + 2 * N.size + 17) + 1 + 1 + 9) + 1 + j' + 1) := h.written
abbrev pick : _root_.Cost.Rep Pick := coded Fine
theorem zeroHigh_size : (code (0 : High)).size = 3073 := by decide +kernel
instance (priority := 1100) evZeroHigh : Ev E v (0 : High) highs (quote (code (0 : High))) 3073 :=
  ⟨_, _, run_quote E v _, ⟨rfl, by rw [zeroHigh_size]; omega⟩, zeroHigh_size.le⟩
instance (priority := 1100) : Sized (quote (code (0 : High))) 3073 := ⟨(size_quote _).trans_le zeroHigh_size.le⟩

def contentParts (y : Content ρ W) := (y.S, y.mu, y.w, y.plan, y.spoilt, y.signed)
section
variable {y : Content ρ W}
instance {r} [h : Ev E v y (via contentParts r) c m] : Ev E v (contentParts y) r c m := h.as fun _ => id
instance {r x₁ x₂ x₃ x₄ x₅ x₆} [h : Ev E v (x₁, x₂, x₃, x₄, x₅, x₆) r c m] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ : Content ρ W) (via contentParts r) c m := h.as fun _ => id
instance {r} [h : Ev E v (contentParts y).1 r c m] : Ev E v y.S r c m := h
instance {r} [h : Ev E v (contentParts y).2.1 r c m] : Ev E v y.mu r c m := h
instance {r} [h : Ev E v (contentParts y).2.2.1 r c m] : Ev E v y.w r c m := h
instance {r} [h : Ev E v (contentParts y).2.2.2.1 r c m] : Ev E v y.plan r c m := h
instance {r} [h : Ev E v (contentParts y).2.2.2.2.1 r c m] : Ev E v y.spoilt r c m := h
instance {r} [h : Ev E v (contentParts y).2.2.2.2.2 r c m] : Ev E v y.signed r c m := h
end
abbrev content : _root_.Cost.Rep (Content ρ W) := via contentParts (both (sized 6) (both (sized 514) (both (table (maybe (table six)))
  (both (maybe (table (both (maybe pick) any))) (both (sized 2) asSet)))))
instance {y : Content ρ W} : Chosen y.honest := ⟨⟩
instance {y : Content ρ W} {i} [h : Ev E v (i ∈ y.S.1 \ W.C) (sized b) c m] : Ev E v (i ∈ y.honest) (sized b) c m := h
def relayParts (y : Many.Relay ρ W) := (y.r, y.asked, y.dealt, y.shares, y.contents, y.next)
section
variable {y : Many.Relay ρ W}
instance {r} [h : Ev E v y (via relayParts r) c m] : Ev E v (relayParts y) r c m := h.as fun _ => id
instance {r x₁ x₂ x₃ x₄ x₅ x₆ x₇} [h : Ev E v (x₂, x₃, x₄, x₅, x₆, x₇) r c m] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ : Many.Relay ρ W) (via relayParts r) c m := h.as fun _ => id
instance {r} [h : Ev E v (relayParts y).1 r c m] : Ev E v y.r r c m := h
instance {r} [h : Ev E v (relayParts y).2.1 r c m] : Ev E v y.asked r c m := h
instance {r} [h : Ev E v (relayParts y).2.2.1 r c m] : Ev E v y.dealt r c m := h
instance {r} [h : Ev E v (relayParts y).2.2.2.1 r c m] : Ev E v y.shares r c m := h
instance {r} [h : Ev E v (relayParts y).2.2.2.2.1 r c m] : Ev E v y.contents r c m := h
instance {r} [h : Ev E v (relayParts y).2.2.2.2.2 r c m] : Ev E v y.next r c m := h
end
abbrev relay (j : ℕ) : _root_.Cost.Rep (Many.Relay ρ W) := via relayParts (both (sized 8) (both (sized 2) (both (sized 2) (both (table (maybe pieces))
  (both (shelf (fun _ => (0 : ℕ)) (both content (ctr j)) j) (ctr j))))))

theorem notOra {t : ℕ} (h : t ≠ 0) : (pair (num t) w).fst = num 0 ↔ false = true := ⟨fun e => absurd (num.inj e) h, nofun⟩
theorem six_size (y : Vec 6 Fq) : (code y).size ≤ 38401 := size_list fun i => fq_size (y i)
theorem five_size (y : Vec 5 Fq) : (code y).size ≤ 32001 := size_list fun i => fq_size (y i)
theorem high_size (y : High) : (code y).size ≤ 18433 := size_list (b := 11) fun i => Nat.succ_le_succ (Nat.size_le.2 (y i).isLt)
instance (priority := 1200) : _root_.Cost.Small (Vec 6 Fq) 38401 := ⟨six_size⟩
instance (priority := 1200) : _root_.Cost.Small (Vec 5 Fq) 32001 := ⟨five_size⟩
instance (priority := 1200) : _root_.Cost.Small High 18433 := ⟨high_size⟩
abbrev again5 : Code := .pair .fst (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .snd))
  (.pair (.comp .fst (.comp .snd (.comp .snd .snd))) (.comp .snd (.comp .snd (.comp .snd .snd))))))
abbrev Below (x : Caps) := Prog (Core.Call (.cells x.ρ.t) ⊕ Empty) (Two Core.Call.Reply Nothing)
theorem ask_core {z : Core.Call (.cells x.ρ.t)} (h : Ev E v z (sized b) c m) (ok : (corePort x φ).call z (.inl (code z))) :
    _root_.Cost.Ex E δ (atop E (corePort x φ)) v (call (Sum.inl z) : Below x _) ((corePort x φ).reply z) (.comp .ask c)
                  (m + b + ((corePort x φ).fee z + 70) + 1) :=
  Ex.call (x := Sum.inl z) (r := fun _ w => sized b z w) (h := h.as fun _ => id) (a := ⟨fun w g => ⟨g.1 ▸ ok, g.2, le_rfl⟩⟩)
instance exDeal {y : Vec 6 Fq} [h : Ev E v y six c m] : _root_.Cost.Ex E δ (atop E (corePort x φ)) v (call (Sum.inl (Core.Call.deal y)) : Below x _)
    (exact (α := Option (Vec 6 Fq))) (.comp .ask (.pair (.num 1) c)) (m + φ.op + 38500) := by
  have s (u) (g : six y u) : sized 38404 (Core.Call.deal (t := .cells x.ρ.t) y) (pair (num 1) u) := ⟨by rw [g.1]; rfl, size_tag le_rfl g.2⟩
  have := (s _ ⟨rfl, six_size y⟩).2
  exact (ask_core (h.tag 1 s) ⟨_, rfl, ⟨⟨rfl, this.trans (by omega)⟩, trivial⟩, notOra (Nat.succ_ne_zero _)⟩).mono
    (fun _ _ => id) (by simp only [corePort, port, Nat.size_one]; omega)
abbrev tried {t : ℕ} : _root_.Cost.Rep (Dig × Wrap t × ℕ × Pair × Vec 6 Fq) := both (sized 514) (both wrapped (both (upto 5) (both (pairs 20) six)))
instance exDraw {mu off n e y r} [h : Ev E v (mu, off, n, e, y) r c m] [s : _root_.Cost.Sub r tried] : _root_.Cost.Ex E δ (atop E (corePort x φ)) v
    (call (Sum.inl (Core.Call.draw ⟨mu, off, n, x.ρ.V, x.ρ.L, rowM x.ρ, e, 0, y⟩)) : Below x _) (maybe (both highs (maybe pick)))
    (.comp .ask (.pair (.num 2) (.comp again5 c))) (m + φ.op + 132500) := by
  obtain ⟨u, -, -, g, -⟩ := h.out
  obtain ⟨g1, g2, g3, g4, g5⟩ := s.out _ _ g
  have z : (code (mu, off, n, e, y)).size ≤ 132367 := by
    have := g1.1 ▸ g1.2; have := g2.1 ▸ g2.2; have := g4.2.size; have := g5.1 ▸ g5.2
    have := (Nat.size_le_size g3.2).trans (show Nat.size 5 ≤ 3 by decide)
    change (code mu).size + ((code off).size + (n.size + 1 + ((code e).size + (code y).size + 1) + 1) + 1) + 1 ≤ _
    simp only at *; omega
  have h1 : Ev E v (mu, off, n, e, y) (sized 132367) (.comp again5 c) (m + 27 + 1) := h.comp fun w p => by
    obtain ⟨p1, p2, p3, p4, p5⟩ := s.out _ _ p
    exact ⟨pair w.fst (pair w.snd.fst (pair w.snd.snd.fst (pair w.snd.snd.snd.fst w.snd.snd.snd.snd))), 27, rfl,
      by rw [p1.1, p2.1, p3.1, p4.1, p5.1]; exact ⟨rfl, z⟩, le_rfl⟩
  have t : (code (Core.Call.draw (t := .cells x.ρ.t) ⟨mu, off, n, x.ρ.V, x.ρ.L, rowM x.ρ, e, 0, y⟩)).size ≤ 132371 := by
    change Nat.size 2 + 1 + (code (mu, off, n, e, y)).size + 1 ≤ _; simp only [sz]; omega
  refine (ask_core (b := 132371) (h1.tag 2 fun u p => by rw [p.1]; exact ⟨rfl, t⟩) ⟨_, rfl, ⟨⟨rfl, t.trans (by omega)⟩, rfl, rfl, rfl, rfl, g3.2, g4.2⟩,
    notOra (Nat.succ_ne_zero _)⟩).mono (fun r w p => ?_) (by simp only [corePort, port, sz]; omega)
  exact p.1 ▸ code_maybe fun y hy => ⟨⟨rfl, high_size y.1⟩, code_maybe fun q hq => ⟨rfl, p.2 y hy q hq⟩⟩
instance exPeek {n i} [h : Ev E v n (ctr j) c m] [h' : Ev E v i (upto 4) c' m'] : _root_.Cost.Ex E δ (atop E (corePort x φ)) v
    (call (Sum.inl (Core.Call.peek n i)) : Below x _) (maybe (both (sized 2) (maybe (pairs 40))))
    (.comp .ask (.pair (.num 3) (.pair c c'))) (m + m' + φ.op + 400) := by
  obtain ⟨_, -, -, g, -⟩ := h.out
  have l := h'.most; have := ctr_lt g; have := (sized_num.1 (ctr_sized g)).2
  have := (Nat.size_le_size l).trans (show Nat.size 4 ≤ 3 by decide)
  have t : (code (Core.Call.peek (t := .cells x.ρ.t) n i)).size ≤ 310 := by
    change Nat.size 3 + 1 + (n.size + 1 + (i.size + 1) + 1) + 1 ≤ _; rw [show Nat.size 3 = 2 by decide]; omega
  refine (ask_core (b := 310) ((h.two h').tag 3 fun u ⟨_, _, e, p, p'⟩ => by rw [e, p.1, p'.1]; exact ⟨rfl, t⟩)
    ⟨_, rfl, ⟨⟨rfl, t.trans (by omega)⟩, by omega, by omega⟩, notOra (Nat.succ_ne_zero _)⟩).mono (fun r w p => ?_)
    (by simp only [corePort, port, show Nat.size 3 = 2 by decide]; omega)
  exact p.1 ▸ code_maybe fun y hy => ⟨⟨rfl, Small.out y.1⟩, code_maybe fun q hq => ⟨rfl, p.2 y hy q hq⟩⟩
end Rime.Counted.Sums
