import Rime.Counted.Proof.Chain.Port
import Rime.Counted.Proof.Chain.Still
import Rime.Counted.Proof.Library.Programs.TopJoin
open Cost Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
variable {x : Caps} {I Q α I' Q' α' I'' Q'' α'' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V' : Z' → Type} {E : Library} {δ : ℝ≥0∞}

def onM (θ : Ghost x) (E : Library) (U : Port Q R) (m : Merges x V) : Port (Q ⊕ Z) (Two R V) :=
  onto E U 64 (fun z => pieceAt θ (m.at' z)) fun z w => m.get z (pieceOf x.L (m.at' z) w)
theorem atop_eq (θ : Ghost x) (U : Port Q R) : atop E U = onM θ E U noM := by
  unfold onM atop; congr 1; funext e; exact e.elim
theorem join_onM (θ : Ghost x) (U : Port Q R) (U' : Port Q' R') (m : Merges x V) (m' : Merges x V') :
    (onM θ E U m).join (onM θ E U' m') = onM θ E U' (two m m') := by
  unfold onM; rw [join_onto]; congr 1 <;> funext z <;> cases z <;> rfl
def moves (β f : ℕ) : Fees := ⟨β, 0, 0, 0, 0, 0, 0, 0, 0, 0, f⟩
structure Upper (E : Library) (δ : ℝ≥0∞) (β : ℕ) (M : Reduction) (X : Chain x I' R' α') (J : Ghost x → Port (Q' ⊕ X.Z) (Two R' X.V))
    (S : Ghost x → ℕ → _root_.Cost.Rep X.σ) (rI' : _root_.Cost.Rep I') (rα' : _root_.Cost.Rep α') (f start out next : ℕ) : Prop where
  first : ∀ θ i w, rI' i w → Sim δ (J θ) (fun y (z : Val × ℕ) g => ∃ k, (seeds x y.1 z.1.fst ∧ ∀ τ, S ⟨τ, y.1⟩ k y.2 z.1.snd) ∧
    z.2 + g + k ≤ start) (X.first i) (run E M.first w)
  rest : ∀ θ, Cert E δ M Sum.isLeft X (movePort θ (moves β f) _) (J θ) (S θ) never (sized β) never rα' 0 (fun _ => out) fun _ => next
variable {β f start out next f' start' out' next' : ℕ} {M M' : Reduction} {X : Chain x I' R' α'} {S : Ghost x → ℕ → _root_.Cost.Rep X.σ} {rI' : _root_.Cost.Rep I'}
  {rα' : _root_.Cost.Rep α'} {rI'' : _root_.Cost.Rep I''} {rα'' : _root_.Cost.Rep α''}
theorem Upper.more {J} (C : Upper E δ β M X J S rI' rα' f start out next) (h : f ≤ f') (h' : start ≤ start') (h'' : out ≤ out') :
    Upper E δ β M X J S rI' rα' f' start' out' next :=
  ⟨fun θ i w hw => (C.first θ i w hw).mono fun _ _ _ ⟨k, a, b⟩ => ⟨k, a, b.trans h'⟩,
    fun θ => ((C.rest θ).above (above_move (φ' := moves β f') rfl h)).more (fun _ => le_rfl) le_rfl fun _ => h''⟩
theorem comp_rest {θ : Ghost x} {m : Merges x X.V} {L : Layer I' R' α' I'' R'' α''} {m' : Merges x L.V} {U : Port Q' R'} {U' : Port Q'' R''}
    {o S S' r₁ r₂ s} (C : Cert E δ M Sum.isLeft X (movePort θ (moves β f) _) (onM θ E U m) S never (sized β) never rα' 0 (fun _ => out) fun _ => next)
    (C' : Cert E δ M' o L U (onM θ E U' m') S' r₁ rα' r₂ rα'' s (fun _ => out') fun _ => next') (tag : Tagged U o) (ho : out' ≤ next) :
    Cert E δ (Library.Programs.below M M') Sum.isLeft (X.comp L) (movePort θ (moves β (f + 21)) _) (onM θ E U' (two m m')) (twice S S') never (sized β) never rα'' 0
      (fun _ => out + 12) fun _ => next' :=
  ((Cert.comp C (C'.later.more (fee := U.fee) (out' := fun _ => next) (fun _ => le_rfl) le_rfl fun _ => ho) (fits_marker tag)
    fun z v s t k hz hc _ => by cases z; exacts [hc.elim, nomatch hz]).at (join_onM ..)).later
theorem Upper.below {m : Merges x X.V} {L : Layer I' R' α' I'' R'' α''} {m' : Merges x L.V} {U : Ghost x → Port Q' R'} {U' : Ghost x → Port Q'' R''}
    {o S'} (C : Upper E δ β M X (fun θ => onM θ E (U θ) m) S rI' rα' f start out next)
    (C' : ∀ θ, Cert E δ M' o L (U θ) (onM θ E (U' θ) m') S' rI' rα' rI'' rα'' start' (fun _ => out') fun _ => next')
    (tag : ∀ θ, Tagged (U θ) o) (ho : out' ≤ next) :
    Upper E δ β (Library.Programs.below M M') (X.comp L) (fun θ => onM θ E (U' θ) (two m m')) (fun θ => twice (S θ) S') rI'' rα'' (f + 21)
         (start + start' + 12) (out + 12) next' where
  first θ i w hw := Sim.at (join_onM θ (U θ) (U' θ) m m') <| first_comp (P' := fun y u k => rI' y.1 u.fst ∧ S' k y.2 u.snd)
    (P := fun y u k => seeds x y.1 u.fst ∧ ∀ τ, twice (S ⟨τ, y.1⟩) S' k y.2 u.snd)
    (((C' θ).first i w hw).mono fun _ _ _ ⟨a, k, b, c⟩ => ⟨k, ⟨a, b⟩, c⟩) fun y u k h =>
      ⟨_, S', (C' θ).hosts (fits_marker (tag θ)), h.2, (C.first θ y.1 _ h.1).mono fun _ _ _ ⟨k₁, a, b⟩ =>
        ⟨k₁, b, fun k' _ _ c => ⟨a.1, fun τ => ⟨k₁, k', rfl, a.2 τ, c⟩⟩⟩⟩
  rest θ := comp_rest (C.rest θ) (C' θ) (tag θ) ho
theorem merged_rest {θ : Ghost x} {m : Merges x X.V} {U : Port Q' R'} {S}
    (C : Cert E δ M Sum.isLeft X (movePort θ (moves β f) _) (onM θ E U m) S never (sized β) never rα' 0 (fun _ => out) fun _ => next) :
    Cert E δ M Sum.isLeft (merged x X (m := m)) (movePort θ (moves β f) _) (onM θ E U idM) S never (sized β) never rα' 0 (fun _ => out)
      fun _ => next :=
  ⟨fun _ _ h => h.elim, fun z v s t k a b c => (split_host (L := X) z s).symm ▸ (C.ans z v s t k a b c).merge,
    fun z v s t k a b c => (split_host (L := X) z s).symm ▸ (C.host z v s t k a b c).merge,
    fun z v s t k a b => (split_last (L := X) z s).symm ▸ (C.last z v s t k a b).merge⟩
theorem Upper.merged {m : Merges x X.V} {U : Ghost x → Port Q' R'} (C : Upper E δ β M X (fun θ => onM θ E (U θ) m) S rI' rα' f start out next) :
    Upper E δ β M (Counted.merged x X (m := m)) (fun θ => onM θ E (U θ) idM) S rI' rα' f start out next where
  first θ i w hw := (split_first (L := X) i).symm ▸ (C.first θ i w hw).merge
  rest θ := merged_rest (C.rest θ)

def Small (M : Reduction) (s : ℕ) : Prop := M.size ≤ 3 * s ∧ M.ans.size + M.host.size ≤ s
theorem Small.below {s s' : ℕ} (h : Small M s) (h' : M'.size ≤ s') : Small (Library.Programs.below M M') (s + s' + 40) := by
  simp only [Small, Library.Programs.below, Reduction.comp, handler, Reduction.size, Code.size, Nat.size_zero, Nat.size_one] at *; omega
theorem size_limited {N s : ℕ} {c : Code} (hN : N < 2 ^ 290) (h : M.size ≤ s) (hc : c.size ≤ 40) : (M.limited N c).size ≤ s + 400 := by
  have := Nat.size_le.2 hN; rw [Reduction.size_limited]; omega
theorem size_ways {s s' : ℕ} {c : Code} (h : M.size ≤ s) (hc : c.size ≤ s') : (pieces M .id c).size ≤ s + 4 * s' + 96 := by
  rw [size_pieces]; simp only [Code.size]; omega

theorem boxed_cert {L : Layer I R α I' R' α'} {θ : Ghost x} {U U₁ : Port Q R} {U' U'' : Port Q' R'} {W : Port L.Z L.V} {o N S rI rα}
    {route : (z : L.Z) → Own x (L.V z)} {d : (z : Q) → R z} {c k : Code} {n : ℕ}
    (C : CertTo E δ M o N L U (asking U' W) S rI rα rI' rα' start (fun _ => out) fun _ => next) (hN : N < 2 ^ 290)
    (h : Resends E U' U'' .id) (h' : Routes E W route (pieceAt θ) (pieceOf x.L) k) (a : Above (n + 330 + 8) U U₁) (hd : Declines E U₁ o d c n) :
    Cert E δ ((pieces M .id k).limited N c) o (limited (split L (Piece.law x.L) route) o N d) U₁ (onM θ E U'' idM) (counting N S) rI rα rI' rα'
      (start + 8 + 300) (fun _ => out + 8 + 6) fun _ => next :=
  (CertTo.split (ν := Piece.law x.L) C h h').capped hN a.more hd

theorem up_start {s₁ s₂ r : ℕ} {p₁ e₁ p₂ e₂ : Price} (A : SendCert x s₁ p₁ e₁) (B : UpperCert x s₂ p₂ e₂) (hr : r < x.W.qG) (hN : x.N < 2 ^ 256) :
    ∃ M, Small M (s₁ + s₂ + 840) ∧ ∀ E δ φ ψ u, Lends E x φ → Lends E x ψ → ψ.β = φ.β → p₂.at φ + 354 ≤ ψ.req → ∃ S,
      Upper E δ φ.β M (upChain x r) (fun θ => onM θ E (opPort θ φ) (two noM noM)) S any (maybe (strings φ)) (p₁.at ψ + 352)
           (e₂.at φ + 628) (e₁.at ψ + e₂.at φ + 24 + u) u := by
  obtain ⟨M₁, z₁, A⟩ := A
  obtain ⟨M₂, z₂, B⟩ := B r hr
  have n₁ : x.N < 2 ^ 290 := by omega
  have n₂ : 2 * x.N < 2 ^ 290 := by omega
  refine ⟨Library.Programs.below (M₁.limited x.N (.num 0)) (M₂.limited (2 * x.N) (atTag 4 (.pair (.num 0) (.num 1)))), ?_, fun E δ φ ψ u l l' hβ hq => ?_⟩
  · have a := size_limited (c := .num 0) n₁ z₁ (by decide)
    exact (Small.below (s := s₁ + 400) ⟨by omega, by simp only [Reduction.size] at a; omega⟩ (size_limited n₂ z₂ (by decide))).imp
      (·.trans (by omega)) (·.trans (by omega))
  obtain ⟨S₂, B, F⟩ := @B E φ l δ nofun _ u n₂
  obtain ⟨S₁, A⟩ := @A E ψ l' δ nofun _ (e₂.at φ + u + 6) n₁
  have e : forgery (x := x) ψ = forgery φ := by unfold forgery; rw [hβ]
  have A' (θ r) := ((A θ r).capped (U' := movePort θ (moves φ.β (p₁.at ψ + 331)) _) (d := noMove x (noOra x)) n₁
    (above_move hβ.symm le_rfl) (declines_zero (no_move _))).at (atop_eq θ _)
  have B' (θ) := ((B θ).capped (U' := callPort θ ψ) (d := noCall x) n₂ (above_call hβ hq) call_declines).at (atop_eq θ _)
  rw [e, hβ] at A'
  refine ⟨fun θ => twice (counting x.N S₁) (counting (2 * x.N) (S₂ θ)), fun θ i w _ => ?_, fun θ =>
    (comp_rest (A' θ never).later (B' θ) port_tagged le_rfl).more (fun _ => le_rfl) le_rfl fun _ => by omega⟩
  refine (Sim.at (join_onM θ (callPort θ ψ) (opPort θ φ) noM noM) (first_comp (s := 316) (s' := e₂.at φ + 300) (L := sendL x) (L' := upperL x r) (i := ())
    (P' := fun y u k => y.2.1 = 0 ∧ u.snd.fst = num (2 * x.N) ∧ seeds x y.1 u.fst ∧ ∀ τ, S₂ ⟨τ, y.1⟩ 0 k y.2.2 u.snd.snd)
    (P := fun y u k => seeds x y.1 u.fst ∧ ∀ τ, twice (counting x.N S₁) (counting (2 * x.N) (S₂ ⟨τ, y.1⟩)) k y.2 u.snd)
    (Sim.at (atop_eq θ _) (first_limited (P := fun y a b k => seeds x y.1 a ∧ ∀ τ, S₂ ⟨τ, y.1⟩ 0 k y.2 b) n₂
      ((F θ w).mono fun _ _ _ ⟨a, b, c⟩ => ⟨0, ⟨a, b⟩, c⟩))) fun y u k h =>
    ⟨(onM θ E (callPort θ ψ) noM).only fun _ => False, fun k' s t => k' = k ∧ s = y.2 ∧ t = u.snd, Hosts.none, ⟨rfl, rfl, rfl⟩, ?_⟩)).mono fun _ _ _ ⟨k, a, b⟩ =>
      ⟨k, a, b.trans (le_of_eq (by ring))⟩
  have := ((A' θ fun v w => v = y.1 ∧ seeds x v w).first y.1 _ ⟨rfl, h.2.2.1⟩).only (P := fun _ => False) trivial
  refine this.mono ?_
  rintro b z g ⟨⟨a, a'⟩, k₁, c, d⟩
  refine ⟨k₁, d, ?_⟩
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  exact ⟨a', fun τ => ⟨k₁, _, rfl, c, h.1 ▸ Nat.zero_le _, h.1 ▸ h.2.1, h.1 ▸ a ▸ h.2.2.2 τ⟩⟩
end Rime.Counted
