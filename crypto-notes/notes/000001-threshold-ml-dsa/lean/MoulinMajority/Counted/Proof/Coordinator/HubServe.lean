import MoulinMajority.Counted.Proof.Coordinator.HubRep
import MoulinMajority.Counted.Proof.Programs.GameServCase
open Common Cost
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
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Counted.Programs.Safe (exLe exPure exMap exAs)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c : Code} {a m β π : ℕ}

def hashW (y : Bytes) : Acts G Common.Out := call (ByteMove.ora (.h y))
theorem low_via {α : Type} (p : P α) : oraLow (G := G) (p.via hash) = p.via hashW := by rw [oraLow, Cost.via_via]; rfl
theorem serve_spend' (l : Link G) (key : KeyInfo) (A y) : serveLow l (.spend key A y) = Common.digest hashW (key.pk A) y := by
  rw [← Box.via_digest, ← low_via, Box.via_digest]
  simp only [serveLow, State.serve, oraLow, via_map, Functor.map_map]; exact id_map _
theorem serve_picks' (l : Link G) (r A y wt) : serveLow l (.offsets r A y wt) = (fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) <$>
    each 32 fun τ => (wt τ).elim (pure none) (pickOffset r hashW A y) := by
  simp only [serveLow, State.serve, oraLow, via_map, Functor.map_map, via_each]
  congr 2; funext τ
  cases wt τ
  · rfl
  · exact (congrArg oraLow (Box.via_steer ..).symm).trans ((low_via _).trans (Box.via_steer ..))
theorem exOra {z : Ora} (h : Ev E v z (sized a) c m) (e : a + 2 ≤ big β) (e' : ∀ x y, z ≠ .tie x y) :
    Cost.Ex E δ (wiredPort (G := G) β φ) v (call (ByteMove.ora z)) (oraReply z) (.comp .ask (.pair (.num 0) (.pair (.num 0) c))) (m + a + φ.ora + 9) :=
  exLe (Safe.asked (J := wiredPort β φ) (x := .ora z) (s := a + 4) (f := φ.ora) ((evTag 0).two ((evTag 0).two h)) (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl, p⟩
    replace p : (code z).size ≤ a := p
    refine ⟨⟨_, rfl, ⟨rfl, ?_⟩, by simp [Val.fst, ByteMove.isOra]⟩, by simp only [Val.size, Nat.size_zero]; omega, le_rfl⟩
    have : (code (ByteMove.ora z : ByteMove G)).size ≤ big β := by change Nat.size 0 + 1 + (code z).size + 1 ≤ _; rw [Nat.size_zero]; omega
    cases z; exacts [this, this, absurd rfl (e' _ _)])) (by simp only [Nat.size_zero]; omega)
theorem via_hashW (B : ℕ) (e : B + 5 ≤ big β) : Via E δ (wiredPort (G := G) β φ) v hashW (Box.hashPort B (B + φ.ora + 24)) .id
    (.comp .ask (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) .snd)))) 1 :=
  Box.via_hash (r := any) (x := ()) (n := B + φ.ora + 17) (ev_id trivial) (by omega) fun t _ y g =>
    (exOra (a := B + 3) (m := 3) ((ev_snd (r := sized B) ⟨rfl, g⟩).tag 0 fun _ p => ⟨by rw [p.1]; rfl, size_tag zero_le_one p.2⟩) e (fun _ _ => by simp)).mono
      (fun o _ p => ⟨p.1, p.1 ▸ Small.out (α := Common.Out) o⟩) (by omega)
theorem steerW_made : Made (2 ^ 18) fun g => ∀ (G : Setup) E β δ φ (x : Row × Mat × Bytes) (wt : ℕ → Option Digits) (τ : Fin 32) u w, 2 ^ 20 ≤ β →
    Cost.both row (Cost.both mat (sized 520)) x u.fst → table (maybe (table (sized 15))) wt u.snd → sized 7 τ w →
    Cost.Ex E δ (wiredPort (G := G) β φ) (pair u w) ((wt τ).elim (pure none) (pickOffset x.1 hashW x.2.1 x.2.2)) (maybe Programs.pick) g
           (2 ^ 42 + 2 ^ 20 + 32 * φ.ora) :=
  ⟨_, fun G E β δ φ x wt τ u w hβ hx hw hτ => by
    have f₁ : Ev E (pair u w) wt _ (.comp .snd .fst) 3 := ⟨_, _, rfl, hw, le_rfl⟩
    have H (z : Cost.Held (table (sized 15) : Cost.Rep Digits)) : Cost.Ex E δ (wiredPort (G := G) β φ) (pair (pair u w) z.w)
        (pickOffset x.1 hashW x.2.1 x.2.2 z.a) (maybe Programs.pick) _ _ :=
      have f₂ : Ev E (pair (pair u w) z.w) x _ (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, hx, le_rfl⟩
      have f₃ : Ev E (pair (pair u w) z.w) x.2 _ _ _ := inferInstance
      Box.exSteer (H := via_hashW (2 ^ 14) (by unfold big; omega)) (l := ⟨le_rfl⟩) (s := ⟨fun _ _ => id⟩)
        (h := ev_pair (ev x.1) (ev_pair (ev x.2.1) (ev_pair (ev x.2.2) ((ev_snd z.ok).as (r' := pad 14) fun _ p i =>
          sized_le (by rw [wd_eq]; decide) (p i)))))
    exact (Ex.caseOption (fun o : Option Digits => o.elim (pure none) (pickOffset x.1 hashW x.2.1 x.2.2))
      (table.get f₁ (x := τ.val) (ev_snd hτ)) (Ex.pure (h := evNone)) H).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem atPlace {X : Type} {x : X} {r : Cost.Rep X} (i : ℕ) (h : r x (place i w)) : Ev E w x r (placeCode i) (2 * i + 1) := ⟨_, _, run_place i w, h, le_rfl⟩
def Answers (P : Ask → Prop) (c : Code) : Prop := ∀ (G : Setup) E β δ φ (l : Link G) z w, 2 ^ 20 ≤ β → asked β 0 z w → P z →
  Cost.Ex E δ (wiredPort β φ) w (serveLow l z) (answered z) c (2 ^ 48 - 2 ^ 8 + 2 ^ 7 * β + 2 ^ 10 * φ.ora)
theorem matrixW_made : Made (2 ^ 12) (Answers (· matches .matrix _)) :=
  ⟨_, fun G E β δ φ l z w e h t => by
    obtain ⟨rho, rfl⟩ : ∃ y, z = .matrix y := by cases z <;> simp at t ⊢
    have f₁ : Ev E w (Ora.a rho) (sized 261) (.pair (.num 1) .snd) 4 := ⟨_, _, rfl, by
      rw [show w = _ from h]; exact ⟨rfl, size_tag le_rfl (Small.out rho)⟩, le_rfl⟩
    exact exLe (((exOra f₁ (by unfold big; omega) fun _ _ => by simp).recode fun z => (Programs.loadMat_made.spec E z.a z.w z.ok).tag 0
      (r' := answered (.matrix rho)) fun _ p => ⟨.mat z.a, rfl, rfl, p⟩)) (by simp only [Nat.size_zero]; omega), Sized.out.trans (by decide +kernel)⟩
theorem spendW_made : Made (2 ^ 15) (Answers (· matches .spend ..)) :=
  ⟨_, fun G E β δ φ l z w e h t => by
    obtain ⟨key, A, y, rfl⟩ : ∃ key A y, z = .spend key A y := by cases z <;> simp at t ⊢
    obtain ⟨a, b, d, rfl, h₁, h₂, h₃⟩ := h
    have f₁ := use2 (E := E) (v := tuple [num 2, a, b, d]) (atPlace 1 h₁) (atPlace 2 (r := mat) (matrix_mat h₂)) (pk_made.spec E key A)
    have f₂ := Box.exDigest (δ := δ) (H := via_hashW (G := G) (β := β) (φ := φ) (β + 2 ^ 14) (by unfold big; omega)) (h := f₁)
      (h' := atPlace 3 h₃) (l := ⟨le_rfl⟩)
    have f₃ := f₂.recode (r₁ := answered (.spend key A y)) fun z => (ev_id z.ok).tag 2 fun _ p => ⟨.mu z.a, rfl, rfl, sized_le (by omega) p⟩
    rw [serve_spend']
    exact exLe f₃ (by simp only [sizes]; omega), Sized.out.trans (by decide +kernel)⟩
theorem picksW_made : Made (2 ^ 19) (Answers (· matches .offsets ..)) :=
  ⟨_, fun G E β δ φ l z w e h t => by
    obtain ⟨ρ, A, y, wt, rfl⟩ : ∃ ρ A y wt, z = .offsets ρ A y wt := by cases z <;> simp at t ⊢
    obtain ⟨a, b, d, g, rfl, h₁, h₂, h₃, h₄⟩ := h
    have f₁ := ev_pair (E := E) (v := tuple [num 3, a, b, d, g]) (ev_pair (atPlace 1 h₁) (ev_pair (atPlace 2 (r := mat) (matrix_mat h₂)) (atPlace 3 h₃))) (atPlace 4 h₄)
    have f₂ := Ex.from (δ := δ) (J := wiredPort (G := G) β φ) f₁ fun u p =>
      Ex.each (f := fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset ρ hashW A y)) (s := fun _ => maybe Programs.pick) (N := 32) (hk := ⟨evFixedUpto⟩)
        (h := fun i => steerW_made.spec G E β δ φ (ρ, A, y) wt i.a u i.w e p.1 p.2 (sized_le (by rw [wd_eq]; decide) i.ok))
    have f₃ := exMap (g := fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none) (r' := answered (.offsets ρ A y wt)) f₂ fun z => Ev.tag 3 (ev_table (f := fun τ : ℕ => if h : τ < 32 then z.a ⟨τ, h⟩ else none)
      (n := 32) (N := 32) (d := .num 32) (j := 7) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ (fun i e =>
        (table.get (x := (⟨i.a, e⟩ : Fin 32)) (b := 7) (ev_snd z.ok).inRound
          (ev_snd ⟨i.ok.1, i.ok.1 ▸ size_le_of_lt (d := 6) (by omega)⟩)).as fun _ p => by rw [dif_pos e]; exact p)
        fun i e => by rw [dif_neg (not_lt.2 e)]; rfl) fun _ p => ⟨.picks _, rfl, rfl, p, fun τ e => dif_neg (not_lt.2 e)⟩
    rw [serve_picks']
    exact exLe f₃ (by simp only [wd_eq, sizes]; omega), Sized.out.trans (by decide +kernel)⟩
theorem serveW_made : Made (2 ^ 20) fun c => ∀ (G : Setup) E β δ φ (l : Link G) z w, 2 ^ 20 ≤ β → asked β 0 z w → Light z →
    Cost.Ex E δ (wiredPort β φ) w (serveLow l z) (answered z) c (2 ^ 48 + 2 ^ 7 * β + 2 ^ 10 * φ.ora) := by
  refine ⟨Cost.pick .fst [matrixW_made.code, .num 0, spendW_made.code, picksW_made.code] 0, fun G E β δ φ l z w e h h' => ?_,
    Sized.out.trans (by decide +kernel)⟩
  have tag (j : ℕ) (e : w.fst = num j) : run E .fst w = pure (num j, 1) := e ▸ rfl
  cases z <;> try cases h'
  · have t : w.fst = num 0 := by rw [show w = _ from h]; rfl
    exact exLe (Ex.pick (tag 0 t) rfl (matrixW_made.spec G E β δ φ l _ w e h rfl)) (by simp only [sizes]; omega)
  · have t : w.fst = num 2 := by obtain ⟨_, _, _, rfl, -⟩ := h; rfl
    exact exLe (Ex.pick (tag 2 t) rfl (spendW_made.spec G E β δ φ l _ w e h rfl)) (by simp only [sizes]; omega)
  · have t : w.fst = num 3 := by obtain ⟨_, _, _, _, rfl, -⟩ := h; rfl
    exact exLe (Ex.pick (tag 3 t) rfl (picksW_made.spec G E β δ φ l _ w e h rfl)) (by simp only [sizes]; omega)
end MoulinMajority.Counted.Cheaters.Coordinator
