import Rime.Counted.Proof.Signing.Sign
import Rime.Counted.Proof.Signing.Win
open Cost
noncomputable section
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace Rime.Counted
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
namespace Signing

abbrev holding {x : Caps} : _root_.Cost.Rep ((Dig × Key) × Option (Masked.Session x.ρ x.W)) := both (both (sized 514) (sized 258)) (maybe content)
theorem opened_made (x : Caps) : Made 74200 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) (z : Base x) (y : Shown x) u w,
    base z u → shown (φ.β + 2 ^ 10 + 14) y w → _root_.Cost.Ex E δ (askPort θ φ) (pair u w) (z.2.2.2.other.elim (pure (none, z.2.2.2, []))
      fun k => k.2.elim (revealing z y k.1) fun _ => pure (none, z.2.2.2, [])) (result 386 (φ.β + 1600)) c (revealSteps x.ρ.K φ + 100) :=
  ⟨_, fun E φ L δ θ z y u w p q => by
    have : Has _ z u := ⟨p⟩
    exact Ex.mono (orNot (r := holding) Ev.want leaf fun k => orNot (r := content) Ev.want
      (Ex.after (c' := .pair .fst (.comp .fst .snd)) (k := 5) ((revealing_made x).spec E φ δ θ z y k.a.1 u w k.w.fst p q k.ok.1) rfl)
      fun _ => leaf) (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem revealed_made (x : Caps) : Made 74600 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) (z : Base x) u S d s y y' t, base z t →
    (code (u, S, d, s, y, y')).size ≤ φ.β + 2 ^ 10 → _root_.Cost.Ex E δ (askPort θ φ) (pair t (code (u, S, d, s, y, y')))
      (Masked.step z.1 z.2.1 z.2.2.1 (.reveal u S d s y y') z.2.2.2) (result (α := Seed) 386 (φ.β + 1600)) c
      (revealSteps x.ρ.K φ + 14 * φ.β + 24000) :=
  ⟨_, fun E φ L δ θ z u S d s y y' t p e => by
    simp only [size_two] at e
    have b : wd (φ.β + 2 ^ 10) ≤ 259 := wd_eq _ ▸ Nat.succ_le_succ (Nat.size_le.2 (by have := L.long.2; omega))
    generalize hw : code (u, S, d, s, y, y') = w
    have q : both (sized 514) (both (sized 6) (both (sized 2576) (both wraps (both (sized (φ.β + 2 ^ 10)) exact)))) (u, S, d, s, y, y') w :=
      hw ▸ ⟨⟨rfl, b_size u⟩, ⟨rfl, Small.out (α := Sets _ _) S⟩, ⟨rfl, digs_size d⟩, ⟨rfl, Small.out s⟩, ⟨rfl, show (code y).size ≤ _ by omega⟩, rfl⟩
    have h1 := evAfter (v := pair t w) (c' := .pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))))
      (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))))) (k := 23)
      (format_made.spec E (φ.β + 2 ^ 10) y y' _ _ q.2.2.2.2.1.1 q.2.2.2.2.2 (by omega)) rfl
    have h2 : Ev E (pair t w) (z, u, S, d, s, y.length < 256, format y y') (both base (shown (φ.β + 2 ^ 10 + 14))) _ _ :=
      have : Has _ z t := ⟨p⟩
      have : Ev E (pair t w) u (sized 514) (.comp .fst .snd) 3 := ⟨_, _, rfl, q.1, le_rfl⟩
      have : Ev E (pair t w) S (sized 6) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, q.2.1, le_rfl⟩
      have : Ev E (pair t w) d (sized 2576) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 := ⟨_, _, rfl, q.2.2.1, le_rfl⟩
      have : Ev E (pair t w) s wraps (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) 9 := ⟨_, _, rfl, q.2.2.2.1, le_rfl⟩
      have : Ev E (pair t w) y (sized (φ.β + 2 ^ 10)) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) 11 :=
        ⟨_, _, rfl, q.2.2.2.2.1, le_rfl⟩
      Ev.want
    rw [reveal_eq]
    exact (Ex.from h2 fun a g => Ex.after (c' := .pair .fst .snd) (k := 3)
      ((opened_made x).spec E φ δ θ z (u, S, d, s, y.length < 256, format y y') a.fst a.snd g.1 g.2) rfl).mono (fun _ _ => id)
      (by rw [show wd 256 = 10 by rw [wd_eq]; decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
theorem signed_made (x : Caps) : Made 107300 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) (z : Base x) u d t, base z t →
    _root_.Cost.Ex E δ (askPort θ φ) (pair t (code (u, d))) (Masked.step z.1 z.2.1 z.2.2.1 (.sign u d) z.2.2.2)
                  (result (α := Fin x.ρ.K → Option (Vec 5 Fq)) 7809221 1640000) c (signSteps x.ρ φ + 500) :=
  ⟨_, fun E φ L δ θ z u d t p => by
    have h1 : Ev E (pair t (code (u, d))) d (table (sized 386)) _ _ :=
      (⟨_, _, rfl, ⟨_, code_listed d, fun i => ⟨rfl, b_size (d i)⟩⟩, le_rfl⟩ : Ev E (pair t (code (u, d))) d (listed (sized 386))
        (.comp .snd .snd) 3).load fun z => ev_id z.ok
    have h2 : Ev E (pair t (code (u, d))) u (sized 514) (.comp .fst .snd) 3 := ⟨_, _, rfl, ⟨rfl, b_size u⟩, le_rfl⟩
    rw [sign_eq]
    have h3 := Ex.from (δ := δ) (J := askPort θ φ) (r' := result (α := Fin x.ρ.K → Option (Vec 5 Fq)) 7809221 1640000)
      (p := z.2.2.2.other.elim (pure (none, z.2.2.2, [])) fun k => k.2.elim (pure (none, z.2.2.2, [])) (signing z (u, d) k.1))
      ((ev_fst (v := pair t _) (r := base) (x := z) p).two (h2.two h1)) fun _ ⟨a, b, e, g, _, _, e', g', g''⟩ => by
      have : Has base z a := ⟨g⟩
      have q : both (sized 514) (table (sized 386)) (u, d) b := e' ▸ ⟨g', g''⟩
      rw [e]
      exact orNot (r := holding) Ev.want leaf fun k => orNot (r := content) Ev.want leaf fun o =>
        Ex.after (c' := .pair (.pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst))) .snd) (k := 11)
          ((signing_made x).spec E φ δ θ z (u, d) _ _ _ _ _ _ g q k.ok.1 o.ok) rfl
    exact h3.mono (fun _ _ => id) (by simp only [show Nat.size 5 = 3 by decide]; omega), Sized.out.trans (by decide +kernel)⟩
end Signing

open Rime.Counted.Signing
def stepPrice (ρ : Row) : Price :=
  { a := 626100000 + shareSteps + (nonceSteps + Steering.steerSteps + acceptSteps 49 + replySteps 49 + (maskSteps + 1000) * mates ρ + 11170000) * ρ.K
    β := 18, call := 19 * ρ.K + 1, big := ρ.t + 2, bit := 58917 * ρ.K + 7400, long := 1
    op := (480 + 99 * mates ρ) * ρ.K + 1, req := (2 + mates ρ) * ρ.K + 1 }
theorem Signing.price_le {ρ : Row} (h : ρ ∈ Rime.rows) (φ : Fees) : 3000 + φ.call + 395 * φ.bit ≤ (stepPrice ρ).at φ ∧
    commitSteps ρ.K φ + 100 ≤ (stepPrice ρ).at φ ∧ revealSteps ρ.K φ + 14 * φ.β + 24100 ≤ (stepPrice ρ).at φ ∧
    signSteps ρ φ + 700 ≤ (stepPrice ρ).at φ := by
  have t : ρ.t ≤ 5 := (row_facts _ h).2.2.1.trans (row_facts _ h).1
  have K : 1 ≤ ρ.K := (by decide : ∀ ρ ∈ Rime.rows, 1 ≤ ρ.K) _ h
  have a := Nat.mul_le_mul_right φ.bit K; have b := Nat.mul_le_mul_right φ.call K; have c := Nat.mul_le_mul_right φ.bit t
  simp only [stepPrice, Price.at, commitSteps, revealSteps, signSteps, valueSteps, sharedSteps, maskedSteps]
  generalize mates ρ = n
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf at a b c ⊢ <;> omega
abbrev stepIn {x : Caps} (β : ℕ) : _root_.Cost.Rep (Group x.G × Rime.Share x.G × Room × Masked.Req x.ρ x.W × Masked.Link x.ρ x.W) :=
  both group (both share (both roomAt (both (sized (β + 2 ^ 10)) linked)))
theorem Signing.result_le {x : Caps} {y : Masked.Req x.ρ x.W} {a b β : ℕ} (h : a + 3 ≤ 2 ^ 23 - 2 ^ 17) (h' : b ≤ β + 2 ^ 21) (o w) :
    result a b o w → stepped β y o w := fun p => ⟨sized_le h (maybe_sized p.1), p.2.1, fine.mono p.2.2 h'⟩
abbrev Signing.apart : Code := .pair (.pair .fst (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .snd))
  (.comp .snd (.comp .snd (.comp .snd .snd)))))) (.comp .snd (.comp .fst (.comp .snd (.comp .snd .snd))))
theorem step_made (x : Caps) : Made 280000 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) z w, stepIn (x := x) φ.β z w →
    _root_.Cost.Ex E δ (askPort θ φ) w (Masked.step z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (stepped φ.β z.2.2.2.1) c ((stepPrice x.ρ).at φ) :=
  ⟨pick (.comp .fst (.comp .fst (.comp .snd (.comp .snd .snd)))) [.comp (.comp offered_made.code .fst) apart,
    .comp (committed_made x).code apart, .comp (revealed_made x).code apart, .comp (signed_made x).code apart] 0,
    fun E φ L δ θ z w p => by
    obtain ⟨g, a, r, y, l⟩ := z
    have p₄ : w.snd.snd.snd.fst = code y := p.2.2.2.1.1
    have p₅ : w.snd.snd.snd.fst.size ≤ φ.β + 2 ^ 10 := p.2.2.2.1.2
    have b : base (g, a, r, l) (pair w.fst (pair w.snd.fst (pair w.snd.snd.fst w.snd.snd.snd.snd))) := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.2⟩
    have tag (k u) (e : code y = pair (num k) u) : run E (.comp .fst (.comp .fst (.comp .snd (.comp .snd .snd)))) w = pure (num k, 9) ∧
        run E apart w = pure (pair (pair w.fst (pair w.snd.fst (pair w.snd.snd.fst w.snd.snd.snd.snd))) u, 29) :=
      ⟨show Prog.ret (w.snd.snd.snd.fst.fst, 9) = _ by rw [p₄, e]; rfl,
        show Prog.ret (pair _ w.snd.snd.snd.fst.snd, 29) = _ by rw [p₄, e]; rfl⟩
    obtain ⟨l₁, l₂, l₃, l₄⟩ := price_le L.row φ
    have two : Nat.size 2 = 2 ∧ Nat.size 3 = 2 := by decide
    cases y with
    | offer =>
      have t := tag 0 (num 0) rfl
      exact (Ex.pick t.1 rfl (((offered_made.spec x E φ δ θ _ _ b).after (c' := .fst) (k := 1) rfl).after t.2)).mono
        (result_le (y := .offer) (by omega) (by omega)) (by rw [Nat.size_zero]; omega)
    | commit u s =>
      have t := tag 1 (code (u, s)) rfl
      exact (Ex.pick t.1 rfl (((committed_made x).spec E φ δ θ _ (u, s) _ (code (u, s)) b ⟨⟨rfl, b_size u⟩, rfl, b_size s⟩).after t.2)).mono
        (result_le (y := .commit u s) (by omega) (by omega)) (by rw [Nat.size_one]; omega)
    | reveal u S d s y y' =>
      have t := tag 2 (code (u, S, d, s, y, y')) rfl
      rw [p₄] at p₅
      exact (Ex.pick t.1 rfl (((revealed_made x).spec E φ δ θ _ u S d s y y' _ b (le_pair p₅).2).after t.2)).mono
        (result_le (y := .reveal u S d s y y') (by omega) (by omega)) (by rw [two.1]; omega)
    | sign u d =>
      have t := tag 3 (code (u, d)) rfl
      exact (Ex.pick t.1 rfl (((signed_made x).spec E φ δ θ _ u d _ b).after t.2)).mono
        (result_le (y := .sign u d) (by omega) (by omega)) (by rw [two.2]; omega),
    Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
