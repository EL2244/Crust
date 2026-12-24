import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Counted.Proof.Coordinator.JudgeSolve
import MoulinMajority.Counted.Proof.Programs.AlgThrough
import MoulinMajority.Counted.Proof.Programs.SeatSet
import MoulinMajority.Proof.Packed.Base
import MoulinMajority.Proof.RunCopyJudgeEq
open Common Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Judge
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ f : ℕ}

theorem subP_made : Made 400 fun c => ∀ E (z : Cost.Held (Cost.both fp fp)), Ev E z.w (z.a.1 - z.a.2) fp c (2 ^ 13) :=
  ⟨_, fun _ _ => (ev_fp inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem arithP : Arith Fp addP_made.code mulP_made.code subP_made.code invP_made.code :=
  { out := Inj.out, zero := rfl, one := rfl, evAdd := fun E z => (addP_made.spec E z).le (by decide), evMul := mulP_made.spec,
    evSub := subP_made.spec, evInv := invP_made.spec }
theorem el_fq {x : Fq} (h : Ev E v x (sized a) c m) : Ev E v x el c m := h.tight ((size_fq x).trans (by decide))
theorem addQ' : Made 400 fun c => ∀ E (z : Cost.Held (Cost.both el el : Cost.Rep (Fq × Fq))), Ev E z.w (z.a.1 + z.a.2) el c (2 ^ 13) :=
  ⟨_, fun _ _ => (el_fq inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mulQ' : Made 400 fun c => ∀ E (z : Cost.Held (Cost.both el el : Cost.Rep (Fq × Fq))), Ev E z.w (z.a.1 * z.a.2) el c (2 ^ 13) :=
  ⟨_, fun _ _ => (el_fq inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem subQ' : Made 400 fun c => ∀ E (z : Cost.Held (Cost.both el el : Cost.Rep (Fq × Fq))), Ev E z.w (z.a.1 - z.a.2) el c (2 ^ 13) :=
  ⟨_, fun _ _ => (el_fq inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem arithQ : Arith Fq addQ'.code mulQ'.code subQ'.code invQ_made.code :=
  { out := Inj.out, zero := rfl, one := rfl, evAdd := addQ'.spec, evMul := mulQ'.spec, evSub := subQ'.spec,
    evInv := fun E z => (el_fq (invQ_made.spec E ⟨z.a, z.w, Sub.out _ _ z.ok⟩)).le (by decide) }
theorem Made.wider {s t : ℕ} {P : Code → Prop} (h : Made s P) (e : s ≤ t) : Sized h.code t := ⟨(Sized.out (c := h.code)).trans e⟩
theorem candP : Made 34000 fun g => ∀ E (z : Cost.Held (Cost.both low dots : Cost.Rep (ℕ × List (Fp × Fp)))), z.a.1 < 64 → z.a.1 < z.a.2.length →
    Ev E z.w (candidateC (ZMod.inv Moulin.P) z.a.2 z.a.1) (maybe arr) g (2 ^ 38 + 2 ^ 37) :=
  @candidate_made Fp _ _ _ _ _ _ arithP (Made.wider _ (by decide)) (Made.wider _ (by decide)) inferInstance inferInstance _
theorem candQ : Made 34000 fun g => ∀ E (z : Cost.Held (Cost.both low dots : Cost.Rep (ℕ × List (Fq × Fq)))), z.a.1 < 64 → z.a.1 < z.a.2.length →
    Ev E z.w (candidateC (ZMod.inv q) z.a.2 z.a.1) (maybe arr) g (2 ^ 38 + 2 ^ 37) :=
  @candidate_made Fq _ _ _ _ _ _ arithQ inferInstance inferInstance inferInstance inferInstance _

def placed : Cost.Rep (Party G) := fun j => node (j, G.point j)
def column : Cost.Rep (Party G → Twin) := fun y w => ∃ (x : Party G → Vals) (k : ℕ), y = (x · k) ∧ table vals x w.fst ∧ upto long k w.snd
section
variable {i : Party G} {y : Party G → Twin}
instance (priority := 1100) [h : Var v i placed c m] : Ev E v (G.point i) (sized 32) (.comp .snd c) (m + 1 + 1) :=
  (h.out E).comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
instance (priority := 450) [Fair G] [h : Var v i placed c m] : Ev E v i seat (.comp .fst c) (m + 1 + 1) :=
  (h.out E).comp fun _ u => ⟨_, _, rfl, ⟨u.1.1, u.1.1 ▸ seat_size i⟩, le_rfl⟩
instance (priority := 410) [h : Ev E v y column c m] [h' : Ev E v i (sized b) c' m'] : Ev E v (y i) twin
    (.comp (ap .get (ap .get (.comp .fst .fst) .snd) (.comp .snd .fst)) (.pair c c')) (m + m' + 1 + (2 * b + 60) + 1) :=
  (h.two h').comp fun _ ⟨u, t, e, ⟨x, k, e', p, p'⟩, q⟩ => by
    subst e; subst e'
    have h1 : Ev E (pair u t) x (table vals) (.comp .fst .fst) 3 := ⟨_, _, rfl, p, le_rfl⟩
    have h2 : Ev E (pair u t) (x i) vals (ap .get (.comp .fst .fst) .snd) _ :=
      h1.op .get (ev_snd q) fun _ _ g g' => ⟨g'.1 ▸ g i, Nat.mul_le_mul_left 2 g'.2⟩
    have h3 : Ev E (pair u t) k (sized 24) (.comp .snd .fst) 3 := ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized p'), le_rfl⟩
    exact (h2.op .get h3 fun _ _ g g' => ⟨g'.1 ▸ g.1.1 k, Nat.mul_le_mul_left 2 g'.2⟩).le (by omega)
end
abbrev spots : Cost.Rep (List (Party G)) := many placed 128
abbrev coefs (f : ℕ) : Cost.Rep (ℕ → Twin) := lower (f + 1) twin

theorem off_made : Made 3000 fun g => ∀ (G : Setup) [Fair G] E ρ
    (z : Cost.Held (Cost.both (Cost.both column (coefs (G.f ρ))) spots : Cost.Rep (((Party G → Twin) × (ℕ → Twin)) × List (Party G)))) u, upto 63 (G.f ρ) u →
    Ev E (pair u z.w) (off ρ z.a.1.1 z.a.1.2 z.a.2) spots g (2 ^ 33) :=
  ⟨_, fun G _ E ρ z u h => by
    have : Has (upto 63) (G.f ρ) u := ⟨h⟩
    have cv {v n y c m} [h : Want E v (G.f ρ, n, y) (Cost.both (upto 63) (Cost.both (sized 32) (coefs (G.f ρ)))) c m] :=
      ev_curve h.out (mulT_made.spec E)
    exact Ev.le (by unfold off; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_off [Fair G] {y : Party G → Twin} {x : ℕ → Twin} {s : List (Party G)} [h : Want E v (G.f ρ) (upto 63) c m]
    [h' : Want E v ((y, x), s) (Cost.both (Cost.both column (coefs (G.f ρ))) spots) c' m'] :
    Ev E v (off ρ y x s) spots (.comp off_made.code (.pair c c')) (m + m' + 1 + 2 ^ 33 + 1) :=
  (h.out.two h'.out).comp fun _ ⟨u, t, e, p, p'⟩ => e ▸ off_made.spec G E ρ ⟨_, t, p'⟩ u p
def joined (x : Array Fp) (y : Array Fq) : ℕ → Twin := fun k => (rd x k, rd y k)
def decodeT (ρ : ℕ) (y : Party G → Twin) (s : List (Party G)) : Option (ℕ → Twin) :=
  (candidateC (ZMod.inv Moulin.P) (s.map fun j => ((G.point j : Fp), (y j).1)) (G.f ρ)).bind fun a =>
    (candidateC (ZMod.inv q) (s.map fun j => ((G.point j : Fq), (y j).2)) (G.f ρ)).bind fun b =>
      if (off ρ y (joined a b) s).length ≤ (s.length - G.f ρ - 1) / 2 then some (joined a b) else none
theorem decode_held [h : Fair G] {y : Party G → Twin} {s : List (Party G)} (hs : s.Nodup) (hon : ∀ i ∈ s, i ∈ G.members ρ) (e : G.f ρ < s.length)
    (g : maybe (coefs (G.f ρ)) (decodeT ρ y s) w) : maybe (coefs (G.f ρ)) (decode ρ y s) w := by
  have h1 := fun c => decodeC_some (v := y) (c := c) h.ok hs hon
  have h2 := decodeC_none (v := y) h.ok hs hon
  unfold decodeT at g; unfold decodeC at h1 h2; dsimp only at h1 h2; rw [if_pos e] at h1 h2
  generalize candidateC (ZMod.inv Moulin.P) _ _ = A at *; generalize candidateC (ZMod.inv q) _ _ = B at *
  rcases A with _ | a; · rw [h2 rfl]; exact g
  rcases B with _ | b; · rw [h2 rfl]; exact g
  have k (i) (l : i ≤ G.f ρ) : joined a b i = rd (tab (G.f ρ + 1) fun k => (rd a k, rd b k)) i := by rw [rd_tab, if_pos (by omega)]; rfl
  dsimp only [Option.bind] at g h1 h2
  rw [offC_eq ρ y _ _ k] at h1 h2
  split_ifs at g h1 h2
  · obtain ⟨c, e', l⟩ := h1 _ rfl
    rw [e']; exact ⟨g.1, fun i u => by rw [l i (by omega), ← k i (by omega)]; exact g.2 i u⟩
  · rw [h2 rfl]; exact g
theorem decode_made : Made 80000 fun g => ∀ (G : Setup) [Fair G] E ρ
    (z : Cost.Held (Cost.both column spots : Cost.Rep ((Party G → Twin) × List (Party G)))) u, upto 63 (G.f ρ) u → z.a.2.Nodup → (∀ i ∈ z.a.2, i ∈ G.members ρ) →
    Ev E (pair u z.w) (decode ρ z.a.1 z.a.2) (maybe (coefs (G.f ρ))) g (2 ^ 40) :=
  ⟨_, fun G _ E ρ z u h hs hon => by
    have : Has (upto 63) (G.f ρ) u := ⟨h⟩
    have l : G.f ρ < 64 := Nat.lt_succ_of_le h.2
    have g := (Ev.want : Ev E (pair u z.w) (G.f ρ < z.a.2.length) (sized 2) _ _).branch (fun _ => test_zero)
      (e := decode ρ z.a.1 z.a.2) (r := maybe (coefs (G.f ρ))) (fun e =>
        have h1 := (Ev.into' (inferInstance : Ev E (pair u z.w) (G.f ρ, z.a.2.map fun j => ((G.point j : Fp), (z.a.1 j).1)) _ _ _)).comp
          (e' := candidateC _ (z.a.2.map _) (G.f ρ)) (r' := maybe arr) fun t p => candP.spec E ⟨_, t, p⟩ l (by simpa using e)
        have h2 := fun a : Cost.Held (arr : Cost.Rep (Array Fp)) =>
          have h3 := (Ev.into' (inferInstance : Ev E (pair (pair u z.w) a.w) (G.f ρ, z.a.2.map fun j => ((G.point j : Fq), (z.a.1 j).2)) _ _ _)).comp
            (e' := candidateC _ (z.a.2.map _) (G.f ρ)) (r' := maybe arr) fun t p => candQ.spec E ⟨_, t, p⟩ l (by simpa using e)
          Ev.caseOption (r' := maybe (coefs (G.f ρ))) (Option.bind · fun b =>
            if (off ρ z.a.1 (joined a.a b) z.a.2).length ≤ (z.a.2.length - G.f ρ - 1) / 2 then some (joined a.a b) else none) h3 evNone fun b =>
            (ev_lower (f := joined a.a b.a) (Ev.want : Ev E (pair (pair (pair u z.w) a.w) b.w) (G.f ρ + 1) (upto (63 + 1)) _ _)
              fun i _ => ev_twin (x := rd a.a i.a) (y := rd b.a i.a) inferInstance).keep fun t p =>
              have : Has (coefs (G.f ρ)) (joined a.a b.a) t := ⟨p⟩
              have := ev_off (E := E) (v := pair (pair (pair (pair u z.w) a.w) b.w) t) (ρ := ρ) (y := z.a.1) (x := joined a.a b.a) (s := z.a.2)
              Ev.into' (inferInstance : Ev E (pair (pair (pair (pair u z.w) a.w) b.w) t) (if (off ρ z.a.1 (joined a.a b.a) z.a.2).length ≤ (z.a.2.length - G.f ρ - 1) / 2 then
                some (joined a.a b.a) else none) _ _ _)
        (Ev.caseOption (Option.bind · fun a => (candidateC (ZMod.inv q) (z.a.2.map fun j => ((G.point j : Fq), (z.a.1 j).2)) (G.f ρ)).bind fun b =>
          if (off ρ z.a.1 (joined a b) z.a.2).length ≤ (z.a.2.length - G.f ρ - 1) / 2 then some (joined a b) else none) h1 evNone h2).as
          fun _ => decode_held hs hon e)
      fun e => by rw [decode, dif_neg fun g => e g.1]; exact evNone
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Judge
