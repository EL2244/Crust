import MoulinHelped.Counted.Proof.Programs.GameBDef
import MoulinHelped.Proof.All
open Common Common.Hop MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common (Layer Game Nothing)
variable {G : Setup} {I Q Q' I' α γ κ σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem shareAt_mem {l : List (Party G × KeyInfo × Vals)} {j key y} (h : shareAt l (j, key) = some y) : (j, key, y) ∈ l := by
  obtain ⟨⟨_, _, _⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have g := List.find?_some e
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true g
  exact List.mem_of_find?_eq_some e
theorem shareAt_some {l : List (Party G × KeyInfo × Vals)} {j key y} (h : (j, key, y) ∈ l) : ∃ y', shareAt l (j, key) = some y' :=
  Option.isSome_iff_exists.1 (by rw [shareAt, Option.isSome_map, List.find?_isSome]; exact ⟨_, h, by simp⟩)
theorem Newest.whole {s : State G} {A key x} (h : Newest s A key x) : s.Consistent A key x :=
  let ⟨a, b, c, d, e, t, f⟩ := h; ⟨a, b, c, d, e, t, fun j u => shareAt_mem (f j u)⟩
theorem newest_of {s : State G} {A key x} (h : s.Consistent A key x) (g : ¬ s.Split) : Newest s A key x := by
  obtain ⟨a, b, c, d, e, t, f⟩ := h
  refine ⟨a, b, c, d, e, t, fun j u => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, ∀ x ∈ s.stored, x.2.1.keyNo = key.keyNo → s.Agrees x.2.1 v := by_contra fun n => g ⟨_, fun ⟨v, _, _, p⟩ => n ⟨v, p⟩⟩
  obtain ⟨c', -, hc⟩ := hv _ (f j u) rfl
  obtain ⟨y, hy⟩ := shareAt_some (f j u)
  rw [hy, hc j u y (shareAt_mem hy), ← hc j u _ (f j u)]

inductive Below (ρ : α → γ → Prop) : Prog Q R α → Prog Q R γ → Prop
  | ret {a b} : ρ a b → Below ρ (.ret a) (.ret b)
  | draw {β : Type} (l : PMF β) {k k'} : (∀ b, Below ρ (k b) (k' b)) → Below ρ (.draw l k) (.draw l k')
  | ask (x : Q) {k k'} : (∀ r, Below ρ (k r) (k' r)) → Below ρ (.ask x k) (.ask x k')
namespace Below
variable {ρ : α → γ → Prop} {α' γ' : Type} {ρ' : α' → γ' → Prop}
theorem bind {p : Prog Q R α} {p' : Prog Q R γ} (h : Below ρ p p') {k k'} (H : ∀ a b, ρ a b → Below ρ' (k a) (k' b)) :
    Below ρ' (p.bind k) (p'.bind k') := by
  induction h with
  | ret h => exact H _ _ h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem refl (p : Prog Q R α) : Below Eq p p := by
  induction p with
  | ret => exact .ret rfl
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem after (p : Prog Q R κ) {k k'} (H : ∀ a, Below ρ (k a) (k' a)) : Below ρ (p.bind k) (p.bind k') :=
  (refl p).bind fun a _ e => e ▸ H a
theorem via {p : Prog Q R α} {p' : Prog Q R γ} (h : Below ρ p p') (g : (x : Q) → Prog Q' R' (R x)) : Below ρ (p.via g) (p'.via g) := by
  induction h with
  | ret h => exact .ret h
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact after _ ih
theorem serve {p : Prog Q R α} {p' : Prog Q R γ} (h : Below ρ p p') (g : (x : Q) → σ → Prog Q' R' (R x × σ)) :
    ∀ s, Below (fun a b => ρ a.1 b.1 ∧ a.2 = b.2) (p.serve g s) (p'.serve g s) := by
  induction h with
  | ret h => exact fun _ => .ret ⟨h, rfl⟩
  | draw l _ ih => exact fun s => .draw l fun b => ih b s
  | ask x _ ih => exact fun s => after _ fun r => ih r.1 r.2
theorem aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {p'} (h : Below ρ p p') :
    Below ρ (Common.aside ν p) (Common.aside ν p') := (h.serve _ _).bind fun _ _ e => .ret e.1
theorem fixed {p p' : Prog Q R Bool} (h : Below (· ≤ ·) p p') (g : (x : Q) → R x) : Common.fixed g p true ≤ Common.fixed g p' true := by
  induction h with
  | @ret a b h => cases a <;> cases b <;> first | exact le_rfl | exact absurd h (by decide) | simp [Common.fixed]
  | draw l _ ih => simp only [Common.fixed, PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b) _
  | ask x _ ih => exact ih _
theorem run (L : Layer I R Bool I' R' Bool) (hL : ∀ a b s, a ≤ b → Below (· ≤ ·) (L.last a s) (L.last b s)) {A A' : I → Prog Q R Bool}
    (h : ∀ i, Below (· ≤ ·) (A i) (A' i)) (i : I') : Below (· ≤ ·) (L.run A i) (L.run A' i) :=
  aside _ (after _ fun y => ((h y.1).serve _ _).bind fun a b e => e.2 ▸ hL _ _ _ e.1)
end Below
theorem onBytes_le (k : Kit G) {last last' : α → State G → X Bool} (h : ∀ a s, Below (· ≤ ·) (last a s) (last' a s)) (A : ByteAdversary G α) :
    (onBytes k last).chance A ≤ (onBytes k last').chance A := by
  have e (l : α → State G → X Bool) : (onBytes k l).run A =
      (kemGame k).run ((safe k true).run ((core l).run ((vault false _ α).run ((wire k α).run A)))) := by
    rw [onBytes, above, composes, composes, composes, composes]
  rw [Game.chance, Game.chance, e, e]
  generalize (vault false _ α).run ((wire k α).run A) = B
  have h₁ (i) : Below (· ≤ ·) ((core last).run B i) ((core last').run B i) :=
    Below.aside _ (Below.after _ fun y => Below.after _ fun r => (h _ _).via _)
  have h₂ := Below.run (safe k true) (fun a b s e => .ret e) h₁
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((Below.run (kemGame k) (fun a b s e => .ret e) h₂ ()).fixed _)
theorem unpadded_broken' : Unpadded (broken' (G := G)) := fun _ _ _ => rfl
theorem broken_le (k : Kit G) (A : ByteAdversary G Unit) : (onBytes k inconsistent).chance A ≤ (onBytes k broken').chance A :=
  onBytes_le k (fun _ s => Below.after _ fun l => .ret (Bool.le_iff_imp.2 fun e => let ⟨of, h⟩ := of_decide_eq_true e
    decide_eq_true ⟨of, fun ⟨y, g⟩ => h ⟨y, fun x m e => (g x m e).whole⟩⟩)) A

def BrokenAt' (g : Oracles) (s : State G) : Prop := ∃ of, ¬ ∃ k, ∀ x ∈ s.reports, x.2.keyNo = of → Newest s (g (.a x.2.rho)) x.2 k
theorem fixed_broken' (g : Oracles) (u : Unit) (s : State G) : fixed g (broken' u s) true = if BrokenAt' g s then 1 else 0 := by
  rw [broken', fixed_bind, fixed_records, PMF.pure_bind, fixed_pure, PMF.pure_apply]
  simp only [BrokenAt', List.forall_mem_map, true_eq_decide_iff]
  congr
theorem family : KeyFamily := famJoin (famPlan_of keeps passed planned (kept_of keeps planned firsts_holds enters_holds) MoulinHelped.parts fronts_holds
  firsts_holds enters_holds)
theorem above' (g : Oracles) (A : Adversary G Unit) (ok : G.Ok) (h : G.maxKeys = 0 ∨ Up.Good g) :
    upper g broken' A ≤ G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148) := by
  refine le_trans ?_ (add_le_add (handsSplit_holds G g A ok) (family G g A ok h))
  simp only [upper, afterEngine, worth, Hop.val]
  rw [← avg_add']
  refine avg_le_avg fun r _ => ?_
  simp only [paid, payOn, fixed_broken']
  have e : BrokenAt' g r.2.2.1 → ¬ r.2.2.1.Split → r.2.2.1.BrokenAt g := fun ⟨of, h⟩ n =>
    ⟨of, fun ⟨y, u⟩ => h ⟨y, fun x m e => newest_of (u x m e) n⟩⟩
  by_cases l : r.2.2.2 <;> by_cases a : BrokenAt' g r.2.2.1 <;> by_cases b : r.2.2.1.Split <;> simp [l, a, b, e]
theorem fixed_le' (A : Adversary G Unit) (ok : G.Ok) (g : Oracles) (h : G.maxKeys = 0 ∨ Up.Good g) : fixed g ((game broken').play A) true ≤
    (G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) := by
  obtain ⟨uok, e⟩ := ends G Unit g broken' A ok fun _ _ _ => rfl
  rw [e]
  exact (earlyOpenings G Unit (later G g) (paid g broken') (A ()) (GameState.init.2, false) ok uok).trans (add_le_add (above' g A ok h) le_rfl)
theorem broken_bound (A : Adversary G Unit) (ok : G.Ok) : (game broken').chance A ≤ checkError G + G.maxKeys / 2 ^ 146 := by
  have e : (game (G := G) broken').chance A = (lazy Ora.law ((game broken').play A) (fun _ => none) true).toReal := by
    have := chance_on Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => broken' a z.2) A
    rw [← play_on] at this
    exact this
  set D : ℝ≥0∞ := (G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) with hD
  have bound : lazy Ora.law ((game broken').play A) (fun _ => none) true ≤ D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) := by
    by_cases z : G.maxKeys = 0
    · have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
      have := lazy_le Ora.law ((game broken').play A) (pure false) (pure false) 0 D fun g =>
        (fixed_le' A ok g (.inl z)).trans (by rw [zero_mul, zero_add]; exact le_add_self)
      rw [if_pos z, add_zero]
      refine this.trans (le_of_eq ?_)
      rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg nofun]
      simp
    · rw [if_neg z]
      exact Up.rarely _ D fun g good => fixed_le' A ok g (.inr good)
  have fin : D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) ≠ ⊤ := by
    split_ifs <;> simp [hD, ENNReal.div_eq_top, ENNReal.mul_eq_top]
  have real := ENNReal.toReal_mono fin bound
  rw [← e] at real
  refine real.trans ?_
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have h := half_le
  by_cases z : G.maxKeys = 0
  · simp only [z, if_true, add_zero, hD, Nat.cast_zero, zero_mul, checkError] at real ⊢
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, add_zero,
      zero_div]
    nlinarith
  · have one : (1 : ℝ) ≤ G.maxKeys := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
    simp only [z, if_false, hD, checkError]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    nlinarith
end MoulinHelped.Counted.Programs
