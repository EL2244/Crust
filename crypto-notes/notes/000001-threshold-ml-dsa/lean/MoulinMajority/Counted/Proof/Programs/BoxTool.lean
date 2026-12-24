import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.BoxTries
import MoulinMajority.Counted.Proof.Programs.Plan
open Cost Moulin.Proof.Box
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

theorem widen {p : Prog Q R β} {r r' : _root_.Cost.Rep β} (h : _root_.Cost.Ex E δ J v p r c n) [s : _root_.Cost.Sub r r'] : _root_.Cost.Ex E δ J v p r' c n := h.mono s.out le_rfl
def lim (n : ℕ) : ℕ := n
def limCode (n : ℕ) : Code := if n ≤ 2 ^ 260 then .num n else .num 0
theorem lim_size (h : n ≤ 2 ^ 260) : n.size + 1 ≤ 262 := by have := Nat.size_le_size h; rw [Nat.size_pow] at this; omega
instance sizedLim : Sized (limCode n) 262 := ⟨by unfold limCode; split_ifs with h; exacts [lim_size h, by decide]⟩
instance evLim [h : Fact (n ≤ 2 ^ 260)] : Ev E v (lim n) (sized 262) (limCode n) 262 := by
  rw [limCode, if_pos h.out]; exact ev_num n 262 (lim_size h.out)
class Bounded (C : Caps) : Prop where
  (keys : C.keys ≤ 2 ^ 260) (handovers : C.resharings = 0) (blocks : C.blocks ≤ 2 ^ 260) (opens : C.opens ≤ 2 ^ 260)
instance factKeys {C} [h : Bounded C] : Fact (C.keys ≤ 2 ^ 260) := ⟨h.keys⟩
instance factBlocks {C} [h : Bounded C] : Fact (C.blocks ≤ 2 ^ 260) := ⟨h.blocks⟩
instance factOpens {C} [h : Bounded C] : Fact (C.opens ≤ 2 ^ 260) := ⟨h.opens⟩
instance evAddBlock {t : Attempts} {no τ ρ} [p : Fact (t.blocks.lookup no = none)] [p' : Fact (t.blocks.length < 2 ^ 260)]
    [h : Ev E v (t, no, τ) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both tries (_root_.Cost.both (sized 320) (table aTry)))] :
    Ev E v (⟨t.blocks ++ [(no, τ)], t.mus⟩ : Attempts) tries (.comp addBlock_made.code c) (m + 2 ^ 10 + 1) :=
  h.useAs' s fun w => addBlock_made.spec E (t, no, τ) w p.out p'.out
instance evAddMu {t : Attempts} {no i τ mu ρ} [p : Fact (t.mus.length < 2 ^ 260)] [h : Ev E v (t.put no i τ, mu) ρ c m]
    [s : _root_.Cost.Sub ρ (_root_.Cost.both tries (sized 520))] :
    Ev E v (⟨(t.put no i τ).blocks, mu :: t.mus⟩ : Attempts) tries (.comp addMu_made.code c) (m + 2 ^ 11 + 1) :=
  h.useAs' s fun w => addMu_made.spec E (t.put no i τ, mu) w p.out
def anew (x : α) : α := x
theorem anew_made (n : ℕ) (h : n ≤ 6) : Made 100 fun c => ∀ E (x : Vec n Fq) w, vec n x w → Ev E w x vecQ c (2 ^ 18) :=
  ⟨_, fun E x w p => ((refit (ev_id p)).as fun _ g => ⟨fun i => subFq.out _ _ (g.1 i), g.2.trans (by clear g p x; revert n; decide +kernel)⟩).le
    (by clear p x; revert n; decide +kernel), Sized.out.trans (by revert n; decide +kernel)⟩
instance evAnew5 {x : Vec 5 Fq} {ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ (vec 5)] :
    Ev E v (anew x) vecQ (.comp (anew_made 5 (by decide)).code c) (m + 2 ^ 18 + 1) := h.useAs' s ((anew_made 5 (by decide)).spec E x)
instance evAnew6 {x : Vec 6 Fq} {ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ (vec 6)] :
    Ev E v (anew x) vecQ (.comp (anew_made 6 le_rfl).code c) (m + 2 ^ 18 + 1) := h.useAs' s ((anew_made 6 le_rfl).spec E x)

theorem askOra {z : Ora} (h : Ev E v z (sized a) c m) (e : a ≤ big b) :
    _root_.Cost.Ex E δ (oraPort b f) v (call z) (oraReply z) (.comp .ask c) (m + a + f + 1) :=
  Ex.call (r := sized a) (a := ⟨fun w g => ⟨⟨by rw [g.1], g.1 ▸ g.2.trans e⟩, g.2, le_rfl⟩⟩)
instance viaOra : Via E δ (oraPort b f) v (fun y => call (Ora.h y)) (hashPort (b + 2 ^ 14) (f + b + 2 ^ 15)) (.num 0)
    (.comp .ask (.pair (.num 0) .snd)) 1 :=
  via_hash (x := ()) (r := any) (n := 3 + (b + 2 ^ 14 + 2) + f + 1) ⟨_, _, rfl, trivial, le_rfl⟩ (by omega) fun t _ y e =>
    (askOra (z := .h y) (a := b + 2 ^ 14 + 2) (m := 3) ⟨_, _, rfl, ⟨rfl, by change 1 + (code y).size + 1 ≤ _; omega⟩, le_rfl⟩ (by unfold big; omega)).mono
      (fun o _ g => ⟨g.1, g.1 ▸ Small.out (α := Out) o⟩) le_rfl

end MoulinMajority.Counted.Programs.Box
