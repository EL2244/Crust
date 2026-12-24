import Cost.Proof.Wire
import MoulinMajority.Counted.Proof.Programs.AnsTie
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' f : Code} {a b m m' n x p : ℕ}

abbrev on (f c : Code) : Code := .comp f (.pair c .snd)
abbrev cutF (k : ℕ) : Code := ap .low .fst (.num k)
abbrev pastF (k : ℕ) : Code := ap .shr .fst (.num k)
abbrev both' (c c' : Code) : Code := .ite c c' (.num 0)
abbrev twoC : Code := both' (ap .sub .snd (cutF 44)) (both' (ap .sub .snd (pastF 44)) (.num 1))
abbrev threeC : Code := both' (ap .sub .snd (cutF 44)) (on twoC (pastF 44))
abbrev sixC : Code := both' (on threeC (cutF 132)) (on threeC (pastF 132))
abbrev frontC : Code := both' (ap .eq (cutF 24) (.num 1049090)) (on sixC (pastF 24))
abbrev lastC : Code := both' (ap .sub (.num 21) (ap .shr .id (.num 16))) (ap .eq (ap .low .id (.num 16)) (.num 4097))
abbrev backC : Code := both' (.comp lastC (pastF 264)) (on sixC (cutF 264))
def tailC : Code := both' (on frontC (cutF 288)) (on backC (pastF 288))
def Decides (E : Library) (q : ℕ → ℕ → Prop) (b : ℕ) (f : Code) (n : ℕ) : Prop :=
  ∀ x p, x.size < b → p.size < 45 → Ev E (pair (num x) (num p)) (q x p) (sized 2) f n
theorem Decides.at {q : ℕ → ℕ → Prop} (H : Decides E q b f n) (h : Ev E v x (sized a) c m) (h' : Ev E v p (sized 45) c' m')
    (e : a ≤ b := by decide) : Ev E v (q x p) (sized 2) (.comp f (.pair c c')) (m + m' + 1 + n + 1) :=
  (h.two h').comp fun _ ⟨_, _, e', g, g'⟩ => by
    obtain ⟨rfl, g₁⟩ := sized_num.1 g; obtain ⟨rfl, g₂⟩ := sized_num.1 g'
    exact e' ▸ H x p (g₁.trans e) g₂
theorem two_ev : Decides E two 89 twoC 402 := fun x p hx hp => by
  have := has_num hx; have := has_num hp
  exact Ev.le (by unfold two; infer_instance) (by decide +kernel)
theorem three_ev : Decides E three 133 threeC 799 := fun x p hx hp => by
  have := has_num hx; have := has_num hp
  have := (two_ev (E := E)).at (v := pair (num x) (num p)) (x := past x 44) (p := p) inferInstance inferInstance
  exact Ev.le (by unfold three; infer_instance) (by decide +kernel)
theorem six_ev : Decides E six 265 sixC 2177 := fun x p hx hp => by
  have := has_num hx; have := has_num hp
  have := (three_ev (E := E)).at (v := pair (num x) (num p)) (x := cut x 132) (p := p) inferInstance inferInstance
  have := (three_ev (E := E)).at (v := pair (num x) (num p)) (x := past x 132) (p := p) inferInstance inferInstance
  exact Ev.le (by unfold six; infer_instance) (by decide +kernel)
theorem front_ev : Decides E front 289 frontC 2860 := fun x p hx hp => by
  have := has_num hx; have := has_num hp
  have := (six_ev (E := E)).at (v := pair (num x) (num p)) (x := past x 24) (p := p) inferInstance inferInstance
  exact Ev.le (by unfold front; infer_instance) (by decide +kernel)
theorem last_ev (hx : x.size < 33) : Ev E (num x) (last x) (sized 2) lastC 175 := by
  have := has_num hx
  exact Ev.le (by unfold last; infer_instance) (by decide +kernel)
theorem back_ev : Decides E back 297 backC 2997 := fun x p hx hp => by
  have := has_num hx; have := has_num hp
  have := (six_ev (E := E)).at (v := pair (num x) (num p)) (x := cut x 264) (p := p) inferInstance inferInstance
  have := (inferInstance : Ev E (pair (num x) (num p)) (past x 264) (sized _) _ _).comp fun _ h =>
    (sized_num.1 h).1 ▸ last_ev (E := E) (sized_num.1 h).2
  exact Ev.le (by unfold back; infer_instance) (by decide +kernel)
theorem tail_ev : Decides E tail 585 tailC 7080 := fun x p hx hp => by
  have := has_num hx; have := has_num hp
  have := (front_ev (E := E)).at (v := pair (num x) (num p)) (x := cut x 288) (p := p) inferInstance inferInstance
  have := (back_ev (E := E)).at (v := pair (num x) (num p)) (x := past x 288) (p := p) inferInstance inferInstance
  exact Ev.le (by unfold tail tailC; infer_instance) (by decide +kernel)
instance : Sized tailC 504 := ⟨by unfold tailC; exact Sized.out.trans (by decide +kernel)⟩
instance {o} : Cost.Plain o tailC 0 := Cost.Plain.mono (by unfold tailC; infer_instance) (by decide)
end MoulinMajority.Counted.Programs.Ans
