import Rime.Counted.Proof.Claims.Form
import Rime.Counted.Proof.Claims.Name
import Rime.Counted.Proof.Claims.Near
import Rime.Proof.Shake.Least
open Cost Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (Hash Signs Output)
open Rime.Shake.Least (mvCall' backCall' mvOut')
open Cost.Data (code)
variable (x : Caps) (h : Fin x.ρ.n)

def Caps.at : Caps := { x with W₀ := Model.counting x.W₀ h, S := x.S, U := x.U }
def toParty : Call x → Call (x.at h) := mvCall' h
def fromParty (z : Call x) : Shake.Replies (x.at h).ρ (x.at h).W Bytes (x.at h).L (toParty x h z) → Shake.Replies x.ρ x.W Bytes x.L z := backCall' h z
def outParty : Shake.Output x.ρ x.W Bytes → Shake.Output (x.at h).ρ (x.at h).W Bytes := mvOut' h
def atParty (A : Adversary x) : Adversary (x.at h) := Moves.named (toParty x h) (fromParty x h) (outParty x h) A
theorem atParty_eq (A : Adversary x) : Shake.Least.moved (w := wire x.suite) h A = atParty x h A := Shake.Least.moved_named (w := wire x.suite) h A
theorem code_fun {α β : Type} [_root_.Cost.Data α] [_root_.Cost.Data β] : ∀ {n : ℕ} {f : Fin n → α} {g : Fin n → β}, (∀ i, Data.code (f i) = Data.code (g i)) →
    Data.code (List.ofFn f) = Data.code (List.ofFn g)
  | 0, _, _, _ => rfl
  | _ + 1, _, _, e => by rw [List.ofFn_succ, List.ofFn_succ]; exact congrArg₂ pair (e 0) (code_fun fun i => e i.succ)
theorem code_toParty : ∀ z, Data.code (toParty x h z) = Data.code z := by
  rintro (z | (p | i | ⟨m, (e | e | ⟨e, l⟩ | e)⟩ | ⟨i, r⟩ | ⟨i, d⟩ | ⟨m, y⟩))
  case inr.deliver.two => exact congrArg (fun v => pair (num 1) (pair (num 2) (pair (num m) (pair (num 2) v)))) (code_fun fun _ => rfl)
  case inr.deliver.three =>
    exact congrArg (fun v => pair (num 1) (pair (num 2) (pair (num m) (pair (num 3) (pair v (Data.code l)))))) (code_fun fun _ => rfl)
  case inr.request => cases y <;> rfl
  all_goals rfl
theorem code_fromParty : ∀ z r, Data.code (fromParty x h z r) = Data.code r := by
  rintro (z | (p | i | ⟨m, y⟩ | ⟨i, r⟩ | ⟨i, d⟩ | ⟨m, y⟩)) r
  case inr.start | inr.deliver => rcases r with _ | (e | e | ⟨e, l⟩ | e | ⟨v, p, s⟩) <;> rfl
  case inr.request => cases y <;> rfl
  all_goals rfl
theorem left_toParty (z) : (toParty x h z).isLeft = z.isLeft := by cases z <;> rfl
theorem renames (b : Bool) : Renames (toParty x h) (fromParty x h) (outParty x h) (b && ·.isLeft) (b && ·.isLeft) where
  call := code_toParty x h
  reply := code_fromParty x h
  out _ := rfl
  mark z := by rw [left_toParty]
  onto := by rintro (z | z) o; exacts [fun r => ⟨r, rfl⟩, by simp at o]
  read := by rintro (z | z) o; exacts [fun r => rfl, by simp at o]
theorem atParty_self (A : Adversary x) : atParty x x.W₀.h A = A := funext fun vk => by
  simp only [atParty, Moves.named]
  generalize A vk = p
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    rcases z with z | (p | i | ⟨m, y⟩ | ⟨i, r⟩ | ⟨i, d⟩ | ⟨m, y⟩)
    case inr.start => refine congrArg (Prog.ask _) (funext ?_); rintro (_ | (e | e | ⟨e, l⟩ | e | ⟨v, p, s⟩)) <;> exact ih _
    case inr.deliver =>
      cases y <;> refine congrArg (Prog.ask _) (funext ?_) <;> rintro (_ | (e | e | ⟨e, l⟩ | e | ⟨v, p, s⟩)) <;> exact ih _
    case inr.request => cases y <;> exact congrArg (Prog.ask _) (funext fun r => ih _)
    all_goals exact congrArg (Prog.ask _) (funext fun r => ih _)
variable {x h}
theorem Hyps.at {D} (H : Hyps x D) (g : h ∉ x.W.C) : Hyps (x.at h) D :=
  ⟨H.row, H.ok, H.short, ⟨g, H.fit.sub, H.fit.lead, H.fit.small, H.fit.sound⟩, H.floor, H.samples, H.caps⟩
theorem Brief.at {A : Adversary x} (b : Brief x A) : Brief (x.at h) (atParty x h A) := by
  refine ⟨Moves.named_sends _ _ _ (left_toParty x h) A _ b.1, fun vk => ?_⟩
  have := b.2 vk
  simp only [atParty, Moves.named]
  generalize A vk = p at this
  induction p with
  | ret a => exact ⟨trivial, this.2⟩
  | draw l k ih => exact ⟨fun r hr => (ih r ⟨this.1 r hr, this.2 r hr⟩).1, fun r hr => (ih r ⟨this.1 r hr, this.2 r hr⟩).2⟩
  | ask z k ih =>
    have i (r) := ih r ⟨by simpa using this.1.2 r, this.2.2 r⟩
    refine ⟨⟨?_, fun r => (Nat.zero_sub _).symm ▸ (i _).1⟩, le_rfl, fun r => (i _).2⟩
    have e : (toParty x h z).isRight = z.isRight := by cases z <;> rfl
    simp only [e, code_toParty]; exact this.1.1
theorem env_at (D y i) : library (x.at h) D y i = library x D y i := rfl
theorem lends_at (i) : lends (x.at h) i = lends x i := rfl
section
variable {D y i c T} {A : Adversary x} {M : Reduction} {I' Q' α' : Type} {R' : Q' → Type} [_root_.Cost.Data I'] [_root_.Cost.Data Q'] [∀ z, _root_.Cost.Data (R' z)] [_root_.Cost.Data α']
  [Nonempty α'] {below : Q' → Bool} {b : Bool}
theorem Fast.at (f : Fast (x.at h) D y i c (b && ·.isLeft) T (atParty x h A) M I' R' α' below) :
    Fast x D y i c (b && ·.isLeft) T A M I' R' α' below ∧ ∀ z : I', (Data.code z).size ≤ 2 ^ 18 → Close (2 ^ 23) 0
      ((layer (x.at h) D y i (b && ·.isLeft) M I' R' α').run (atParty x h A) z) ((layer x D y i (b && ·.isLeft) M I' R' α').run A z) := by
  obtain ⟨φ, Φ, s, t, p⟩ := f
  have r := renames x h b
  have k (z) : kind (x.at h) (toParty x h z) = kind x z := by rcases z with (z | z) | z <;> rfl
  simp only [Copies, env_at, lends_at] at t
  refine ⟨⟨φ, Φ, s, (r.costs (I := Keys x.ρ x.W) (A := A) (fun s u => ?_) t).1, r.pointwise (E := library x D y i) p⟩,
    (r.costs (I := Keys x.ρ x.W) (A := A) (ok := fun _ => True) (fun _ _ => trivial) t).2⟩
  refine ⟨r.quick (fun z => by rw [k, r.call]) u.1, ⟨u.2.1.1, u.2.1.2.1, fun z o l => ?_⟩, fun z o => ?_⟩
  · exact r.call z ▸ u.2.1.2.2 (toParty x h z) (by rwa [left_toParty]) (by rwa [r.call])
  · exact k z ▸ u.2.2 (toParty x h z) (by rwa [left_toParty])
end
def Family.back {α : Type} (F : Family (x.at h) α) : Family x α := ⟨F.forgery, F.kem, F.prf, F.mlwe, F.sis⟩
theorem side_back (H : Family (x.at h) ℝ) (a b v) : bound (x.at h) H a b v = bound x H.back a b v := rfl
theorem allFast_at {D y c T} {A : Adversary x} {F : Family (x.at h) Reduction} {b : Bool} (H : Hyps x D)
    (f : AllFast (x.at h) D y c (b && ·.isLeft) T (atParty x h A) F) : AllFast x D y c (b && ·.isLeft) T A F.back ∧
      (advantages (x.at h) D y (b && ·.isLeft) T (atParty x h A) F).back.Le (advantages x D y (b && ·.isLeft) T A F.back) := by
  refine ⟨⟨fun use j => (f.1 use j).at.1, fun r hr => let g := f.2 r hr
    ⟨fun j hj m hm => (g.1 j hj m hm).at.1, fun j => (g.2.1 j).at.1, g.2.2.1.at.1, g.2.2.2.at.1⟩⟩,
    fun use j _ => plain_near H (f.1 use j).at.2, fun r hr j hj m hm => add_le_add ?_ le_rfl, fun r hr j => add_le_add ?_ le_rfl,
    fun r hr => ⟨add_nonneg (abs_nonneg _) (by positivity), add_le_add ?_ le_rfl⟩, fun r hr => add_le_add ?_ le_rfl⟩
  · exact (cca_near (e := 0) H zero_le le_rfl ((f.2 r hr).1 j hj m hm).at.2).trans_eq (by simp only [mul_zero, add_zero]; rfl)
  · exact (four_near (e := 0) H zero_le le_rfl (((f.2 r hr).2.1 j).at.2 () (by decide))).trans_eq (by simp only [mul_zero, add_zero]; rfl)
  · exact (mlwe_near (e := 0) zero_le le_rfl (f.2 r hr).2.2.1.at.2 _).trans_eq (by simp only [mul_zero, add_zero]; rfl)
  · exact (target_near (e := 0) zero_le le_rfl (f.2 r hr).2.2.2.at.2).trans_eq (add_zero _)
end Rime.Counted
