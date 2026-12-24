import Sponge.FullSpend
import Sponge.FiveSpend
import Sponge.SpendJudge
import MoulinBinary.Red
import Oracle.Verify
/-! The calls of the permutation for an entry and for the verifier, over the five functions. -/
namespace Threshold.Sponge.Full
open Skel Lang Processor KCode.Ora
open Moulin.On (opened showLens)

theorem yields5 {α : Type} {O : Oracle} {T : Orc α} {l P n} {F : XQ → Prop} (h : Yields O (fun a u => Cov u n ∧ P a ∧ ∀ p ∈ u, F p) T l) :
    Five.Spends F O P T l n ∧ ∀ p ∈ l, F p := by
  induction T generalizing l with
  | ret a => exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  | ask p k ih =>
    have := ih _ h
    exact ⟨⟨this.2 p List.mem_cons_self, this.1⟩, fun q hq => this.2 q (List.mem_cons_of_mem _ hq)⟩
  | coin => exact h.elim
theorem upto_of {α : Type} {O : Oracle} {T : Orc α} {l P n K} (h : Five.Spends Five.Fit O P T l n) (c : NoCoin T) (k : n ≤ K) :
    Five.Spends (Five.Upto K) O P T l n ∧ Cov l n := by
  induction T generalizing l with
  | ret a => exact ⟨h, h.1⟩
  | ask p f ih =>
    have := ih _ h.2 (c _)
    exact ⟨⟨⟨h.1, Nat.le_trans (this.2.each List.mem_cons_self) k⟩, this.1⟩, Five.Covered.sub this.2 fun _ => List.mem_cons_of_mem _⟩
  | coin => exact c.elim
theorem opened_asking {p : Proc} (h : p.head.name ≠ "kem_sha") : opened (asking p) = { opened p with body := asks (opened p).body } := by
  rw [asking, if_neg h]; rfl
theorem formed_opened {p : Proc} (h : Formed p) (h6 : p.head.params.length = 6) : Formed (opened p) := by
  obtain ⟨h1, h2, two, sc, h3⟩ := h
  refine ⟨h1, h2, two, sc, ?_⟩
  have k : ∀ j, j < 6 → isArr p.head j = .ok () := fun j hj => need_ok.2 (decide_eq_true (by omega))
  simp only [opened, showLens, Stmt.wf, Expr.wf, bind_ok, pure_ok, exists_unit, exists_eq_left', k, Nat.reduceAdd, Nat.reduceLT, true_and, h3]
theorem spent5_opened (p : Proc) (Γ : Sizes) : spent5 Γ (opened p).body = spent5 Γ p.body := by
  simp [opened, showLens, spent5]
variable {p : Proc} {ins : List Bytes} (hn : p.head.name ≠ "kem_sha") (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ IsBytes b) (O : Oracle)
  {Γ : Sizes} {x y L : Nat} (hs : spent5 (p.head.sizes Γ) p.body = some (x, y)) (hl : Γ.length = ins.length)
  (hΓ : ∀ j b, ins[j]? = some b → b.length ≤ (Γ.getD j none).getD L)
section
include hn hi hs hl hΓ
theorem events_static5 (h : Formed (opened p)) {K : Nat} (hL : L ≤ 2 ^ 31) (hK : 2 ^ 26 ≤ K) :
    Five.Spends (Five.Upto K) O (· = trace O (opened (asking p)) ins) ((opened (asking p)).events ins) [] (x + y * (L / 136)) := by
  rw [opened_asking hn]
  exact (yields5 (((events5 h hi O ((spent5_opened ..).trans hs) hl hΓ).gives (events_gives O _ ins)).mono
    fun _ _ ⟨k, e⟩ => ⟨k.2.1, e, fun q m => ⟨(k.2.2 q m).1, Nat.le_trans ((k.2.2 q m).2 hL) hK⟩⟩)).1
theorem few_static (h : Formed p) : Few (trace O (asking p) ins) := by
  rw [asking, if_neg hn]
  exact ((events5 h hi O hs hl hΓ).value (events_gives O _ ins)).elim fun _ k => k.1
end

variable {O : XQ → E2E.Y} {x M σ : Bytes}
theorem verify_spends5 (h : IsBytes x ∧ IsBytes M ∧ IsBytes σ) {K : Nat} (k : 500 + M.length / 136 ≤ K) :
    Five.Spends (Five.Upto K) O (fun _ => True) (Fips.verify x M σ) [] (500 + M.length / 136) :=
  (upto_of (Five.spends_of_short (verify_spends h) nofun) (Orc.verify_noCoin ..) k).1
end Threshold.Sponge.Full
