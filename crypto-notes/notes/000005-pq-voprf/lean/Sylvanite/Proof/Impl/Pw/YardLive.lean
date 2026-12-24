import Sylvanite.Spec.Code.Pw.YardLive
import Sylvanite.Proof.Impl.Pw.YardLiveKit
import Sylvanite.Proof.Impl.Pw.YardCode
/-! The games of Spec/Passwords/YardLive on code/pw/src/porter.rs, and the claims as bounds on that code. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel]

section
variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)
  (rates : Array quota.Rate 2#usize) (tenant : Bytes) (firm : Bool)

def Fit (o : Out) : Prop := ∀ x ∈ o.elim [] (·.2.1), x < 2 ^ 64

omit [Pw.Raid.Channel] [sylvanite_core.Hasher] in
theorem run_fit (s : State K St SK) (d p m n) : Gives (fun o => Fit o.1) (s.run d p m n : Run η _) := fun h o e => by
  obtain ⟨⟨a, h, l, r⟩, -, rfl⟩ := Option.map_eq_some_iff.1 e
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact y.bv.isLt

omit [Pw.Raid.Channel] [sylvanite_core.Hasher] in
theorem fit_none : Fit none := nofun

omit [Pw.Raid.Channel] [sylvanite_core.Hasher] in
theorem start_fit (s : State K St SK) (c d p m n) : Gives (fun o => Fit o.1) (s.start tenant c d p m n : Run η _) :=
  (Gives.any _).bind fun w _ => by
    cases w
    exacts [.pure fit_none, run_fit _ _ _ _ _]

omit [Pw.Raid.Channel] in
theorem reply_fit (s : State K St SK) (d j job x r g k) :
    Gives (fun o => Fit o.1) (s.reply I tenant d j job x r g k : Run η _) :=
  (run_fit _ _ _ _ _).bind fun _ e => .pure e

theorem step_fit (q : Op) (s : State K St SK) :
    ∀ y ∈ (s.step I ans rates tenant q).support, Gives (fun o => ∀ x ∈ q.written o.1, x < 2 ^ 64) y := by
  have el {β γ} {P : γ → Prop} (o : Option β) {a : Run η γ} {f} (h : Gives P a) (h' : ∀ x, Gives P (f x)) :
      Gives P (o.elim a f) := by cases o; exacts [h, h' _]
  cases q
  case enrol | check | change | renew =>
    intro y hy
    cases (PMF.mem_support_pure_iff ..).1 hy
    exact el _ (.pure fit_none) fun _ => start_fit _ _ _ _ _ _ _
  case answer d j src k =>
    intro y hy
    cases (PMF.mem_support_pure_iff ..).1 hy
    refine el _ (.pure fit_none) fun ⟨job, x⟩ => ?_
    cases src
    · exact (Gives.any _).bind fun _ _ => (reply_fit _ _ _ _ _ _ _ _ _ _).map fun _ e => e
    · refine (Gives.any _).bind fun _ _ => ?_
      dsimp only
      split_ifs
      exacts [(reply_fit _ _ _ _ _ _ _ _ _ _).map fun _ e => e, .pure fit_none]
    · exact (reply_fit _ _ _ _ _ _ _ _ _ _).map fun _ e => e
  all_goals exact fun _ _ _ _ _ => nofun

omit [Pw.Raid.Channel] [sylvanite_core.Hasher] in
theorem ok_holding {r now x d} (hx : x < 2 ^ 64) (h : WebPlay.okDesk (holding r now 0 d)) :
    WebPlay.okDesk (holding r now x d) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun y hy => ?_⟩
  simp only [holding, List.mem_append, List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hy
  rcases hy with (rfl | rfl) | hy
  · exact hx
  · norm_num
  cases e : charge (r, r) (x, x) 1 now with
  | error => simp [e, Except.toOption] at hy
  | ok n =>
    simp only [e, Except.toOption, Option.elim, List.mem_cons, Option.some.injEq, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · unfold charge at e
      dsimp only at e
      split_ifs at e
      cases e
      exact lt_of_le_of_lt (min_le_right ..) (by norm_num)
    · norm_num

theorem small_holding {α} {j} (r) (q : Op) (now x) (hx : x < 2 ^ 64)
    (h : (yard (α := α) I ans rates tenant j).small (q.desk (holding r now 0))) :
    (yard (α := α) I ans rates tenant j).small (q.desk (holding r now x)) := by
  cases q
  case enrol | check | change => exact ⟨h.1, ok_holding hx h.2.1, h.2.2⟩
  case renew => exact ⟨h.1, ok_holding hx h.2⟩
  case answer => exact ⟨ok_holding hx h.1, h.2⟩
  all_goals exact h
end

section
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)
  {tenant : Bytes} (ht : tenant.length < 2 ^ 20) (T : Tame H.ans) (rates : Array quota.Rate 2#usize) (firm : Bool)
include ht T

theorem failing_follows : Follows H.ans (failing I H.ans rates tenant firm) (Yard.failing H.shape (ratesV rates) tenant firm)
    fun s t => YardOf s.1 t.1 ∧ s.2 = t.2 := by
  have h := yard_follows H ht T rates fun (_ : Unit) _ _ => False
  have h' : Follows H.ans (yard I H.ans rates tenant fun _ _ _ => false)
      (Yard.yard H.shape (ratesV rates) tenant fun (_ : Unit) _ => False) YardOf :=
    ⟨h.init, h.step, h.tick, fun _ _ _ _ => by simp [yard, Yard.yard]⟩
  exact h'.watch fun q a s s' t t' x y z => by rw [y.eq, z.eq]

theorem heeded_follows : ∃ R, Follows H.ans (heeded I H.ans rates tenant firm H.shape)
    (eye H.shape (ratesV rates) tenant firm).heeded R :=
  ⟨_, (failing_follows H ht T rates firm).watch fun q a s s' t t' x y z => by
    rw [show seen s = t from Prod.ext y.1.eq.symm y.2, show seen s' = t' from Prod.ext z.1.eq.symm z.2]⟩

theorem live_follows (r u t₀ t₁) : ∃ R, Follows H.ans (live I H.ans rates tenant firm H.shape r u t₀ t₁)
    ((eye H.shape (ratesV rates) tenant firm).live r (keeper r u t₀ t₁)) R :=
  Follows.live ((failing_follows H ht T rates firm).kept (small_holding (j := fun (_ : Unit) _ _ => false) I H.ans rates tenant r) fun q s y hy => by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact (step_fit I H.ans rates tenant q s.1 z hz).map fun _ e => e)
    fun _ _ h => Prod.ext h.2.2.1.eq.symm h.2.2.2
end

variable (X : Setting) {M : Model Bytes H} (N : M.Slices) (firm : Bool) (rate : quota.Rate) (u t₀ t₁ : ℕ)

variable {tenant : Bytes} (ht : tenant.length < 2 ^ 20) (rates) (fair : (eye X.shapes (ratesV rates) tenant firm).Fair)
include ht fair in
theorem heeded_code : X.Same N (onHeeded X firm rates tenant) (eye X.shapes (ratesV rates) tenant firm).heeded :=
  X.same N fair.heeded (fun O => @heeded_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates firm)
    fun _ _ => by constructor <;> simp only [onHeeded, heeded, failing, CodeGame.watch, yard]
include ht fair in
theorem live_code : X.Same N (onLive X firm rate u t₀ t₁ rates tenant)
    ((eye X.shapes (ratesV rates) tenant firm).live (rateV rate) (keeper (rateV rate) u t₀ t₁)) :=
  X.same N (fair.live _ _) (fun O => @live_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates firm _ u t₀ t₁)
    fun _ _ => by constructor <;> simp only [onLive, live, failing, CodeGame.live, CodeGame.kept, CodeGame.watch, yard]

variable (o : Oprf M (Option Bool)) (δ : Budget → ℝ≥0∞) (o' : Oprf M (Option Bool))

variable {firm rate u t₀ t₁ o δ o'} in
theorem sureOnCode (fair : ∀ rates tenant, (eye X.shapes rates tenant firm).Fair)
    (h : Sure X.shapes firm (rateV rate) u t₀ t₁ X.played o δ o') : SureOnCode X N firm rate u t₀ t₁ o δ o' where
  heeded rates _ ht := have s := heeded_code X N firm ht rates (fair _ _)
    ⟨s, fun A b T O z => ((s A).1 O true).trans_le (h.heeded _ _ _ b T (covers_of (clip_cost _) z))⟩
  live rates _ ht := liveOnCode (live_code X N firm rate u t₀ t₁ ht rates (fair _ _)) (fun _ _ _ _ => clip_cost _) (h.live _ _)

end Sylvanite.Impl.Pw.YardPlay
