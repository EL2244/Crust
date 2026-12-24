import Sylvanite.Spec.Code.Pw.YardQuota
import Sylvanite.Proof.Impl.Pw.YardCode
import Sylvanite.Proof.Math.Passwords.Yard.Quota
import Sylvanite.Proof.Math.Passwords.Yard.Lin
/-! The game of Spec/Passwords/YardQuota with code/pw/src/porter.rs as the web server. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Pw.Yard
open Final
variable [Raid.Channel] {α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)
  (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → ℕ → Prop)

noncomputable def counting : Game Op Op.Ans α :=
  { overdrawing shape rates tenant with judge := fun a s => by classical exact decide (win a s.1.book s.1.first s.2) }

theorem counting_linear (hw : ∀ {K St SK K' St' SK'} (f : K → K') (g : St → St') (h : SK → SK') a (b : Raid.Site K St SK) x m,
    win a (b.map f g h) (x.map (Raid.Site.map f g h)) m ↔ win a b x m) : (counting shape rates tenant @win).Linear := fun K S SK => by
  let w {K St SK} (_ : Unit) (_ : State K St SK) := False
  refine ⟨fun x y T => (yardShaped shape rates tenant @w).Rel x.1 y.1 T ∧ x.2 = y.2,
    .pure ⟨⟨{}, rfl, rfl, by simp [Own, State.live, Raid.Site.held]⟩, rfl⟩, ?_, fun _ _ _ _ h => h, ?_⟩
  · rintro q ⟨s, m⟩ ⟨s', _⟩ T ⟨h, rfl⟩
    refine (yard_step shape rates tenant @w q s s' T h).bind fun _ _ _ z => .pure ⟨z.1, z.2, ?_⟩
    obtain ⟨_, rfl, rfl, -⟩ := h
    rfl
  · rintro a ⟨_, m⟩ ⟨_, _⟩ T ⟨⟨s, rfl, rfl, -⟩, rfl⟩
    exact (@decide_eq_decide _ _ (_) (_)).2 ((hw ..).trans (hw ..).symm)
end Sylvanite.Pw.Yard

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel]

theorem overdrawing_follows {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)
    {tenant : Bytes} (ht : tenant.length < 2 ^ 20) (T : Tame H.ans) (rates) :
    Follows H.ans (overdrawing I H.ans rates tenant) (Yard.overdrawing H.shape (ratesV rates) tenant)
      fun s s' => YardOf s.1 s'.1 ∧ s.2 = s'.2 :=
  have F := yard_follows H ht T rates fun (_ : Unit) _ _ => False
  { init := .pure ⟨⟨by simp only [State.view, RaidPlay.Site.view]; congr,
      ⟨rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp, by simp⟩, rfl⟩
    tick := fun _ _ _ h => h
    judge := fun _ _ _ h => by
      obtain ⟨h, e⟩ := h
      simp only [overdrawing, Yard.overdrawing]
      rw [h.eq, e]; rfl
    step := fun q s s' hq h => (F.step q _ _ hq h.1).map fun _ _ z => ⟨z.1, z.2, by
      have : s.1.foreign = s'.1.foreign := by
        funext a; simp only [h.1.eq, State.foreign, Yard.State.foreign, State.view, List.map_map, Option.isSome_map]; rfl
      rw [h.2, this]⟩ }

variable (X : Setting) {M : Model Bytes H} (N : M.Slices)

theorem thrifty (hM : ∀ O, (N.slice O).Pointwise (· = O)) : Thrifty X N := fun rates t ht => by
  have F O := @overdrawing_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates
  refine ⟨X.same N (counting_linear _ _ _ (fun _ b _ m => Overdrawn (ratesV rates) m b) fun _ _ _ _ _ _ _ => .rfl) (fun O => ⟨_, F O⟩)
    fun _ _ => by constructor <;> simp only [onOverdrawing, overdrawing, yard], fun A O r hr => ?_⟩
  erw [(F O).play (X.coins O) X.hard (N.fixed O)]
  rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨_ | _, m, rfl⟩
  exacts [hr rfl, m (never_overdrawn _ _ _ _ _ (hM O) _)]

end Sylvanite.Impl.Pw.YardPlay
