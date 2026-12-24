import Sylvanite.Proof.Impl.Pw.YardOffCode
import Sylvanite.Proof.Impl.Pw.Stretched
import Sylvanite.Proof.Math.Passwords.YardOff.Dear
import Sylvanite.Spec.Code.Pw.YardArgon
/-! `Yard.Stretched` on the code. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
open RaidPlay (winsBoth)
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

section
variable {α} (dear : Stretch → Bool) (rates) {tenant : Bytes} (ht : tenant.length < 2 ^ 20)
  (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
  (hg : (yardOff X.shapes (ratesV rates) tenant fun a s => win a s.book s.first).Linear)
include ht hg

theorem argon_code (F) : (X.argon dear F).Same N (onArgon X dear rates tenant win F)
    (yardOff X.shapes (ratesV rates) tenant fun a s => win a s.book s.first).exposed :=
  (X.argon dear F).same N (exposed_linear hg)
    (fun O =>
      have h := Follows.exposed (cg := onYardOff (X.argon dear F) rates tenant win O)
        (g := yardOff X.shapes (ratesV rates) tenant fun a s => win a s.book s.first)
        ((@yard_follows _ O (X.hs O) _ _ _ _ _ ((X.argon dear F).spec O) _ ht ((X.argon dear F).tame O) rates _ win).charged _
          fun _ _ _ h => have z := h.site
            { h with eq := by rw [h.eq]; rfl, site := ⟨rfl, z.secrets, z.keys, z.pw, z.cache, z.jobs, z.opened, z.made⟩ })
      ⟨_, h.init, fun q s s' a => h.step q s s' a.1, h.tick, h.judge⟩)
    fun _ _ => by constructor <;> simp only [onArgon, CodeGame.exposed, onYardOff, CodeGame.charged, onYard, yard]

theorem winsBoth_yard (A F O) : winsBoth N (onArgon X dear rates tenant win) A =
    X.played (yardOff X.shapes (ratesV rates) tenant fun a s => win a s.book s.first).stretched
      ((onArgon X dear rates tenant win F O).clip A) true := by
  refine .trans (mean_congr fun F' => ((argon_code X N dear rates ht win hg F' A).1 O true).trans ?_)
    (Game.mean_exposed _ X.hard _ _ true)
  have e : (onArgon X dear rates tenant win F' O).clip (M := M) (Leak := Option Bool) A = (onArgon X dear rates tenant win F O).clip A :=
    clip_congr (by simp only [onArgon, CodeGame.exposed, onYardOff, CodeGame.charged, onYard, yard])
      (by simp only [onArgon, CodeGame.exposed, onYardOff, CodeGame.charged, onYard, yard]) A
  refine (congrArg (Game.play _ _ _ · true) e).trans (congrArg (· true)
    ((yardOff_pays _ _ _ _ _ _ _).play dear (fun c h => if_pos h) ?_))
  refine Comp.Cost.subst (w := fun _ => 0) ?_ (Comp.Cost.zero _)
  rintro (q | q | q)
  · exact Comp.Cost.ask _
  · dsimp only
    split_ifs with h
    exacts [(Comp.Cost.ask _).mono (by simp [h.2]), .pure ..]
  · exact Comp.Cost.ask _
end

variable {o : Oprf M (Option Bool)} {work : Budget → ℕ} {μ δ : ℕ → ℕ → ℝ≥0∞} {β : Budget → ℝ≥0∞}
  {thief : ∀ {α}, Bytes → Adv M (Option Bool) (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α →
    Adv M (Option Bool) (Raid.Op ⊕ Arg) (SumR Raid.Op.Ans fun _ => Bytes) α}

theorem stretchedOnCode (c : Stretched X.shapes X.played o work μ δ β thief) : StretchedOnCode X N o work μ δ β thief :=
  have cv {η α} (cg : CodeGame η _ _ α) {A : Adv M (Option Bool) _ _ α} {b m k} (h : Spends A b m k) : Spends (cg.clip A) b m k :=
    ⟨⟨clip_cost _ h.1.hash, clip_cost _ h.1.keys, clip_cost _ h.1.thefts, clip_cost _ h.1.own, clip_cost _ h.1.calls, h.1.pos⟩,
      clip_cost _ h.2.1, clip_cost _ h.2.2⟩
  { covers := fun _ _ _ t _ _ b m k T _ _ h f => c.covers _ t _ b m k T (cv _ h) f
    guessing := fun d r t g p A b m k T F O ht h f => (winsBoth_yard X N d r ht
      (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair true g (g + 1) p ∧ f = none) (guessingOff_linear _ _ t true g p) A F O).trans_le
      (c.guessing _ t g p _ b m k T (cv _ h) f)
    forging := fun d r t g p A b m k T F O ht h f => (winsBoth_yard X N d r ht (fun _ _ f => ∃ b ∈ f, b.Fair true g g p)
      (forgingOff_linear _ _ t true g p) A F O).trans_le (c.forging _ t g p _ b m k T (cv _ h) f) }

end Sylvanite.Impl.Pw.YardPlay
