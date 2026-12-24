import MoulinTables.Proof.Engine.Opened.Plan
import MoulinTables.Proof.Engine.Opened.TrueTools
import MoulinCores.Proof.Engine.Runs.Entries

/-! # Both sides as runs over one family of oracles -/
noncomputable section
namespace MoulinTables.Opened.Sides
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog Flat
open Setup.Setting (Serves Gate Look Draw naming)
open Streaming
open scoped ENNReal
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams) (τ : Y.Book)

variable (Y P) in
/-- The one family. -/
abbrev All := (z : G.Hash ⊕ Own Y P) → Two (Hash.Ans G) Own.Ans z
def ν : (z : G.Hash ⊕ Own Y P) → PMF (Two (Hash.Ans G) Own.Ans z) := Flat.sum (Setting.Hash.law G) Own.law
/-- The host of the ideal set-up below the code between the levels. -/
def lower : (c : (B ⊕ P.Look) ⊕ Down S P) → Z.σ × P.Func →
    Prog (S.Act ⊕ P.Draw) (Two Act.Ans (Draw.Ans P)) (Two (Two RB Look.Ans) Down.Ans c × Z.σ × P.Func)
  | .inl c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> ((Setup.Setting.front opens Z c s.1).serve Setup.Setting.step s.2).via fun w => .ask (.inr w) .ret
  | .inr (.fix n), s => .ask (.inr (.inl n)) fun hid =>
      .ask (.inl (.fix (naming T F n ((s.2.named n).getD (Classical.arbitrary _)) hid))) fun _ => .ret ((), s)
  | .inr (.run c _), s => .ask (.inl (.run c)) fun a => .ret (a, s)
  | .inr (.draw i z), s => .ask (.inl (.draw i z)) fun a => .ret (a, s)
  | .inr (.stream _ _ a x), s => .ask (.inl (.read a x)) fun a => .ret (a, s)
  | .inr (.hash z), s => .ask (.inl (.hash z)) fun a => .ret (a, s)
  | .inr (.clock i n u _), s => .ask (.inl (.clock i n u)) fun a => .ret (a, s)
theorem beneath_eq (A : Joint S P B RB α) : beneath T F opens Z A =
    sample Z.first >>= fun z => aside (Draw.law P) (Prod.fst <$> (gated T A).serve (lower T opens Z F) (z, blank P)) := by
  unfold beneath; congr! 6
variable (G) in
def desk₀ : G.Desk × G.Sim := (⟨0, fun _ _ => none⟩, ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩)
theorem func_law (x : Prog G.Both (Both.Ans G) α) : (func X M).law x = (unif (G.Dg → G.Stream)).bind fun t =>
    lazy (Setting.Hash.law G) (Prod.fst <$> x.serve (MoulinCores.Run.Enters.both X M) (opening t)) fun _ => none := by
  rw [Env.law, MoulinCores.Run.Enters.answer_eq]
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun t => ?_))
  rw [lazy_ro, lawWith_served]
  exact (PMF.bind_map ..).trans (PMF.pure_bind ..)

section Hosts
variable (γ : All Y P)
/-- The functionality under the fixed hash. -/
def funcAt (c : G.Both) (f : G.Func) : PMF (Both.Ans G c × G.Func) := fixed (fun z => γ (.inl z)) (MoulinCores.Run.Enters.both X M c f)
def hostL := beside (V := Hashing.Other.Ans) (funcAt X M γ) fun z => γ (.inr (.inr z))
def lowL := under (beside (under (hostL X M γ) (Specified.simulator X I {G.plus} (Classical.arbitrary _) M τ g)) fun w => γ (.inr (.inl w)))
  (lower T opens Z F)
variable (f : (c : Cell S P) → S.short.Ans c.label)
def hostR := beside (V := Own.Ans) (under (fun c k => fixed (fun z => γ (.inl z)) (trueCode f τ c k)) (office X M)) fun z => γ (.inr z)
end Hosts

/-- The names of the three families in the one family. -/
def place : (G.Hash ⊕ Y.Other) ⊕ P.Draw → G.Hash ⊕ Own Y P | .inl (.inl z) => .inl z | .inl (.inr z) => .inr (.inr z) | .inr w => .inr (.inl w)
def back : (z : (G.Hash ⊕ Y.Other) ⊕ P.Draw) → Two (Hash.Ans G) Own.Ans (place z) → Two (Two (Hash.Ans G) Hashing.Other.Ans) (Draw.Ans P) z
  | .inl (.inl _) | .inl (.inr _) | .inr _ => id
def progL (A : Joint S P B RB α) (z : Z.σ) (t : G.Dg → G.Stream) : Prog (G.Hash ⊕ Own Y P) (Two (Hash.Ans G) Own.Ans) α :=
  (Prod.fst <$> (Prod.fst <$> (Prod.fst <$> (gated T A).serve (lower T opens Z F) (z, blank P)).serve
    (lift (Specified.simulator X I {G.plus} (Classical.arbitrary _) M τ g)) (desk₀ G, none)).serve
      (lift (lift (MoulinCores.Run.Enters.both X M))) (opening t)).via fun z => back z <$> call (place z)
theorem left_lazy (A : Joint S P B RB α) : (func X M).law (simulated X I {G.plus} (Classical.arbitrary _) M τ g (beneath T F opens Z A)) =
    (unif (G.Dg → G.Stream)).bind fun t => Z.first.bind fun z => lazy ν (progL T X I M opens Z F g τ A z t) fun _ => none := by
  rw [func_law]
  refine congrArg _ (funext fun t => ?_)
  rw [simulated, beneath_eq, aside_serve, map_aside, lazy_aside]
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, lazy_sample]
  refine congrArg _ (funext fun z => ?_)
  rw [aside_serve, map_aside, aside_serve, map_aside, lazy_aside, progL, lazy_rename]
  · rfl
  · rintro ((_ | _) | _) ((_ | _) | _) e <;> simp only [place, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e <;> rw [e]
  · rintro ((_ | _) | _) <;> exact PMF.map_id _
theorem left_fixed (γ : All Y P) (A : Joint S P B RB α) (z t) : fixed γ (progL T X I M opens Z F g τ A z t) =
    (lawWith (lowL T X I M opens Z F g τ γ) (gated T A) ((z, blank P), (desk₀ G, none), opening t)).map Prod.fst := by
  rw [progL, fixed_via γ _ (fun z => back z (γ (place z))) (fun z => by rw [fixed_map, fixed_call, PMF.pure_map]), fixed_map, Flat.fixed_serve,
    fixed_lift, fixed_lift, lawWith_served, under_lift, lawWith_served]
  rfl

def progR (f : (c : Cell S P) → S.short.Ans c.label) (A : Caller S P B RB α) (z : Z.σ) (t : G.Dg → G.Stream) :
    Prog (G.Hash ⊕ Own Y P) (Two (Hash.Ans G) Own.Ans) α :=
  Prod.fst <$> (Prod.fst <$> A.serve (both X M T I opens Z F g) ((⟨none, fun _ => none, fun _ => False⟩, (z, blank P), desk₀ G, none), opening t)).serve
    (lift (trueCode f τ)) none
theorem right_lazy (f : (c : Cell S P) → S.short.Ans c.label) (A : Caller S P B RB α) :
    G.oracle.law (Prod.fst <$> (whole X M T I opens Z A).serve (trueCode f τ) none) = (unif (P.Dg → S.short.Fn)).bind fun F =>
      (unif S.long.Streams).bind fun g => Z.first.bind fun z => (unif (G.Dg → G.Stream)).bind fun t =>
        lazy ν (progR T X I M opens Z F g τ f A z t) fun _ => none := by
  rw [Setting.oracle, Env.law_random, whole]
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, lazy_sample, aside_serve, map_aside, lazy_aside]
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun F => (PMF.bind_bind ..).trans (congrArg _ (funext fun g =>
    (PMF.bind_bind ..).trans (congrArg _ (funext fun z => PMF.pure_bind ..))))))
/-- The clerk behind the code between the levels, over functionality and first host. -/
def outerR (γ : All Y P) (f : (c : Cell S P) → S.short.Ans c.label) := under (hostR X M τ γ f) (counter T X I M opens Z F g)
theorem right_fixed (γ : All Y P) (f) (A : Caller S P B RB α) (z t) : fixed γ (progR T X I M opens Z F g τ f A z t) =
    (lawWith (outerR T X I M opens Z F g τ γ f) A ((⟨none, fun _ => none, fun _ => False⟩, (z, blank P), desk₀ G, none), opening t, none)).map Prod.fst := by
  have e : both X M T I opens Z F g = fun c s => (fun r => (r.1.1, r.1.2, r.2)) <$> (counter T X I M opens Z F g c s.1).serve (lift (office X M)) s.2 := by
    funext c s; unfold both; congr! 3 with x; cases x <;> rfl
  rw [progR, fixed_map, Flat.fixed_serve, fixed_lift, e, outerR, hostR, ← under_lift, ← lawWith_served, ← lawWith_served, serve_map, serve_serve_pair]
  simp only [Functor.map_map]

end MoulinTables.Opened.Sides
