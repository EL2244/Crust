import MoulinCores.Proof.Engine.Keyed.Memory
import MoulinCores.Proof.Engine.Keyed.Streams

/-! # Streams of hidden keys under labels that the adversary cannot read, and games with a further family of calls -/
noncomputable section
namespace MoulinCores.Run.Stack
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open Frame.Supply Enters
open Swap (lift serve_quiet)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (own : Set K.streams.Other) (w : K.Lots Z)
  (g : K.streams.long.Streams)
theorem hidden_pair (a : Sym2 p.Party) : (.inr (.inl a) : (F.setting C C').KeyName) ∈ hiddenKeys (F.hidden C C') ↔ a ∈ Frame.Supply.quiet C :=
  (mem_filter_univ _).trans (mem_filter_univ (p := fun a : Sym2 p.Party => (∀ j ∈ a, j ∉ C) ∧ ¬ a.IsDiag) a).symm
theorem hidden_seed (U : Sets p.Party p.f) : (.inl U : (F.setting C C').KeyName) ∈ hiddenKeys (F.hidden C C') ↔ U = C' := by
  simp [hiddenKeys, Frame.hidden]
variable {K}
/-- The labels in `own`, under hidden keys. -/
def Own : K.streams.long.Label → Prop | .inr y => y.2 ∈ own ∧ y.1 ∈ hiddenKeys (F.hidden C C') | .inl _ => False
/-- The tables, with the streams of `g` under these labels. -/
def blend : K.Lots Z := (w.1, w.2.1, Streams.mix (Own own) w.2.2 g)
theorem known_hidden {a x} (hx : x ∈ own) (ha : a ∈ hiddenKeys (F.hidden C C')) (s) : K.known Z (blend Z own w g) s a x = g (.inr (a, x)) :=
  (if_pos ha).trans (if_pos ⟨hx, ha⟩)
theorem known_open {a x} (h : ¬ (x ∈ own ∧ a ∈ hiddenKeys (F.hidden C C'))) (s) : K.known Z (blend Z own w g) s a x = K.known Z w s a x :=
  ite_congr rfl (fun _ => if_neg h) fun _ => rfl
theorem stack_blend (c s) (h : ∀ j a x, c = .top (.inr (.stream j a x)) → x ∉ own) : K.stack X opens Z (blend Z own w g) c s = K.stack X opens Z w c s := by
  by_cases e : ∃ j a x, c = .top (.inr (.stream j a x))
  · obtain ⟨j, a, x, rfl⟩ := e
    rw [stack_stream, stack_stream, streamed, streamed, known_open Z own w g fun y => h _ _ _ rfl y.1]
  · exact stack_congr K X opens Z (w := w) (w' := blend Z own w g) rfl (fun u => (if_neg id : Streams.mix (Own own) w.2.2 g (.inl u) = _)) c s
      fun j a x y => e ⟨j, a, x, y⟩
theorem barred_blend (z s) : ((K.barring B RB own).pass z).serve (K.stack X opens Z (blend Z own w g)) s =
    ((K.barring B RB own).pass z).serve (K.stack X opens Z w) s := by
  cases z
  case stream j a x =>
    simp only [barring]
    by_cases h : x ∈ own
    · erw [if_pos h]; rfl
    · erw [if_neg h]
      exact (serve_call ..).trans ((stack_blend X opens Z own w g _ s (by rintro _ _ _ ⟨⟩; exact h)).trans (serve_call ..).symm)
  all_goals exact (serve_call ..).trans ((stack_blend X opens Z own w g _ s (by rintro _ _ _ ⟨⟩)).trans (serve_call ..).symm)
/-- The tables may be drawn in two parts. -/
theorem lots_blend {Q : Type} {A : Q → Type} (f : K.Lots Z → Prog Q A α) :
    (sample (K.lots Z) >>= f).Same (sample (K.lots Z) >>= fun w => sample (unif K.streams.long.Streams) >>= fun g => f (blend Z own w g)) :=
  fun σ h s => ext_mean fun φ => by
    simp only [mean_lawWith_sample_seq]
    simp only [lots, Bind.bind, Pure.pure, mean_bind, mean_pure]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => @Streams.mean_mix _ K.streams.long.Ans (Keying.some _) _ (Own own) _))

/-! ## A further family of calls -/
variable (K) {L τ : Type} {Y : L → Type} (G : Prog (K.Port B ⊕ L) (Two (Port.Ans RB) Y) α)
theorem exposed_eq : K.exposed X opens Z G = sample (K.lots Z) >>= fun w => Prod.fst <$> G.serve (lift (K.stack X opens Z w)) (K.first Z w) := by
  refine congrArg (sample (K.lots Z) >>= ·) (funext fun w => congrArg (Prod.fst <$> ·) ?_)
  congr; funext c s; cases c <;> rfl
/-- The same, with no value handed in. -/
def exposedBare : Prog ((F.setting C C').Both ⊕ L) (Two (Both.Ans _) Y) α :=
  sample (K.lots Z) >>= fun w => Prod.fst <$> G.serve (lift (bare K X opens Z w)) (K.first Z w)
/-- **Whatever answers the further calls, values may be handed in at their entries.** -/
theorem exposed_law {h : (c : (F.setting C C').Both ⊕ L) → τ → Prog (F.setting C C').Both (Both.Ans _) (Two (Both.Ans _) Y c × τ)}
    (pass : ∀ c t, h (.inl c) t = (·, t) <$> call c) (off : ∀ l t, (h (.inr l) t).Calls touches 0) (t : τ) :
    (func X.profile X.matching).law (Prod.fst <$> (K.exposed X opens Z G).serve h t) =
      (func X.profile X.matching).law ((Prod.fst <$> (exposedBare K X opens Z G).serve h t).via (passing fun _ => ())) := by
  have : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (_ → Unit))
  have one {β : Type} (x : Prog (F.setting C C').Both (Both.Ans _) β) (t) :
      (x.via fun c => call (R := Two (Both.Ans _) Y) (.inl c)).serve h t = (·, t) <$> x := by
    exact (serve_quiet (g' := call) (L := h) (fun c t => (serve_call h (.inl c) t).trans (pass c t)) x t).trans (by rw [via_self])
  rw [exposed_eq, exposedBare]
  simp only [serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample, Env.law_sample_seq, fst_stacked]
  congr 1; funext w
  rw [primed_law _ _ (fun _ => ()) (.map _ (.serve ?_ _ _)), via_map drop, via_serve]
  · congr 4; funext c s
    rcases c with c | l <;> simp only [stacked, lift, one, via_map, serve_map, serve_call]
    · rfl
    · rw [via_congr (g' := call) (fun c y => drop_quiet (by rintro _ _ _ rfl; cases y)) (off l _), via_self]
  · rintro (c | l) s <;> simp only [stacked, lift, one, serve_map, serve_call]
    exacts [.map _ (.map _ (primed_stack ..)), .map _ (.map _ (.quiet (off l _) _))]

end MoulinCores.Run.Stack
