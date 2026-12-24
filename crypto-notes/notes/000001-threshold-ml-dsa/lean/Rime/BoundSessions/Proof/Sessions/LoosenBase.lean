import Common.Hops.Proof.On
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Recorded.Base
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Loosen
open Classical Function Shared.Games Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

def tagUse : Use → Bool | .sd _ | .rnd _ | .tag .. => true | _ => false
abbrev Y (ρ : Row) (W : World ρ.n) := Cell ρ ⊕ Dealt.Ora (Lower ρ W)
abbrev YAns (ρ : Row) (W : World ρ.n) : Y ρ W → Type := Two (fun z : Cell ρ => z.2.2.Ans) Dealt.Ora.Ans
def law : (y : Y ρ W) → PMF (YAns ρ W y) := laws (fun z : Cell ρ => z.2.2.law) Dealt.Ora.law
def spot : Dealt.Ora (Upper ρ W) → Y ρ W
  | .s x => .inr (.s x) | .f y => .inr (.f y) | .own i u => .inr (.own i u)
  | .pair i j (.sd l) => .inl (i, j, .sd l) | .pair i j (.rnd l) => .inl (i, j, .rnd l)
  | .pair i j (.tag c l) => .inl (i, j, .tag c l)
  | .pair i j (.id c l) => .inr (.pair i j (.id c l)) | .pair i j (.nonce l) => .inr (.pair i j (.nonce l))
  | .pair i j (.mask m l) => .inr (.pair i j (.mask m l)) | .pair i j (.coins l) => .inr (.pair i j (.coins l))
  | .pair i j (.piece l) => .inr (.pair i j (.piece l)) | .pair i j (.seeds l) => .inr (.pair i j (.seeds l))
  | .pair i j (.dither l) => .inr (.pair i j (.dither l))
def read : (z : Dealt.Ora (Upper ρ W)) → YAns ρ W (spot z) → z.Ans
  | .s _, v | .f _, v | .own .., v => v
  | .pair _ _ (.sd _), v | .pair _ _ (.rnd _), v | .pair _ _ (.tag ..), v | .pair _ _ (.id ..), v | .pair _ _ (.nonce _), v
  | .pair _ _ (.mask ..), v | .pair _ _ (.coins _), v | .pair _ _ (.piece _), v | .pair _ _ (.seeds _), v
  | .pair _ _ (.dither _), v => v
def route (z : Dealt.Ora (Upper ρ W)) : Prog (Y ρ W) (YAns ρ W) z.Ans := read z <$> call (spot z)
theorem spot_injective : Injective (spot (ρ := ρ) (W := W)) := by
  intro a b h
  rcases a with x | y | ⟨i, u⟩ | ⟨i, j, u⟩ <;> rcases b with x' | y' | ⟨i', u'⟩ | ⟨i', j', u'⟩ <;>
    (try cases u) <;> (try cases u') <;> simp_all [spot]
theorem spot_law (z : Dealt.Ora (Upper ρ W)) : (law (spot z)).map (read z) = z.law := by
  rcases z with x | y | ⟨i, u⟩ | ⟨i, j, u⟩ <;> (try cases u) <;> exact PMF.map_id _
theorem lazy_route {β : Type} (p : Prog (Dealt.Ora (Upper ρ W)) Dealt.Ora.Ans β) :
    lazy law (p.via route) (fun _ => none) = lazy Dealt.Ora.law p fun _ => none :=
  tools.tables.1 _ _ _ _ _ _ _ spot read p spot_injective spot_law
def pull (g : (y : Y ρ W) → YAns ρ W y) : (z : Dealt.Ora (Upper ρ W)) → z.Ans := fun z => read z (g (spot z))
theorem fixed_route {β : Type} (g : (y : Y ρ W) → YAns ρ W y) (p : Prog (Dealt.Ora (Upper ρ W)) Dealt.Ora.Ans β) :
    fixed g (p.via route) = fixed (pull g) p := Recorded.fixed_via (fun _ => noDraw_map _ (noDraw_call _)) p
theorem pull_tag (g : (y : Y ρ W) → YAns ρ W y) (i j : Fin ρ.n) (u : Use) (h : tagUse u) :
    pull g (.pair i j u) = g (.inl (i, j, u)) := by cases u <;> first | rfl | cases h
theorem pull_other (g : (y : Y ρ W) → YAns ρ W y) (i j : Fin ρ.n) (u : Use) (h : tagUse u = false) :
    pull g (.pair i j u) = g (.inr (.pair i j u)) := by cases u <;> first | rfl | cases h
instance countable_use (u : Use) : Countable u.Ans := by cases u <;> infer_instance
instance (y : Y ρ W) : Countable (YAns ρ W y) := by
  rcases y with ⟨i, j, u⟩ | (x | y | ⟨i, u⟩ | ⟨i, j, u⟩)
  · exact countable_use u
  · cases x <;> dsimp only [YAns, Two, Dealt.Ora.Ans, Signer.A, Masked.Point.Ans] <;> infer_instance
  · dsimp only [YAns, Two, Dealt.Ora.Ans]; infer_instance
  · exact countable_use u
  · exact countable_use u

def start (T : Signer (Gs ρ W)) : Prog (Dealt.Ora T) Dealt.Ora.Ans (Dealt.Input (Gs ρ W) × Dealt.State T) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Fin ρ.n → Key))
  pure ((rho, A, fun i => (W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
def finish (T : Signer (Gs ρ W)) (c : Win) (o : Dealt.Output) (s : Dealt.State T) : Prog (Dealt.Ora T) Dealt.Ora.Ans Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict T c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
theorem dealt_on (T : Signer (Gs ρ W)) (c C') : dealtGame T c C' = Game.on Dealt.Ora.law (start T) (Dealt.answer C') (finish T c) := rfl
theorem upper_on (c : Win) (C' : PieceSet (Gs ρ W)) (B : Dealt.Input (Gs ρ W) → Prog (Dealt.Call (Upper ρ W)) Dealt.Call.Reply Dealt.Output) :
    (dealtGame (Upper ρ W) c C').chance B = (Game.on law ((start (Upper ρ W)).via route) (fun x s => (Dealt.answer C' x s).via route)
      fun a s => (finish (Upper ρ W) c a s).via route).chance B := by
  rw [dealt_on]; exact (on_via route (fun p => lazy_route p) _ _ _ B).symm
abbrev Lo (ρ : Row) (W : World ρ.n) := Dealt.State (Lower ρ W)
theorem lower_on (c : Win) (C' : PieceSet (Gs ρ W)) (B : Dealt.Input (Gs ρ W) → Prog (Dealt.Call (Upper ρ W)) Dealt.Call.Reply Dealt.Output) :
    (dealtGame (Lower ρ W) c C').chance ((loosen ρ W).run B) = (Game.on law
      (second (start (Lower ρ W)) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> ((loosen ρ W).first y.1).serve
        (Hop.under (fun z : Cell ρ => z.2.2.Ans) (Dealt.answer C')) y.2)
      (Law.nest (loosen ρ W).host (Hop.under (fun z : Cell ρ => z.2.2.Ans) (Dealt.answer C')))
      fun a s => ((loosen ρ W).last a s.1).serve (Hop.under (fun z : Cell ρ => z.2.2.Ans) (Dealt.answer C')) s.2 >>= fun r =>
        second (finish (Lower ρ W) c r.1 r.2)).chance B := by
  rw [dealt_on]; exact comp_on (loosen ρ W) _ _ _ _ B
end Rime.BoundSessions.Loosen
