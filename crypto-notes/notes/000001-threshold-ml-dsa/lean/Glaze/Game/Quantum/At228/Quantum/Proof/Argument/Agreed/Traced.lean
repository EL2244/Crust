import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Quantum.Proof.Argument.Agreed.Traced
/-! # The board rarely differs: the list of calls against the lists of the player -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Feed Moves ends_mono)
end Glaze.Game.At228.Quantum.Argument.Agree
namespace Glaze.Game.At228.Quantum.Databases
export Glaze.Game.Quantum.Databases (noted)
end Glaze.Game.At228.Quantum.Databases
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {α : Type} {S : Regs}

variable {δ : Dare Γ} {g : (z : Apart Γ) → Told z}
theorem Dare.Backs.mono {ω ω' E E' H H' G G'} (hω : ω ⊆ ω') (hE : E ⊆ E') (hH : H ⊆ H') (hG : G ⊆ G') :
    ∀ {x y}, δ.Backs g ω E H G x y → δ.Backs g ω' E' H' G' x y
  | .hash _, _, k => hH k
  | .extract _, _, k => hE k
  | .other (.apart (.inl z)), _, k => by
    simp only [Dare.Backs] at k ⊢
    generalize δ.pick z = o at k ⊢
    cases o with
    | none => exact k
    | some f => exact k.imp fun _ k => ⟨hG k.1, k.2⟩
  | .other (.apart (.inr _)), _, k => k
  | .other .seed, _, k | .other .node, _, k => hω k
  | .other (.note _), _, _ => trivial
theorem Dare.part_none {z} (e : δ.pick z = none) : δ.part g (.inl z) = pure (g (.inl z)) := by simp only [Dare.part, Dare.route, e, Option.elim_none]
theorem Dare.part_some {z f} (e : δ.pick z = some f) : δ.part g (.inl z) = f <$> call (R := Two Nothing fun _ => δ.W) (.inr z) := by
  simp only [Dare.part, Dare.route, e, Option.elim_some]
variable (δ g) in
/-- What holds of a result `r` of the rest `p` of a run, from the given lists and state. -/
structure Tied (p : Ahead Γ α) (L : Diary Γ) (s : Feed) (E : List (Tag Γ × Option (Cell Γ))) (H : List (Cell Γ × Dig)) (G : List (Ora₃ Γ × δ.W))
    (r : ((α × Diary Γ) × Feed) × List (Tag Γ × Option (Cell Γ)) × List (Cell Γ × Dig) × List (Ora₃ Γ × δ.W)) : Prop where
  diary : L ⊆ r.1.1.2
  got : E ⊆ r.2.1
  hash : H ⊆ r.2.2.1
  told : G ⊆ r.2.2.2
  back : ∀ e ∈ r.1.1.2, e ∈ L ∨ δ.Backs g s.tape r.2.1 r.2.2.1 r.2.2.2 e.1 e.2
  early : s.early → r.1.2.early
  run : ¬ r.1.2.early → Moves (Diary.trail r.1.1.2).step p s.seen r.1.1.1 r.1.2.seen
theorem Tied.draw {β : Type} {l : PMF β} {k : β → Ahead Γ α} {b L s E H G r} (hb : b ∈ l.support) (h : Tied δ g (k b) L s E H G r) :
    Tied δ g (.draw l k) L s E H G r := ⟨h.diary, h.got, h.hash, h.told, h.back, h.early, fun n => ⟨b, hb, h.run n⟩⟩
theorem Tied.ask {x : Ask Γ} {k : x.Ans → Ahead Γ α} {y L} {s s' : Feed} {E E' H H' G G' r}
    (h : Tied δ g (k y) (⟨x, y⟩ :: L) s' E' H' G' r) (hE : E ⊆ E') (hH : H ⊆ H') (hG : G ⊆ G')
    (tape : s'.tape ⊆ s.tape) (early : s.early → s'.early) (back : δ.Backs g s.tape E' H' G' x y)
    (step : ¬ s'.early → ∀ V : Trail Γ, V x y → V.step x y s.seen s'.seen) :
    Tied δ g (.ask x k) L s E H G r where
  diary := fun _ m => h.diary (List.mem_cons_of_mem _ m)
  got := fun _ m => h.got (hE m)
  hash := fun _ m => h.hash (hH m)
  told := fun _ m => h.told (hG m)
  back e he := by
    rcases h.back e he with m | m
    · rcases List.mem_cons.1 m with rfl | m
      · exact .inr (back.mono (fun _ => id) h.got h.hash h.told)
      · exact .inl m
    · exact .inr (m.mono tape (fun _ => id) (fun _ => id) fun _ => id)
  early e := h.early (early e)
  run n := ⟨y, s'.seen, step (fun e => n (h.early e)) _ (h.diary (List.mem_cons_self ..)), h.run n⟩
theorem tied_run (t : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) α) {ok q d n} (c : t.Caps isLabel ok q d n) (L : Diary Γ) (s : Feed)
    (l : n ≤ s.tape.length) (E H G) : Extract.Ends (Tied δ g t.skel L s E H G)
      (Databases.noted ((kept t L).serve (beside (feed (δ.part g))) (fun a s => lift (pure (a, s))) s) E H G) := by
  induction t generalizing q d n L s E H G with
  | ret a => exact ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => .inl, id, fun _ => ⟨rfl, rfl⟩⟩
  | draw p k ih => exact fun b hb => ends_mono (ih b (c b hb) L s l E H G) fun _ h => h.draw hb
  | act m op k ih => exact fun i => ends_mono (ih i (c.2 i) L s l E H G) fun _ h => h.draw (PMF.mem_support_uniformOfFintype i)
  | layer l' f k ih => exact ih c.2.2.2 L s l E H G
  | ask x k ih =>
    have same {β : Type} {u : List β} : u ⊆ u := fun _ => id
    have more {β : Type} {u : List β} {b} : u ⊆ b :: u := List.subset_cons_self ..
    have less (y) := ih y (c.2 y) (⟨x, y⟩ :: L)
    have l' := (Nat.sub_le n (isLabel x).toNat).trans l
    obtain y | τ | z | _ | _ | r := x
    · exact fun u => ends_mono (less u s l' E ((y, u) :: H) G) fun _ h =>
        h.ask (k := fun r => (k r).skel) same more same same id (List.mem_cons_self ..) fun _ _ h => ⟨h, rfl⟩
    · exact fun u => ends_mono (less u s l' ((τ, u) :: E) H G) fun _ h =>
        h.ask (k := fun r => (k r).skel) more same same same id (List.mem_cons_self ..) fun _ _ h => ⟨h, rfl⟩
    · obtain z | z := z
      · show Extract.Ends _ (Databases.noted (_root_.Quantum.after (lift ((·, s) <$> δ.part g (.inl z))) _) E H G)
        rcases e : δ.pick z with _ | f
        · rw [Dare.part_none e]
          exact ends_mono (less (g (.inl z)) s l' E H G) fun _ h => h.ask (k := fun r => (k r).skel) same same same same id
            (by simp only [Dare.Backs, e, Option.elim_none]) fun _ _ h => ⟨h, rfl⟩
        · rw [Dare.part_some e]
          exact fun u => ends_mono (less (f u) s l' E H ((z, u) :: G)) fun _ h => h.ask (k := fun r => (k r).skel) same same more same id
            (by simp only [Dare.Backs, e, Option.elim_some]; exact ⟨u, List.mem_cons_self .., rfl⟩) fun _ _ h => ⟨h, rfl⟩
      · exact ends_mono (less (g (.inr z)) s l' E H G) fun _ h => h.ask (k := fun r => (k r).skel) same same same same id rfl fun _ _ h => ⟨h, rfl⟩
    · obtain ⟨_ | ⟨y, ω⟩, seen, early⟩ := s
      · exact absurd (c.1.trans l) (by simp [isLabel])
      · exact ends_mono (less y ⟨ω, seen, early⟩ (Nat.sub_le_of_le_add l) E H G) fun _ h =>
          h.ask (k := fun r => (k r).skel) same same same more id (List.mem_cons_self ..) fun _ _ h => ⟨h, rfl⟩
    · obtain ⟨_ | ⟨y, ω⟩, seen, early⟩ := s
      · exact absurd (c.1.trans l) (by simp [isLabel])
      · exact ends_mono (less y ⟨ω, insert y seen, early ∨ y ∈ seen⟩ (Nat.sub_le_of_le_add l) E H G) fun _ h =>
          h.ask (k := fun r => (k r).skel) same same same more .inl (List.mem_cons_self ..) fun n _ h => ⟨h, fun m => n (.inr m), rfl⟩
    · exact ends_mono (less () { s with seen := insert r s.seen } l' E H G) fun _ h =>
        h.ask (k := fun r => (k r).skel) same same same same id trivial fun _ _ _ => rfl

theorem traced : Traced := fun _ _ _ _ _ t _ _ _ _ c =>
  ends_mono (tied_run t c [] _ le_rfl [] [] []) fun _ h => ⟨fun e he => (h.back e he).resolve_left List.not_mem_nil, h.run⟩

end Glaze.Game.At228.Quantum.Argument.Agree
