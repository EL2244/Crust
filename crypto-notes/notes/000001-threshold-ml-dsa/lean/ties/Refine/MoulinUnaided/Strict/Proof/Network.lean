import Refine.MoulinUnaided.Strict.Proof.Party
/-! # The engine on real messages hands over narrow masks alone -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Common.Channels _root_.Moulin _root_.Moulin.Engine _root_.MoulinUnaided.EngineWire Function Classical
variable {α : Type} {G : Setup} {F : Face G}

def enters : Top F → Prop | .enter _ e => ∀ j, Narrow (e.wide j) | _ => True
def gave : (x : Top F) → x.Reply F → Prop | .draw b l, z => b = false → l = .wide 13 0 → z.natAbs ≤ 2 ^ 61 | .base _, _ | .enter .., _ => True
abbrev Runs (P : α → Prop) (p : Mid F α) : Prop := Ends enters gave P p
abbrev Good (k : Kept G) : Prop := Narrow k.lo.2.2
/-- What the run holds, and what it can come to hold, has narrow masks. -/
def Fine (a : Run G) : Prop := (∀ k ∈ a.kept, Good k) ∧ ∀ y ∈ a.wait, ∀ r, Stops Good (y.2 r)
def AllFine (l : List (Run G)) : Prop := ∀ a ∈ l, Fine a
theorem AllFine.set {l : List (Run G)} (h : AllFine l) (c) {b} (hb : Fine b) : AllFine (l.set c b) := fun a ha =>
  (List.mem_or_eq_of_mem_set ha).elim (h a) (· ▸ hb)

theorem advance_runs {P : α → Prop} {p : PartyProg G α} (e : Leaves P p) :
    Runs (F := F) (Sum.elim P fun y : Sent G × (Got G → PartyProg G α) => ∀ r, Leaves P (y.2 r)) (advance false p) := by
  induction e with
  | ret h => exact .ret h
  | coin _ ih => exact .coin ih
  | @ask x k _ h ih =>
    cases x with
    | draw l => exact .ask trivial fun z hz => ih z (hz rfl)
    | send m => exact .ret fun r => h r trivial
theorem Ends.ite {Q : Type} {R : Q → Type} {B A} {P : α → Prop} {c : Prop} [Decidable c] {p q : Coin.Prog Q R α} (e : c → Ends B A P p)
    (e' : ¬ c → Ends B A P q) : Ends B A P (if c then p else q) := by split_ifs with h; exacts [e h, e' h]
variable (ρ : Rules G) (s : Crs G)
theorem settle_runs {w : World G} (h : AllFine w.runs) (c) {a : Run G} (ha : ∀ k ∈ a.kept, Good k) {p} (hp : Stops Good p) :
    Runs (F := F) (fun r => AllFine r.2.runs) (w.settle (real ρ s) c a p) := by
  unfold World.settle
  rw [show (decide a.Leads && (real (F := F) ρ s).exact c) = false from Bool.and_false _]
  refine (advance_runs hp).bind ?_
  rintro ((_ | k) | ⟨m, k⟩) e
  · exact .ret (h.set c ⟨ha, fun _ e => nomatch e⟩)
  · refine .ret ?_
    rw [if_neg (by exact id)]
    exact h.set c ⟨fun k' e' => Option.some.inj e' ▸ e k rfl, fun _ e => nomatch e⟩
  · exact .ret (h.set c ⟨ha, fun _ e' => Option.some.inj e' ▸ e⟩)
theorem start_runs (s' : Crs G) (j t) {w : World G} (h : AllFine w.runs) :
    Runs (F := F) (fun r => AllFine r.2.runs) (answer ρ s' (real ρ s) (.start j t) w) := by
  unfold answer
  dsimp only
  refine .ite (fun _ => ?_) fun _ => .ret h
  rw [show ∀ b, (b && (real (F := F) ρ s).exact w.runs.length) = false from Bool.and_false]
  refine (advance_runs (drawn_narrow j)).bind ?_
  rintro (x | _) e
  swap; · exact .ret h
  have party : Stops Good ((scene ρ s' t).party j x) := Ends.mono (party_lo _ j x) fun _ k a ha => by unfold Good; rw [k a ha]; exact e
  refine settle_runs ρ s (fun a ha => (List.mem_append.1 ha).elim (h a) fun ha => ?_) _ (fun _ e => by cases e) ?_
  · rw [List.mem_singleton.1 ha]; exact ⟨fun _ e => (nomatch e), fun _ e => nomatch e⟩
  · split_ifs
    exacts [party, party, Ends.mono (newcomer_lo j _) fun _ k a ha => by unfold Good; rw [k a ha]; exact fun _ => Nat.zero_le _]
theorem parties_runs (x : Op F) {h : Parties G} (e : AllFine h.runs) : Runs (fun r => AllFine r.2.runs) (parties ρ s x h) := by
  cases x with
  | base x =>
    refine Ends.map (P := fun _ => True) ?_ fun _ _ => e
    exact .ite (fun _ => .ask trivial fun _ _ => .ret trivial) fun _ => .ret trivial
  | look => exact .ret e
  | start j t W => exact (start_runs ρ s _ j t (w := ⟨h.runs, [], [], []⟩) e).map fun _ k => k
  | step c r held v y =>
    unfold parties
    dsimp only
    split
    swap; · exact .ret e
    rename_i a hc
    have fa := e a (List.mem_of_getElem? hc)
    split
    swap; · exact .ret e
    rename_i hw
    exact (settle_runs ρ s (w := ⟨h.runs, [], [], []⟩) e c (by exact fa.1) (fa.2 _ hw _)).map fun _ k => k
  | pass c v =>
    unfold parties
    dsimp only
    split
    swap; · exact .ret e
    · rename_i a _
      refine .ite (fun _ => ?_) fun _ => .ret e
      refine Ends.map (P := fun _ => True) ?_ fun r _ => by split_ifs <;> exact e
      show Runs _ ((World.entry ρ s _ a).elim _ _)
      cases ho : World.entry ρ s ⟨h.runs, [], [], []⟩ a with
      | none => exact .ret trivial
      | some o =>
        refine .ask (fun j => ?_) fun _ _ => .ret trivial
        simp only [World.entry, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ho
        obtain ⟨_, -, _, -, rfl⟩ := ho
        dsimp only
        cases hk : (World.run ⟨h.runs, [], [], []⟩ a.dg j).bind (·.kept) with
        | none => exact fun _ => Nat.zero_le _
        | some k =>
          obtain ⟨b, hb, hk⟩ := Option.bind_eq_some_iff.1 hk
          exact (e b (List.mem_of_find?_eq_some hb)).1 k hk

variable {Γ : Suite G}
/-- The rule on the calls of the network: streams are free. -/
def above : Rule Unit (Top F ⊕ Read G) (Two (Top.Reply F) fun _ => Wide.Ans Γ) :=
  ⟨fun _ x => x.elim enters fun _ => True, fun _ x r _ => match x, r with | .inl x, r => gave x r | .inr _, _ => True⟩
theorem streams {Q : Type} {R : Q → Type} (p : Prog Q R α) (h : (x : Q) → Named.Lines F Γ (R x)) (hh : ∀ x, Sure above (fun _ _ => True) (h x) ()) :
    Sure above (fun _ _ => True) (p.via h) () := Same.keeps_via (I := fun _ => True) (fun x _ _ => hh x) p trivial
theorem ground_sure (x) (z : Held Γ) (e : AllFine z.1.runs) : Sure above (fun r _ => AllFine r.2.1.runs) (Named.ground (F := F) ρ s x z) () := by
  have toss (y) : Sure above (fun r _ => AllFine r.2.1.runs) (Named.ground (F := F) ρ s (.inl (.inr (.toss y))) z) () :=
    (Same.keeps_serve (J := fun _ _ => True) (fun _ _ _ _ => .sample fun _ _ => trivial) _ trivial).map fun _ _ _ => e
  rcases x with (x | x) | y
  · unfold Named.ground
    refine Same.map (P := fun r _ => AllFine r.2.runs) ((parties_runs ρ s x e).sure.via fun x _ h => ?_) fun _ _ k => k
    exact .ask h fun _ _ k => .ret k
  · cases x
    case toss y => exact toss y
    all_goals
      refine Same.map (P := fun _ _ => True) (streams _ _ fun _ => ?_) fun _ _ _ => e
      exact .ask trivial fun _ _ _ => .ret trivial
  · exact (Same.sample (P := fun _ _ => True) fun _ _ => trivial).map fun _ _ _ => e
theorem lines_sure (Φ : Wider Γ) (L) (x) (w : Whole Γ) (e : AllFine w.2.2.1.runs) :
    Sure above (fun r _ => AllFine r.2.2.2.1.runs) (Named.lines (F := F) Φ ρ L s x w) () := by
  refine (Same.keeps_serve (J := fun (z : Desk G × Held Γ) _ => AllFine z.2.1.runs) ?_ _ e).map fun _ _ k => k
  rintro (x | y) z ⟨⟩ e
  · exact (Same.keeps_serve (J := fun (z : Held Γ) _ => AllFine z.1.runs) (fun x z _ e => ground_sure ρ s x z e) _ e).map fun _ _ k => k
  · exact .ask trivial fun _ _ _ => .ret e
end Refine.MoulinUnaided.Strict
