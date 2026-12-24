import MoulinHelped.Adaptive.OnBytes.Quantum.Circuits.Statement
import MoulinHelped.Proof.UniformRelay.Twin
/-! # The two relays have one distribution -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Circuits
open Classical Function Shared.Games Common Moulin.Proof
open Quantum (Same)
open MoulinHelped.UniformRelay.Early (kept low kept_hit kept_miss read_early low_bind low_map Tw Only Tw.served Tw.read Tw.assoc mem_of_lookup)
variable {G : Setup} {M α : Type} {RM : M → Type}

def join (H : DrawnStreams) (U : Tab UniformCell.Ans) : Tab Cell.Ans
  | .pub f => U (.pub f) | .own x => U (.own x) | c => H.dlookup c
def Given : Cell → Prop | .dither .. | .wide .. => True | _ => False
theorem join_given {c : Cell} (g : Given c) (H U) : join H U c = H.dlookup c := by cases c <;> first | rfl | exact g.elim
theorem join_pub (H U f v) : update (join H U) (.pub f) (some v) = join H (update U (.pub f) (some v)) := by
  funext c
  by_cases e : c = .pub f
  · subst e; exact (update_self ..).trans (update_self (UniformCell.pub f) (some v) U).symm
  rw [update_of_ne e]
  cases c with
  | pub g => exact (update_of_ne (a := UniformCell.pub g) (fun h => e (by cases h; rfl)) ..).symm
  | own x => exact (update_of_ne (a := UniformCell.own x) (a' := .pub f) (fun h => by cases h) ..).symm
  | dither => rfl
  | wide => rfl
theorem join_own (H U x v) : update (join H U) (.own x) (some v) = join H (update U (.own x) (some v)) := by
  funext c
  by_cases e : c = .own x
  · subst e; exact (update_self ..).trans (update_self (UniformCell.own x) (some v) U).symm
  rw [update_of_ne e]
  cases c with
  | pub g => exact (update_of_ne (a := UniformCell.pub g) (a' := .own x) (fun h => by cases h) ..).symm
  | own y => exact (update_of_ne (a := UniformCell.own y) (fun h => e (by cases h; rfl)) ..).symm
  | dither => rfl
  | wide => rfl
theorem join_new {H : DrawnStreams} (U) {c : Cell} (g : Given c) (v) : update (join H U) c (some v) = join (⟨c, v⟩ :: H) U := by
  funext c'
  by_cases e : c' = c
  · subst e; rw [update_self, join_given g, List.dlookup_cons_eq]
  rw [update_of_ne e]
  cases c' with
  | pub f => rfl
  | own x => rfl
  | dither y r d => exact (List.dlookup_cons_ne H ⟨c, v⟩ e).symm
  | wide n w => exact (List.dlookup_cons_ne H ⟨c, v⟩ e).symm
abbrev Twins (H : DrawnStreams) (P : Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (P' : Prog (M ⊕ UniformCell) (Two RM UniformCell.Ans) α) :=
  Tw Cell.law UniformCell.law join H P P'
def Has (H : DrawnStreams) (x : Cell) : Prop := (H.dlookup x).isSome
theorem tw_streams {x : Cell} (g : Given x) (H) (F : x.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F')
    (h : ∀ v H', Has H' x → (∀ y, Has H y → Has H' y) → Twins H' (F v) (F' (v, H'))) :
    Twins H (.ask (.inr x) F) ((low (streams x H)).bind F') := fun U => by
  cases e : H.dlookup x with
  | some v =>
    rw [kept_hit (T := join H U) (z := x) ((join_given g H U).trans e), streams, e]
    exact h v H (by rw [Has, e]; rfl) (fun _ u => u) U
  | none =>
    rw [kept_miss (T := join H U) (z := x) ((join_given g H U).trans e), streams, e]
    refine .draw _ fun v _ => ?_
    rw [join_new U g v]
    refine h v _ (by rw [Has, List.dlookup_cons_eq]; rfl) (fun y u => ?_) U
    by_cases c : y = x
    · subst c; rw [Has, List.dlookup_cons_eq]; rfl
    · rw [Has, List.dlookup_cons_ne H ⟨x, v⟩ c]; exact u
theorem tw_pub {H f} {F : f.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (h : ∀ v, Twins H (F v) (F' v)) :
    Twins H (.ask (.inr (.pub f)) F) (.ask (.inr (.pub f)) F') := fun U => by
  cases e : U (.pub f) with
  | some v => rw [kept_hit e, kept_hit (T := join H U) (z := Cell.pub f) e]; exact h v U
  | none =>
    rw [kept_miss e, kept_miss (T := join H U) (z := Cell.pub f) e]
    exact .draw _ fun v _ => join_pub H U f v ▸ h v _
theorem tw_own {H x} {F : Stream → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (h : ∀ v, Twins H (F v) (F' v)) :
    Twins H (.ask (.inr (.own x)) F) (.ask (.inr (.own x)) F') := fun U => by
  cases e : U (.own x) with
  | some v => rw [kept_hit e, kept_hit (T := join H U) (z := Cell.own x) e]; exact h v U
  | none =>
    rw [kept_miss e, kept_miss (T := join H U) (z := Cell.own x) e]
    exact .draw _ fun v _ => join_own H U x v ▸ h v _
theorem tw_cell (c : Cell) (H) (F : c.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F')
    (h : ∀ r : c.Ans × DrawnStreams, Twins r.2 (F r.1) (F' r)) : Twins H (.ask (.inr c) F) ((low (cell c H)).bind F') := by
  cases c with
  | pub f => exact tw_pub fun v => h (v, H)
  | own x => exact tw_own fun v => h (v, H)
  | dither y r d => exact tw_streams (x := .dither y r d) trivial H F F' fun v H' _ _ => h (v, H')
  | wide n w => exact tw_streams (x := .wide n w) trivial H F F' fun v H' _ _ => h (v, H')
def Ready (H : DrawnStreams) (c : Cell) : Prop := Given c → Has H c
theorem tw_read {H} (c : Cell) (F : c.Ans → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F') (ok : Ready H c)
    (h : ∀ v, Twins H (F v) (F' v)) : Twins H (.ask (.inr c) F) ((low (read H c)).bind F') := by
  cases c with
  | pub f => exact tw_pub h
  | own x => exact tw_own h
  | dither y r d =>
    intro U
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (ok trivial)
    rw [kept_hit (T := join H U) (z := Cell.dither y r d) e, read, e]
    exact h v U
  | wide n w =>
    intro U
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (ok trivial)
    rw [kept_hit (T := join H U) (z := Cell.wide n w) e, read, e]
    exact h v U
theorem tw_fill {P : Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} : ∀ (l : List Cell) (H), (∀ x ∈ l, Given x) →
    (∀ H', (∀ x ∈ l, Has H' x) → (∀ y, Has H y → Has H' y) → Twins H' P (F' H')) → Twins H P ((low (fill l H)).bind F')
  | [], H, _, h => h H nofun fun _ u => u
  | x :: l, H, g, h => fun U => by
    refine (read_early x P _).trans ?_
    rw [show fill (x :: l) H = (streams x H).bind fun r => fill l r.2 from rfl, low_bind]
    exact tw_streams (g x List.mem_cons_self) H _ _ (fun v H' a b => tw_fill l H' (fun y m => g y (List.mem_cons_of_mem _ m)) fun H'' a' b' =>
      h H'' (List.forall_mem_cons.2 ⟨b' x a, a'⟩) fun y u => b' y (b y u)) U

def Full (s : HiddenStore G) (H : DrawnStreams) : Prop := ∀ x ∈ due s, Has H x
theorem due_given (s : HiddenStore G) : ∀ x ∈ due s, Given x := fun x m => by
  obtain ⟨⟨p, y, j⟩, -, e⟩ := List.mem_filterMap.1 m
  cases y <;> cases e <;> trivial
theorem own_ready {s : HiddenStore G} {H} (h : Full s H) (x : Place) : Only (Ready H) (s.own x) := by
  unfold HiddenStore.own
  split
  · exact ⟨False.elim, fun _ => trivial⟩
  · next y r d j e => exact ⟨fun _ => h _ (List.mem_filterMap.2 ⟨(x, .dither y r d, j), mem_of_lookup e, rfl⟩), fun _ => trivial⟩
  · next c v j e => exact ⟨fun _ => h _ (List.mem_filterMap.2 ⟨(x, .wide c v, j), mem_of_lookup e, rfl⟩), fun _ => trivial⟩
  · exact ⟨False.elim, fun _ => trivial⟩
  · exact ⟨False.elim, fun _ => trivial⟩
theorem ask_ready {s : HiddenStore G} {H} (h : Full s H) (f : Fun) : Only (Ready H) (s.ask f) := by
  cases f with
  | g w y =>
    dsimp only [HiddenStore.ask]
    split
    · exact own_ready h _
    · split
      exacts [own_ready h _, ⟨False.elim, fun _ => trivial⟩]
  | prf key w y =>
    dsimp only [HiddenStore.ask]
    split
    exacts [own_ready h _, ⟨False.elim, fun _ => trivial⟩]
  | hash y => exact ⟨False.elim, fun _ => trivial⟩
variable (k : Kit G)
theorem tw_answer (x : SecretCall G) {s H} (h : Full s H) (F : x.Reply × HiddenStore G → Prog (M ⊕ Cell) (Two RM Cell.Ans) α) (F')
    (u : ∀ r s H, Full s H → Twins H (F (r, s)) (F' (r, s, H))) :
    Twins H ((low (s.answer k x)).bind F) ((low (answer k x (s, H))).bind F') := by
  by_cases e : ∃ f, x = .ask f
  · obtain ⟨f, rfl⟩ := e
    rw [answer, HiddenStore.answer, low_map, low_map]
    exact Tw.read tw_read _ (ask_ready h f) fun r => u r s H h
  · have e' : answer k x (s, H) = ((s.answer k x).serve cell H).bind fun y =>
        (fill (due y.1.2) y.2).bind fun H' => .ret (y.1.1, y.1.2, H') := by
      cases x <;> first | rfl | exact (e ⟨_, rfl⟩).elim
    rw [e', low_bind]
    refine Tw.served tw_cell _ (fun r => ?_) H
    rw [low_bind]
    exact tw_fill _ _ (due_given _) fun H' a _ => u _ _ H' a
theorem tw_up {β : Type} {H} (q : Prog M RM β) {F : β → Prog (M ⊕ Cell) (Two RM Cell.Ans) α} {F'} (h : ∀ b, Twins H (F b) (F' b)) :
    Twins H ((q.via fun y => .ask (.inl y) .ret).bind F) ((q.via fun y => .ask (.inl y) .ret).bind F') := by
  induction q with
  | ret b => exact h b
  | draw p f ih => exact fun U => .draw p fun b _ => ih b U
  | ask y f ih => exact fun U => .ask y fun r => ih r U
theorem map_then {Q β γ δ : Type} {R : Q → Type} (f : β → γ) (p : Prog Q R β) (g : γ → Prog Q R δ) :
    (f <$> p).bind g = p.bind fun b => g (f b) := Law.bind_assoc ..
theorem tw_run (p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) α) : ∀ s H o, Full s H →
    Twins H ((p.serve (relay k α).host (s, o)).bind fun r => .ret r.1) ((p.serve (evenRelay k α).host ((s, H), o)).bind fun r => .ret r.1) := by
  induction p with
  | ret a => exact fun s H o _ U => .refl _
  | draw q f ih => exact fun s H o h U => .draw q fun b _ => ih b s H o h U
  | ask x f ih =>
    intro s H o h
    refine Tw.assoc ?_
    rcases x with x | x <;> dsimp only [relay, evenRelay] <;> rw [map_then, map_then]
    · exact tw_up _ fun r => ih r.1 s H r.2 h
    · exact tw_answer k x h _ _ fun r s H h => ih r s H o h
theorem twin : SameLaw := fun G k α B => by
  have e : join [] (fun _ => none) = fun _ => none := funext fun c => by cases c <;> rfl
  refine .draw _ fun x _ => ?_
  have := tw_run k (B fun h => (k.K.gen (x h)).1) { seeds := x } [] ([], []) nofun fun _ => none
  rw [e] at this
  exact this
end MoulinHelped.Adaptive.OnBytes.Circuits
