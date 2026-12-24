import Moulin.Proof.Majority.Link.ComCoin
import MoulinUnaided.Proof.Whole.Channels.AfterFits
open Moulin.Engine MoulinUnaided.Box MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.CheckLayer (Inner ran more Waits padded simulated Shape Only simSide)
variable {G : Box.Setup} {τ Q : Type} {R : Q → Type} {s s' : Box.State G} {S : List (Finset (Box.Party G))}

def Busy (st : Stage G) : Prop := more st ≠ 0 ∨ Waits st
def Seated (S : List (Finset (Box.Party G))) (s : Box.State G) : Prop :=
  s.runs.map (·.parties) = S ∧ ∀ r j, Busy (s.place r j).stage → j ∈ S.getD r ∅
def Seats (h : CheckLayer.Inner G τ R) : Prop :=
  ∀ x w S, Seated S (h.get w) → Yields (fun o => Seated (ran x o.1 S) (h.get o.2)) (h.answer x w)
def spare (s : Box.State G) : ℕ := 2 * (G.R - s.made) + (G.B - s.batches) + 2 * (G.Rh - s.reshares)
def Less (a b : Stage G) : Prop := more a ≤ more b ∧ (Waits a → Waits b ∨ more a < more b)
theorem Less.busy {a b : Stage G} (h : Less a b) (n : Busy a) : Busy b := by
  have := h.1
  rcases n with n | n
  exacts [.inl (by omega), (h.2 n).elim .inr fun _ => .inl (by omega)]
theorem Less.trans {a b c : Stage G} (h : Less a b) (h' : Less b c) : Less a c :=
  ⟨h.1.trans h'.1, fun w => (h.2 w).elim (fun w => (h'.2 w).imp_right h.1.trans_lt) fun l => .inr (l.trans_le h'.1)⟩
def Sits (s s' : Box.State G) : Prop :=
  s'.runs = s.runs ∧ spare s' = spare s ∧ ∀ r j, Less (s'.place r j).stage (s.place r j).stage
def Starts (P : Finset (Box.Party G)) (s s' : Box.State G) : Prop := ∃ u ρ n, u.parties = P ∧ P ⊆ G.on ρ ∧ s'.runs = s.runs ++ [u] ∧
  spare s' + n ≤ spare s ∧ (∀ r ≠ s.runs.length, s'.place r = s.place r) ∧
  ∀ j, more (s'.place s.runs.length j).stage ≤ n ∧ (Busy (s'.place s.runs.length j).stage → j ∈ P)
def Grew {T : Type} (P : Finset (Box.Party G)) : Option T → Box.State G → Box.State G → Prop | some _ => Starts P | none => Sits
def Moved : (x : Join.Ask G) → PadLayer.Reply x → Box.State G → Box.State G → Prop | .gate _ a .., m => Grew a.t.old m | _, _ => Sits
def Moves (h : CheckLayer.Inner G τ R) : Prop := ∀ x w, Yields (fun o => Moved x o.1 (h.get w) (h.get o.2)) (h.answer x w)
theorem sits_of (h1 : s'.runs = s.runs) (h2 : s'.place = s.place) (h3 : spare s' = spare s := by rfl) : Sits s s' :=
  ⟨h1, h3, fun _ _ => by rw [h2]; exact ⟨le_rfl, .inl⟩⟩
theorem sits_refl (s : Box.State G) : Sits s s := sits_of rfl rfl
theorem Sits.trans {s'' : Box.State G} (h : Sits s s') (h' : Sits s' s'') : Sits s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun r j => (h'.2.2 r j).trans (h.2.2 r j)⟩
theorem Sits.seated (h : Sits s s') (e : Seated S s) : Seated S s' :=
  ⟨h.1 ▸ e.1, fun r j n => e.2 r j ((h.2.2 r j).busy n)⟩
theorem Starts.seated {P} (h : Starts P s s') (e : Seated S s) : Seated (S ++ [P]) s' := by
  obtain ⟨u, _, _, rfl, -, h1, -, h2, h3⟩ := h
  have len : S.length = s.runs.length := by rw [← e.1, List.length_map]
  refine ⟨by simp only [h1, List.map_append, e.1, List.map_singleton], fun r j n => ?_⟩
  by_cases c : r = s.runs.length
  · subst c
    rw [← len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    exact (h3 j).2 (len ▸ n)
  · rw [h2 r c] at n
    have := e.2 r j n
    by_cases l : r < S.length
    · rwa [List.getD_append _ _ _ _ l]
    · rw [List.getD_eq_default _ _ (not_lt.1 l)] at this; cases this
theorem Moves.seats {h : CheckLayer.Inner G τ R} (hm : Moves h) : Seats h := fun x w S e => (hm x w).mono fun ⟨m, _⟩ q => by
  rcases x with _ | _ | _
  iterate 2 exact Sits.seated q e
  cases m
  exacts [Sits.seated q e, Starts.seated q e]
theorem seated_init : Seated [] (State.init : Box.State G) := ⟨rfl, fun _ _ n => (n.elim (· rfl) id).elim⟩
theorem shape_sits {r j a} (h : Shape s s' r j a) (l : Less a.stage (s.place r j).stage) : Sits s s' :=
  ⟨h.runs, by rw [spare, spare, h.made, h.batches, h.hands], fun r' j' =>
    if e : (r', j') = (r, j) then by cases e; rw [h.self]; exact l else by rw [h.other e]; exact ⟨le_rfl, .inl⟩⟩
theorem went_sits {r j p o} (h : Went s r j p o) : ∀ z ∈ o, Sits s z.2 := fun z hz => by
  obtain ⟨a, b, -, c⟩ := h z hz
  refine shape_sits b ?_
  split_ifs at c
  exacts [⟨c.2.le, fun _ => .inr c.2⟩, ⟨c.2, fun w => (c.1 w).elim⟩]
def Within : Call G → Prop | .keygen _ | .batch .. | .reshare .. => False | _ => True
theorem up_sits (x : Call G) (hx : Within x) (s : Box.State G) : Yields (fun o => Sits s o.2) (Box.answer x s) := by
  have wave {c f} (h : ∀ u b, Yields (fun o => ∀ z ∈ o, Sits s z.2) (f u b)) : Yields (fun o => Sits s o.2) (s.inRequest c f) := by
    unfold State.inRequest
    cases s.requests[c]?
    exacts [sits_refl s, yields_inRun (sits_refl s) fun u _ => h u _]
  cases x with
  | ora z => exact .map (.all fun _ => sits_refl s)
  | look => exact sits_refl s
  | toss ρ v => exact .ite (fun _ => .map (.all fun _ => sits_of rfl rfl)) fun _ => sits_refl s
  | net r j y =>
    by_cases hy : ∃ l, y = .coms l
    · obtain ⟨l, rfl⟩ := hy
      rcases up_third (r := r) (j := j) l s with ⟨h, -⟩ | ⟨u, -, L, y, σ, k, ha, -, h⟩
      · rw [h]; exact sits_refl s
      · have := h σ
        rw [← ha, put_self] at this
        rw [this]
        exact shape_sits (a := ⟨.coms l :: L, .opens y l k⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by rw [ha]; exact ⟨le_rfl, False.elim⟩)
    · exact yields_inRun (sits_refl s) fun u _ => (went_step u y fun l e => hy ⟨l, e⟩).mono fun o => went_sits
  | relay r j L => exact yields_inRun (sits_refl s) fun u _ => (went_follow u L).mono fun o => went_sits
  | turn c y =>
    refine wave fun u b => ?_
    unfold State.turn
    dsimp only
    split
    · refine .any fun _ => .pure ?_
      split_ifs <;> rintro _ ⟨⟩ <;> exact sits_of rfl rfl
    all_goals refine .pure ?_; rintro _ ⟨⟩
    all_goals exact sits_of rfl rfl
  | unpad c =>
    refine wave fun u b => .pure ?_
    unfold State.unpad
    split <;> (try split_ifs) <;> rintro _ ⟨⟩ <;> exact sits_of rfl rfl
  | _ => exact hx.elim
theorem idle_calm : ¬ Busy (.idle : Stage G) := fun n => n.elim (· rfl) id
theorem starts_start {u f st ρ n} (h1 : s'.runs = s.runs) (h2 : s'.place = s.place) (hρ : u.parties ⊆ G.on ρ)
    (l : spare s' + n ≤ spare s) (hs : ∀ j, more (st j) ≤ n ∧ (Busy (st j) → j ∈ u.parties)) :
    Starts u.parties s (s'.start u f st).2 := by
  refine ⟨u, ρ, n, rfl, hρ, by simp only [State.start, h1], l, fun r c => by simp only [State.start, h1, h2, update_of_ne c],
    fun j => ?_⟩
  simp only [State.start, h1, update_self]
  split_ifs
  exacts [⟨Nat.zero_le _, fun b => (idle_calm b).elim⟩, hs j]
theorem starts_made {ρ rid fair held own two} (l : s.made < G.R) : Starts (G.on ρ) s (s.addKeygen ρ rid fair held own two).2 :=
  starts_start (u := .keygen s.made ρ rid) (n := 2) rfl rfl subset_rfl (by simp only [spare, State.keep]; omega) fun j => by
    split_ifs with m
    exacts [⟨le_rfl, fun _ => m⟩, ⟨Nat.zero_le _, fun b => (idle_calm b).elim⟩]
theorem starts_batch {P key A π π' own three} (l : s.batches < G.B ∧ s.Takes P key) :
    Starts P s (s.addBatch P key A π π' own three).2 :=
  starts_start (u := .batch P key) (n := 1) rfl rfl l.2.1 (by simp only [spare]; omega) fun j => by
    split_ifs with m
    exacts [⟨le_rfl, fun _ => m⟩, ⟨Nat.zero_le _, fun b => (idle_calm b).elim⟩]
theorem starts_hand {P key ρ rid fair π held own two} (l : s.reshares < G.Rh ∧ s.Takes P key) :
    Starts P s (s.addReshare P key ρ rid fair π held own two).2 :=
  starts_start (u := .reshare P key ρ rid) (n := 2) rfl rfl l.2.1 (by simp only [spare, State.keep]; omega) fun j => by
    split_ifs with m
    exacts [⟨le_rfl, fun _ => m⟩, ⟨Nat.zero_le _, fun b => (b.elim (· rfl) id).elim⟩, ⟨Nat.zero_le _, fun b => (idle_calm b).elim⟩]
theorem takes_of_batch {P key nb y x} (e : s.canBatch P key nb y = some x) : s.batches < G.B ∧ s.Takes P key := by
  simp only [State.canBatch, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, -, _, -, e, -⟩ := e; exact ⟨e.1, e.2.1⟩
theorem takes_of_hand {P key N x} (e : s.canReshare P key N = some x) : s.reshares < G.Rh ∧ s.Takes P key := by
  simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e
  obtain ⟨_, -, _, -, e, -⟩ := e; exact ⟨e.1, e.2.1⟩
theorem up_gate (s : Box.State G) : (∀ N, Yields (fun o => Grew (G.on N.ρ) o.1 s o.2) (Box.answer (.keygen N) s)) ∧
    (∀ P key nb x, Yields (fun o => Grew P o.1 s o.2) (Box.answer (.batch P key nb x) s)) ∧
    ∀ P key N, Yields (fun o => Grew P o.1 s o.2) (Box.answer (.reshare P key N) s) := by
  refine ⟨fun N => ?_, fun P key nb x => ?_, fun P key N => ?_⟩ <;> rw [Box.answer] <;> split
  · next e => exact .any fun _ => .any fun _ => starts_made (lt_of_make e)
  · exact sits_refl s
  · next e => exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => starts_batch (takes_of_batch e)
  · exact sits_refl s
  · next e => exact .any fun _ => .any fun _ => .any fun _ => starts_hand (takes_of_hand e)
  · exact sits_refl s
theorem sim_gate (m : Sim G) : (∀ N, Yields (fun o => Grew (G.on N.ρ) o.1 m.s o.2.s) (Sim.answer (.keygen N) m)) ∧
    (∀ P key nb x, Yields (fun o => Grew P o.1 m.s o.2.s) (Sim.answer (.batch P key nb x) m)) ∧
    ∀ P key N, Yields (fun o => Grew P o.1 m.s o.2.s) (Sim.answer (.reshare P key N) m) := by
  refine ⟨fun N => ?_, fun P key nb x => ?_, fun P key N => ?_⟩
  · show Yields _ (m.make N)
    unfold Sim.make; split
    · next e => exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => starts_made (two := 0) (lt_of_make e)
    · exact sits_refl m.s
  · show Yields _ (m.batch P key nb x)
    unfold Sim.batch; split
    · next e => exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => starts_batch (π := 0) (takes_of_batch e)
    · exact sits_refl m.s
  · show Yields _ (m.reshare P key N)
    unfold Sim.reshare; split
    · next e => exact .any fun _ => .any fun _ => .any fun _ => starts_hand (π := 0) (two := 0) (takes_of_hand e)
    · exact sits_refl m.s
theorem within_outer {x : Call G} (h : Outer x) : Within x := by cases x <;> trivial

theorem moves_padded : Moves (CheckLayer.padded (G := G)) := fun x z => by
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · have q := up_sits x (within_outer h) z.w.1
    cases x with
    | unpad c => exact sits_refl _
    | net r j y => exact Yields.bind (P := fun o => Sits z.w.1 o.2.1) (.map q) fun o e => pad_state z (P := Sits z.w.1) e
    | turn c y => exact Yields.bind (P := fun o => Sits z.w.1 o.2.1) (.map q) fun o e => pad_state z (P := Sits z.w.1) e
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact .map (.map q)
  · exact .map (.ite (fun _ => fun _ => sits_refl _) fun _ => sits_refl _)
  · have q : Yields (fun o => Grew a.t.old o.1 (synced z.w) o.2) ((Join.translate (.gate rid a u out)).serve Box.answer (synced z.w)) := by
      simp only [Join.translate, Task.old]
      cases a.t.kind <;> dsimp only <;> (try split_ifs) <;> (try exact sits_refl _) <;> rw [CheckLayer.serve_call]
      exacts [(up_gate _).1 (named a u _ rid _), (up_gate _).2.1 .., (up_gate _).2.2 ..]
    exact Yields.bind (P := fun o => Grew a.t.old o.1 z.w.1 o.2.1) (.map (q.mono fun | (none, _), e => e | (some _, _), e => e))
      fun | (none, _), e => .pure (by exact e) | (some _, _), e => fun _ => .pure (by exact e)

theorem sim_sits (x : Call G) (m : Sim G) (hx : Within x) : Yields (fun o => Sits m.s o.2.s) (Sim.answer x m) := by
  have play (x : Call G) (hx : Within x) {m' : Sim G} (h : Sits m.s m'.s) : Yields (fun o => Sits m.s o.2.s) (m'.play x) :=
    .play ((up_sits x hx m'.s).mono fun _ e => h.trans e)
  cases x with
  | keygen | batch | reshare => exact hx.elim
  | net r j y =>
    refine Yields.bind (P := fun m' => Sits m.s m'.s) ?_ fun m' e => play _ hx e
    unfold Sim.before
    cases m.s.runs[r]? with
    | none => exact sits_refl _
    | some u =>
      refine .ite (fun _ => ?_) fun _ => sits_refl _
      split
      · exact sits_refl _
      · exact sits_refl _
      · next e =>
        exact .ite (fun _ => sits_refl _) fun _ => .map (.all fun _ =>
          shape_sits (s := m.s) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by rw [e]; exact ⟨le_rfl, .inl⟩))
      · exact sits_refl _
  | turn c y =>
    unfold Sim.answer Sim.judged
    dsimp only
    split
    exacts [.map (.all fun _ => sits_of rfl rfl), play _ hx (sits_refl _)]
  | unpad c =>
    unfold Sim.answer Sim.judged
    dsimp only
    split
    · refine .ite (fun _ => Yields.bind (P := fun m' => Sits m.s m'.s) ?_ fun m' e => play _ hx e) fun _ => sits_refl _
      unfold Sim.aim
      dsimp only
      split
      exacts [.map (.all fun _ => sits_of rfl rfl), .map (.all fun _ => sits_of rfl rfl), .map (.all fun _ => sits_of rfl rfl),
        sits_refl _]
    · exact play _ hx (sits_refl _)
  | _ => exact play _ hx (sits_refl _)
def Ungated : Join.Ask G ⊕ Empty → Prop | .inl (.gate ..) => False | _ => True
theorem only_unpads (L : Box.Seen G) (l : List ℕ) : Only Ungated (unpads L l) := by
  induction l with
  | nil => trivial
  | cons c l ih => exact ⟨trivial, fun _ => ih.bind fun _ => trivial⟩
theorem only_cover (x : Call G) (m k) : Only Ungated (PadLayer.cover x m k) := by
  have mask (y j r L l) : Only Ungated (PadLayer.mask y j r L l k) := by
    unfold PadLayer.mask
    refine Only.bind (f := fun _ => .ret _) ?_ fun _ => trivial
    split_ifs
    exacts [(only_unpads _ _).bind fun _ => trivial, fun _ => trivial]
  refine Only.bind ⟨trivial, fun _ => trivial⟩ fun v => ?_
  split
  · split_ifs
    exacts [mask .., mask .., trivial]
  · trivial
theorem side_sits {γ : Type} {p : Below G γ} (hp : Only Ungated p) (m : Sim G) :
    Yields (fun o => Sits m.s o.2.s) (p.serve simSide m) :=
  Only.serve (Rel := fun m m' : Sim G => Sits m.s m'.s) (fun _ => sits_refl _) (fun _ _ _ => Sits.trans) (h := simSide)
    (fun | .inl y, m, e => Only.serve (Rel := fun m m' : Sim G => Sits m.s m'.s) (fun _ => sits_refl _) (fun _ _ _ => Sits.trans)
            sim_sits (by
              rcases y with ⟨y, h⟩ | _ | _
              exacts [⟨within_outer h, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, e.elim]) m) hp m
theorem moves_simulated : Moves (simulated (G := G)) := fun x z => by
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · refine .map ((side_sits ?_ z.2).mono fun o q => q)
    cases x with
    | unpad c => trivial
    | net r j y => exact ⟨trivial, fun _ => only_cover _ _ _⟩
    | turn c y => exact ⟨trivial, fun _ => only_cover _ _ _⟩
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact ⟨trivial, fun _ => trivial⟩
  · exact .map ((side_sits (p := PadLayer.host (.coin ρ v) z.1) ⟨trivial, fun _ => trivial⟩ z.2).mono fun o q => q)
  · refine .map (Yields.bind (p := (Join.translate (.gate rid a u out)).serve Sim.answer z.2)
      (P := fun o => Grew a.t.old o.1 z.2.s o.2.s) ?_
      fun | (none, _), e => .pure (by exact e) | (some _, _), e => fun _ => .pure (by exact e))
    simp only [Join.translate, Task.old]
    cases a.t.kind <;> dsimp only <;> (try split_ifs) <;> (try exact sits_refl _) <;> rw [CheckLayer.serve_call]
    exacts [(sim_gate _).1 (named a u _ rid _), (sim_gate _).2.1 .., (sim_gate _).2.2 ..]
end MoulinUnaided.Whole.CheckKeys
