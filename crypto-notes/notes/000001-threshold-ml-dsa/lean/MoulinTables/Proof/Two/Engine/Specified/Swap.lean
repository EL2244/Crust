import MoulinTables.Statement.Two.Engine.Specified
import MoulinTables.Proof.Two.Engine.Runs.ToRuns
import MoulinTables.Proof.Engine.Opened.StepMemory
import MoulinTables.Proof.Engine.Opened.StepFed

/-! # The game above the layer is the game on the functionality with the layer inside the adversary, in two rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Two.Run.Carry
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Common.Prog
open Opened (Build first opened late host)
open Opened.Step
open MoulinCores.Run.Swap (lift aside_serve)
open Swap (hosting barePorts Bridge play_eq play_passing serve_port serve_hashed port_map turn_hash turn_key turn_collect turn_commit turn_late turn_fixed)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α : Type}

/-! ## The key stays -/
theorem step_keeps (C D : Finset p.Party) (N : ℕ) (x : Two.Call p) (hx : x ≠ .key) (B : Book p) :
    Leaves (fun r => r.2.key = B.key ∧ r.2.keyed = B.keyed) (Book.step C D N x B) := by
  unfold Book.step
  split
  · cases x <;> simp only [Book.act, Option.elim]
    all_goals repeat' first
      | exact ⟨rfl, rfl⟩
      | split
      | exact leaves_map _ fun _ => ⟨rfl, rfl⟩
      | refine leaves_seq _ fun _ => ?_
      | dsimp only
  · cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hx
theorem still_keeps (C D : Finset p.Party) (N : ℕ) (x : Two.Call p) (hx : x ≠ .key) (B : Book p) :
    (still C D N B x).key = B.key ∧ (still C D N B x).keyed = B.keyed := by
  have := step_keeps C D N x hx B
  unfold still
  split
  · rename_i e; rw [e] at this; exact this
  · exact ⟨rfl, rfl⟩
theorem fold_keeps (D : Finset p.Party) (N : ℕ) (j) (l : List Item) (B : Book p) :
    (l.foldl (fun B y => still C D N B (.hold j y)) B).key = B.key ∧ (l.foldl (fun B y => still C D N B (.hold j y)) B).keyed = B.keyed := by
  induction l generalizing B with
  | nil => exact ⟨rfl, rfl⟩
  | cons y l ih => exact ⟨(ih _).1.trans (still_keeps C D N (.hold j y) nofun B).1, (ih _).2.trans (still_keeps C D N (.hold j y) nofun B).2⟩
/-- A key that stands has been drawn. -/
def Drawn (h : F.Home) : Prop := h.desk.book.key ≠ none → h.desk.book.keyed
/-- The memory once parties may start. -/
def entry (h : F.Home) : F.Home := { h with fixed := True }
variable (F C C') in
def memory : Memory (F.setting C C') F.Home where
  fixed h := h.fixed
  ready h := h.desk.book.key ≠ none
  drew j g h := if g.isSome then { h with salts := update h.salts j (h.salts j + 1) } else h
  began j x b h := match b, x with
    | some b, .inl o => { h with runs := update h.runs j (update (h.runs j) (h.salts j) (some (b, o))) }
    | _, _ => h
  fix := entry
  drew_keeps _ _ _ := by split <;> exact ⟨Iff.rfl, Iff.rfl⟩
  began_keeps _ _ _ _ := by split <;> exact ⟨Iff.rfl, Iff.rfl⟩
  fix_keeps _ := ⟨trivial, Iff.rfl⟩
  drew_none _ _ := rfl
  began_none _ x _ := by cases x <;> rfl

variable [Draws] (N : ℕ)
section Plain
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B) (key : Key) (υ υ' : F.Dg → F.Rounds) (h : F.Home)
/-- The moves that do not go through the layer. -/
def Plain : F.Turn C C' Z → Prop | .fix _ | .read _ | .draw _ | .start .. | .engine _ => False | _ => True
theorem turn_entry (x : F.Turn C C' Z) (hx : Plain x) : turnBy N E key υ' x (entry h) = (fun r => (r.1, entry r.2)) <$> turnBy N E key υ x h := by
  rcases x with z | ⟨a, b, e⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ρ⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z <;> try exact hx.elim
  · simp only [turnBy, Functor.map_map]
  · simp only [turnBy, entry]
    rw [apply_ite (Functor.map _), apply_ite (Functor.map _)]
    simp only [map_bind]
    rfl
  · simp only [turnBy, entry]
    cases h.runs j n with
    | none => rfl
    | some r => simp only [Option.elim, Functor.map_map]; congr 1; funext o; cases o <;> rfl
  · simp only [turnBy, entry]
    rw [apply_ite (Functor.map _)]
    simp only [map_bind]
    rfl
  · simp only [turnBy, entry, map_pure]
    refine congrArg pure ?_
    by_cases c : ∃ a ∈ h.desk.sentAt j n i, k = (h.mine j).keys a true
    · simp only [if_pos c]; exact if_pos c
    · simp only [if_neg c]; exact if_neg c
  · simp only [turnBy, entry]
    rw [apply_ite (Functor.map _), map_bind]
    refine ite_congr rfl (fun _ => congrArg _ (funext fun r => ?_)) fun _ => rfl
    split
    · simp only [map_bind, Functor.map_map]
    · rfl
theorem turn_book (x : F.Turn C C' Z) (hx : Plain x) (d : Drawn h) :
    Leaves (fun r => Drawn r.2 ∧ (h.desk.book.key ≠ none → r.2.desk.book.key ≠ none)) (turnBy N E key υ x h) := by
  have same {h' : F.Home} (e : h'.desk.book.key = h.desk.book.key ∧ h'.desk.book.keyed = h.desk.book.keyed) :
      Drawn h' ∧ (h.desk.book.key ≠ none → h'.desk.book.key ≠ none) := ⟨fun a => e.2 ▸ d (e.1 ▸ a), fun a => e.1 ▸ a⟩
  rcases x with z | ⟨a, b, e⟩ | k | rid | j | ⟨j, x⟩ | ⟨j, n, ρ⟩ | ⟨j, a⟩ | ⟨j, n, i, k⟩ | x | z <;> try exact hx.elim
  all_goals simp only [turnBy]
  · exact leaves_map _ fun _ => same ⟨rfl, rfl⟩
  · split
    · exact same ⟨rfl, rfl⟩
    · rename_i n
      split
      exacts [leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨fun _ => trivial, fun a => absurd (d a) n⟩, ⟨fun _ => trivial, fun a => absurd (d a) n⟩]
  · cases h.runs j n with
    | none => exact same ⟨rfl, rfl⟩
    | some r => exact leaves_map _ fun o => by cases o; exacts [same ⟨rfl, rfl⟩, same (fold_keeps ..)]
  · split
    · exact leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => same (by dsimp only; split <;> exact ⟨rfl, rfl⟩)
    · exact same ⟨rfl, rfl⟩
  · show Drawn _ ∧ _
    split
    exacts [same (still_keeps _ _ _ (.reclaim j n i) nofun _), same ⟨rfl, rfl⟩]
  · split
    · rename_i l
      have note (B r) : (h.desk.note (fun _ => {}) B x r).1.book = B := by unfold Desk.note; split <;> rfl
      refine leaves_bind (leaves_served (step_keeps C C'.1 N x (by rintro rfl; exact l.1) _) _ _) fun r e => ?_
      split
      · exact leaves_seq _ fun _ => leaves_map _ fun _ => same (by dsimp only; rw [note]; exact e)
      · exact same (by dsimp only; rw [note]; exact e)
    · exact same ⟨rfl, rfl⟩
end Plain

variable {V : Build (F.setting C C')} (X : F.Rules C C') (key : Key) (υ υ' : F.Dg → F.Rounds) (k : (F.setting C C').Table)
  (f : V.P.Dg → V.S.short.Fn) (g : V.S.long.Streams)
/-- The table with the pieces `υ`. -/
def table (rid : F.Dg) : F.Streams := withRounds (k.src rid) (υ rid)
/-- A call of the layer as a move is a call of the functionality. -/
theorem moves_eq (l : Opened.Late (F.setting C C')) (h : F.Home) (o : (memory F C C').ok l h) :
    (moves k l).serve (hosting N (barePorts F C C') key υ) h = (fun a => (a, (memory F C C').upd l a h)) <$> port (plain (table υ k) l) := by
  have one (x) : (toRuns (.inr x)).serve (hosting N (barePorts F C C') key υ) h = turnBy N (barePorts F C C') key υ x h := serve_call ..
  rcases l with ((_ | j | ⟨j, x, _⟩ | _ | _ | _) | z) | _ | rid
  · cases o
  · exact (one (.draw j)).trans (if_neg o.2)
  · refine ((one (.start j x)).trans (if_pos o)).trans (congrArg (· <$> port (call (R := Both.Ans _) (.inl (.start j x ())))) (funext fun b => ?_))
    cases b <;> cases x <;> rfl
  · rfl
  · cases o
  · cases o
  · cases z <;> first | rfl | cases o
  · exact (one (.fix k)).trans (if_neg o)
  · refine (serve_map ..).trans ?_
    rw [one]; simp only [turnBy, if_pos (show h.fixed ∧ h.desk.book.key ≠ none from o)]; rfl
/-- The layer of this build. -/
abbrev layer := lay V.T X.profile V.I matching V.O.opens V.O.simulator f g
/-- The moves of the adversary, with the private oracles in the state. -/
def relay : (c : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays}) → Full V.S V.O.simulator →
    F.RunPlayer C C' (Two (fun _ => Out) (fun x => x.1.Reply (p.Party → F.Mac) Build.Post.Ans) c × Full V.S V.O.simulator)
  | .inl z, s => (·, s) <$> toRuns (.inl z)
  | .inr ⟨.hash z, _⟩, s => (·, s) <$> toRuns (.inr (.hash z))
  | .inr ⟨.key a b e, _⟩, s => (·, s) <$> toRuns (.inr (.key a b e))
  | .inr ⟨.collect j n ρ, _⟩, s => (·, s) <$> toRuns (.inr (.collect j n ρ))
  | .inr ⟨.commit j a, _⟩, s => (·, s) <$> toRuns (.inr (.commit j a))
  | .inr ⟨.show j n i y, _⟩, s => (·, s) <$> toRuns (.inr (.show j n i y))
  | .inr ⟨.late x, _⟩, s => (·, s) <$> toRuns (.inr (.late x))
  | .inr ⟨.draw j, _⟩, s => (layer X f g (.inl (.inr (.draw j (V.beside j)))) s).via (moves k)
  | .inr ⟨.start j x, _⟩, s => (layer X f g (.inl (.inr (.run (.start j x ())))) s).via (moves k)
  | .inr ⟨.engine z, _⟩, s => (layer X f g z.call s).via (moves k)
theorem carried_eq (P : KeyedPlayer V α) : carried X P = sample (unif (F.setting C C').Table) >>= fun k => sample (first V.S V.O.simulator) >>= fun u =>
    Prod.fst <$> P.serve (relay X k u.1 u.2.1) (u.2.2.1, u.2.2.2, fun _ => none) := by
  refine congrArg _ (funext fun k => congrArg _ (funext fun u => ?_))
  dsimp only
  rw [aside, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine fst_abs (fun v : Opened.State V.S V.O.simulator × _ => (v.1.1, v.1.2, v.2)) ?_ P (u.2.2, fun _ => none)
  · rintro (z | ⟨z | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hx⟩) v <;> try exact hx.elim
    all_goals first
      | (simp only [serve_map, keeps_left, Functor.map_map, relay]; done)
      | (rw [keeps_via _ (moves k) (fun _ => rfl) fun _ => rfl, host_keeps]; simp only [via_map, Functor.map_map, relay]; exact id_map _)

/-- The layer below the game. -/
def below (c : V.Call) (s : Full V.S V.O.simulator) := (layer X f g c s).via (plain (table υ k))
/-- The invariant. -/
def Inv (h : F.Home) (s : Full V.S V.O.simulator) : Prop := (memory F C C').Holds h s ∧ Drawn h
/-- The move that a call of the adversary stands for. -/
def embed : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → Bytes ⊕ F.Turn C C' V.Post := Sum.map id (·.1)
/-- The host of the game on keys. -/
def upper : (c : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays}) → F.Home →
    F.Code V.Call (Opened.Outer.Ans V.O.Ans) (Two (fun _ => Out) (fun x => x.1.Reply (p.Party → F.Mac) Build.Post.Ans) c × F.Home)
  | .inl z, h => hosting N (keyedPorts V) key υ' (.inl z) h
  | .inr x, h => hosting N (keyedPorts V) key υ' (.inr x.1) h

theorem step (c) (h : F.Home) (s : Full V.S V.O.simulator) (J : Inv h s) :
    (upper N key υ' c (entry h)).serve (lift (lift (below X υ k f g))) s =
      (fun r => ((r.1.1, entry r.2), r.1.2)) <$> (relay X k f g c s).serve (hosting N (barePorts F C C') key υ) h ∧
    Leaves (fun r => Inv r.2 r.1.2) ((relay X k f g c s).serve (hosting N (barePorts F C C') key υ) h) := by
  have W : Bridge (below X υ k f g) { keyedPorts V with draw := fun _ => pure none } { barePorts F C C' with draw := fun _ => pure none } :=
    ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have flat (x : F.Turn C C' (F.setting C C').Adv) (hx : Plain x) :
      (·, s) <$> turnBy N (barePorts F C C') key υ' x (entry h) = (fun r => ((r.1.1, entry r.2), r.1.2)) <$>
        ((·, s) <$> toRuns (.inr x)).serve (hosting N (barePorts F C C') key υ) h ∧
      Leaves (fun r => Inv r.2 r.1.2) (((·, s) <$> toRuns (.inr x)).serve (hosting N (barePorts F C C') key υ) h) := by
    rw [turn_entry N _ key υ υ' h x hx, serve_map, toRuns, serve_call, Functor.map_map, Functor.map_map]
    refine ⟨rfl, leaves_map' (leaves_and (turn_fixed N key υ h x (by rintro _ rfl; exact hx)) (turn_book N _ key υ h x hx J.2)) fun r e => ⟨?_, e.2.1⟩⟩
    have a : (memory F C C').fixed h ∧ (memory F C C').ready h → (memory F C C').fixed r.2 ∧ (memory F C C').ready r.2 := fun a => ⟨e.1.mpr a.1, e.2.2 a.2⟩
    exact ⟨fun j b => e.1.mpr (J.1.1 j b), ⟨(Iff.of_eq e.1).trans J.1.2.1.1, fun j b => a (J.1.2.1.2 j b)⟩, fun b => a (J.1.2.2 b)⟩
  have through {c : V.Call} {post} (a : Runs (memory F C C').ok (memory F C C').upd (layer X f g c s) h post) (ψ : _ → F.Home)
      (e : ∀ r h', post r h' → entry h' = ψ r.1 ∧ Inv h' r.2) :
      (fun r => ((r.1, ψ r.1), r.2)) <$> port (below X υ k f g c s) = (fun r => ((r.1.1, entry r.2), r.1.2)) <$>
        ((layer X f g c s).via (moves k)).serve (hosting N (barePorts F C C') key υ) h ∧
      Leaves (fun r => Inv r.2 r.1.2) (((layer X f g c s).via (moves k)).serve (hosting N (barePorts F C C') key υ) h) := by
    have := served (moves_eq N key υ k) a (φ := entry) (ψ := fun r => ψ r.1) fun r h' b => (e r h' b).1
    refine ⟨?_, leaves_mono this.2 fun r b => (e _ _ b).2⟩
    have t := congrArg (Functor.map fun r => ((r.1.1, r.2), r.1.2)) this.1
    rw [Functor.map_map, Functor.map_map] at t
    rw [below, port, via_via]
    exact t.symm
  rcases c with z | ⟨z | ⟨a, b, e⟩ | _ | rid | j | ⟨j, x⟩ | ⟨j, n, ρ⟩ | ⟨j, a⟩ | ⟨j, n, i, y⟩ | x | z, hx⟩ <;> try exact hx.elim
  · refine ⟨by simp only [upper, relay, toRuns, hosting, serve_map, serve_hashed, serve_call, Functor.map_map], ?_⟩
    simp only [relay, toRuns, serve_map, serve_call, hosting, Functor.map_map]
    exact leaves_map _ fun _ => J
  · exact ⟨(turn_hash N (E := keyedPorts V) (E' := barePorts F C C') key υ' _ s z).trans (flat (.hash z) trivial).1, (flat (.hash z) trivial).2⟩
  · exact ⟨(turn_key N key υ' _ s W a b e).trans (flat (.key a b e) trivial).1, (flat (.key a b e) trivial).2⟩
  · by_cases r : h.desk.book.key = none
    · obtain e | ⟨t, t₀, e⟩ := lay_draw V.T X.profile V.I matching V.O.opens f g s j (V.beside j)
      · simp only [upper, relay, hosting, turnBy, layer, e, if_pos (show (entry h).desk.book.key = none from r)]
        exact ⟨rfl, J⟩
      · simp only [upper, relay, hosting, turnBy, layer, e, if_pos (show (entry h).desk.book.key = none from r), via_map, via_call, moves, toRuns,
          serve_map, serve_call, if_pos r, map_pure, t₀]
        exact ⟨rfl, J⟩
    · have := through (Memory.draw_runs V.T X.profile V.I matching V.O.opens f g J.1 r j (V.beside j)) (fun a => (memory F C C').drew j a (entry h))
        fun a h' e => ⟨by rw [e.1]; simp only [memory]; split <;> rfl, e.2, by rw [e.1]; simp only [memory]; split <;> exact J.2⟩
      refine ⟨Eq.trans ?_ this.1, this.2⟩
      simp only [upper, hosting, turnBy, if_neg (show ¬ (entry h).desk.book.key = none from r)]
      rw [serve_map, serve_port]
      exact congrArg _ (congrArg _ (serve_call ..))
  · by_cases r : h.desk.book.key = none
    · simp only [upper, relay, hosting, turnBy, layer, Memory.start_idle V.T X.profile V.I matching V.O.opens f g J.1 (not_not.2 r),
        if_neg (show ¬ ((entry h).fixed ∧ (entry h).desk.book.key ≠ none) from fun a => a.2 r)]
      exact ⟨rfl, J⟩
    · have := through (Memory.start_runs V.T X.profile V.I matching V.O.opens f g J.1 j x ()) (fun a => (memory F C C').began j x (Option.map Prod.fst a) (entry h))
        fun a h' e => ⟨by rw [e.1]; simp only [memory]; split <;> rfl, e.2, by rw [e.1]; simp only [memory]; split <;> exact J.2⟩
      refine ⟨Eq.trans ?_ this.1, this.2⟩
      simp only [upper, hosting, turnBy, if_pos (show (entry h).fixed ∧ (entry h).desk.book.key ≠ none from ⟨trivial, r⟩)]
      rw [serve_map, serve_port]
      refine congrArg₂ _ (funext fun b => ?_) (congrArg _ (serve_call ..))
      obtain ⟨_ | b, s'⟩ := b <;> cases x <;> rfl
  · exact ⟨(turn_collect N key υ' _ s W j n ρ).trans (flat (.collect j n ρ) trivial).1, (flat (.collect j n ρ) trivial).2⟩
  · exact ⟨(turn_commit N (E := keyedPorts V) (E' := barePorts F C C') key υ' _ s j a).trans (flat (.commit j a) trivial).1, (flat (.commit j a) trivial).2⟩
  · exact ⟨Eq.trans rfl (flat (.show j n i y) trivial).1, (flat (.show j n i y) trivial).2⟩
  · exact ⟨(turn_late N (E := keyedPorts V) (E' := barePorts F C C') key υ' _ s x).trans (flat (.late x) trivial).1, (flat (.late x) trivial).2⟩
  · have := through (post_runs X.profile matching f g J.1 z) (fun _ => entry h)
      fun a h' e => ⟨by obtain rfl | rfl := e.1 <;> rfl, e.2, by obtain rfl | rfl := e.1 <;> exact J.2⟩
    refine ⟨Eq.trans ?_ this.1, this.2⟩
    show Prog.serve _ (_ <$> _) _ = _
    rw [serve_map, serve_port]
    exact congrArg _ (congrArg _ (serve_call ..))

end MoulinTables.Two.Run.Carry
