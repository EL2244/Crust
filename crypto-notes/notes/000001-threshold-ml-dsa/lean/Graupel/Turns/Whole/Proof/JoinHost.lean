import Graupel.Turns.Whole.Proof.JoinInv
/-! Graupel with tokens, from ideal pads to stored shares: the two games under fixed tables. -/
open Common.Hop Graupel.Proof.Commit Graupel.Proof.Sign
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Games
open Common.Hop (val once)
open Common (Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Look Both handing keeping)
open scoped ENNReal
variable {E : Sign.Engine} {S : Up.Setup E} {C : Caps} {α β : Type}

section
variable (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) (H : ℕ) (look : Look S α β) (v : Ends E β)
def padded := (Up.Pad.ideal (pads R N)).fix fun e => e.elim
def leftBox := (padded R N).under (middle R N C H look v) g
def drawn := (once Up.Tokens.Draws.dist false).fix fun c => g (.inl c)
def holding := (drawn g).under (holders R C H look v) fun z => g (.inr (.inl z))
def rightBox := (holding R g H look v).under (toHanded R N C α) fun z => g (.inr (.inr z))
abbrev Pinned (S : Up.Setup E) := List (Input S) × (Input S → Graupel.Party → Option Pads)
abbrev Summed (S : Up.Setup E) := (Up.Keys E × Store S) × List Draws
abbrev Left (C : Caps) (S : Up.Setup E) := (Up.Keys E × Store S × Waiting C S) × Pinned S
abbrev Right (C : Caps) (S : Up.Setup E) := (Table E × Late C S) × Summed S
def Dead (t : Left C S) : Prop := t.1.2.2.1.clash ∨ ¬ Up.Pad.Clear (pads R N) t.2.1
end
variable (G : Ground C S)
abbrev blank : Look S Unit Unit := fun _ _ _ => ()
def HL : (y : Op C S ⊕ Empty) → Left C S → PMF (Two Op.Reply Nothing y × Left C S) :=
  Up.beside (fun e => e.elim) (leftBox G.R G.N G.g 0 blank never).host
def HR : (y : Op C S ⊕ Empty) → Right C S → PMF (Two Op.Reply Nothing y × Right C S) :=
  Up.beside (fun e => e.elim) (rightBox G.R G.N G.g 0 blank never).host
def PL : (y : (Input S × Graupel.Party) ⊕ Cells C E) → Pinned S → PMF (Two (fun _ => Pads) (Cells.Ans S) y × Pinned S) :=
  Up.beside G.g (padded G.R G.N).host
def PR : (y : Held.Ask S ⊕ Commit.Own (seals C E)) → Summed S →
    PMF (Two Held.Ask.Reply (Own.Ans (seals C E)) y × Summed S) := Up.beside G.own (holding G.R G.g 0 blank never).host
def PH : (y : Draws ⊕ Sign.Top ⊕ Offsets.Cell 128) → List Draws → PMF (Two Up.Tokens.Draws.Ans (Both S) y × List Draws) :=
  Up.beside (fun z => G.g (.inr (.inl z))) (drawn G.g).host
abbrev store (w : World C S) (t : Up.Tokens.Tries (Value S)) : Store S := (⟨G.e, true, w.lists, t⟩, w.disks)
def left (w : World C S) : Left C S := ((G.κ, G.store w .start, w.lots, w.kept), w.asked, w.memo)
def right (w : World C S) : Right C S := ((G.κ.table, w.toLate), (G.κ, G.store w w.t), w.read)
abbrev Boxing (S : Up.Setup E) := Prog (Draws ⊕ Sign.Top ⊕ Offsets.Cell 128) (Two Up.Tokens.Draws.Ans (Both S))
abbrev up (z : Sign.Top) : Boxing S (z.Ans E) := call (Sum.inr (Sum.inl z))
abbrev pull (c : Draws) : Boxing S c.Ans := call (Sum.inl c)
theorem left_any (x : Op C S) (κ d m F) : Hop.val G.HL F (op x) ((κ, d), m) =
    Hop.val G.PL (fun r t => F r.1 ((κ, r.2), t)) (waiting G.R G.N (modq κ.k.s.1) κ.table x d) m :=
  (val_call G.HL (Sum.inl x) ..).trans ((avg_under ..).trans (val_map ..))
theorem right_any (x : Op C S) (T l m F) : Hop.val G.HR F (op x) ((T, l), m) =
    Hop.val G.PR (fun r t => F r.1 ((T, r.2), t)) (imitating G.R G.N T x l) m :=
  (val_call G.HR (Sum.inl x) ..).trans ((avg_under ..).trans (val_map ..))
theorem ask_any (x : Held.Ask S) (κ d l F) : Hop.val G.PR F (call (Sum.inl x)) ((κ, d), l) = Hop.val G.PH
    (fun r l => F r.1 ((κ, r.2), l)) (handing G.R C (modq κ.k.s.1) κ.table up (fun c => call (Sum.inr (Sum.inr c))) pull x d) l :=
  (val_call G.PR (Sum.inl x) ..).trans ((avg_under ..).trans (val_map ..))
theorem left_op (x : Op C S) (w F) : Hop.val G.HL F (op x) (G.left w) = Hop.val G.PL (fun r t => F r.1 ((G.κ, r.2), t))
    (waiting G.R G.N G.s1 G.κ.table x (G.store w .start, w.lots, w.kept)) (w.asked, w.memo) := G.left_any ..
theorem right_op (x : Op C S) (w F) : Hop.val G.HR F (op x) (G.right w) = Hop.val G.PR (fun r t => F r.1 ((G.κ.table, r.2), t))
    (imitating G.R G.N G.κ.table x w.toLate) ((G.κ, G.store w w.t), w.read) := G.right_any ..
abbrev box (r : ℕ) (f : Graupel.Party → S.Share) : Up.Tokens.Code (Two Up.Tokens.Draws.Ans (Both S)) E (Vec 5 Fq) :=
  Up.Tokens.real (G.R.at r) G.T G.s1 f up pull
abbrev code (w : World C S) (U : Task) := keeping G.box U.target (w.share U)
theorem sum_op {w : World C S} {U : Task} (x : Up.Tokens.Sums.Call)
    (ok : ∀ y, x = .moment y → ∀ j ∈ y.set \ G.R.bad U.target, ∃ z, w.Has U j z) (t l F) :
    Hop.val G.PR F (summed U x) ((G.κ, G.store w t), l) =
      Hop.val G.PH (fun r l => F r.1 ((G.κ, G.store w r.2), l)) ((G.code w U).serve C (G.R.at U.target) G.T x t) l := by
  refine (G.ask_any (.sum x _ _) ..).trans ?_
  cases x
  case moment y =>
    exact (congrArg (Hop.val _ _ · _) (if_pos fun j m => Option.isSome_iff_exists.2 (ok y rfl j m))).trans
      ((val_map ..).trans (val_map ..))
  all_goals exact (val_map ..).trans (val_map ..)
theorem reads_PH : Reads G.top G.PH up := fun _ _ => law_side ..
theorem reads_PL : Reads G.top G.PL Middle.up := fun _ _ => law_side ..
theorem ora_any (z : Sign.Top) (s F) : Hop.val G.PR F (call (Sum.inl (Held.Ask.sum (.ora z) 0 0))) s = F (G.top z) s := by
  obtain ⟨⟨κ, ⟨e, b, n, t⟩, d⟩, l⟩ := s
  refine (G.ask_any (.sum (.ora z) _ _) ..).trans ((val_map ..).trans ((val_map ..).trans ((val_ora G.reads_PH ..).trans ?_)))
  cases b <;> rfl
theorem val_draw_PH (c : Draws) (F l) : Hop.val G.PH F (pull c) l = F (G.draws c) (c :: l) :=
  (val_call G.PH (Sum.inl c) ..).trans ((congrArg (avg · _) (host_on Up.Tokens.Draws.dist _ _ _ G.draws c l)).trans (avg_pure ..))
theorem token_op (r i n d l F) : Hop.val G.PR F (call (Sum.inl (Held.Ask.token r i n))) ((G.κ, d), l) =
    F (G.token r i n) ((G.κ, d), (r, i, .token n) :: l) :=
  (G.ask_any (.token r i n) ..).trans ((val_map ..).trans (G.val_draw_PH (r, i, .token n) ..))
theorem val_pad (x : Input S) (j) (h : j ∈ x.hon G.R) (F l m) : Hop.val G.PL F (Middle.pad x j) (l, m) =
    avg (Up.Pad.next (pads G.R G.N) m x j) fun v => F v (x :: l, update m x (update (m x) j (some v))) := by
  refine (val_call G.PL (Sum.inl (x, j)) ..).trans ((congrArg (avg · _) (host_on (fun e : Empty => e.elim) _ _ _ _ (x, j) (l, m))).trans ?_)
  refine (congrArg (fun p => avg (fixed _ p) _) (if_pos h)).trans ((congrArg (avg · _) (fixed_map ..)).trans ((Hyb.avg_map ..).trans ?_))
  exact congrArg (avg · _) (PMF.bind_pure _)
theorem reads_left (z : Sign.Top) (F s) : Hop.val G.HL F (asking z) s = F (G.top z) s :=
  (G.left_any (.ora (.inl z)) ..).trans ((val_map ..).trans (val_yields (G.reads_PL.yields _ _ z)))
theorem reads_right (z : Sign.Top) (F s) : Hop.val G.HR F (asking z) s = F (G.top z) s :=
  (G.right_any (.ora (.inl z)) ..).trans ((val_map ..).trans (G.ora_any ..))
theorem waiting_keeps (R : Rosters S) (N s1 T) (x : Op C S) (s : Store S × Waiting C S) :
    Leaves (fun r => s.2.1.clash → r.2.2.1.clash) (waiting R N s1 T x s) := by
  rcases x with (z | c) | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | _ | ⟨a, B⟩ | ⟨a, W, m⟩ | _ | _ | _ | _ <;> simp only [waiting]
  any_goals exact Commit.leaves_map _ fun _ => id
  · generalize Option.filter _ _ = o
    cases o; exacts [id, leaves_then (lot_keeps s.2.1 _ _ _ _) fun _ k => k.clash]
  · cases handle (C := C) (E := E) none r
    exacts [id, Commit.leaves_bind (Commit.leaves_true _) fun _ _ => leaves_then (opens_keeps ..) fun _ k => k.clash]
  · exact leaves_then (test_keeps s.2.1 _ _ _ _ _) fun _ k => k.clash
  · cases a.handle (C := C); exacts [id, leaves_then (lot_keeps s.2.1 _ _ _ _) fun _ k => k.clash]
  · rcases a.handle (C := C) with _ | h
    · exact id
    · simp only [Option.elim]; cases s.2.2 h
      exacts [id, Commit.leaves_bind (Commit.leaves_true _) fun _ _ => leaves_then (opens_keeps ..) fun _ k => k.clash]
  · exact leaves_any _ fun ok => by split_ifs; exacts [Commit.leaves_map _ fun _ => id, id]
theorem stay (y t) (d : Dead G.R G.N t) : ∀ r ∈ (G.HL y t).support, Dead G.R G.N r.2 := by
  rcases y with x | y
  swap; · exact y.elim
  intro r m
  obtain ⟨u, mu, e⟩ := (PMF.mem_support_map_iff ..).1 m
  subst e
  have := kept_law (P := fun l => t.2.1 ⊆ l.1) (P' := fun r => t.1.2.2.1.clash → r.2.2.2.1.clash) (fun y l e r m => ?_)
    (leaves_then (waiting_keeps G.R G.N _ _ x t.1.2) fun a k => k) t.2 (List.Subset.refl _) u mu
  · exact d.imp this.2 fun n c => n fun a ha b hb => c a (this.1 ha) b (this.1 hb)
  · rcases y with c | z
    · have e' : r.2.1 = c.1 :: l.1 := by
        replace m : r ∈ (fixed (fun e : Empty => e.elim) (Up.Pad.serve (pads G.R G.N) c l)).support :=
          (congrArg (r ∈ PMF.support ·) (host_on (fun e : Empty => e.elim) _ _ _ _ c l)).mp m
        unfold Up.Pad.serve at m; split_ifs at m
        · rw [fixed_map] at m; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
        · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; rfl
      exact e' ▸ List.subset_cons_of_subset _ e
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact e

def Sim (w : World C S) (p : Above C S α) (Post : α → World C S → Prop) : Prop := ∀ F F' : α → _ → ℝ≥0∞,
  (∀ a w', Post a w' → F a (G.left w') ≤ F' a (G.right w')) → (∀ a t, Dead G.R G.N t → F a t = 0) →
  Hop.val G.HL F p (G.left w) ≤ Hop.val G.HR F' p (G.right w)
variable {G} {w : World C S} {p : Above C S α} {P : α → World C S → Prop} {P' : β → World C S → Prop}
theorem Sim.pure {a} (h : P a w) : G.Sim w (Pure.pure a) P := fun _ _ e _ => by rw [val_pure, val_pure]; exact e _ _ h
theorem Sim.bind {f : α → Above C S β} (h : G.Sim w p P) (h' : ∀ a w, P a w → G.Sim w (f a) P') : G.Sim w (p >>= f) P' :=
  fun F F' e z => by
    rw [val_bind, val_bind]
    exact h _ _ (fun a w' u => h' a w' u F F' e z) fun a t d => val_lost (Dead G.R G.N) G.stay z _ t d
theorem Sim.map {f : α → β} (h : G.Sim w p P) (h' : ∀ a w, P a w → P' (f a) w) : G.Sim w (f <$> p) P' :=
  h.bind fun a w u => .pure (h' a w u)
theorem Sim.reads {a} (y : ∀ (X : Type) (ev : Above C S α → X), (∀ z, Yields ev (asking z) (G.top z)) → Yields ev p a) :
    G.Sim w p fun b w' => b = a ∧ w' = w := fun F F' e _ => by
  rw [val_yields (y _ (Hop.val G.HL F · _) fun z _ => (val_bind ..).trans (G.reads_left ..)),
    val_yields (y _ (Hop.val G.HR F' · _) fun z _ => (val_bind ..).trans (G.reads_right ..))]
  exact e _ _ ⟨rfl, rfl⟩
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
