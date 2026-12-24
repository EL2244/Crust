import Graupel.Moves.Proof.JoinFrame
import Graupel.Moves.Proof.NatVault
/-! # Across resharing, the join: flags stay set, and the last stage -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (rest lawWith_widen)
open Graupel.Proof.Up (beside)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {α β : Type}

namespace Scene
/-! ## Flags stay set -/
theorem flags_stay {P : Setting E} {m m' : Memory E L} (s : Step P m m') : (m.bad → m'.bad) ∧ ∀ c, (m.book c).bad → (m'.book c).bad := by
  have one {c b} (e : m'.book = update m.book c b) (h : (m.book c).bad → b.bad) : ∀ r, (m.book r).bad → (m'.book r).bad :=
    books_all (fun r b => (m.book r).bad → b.bad) e h fun _ _ => id
  cases s with
  | edge c => exact ⟨id, one (c := c) rfl fun h => by simp [Book.edge, h]⟩
  | give c => exact ⟨fun h => by simp [h], one (c := c) rfl fun h => by simp [Book.edge, h]⟩
  | look | coin | bind => exact ⟨fun h => by simp [h], fun _ => id⟩
  | @settle W => exact ⟨id, one (c := W.t.c) rfl fun h => by
      simp [Book.all, (Book.grows_touch (name := Input.name P) (set := Input.set) (m.book W.t.c) _).bad h]⟩
  | @«unseal» j B a =>
    obtain ⟨v, l, e⟩ := m.reads_eq (P := P) j B a
    by_cases q : j ∈ (m.settled B a).getD ∅
    · exact ⟨id, fun c h => by simpa only [if_pos q] using h⟩
    · exact ⟨id, one ((if_neg q).trans e) l⟩
  | @tell _ B => exact ⟨id, one (c := B.t.c) rfl (Book.grows_send ..).bad⟩
  | @close _ B => exact ⟨id, one (c := B.t.c) rfl ((Book.grows_send ..).trans (Book.grows_send ..)).bad⟩
  | @mark i => exact ⟨id, one (c := i.1) rfl id⟩
  | @sync c => exact ⟨id, one (c := c) rfl (Book.grows_drop ..).bad⟩
  | _ => exact ⟨id, fun _ => id⟩
section
variable (G : Scene E L)
def Lost (w : Left E L) : Prop := w.seals.clash ∨ w.coins.bad
set_option maxRecDepth 4000 in
theorem lost_follows : Follows (onSupport G.left) G.codeL G.codeL (fun _ _ w _ _ => Lost w) ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  have still {α : Type} {w : Left E L} {c} {p p' : Above L α} :
      (onSupport G.left).Still (fun _ _ => Lost w) c p p' := fun _ _ h a _ => ⟨a, rfl, h⟩
  have moves {α : Type} {v : View L} {n} {p : Left E L → Above L (α × Left E L)} {p'} (h : ∀ w, Lost w → Leaves (fun r => Lost r.2) (p w)) :
      Turns (onSupport G.left) (fun _ _ w _ _ => Lost w) v n p p' := fun _ w _ _ l a u => ⟨a, rfl, fixed_leaves (h w l) a u⟩
  have goes {v : View L} {n} {p : Left E L → Above L (Left E L)} (h : ∀ w, Lost w → Leaves Lost (p w)) :
      Goes (onSupport G.left) (fun _ _ w _ _ => Lost w) v n p p := fun _ w _ _ l a u => ⟨a, fixed_leaves (h w l) a u⟩
  have any {α β : Type} {p : Above L α} {f : α → Above L β} {q : β → Prop}
      (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) := leaves_bind (leaves_true _) fun a _ => h a
  exact {
    less := fun _ _ _ _ _ _ _ => id, low := le_rfl, low' := le_rfl, up := fun _ _ _ _ => still, commit := fun _ _ _ _ _ => still
    coin := fun _ _ _ _ => moves fun w l => any fun
      | none => leaves_bind (leaves_map _ fun _ b => by simp [Toss.Record.ask, b])
          (P := fun r : _ × Toss.Record Wide.coins => w.coins.bad → r.2.bad) fun _ e => l.imp id e
      | some (.inl _) => l
      | some (.inr _) => leaves_bind (leaves_map _ fun _ b => by simp [Toss.Record.ask, b])
          (P := fun r : _ × Toss.Record Wide.coins => w.coins.bad → r.2.bad) fun _ e => l.imp id e
    gate := fun _ _ _ _ _ _ _ => still, edge := fun _ _ _ _ _ _ => moves fun _ l => leaves_map _ fun _ => l
    value := fun _ _ => moves fun _ l => leaves_map _ fun _ => l, look := fun _ _ _ _ => still
    give := fun _ _ _ _ => goes fun _ l => leaves_map _ fun _ => l, enter := fun _ _ _ => goes fun _ l => l
    lot := fun _ _ _ _ _ => moves fun w l => Commit.leaves_then (Commit.lot_keeps ..) fun _ k => l.imp k.clash id
    fix := fun _ _ _ => moves fun w l => Commit.leaves_then (Commit.lot_keeps ..) fun _ k => l.imp k.clash id
    bare := fun _ _ _ _ _ => moves fun w l _ _ => Commit.leaves_then (Commit.opens_keeps ..) fun _ k => l.imp k.clash id
    «unseal» := fun _ _ _ => moves fun w l => any fun _ => Commit.leaves_then (Commit.opens_keeps ..) fun _ k => l.imp k.clash id
    test := fun _ _ _ _ => moves fun w l => Commit.leaves_then (Commit.test_keeps ..) fun _ k => l.imp k.clash id
    settle := fun _ _ _ => goes fun _ l => any fun _ => any fun _ => l
    free := fun _ _ _ _ _ => goes fun _ l => leaves_map _ fun _ => l, emit := fun _ _ _ _ => moves fun _ l => leaves_map _ fun _ => l
    tell := fun _ _ => moves fun _ l => any fun _ => leaves_map _ fun _ => l
    close := fun _ _ _ _ => moves fun _ l => any fun _ => any fun _ => any fun _ => any fun _ => l
    mark := fun _ _ => moves fun _ l => leaves_map _ fun _ => l, sync := fun _ _ _ => goes fun _ l => leaves_map _ fun _ => l
    grow := fun _ _ _ _ _ _ => id, frees := rfl }
theorem dead_stays (x : Call E L) {m w} (d : Dead m w) : ∀ r ∈ (fixed G.left (G.codeL.serve G.P x (m, w))).support, Dead r.2.1 r.2.2 :=
  fun r u => by
  have f := flags_stay (fixed_leaves (serve_step G.P G.codeL x m w) r u)
  rcases d with d | ⟨c, d⟩ | d
  exacts [.inl (f.1 d), .inr (.inl ⟨c, f.2 c d⟩), .inr (.inr (G.lost_follows.serve x m 0 w w () d r u).choose_spec.2.2)]
end

/-! ## The answers of the two layers -/
/-- The code of the left game. -/
def leftCode (P : Setting E) (κ : Dealt L) : Code (Two Nothing (Table'.Ans (L := L))) E L (Left E L) :=
  waiting P κ (padding P) (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u))))
/-- The answers of the left game, and those of the layer on the right. -/
abbrev lefts (F : Primitives E) : (x : Both E L) → Floor E L (Left E L) → Above L (x.Reply × Floor E L (Left E L)) :=
  answering F (fun z => table (.deal z)) leftCode
def rights (F : Primitives E) : (x : Both E L) → Table × Memory E L × Store E L → Below L (x.Reply × Table × Memory E L × Store E L)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (imitating ⟨F, s.1⟩).serve ⟨F, s.1⟩ x s.2
  | .inr y, s => (fun r => (r, s.1, s.2.1.stored y r, s.2.2)) <$> below (.deal y)
/-- The test on the state of the left code, and the verdict of the left game. -/
def Fine (w : Left E L) : Prop := ¬ w.seals.clash ∧ (∀ c, ¬ (w.pads.1 c).bad) ∧ ¬ w.coins.bad
def verdict (rel : Bool) (o : Output) (s : Floor E L (Left E L)) : Above L Bool :=
  (· && decide (¬ s.2.2.1.bad ∧ (∀ c, ¬ (s.2.2.1.book c).bad) ∧ Fine s.2.2.2)) <$>
    Up.forges s.1.table (fun z => table (.top z)) o (if rel then s.2.2.1.freed else s.2.2.1.mus)
theorem fixed_raise (G : Scene E L) (p : Above L α) : fixed (seen G.g G.junk) (raise p) = fixed G.left p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => rcases y with e | z; exacts [e.elim, ih _]
theorem law_left (G : Scene E L) (p : Above L α) :
    lawWith (beside (seen G.g G.junk) bottom.host) p () = (fixed G.left p).map (·, ()) :=
  (lawWith_bottom ..).trans (congrArg _ (fixed_raise G p))
/-- Each request keeps the invariant. -/
structure Goals (E : Evaluator) (L : Line) : Prop where
  (goal : ∀ (G : Scene E L) x, (∀ i, x ≠ .mark i) → G.Goal x) (mark : ∀ (G : Scene E L) i, G.Marks i)
  (deal : ∀ (G : Scene E L) y, G.Deals y)
/-- The states of the two layers after the change. -/
def Late (G : Scene E L) (a : Floor E L (Left E L)) (b : Table × Memory E L × Store E L) (t : Low L) : Prop :=
  ∃ ρ m w l s, a = (G.keys, ρ, m, w) ∧ b = (G.P.T, { m with freed := l }, s) ∧ (G.after ρ).Inv m w s t
theorem J.after {G : Scene E L} (ρ) {t} {p : Above L α} {q : Below L β} {post} (h : (G.after ρ).J t p q post) : G.J t p q post := h
theorem Goals.both (h : Goals E L) (G : Scene E L) (x : Both E L) {a b t} (r : G.Late a b t) (d : ¬ Dead a.2.2.1 a.2.2.2) :
    G.J t (lefts G.F x a) (rights G.F x b) fun a b t => Dead a.2.2.2.1 a.2.2.2.2 ∨ a.1 = b.1 ∧ G.Late a.2 b.2 t := by
  obtain ⟨ρ, m, w, l, s, rfl, rfl, z⟩ := r
  rcases x with x | y
  · have all : (G.after ρ).J t ((G.after ρ).codeL.serve G.P x (m, w)) ((G.after ρ).codeR.serve G.P x ({ m with freed := l }, s))
        fun a b t' => (G.after (marking ρ.1 x a.1, ρ.2)).Post a b t' := by
      by_cases c : ∃ i, x = .mark i
      · obtain ⟨i, rfl⟩ := c; exact h.mark _ i m w s t l z
      · refine (h.goal _ x (fun i e => c ⟨i, e⟩) m w s t l z d).mono fun a _ _ u => ?_
        have : marking ρ.1 x a.1 = ρ.1 := by cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ c
        rw [this]; exact u
    refine .after ρ (all.map ?_)
    rintro a ⟨_, _, s'⟩ t' (u | ⟨u, ⟨f, rfl⟩, z⟩)
    exacts [.inl u, .inr ⟨u, _, _, _, f, s', rfl, rfl, z⟩]
  · refine .after ρ ((h.deal (G.after ρ) y m w s t z).map ?_)
    rintro a _ t' ⟨rfl, z⟩
    refine .inr ⟨rfl, _, _, _, l, s, rfl, ?_, z⟩
    simp only [Memory.stored_eq]
theorem lefts_dead (G : Scene E L) (x : Both E L) {ρ m w} (d : Dead m w) :
    ∀ r ∈ (fixed G.left (lefts G.F x (G.keys, ρ, m, w))).support, r.2.1 = G.keys ∧ Dead r.2.2.2.1 r.2.2.2.2 := fun r u => by
  rcases x with x | y <;> rw [lefts, answering, fixed_map] at u <;> obtain ⟨a, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
  · exact ⟨rfl, (G.after ρ).dead_stays x d a v⟩
  · exact ⟨rfl, by rw [Memory.stored_eq]; exact d⟩

/-! ## The last stage -/
attribute [local irreducible] each in
theorem real_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (T ok)
    (up : (z : Top) → Prog Q R (z.Ans engine)) (read : (z : Place L) → Prog Q R z.Ans) (cell : (z : Deal.Cell L) → Prog Q R z.Ans) (x s) :
    ((Sums.real E T ok up read cell).serve E T x s).via r =
      (Sums.real E T ok (fun z => (up z).via r) (fun z => (read z).via r) fun z => (cell z).via r).serve E T x s := by
  obtain ⟨t, s⟩ := s
  cases x <;> simp only [Sums.Code.serve]
  all_goals
    repeat' split
    all_goals simp only [Sums.real, Sums.total, Sums.noisy, Up.masking, Up.multipliers, Common.via_map, Common.via_bind,
      Common.via_ite, Common.via_pure, Common.via_each, Common.via_sample, Falls.Wide.via_digestUp, Falls.Wide.via_streams, Falls.Wide.via_steer,
      Deal.serve_route, Option.map_none]
    all_goals rfl
variable (S : Source) (rel : Bool)
/-- The game on sums at a fixed table. -/
abbrev lows (G : Scene E L) := (Sums.sums L E S rel).fix (lowT G.g)
theorem late_host (G : Scene E L) (b x t) : (lows S rel G).host (.inl (.inl x)) (.inr (b, G.keys, t)) =
    (G.sums x t).map fun r => (r.1, .inr (b, G.keys, r.2)) :=
  (congrArg _ ((raise_map ..).trans (congrArg _ ((raise_map ..).trans (congrArg _ (real_via ..)))))).trans
    ((fixed_map ..).trans ((congrArg _ (fixed_map ..)).trans (PMF.map_comp ..)))
theorem late_fin (G : Scene E L) (o t) : (lows S rel G).fin o (.inr (true, G.keys, t)) =
    indB (forgesV G.top G.keys.table o (if rel then t.2.2 else t.1.mus)) := by
  have e : fixed G.low _ = _ := run_forges G.low_top G.keys.table o (if rel then t.2.2 else t.1.mus)
  exact (congrArg (fixed G.low · true) (Falls.Wide.via_forges ..)).trans ((congrArg (· true) e).trans ((avg_true _).symm.trans (avg_pure ..)))
/-- The order on the last stages, from states that meet the invariant. -/
theorem Goals.late (h : Goals E L) (G : Scene E L) (p) {a b t} (r : G.Late a b t) :
    rest (beside (seen G.g G.junk) bottom.host) bottom.fin (lefts G.F) (verdict rel) p a () ≤
      rest (beside (ownT G.g) (lows S rel G).host) (lows S rel G).fin (fun x s => (rights G.F x s).via After.widen)
        (fun o _ => pure (id o)) p b (.inr (true, G.keys, t)) := by
  let M := lows S rel G
  have fin (o ρ) (m : Memory E L) (w) : ∃ d : Bool, (d → ¬ Dead m w) ∧ val (beside (seen G.g G.junk) bottom.host) bottom.fin
      (verdict rel o (G.keys, ρ, m, w)) () = indB (forgesV G.top G.keys.table o (if rel then m.freed else m.mus) && d) :=
    ⟨_, fun c d => let c := @of_decide_eq_true _ (_) c
        d.elim c.1 fun d => d.elim (fun d => d.elim c.2.1) fun d => d.elim c.2.2.1 c.2.2.2.2,
      (congrArg (avg · _) ((law_left G _).trans ((congrArg _ (G.U.map _ (run_forges G.left_top ..))).trans (PMF.pure_map ..)))).trans
        (avg_pure ..)⟩
  have := worth_le (I := Unit)
    ⟨Floor E L (Left E L) × Unit, .pure ((), a, ()), fun x s => (lawWith (beside (seen G.g G.junk) bottom.host) (lefts G.F x s.1) s.2).map
      fun r => (r.1.1, r.1.2, r.2), fun o s => val (beside (seen G.g G.junk) bottom.host) bottom.fin (verdict rel o s.1) s.2⟩
    ⟨(Table × Memory E L × Store E L) × M.σ, .pure ((), b, .inr (true, G.keys, t)),
      fun x s => (lawWith (beside (ownT G.g) M.host) ((rights G.F x s.1).via After.widen) s.2).map fun r => (r.1.1, r.1.2, r.2),
      fun o s => val (beside (ownT G.g) M.host) M.fin (pure (id o)) s.2⟩
    (fun a b => ∃ t, b.2 = .inr (true, G.keys, t) ∧ G.Late a.1 b.1 t) (fun a => a.1.1 = G.keys ∧ Dead a.1.2.2.1 a.1.2.2.2)
    ?_ ?_ (.pure (.inr ⟨rfl, t, rfl, r⟩)) ?_ ?_ fun _ => p
  · simp only [Up.Fix.worth, avg_pure] at this; exact this
  · rintro x ⟨⟨_, ρ, m, w⟩, ⟨⟩⟩ ⟨rfl, d⟩ r u
    dsimp only at u
    rw [law_left] at u
    obtain ⟨_, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    obtain ⟨a, v', rfl⟩ := (PMF.mem_support_map_iff ..).1 v
    exact G.lefts_dead x d a v'
  · rintro o ⟨⟨_, ρ, m, w⟩, ⟨⟩⟩ ⟨rfl, d⟩
    obtain ⟨b, c, e⟩ := fin o ρ m w
    exact e.trans (by rw [Bool.eq_false_iff.2 fun h => c h d, Bool.and_false]; rfl)
  · rintro x ⟨a, ⟨⟩⟩ ⟨b, _⟩ ⟨t, rfl, r⟩ d
    have k : a.1 = G.keys := by obtain ⟨_, _, _, _, _, rfl, -⟩ := r; rfl
    refine Sim.congr (Sim.map (f := fun r => (r.1, r.2, ())) (f' := fun r => (r.1.1, r.1.2, (.inr (true, G.keys, r.2) : M.σ)))
      (Sim.mono (Sim.supp (h.both G x r fun u => d ⟨k, u⟩)) ?_)) ((congrArg _ (law_left G _)).trans (PMF.map_comp ..))
      ((congrArg _ (lawWith_widen (μ := M.σ) (fun t => .inr (true, G.keys, t)) (late_host S rel G true) ..)).trans (PMF.map_comp ..))
    rintro a' b' ⟨v, u | u⟩
    swap; · exact .inr ⟨u.1, _, rfl, u.2⟩
    refine .inl ⟨?_, u⟩
    obtain ⟨_, ρ, m, w⟩ := a
    rcases x with x | y <;> rw [lefts, answering, fixed_map] at v <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 v <;> exact k
  · rintro o ⟨_, ⟨⟩⟩ ⟨_, _⟩ ⟨t, rfl, ρ, m, w, l, s, rfl, rfl, z⟩ -
    obtain ⟨b, -, e⟩ := fin o ρ m w
    refine e.trans_le (le_of_le_of_eq (indB_le fun c => ?_) ((val_ret ..).trans (late_fin S rel G o t)).symm)
    exact forgesV_mono (by cases rel; exacts [z.flags.mus, z.flags.freed]) (Bool.and_eq_true_iff.1 c).1
end Scene
end Graupel.Reshare.Moves.Wide
