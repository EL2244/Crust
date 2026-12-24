import Graupel.Adaptive.Whole.Proof.JoinPlainBase
import Graupel.Proof.UpMoreFive
/-! # The join, from its requests -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open scoped ENNReal
variable {E : Evaluator} {α β : Type}

/-! ## Flags stay set -/
theorem Step.lost {P : Setting E} {m m' : Memory E} (s : Step P m m') : (m.bad → m'.bad) ∧ (m.book.bad → m'.book.bad) := by
  cases s with
  | edge => exact ⟨id, fun h => by simp [Book.edge, h]⟩
  | coin => exact ⟨fun h => by simp [h], id⟩
  | settle => exact ⟨id, fun h => by simp [Book.all, (Book.grows_touch (name := Input.name P) (set := Input.set) m.book _).bad h]⟩
  | @«unseal» j B a =>
    refine ⟨id, fun h => ?_⟩
    obtain ⟨v, l, e⟩ := m.reads_eq (P := P) j B a
    dsimp only; rw [e]; split_ifs; exacts [h, l h]
  | tell => exact ⟨id, (Book.grows_send ..).bad⟩
  | close => exact ⟨id, ((Book.grows_send ..).trans (Book.grows_send ..)).bad⟩
  | sync => exact ⟨id, (Book.grows_drop ..).bad⟩
  | _ => exact ⟨id, id⟩
/-- What holds of each result on a fixed table. -/
def onSupport {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : Judge V V where
  W := Unit
  J _ p _ post := ∀ a ∈ (fixed g p).support, ∃ b, post a b ()
  ret h _ u := by obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ⟨_, h⟩
  bind h k _ u := by
    rw [fixed_bind] at u
    obtain ⟨a, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨b, m⟩ := h a v; exact k a b _ m _ u
  draw _ _ _ _ k _ u := by obtain ⟨a, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u; exact k a v _ u
namespace Scene
variable (G : Scene E)
def Lost (w : Left E) : Prop := w.seals.clash ∨ w.coins.bad
set_option maxRecDepth 4000 in
theorem lost_follows : Follows (onSupport G.left) G.codeL G.codeL (fun _ _ w _ _ => Lost w) .zero := by
  have still {α : Type} {w : Left E} {c} {p p' : Prog _ (Two Nothing Table'.Ans) α} :
      (onSupport G.left).Still (fun _ _ => Lost w) c p p' := fun _ _ h a _ => ⟨a, rfl, h⟩
  have moves {α : Type} {v n} {p : Left E → Prog _ (Two Nothing Table'.Ans) (α × Left E)} {p'} (h : ∀ w, Lost w → Leaves (fun r => Lost r.2) (p w)) :
      Moves (onSupport G.left) (fun _ _ w _ _ => Lost w) v n p p' := fun _ w _ _ l a u => ⟨a, rfl, fixed_leaves (h w l) a u⟩
  have goes {v n} {p : Left E → Prog _ (Two Nothing Table'.Ans) (Left E)} (h : ∀ w, Lost w → Leaves Lost (p w)) :
      Goes (onSupport G.left) (fun _ _ w _ _ => Lost w) v n p p := fun _ w _ _ l a u => ⟨a, fixed_leaves (h w l) a u⟩
  have any {α β : Type} {p : Prog _ (Two Nothing Table'.Ans) α} {f : α → Prog _ (Two Nothing Table'.Ans) β} {q : β → Prop}
      (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) := leaves_bind (leaves_true _) fun a _ => h a
  refine ⟨fun _ _ _ _ _ _ _ => id, le_rfl, le_rfl, fun _ _ _ _ => still, fun _ _ _ _ _ => still, fun _ _ _ _ => moves fun w l => any fun
      | none => leaves_bind (leaves_map _ fun _ b => by simp [Toss.Record.ask, b]) (P := fun r : _ × Toss.Record Wide.coins => w.coins.bad → r.2.bad)
          fun _ e => l.imp id e
      | some (.inl _) => l
      | some (.inr _) => leaves_bind (leaves_map _ fun _ b => by simp [Toss.Record.ask, b]) (P := fun r : _ × Toss.Record Wide.coins => w.coins.bad → r.2.bad)
          fun _ e => l.imp id e,
    fun _ _ _ _ _ _ _ => still, fun _ _ _ _ _ _ => still, fun _ _ _ _ _ => moves fun _ l => leaves_map _ fun _ => l,
    fun _ _ => moves fun _ l => leaves_map _ fun _ => l, fun _ _ _ _ => still,
    fun _ _ _ _ _ => moves fun w l => Commit.leaves_then (Commit.lot_keeps ..) fun _ k => l.imp k.clash id,
    fun _ _ _ => moves fun w l => Commit.leaves_then (Commit.lot_keeps ..) fun _ k => l.imp k.clash id,
    fun _ _ _ _ _ => moves fun w l _ _ => Commit.leaves_then (Commit.opens_keeps ..) fun _ k => l.imp k.clash id,
    fun _ _ _ => moves fun w l => any fun _ => Commit.leaves_then (Commit.opens_keeps ..) fun _ k => l.imp k.clash id,
    fun _ _ _ _ => moves fun w l => Commit.leaves_then (Commit.test_keeps ..) fun _ k => l.imp k.clash id,
    fun _ _ _ => goes fun _ l => any fun _ => any fun _ => l, fun _ _ _ _ _ => goes fun _ l => leaves_map _ fun _ => l,
    fun _ _ _ _ => moves fun _ l => leaves_map _ fun _ => l, fun _ _ => moves fun _ l => any fun _ => leaves_map _ fun _ => l,
    fun _ _ _ _ => moves fun _ l => any fun _ => any fun _ => any fun _ => any fun _ => l, fun _ _ => moves fun _ l => leaves_map _ fun _ => l,
    fun _ _ _ => goes fun _ l => leaves_map _ fun _ => l, fun _ _ _ _ _ _ l a _ => ⟨a, rfl, l⟩, fun _ _ _ _ _ _ => id, rfl⟩
theorem dead_stays (x : Call E) {m w} (d : Dead m w) : ∀ r ∈ (fixed G.left (G.codeL.serve G.P x (m, w))).support, Dead r.2.1 r.2.2 := fun r u => by
  have f := (fixed_leaves (serve_step G.P G.codeL x m w) r u).lost
  rcases d with d | d | d
  exacts [.inl (f.1 d), .inr (.inl (f.2 d)), .inr (.inr (G.lost_follows.serve x m 0 w w () d r u).choose_spec.2.2)]
theorem inv_start (n : 1 ≤ G.n) : G.Inv .start (.start (.start, fun _ => none, 0) (.start _))
    ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩ (.start, []) :=
  ⟨good_start n, sealing_start, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, nofun, nofun⟩,
    ⟨rfl, nofun, nofun, ⟨[], .nil, nofun, by simp, rfl⟩, nofun⟩, ⟨nofun, nofun, nofun⟩,
    ⟨rfl, nofun, nofun, nofun, nofun, nofun, fun _ _ c => (nomatch c.1), nofun, nofun, nofun, rfl⟩⟩
end Scene
theorem forgesV_mono {t T o} {l l' : List Bytes} (h : l' ⊆ l) (f : forgesV t T o l) : forgesV t T o l' := by
  cases o with
  | none => exact f
  | some o =>
    simp only [forgesV, Up.forges, Option.elim, eval_bind, eval_pure, decide_eq_true_eq] at f ⊢
    exact f.imp_right fun n u => n (h u)

/-! ## One table for both games -/
abbrev Joint := Table' ⊕ Bytes
abbrev Joint.Ans : Joint → Type := Two Table'.Ans fun _ => Digest
def Joint.law : (z : Joint) → PMF z.Ans := laws Table'.law fun _ => unif Digest
instance jointCountable : ∀ z : Joint, Countable z.Ans
  | .inl (.top z) => Up.Sums.top_countable z
  | .inl (.own (.inl _)) => inferInstanceAs (Countable Dig)
  | .inl (.own (.inr _)) => inferInstanceAs (Countable (Dig × Rounded))
  | .inl (.place ⟨_, _, u, _⟩) => by cases u <;> infer_instance
  | .inl (.prf _ (.pad _ _ k _)) => by cases k <;> infer_instance
  | .inl (.prf _ (.gate ..)) => inferInstanceAs (Countable Key)
  | .inl (.prf _ (.coins _ _ u _)) => by cases u <;> infer_instance
  | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad _) | .inl (.fresh _) | .inr _ => inferInstance
def leftSpot : Table' → Joint
  | .top (.inl (.inr (.tau x))) => .inr x
  | .fresh k => .inl (.top (.inl (.inr (.tau (point k)))))
  | z => .inl z
variable (F : Primitives E) (n N : ℕ) (rel : Bool)
def leftTables : Up.Part (idealPads F n N rel) Joint.law where
  e := leftSpot
  m | .top (.inl (.inl _)) | .top (.inl (.inr (.tau _))) | .top (.inl (.inr (.name ..))) | .top (.inl (.inr (.gen _))) | .top (.inr _)
    | .seal _ | .own _ | .coin _ | .gate _ | .pad _ | .place _ | .prf .. | .fresh _ => id
  inj := by
    rintro (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _) (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _) h <;>
      simp only [leftSpot, Sum.inl.injEq, Sum.inr.injEq, Table'.top.injEq, Sign.Label.tau.injEq, reduceCtorEq] at h <;>
      first | exact congrArg _ (point_inj h) | exact h | rw [h] | (cases h; rfl) | (obtain ⟨rfl, rfl⟩ := h; rfl)
  law := by rintro (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> exact PMF.map_id _
def rightTables : Up.Part ((imitate F n N).comp (Sums.sums E n rel)) Joint.law where
  e | .inl (.seal z) => .inl (.own z) | .inl (.gate z) => .inl (.gate z) | .inl (.pad z) => .inl (.pad z) | .inl (.coin z) => .inl (.coin z)
    | .inl (.prf k x) => .inl (.prf k x) | .inr (.inl z) => .inl (.top z) | .inr (.inr z) => .inl (.place z)
  m | .inl (.seal _) | .inl (.gate _) | .inl (.pad _) | .inl (.coin _) | .inl (.prf ..) | .inr (.inl _) | .inr (.inr _) => id
  inj := by rintro ((_ | _ | _ | _ | _) | _ | _) ((_ | _ | _ | _ | _) | _ | _) h <;> cases h <;> rfl
  law := by rintro ((_ | _ | _ | _ | _) | _ | _) <;> exact PMF.map_id _
theorem fixed_raise (G : Scene E) (p : Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) α) : fixed (seen G.g G.junk) (raise p) = fixed G.left p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => rcases y with e | z; exacts [e.elim, ih _]
theorem start_table {t : (z : Top) → z.Ans engine} {κ} (h : κ ∈ (fixed t (Two.Up.start engine)).support) :
    (⟨κ.table.toPublic, t (.inr (.a κ.table.rho)), t (.inr (.main κ.table.seed)), t (.inr (.sub κ.table.seed))⟩ : Up.Table engine) = κ.table := by
  simp only [Two.Up.start, sample, call, bind, pure, Prog.bind, fixed, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  rfl
def lowT (g : (z : Table') → z.Ans) : (z : Sums.Cell) → z.Ans | .inl z => g (.top z) | .inr z => g (.place z)
def ownT (g : (z : Table') → z.Ans) : (z : Cell) → z.Ans
  | .seal z => g (.own z) | .gate z => g (.gate z) | .pad z => g (.pad z) | .coin z => g (.coin z) | .prf k x => g (.prf k x)
theorem low_eq (G : Scene E) : lowT G.g = G.low := funext fun z => by cases z <;> rfl
theorem own_eq (G : Scene E) : ownT G.g = G.own := funext fun z => by cases z <;> rfl
theorem worth_joined (goal : ∀ (G : Scene E) x, G.Goal x) (n1 : 1 ≤ n) (g junk) (B) :
    (Game.fix (idealPads F n N rel) (seen g junk)).worth B ≤ (((Sums.sums E n rel).fix (lowT g)).under (imitate F n N) (ownT g)).worth B := by
  let G (κ) : Scene E := ⟨F, n, N, κ, g, junk⟩
  let M := (Sums.sums E n rel).fix (lowT g)
  have host (κ x t) : M.host x (κ, t) = ((G κ).sums x t).map fun r => (r.1, κ, r.2) := by
    rw [Scene.sums, ← low_eq, ← fixed_map]; exact Up.host_on ..
  have lift (κ) {α : Type} (p : Below α) (t) : lawWith (Up.beside (ownT g) M.host) p (κ, t) =
      (lawWith (G κ).right p t).map fun r => (r.1, κ, r.2) := by
    refine (lawWith_abs (κ, ·) (fun y t => ?_) p t).symm
    rcases y with x | z
    · exact (host ..).symm
    · exact (PMF.pure_map ..).trans (by rw [← own_eq]; rfl)
  have fin (o κ m w) : ∃ d : Bool, (d → ¬ Scene.Dead m w) ∧ (Game.fix (idealPads F n N rel) (seen g junk)).fin o (κ, m, w) =
      PMF.pure (forgesV (G κ).top κ.1.table o (if rel then m.freed else m.mus) && d) true :=
    ⟨_, fun c d => let c := @of_decide_eq_true _ (_) c; d.elim c.1 fun d => d.elim c.2.1 fun d => d.elim c.2.2.1 c.2.2.2.2,
      congrArg (· true) ((fixed_raise (G κ) _).trans ((G κ).L.map _ (run_forges (G κ).left_top ..)))⟩
  refine worth_le _ _ (fun (s : Dealt × Memory E × Scene.Left E) (t : (Table × Memory E × Store E) × Dealt × Scene.Low) =>
    ∃ l u v, t = ((.above s.1.1.table, { s.2.1 with freed := l }, u), s.1, v) ∧ (G s.1).Inv s.2.1 s.2.2 u v)
    (fun s : Dealt × Memory E × Scene.Left E => Scene.Dead s.2.1 s.2.2) ?_ ?_ ?_ ?_ ?_ B
  · intro x ⟨κ, m, w⟩ d r u
    have e : (Game.fix (idealPads F n N rel) (seen g junk)).host x (κ, m, w) = _ := (fixed_raise (G κ) _).trans (fixed_map ..)
    obtain ⟨r', u', rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ u)
    exact (G κ).dead_stays x d r' u'
  · intro o ⟨κ, m, w⟩ d
    obtain ⟨b, c, e⟩ := fin o κ m w
    rw [e, Bool.eq_false_iff.2 fun h => c h d, Bool.and_false]
    exact PMF.pure_apply_of_ne false true nofun
  · let top (z : Top) := g (.top z)
    have e (κ) : (Game.fix (idealPads F n N rel) (seen g junk)).first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
        .pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, .start (.start, fun _ => none, 0) (.start _)) :=
      (fixed_raise (G κ) _).trans ((fixed_bind ..).trans rfl)
    have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
        .pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, []) := (Up.first_on ..).trans ((fixed_bind ..).trans rfl)
    obtain ⟨κ₀, -⟩ := (fixed top (Two.Up.start engine)).support_nonempty
    rw [e (κ₀, 0)]
    show Sim _ _ (M.first.bind _)
    rw [e']
    refine Sim.congr (Sim.draw _ fun κ u => Sim.congr (Sim.draw _ fun a _ => ?_) rfl (PMF.bind_bind ..)) rfl (PMF.bind_bind ..)
    let κ' : Dealt := (κ, shares n (ringElement κ.x') a)
    have r := ((G κ').R (.start, [])).seq ((G κ').right_top _ (.inr (.a κ.table.rho))) (f := fun A => Wide.top (.inr (.main κ.table.seed)) >>= fun a =>
      Wide.top (.inr (.sub κ.table.seed)) >>= fun a' => pure (κ.table.toPublic, Table.above ⟨κ.table.toPublic, A, a, a'⟩, (Memory.start : Memory E),
        (⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩ : Store E)))
      (((G κ').R _).seq ((G κ').right_top ..) (((G κ').R _).seq ((G κ').right_top ..) (((G κ').R _).ret _)))
    refine Sim.congr (Sim.pure ?_) rfl ((PMF.pure_bind ..).trans ((congrArg (PMF.map _) ((lift κ' _ _).trans ((congrArg (PMF.map _) r).trans
      (PMF.pure_map ..)))).trans (PMF.pure_map ..)))
    exact .inr ⟨rfl, [], _, _, congrArg (fun T => ((Table.above T, _), _)) (start_table u), (G κ').inv_start n1⟩
  · rintro x ⟨κ, m, w⟩ _ ⟨l, s, t, rfl, z⟩ d
    refine Sim.congr (Sim.map (f := fun r => (r.1, κ, r.2)) (f' := fun r => (r.1.1, (.above κ.1.table, r.1.2), κ, r.2))
      ((goal (G κ) x m w s t l z d).mono ?_))
      ((fixed_raise (G κ) _).trans (fixed_map ..)) ?_
    · rintro a ⟨⟨r, m', s'⟩, t'⟩ (h | ⟨h, ⟨f, rfl⟩, z⟩)
      exacts [.inl h, .inr ⟨h, f, s', t', rfl, z⟩]
    refine (congrArg (PMF.map _) ((lift κ _ t).trans (congrArg (PMF.map _) (lawWith_map ..)))).trans ?_
    exact (congrArg (PMF.map _) (PMF.map_comp ..)).trans (PMF.map_comp ..)
  · rintro o ⟨κ, m, w⟩ _ ⟨l, s, t, rfl, z⟩ -
    obtain ⟨b, -, e⟩ := fin o κ m w
    have e' : fixed (G κ).low _ = _ := run_forges (G κ).low_top κ.1.table o (if rel then t.2 else t.1.mus)
    rw [← low_eq] at e'
    refine e.trans_le (le_of_le_of_eq ?_
      ((val_ret ..).trans ((Up.fin_on ..).trans (congrArg (· true) e'))).symm)
    by_cases c : forgesV (G κ).top κ.1.table o (if rel then m.freed else m.mus)
    · rw [forgesV_mono (l' := if rel then t.2 else t.1.mus) (by cases rel; exacts [z.flags.mus, z.flags.freed]) c, PMF.pure_apply_self]; exact PMF.coe_le_one ..
    · rw [Bool.eq_false_iff.2 c, Bool.false_and, PMF.pure_apply_of_ne false true nofun]; exact zero_le
theorem joins_of (goal : ∀ E (G : Scene E) x, G.Goal x) : Joins := fun E F n N rel B n1 _ _ => by
  beta_reduce
  rw [← chance_comp]
  refine Up.compare' (leftTables F n N rel) (rightTables F n N rel) B B fun g => ?_
  convert worth_joined F n N rel (goal E) n1 (fun z => g (.inl z)) (fun x => g (.inr x)) B using 2
  · congr 1; funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((Sums.sums E n rel).fix a).under (imitate F n N) b) (funext fun z => ?_) (funext fun z => ?_))
    · rcases z with _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Falls.Wide
