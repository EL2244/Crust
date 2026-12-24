import Seed.Proof.EpochKept
import Seed.Proof.EpochSeen
/-! # The adversary of the session's game that plays an epoch -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}

open Session.Frame (Safe Coined Ruled)

abbrev Fresh (w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) (Y : Type) := w.seed.τ.Run → U → Y
abbrev Rest (w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) (Lb : Type) :=
  w.keys.Draws × Timelock.Word × Bool × Timelock.Tables Lb C
abbrev SeedProg (w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) (Y : Type) :=
  Prog w.seed.Call (Session.Frame.Call.Reply Y)
def ask (x : w.seed.Call) : w.SeedProg Y (x.Reply Y) := call x
/-- The reply that the reduction passes on: with a table of its own, it answers tests of seeds from it. -/
def relay (g : Option (w.Fresh Y)) : (x : w.seed.Call) → x.Reply Y → x.Reply Y
  | .testSeed r u, a => a.map fun y => (g.map (· r u)).getD y
  | _, a => a
def marks (r : w.seed.τ.Run) : List R → w.SeedProg Y Unit
  | [] => pure ()
  | u :: l => marks r l >>= fun _ => ask (.tail r (w.row u)) >>= fun _ => pure ()
def tailAt0 (r : w.seed.τ.Run) (u v : R) : w.SeedProg Y (Fin 205 → Zp) :=
  if v = u then (fun a : Option (p.Tail (w.row v)) => (a.map (Setup.tail205 p)).getD 0) <$> ask (.testTail r (w.row v))
  else (fun a : Option (p.Tail (w.row v)) => (a.map (Setup.tail205 p)).getD 0) <$> ask (.tail r (w.row v))
def pointAt (r : w.seed.τ.Run) (j : Zp) : w.SeedProg Y (R × Fin 205 → Zp) :=
  (fun a : Option ((v : V) → p.Tail v) => (a.map w.tails).getD 0) <$> ask (.tailPoint r j)
def leftOf (s : w.seed.State) (r : w.seed.τ.Run) : Left R :=
  (p.committee r.1 \ Session.dom (p := p) r.1 r.2, 0, {j ∈ p.committee r.1 | Coined s r j true})
/-- How the reduction answers. Its session state holds the book and the log alone. -/
def answer (g : Option (w.Fresh Y)) (e : w.Rest Lb) : (x : w.Call Lb) → w.State Lb → w.SeedProg Y (x.Reply Y × w.State
    Lb)
  | .seed x, s => if Barred s x then pure (none, s) else
      (fun a => (some (relay g x a), { s with seed := Session.Frame.track (rule := Safe) s.seed x a })) <$> ask x
  | .start r u, s =>
    let b := s.seed.book.step Safe (.testTail r (w.row u))
    if s.named = none ∧ p.committee r.1 = w.keys.base.committee ∧ p.f r.1 = f ∧ (∃ j, Coined s.seed r j false) ∧
      (r, w.row u) ∈ b.tailTests ∧ Owned s.seed.book r then
      ask (.testTail r (w.row u)) >>= fun _ => marks r (univ.erase u).toList >>= fun _ => pure (true, { s with
        seed := { s.seed with book := (univ.erase u).toList.foldr (fun u b => b.step Safe (.tail r (w.row u))) b }
        named := some (r, u, leftOf s.seed r), keys := (w.game (leftOf s.seed r)).init })
    else pure (false, s)
  | .keys x, s => match s.named with
    | some (r, u, θ) => if Taken r s θ x then
        gather (tailAt0 r u) 0 univ.toList >>= fun a => gather (pointAt r) 0 univ.toList >>= fun b =>
          let θ : Left R := (θ.1, fun j q => if j = 0 then a q.1 q.2 else b j q, θ.2.2)
          pure (some (Game.reply (w := w.game θ) e.1 s.keys false x),
            { s with keys := Game.step (w := w.game θ) e.1 s.keys false x })
      else pure (none, s)
    | none => pure (none, s)
  | .seal x, s => pure (host false false (choice inferInstance, e) (.seal x) s)
instance : Finite (w.Rest Lb) :=
  have : Finite (Timelock.Tables Lb C) := inferInstance
  inferInstance
instance : Fintype (w.Rest Lb) := .ofFinite _
instance : Fintype (w.Fresh Y) := .ofFinite _
def toSeed (own : Bool) (𝒜 : w.Adversary Y Lb) (E : Bool → Bool → Prop) : w.SeedProg Y Bool := do
  let g ← sample (unif (w.Fresh Y))
  let e ← sample (unif (w.Rest Lb))
  let r ← 𝒜.serve (answer (if own then some g else none) e) {}
  pure (decide (E r.1 e.2.2.1))

theorem answer_calls (o : w.seed.Call → Bool) (h1 : ∀ r v, o (.tail r v) = false) (h2 : ∀ r v, o (.testTail r v) =
    false)
    (h3 : ∀ r j, o (.tailPoint r j) = false) (g : Option (w.Fresh Y)) (e : w.Rest Lb) (x : w.Call Lb) (s) :
    (answer g e x s).Calls o (1 * (w.on o (fun _ => false) (fun _ => false) x).toNat) := by
  rw [one_mul]
  cases x with
  | seed x => exact .ite (.pure _ _) (Prog.Calls.call _).map
  | start r u =>
    refine .ite (.bind_le (.call_zero (h2 _ _) 0) (fun _ => .bind_le (a := 0) ?_ (fun _ => .pure _ 0) le_rfl) le_rfl)
      (.pure _ _)
    induction (univ.erase u).toList with
    | nil => exact .pure _ _
    | cons v l ih => exact .bind_le ih (fun _ => .bind_le (.call_zero (h1 _ _) 0) (fun _ => .pure _ 0) le_rfl) le_rfl
  | keys x =>
    simp only [answer]
    split
    · exact .ite (.bind_le (calls_gather (fun _ => .ite (Prog.Calls.call_zero (h2 _ _) 0).map
        (Prog.Calls.call_zero (h1 _ _) 0).map) _ _) (fun _ => .bind_le (calls_gather
          (fun _ => (Prog.Calls.call_zero (h3 _ _) 0).map) _ _) (fun _ => .pure _ 0) le_rfl) le_rfl) (.pure _ _)
    · exact .pure _ _
  | «seal» x => exact .pure _ _
theorem toSeed_calls (o : w.seed.Call → Bool) (h1 : ∀ r v, o (.tail r v) = false) (h2 : ∀ r v, o (.testTail r v) =
    false)
    (h3 : ∀ r j, o (.tailPoint r j) = false) (own : Bool) {𝒜 : w.Adversary Y Lb} (E) {n : ℕ}
    (hn : 𝒜.Calls (w.on o (fun _ => false) fun _ => false) n) : (toSeed own 𝒜 E).Calls o n :=
  .sample_bind fun _ => .sample_bind fun _ => .bind_le (.serve (k := 1) (answer_calls o h1 h2 h3 _ _) hn _)
    (fun _ => .pure _ 0) (by omega)

/-- The session's draws with the table g in the place of the fresh seeds. -/
def put (z : w.seed.Draws Y) (g : Option (w.Fresh Y)) : w.seed.Draws Y := { z with freshSeed := g.getD z.freshSeed }
abbrev onS (z : w.seed.Draws Y) (real : Bool) (x : w.seed.Call) (t : w.seed.State) : x.Reply Y × w.seed.State :=
  (Session.Frame.reply z t real (Session.Frame.step z t Safe x) x, Session.Frame.step z t Safe x)
theorem law_ask (z : w.seed.Draws Y) (real : Bool) (x : w.seed.Call) (t : w.seed.State) :
    lawWith (fun y t => .pure (onS z real y t)) (ask x) t = .pure (onS z real x t) := lawWith_call _ _ _
theorem step_idle {z : w.seed.Draws Y} {t : w.seed.State} {x : w.seed.Call} (h : t.book.move x = t.book)
    (h1 : ∀ π y, x ≠ .round π y) (h2 : ∀ y, x ≠ .fix y) : Session.Frame.step z t Safe x = t := by
  have e := Session.Frame.Book.step_of_move (rule := Safe) h
  cases x <;> first | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _) | exact congrArg ({ t with book := · }) e

/-- What the named run keeps in the book and in the phase. -/
structure Named (t : w.seed.State) (τ : w.keys.State) (r : w.seed.τ.Run) (u : R) : Prop where
  test : (r, w.row u) ∈ t.book.tailTests
  tails : ∀ v ≠ u, (r, w.row v) ∈ t.book.tails
  record : t.record r ≠ none
  exposed : τ.exposed ⊆ w.seed.exposedIn t.book.exposedTail r
  calm : Calm τ
structure Rel (z : w.seed.Draws Y) (σ s : w.State Lb) (t : w.seed.State) : Prop where
  seed : σ.seed = t
  path : ∃ xs, t = Session.Frame.after Safe z xs
  ruled : Ruled t.book
  book : s.seed.book = t.book ∧ s.seed.log = t.log
  keys : s.keys = σ.keys
  held : s.held = σ.held
  named : s.named.map (fun n => (n.1, n.2.1, n.2.2.1, n.2.2.2.2)) = σ.named.map fun n => (n.1, n.2.1, n.2.2.1,
      n.2.2.2.2)
  unset : σ.named = none → t.book.tailTests = ∅
  set : ∀ n ∈ σ.named, Named t σ.keys n.1 n.2.1

theorem record_step {z : w.seed.Draws Y} {t : w.seed.State} {r} (h : t.record r ≠ none) (x : w.seed.Call) :
    (Session.Frame.step z t Safe x).record r ≠ none := by
  cases x <;> simp only [Session.Frame.step] <;> (try exact h)
  · split
    · dsimp only; split_ifs
      · nofun
      · exact h
    · exact h
  · split_ifs <;> exact h
theorem Named.step {z : w.seed.Draws Y} {t τ r u} (h : Named (w := w) t τ r u) (x : w.seed.Call) :
    Named (Session.Frame.step z t Safe x) τ r u := by
  obtain ⟨a, b, c, -⟩ := t.book.step_mono x
  rw [← Session.Frame.book_step (z := z)] at a b c
  exact ⟨c h.test, fun v hv => b (h.tails v hv), record_step h.record x,
    h.exposed.trans (Session.Frame.exposedIn_mono' a r), h.calm⟩
theorem law_marks (z : w.seed.Draws Y) (real : Bool) (r) (l : List R) (t : w.seed.State) :
    lawWith (fun y t => .pure (onS z real y t)) (marks r l) t =
      .pure ((), l.foldr (fun u s => Session.Frame.step z s Safe (.tail r (w.row u))) t) := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [marks, lawWith_seq, ih, PMF.pure_bind, lawWith_seq, law_ask, PMF.pure_bind]; rfl
theorem marked {z : w.seed.Draws Y} {r} (l : List R) {t : w.seed.State} {b : w.seed.Book} (e : b = t.book) (h : Ruled b)
    (hp : ∃ xs, t = Session.Frame.after Safe z xs) (hl : ∀ v ∈ l, (r, w.row v) ∉ b.tailTests) :
    let t' := l.foldr (fun u s => Session.Frame.step z s Safe (.tail r (w.row u))) t
    l.foldr (fun u b => b.step Safe (.tail r (w.row u))) b = t'.book ∧ t'.log = t.log ∧ t'.record = t.record ∧
      (∃ xs, t' = Session.Frame.after Safe z xs) ∧ Ruled t'.book ∧ t'.book.tailTests = b.tailTests ∧
      ∀ v ∈ l, (r, w.row v) ∈ t'.book.tails := by
  induction l with
  | nil => exact ⟨e, rfl, rfl, hp, e ▸ h, e ▸ rfl, nofun⟩
  | cons u l ih =>
    obtain ⟨a1, a2, a3, ⟨xs, a4⟩, a5, a6, a7⟩ := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
    have := a5.tail (a6 ▸ hl u List.mem_cons_self)
    refine ⟨congrArg (Session.Frame.Book.step Safe · _) a1, a2, a3, ⟨.tail r (w.row u) :: xs, congrArg
        (Session.Frame.step z · Safe (.tail r (w.row u))) a4⟩,
      a5.step _, (congrArg (·.tailTests) this).trans a6, fun v hv => ?_⟩
    change _ ∈ (Session.Frame.Book.step Safe _ _).tails
    rw [this]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (a7 v hv)
theorem kept_iff (hw : w.Ok N B B' ε η η') {z : w.seed.Draws Y} {xs} {r} (hr : (Session.Frame.after Safe z xs).record
    r ≠ none)
    (j : Zp) : (kept z (Session.Frame.after Safe z xs) r j).isSome ↔ Coined (Session.Frame.after Safe z xs) r j
        true := by
  have hi := Session.Frame.inv_after (rule := Safe) (z := z) (xs := xs) hw.seed
  rw [Session.Frame.coined_iff hw.seed]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨π, c1, c2, c3, e⟩ := kept_some hy
    unfold Session.carry at e
    split_ifs at e with d
    exact ⟨π, Prod.ext c1 c3, c2, d.1, fun _ => d.2⟩
  · rintro ⟨π, a1, a2, a3, a4⟩
    have r7 := (hi.good π).passed.1 a3
    have e := ((hi.good π).joins (by omega)).1
    have e3 : ((Session.Frame.after Safe z xs).mem π).joins = r.2 := congrArg Prod.snd a1
    rw [kept_at (π := π) (e3 ▸ a2 ▸ e) (congrArg Prod.fst a1) a2 e3, Session.carry, if_pos ⟨a3, a4 rfl⟩]
    rfl
end Seed.Epoch.Frame
