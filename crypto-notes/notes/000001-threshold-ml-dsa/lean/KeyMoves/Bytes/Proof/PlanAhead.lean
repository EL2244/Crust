import KeyMoves.Bytes.Proof.PlanKeeps

/-! # The course of a move with an act, in both worlds -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type}
namespace Case
variable {X : Case F} {C : Picks (On T)} {i : Bool} {S : Term T → Prop} {u : Store F} {x : Act (On T)}

theorem lifted (p : Prog (Call F) Call.Ans α) (u) : (lift p).serve (namer X.G) u = p.serve (Store.answer X.G) u := by
  rw [lift, serve_via]; congr; funext c u; exact serve_call ..
/-- The store after the calls ahead of an act. -/
def ahead (X : Case F) (s : State (On T)) (x : Act (On T)) (u : Store F) : Store F := (X.run (pads' X.G.P s x) (X.run (do
  ((← needs X.G.P s x).take (256 + x.strings.length)).forM fun y => do let _ ← y.call) u).2).2
theorem world_act {σ : Type} (f : (ℕ → T.V) → Act (On T) → Proofs → σ → Code F (List (Val (On T)) × List ℕ × σ)) (w : Wire x) (ev) (z : σ × (ℕ → T.V)) :
    world f (.act x ev) z = (fun r => r.elim (none, z) fun r => (some (r.1, r.2.1), r.2.2, x.handed z.2)) <$> (f (x.handed z.2) x ev z.1).run := by
  simp only [world, if_pos w]; cases x <;> rfl
theorem told_act (w : Wire x) (ev) (z : Held T) : solve X.ω (onBytes X.G (toldB X.G C i) (.act x ev) (z, u)) =
    let u₁ := X.ahead z.1.1 x u; let r := X.run (midB C i X.G.P (x.handed z.2) x ev z.1) { u₁ with mode := modeOf X.G z.1.1 x u₁.book }
    ((r.1.map fun a => (a.1, a.2.1)), r.1.elim z fun a => (a.2.2, x.handed z.2), { r.2 with mode := {} }) := by
  simp only [onBytes, toldB, told, if_pos w, serve_seq, solve_map, solve_bind, lifted, tell, serve_call, namer, solve_pure, serve_pure, world_act _ w, serve_map, Bytes.ahead]
  show _ = (_, _, _)
  unfold ahead run
  generalize solve X.ω (Prog.serve _ (midB ..).run _) = r
  rcases r with ⟨_ | a, v⟩ <;> rfl
theorem calls_ready [Easy S] {b l l'} (h : List.Forall₂ (X.Tied b) l l') (le : b ≤ u.book) :
    X.Gives S u (l.forM fun y => do let _ ← y.call) () fun b => ∀ y ∈ l', X.Ready b y := by
  induction h generalizing u with
  | nil => exact .pure nofun
  | @cons y y' l l' t _ ih =>
    have one : ∃ a, X.Gives S u y.call a (X.Ready · y') := by
      replace t := t.up le
      cases y <;> cases y' <;> first | exact t.elim | skip
      exacts [⟨_, (mac_gives t.1 t.2.1 t.2.2).mono fun _ _ q => q.symm⟩, ⟨_, (hash_gives t.2.2.1 t.2.2.2).mono fun _ _ q _ => q⟩]
    obtain ⟨a, one⟩ := one
    show X.Gives S u ((y.call >>= fun _ => pure ()) >>= fun _ => l.forM _) _ _
    refine Gives.bind (one.bind (Q' := (X.Ready · y')) fun _ _ q => .pure q) fun u₁ n q => (ih (le.trans n.le)).mono fun u₂ n' q' z m => (List.mem_cons.1 m).elim ?_ (q' z)
    rintro rfl
    cases z
    exacts [⟨q.1.up n'.le, q.2.up n'.le⟩, fun c => (q c).up n'.le]
theorem Ready.up {b b' : Book F} {y} (h : X.Ready b y) (le : b ≤ b') : X.Ready b' y := by
  cases y
  exacts [⟨h.1.up le, h.2.up le⟩, fun c => (h c).up le]
theorem ahead_next [Easy S] {s o} {P : Term T → Prop} {A : Book F → Prop} (w : X.Wf u) (g : X.Good (X.ahead s x u).book)
    (h : X.Sim S u (needs X.G.P s x) o fun v => List.Forall₂ (X.Tied v.book)) (len : (o.getD []).length ≤ 256 + x.strings.length)
    (pads : ∀ u₁, X.Next S u u₁ → X.Tries (fun σ => S σ ∨ P σ) u₁ (pads' X.G.P s x) A) :
    X.Next (fun σ => S σ ∨ P σ) u (X.ahead s x u) ∧ A (X.ahead s x u).book ∧ ∀ y ∈ o.getD [], X.Ready (X.ahead s x u).book y := by
  have one := h.bind (g := fun _ => some ()) (R' := fun v _ _ => ∀ y ∈ o.getD [], X.Ready v.book y)
    (f := fun l => (l.take (256 + x.strings.length)).forM fun y => do let _ ← y.call) fun u' l l' e _ t => by
      subst e
      rw [List.take_of_length_le (t.length_eq ▸ len)]
      exact Sim.mono (calls_ready t le_rfl) fun _ _ _ _ _ q => q.2
  unfold ahead at g ⊢
  have g₁ := g.down (run_le (run_le w.fit.got _).1 _).2
  obtain ⟨w₁, gr, m⟩ := one w g₁
  generalize X.run _ u = r at *
  have : r.2.signed = u.signed ∧ ∀ y ∈ o.getD [], X.Ready r.2.book y := by
    rcases r with ⟨_ | a, v⟩ <;> rcases o with _ | l
    exacts [⟨m, nofun⟩, m.elim, m.elim, m]
  have n : X.Next S u r.2 := ⟨gr, w₁, ⟨g₁, w₁.fit⟩, this.1⟩
  obtain ⟨n', a⟩ := pads _ n w₁ g
  exact ⟨Next.trans { n with toGrows := gr.mono fun _ => .inl } n', a, fun y m => (this.2 y m).up n'.le⟩

/-- The program makes no act. -/
structure Mute (X : Case F) (C : Picks (On T)) (i : Bool) (p : Tr F α) : Prop where
  out : ∀ y, (X.reply C i p y).2.2 = y.2
namespace Mute
theorem pure (a : α) : X.Mute C i (pure a) := ⟨fun _ => rfl⟩
theorem bind {p : Tr F α} {f : α → Tr F β} (h : X.Mute C i p) (k : ∀ a, X.Mute C i (f a)) : X.Mute C i (p >>= f) :=
  ⟨fun y => by rw [reply_bind, (k _).out, h.out]⟩
theorem map {p : Tr F α} (f : α → β) (h : X.Mute C i p) : X.Mute C i (f <$> p) := by rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem read (σ) : X.Mute C i (Tr.read σ) := ⟨fun y => by rw [Tr.read, reply_call, inner_read]; split <;> rfl⟩
theorem note (l l' g) : X.Mute C i (Tr.note l l' g) := ⟨fun _ => rfl⟩
theorem get (σ) : X.Mute C i (Tr.get X.G σ) := (read σ).map _
theorem mapM {A : Type} (l : List A) {f : A → Tr F α} (h : ∀ a, X.Mute C i (f a)) : X.Mute C i (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
theorem macKey (k) : X.Mute C i (Tr.macKey X.G k) := by unfold Tr.macKey; split; exacts [pure _, (note ..).map _]
theorem uncover (k w) : X.Mute C i (Tr.uncover X.G k w) := (mapM _ fun _ => (get _).map _).bind fun _ => (note ..).bind fun _ => pure _
theorem parts (v ev x y n) : X.Mute C i (Tr.needs X.G v y) ∧ X.Mute C i (Tr.passes X.G v ev n) ∧ X.Mute C i (Tr.mend X.G v x y) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Tr.needs, Tr.passes, Tr.mend, Option.elim]
  all_goals repeat' first
    | with_reducible first | apply pure | apply read | apply note | apply get | apply macKey | apply uncover | apply bind | apply map | apply mapM | intro _
    | split
end Mute
theorem Says.passes_all {b s e} {v : View T} {ev} {l : List (Need T)} (f : X.Fine b) (view : v.state = s.veil) (h : ∀ n ∈ l, X.Ready b n)
    (sigs : ∀ y ∈ v.signed, ∃ n, (y.1, n) ∈ s.logs.sigs ∧ X.Name b y.2 n) : X.Says C i b s e (l.mapM (Tr.passes X.G v ev)) fun a e' =>
      a = (l.map fun n => decide (X.Pass v.signed ev n)) ∧ ∀ n ∈ l, X.Pass v.signed ev n → ∀ e'', e'.book ≤ e''.book → X.Pub b e'' s → X.Proved s n :=
  Says.mapM (Q := fun n b' => X.Pass v.signed ev n → ∀ e'' : Desk F, b' ≤ e''.book → X.Pub b e'' s → X.Proved s n)
    (fun _ _ _ l q p e'' l' => q p e'' (l.trans l')) fun _ _ n m =>
    (Says.passes f view (h n m) sigs).mono fun _ _ _ q => ⟨q.1, fun p _ l pub => q.2 p s (pub.down l) (.refl _)⟩
theorem reply_look (e : Desk F) (z : Held T) : X.reply C i (Tr.act (.look .common .none)) (e, z) = ((some ([X.t (some .common, X.G.H .none)], z.1.1.logs), z.1.1.veil), e, z) := by
  rw [reply_act]; cases i <;> simp [midT, KeyMoves.idealStep, KeyMoves.step, Act.handed, State.Knows, knows]
end Case

end KeyMoves.Bytes
