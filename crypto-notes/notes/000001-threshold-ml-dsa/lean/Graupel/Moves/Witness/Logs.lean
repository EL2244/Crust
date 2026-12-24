import Common.Threshold.Proof.Simulate
import Common.Tools.Law
import Graupel.Moves.Witness.Spec
import Graupel.Proof.TextBase
import Graupel.Witness.RunBase
/-! # Graupel under adaptive corruption across resharing: the logs of the game, and the tie to the notions of Common -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure chance_one law_sure)
open Graupel.Proof.Text (leaves_serve leaves_via)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {α β : Type}

section
variable {Z : Type} {V : Z → Type} {P : α → Prop} {p : Prog Z V α}
theorem skip {P : β → Prop} {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  Leaves.bind (.of_forall (P := fun _ => True) (fun _ => trivial) p) fun a _ => h a
theorem sure_of_leaves {g} (h : Leaves P p) : Sure g p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ih _ (h _)
theorem bind_leaves {f f' : α → Prog Z V β} (h : Leaves P p) (e : ∀ a, P a → f a = f' a) : p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
end

/-! ## One step -/
/-- The machine takes part in the run, as a new party if b holds and as an old signer if not. -/
def Part (b : Bool) : Stage L → Prop
  | .idle => False
  | .greeted o .. | .joined o _ => 128 ≤ o.me.val ↔ b
  | _ => b
/-- The input asks the member s to move the key pk, to its committee if b holds and from it if not. -/
def Asks (pk : PK) (x : Input' L kem) (s : Seat L) (b : Bool) : Prop :=
  s.2.val < L.n s.1 ∧ ∃ o p aux, x = .inl (.reshare ⟨pk, committee o⟩ (committee p) aux) ∧ s.1 = if b then p else o
theorem action_start {c : Core E L} {x : Input' L kem} {q} (e : action c x = some (.start q)) :
    ∃ aux, x = .inl (.reshare ⟨c.table.pk, committee q.old⟩ (committee q.new) aux) := by
  unfold action at e
  split at e
  case h_3 h new P d =>
    dsimp only at e
    split_ifs at e with u
    cases e
    exact ⟨_, by rw [← u.1, ← u.2]⟩
  all_goals first | (split_ifs at e <;> cases e) | cases e
/-- What a step keeps, how a machine comes to a run, and when it deals and stores. -/
structure Form (c : Core E L) (r : ℕ) (x : Input' L kem) (y : (Output ⊕ Reply kem.CT) × Core E L) : Prop where
  (seat : y.2.seat = c.seat) (table : y.2.table = c.table) (other : ∀ r' ≠ r, y.2.runs r' = c.runs r')
  part : ∀ b, Part b (y.2.runs r) → Part b (c.runs r) ∨ Asks c.table.pk x c.seat b
  deals : ∀ v d, y.1 = .inr (.points v d) → Part false (c.runs r)
  stores : ∀ t, y.1 = .inr (.stored t) → Part true (c.runs r)
theorem form (c : Core E L) (r) (x : Input' L kem) : Leaves (Form c r x) (c.step r x) := by
  have put (z : Stage L) : (c.put r z).runs r = z := update_self ..
  have other (z : Stage L) : ∀ r' ≠ r, (c.put r z).runs r' = c.runs r' := fun _ n => update_of_ne n ..
  have refuse : Form c r x (.inr .refused, c) := ⟨rfl, rfl, fun _ _ => rfl, fun _ => .inl, nofun, nofun⟩
  unfold Core.step
  dsimp only
  split
  · exact refuse
  · cases c.held
    exacts [refuse, .map _ (.of_forall (fun _ => ⟨rfl, rfl, fun _ _ => rfl, fun _ => .inl, nofun, nofun⟩) _)]
  next q e =>
    split_ifs with ok; swap; · exact refuse
    cases h : c.role q with
    | none => exact refuse
    | some me =>
      refine .map _ (skip fun _ => skip fun _ => skip fun _ => skip fun _ => ⟨rfl, rfl, other _, fun b n => .inr ?_, nofun, nofun⟩)
      replace n : 128 ≤ me.val ↔ b := (congrArg (Part b) (put _)).mp n
      obtain ⟨aux, e⟩ := action_start e
      unfold Core.role at h
      split_ifs at h with u v <;> cases h
      · exact ⟨u.1 ▸ ok.1 _ u.2.1, _, _, _, e, u.1.trans (if_neg fun t => (n.2 t).not_gt c.seat.2.2).symm⟩
      · exact ⟨v.1 ▸ v.2.1, _, _, _, e, v.1.trans (if_pos (n.1 (Nat.le_add_right ..))).symm⟩
  next m e =>
    have step {o z held} (n : ∀ b, Part b z ∨ (∃ v d, o = .points v d) ∧ b = false ∨ (∃ t, o = .stored t) ∧ b = true → Part b (c.runs r)) :
        Form c r x (Prod.map .inr id (o, { c.put r z with held })) :=
      ⟨rfl, rfl, other _, fun b u => .inl (n b (.inl (put z ▸ u))), fun _ _ u => n _ (.inr (.inl ⟨⟨_, _, Sum.inr.inj u⟩, rfl⟩)),
        fun _ u => n _ (.inr (.inr ⟨⟨_, Sum.inr.inj u⟩, rfl⟩))⟩
    refine .map _ ?_
    unfold advance
    dsimp only
    split
    all_goals repeat' first
      | split_ifs | with_reducible refine skip fun _ => ?_ | with_reducible refine .map _ (.of_forall (fun _ => ?_) _)
      | exact refuse
      | exact step (by rw [‹c.runs r = _›]; simp_all only [Part]; simp)

/-! ## Logs -/
/-- The member s was asked in this run to move the key, to its committee or from it. -/
def Joined (w : Log (scheme F)) (s : Seat L) (run : ℕ) (b : Bool) : Prop :=
  ∃ c, w.Started s run c ∧ Asks w.pub.1.pk (.inl c : Input' L kem) s b
/-- What holds of each log of the game. -/
structure Lawful (w : Log (scheme F)) : Prop where
  once : ∀ s run c c', w.Started s run c → w.Started s run c' → c = c'
  deals : ∀ s run x v d n, .step s run x (.inr (.points v d)) n ∈ w.events → Joined w s run false
  stores : ∀ s run k, w.Noted s run (.key k) → Joined w s run true
theorem Lawful.holds {w : Log (scheme F)} (h : Lawful w) {s} (u : Holds w s) : (model F).Line w false (holding w 0) (holding w s.1) := by
  induction u with
  | dealt j => exact .first
  | @moved s j _ _ _ run run' _ _ _ _ _ _ _ _ held began _ dealt asked _ noted ih =>
    obtain ⟨_, started, old, o, p, aux, e, here⟩ := h.deals _ _ _ _ _ _ dealt
    cases e
    cases h.once _ _ _ _ began started
    obtain ⟨_, started, member, o', p', aux', e, there⟩ := h.stores _ _ _ noted
    cases e
    obtain ⟨-, e, -⟩ := Command.reshare.inj (h.once _ _ _ _ asked started)
    obtain rfl : j.1 = o := here
    obtain rfl : s.1 = p' := there
    rw [e] at began asked
    exact .next ih ⟨_, j, mem_filter.2 ⟨mem_univ _, rfl, old⟩, j, rfl, run, began⟩
      (c' := s) (mem_filter.2 ⟨mem_univ _, rfl, member⟩) ⟨s, rfl, run', _, asked, noted⟩
theorem Lawful.covered {w : Log (scheme F)} (h : Lawful w) {c} (u : Covered w c) :
    (model F).Reach w false (holding w 0) (holding w c) := by
  have reach {k} (l : (model F).Line w false (holding w 0) k) : (model F).Reach w false (holding w 0) k := by
    induction l with
    | first => exact .first
    | next _ s _ _ ih => exact .next ih s
  rcases u with rfl | ⟨j, aux, held, old, -, run, -, -, -, asked, -⟩
  exacts [.first, .next (reach (h.holds held)) ⟨aux, j, mem_filter.2 ⟨mem_univ _, rfl, old⟩, j, rfl, run, asked⟩]
/-- The log is lawful, and the cores fit it. -/
structure Sound (w : Log (scheme F)) (core : Seat L → Core E L) : Prop where
  (log : Lawful w) (seat : ∀ s, (core s).seat = s) (table : ∀ s, (core s).table = w.pub.1)
  (runs : ∀ s run b, Part b ((core s).runs run) → Joined w s run b)
theorem Joined.add {w : Log (scheme F)} {s run b e} (h : Joined w s run b) : Joined (w.add e) s run b :=
  h.imp fun _ u => ⟨u.1.imp fun _ => .imp fun _ => .tail _, u.2⟩
section
variable {w : Log (scheme F)} {core core' : Seat L → Core E L} (h : Sound w core)
include h
theorem Sound.fall (i) : Sound (w.add (.corrupt i)) core := by
  have mem {s run x o n} (m : .step s run x o n ∈ (w.add (.corrupt i)).events) : .step s run x o n ∈ w.events :=
    (List.mem_cons.1 m).resolve_left nofun
  exact ⟨⟨fun _ _ _ _ ⟨_, _, a⟩ ⟨_, _, b⟩ => h.log.once _ _ _ _ ⟨_, _, mem a⟩ ⟨_, _, mem b⟩,
    fun _ _ _ _ _ _ m => (h.log.deals _ _ _ _ _ _ (mem m)).add, fun _ _ _ ⟨_, _, _, m, n⟩ => (h.log.stores _ _ _ ⟨_, _, _, mem m, n⟩).add⟩,
    h.seat, h.table, fun s r b n => (h.runs s r b n).add⟩
theorem Sound.step {i run ek o pk} {x : Input' L kem} (fresh : x.isLeft → ∀ t, ¬ w.Started i run t)
    (f : Form (knowing F ek (core i)) run x (o, core' i)) (same : ∀ s ≠ i, core' s = core s) :
    Sound (w.add (.step i run x o (notes pk o))) core' := by
  have seat : (knowing F ek (core i)).seat = i := h.seat i
  have table : (knowing F ek (core i)).table = w.pub.1 := h.table i
  have split {s r y o' n} (m : .step s r y o' n ∈ (w.add (.step i run x o (notes pk o))).events) :
      (s = i ∧ r = run ∧ y = x ∧ o' = o ∧ n = notes pk o) ∨ .step s r y o' n ∈ w.events :=
    (List.mem_cons.1 m).imp_left fun e => by cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨?_, fun s r y v d n a => ?_, ?_⟩, fun s => ?_, fun s => ?_, fun s r b n => ?_⟩
  · rintro s r c c' ⟨_, _, a⟩ ⟨_, _, b⟩
    rcases split a with ⟨rfl, rfl, rfl, -⟩ | a' <;> rcases split b with ⟨e, e', e'', -⟩ | b'
    · exact (Sum.inl.inj e'').symm
    · exact (fresh rfl _ ⟨_, _, b'⟩).elim
    · subst e e' e''; exact (fresh rfl _ ⟨_, _, a'⟩).elim
    · exact h.log.once _ _ _ _ ⟨_, _, a'⟩ ⟨_, _, b'⟩
  · rcases split a with ⟨rfl, rfl, -, rfl, -⟩ | a'
    exacts [(h.runs _ _ _ (f.deals _ _ rfl)).add, (h.log.deals _ _ _ _ _ _ a').add]
  · rintro s r k ⟨_, _, _, a, n⟩
    rcases split a with ⟨rfl, rfl, -, -, rfl⟩ | a
    swap; · exact (h.log.stores _ _ _ ⟨_, _, _, a, n⟩).add
    obtain ⟨t, rfl⟩ : ∃ t, o = .inr (.stored t) := by
      rcases o with o | o <;> cases o <;> first | exact ⟨_, rfl⟩ | simp [notes] at n
    exact (h.runs _ _ _ (f.stores _ rfl)).add
  all_goals rcases eq_or_ne s i with rfl | e
  · exact f.seat.trans seat
  · exact same s e ▸ h.seat s
  · exact f.table.trans table
  · exact same s e ▸ h.table s
  swap; · exact (h.runs _ _ _ (same s e ▸ n)).add
  rcases eq_or_ne r run with rfl | e
  swap; · exact (h.runs _ _ _ (f.other r e ▸ n :)).add
  refine (f.part b n).elim (fun n => (h.runs _ _ _ n).add) fun u => ?_
  rw [seat, table] at u
  obtain ⟨member, o', p, aux, rfl, e⟩ := u
  exact ⟨_, ⟨_, _, .head _⟩, member, o', p, aux, rfl, e⟩
end
theorem form_step (i run x u) (m : History E L kem) : Leaves (fun y => ∃ ek o, ∃ m' : History E L kem,
    Form (knowing F ek m.1.1) run x (o, m'.1.1) ∧ y = ((o, notes m.1.1.table.pk o), m')) ((scheme F).step i run x u m) := by
  refine skip fun ek => leaves_via (Leaves.map _ ((leaves_serve (form (knowing F ek m.1.1) run x) ..).mono fun y f => ?_)) _
  exact ⟨ek, y.1.1, _, f, rfl⟩
/-- The cores of a state of the game. -/
abbrev coresOf (g : Config (scheme F)) (s : Seat L) : Core E L := (g.state s : History E L kem).1.1
theorem Sound.answer {g : Config (scheme F)} (h : Sound g.log (coresOf g)) (x) :
    Leaves (fun r => Sound r.2.log (coresOf r.2)) ((model F).answer x g) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact fun _ => h
  all_goals rw [Model.answer]; split_ifs with ok
  any_goals exact h
  swap; · exact h.fall i
  refine skip fun u => Leaves.bind (leaves_serve (form_step i run x u _) _ _) ?_
  rintro ⟨_, z⟩ ⟨ek, o, m, f, rfl⟩
  exact h.step ok.2.2 ((congrArg (fun m : History E L kem => Form _ run x (o, m.1.1)) (dif_pos rfl)).mpr f)
    fun s e => congrArg (fun m : History E L kem => m.1.1) (dif_neg e)

/-! ## Runs of the game -/
attribute [local irreducible] rings AfterKeygen.dealing Tamper.Short
/-- What holds of each state of the game in three stages, for the public key pk. No step comes before the change. -/
def Kept (pk : PK) (s : Play F) : Prop :=
  Sound s.g.log (coresOf s.g) ∧ s.κ.table.pk = pk ∧ (¬ s.changed → ∀ e ∈ s.g.log.events, ∃ i, e = .corrupt i)
theorem sound_first {k t name x} {w : Log (scheme F)} (pub : w.pub.1 = t) (h : ∀ e ∈ w.events, ∃ i, e = .corrupt i) :
    Sound w fun s => (first F k t name x s).1.1 :=
  have no {s run y o n} (m : .step s run y o n ∈ w.events) : False := nomatch (h _ m).choose_spec
  ⟨⟨fun _ _ _ _ ⟨_, _, m⟩ => (no m).elim, fun _ _ _ _ _ _ m => (no m).elim, fun _ _ _ ⟨_, _, _, m, _⟩ => (no m).elim⟩,
    fun _ => rfl, fun _ => pub.symm, fun _ _ _ => False.elim⟩
theorem Kept.answer {pk test x} (y) (s : Play F) (h : Kept pk s) : Leaves (fun r => Kept pk r.2) (answer F S test x y s) := by
  obtain ⟨a, b, κ, d, g, l, f⟩ := s
  rcases y with (y | d) | c
  · cases b
    swap; · exact .map _ ((h.1.answer y).mono fun _ u => ⟨u, h.2.1, fun n => (n rfl).elim⟩)
    rcases y with z | ⟨i, run, y⟩ | i | ⟨c, y⟩
    · exact fun _ => h
    · exact h
    · refine Leaves.map _ (Leaves.map _ ?_)
      rw [Model.answer]
      split_ifs
      exacts [⟨h.1.fall i, h.2.1, fun n e m => (List.mem_cons.1 m).elim (⟨i, ·⟩) (h.2.2 n e)⟩, h]
    · refine Leaves.map (p := (model F).answer (.ideal c y) g) _ ?_
      rw [Model.answer]
      split_ifs <;> exact h
  · cases a <;> cases b
    any_goals exact h
    exact ⟨sound_first rfl (h.2.2 nofun), h.2.1, fun n => (n rfl).elim⟩
  · cases a
    exacts [fun _ => h, h]
theorem kept_serve {test} (p : Prog (Call F S) (Replies F S) α) (k κ x) : Leaves (fun r => Kept (Keys.table κ).pk r.2)
    (p.serve (answer F S test x) ⟨false, false, κ, none, ⟨⟨(κ.table, k.1), []⟩, first F k κ.table 0 x, k.1, ∅⟩, [], []⟩) :=
  Leaves.serve _ Kept.answer p _ ⟨sound_first rfl nofun, rfl, fun _ => nofun⟩
theorem lawful_played {test} (A : Given L kem → Prog (Call F S) (Replies F S) α) :
    Leaves (fun r => Lawful r.2.g.log) (played F S test A) :=
  skip fun k => skip fun y => (kept_serve _ k y.1 y.2).mono fun _ h => h.1.log
theorem lines : Lines := fun _ _ _ _ _ _ A => chance_one _ fun _ => sure_of_leaves (.map _ ((lawful_played A).mono
  fun _ h => ⟨fun _ => h.holds, fun _ u => ⟨h.covered u, u.imp_right fun ⟨j, aux, m, _, e, _⟩ => ⟨j.1, h.holds m, aux, e.trans (card_le_card fun c m =>
    mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left fun v => ⟨c, rfl, v⟩)))⟩⟩⟩))
variable (F S) in
/-- The run, with the verdict on the signature. -/
def judged (test : Test E) (A : Adversary F S) : Prog (Query kem.CT) Query.Ans (Prop × (Bytes × Sig) × Play F) :=
  played F S test A >>= fun r => (·, r) <$> (scheme F).verify r.2.g.log.pub r.2.κ.table.pk r.1.1 r.1.2
/-- The winning condition, with fit in place of Fit. -/
def Wins (fit : Log (scheme F) → Prop) (new : List (Release.Entry L) → Log (scheme F) → Bytes → Prop)
    (y : Prop × (Bytes × Sig) × Play F) : Prop := let s := y.2.2
  s.changed ∧ Short s.κ ∧ (∀ h ∈ s.handle, h ∉ s.formed) ∧ fit s.g.log ∧ y.1 ∧ new s.record s.g.log y.2.1.1
theorem chance_eq (test new) (A : Adversary F S) :
    chance F S test new A = (Env.random Query.law).Pr (Wins Fit new <$> judged F S test A) := by
  unfold chance judged played
  simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg _ (bind_congr fun k => bind_congr fun y => bind_leaves (kept_serve _ k y.1 y.2) fun r h => ?_)
  rw [h.2.1]; rfl
theorem varied_eq (fit new) (A : Adversary F S) :
    varied F S fit new A = (Env.random Query.law).Pr (Wins fit (fun _ => new) <$> judged F S (fun _ _ _ _ _ => True) A) := by
  unfold varied judged
  simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rfl

/-! ## The counts -/
theorem honest_iff {w : Log (scheme F)} {h c} : (model F).Honest w h c ↔ ¬ w.Corrupt c := by
  simp [Model.Honest, Log.Party, scheme, model]
/-- In a committee with few falls, the fallen parties alone do not reach the threshold. -/
theorem one_of {w : Log (scheme F)} {r P} (few : #{j | w.Corrupt (r, j)} < L.t r) (e : (model F).Enough w (holding w r) P) :
    ∃ c : Seat L, c.1 = r ∧ P c := by
  by_contra no
  refine (few.trans_le (le_trans e (card_le_card_of_injOn Prod.snd (fun c m => ?_) fun c m c' m' e => ?_))).false
  · obtain ⟨m, u⟩ := mem_filter.1 (mem_coe.1 m)
    obtain ⟨rfl, -⟩ := (mem_filter.1 m).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, not_not.1 (honest_iff.not.1 (u.resolve_left fun p => no ⟨c, rfl, p⟩))⟩)
  · exact Prod.ext ((mem_filter.1 (mem_filter.1 (mem_coe.1 m)).1).2.1.trans (mem_filter.1 (mem_filter.1 (mem_coe.1 m')).1).2.1.symm) e
theorem enough_mono {w : Log (scheme F)} {h P P'} (e : (model F).Enough w h P) (l : ∀ c, P c → P' c) : (model F).Enough w h P' :=
  e.trans (card_le_card fun c n => mem_filter.2 ((mem_filter.1 n).imp_right (.imp_left (l c))))
theorem later : Later := fun _ _ _ F S test A _ did => by
  rw [chance_eq, chance_eq]
  have law := law_sure Query.law (p := judged F S test A) (P := fun y => Lawful y.2.2.g.log) fun _ =>
    sure_of_leaves ((lawful_played A).bind fun _ h => .map _ (.of_forall (fun _ => h) _))
  refine Env.pr_mono_map _ _ fun y m ⟨a, b, c, fit, valid, new⟩ => ⟨a, b, c, fit, valid, fun z r covered ⟨q, names, enough, all, exact⟩ => ?_⟩
  obtain ⟨s, rfl, -, held⟩ := one_of (fit r covered) enough
  exact new z _ ((law y m).holds held) ⟨q, names, enough_mono enough fun _ => And.left, fun c n v => (all c n v).1, exact⟩
theorem weaker : Weaker := fun _ _ _ F S A => by
  rw [forge, chance_eq, varied_eq]
  refine Env.pr_mono_map _ _ fun y _ ⟨a, b, c, fit, valid, new⟩ => ⟨a, b, c, fit, valid, fun z r covered ⟨q, names, enough, _⟩ => ?_⟩
  obtain ⟨s, -, ⟨i, -, run, asked, -⟩, -⟩ := one_of (fit r covered) enough
  exact new i run q asked names.2
end Graupel.Reshare.Moves.Control
