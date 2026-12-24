import RobustTables.Witness.Batches.Run.Plan

/-! # An honest run of a batch on messages: rules that follow the coordinator move by move -/
noncomputable section
namespace RobustTables.Batch.Witness.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Extra)
open RobustTools.Witness.Batch (Fn Sure host begin sure_bind sure_map sure_pure)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {X : Rules F ∅ C'} {α β : Type}
  {Q : Type} {A : Q → Type} {N : ℕ} {late : Bool} {W : Ports E Q A} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds} {g : Fn E} {h : Host E A}

variable (g h) in
/-- All runs end in the test, under the function `g` for the hashes of batches and on all answers of the other oracles. -/
def Always : Code Y Q A α → E.Mem × E.Held → (α → E.Mem × E.Held → Prop) → Prop
  | .ret a, e, Φ => Φ a e
  | .draw _ k, e, Φ => ∀ b, Always (k b) e Φ
  | .ask (.inl z) k, e, Φ => Sure g (h z e) fun r => Always (k r.1) r.2 Φ
  | .ask (.inr _) k, e, Φ => ∀ r, Always (k r) e Φ
variable {e : E.Mem × E.Held}
theorem always_pure {a : α} {Φ : α → E.Mem × E.Held → Prop} (x : Φ a e) : Always (Y := Y) g h (pure a) e Φ := x
theorem Always.bind {x : Code Y Q A α} {f : α → Code Y Q A β} {Φ} (a : Always g h x e fun r e' => Always g h (f r) e' Φ) : Always g h (x >>= f) e Φ := by
  induction x generalizing e with
  | ret a' => exact a
  | draw l k ih => exact fun b => ih b (a b)
  | ask z k ih => rcases z with z | z; exacts [Sure.mono a fun r => ih r.1, fun r => ih r (a r)]
theorem Always.map {x : Code Y Q A α} {f : α → β} {Φ} (a : Always g h x e fun r e' => Φ (f r) e') : Always g h (f <$> x) e Φ := a.bind
theorem Always.mono {x : Code Y Q A α} {Φ Ψ} (a : Always g h x e Φ) (i : ∀ r e', Φ r e' → Ψ r e') : Always g h x e Ψ := by
  simpa using Always.map (f := id) (Φ := Ψ) (by
    induction x generalizing e with
    | ret a' => exact i _ _ a
    | draw l k ih => exact fun b => ih b (a b)
    | ask z k ih => rcases z with z | z; exacts [Sure.mono a fun r => ih r.1, fun r => ih r (a r)])
theorem always_lift {x : Prog Q A α} {Φ} (a : Sure g (x.serve h e) fun r => Φ r.1 r.2) : Always (Y := Y) g h (lift x) e Φ := by
  induction x generalizing e with
  | ret a' => exact a
  | draw l k ih => exact fun b => ih b (a b)
  | ask z k ih => exact Sure.mono (sure_bind.1 a) fun r => ih r.1
theorem always_party {x : Y.firm.Whole α} {Φ} (a : ∀ r, Φ r e) : Always g h (party (Q := Q) (A := A) x) e Φ := by
  induction x with
  | ret a' => exact a a'
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem always_draws {l : List β} {f : β → Code Y Q A α} {Φ} (hf : ∀ b Ψ, (∀ r, Ψ r e) → Always g h (f b) e Ψ) (a : ∀ r, Φ r e) : Always g h (l.mapM f) e Φ := by
  induction l generalizing Φ with
  | nil => exact a _
  | cons b l ih => rw [List.mapM_cons]; exact .bind (hf _ _ fun _ => .bind (ih fun _ => a _))
theorem Always.sure {x : Code Y Q A α} {Φ} (a : Always g h x e Φ) (ν : (z : Inner Y) → PMF z.Val) : Sure g ((aside ν x).serve h e) fun r => Φ r.1 r.2 := by
  suffices ∀ T, Sure g ((x.serve (keeps ν) T).serve h e) fun r => Φ r.1.1 r.2 by rw [aside, serve_map]; exact sure_map.2 (this _)
  induction x generalizing e with
  | ret a' => exact fun _ => a
  | draw l k ih => exact fun T b => ih b (a b) T
  | ask z k ih =>
    intro T
    rcases z with z | z
    · exact sure_bind.2 (Sure.mono a fun r x => ih r.1 x T)
    · change Sure g ((keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2).serve h e) _
      simp only [keeps]
      split
      exacts [ih _ (a _) _, fun b => ih _ (a b) _]

variable (X N late W key υ g h) in
/-- All runs of the player from these states end in the test. -/
def Goes (P : Player Y E α) (s : Home Y) (e : E.Mem × E.Held) (Φ : α → Home Y → E.Mem × E.Held → Prop) : Prop :=
  Always g h (P.serve (turns X N late W key υ) s) e fun r e' => Φ r.1 r.2 e'
variable {s : Home Y}
theorem Goes.bind {P : Player Y E α} {f : α → Player Y E β} {Φ} (a : Goes X N late W key υ g h P s e fun r s' e' => Goes X N late W key υ g h (f r) s' e' Φ) :
    Goes X N late W key υ g h (P >>= f) s e Φ := by unfold Goes; rw [serve_seq]; exact Always.bind a
theorem Goes.map {P : Player Y E α} {f : α → β} {Φ} (a : Goes X N late W key υ g h P s e fun r => Φ (f r)) : Goes X N late W key υ g h (f <$> P) s e Φ := a.bind
theorem Goes.mono {P : Player Y E α} {Φ Ψ} (a : Goes X N late W key υ g h P s e Φ) (i : ∀ r s' e', Φ r s' e' → Ψ r s' e') : Goes X N late W key υ g h P s e Ψ :=
  Always.mono a fun _ _ => i _ _ _
theorem Goes.seq {P : Player Y E α} {f : α → Player Y E β} {Φ Ψ} (a : Goes X N late W key υ g h P s e Φ)
    (i : ∀ r s' e', Φ r s' e' → Goes X N late W key υ g h (f r) s' e' Ψ) : Goes X N late W key υ g h (P >>= f) s e Ψ := (a.mono i).bind
theorem goes_asks {x : Turn Y E} {Φ} (a : Always g h (turn X N late W key υ x s) e fun r e' => Φ r.1 r.2 e') : Goes X N late W key υ g h (asks x) s e Φ := by
  unfold Goes asks; rw [serve_call]; exact a
/-- Actions in turn, each of which changes the view `loc` of its own party alone. -/
theorem goes_all {γ : Type} (loc : p.Party → Home Y → E.Mem × E.Held → γ) {S : Finset p.Party} {z : p.Party → β} {f : p.Party → Player Y E β}
    {I : Home Y → E.Mem × E.Held → Prop} {B : p.Party → γ → Prop} {D : p.Party → β → γ → Prop}
    (step : ∀ j ∈ S, ∀ s e, I s e → B j (loc j s e) → Goes X N late W key υ g h (f j) s e fun r s' e' =>
      I s' e' ∧ D j r (loc j s' e') ∧ ∀ l ≠ j, loc l s' e' = loc l s e) (hI : I s e) (hB : ∀ j ∈ S, B j (loc j s e)) :
    Goes X N late W key υ g h (all S z f) s e fun r s' e' => I s' e' ∧ (∀ j ∈ S, D j (r j) (loc j s' e')) ∧ ∀ j ∉ S, r j = z j := by
  suffices ∀ (l : List p.Party) (z s e), l.Nodup → (∀ j ∈ l, j ∈ S) → I s e → (∀ j ∈ l, B j (loc j s e)) →
      Goes X N late W key υ g h (l.foldlM (fun t j => update t j <$> f j) z) s e fun r s' e' =>
        I s' e' ∧ (∀ j ∈ l, D j (r j) (loc j s' e')) ∧ ∀ j ∉ l, r j = z j ∧ loc j s' e' = loc j s e from
    (this _ z s e (nodup_toList S) (fun _ => mem_toList.1) hI fun j hj => hB j (mem_toList.1 hj)).mono fun r s' e' ⟨a, b, d⟩ =>
      ⟨a, fun j hj => b j (mem_toList.2 hj), fun j hj => (d j (mt mem_toList.1 hj)).1⟩
  intro l
  induction l with
  | nil => exact fun z s e _ _ a _ => ⟨a, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons j l ih =>
    intro z s e nd sub a b
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    rw [List.foldlM_cons]
    refine .bind (.map ((step j (sub j List.mem_cons_self) s e a (b j List.mem_cons_self)).mono fun r s' e' ⟨a', d, k⟩ => ?_))
    have ne {i} (hi : i ∈ l) : i ≠ j := fun x => nj (x ▸ hi)
    refine (ih _ s' e' nd (fun i hi => sub i (List.mem_cons_of_mem _ hi)) a' fun i hi => k i (ne hi) ▸ b i (List.mem_cons_of_mem _ hi)).mono
      fun r' s'' e'' ⟨a'', d', k'⟩ => ⟨a'', fun i hi => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · rw [(k' i nj).1, (k' i nj).2, update_self]; exact d
      · exact d' i hi
    · obtain ⟨x, y⟩ := not_or.1 (mt List.mem_cons.2 hi)
      exact ⟨(k' i y).1.trans (update_of_ne x ..), (k' i y).2.trans (k i x)⟩

/-! ## Single moves -/
variable (b : Behind X W h)
include b
theorem always_ask {z Φ} (a : Sure g (host X.profile z e) fun r => Φ r.1 r.2) : Always (Y := Y) g h (lift (W.ask z)) e Φ := always_lift (by rwa [b.ask])
theorem goes_hash {z Φ} (a : Φ (show Extra.Call.Ans E (.inl z) from g z) s e) : Goes X N late W key υ g h (asks (.hash z)) s e Φ :=
  goes_asks (.map (always_ask b (by rcases z with z | z <;> exact a)))
theorem goes_post {j z Φ} (a : Sure g (host X.profile (.inr (z.ask j 1)) e) fun r => (∀ y, r.1 ≠ .locked y) ∧ Φ r.1 s r.2) :
    Goes X N late W key υ g h (post j z) s e Φ := by
  refine .map (goes_asks (.bind (always_ask b (Sure.mono a fun ⟨r, e'⟩ ⟨x, y⟩ => ?_))))
  cases r <;> first | exact y | exact absurd rfl (x _)
/-- What a lock changes of the memory. -/
structure Locks (s s' : Home Y) (j : p.Party) (lot : Name) : Prop where
  same : s'.held = s.held ∧ s'.fixed = s.fixed ∧ s'.salts = s.salts ∧ s'.runs = s.runs ∧ s'.has = s.has
  stage : s'.front.stage = update s.front.stage j (update (s.front.stage j) lot .locked)
  under : s'.under = update s.under j (update (s.under j) lot 1)
theorem goes_lock {j z Φ rid o} (run : s.runs j 1 = some (rid, o)) (fresh : s.front.stage j (Y.lot rid o.crew) = .fresh)
    (a : Sure g (host X.profile (.inr (z.ask j 1)) e) fun r => (∃ y, r.1 = .locked y) ∧ ∀ s', Locks s s' j (Y.lot rid o.crew) → Φ r.1 s' r.2) :
    Goes X N late W key υ g h (post j z) s e Φ := by
  refine .map (goes_asks (.bind (always_ask b (Sure.mono a fun ⟨r, e'⟩ ⟨⟨y, x⟩, k⟩ => ?_))))
  dsimp only at x k ⊢
  subst x
  simp only [run, if_pos fresh]
  refine .map ?_
  unfold rooted
  cases late
  · obtain ⟨out, pk⟩ := b.peek j 1 e'
    simp only [Bool.false_eq_true, if_false, bind_assoc]
    refine Always.bind (always_lift ?_)
    rw [pk]
    exact Always.bind (always_party fun _ => Always.bind (Always.map (always_party fun _ => Always.bind (always_party fun _ => k _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩))))
  · exact Always.bind (Always.map (always_draws (fun _ _ x _ => x _) fun _ => Always.bind (always_party fun _ => k _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩)))
theorem goes_collect {j Φ rid o out} (run : s.runs j 1 = some (rid, o)) (locked : s.front.stage j (Y.lot rid o.crew) = .locked) (under : s.under j (Y.lot rid o.crew) = 1)
    (ho : e.2.out j 1 = some out) (a : ∀ s' : Home Y, s'.salts = s.salts ∧ s'.runs = s.runs ∧ s'.under = s.under →
      s'.front.stage = update s.front.stage j (update (s.front.stage j) (Y.lot rid o.crew) .ready) →
      s'.has = update s.has j (s.has j ∪ {y | o.Makes Y rid y}) → Φ True s' e) : Goes X N late W key υ g h (asks (.collect j 1)) s e Φ := by
  refine goes_asks ?_
  simp only [turn, run, Option.elim, if_pos (And.intro locked under)]
  refine .bind (always_ask b ?_)
  obtain ⟨m, u⟩ := e
  rw [show host X.profile (.inr (.result j 1)) (m, u) = pure (.result (u.out j 1), m, u) from rfl, show u.out j 1 = _ from ho]
  cases late
  · exact a _ ⟨rfl, rfl, rfl⟩ rfl rfl
  · exact Always.bind (Always.map (always_party fun _ => a _ ⟨rfl, rfl, rfl⟩ rfl rfl))

end RobustTables.Batch.Witness.Run
