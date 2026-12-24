import KeyMoves.Proof.LeadPaths

/-! # What acts and replies tell of the state -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {α : Type}

/-- A run, a place and a state with all secret values struck out. -/
def Run.seen (r : Run T) : Run T := { r with point := 0, mask := 0, share := 0, row := [] }
def Local.seen (x : Local T) : Local T :=
  { seat := x.seat, count := x.count, kept := x.kept, runs := fun n => (x.runs n).map Run.seen, asked := x.asked, claims := x.claims }
def State.seen (s : State T) : State T := { logs := s.logs, bound := s.bound.map fun y => (y.1, 0), place := fun p => (s.place p).seen }

section
variable {s s' s₁ s₁' : State T} {p n : ℕ} {x : Act T} {r r' r₁ r₁' : Run T} {k k' : ℕ → T.V}
theorem Run.Next.seen (a : r.Next D s p n x r₁) (b : r'.Next D s' p n x r₁') (e : r.seen = r'.seen) : r₁.seen = r₁'.seen := by
  obtain ⟨invite, me, out, got, point, rid, th, step, list, disputed, opened, task, node, mask, share, row, seals, coin, rows, opening, offset⟩ := r
  obtain ⟨_, _, _, _, point', _, _, _, _, _, _, _, _, mask', share', row', _, _, _, _, _⟩ := r'
  simp only [Run.seen, Run.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  cases a <;> cases b <;> first | rfl | (dsimp only at *; omega) | skip
  case takeTask.takeTask => subst_vars; rfl
  case roots.roots a f _ _ _ _ _ _ b g _ =>
    cases a.symm.trans b; subst f g
    simp only [Run.seen, Run.mk.injEq, true_and, and_true]; apply Run.nodeKey_congr <;> rfl
  case bindNew.bindNew a _ _ _ _ _ _ b _ _ => cases (a.unique b).2; simp [Run.seen, Run.binds, Run.sets]
  case openCoin.openCoin a _ _ _ _ _ _ _ _ b _ _ _ _ => cases (a.unique b).2; subst_vars; rfl
  case commit.commit a _ _ _ _ _ _ _ _ b _ _ _ _ _ => cases (a.unique b).2; rfl
  case passOffset.passOffset a _ _ _ _ _ _ b _ _ _ => cases (a.unique b).1; rfl
/-- The states agree in all that is seen beside the logs. -/
structure Akin (s s' : State T) : Prop where
  (bound : s.bound.map Prod.fst = s'.bound.map Prod.fst) (place : ∀ p, (s.place p).seen = (s'.place p).seen)
theorem Akin.seat (a : Akin s s') (p) : (s.place p).seat = (s'.place p).seat := by have := congrArg Local.seat (a.place p); exact this
theorem Akin.count (a : Akin s s') (p) : (s.place p).count = (s'.place p).count := by have := congrArg Local.count (a.place p); exact this
theorem Akin.kept (a : Akin s s') (p) : (s.place p).kept = (s'.place p).kept := by have := congrArg Local.kept (a.place p); exact this
theorem Akin.asked (a : Akin s s') (p) : (s.place p).asked = (s'.place p).asked := by have := congrArg Local.asked (a.place p); exact this
theorem Akin.claims (a : Akin s s') (p) : (s.place p).claims = (s'.place p).claims := by have := congrArg Local.claims (a.place p); exact this
theorem Akin.runs (a : Akin s s') (p n) : ((s.place p).runs n).map Run.seen = ((s'.place p).runs n).map Run.seen := congrFun (congrArg Local.runs (a.place p)) n
theorem Akin.run (a : Akin s s') (e : (s.place p).runs n = some r) (e' : (s'.place p).runs n = some r') : r.seen = r'.seen := by
  simpa [e, e'] using a.runs p n
theorem Akin.put (a : Akin s s') {y y' : Local T} (seat : y.seat = y'.seat) (count : y.count = y'.count) (kept : y.kept = y'.kept)
    (runs : ∀ n, (y.runs n).map Run.seen = (y'.runs n).map Run.seen) (asked : y.asked = y'.asked := by first | exact Akin.asked ‹_› _ | rfl)
    (claims : y.claims = y'.claims := by first | exact Akin.claims ‹_› _ | rfl) : ∀ q, ((s.put p y).place q).seen = ((s'.put p y').place q).seen := fun q => by
  simp only [State.put_place]; split
  · simp only [Local.seen, seat, count, kept, runs, asked, claims]
  · exact a.place q
theorem Akin.update (a : Akin s s') {m m' : ℕ} {o o' : Option (Run T)} (e : m = m') (h : o.map Run.seen = o'.map Run.seen) (n) :
    (update (s.place p).runs m o n).map Run.seen = (update (s'.place p).runs m' o' n).map Run.seen := by
  subst e; simp only [update_apply]; split
  exacts [h, a.runs p n]
theorem Akin.next (a : Akin s s') (b : r.Next D s p n x r₁) (b' : r'.Next D s' p n x r₁') (l : s.Live D p n r) (l' : s'.Live D p n r') (m) :
    (Function.update (s.place p).runs n (some r₁) m).map Run.seen = (Function.update (s'.place p).runs n (some r₁') m).map Run.seen :=
  a.update (o := some r₁) (o' := some r₁') rfl (congrArg some (b.seen b' (a.run l.run l'.run))) m
theorem Akin.keep (a : Akin s s') (p l) : ((s.place p).keep l).kept = ((s'.place p).keep l).kept := by simp only [Local.keep, a.kept p, a.count p]
theorem Akin.index (a : Akin s s') {K j K' j'} (b : s.Sits D p K j) (b' : s'.Sits D p K' j') : j = j' :=
  congrArg Prod.snd (Option.some.inj (b.seat.symm.trans ((a.seat p).trans b'.seat)))
set_option maxHeartbeats 1000000 in
theorem Did.alike (d : Did D C k s x s₁) (d' : Did D C k' s' x s₁') (a : Akin s s') : Akin s₁ s₁' := by
  cases d <;> cases d' <;> first
    | exact ⟨a.bound, a.place⟩
    | exact ⟨a.bound, a.put (a.seat _) (a.count _) (a.kept _) (a.runs _)⟩
    | exact ⟨a.bound, a.put (a.seat _) (a.count _) (a.kept _) (a.update rfl rfl)⟩
    | exact ⟨a.bound, a.put (a.seat _) (a.count _) rfl (fun _ => rfl)⟩
    | exact ⟨a.bound, a.put rfl (a.count _) (a.kept _) (a.runs _)⟩
    | exact ⟨a.bound, a.put (a.seat _) (congrArg (· + 1) (a.count _)) (a.kept _) (a.runs _)⟩
    | exact ⟨a.bound, a.put (a.seat _) (congrArg (· + 1) (a.count _)) (a.keep ..) (a.runs _)⟩
    | exact ⟨a.bound, a.put (a.seat _) (a.count _) (a.kept _) (a.next (by assumption) (by assumption) (by assumption) (by assumption))⟩
    | skip
  case invite.invite b _ _ _ _ _ e _ _ _ _ _ _ _ b' _ e' =>
    cases a.index b b'; subst e e'
    refine ⟨a.bound, a.put (a.seat _) (congrArg (· + 1) (a.count _)) (a.keep ..) (a.update (a.count _) (congrArg some ?_))⟩
    simp only [Run.seen, Local.fresh, Local.leaf, Local.toward, a.kept, a.count]
  case openCoins.openCoins l b o _ _ _ l' o' b' =>
    have := congrArg Run.out (a.run l.run l'.run)
    cases o.symm.trans ((congrFun this _).trans o')
    exact ⟨a.bound, a.put (a.seat _) (a.count _) (by rw [a.kept]) (a.next b b' l l')⟩
  case bindNew.bindNew l b ro _ _ _ _ _ ro' _ l' b' =>
    have e := a.run l.run l'.run
    have e₁ := congrArg Run.invite e; have e₂ := congrArg Run.me e; have e₃ := congrArg Run.rid e
    dsimp only [Run.seen] at e₁ e₂ e₃
    cases (ro.unique (by unfold Run.Rows at ro' ⊢; rwa [e₁])).2
    refine ⟨?_, a.put (a.seat _) (a.count _) (a.kept _) (a.next b b' l l')⟩
    simp only [List.map_append, a.bound, Run.binds, List.map_map, e₂, e₃]; rfl
  case bindNew.bindOld l _ _ m _ _ m' l' _ => cases m.symm.trans ((congrArg (·.me.new) (a.run l.run l'.run)).trans m')
  case bindOld.bindNew l _ m _ _ _ _ _ m' l' _ => cases m.symm.trans ((congrArg (·.me.new) (a.run l.run l'.run)).trans m')
  case ask.ask b _ _ e _ _ _ _ b' _ _ e' =>
    cases b.seat.symm.trans ((a.seat _).trans b'.seat); subst e e'
    exact ⟨a.bound, a.put (a.seat _) (congrArg (· + 1) (a.count _)) (a.keep ..) (a.runs _) (by simp only [a.asked, a.count, Local.toward, a.kept])⟩
  case file.file e _ _ _ _ _ _ _ _ _ _ _ _ e' _ _ _ _ _ =>
    cases e.symm.trans ((congrFun (a.asked _) _).trans e')
    exact ⟨a.bound, a.put (a.seat _) (a.count _) (a.kept _) (a.runs _) (by simp only [a.asked]) (by simp only [a.claims])⟩
  case answer.answer b _ _ _ _ _ _ _ _ _ b' _ _ _ =>
    cases a.index b.toSits b'.toSits
    exact ⟨a.bound, a.put (a.seat _) (congrArg (· + 1) (a.count _)) (a.keep ..) (a.runs _)⟩
theorem alike_of_seen (e : s.seen = s'.seen) : Akin s s' :=
  ⟨by simpa [State.seen, Function.comp_def] using congrArg (·.bound.map Prod.fst) e, congrFun (congrArg State.place e)⟩
theorem Akin.seen (a : Akin s s') : s'.seen = { s.seen with logs := s'.logs } := by
  have := congrArg (List.map fun y => (y, (0 : Cell T))) a.bound
  simp only [List.map_map, Function.comp_def] at this
  simp only [State.seen, a.place, this]
end

/-- What is seen after an act with its reply. -/
def sight (D : Design T) (C : Picks T) (x : Act T) (r : Reply T) (σ : State T) : State T := match r with
  | none => σ
  | some y => if h : ∃ s' : State T, ∃ k s, s.seen = σ ∧ Did D C k s x s' then { h.choose.seen with logs := y.2 } else σ
theorem seen_keyed {x : Act T} {z r} (e : TabCan (keyed (real D C) x z) r) : r.2.1.seen = sight D C x r.1 z.1.seen := by
  rcases leads_keyed e.leads with ⟨rfl, -⟩ | ⟨o, a, -, -, e⟩
  · rfl
  have d := Can.did e.can
  have h : ∃ s' : State T, ∃ k s, s.seen = z.1.seen ∧ Did D C k s x s' := ⟨_, _, _, rfl, d⟩
  obtain ⟨k, s, b, d'⟩ := h.choose_spec
  rw [a, sight, dif_pos h]
  exact (d'.alike d (alike_of_seen b)).seen
/-- The environment that also keeps what is seen. -/
def trail (D : Design T) (C : Picks T) : Environment T α → State T → Environment T (α × State T)
  | .ret a, σ => .ret (a, σ)
  | .draw p f, σ => .draw p fun b => trail D C (f b) σ
  | .ask x f, σ => .ask x fun r => trail D C (f r) (sight D C x r σ)
theorem track_calls {A : Environment T α} {m q} (h : Law.Calls m A q) (σ) : Law.Calls m (trail D C A σ) q := by
  induction A generalizing q σ with
  | ret => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb) σ
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) _⟩
theorem bind_congr_can {β : Type} {p : Tab T α} {f g : α → Tab T β} (h : ∀ a, TabCan p a → f a = g a) : p >>= f = p >>= g := by
  show p.bind f = p.bind g
  induction p with
  | ret a => exact h a rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b fun a e => h a ⟨b, e⟩)
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b fun a e => h a ⟨b, e⟩)
theorem track_serve (A : Environment T α) (z l) : (trail D C A z.1.seen).serve (noting (keyed (real D C))) (z, l) =
    (fun b => ((b.1, b.2.1.1.seen), b.2)) <$> A.serve (noting (keyed (real D C))) (z, l) := by
  induction A generalizing z l with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext fun b => ih b z l)
  | ask x f ih =>
    show (noting (keyed (real D C)) x (z, l) >>= fun r => (trail D C (f r.1) (sight D C x r.1 z.1.seen)).serve _ r.2) =
      _ <$> (noting (keyed (real D C)) x (z, l) >>= fun r => (f r.1).serve _ r.2)
    simp only [noting, map_bind, bind_map_left]
    exact bind_congr_can fun r e => by rw [← seen_keyed e]; exact ih _ _ _

end KeyMoves
