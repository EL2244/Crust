import KeyMoves.Proof.Born
import KeyMoves.Proof.SetupLoads
import KeyMoves.Proof.ShiftTools

/-! # Salts and padded loads over time -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {t : Pos T → Val T} {st s s' : State T} {tr : List (State T)} {p j : ℕ} {a : Act T}
  {o : Order T} {name : T.Name} {l : Load T}

theorem Did.salt_new (d : Did D C k s a s') {y} (e : (s'.place p).salt = some y) : (s.place p).salt = some y ∨
    ∃ K j G x, s.Member D p K j G ∧ s.Admits D p y.2.2 x j ∧ ((s.place p).rows.lookup y.2.1).isSome ∧ y.1 = (p, (s.place p).count) ∧
      (s'.place p).count = (s.place p).count + 1 := by
  cases d <;> first | exact .inl e | exact .inl (put_had (·.salt) e rfl) | skip
  all_goals rcases put_cases (P := fun z => z.salt = some y) e with ⟨rfl, e⟩ | ⟨-, e⟩ <;> first | exact .inl e | cases e | skip
  · exact .inl (Option.filter_eq_some_iff.1 e).1
  · exact .inr ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, rfl, by simp⟩
/-- When a salt was drawn, its set-up was admitted and the key was born. -/
theorem Trace.salt_from (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {y} (e : (s.place p).salt = some y) :
    y.1.1 = p ∧ y.1.2 < (s.place p).count ∧ ∃ s₀ ∈ tr, (s₀.place p).count = y.1.2 ∧ y.2.2 ∈ s₀.past.admitted ∧
      ∃ G, (s₀.place p).gen = some G ∧ (s₀.births G.key).isSome := by
  refine h.all (P := fun s => (s.place p).salt = some y → y.1.1 = p ∧ y.1.2 < (s.place p).count ∧ _) nofun (fun s₀ pre a s₁ f h₀ d ih e => ?_) hs e
  rcases d.salt_new e with e | ⟨K, j, G, x, m, ad, row, y1, c⟩
  · exact ⟨(ih e).1, (ih e).2.1.trans_le (d.count p), (ih e).2.2⟩
  · obtain ⟨row, e⟩ := Option.isSome_iff_exists.1 row
    exact ⟨by rw [y1], by rw [y1, c]; exact Nat.lt_succ_self _, s₀, f.subset (by simp), by rw [y1], h₀.admitted (.head _) ad.setup ad.admitted,
      G, m.gen, h₀.row_born hH (.head _) m.gen (mem_of_lookup e)⟩

theorem TraceOn.all (h : TraceOn D C k t tr) {P : State T → Prop} (start : P {})
    (step : ∀ st x o st', st ∈ tr → val t (KeyMoves.step D C k x st) = some (o, st') → P st → P st') (hs : s ∈ tr) : P s := by
  induction h generalizing s with
  | start => cases List.mem_singleton.1 hs; exact start
  | step _ b ih =>
    have ih {s} := @ih s fun st x o st' m => step st x o st' (.tail _ m)
    exact (List.mem_cons.1 hs).elim (fun e => e ▸ step _ _ _ _ (by simp) b (ih (.head _))) ih
  | stay _ ih =>
    have ih {s} := @ih s fun st x o st' m => step st x o st' (.tail _ m)
    exact (List.mem_cons.1 hs).elim (fun e => e ▸ ih (.head _)) ih
/-- A padded load began at round 1, on a salt, a stored point and the point of the mask. -/
def Began (D : Design T) (t : Pos T → Val T) (tr : List (State T)) (p : Place) (name : T.Name) (l : Load T) : Prop := ∃ s₀ ∈ tr, ∃ j G x nc row,
    s₀.Member D p l.order.K j G ∧ s₀.Admits D p l.order.su x j ∧ (s₀.place p).salt = some (nc, l.order.source, l.order.su) ∧
    (s₀.place p).rows.lookup l.order.source = some row ∧ l.order.gen = D.H (.genesis G) ∧ (j, nc) ∈ l.order.preparers.zip l.order.salts ∧
    l.wire = row.point - x.drawnV D t (D.at p) l.order.su (D.forest x.K x.kind x.L) j (.mask name) (·.1.1)
theorem TraceOn.load_from (h : TraceOn D C k t tr) (hs : s ∈ tr) (e : (s.place p).loads name = some l) : Began D t tr p name l := by
  refine h.all (P := fun s => ∀ l, (s.place p).loads name = some l → Began D t tr p name l) nofun (fun s₀ a out s₁ m c ih l e => ?_) hs l e
  rcases (Did.of_val c).loads e with e' | ⟨rfl, rfl, -⟩ | ⟨v, l₀, own, -, e', -, rfl⟩
  · exact ih l e'
  swap; · exact ih l₀ e'
  simp only [KeyMoves.step, sendTerm, val_bind, val_some?, val_guard, val_drawn, val_padding, val_pure, Option.bind_eq_some_iff, Option.some.injEq,
    exists_eq_left'] at c
  obtain ⟨⟨K, j, G⟩, mem, ⟨x, j', y⟩, ad, ⟨nc, source, su⟩, salt, row, src, _, g, c⟩ := c
  have mem := (Can.of_val mem).member
  obtain ⟨ad', hy⟩ := (Can.of_val ad).admitted
  dsimp only at mem ad' hy g c; subst hy
  obtain ⟨g1, rfl, g3, -, -, -, -, g4⟩ := by simpa only [ite_eq_iff, reduceCtorEq, and_false, or_false, and_true] using g
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj g3
  rw [← (Prod.mk.inj c).2] at e
  simp only [State.put_self, update_self, Option.some.injEq] at e
  exact ⟨s₀, m, j, G, x, nc, row, mem, same_line mem ad', salt, src, g1, g4, (congrArg Load.wire e).symm⟩

/-- The salt of the place in this request is used up. -/
def State.Spent (s : State T) (p : Place) (o : Order T) : Prop := ∃ K j nc, (s.place p).seat = some (K, j) ∧ (j, nc) ∈ o.preparers.zip o.salts ∧
  o.preparers.Nodup ∧ nc.2 < (s.place p).count ∧ ∀ y ∈ (s.place p).salt, y.1 ≠ nc
theorem Did.spent (d : Did D C k s a s') (h : s.Spent p o) : s'.Spent p o := by
  obtain ⟨K, j, nc, a, b, c, e, f⟩ := h
  refine ⟨K, j, nc, d.before.seat _ _ a, b, c, e.trans_le (d.count p), fun y hy => ?_⟩
  rcases d.salt_new hy with hy | ⟨-, -, -, -, -, -, -, y1, -⟩
  · exact f y hy
  · rintro rfl; rw [y1] at e; exact lt_irrefl _ e
theorem Trace.load_spent (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) (e : (s.place p).loads name = some l) : s.Spent p l.order := by
  refine h.all (P := fun s => ∀ l, (s.place p).loads name = some l → s.Spent p l.order) nofun (fun s₀ pre a s₁ f h₀ d ih l e => ?_) hs l e
  rcases d.loads e with e' | ⟨rfl, -, -⟩ | ⟨v, l₀, own, -, e', -, rfl⟩
  · exact d.spent (ih l e')
  swap; · exact d.spent (ih l₀ e')
  clear e; generalize l.order = o at d
  cases d with | sendTerm member _ salt _ _ _ nodup _ _ _ me =>
  exact ⟨_, _, _, by simpa using member.seat, me, nodup, by simpa using (h₀.salt_from hH (.head _) salt).2.1, by simp⟩
theorem zip_unique {X Y : Type} {l : List X} {m : List Y} (h : l.Nodup) {a b b'} (e : (a, b) ∈ l.zip m) (e' : (a, b') ∈ l.zip m) : b = b' := by
  obtain ⟨i, hi, u⟩ := List.getElem_of_mem e; obtain ⟨j, hj, v⟩ := List.getElem_of_mem e'
  simp only [List.getElem_zip, Prod.mk.injEq] at u v
  obtain rfl := (h.getElem_inj_iff).1 (u.1.trans v.1.symm)
  exact u.2.symm.trans v.2
/-- A request is loaded once, its reply is taken once, and a load that is gone does not come back. -/
theorem Trace.load_once (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (sp : s.Spent p o)
    (e : (st.place p).loads (D.H (.order o)) = some l) : ∃ l₀, (s.place p).loads (D.H (.order o)) = some l₀ ∧ (l₀.last ≠ none → l = l₀) := by
  refine (Trace.ind (P := fun st tr => s ∈ st :: tr → st.Spent p o ∧ ∀ l, (st.place p).loads (D.H (.order o)) = some l →
    ∃ l₀, (s.place p).loads (D.H (.order o)) = some l₀ ∧ (l₀.last ≠ none → l = l₀)) (fun m => ?_) (fun _ _ _ ih m => ih (by simpa using m))
    (fun s₀ pre x s₁ _ d ih m => ?_) h hs).2 l e
  · cases List.mem_singleton.1 m; exact ⟨sp, nofun⟩
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨sp, fun l e => ⟨l, e, fun _ => rfl⟩⟩
  refine ⟨d.spent (ih m).1, fun l e => ?_⟩
  rcases d.loads e with e' | ⟨rfl, nm, -⟩ | ⟨v, l₁, own, -, e', last, rfl⟩
  · exact (ih m).2 l e'
  · obtain ⟨K, j, nc, a, b, c, -, f⟩ := (ih m).1
    obtain rfl := Word.order.inj (hH nm)
    clear e nm; generalize l.order = o at *
    cases d with | sendTerm member _ salt _ _ _ _ _ _ _ me =>
    cases a.symm.trans member.seat
    exact (f _ salt (zip_unique c me b)).elim
  · obtain ⟨l₀, a, b⟩ := (ih m).2 l₁ e'
    exact ⟨l₀, a, fun n => (n (b n ▸ last)).elim⟩

end KeyMoves
