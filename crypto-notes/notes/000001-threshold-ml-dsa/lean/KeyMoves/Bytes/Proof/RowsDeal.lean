import KeyMoves.Bytes.Proof.RowsKit

/-! # Bytes and symbols: the deal, and hashes of cells -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

variable {X}
/-- What the seed gives on the table. -/
def dealtOn (X : Case F) (R : Rings (On T)) (seed : Key (On T)) (f f' : ℕ) (l : Role) : List (Cell (On T)) × T.B :=
  let x := R.pt l.index; let coef (a b : ℕ) := (X.t (some seed, X.G.H (.coef (min a b) (max a b)))).1
  if l.new then ((List.range (f' + 1)).map fun b => poly ((List.range (f' + 1)).map (coef · b)) x, 0) else
    ([poly (coef 0 0 :: (List.range f).map fun a => (X.t (some seed, X.G.H (.low a))).1) x], poly ((List.range (f + 1)).map fun a => (X.t (some seed, X.G.H (.coin a))).1.2) x)
theorem val_dealt (R seed f f' l) : val X.t (KeyMoves.dealt X.G.D R seed f f' l) = some (dealtOn X R seed f f' l) := by
  unfold KeyMoves.dealt dealtOn
  split
  · rw [val_bind, val_mapM _ _ _ _ fun b _ => by rw [val_map, val_mapM _ _ _ _ fun a _ => by rw [val_map, val_read]; rfl]; rfl]; rfl
  · simp only [val_bind, val_map, val_read, Option.map_some, Option.bind_some]
    rw [val_mapM _ _ _ _ fun a _ => by rw [val_map, val_read]; rfl, Option.bind_some, val_mapM _ _ _ _ fun a _ => by rw [val_map, val_read]; rfl]; rfl
def padsOn (X : Case F) (r : KeyMoves.Run (On T)) (l i j : Role) (c : ℕ) : List (Cell (On T)) × T.B :=
  ((List.range c).map fun a => (X.t (some (r.key X.G.D l), X.G.H (.deal r.rid i j a))).1, (X.t (some (r.key X.G.D l), X.G.H (.coinPad r.rid i j))).1.2)
theorem val_pads (r : KeyMoves.Run (On T)) (l i j c) : val X.t (r.pads X.G.D l i j c) = some (padsOn X r l i j c) := by
  rw [KeyMoves.Run.pads, val_bind, val_mapM _ _ _ _ fun a _ => by rw [val_map, val_read]; rfl]; rfl
theorem dealt_gives {S} [Easy S] {u : Store F} {seed seed'} (h : X.Key u.book seed seed') (R f f' l) :
    X.Gives S u (dealt R seed f f' l) (dealtOn X R seed' f f' l) fun _ => True := by
  have read {v} (n : u.book ≤ v.book) (w : Word (On T)) (e : ∀ b : Book F, b.word X.G w = w) (a : X.G.aim (X.G.H w) = none) (c : X.G.paired (X.G.H w) = false)
      (p : (Term.hash w).plain = true) (q : ∀ g, w ≠ .weights g) : X.Gives S v (value seed w) (X.t (some seed', X.G.H w)) fun _ => True :=
    value_gives (fun b _ _ => e b) (under_plain (h.up n) a c) p (by cases w <;> first | rfl | exact absurd rfl (q _))
  unfold dealt dealtOn
  split
  · refine (Gives.mapM (Q := fun _ _ => True) (fun _ => .true) fun u₁ n₁ c _ => ?_).bind fun _ _ _ => .pure trivial
    exact ((Gives.mapM (Q := fun _ _ => True) (fun _ => .true) fun u₂ n₂ a _ => (read (n₁.trans n₂).le _ (fun _ => rfl) (by simp [Scene.aim]) (by simp [Scene.paired])
      rfl (by simp)).map _).map _).mono fun _ _ _ => trivial
  · refine ((read le_rfl _ (fun _ => rfl) (by simp [Scene.aim]) (by simp [Scene.paired]) rfl (by simp)).map _).bind fun u₁ n₁ _ => ?_
    refine (Gives.mapM (Q := fun _ _ => True) (fun _ => .true) fun u₂ n₂ a _ => (read (n₁.trans n₂).le _ (fun _ => rfl) (by simp [Scene.aim]) (by simp [Scene.paired])
      rfl (by simp)).map _).bind fun u₂ n₂ _ => ?_
    exact (Gives.mapM (Q := fun _ _ => True) (fun _ => .true) fun u₃ n₃ a _ => (read ((n₁.trans n₂).trans n₃).le _ (fun _ => rfl) (by simp [Scene.aim])
      (by simp [Scene.paired]) rfl (by simp)).map _).bind fun _ _ _ => .pure trivial
variable (X)

theorem step_deal (p m) : X.StepOk C i (.deal p m) := StepOk.untested rfl fun k u u₁ s s' tr b₀ ev st base le mode => ⟨fun _ _ => False, by
  simp only [Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, deal, KeyMoves.deal, val_bind, val_guard, val_pure]
  refine Done.bind (rowsRun_sim base.rel base.fine) ?_
  rintro u₂ ⟨r, old, new⟩ ⟨r', old', new'⟩ - n ⟨lv, hs, rows, rfl, rfl, rows'⟩
  have fl := lv.rel.fields base.fine
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := fl.values
  have fine := lives_fine lv base
  dsimp only at *
  refine Done.bind (Sim.guard (by rw [fl.me])) ?_
  rintro u₃ _ _ - n₃ ⟨old?, -⟩
  replace n := n.trans n₃
  rw [val_mapM _ _ _ _ fun l _ => by rw [val_bind, val_dealt, Option.bind_some, val_bind, val_pads, Option.bind_some, val_pure], Option.bind_some]
  refine Done.given (Gives.mapM (Q := fun _ _ => True) (fun _ => .true) fun v n' l _ => seed_gives.bind fun v₁ n₁ q => (dealt_gives (key_of q n₁.wf.fit) _ _ _ _).bind
    fun v₂ n₂ _ => (pads_gives (lv.rel.up (((n.trans n').trans n₁).trans n₂).le) fine (by omega) base.zero _ _ _ _).bind fun _ _ _ => .pure trivial) fun u₄ n₄ _ => ?_
  replace n := n.trans n₄
  refine Done.given ((seedHash_gives (i := r.me.index) (fine_lt fine)).eq' (by rw [← old?])) fun u₅ n₅ q => .of (.pure ?_)
  replace n := n.trans n₅
  refine ⟨by simp only [fl.others, fl.sets, fl.me, padsOn, Scene.com_f]; rfl, (base.rel.up n.fine n.le).putRun (.some (rows_next (lv.rel.up n.le) n.fine (by omega) rows (by omega)
    ((fl.th (by omega)).up n.le) (fl.seals.up n.le) ⟨v2, v3, v4, v5, v6, v7, v8⟩)), fun z a => n.le.2 ((base.sealed z).2 a), nofun, .inl nofun, by simp, by simp [n.signed, Case.signs],
    [X.str (.seed p m r.me.index)], by simp [Tr.join, Case.signs, bits], fun e _ => ?_⟩
  simp only [Tr.form, veil_runs, lv.run', Option.map_some, Option.elim_some, show r'.veil.me = r.me from fl.me]
  exact (Says.get n.fine q trivial nofun).map fun _ _ _ a => ⟨by rw [a.1], nofun⟩⟩

variable {X C}
/-- A new party binds no cell under a salt that is spent. -/
theorem unspent {k : ℕ → T.V} {s : State (On T)} {tr} (h : Trace X.G.D C k (s :: tr)) {p m r K u} (e : (s.place p).runs m = some r) (h2 : r.step = 2)
    (new : r.me.new = true) : ¬ X.Spent s tr (KeyMoves.saltOf X.G.D p r.rid K u) := by
  have w : Was (s :: tr) p m r := .head e
  have fine := h.fine w
  have same {n r₁} (a : Was (s :: tr) p n r₁) (c : 2 ≤ r₁.step) (rid : r₁.rid = r.rid) (new₁ : r₁.me.new = true) : n = m := by
    refine ((h.same_rid X.G.H_inj a w c (by omega) rid).2.2.2 ?_).2
    have := (Prod.mk.inj (Option.some.inj ((h.seat_of_run a).symm.trans (h.seat_of_run w)))).2
    generalize r₁.me = x, r.me = y at *
    cases x; cases y; simp_all
  rintro (a | a)
  · obtain ⟨y, hy, a⟩ := List.mem_map.1 a
    obtain ⟨q, n, r₁, _, _, _, w₁, -, step, new₁, -, rfl⟩ := (h.bound_iff X.G.H_inj).1 hy
    simp only [KeyMoves.saltOf, Key.prf.injEq, Key.salts.injEq, Scene.D_H, X.G.H_inj.eq_iff, Word.salt.injEq] at a
    obtain ⟨rfl, rid, -⟩ := a
    obtain rfl := same w₁ (by omega) rid new₁
    have := (h.rises w₁ e).1; omega
  rcases a p r.rid K u rfl (fine_lt fine) with ⟨q, n, r₁, old₁, new₁, w₁, rows, rid, h8⟩ | ⟨n, r₁, w₁, c, rid, new₁, gone⟩
  · obtain ⟨inv, -, task, -⟩ := h.same_rid X.G.H_inj w₁ w (by omega) (by omega) rid
    obtain ⟨-, -, who, a, -⟩ := h.passed X.G.H_inj w₁ rows h8
    obtain ⟨t, -, -, me, -⟩ := fine.task (by omega)
    obtain ⟨w₂, me₂, step, rid₂, -⟩ := a r.me (by simpa only [KeyMoves.Run.cast, KeyMoves.Run.sets, task] using me) (by simpa only [KeyMoves.Run.Good, inv] using fine.good)
    obtain ⟨c, d⟩ := (h.same_rid X.G.H_inj w₂ w (by omega) (by omega) (rid₂.trans rid)).2.2.2 me₂
    rw [c, d] at w₂
    have := (h.rises w₂ e).1; omega
  · obtain rfl := same w₁ c rid new₁
    rw [e] at gone; cases gone
theorem gives_narrow {α : Type} {S S₁ : Term T → Prop} {u : Store F} {c : Code F α} {a Q} (h : X.Gives S₁ u c a Q) (i : ∀ σ, S₁ σ → S σ) :
    X.Gives S u c a fun b => Q b ∧ ∀ σ, b.Has σ → u.book.Has σ ∨ S₁ σ := fun w g => by
  obtain ⟨w', gr, m⟩ := h w g
  refine ⟨w', gr.mono i, ?_⟩
  revert m; rcases (X.run c u).1 with _ | x <;> intro m
  exacts [m, ⟨m.1, m.2.1, m.2.2, gr.new⟩]
theorem seals_gives {S : Term T → Prop} {u : Store F} {l : List ℕ} {salt : ℕ → Key (On T)} {cell : ℕ → Cell (On T)} (nd : l.Nodup) (inj : Injective salt)
    (m : u.mode.sealing = true) (h : ∀ a ∈ l, u.book.Has (.key (salt a)) ∧ ¬ u.book.Has (.seal (salt a)) ∧ ¬ u.book.Has (.cell (salt a) (cell a)) ∧ S (.seal (salt a))) :
    X.Gives S u ((l.map fun a => (a, X.own (salt a), cell a)).mapM fun y => (y.1, ·) <$> sealOf y.2.1 y.2.2)
      (l.map fun a => (a, .honest (.own (X.str (.seal (salt a)))))) fun b => ∀ a ∈ l, b.Has (.seal (salt a)) ∧ (salt a, cell a) ∈ b.sealed := by
  induction l generalizing u with
  | nil => exact .pure nofun
  | cons a l ih =>
    refine .intro fun w _ => ?_
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨a₁, a₂, a₃, a₄⟩ := h a (by simp)
    rw [List.map_cons, List.mapM_cons]
    refine ((gives_narrow (seal_bind (S := (· = .seal (salt a))) (key_of a₁ w.fit) m ⟨a₂, a₃⟩ rfl) fun σ e => e ▸ a₄).map _).bind fun u₁ n q => ?_
    refine (ih nd (n.mode ▸ m) fun c mc => ?_).bind fun u₂ n' q' => .pure fun c mc => (List.mem_cons.1 mc).elim
      (fun e => e ▸ ⟨q.1.1.up n'.le, n'.le.2 q.1.2⟩) (q' c)
    obtain ⟨c₁, c₂, c₃, c₄⟩ := h c (by simp [mc])
    exact ⟨c₁.up n.le, fun e => (q.2 _ e).elim c₂ fun e => na (inj (Term.seal.inj e) ▸ mc), fun e => (q.2 _ e).elim c₃ nofun, c₄⟩
theorem stays_seal {b : Book F} {k} (h : b.Has (.seal k)) (f : X.Fit b) : X.Stays b (·.seal X.G (.honest (.own (X.str (.seal k))))) (.honest k) := fun c l g => by
  simp only [Book.seal, stays_found h f (s := X.str (.seal k)) rfl c l g]
theorem stays_seedHash {b : Book F} {p m j} (h : b.Has (.seed p m j)) (f : X.Fit b) : X.Stays b (·.seedHash X.G j (.own (X.str (.seed p m j)))) (.seed p m) :=
  fun c l g => by simp [Book.seedHash, Book.via, stays_found h f (s := X.str (.seed p m j)) rfl c l g]

end KeyMoves.Bytes
