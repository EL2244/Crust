import Adaptive.JRel
/-! One more act in a replay. -/
namespace Threshold.Moulin
open Skel E2E Classical

theorem rp_rank {α : Type} (q : α → Bool) : ∀ (l : List α) (n : Nat) {x}, l[n]? = some x → q x = true → (l.filter q)[(l.take n).countP q]? = some x
  | [], _, _, a, _ => by simp at a
  | y :: l, 0, x, a, c => by cases a; simp [c]
  | y :: l, n + 1, x, a, c => by
    have := rp_rank q l n (by simpa using a) c
    cases z : q y <;> simp [List.filter_cons, List.countP_cons, z] <;> simpa using this
theorem rp_set {α : Type} (q : α → Bool) : ∀ (l : List α) (n : Nat) {x y}, l[n]? = some x → q y = q x →
    (l.set n y).filter q = if q x then (l.filter q).set ((l.take n).countP q) y else l.filter q
  | [], _, _, _, a, _ => by simp at a
  | z :: l, 0, x, y, a, c => by cases a; cases e : q z <;> simp [List.filter_cons, c, e]
  | z :: l, n + 1, x, y, a, c => by
    have := rp_set q l n (by simpa using a) c
    cases e : q z <;> cases e' : q x <;> simp [List.filter_cons, List.countP_cons, e, e'] at this ⊢ <;> exact this
theorem gives_map_inv {Q A α β : Type} {O : Q → A} {T : Prog Q A α} {f : α → β} {y : β} (h : Gives O (T.map f) y) : ∃ x, Gives O T x ∧ y = f x :=
  Gives.bind_iff.1 h
theorem gives_onto_inv {Q A Q' A' α : Type} {O : Q → A} {O' : Q' → A'} {f : Q → Prog Q' A' A} (hf : ∀ p, Gives O' (f p) (O p)) {T : Prog Q A α}
    {a : α} (h : Gives O' (onto f T) a) : Gives O T a := by
  induction T with
  | ret x => exact h
  | ask p k ih => exact ih _ ((Orc.gives_then (hf p)).1 h)
  | coin d k ih => exact h.elim

variable {X σ : Type} {m : Machine X σ} {O : X → Y} {p : Id} {w w' : World σ} {l : List Act}
theorem Again.congr (a : Again m O p w l) (h1 : w'.secret p = w.secret p) (h2 : w'.files.filter (·.1 = p) = w.files.filter (·.1 = p))
    (h3 : w'.procs.filter (·.who = p) = w.procs.filter (·.who = p)) : Again m O p w' l := by
  unfold Again; rw [h1, h2, h3]; exact a
/-- A replay that ends without processes does not read the secret. -/
theorem redo_none {sec sec' : Bytes} : ∀ {l : List Act} {v : World σ}, Gives O (redoAll m p sec l) v → v.procs = [] → Gives O (redoAll m p sec' l) v
  | [], _, h, _ => h
  | a :: l, v, h, e => by
    obtain ⟨u, h1, h2⟩ := Gives.bind_iff.1 h
    cases a with
    | start c a b =>
      obtain ⟨r, g, rfl⟩ := gives_map_inv h2
      obtain ⟨ev, -, rfl⟩ := gives_map_inv g
      simp at e
    | call j c =>
      refine (redo_none h1 ?_).bind h2
      rw [redo] at h2
      split at h2
      · obtain ⟨r, g, rfl⟩ := gives_map_inv h2
        obtain ⟨ev, -, rfl⟩ := gives_map_inv g
        simpa using e
      · cases h2; exact e
    | copy j =>
      refine (redo_none h1 ?_).bind h2
      cases h2; exact (List.append_eq_nil_iff.1 e).1
theorem own_files {P : Proc σ} (ev : List (Ev σ)) (fs : List (Id × Bytes × Bytes)) :
    (((replies ev).filter (·.2 ≠ [])).map (fun o => (P.who, o.1.take 8813, o.2)) ++ fs).filter (·.1 = p) =
      (if P.who = p then ((replies ev).filter (·.2 ≠ [])).map (fun o => (P.who, o.1.take 8813, o.2)) else []) ++ fs.filter (·.1 = p) := by
  rw [List.filter_append]
  congr 1
  split
  · next e => exact List.filter_eq_self.2 fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact decide_eq_true e
  · next e => exact List.filter_eq_nil_iff.2 fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; simpa using e
theorem own_at {v : World σ} {n P} (a3 : v.procs.map slim = (w.procs.filter (·.who = p)).map slim) (hP : w.procs[n]? = some P) (e : P.who = p) :
    ∃ Z, v.procs[(w.procs.take n).countP (·.who = p)]? = some Z ∧ Z.who = P.who ∧ Z.store = P.store := by
  have k := rp_rank (fun y : Proc σ => decide (y.who = p)) _ _ hP (decide_eq_true e)
  have k2 := congrArg (·[(w.procs.take n).countP (·.who = p)]?) a3
  simp only [List.getElem?_map, k, Option.map_some, Option.map_eq_some_iff] at k2
  obtain ⟨Z, z1, z2⟩ := k2
  exact ⟨Z, z1, Prod.mk.inj z2⟩
theorem Again.call {n P P' c ev} (a : Again m O p w l) (hP : w.procs[n]? = some P) (e : P.who = p)
    (g : Gives O (m.exec c.e P.store ⟨c.inp, c.msg, [], c.coins⟩) ev) (h1 : w'.secret = w.secret)
    (h2 : w'.files = ((replies ev).filter (·.2 ≠ [])).map (fun o => (P.who, o.1.take 8813, o.2)) ++ w.files)
    (h3 : w'.procs = w.procs.set n P') (h4 : slim P' = (P.who, (stored ev).getD P.store)) :
    Again m O p w' (.call ((w.procs.take n).countP (·.who = p)) c :: l) := by
  obtain ⟨v, a1, a2, a3⟩ := a
  obtain ⟨Z, z1, z3, z4⟩ := own_at a3 hP e
  refine ⟨_, h1 ▸ a1.bind (by rw [redo, z1]; dsimp only; unfold World.run; rw [z4]; exact (g.map _).map _), ?_, ?_⟩
  · dsimp only
    rw [h2, own_files, if_pos e, a2, z3]
  · dsimp only
    rw [h3, rp_set _ _ _ hP (by rw [show P'.who = P.who from (Prod.mk.inj h4).1]), if_pos (decide_eq_true e), List.map_set, List.map_set, a3, h4]
    simp only [slim, z3]
theorem Again.copy {n P} (a : Again m O p w l) (hP : w.procs[n]? = some P) (e : P.who = p) :
    Again m O p { w with procs := w.procs ++ [P] } (.copy ((w.procs.take n).countP (·.who = p)) :: l) := by
  obtain ⟨v, a1, a2, a3⟩ := a
  obtain ⟨Z, z1, z3, z4⟩ := own_at a3 hP e
  refine ⟨_, a1.bind rfl, a2, ?_⟩
  dsimp only
  rw [z1, List.filter_append, List.map_append, List.map_append, a3]
  simp [slim, e, z3, z4]
theorem input_priv {W : Num → Com} {e other inp y} (h : w.input W p e other inp = some y) : y.2 = if e = .batch ∨ e = .leave then
    (((w.files.filter (·.1 = p)).find? (·.2.1.take 64 = inp.take 64)).map (·.2.2)).getD [] else [] := by
  have k : (w.files.filter (·.1 = p)).find? (·.2.1.take 64 = inp.take 64) = (w.files.filter fun x => x.2.1.take 64 = inp.take 64).find? (·.1 = p) := by
    rw [List.find?_filter, List.find?_filter]
    congr 1; funext x; simp [Bool.and_comm, and_comm]
  rw [k]
  unfold World.input at h
  dsimp only at h
  generalize List.find? _ _ = f at h ⊢
  cases e <;> simp only [reduceCtorEq, or_self, or_false, false_or, if_false, if_true, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h ⊢
  · obtain ⟨_, -, rfl⟩ := h; rfl
  · obtain ⟨_, rfl, rfl⟩ := h; rfl
  · obtain ⟨_, ⟨_, rfl, rfl⟩, _, -, rfl⟩ := h; rfl
  · split at h
    · cases h
    · simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, _, -, rfl⟩ := h; rfl
theorem Again.start {W : Num → Com} {c : Call} {a b y r} (k : Again m O p w l) (h : w.input W p c.e c.other c.inp = some y)
    (g : Gives O (w.run m ⟨p, c, [], [], m.blank a b⟩ c (w.secret p ++ y.2) fun s _ => w.procs ++ [⟨p, c, [], [], s⟩]) r) :
    Again m O p r.2 (.start c a b :: l) := by
  obtain ⟨v, a1, a2, a3⟩ := k
  obtain ⟨ev, g', rfl⟩ := gives_map_inv g
  rw [input_priv h, ← a2] at g'
  refine ⟨_, a1.bind ((g'.map _).map _), ?_, ?_⟩
  · dsimp only
    rw [own_files (P := ⟨p, c, [], [], m.blank a b⟩), if_pos rfl, a2]
  · dsimp only
    rw [List.filter_append, List.map_append, List.map_append, a3]
    simp
theorem acts_cons (q : Id) (a : Act) (l : List (Id × Act)) (p : Id) : actsOf ((q, a) :: l) p = if q = p then a :: actsOf l p else actsOf l p := by
  unfold actsOf; by_cases e : q = p <;> simp [e]
end Threshold.Moulin
