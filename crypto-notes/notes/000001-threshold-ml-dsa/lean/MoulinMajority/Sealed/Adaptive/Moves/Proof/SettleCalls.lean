import MoulinMajority.Sealed.Adaptive.Moves.Proof.SettleTie
/-! # Triples for the calls of the books -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- The game and the shelf, as the reduction meets them. -/
def right : (x : Call G) → Stand G × Shelf G → Low G (x.Ans × Stand G × Shelf G)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> down (Stand.answerLate x.1 s.1)
  | .inr (.inl x), s => (fun r => (r.1, s.1, r.2)) <$> up (x.serve s.2)
  | .inr (.inr c), s => (·, s) <$> peek c
structure St (G : Setup) where (z : Stand G) (u : Shelf G) (γ : Ghost G) (d : Dict G)
def Post (d : Dict G) (Q : α → St G → Prop) (r : α × Stand G × Shelf G × Used G) (r' : α × Stand G × Shelf G) (T : Lt G) (T' : Tb G) : Prop :=
  ∃ γ : Ghost G, r = (r'.1, r'.2.1, blank r'.2.2, γ.used) ∧ Tie γ r'.2.2 T T' ∧ Q r'.1 ⟨r'.2.1, r'.2.2, γ, d⟩
/-- The program runs alike on both sides from s, and its result and last state meet Q. -/
def Tc (p : Calls G α) (s : St G) (Q : α → St G → Prop) : Prop :=
  Sim (Tie s.γ s.u) (p.serve (lazyHost true) (s.z, blank s.u, s.γ.used)) (p.serve right (s.z, s.u)) (Post s.d Q)
variable {s : St G} {Q Q' : α → St G → Prop}
theorem Tc.ret {a : α} (h : Q a s) : Tc (pure a) s Q := Sim.ret fun _ _ t => ⟨s.γ, rfl, t, h⟩
theorem Tc.bind {p : Calls G α} {f : α → Calls G β} {R : β → St G → Prop} (h : Tc p s Q) (h' : ∀ a s', s'.d = s.d → Q a s' → Tc (f a) s' R) :
    Tc (p >>= f) s R := by
  unfold Tc; rw [serve_then, serve_then]
  refine Sim.bind h fun r r' => Sim.of fun T T' ⟨γ, e, t, q⟩ => ?_
  subst e
  exact (h' _ ⟨_, _, γ, s.d⟩ rfl q).mono (fun _ _ e => e.1 ▸ e.2 ▸ t) fun _ _ _ _ x => x
theorem Tc.mono {p : Calls G α} (h : Tc p s Q) (u : ∀ a s', s'.d = s.d → Q a s' → Q' a s') : Tc p s Q' :=
  Sim.mono h (fun _ _ x => x) fun _ _ _ _ ⟨γ, e, t, q⟩ => ⟨γ, e, t, u _ _ rfl q⟩
theorem Tc.map {p : Calls G α} {R : β → St G → Prop} (f : α → β) (h : Tc p s fun a => R (f a)) : Tc (f <$> p) s R := h.bind fun _ _ _ q => .ret q
theorem Tc.draw (q : PMF β) {k : β → Calls G α} (h : ∀ b, Tc (k b) s Q) : Tc (.draw q k) s Q := fun T T' W W' u v =>
  (lazy_drawn _ _ _).trans_le ((avg_le_avg fun b _ => h b T T' W W' u v).trans (lazy_drawn _ _ _).ge)
theorem tc_ask (x : Call G) {Q : x.Ans → St G → Prop}
    (h : Sim (Tie s.γ s.u) (lazyHost true x (s.z, blank s.u, s.γ.used)) (right x (s.z, s.u)) (Post s.d Q)) :
    Tc (.ask x .ret) s Q := h.bind fun _ _ => .ret fun _ _ q => q
/-- The same for the books' own calls, which pass through the dictionary. -/
def Tr (p : Deeds G α) (s : St G) (Q : α → St G → Prop) : Prop := Tc (p.serve (translate false) s.d) s fun r s' => Q r.1 { s' with d := r.2 }
theorem Tr.ret {a : α} (h : Q a s) : Tr (pure a) s Q := Tc.ret h
theorem Tr.bind {p : Deeds G α} {f : α → Deeds G β} {R : β → St G → Prop} (h : Tr p s Q) (h' : ∀ a s, Q a s → Tr (f a) s R) : Tr (p >>= f) s R := by
  unfold Tr; rw [serve_then]
  exact Tc.bind h fun r s' _ q => h' _ _ q
theorem Tr.mono {p : Deeds G α} (h : Tr p s Q) (u : ∀ a s, Q a s → Q' a s) : Tr p s Q' := Tc.mono h fun _ _ _ => u _ _
theorem Tr.map {p : Deeds G α} {R : β → St G → Prop} (f : α → β) (h : Tr p s fun a => R (f a)) : Tr (f <$> p) s R := h.bind fun _ _ q => .ret q
theorem Tr.draw (q : PMF β) {k : β → Deeds G α} (h : ∀ b, Tr (k b) s Q) : Tr (.draw q k) s Q := Tc.draw q h
theorem tr_deed (x : Step G) {Q : x.Ans → St G → Prop} (h : Tc (x.translate false s.d) s fun r s' => Q r.1 { s' with d := r.2 }) : Tr (deed x) s Q :=
  Tc.bind h fun _ _ _ q => .ret q
theorem tr_aid (x : Aid G) {Q : x.Ans → St G → Prop} (h : Sim (Tie s.γ s.u) (up (x.under true (blank s.u))) (up (x.serve s.u))
    fun r r' T T' => ∃ γ : Ghost G, (r = (r'.1, blank r'.2) ∧ γ.used = s.γ.used) ∧ Tie γ r'.2 T T' ∧ Q r'.1 ⟨s.z, r'.2, γ, s.d⟩) : Tr (aid x) s Q :=
  Tc.bind (p := .ask (.inr (.inl x)) .ret) (f := fun y => pure (y, s.d)) (tc_ask (Q := fun y s' => Q y { s' with d := s.d }) (.inr (.inl x))
    (Sim.map _ _ (h.mono (fun _ _ t => t) fun _ _ _ _ ⟨γ, e, t, q⟩ => ⟨γ, by rw [e.1, e.2], t, q⟩))) fun _ _ _ q => .ret q
theorem tr_peek {c c' : Extra G} (e : c'.Ans → c.Ans) (l : ∀ s, lazyHost true (.inr (.inr c)) s = (fun y => (e y, s)) <$> peek c')
    (h : Sim (Tie s.γ s.u) (peek c') (peek c) fun a b T T' => e a = b ∧ Tie s.γ s.u T T') : Tr (extra c) s fun _ s' => s' = s :=
  Tc.bind (p := .ask (.inr (.inr c)) .ret) (f := fun y => pure (y, s.d)) (tc_ask (Q := fun _ s' => s' = s) (.inr (.inr c)) (l _ ▸ Sim.map _ _ (h.mono (fun _ _ t => t)
    fun _ _ _ _ q => ⟨s.γ, by rw [q.1], q.2, rfl⟩))) fun _ _ _ q => .ret (by rw [q])
theorem tr_extra {c : Extra G} (h : Safe s.γ s.u (ex c)) : Tr (extra c) s fun _ s' => s' = s :=
  tr_peek id (fun _ => by cases c <;> first | exact h.elim | rfl) (sim_peek h)
theorem tr_given {i u v w} (h : s.γ.wide (i, u, v) = some w) : Tr (extra (.given i u v w)) s fun _ s' => s' = s :=
  tr_peek (c' := .wide i u v) id (fun _ => rfl) (sim_given h)
theorem tr_each {I : St G → Prop} {n : ℕ} {f : Fin n → Deeds G α} (h : ∀ i s, I s → Tr (f i) s fun _ => I) (u : I s) : Tr (each n f) s fun _ => I := by
  induction n generalizing s with
  | zero => exact .ret u
  | succ n ih => exact (h 0 s u).bind fun _ _ v => (ih (fun i => h i.succ) v).bind fun _ _ w => .ret w
theorem tr_mapM {A : Type} {I : St G → Prop} {f : A → Deeds G α} (l : List A) (h : ∀ i s, I s → Tr (f i) s fun _ => I) (u : I s) :
    Tr (l.mapM f) s fun _ => I := by
  induction l generalizing s with
  | nil => exact .ret u
  | cons a l ih => rw [List.mapM_cons]; exact (h a s u).bind fun _ _ v => (ih v).bind fun _ _ w => .ret w

/-! ## The shelf -/
def PlainCell : Cell G → Prop | .streams .. | .dither .. => False | _ => True
theorem sim_plain {γ : Ghost G} {u} {c : Cell G} (h : PlainCell c) : Sim (Tie γ u) (look c) (look c) fun a b T T' => a = b ∧ Tie γ u T T' :=
  sim_look (by cases c <;> first | exact h.elim | trivial)
theorem tr_cell {c : Cell G} (h : PlainCell c) : Tr (cell c) s fun _ s' => s' = s := tr_aid (.cell c) <| by
  show Sim _ (up (_ <$> read c)) (up (_ <$> read c)) _
  rw [up_map, up_map]
  exact Sim.map _ _ ((sim_plain h).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, ⟨by rw [q.1], rfl⟩, q.2, rfl⟩)
theorem tr_call (x : Spot G) : Tr (aid (.ask x)) s fun _ s' => s' = s := tr_aid (.ask x) <| by
  show Sim _ (up (_ <$> (blank s.u).ask x)) (up (_ <$> s.u.ask x)) _
  rw [up_map, up_map]
  exact Sim.map _ _ ((sim_ask x).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, ⟨by rw [q.1], rfl⟩, q.2, rfl⟩)
theorem tr_bindKey (rid p) : Tr (aid (.bindKey rid p)) s fun _ s' => s' = s := tr_aid (.bindKey rid p) <| by
  simp only [Aid.under, Aid.serve, true_or, if_true]
  rw [show (blank s.u).Listed rid p = s.u.Listed rid p from rfl]
  split_ifs
  · rw [up_map, up_map]
    exact Sim.map _ _ ((sim_plain (c := .bindKey ..) trivial).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, ⟨by rw [q.1], rfl⟩, q.2, rfl⟩)
  · exact Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, t, rfl⟩
theorem tr_runKey (rid p) : Tr (aid (.runKey rid p)) s fun _ s' => s' = s := tr_aid (.runKey rid p) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).Listed rid p = s.u.Listed rid p from rfl, show (blank s.u).fallen = s.u.fallen from rfl]
  split_ifs
  · exact Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, t, rfl⟩
  · rw [up_map, up_map]
    exact Sim.map _ _ ((sim_plain (c := .key ..) trivial).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, ⟨by rw [q.1], rfl⟩, q.2, rfl⟩)
  · exact Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, t, rfl⟩
theorem tr_seedsOf (i x th) : Tr (aid (.seedsOf i x th)) s fun _ s' => s' = s := tr_aid (.seedsOf i x th) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).fallen = s.u.fallen from rfl]
  split_ifs
  · rw [up_map, up_map]
    exact Sim.map _ _ ((sim_plain (c := .seeds ..) trivial).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, ⟨by rw [q.1], rfl⟩, q.2, rfl⟩)
  · exact Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, t, rfl⟩
theorem tr_list {rid} (S) (n : s.u.listed.lookup rid = none) :
    Tr (aid (.list rid S)) s fun _ s' => s' = { s with u := { s.u with listed := (rid, S \ s.u.fallen.toFinset) :: s.u.listed } } := tr_aid (.list rid S) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).listed = s.u.listed from rfl, n]
  refine Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, { t with same := fun z m => t.same z fun e => m ?_ }, rfl⟩
  rcases z with (c | c) | z
  · cases c <;> exact e
  · cases c with
    | flow r a b =>
      obtain ⟨x, S', y, z⟩ := e
      exact ⟨x, S', by show List.lookup _ (_ :: _) = _; rw [List.lookup_cons, beq_false_of_ne fun c => by rw [c, n] at y; cases y]; exact y, z⟩
    | _ => exact e
  · exact e
def Ghost.drop (γ : Ghost G) (j : Party G) : Ghost G := { γ with opened := γ.opened ∪ {y | y.1 = j} }
/-- The seeds of j are released once the game's dithers of j are set. -/
theorem tr_fall {j} (h : ∀ x salt c, (s.γ.eat (x, salt)).isSome → x.i = j → (s.u.dithers.lookup (x, salt, c)).isSome) :
    Tr (aid (.fall j)) s fun _ s' => s' = ⟨s.z, { s.u with fallen := s.u.fallen ++ [j] }, s.γ.drop j, s.d⟩ :=
  tr_aid (.fall j) <| Sim.ret fun _ _ t => ⟨s.γ.drop j, ⟨rfl, rfl⟩, { t with
    flow := fun _ _ _ e => ⟨fun o => (t.flow _ _ _ e).1 fun q => o (q.imp (List.mem_append_left _) (List.mem_append_left _)), (t.flow _ _ _ e).2⟩
    wide := fun _ _ _ e => ⟨fun o => (t.wide _ _ _ e).1 fun q => o (List.mem_append_left _ q), (t.wide _ _ _ e).2⟩
    unread := fun _ _ _ e o f => t.unread _ _ _ e (fun m => o (.inl m)) f
    rel := fun _ _ _ m => ⟨.inl (t.rel _ _ _ m).1, (t.rel _ _ _ m).2⟩
    down := fun i m => (List.mem_append.1 m).elim (fun m => ⟨fun rid => .inl ((t.down i m).1 rid), (t.down i m).2⟩) fun m => by
      cases List.mem_singleton.1 m; exact ⟨fun _ => .inr rfl, h⟩ }, rfl⟩
theorem tr_addSeeds (x y c) : Tr (aid (.addSeeds x y c)) s fun _ s' => s' = s :=
  tr_aid (.addSeeds x y c) (Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, t, rfl⟩)
theorem tr_showKey {rid p} (h : ∀ a b, pairOf a b = p → (s.u.streams.lookup (rid, a, b)).isSome) :
    Tr (aid (.showKey rid p)) s fun _ s' => ∃ l, s' = { s with u := { s.u with keys := l } } := tr_aid (.showKey rid p) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).Listed rid p = s.u.Listed rid p from rfl]
  split_ifs with k
  · rw [up_map, up_map]
    refine Sim.map _ _ ((sim_plain (c := .key ..) trivial).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, ⟨by rw [q.1]; rfl, rfl⟩,
      { q.2 with keys := fun z m => (List.mem_append.1 m).elim (q.2.keys z) fun m => ?_ }, _, rfl⟩)
    cases List.mem_singleton.1 m; exact h
  · exact Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, t, _, rfl⟩
/-- The list of bound seeds grows. -/
def Grown (s s' : St G) : Prop := ∃ l, s' = { s with u := { s.u with sown := s.u.sown ++ l } }
theorem tr_bindSeed (x c) : Tr (aid (.bindSeed x c)) s fun _ s' => Grown s s' ∧ ((s'.u.sown.lookup x).isSome ∨ ¬ s'.u.Free x ∨ x.i ∈ s'.u.fallen) := tr_aid (.bindSeed x c) <| by
  simp only [Aid.under, Aid.serve, true_or, if_true]
  rw [show (blank s.u).Free x = s.u.Free x from rfl, show (blank s.u).fallen = s.u.fallen from rfl]
  split_ifs with f
  swap; · exact Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, t, ⟨[], by simp⟩, .inr ((not_and_or.1 f).imp_right not_not.1)⟩
  replace f := f.1
  refine (sim_plain (c := .seeds ..) trivial).bind fun y _ => Sim.of fun T₀ T₀' ⟨e, t₀⟩ => ?_
  subst e
  refine Sim.bind ((sim_plain (γ := s.γ) (u := s.u) (c := .bindSeed ..) trivial).mono (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q => q) fun _ _ =>
    Sim.ret fun T T' q => ⟨s.γ, ⟨by rw [q.1]; rfl, rfl⟩, ?_, ⟨_, rfl⟩, .inl (by simp [List.lookup_append])⟩
  have sub {x'} (h : Shelf.Free { s.u with sown := s.u.sown ++ [(x, y)] } x') : s.u.Free x' := fun z m => h z (List.mem_append_left _ m)
  have keep {x'} (h : s.u.Free x') (r : (s.u.sown.lookup x').isSome) : Shelf.Free { s.u with sown := s.u.sown ++ [(x, y)] } x' := fun z m e => by
    rcases List.mem_append.1 m with m | m
    · exact h z m e
    · cases List.mem_singleton.1 m
      obtain ⟨_, r⟩ := Option.isSome_iff_exists.1 r
      exact (f _ (mem_of_lookup r) e.symm).symm
  refine { q.2 with
    unread := fun x' salt c e o f => q.2.unread _ _ _ e o (sub f)
    setD := fun x' salt c y e => (q.2.setD _ _ _ _ e).imp_left fun n f => n (sub f)
    uniq := fun z m => (List.mem_append.1 m).elim (fun m => keep (q.2.uniq z m) (List.lookup_isSome_iff.2 ⟨z, m, by simp⟩)) fun m => ?_
    reg := fun x' salt e => ⟨keep (q.2.reg _ _ e).1 (q.2.reg _ _ e).2, by rw [lookup_append (q.2.reg _ _ e).2]; exact (q.2.reg _ _ e).2⟩ }
  cases List.mem_singleton.1 m
  exact fun z m e => (List.mem_append.1 m).elim (fun m => f z m e) fun m => by cases List.mem_singleton.1 m; rfl
def Ghost.open (γ : Ghost G) (y : Party G × Dig) : Ghost G := { γ with opened := insert y γ.opened }
theorem Tie.open {γ : Ghost G} {u T T'} (h : Tie γ u T T') (y) : Tie (γ.open y) u T T' :=
  { h with unread := fun _ _ _ e o f => h.unread _ _ _ e (fun m => o (.inr m)) f, rel := fun _ _ _ m => ⟨.inr (h.rel _ _ _ m).1, (h.rel _ _ _ m).2⟩,
           down := fun i m => ⟨fun rid => .inr ((h.down i m).1 rid), (h.down i m).2⟩ }
theorem tr_showSeed {x c} (h : ∀ y salt, (s.γ.eat (y, salt)).isSome → y.i = x.i → y.rid = x.rid → (s.u.dithers.lookup (y, salt, c)).isSome) :
    Tr (aid (.showSeed x c)) s fun _ s' => ∃ l, s' = ⟨s.z, { s.u with released := l }, s.γ.open (x.i, x.rid), s.d⟩ := tr_aid (.showSeed x c) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).sown = s.u.sown from rfl]
  cases s.u.sown.lookup x with
  | none => exact Sim.ret fun _ _ t => ⟨s.γ.open (x.i, x.rid), ⟨rfl, rfl⟩, t.open _, _, rfl⟩
  | some y =>
    refine Sim.ret fun _ _ t => ⟨s.γ.open (x.i, x.rid), ⟨rfl, rfl⟩, { t.open (x.i, x.rid) with rel := fun i rid c' m => ?_ }, _, rfl⟩
    rcases List.mem_cons.1 m with e | m
    · cases e; exact ⟨.inl rfl, h⟩
    · exact (t.open _).rel _ _ _ m
theorem tr_dither {x salt c} (h : (s.γ.eat (x, salt)).isSome → (s.u.dithers.lookup (x, salt, c)).isSome) :
    Tr (aid (.dither x salt c)) s fun _ s' => s' = { s with γ := s.γ.open (x.i, x.rid) } := tr_aid (.dither x salt c) <| by
  simp only [Aid.under, Aid.serve, if_true]
  rw [show (blank s.u).sown = s.u.sown from rfl]
  split_ifs with r
  · rw [up_map, up_map]
    exact Sim.map _ _ ((sim_dither (γ := s.γ.open (x.i, x.rid)) r (.inl rfl) h).mono (fun _ _ t => t.open _) fun _ _ _ _ q => ⟨s.γ.open (x.i, x.rid), ⟨by rw [q.1], rfl⟩, q.2, rfl⟩)
  · exact Sim.ret fun _ _ t => ⟨s.γ.open (x.i, x.rid), ⟨rfl, rfl⟩, t.open _, rfl⟩
theorem tr_setStreams {rid a b y} (h : rid ∉ s.γ.flow ∧ ∃ τ, s.γ.tab rid = some τ ∧ τ a b = y) :
    Tr (aid (.setStreams rid a b y)) s fun _ s' => s' = { s with u := { s.u with streams := ((rid, a, b), y) :: s.u.streams } } :=
  tr_aid (.setStreams rid a b y) <| Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, { t with
    setS := fun _ _ _ _ e => (lookup_new e).elim (fun e => by cases e.1; cases e.2; exact h) fun e => t.setS _ _ _ _ e.2
    keys := fun z m _ _ e => lookup_more _ (t.keys z m _ _ e) }, rfl⟩
theorem tr_setDither {x salt c y} (h : ¬ s.u.Free x ∨ ∃ v, s.γ.eat (x, salt) = some v ∧ v c = y) :
    Tr (aid (.setDither x salt c y)) s fun _ s' => (∃ l, s' = { s with u := { s.u with dithers := l ++ s.u.dithers } }) ∧
      (s'.u.dithers.lookup (x, salt, c)).isSome := tr_aid (.setDither x salt c y) <| by
  simp only [Aid.under, Aid.serve]
  split_ifs with k
  · exact Sim.ret fun _ _ t => ⟨s.γ, ⟨rfl, rfl⟩, t, ⟨[], rfl⟩, k⟩
  have k := Option.not_isSome_iff_eq_none.1 k
  intro T T' W W' t v
  have other {z : Sown G × Dig × Fin 64} {w} (n : z ≠ (x, salt, c)) : (((x, salt, c), w) :: s.u.dithers).lookup z = s.u.dithers.lookup z := by
    rw [List.lookup_cons, beq_false_of_ne n]
  have rel {w} i rid c' (m : (i, rid, c') ∈ s.u.released) : (i, rid) ∈ s.γ.opened ∧ ∀ y salt', (s.γ.eat (y, salt')).isSome → y.i = i → y.rid = rid →
      ((((x, salt, c), w) :: s.u.dithers).lookup (y, salt', c')).isSome := ⟨(t.rel _ _ _ m).1, fun _ _ e e₁ e₂ => lookup_more _ ((t.rel _ _ _ m).2 _ _ e e₁ e₂)⟩
  have dn {w} i (m : i ∈ s.u.fallen) : (∀ rid, (i, rid) ∈ s.γ.opened) ∧ ∀ y salt' c', (s.γ.eat (y, salt')).isSome → y.i = i →
      ((((x, salt, c), w) :: s.u.dithers).lookup (y, salt', c')).isSome := ⟨(t.down i m).1, fun _ _ _ e e₁ => lookup_more _ ((t.down i m).2 _ _ _ e e₁)⟩
  refine le_trans ?_ (lazy_drawn (ν := belowLaw G) (fibre x.i y) (fun w => W' ((), { s.u with dithers := ((x, salt, c), w) :: s.u.dithers })) T').ge
  rcases e : s.γ.eat (x, salt) with _ | τ
  · have n : ¬ s.u.Free x := h.resolve_right fun ⟨_, e', _⟩ => by rw [e] at e'; cases e'
    refine le_trans (le_of_eq (avg_const (fibre x.i y) _).symm) (avg_le_avg fun w _ => v _ _ T T' ⟨s.γ, ⟨rfl, rfl⟩, { t with
      eat := fun y salt' τ c' e' => by rw [other fun q => by cases q; rw [e] at e'; cases e']; exact t.eat _ _ _ _ e'
      setD := fun _ _ _ _ e => (lookup_new e).elim (fun e => by cases e.1; exact .inl n) fun e => t.setD _ _ _ _ e.2
      rel := rel, down := dn }, ⟨[_], rfl⟩, by simp⟩)
  · obtain rfl : τ c = y := h.elim (fun n => (n (t.reg x salt (by simp [e])).1).elim) fun ⟨_, e', q⟩ => by rw [e] at e'; cases e'; exact q
    obtain ⟨no, law⟩ := t.eat _ _ _ c e
    rw [k] at no
    refine le_trans (le_of_eq (fill_true (ν := T.ν) _ no).symm) ?_
    rw [law k]
    have off {z} {w} (n : z ≠ cl (Cell.dither x salt c)) : (T.put (cl (.dither x salt c)) w) z = T z := put_ne _ _ n
    refine avg_le_avg fun w _ => v _ _ (T.put (cl (.dither x salt c)) w) T' ⟨s.γ, ⟨rfl, rfl⟩, { t with
      same := fun z n => (off fun q => n (by subst q; simp [Eaten, e])).trans (t.same z n)
      tab := fun rid a b f => (off (z := cl (.streams rid a b)) nofun).trans (t.tab _ _ _ f)
      flow := fun rid a b f => ⟨fun o => (off (z := ex (.flow rid a b)) nofun).trans ((t.flow _ _ _ f).1 o), (off (z := ex (.idle rid a b)) nofun).trans (t.flow _ _ _ f).2⟩
      wide := fun i s v f => ⟨fun o => (off (z := ex (.wide i s v)) nofun).trans ((t.wide _ _ _ f).1 o), (t.wide _ _ _ f).2⟩
      giv := fun i s v w f => ⟨(t.giv _ _ _ _ f).1, (off (z := ex (.wide i s v)) nofun).trans (t.giv _ _ _ _ f).2.1, (t.giv _ _ _ _ f).2.2⟩
      eat := fun y salt' τ' c' e' => ?_
      unread := fun y salt' c' e' o f => (off fun q => by cases q; rw [e] at e'; cases e').trans (t.unread _ _ _ e' o f)
      setD := fun _ _ _ _ e' => (lookup_new e').elim (fun q => by cases q.1; exact .inr (by simp [e])) fun q => t.setD _ _ _ _ q.2
      rel := rel, down := dn }, ⟨[_], rfl⟩, by simp⟩
    by_cases q : (y, salt', c') = (x, salt, c)
    · cases q; exact ⟨(put_self ..).trans (by simp), fun u => by simp at u⟩
    · dsimp only; rw [other q]; exact ⟨(off fun u => q (by cases u; rfl)).trans (t.eat _ _ _ _ e').1, (t.eat _ _ _ _ e').2⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
