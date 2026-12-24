import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SettleTie
/-! # Triples for the calls of the books -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- The game and the shelf, as the reduction meets them. -/
def right : (x : Call G) → Stand G × Shelf G → Low G (x.Ans × Stand G × Shelf G)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> down (s.1.answer x.1)
  | .inr x, s => (fun r => (r.1, s.1, r.2)) <$> up (x.serve s.2)
structure St (G : Setup) where (z : Stand G) (u : Shelf G) (γ : Ghost G)
def Post (Q : α → St G → Prop) (r r' : α × Stand G × Shelf G) (T : Lt G) (T' : Tb G) : Prop :=
  ∃ γ, r = (r'.1, r'.2.1, blank r'.2.2) ∧ Tie γ r'.2.2 T T' ∧ Q r'.1 ⟨r'.2.1, r'.2.2, γ⟩
/-- The program runs alike on both sides from s, and its result and last state meet Q. -/
def Tr (p : Calls G α) (s : St G) (Q : α → St G → Prop) : Prop :=
  Sim (Tie s.γ s.u) (p.serve (lazyHost true) (s.z, blank s.u)) (p.serve right (s.z, s.u)) (Post Q)
variable {s : St G} {Q Q' : α → St G → Prop}
theorem serve_then {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (k : α → Prog Q R β) (s : σ) : (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := Law.serve_bind ..
theorem Tr.ret {a : α} (h : Q a s) : Tr (pure a) s Q := Sim.ret fun _ _ t => ⟨s.γ, rfl, t, h⟩
theorem Tr.bind {p : Calls G α} {f : α → Calls G β} {R : β → St G → Prop} (h : Tr p s Q) (h' : ∀ a s, Q a s → Tr (f a) s R) : Tr (p >>= f) s R := by
  unfold Tr; rw [serve_then, serve_then]
  refine Sim.bind h fun r r' => Sim.of fun T T' ⟨γ, e, t, q⟩ => ?_
  subst e
  exact (h' _ ⟨_, _, γ⟩ q).mono (fun _ _ e => e.1 ▸ e.2 ▸ t) fun _ _ _ _ x => x
theorem Tr.mono {p : Calls G α} (h : Tr p s Q) (u : ∀ a s, Q a s → Q' a s) : Tr p s Q' :=
  Sim.mono h (fun _ _ x => x) fun _ _ _ _ ⟨γ, e, t, q⟩ => ⟨γ, e, t, u _ _ q⟩
theorem Tr.map {p : Calls G α} {R : β → St G → Prop} (f : α → β) (h : Tr p s fun a => R (f a)) : Tr (f <$> p) s R := h.bind fun _ _ q => .ret q
theorem Tr.draw (q : PMF β) {k : β → Calls G α} (h : ∀ b, Tr (k b) s Q) : Tr (.draw q k) s Q := fun T T' W W' u v =>
  (lazy_drawn _ _ _).trans_le ((avg_le_avg fun b _ => h b T T' W W' u v).trans (lazy_drawn _ _ _).ge)
theorem Tr.tie {p : Calls G α} (h : ∀ T T', Tie s.γ s.u T T' → Tr p s Q) : Tr p s Q := fun T T' W W' u v => h T T' u T T' W W' u v
theorem tr_ask (x : Call G) {Q : x.Ans → St G → Prop} (h : Sim (Tie s.γ s.u) (lazyHost true x (s.z, blank s.u)) (right x (s.z, s.u)) (Post Q)) :
    Tr (.ask x .ret) s Q := h.bind fun _ _ => .ret fun _ _ q => q
theorem tr_aid (x : Aid G) {Q : x.Ans → St G → Prop} (h : Sim (Tie s.γ s.u) (up (x.under true (blank s.u))) (up (x.serve s.u))
    fun r r' T T' => ∃ γ, r = (r'.1, blank r'.2) ∧ Tie γ r'.2 T T' ∧ Q r'.1 ⟨s.z, r'.2, γ⟩) : Tr (aid x) s Q :=
  tr_ask (.inr x) (Sim.map _ _ (h.mono (fun _ _ t => t) fun _ _ _ _ ⟨γ, e, t, q⟩ => ⟨γ, by rw [e], t, q⟩))
theorem tr_each {I : St G → Prop} {n : ℕ} {f : Fin n → Calls G α} (h : ∀ i s, I s → Tr (f i) s fun _ => I) (u : I s) : Tr (each n f) s fun _ => I := by
  induction n generalizing s with
  | zero => exact .ret u
  | succ n ih => exact (h 0 s u).bind fun _ _ v => (ih (fun i => h i.succ) v).bind fun _ _ w => .ret w
theorem tr_mapM {A : Type} {I : St G → Prop} {f : A → Calls G α} (l : List A) (h : ∀ i s, I s → Tr (f i) s fun _ => I) (u : I s) :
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
  exact Sim.map _ _ ((sim_plain h).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, by rw [q.1], q.2, rfl⟩)
theorem tr_call (x : Point G) : Tr (aid (.ask x)) s fun _ s' => s' = s := tr_aid (.ask x) <| by
  show Sim _ (up (_ <$> (blank s.u).ask x)) (up (_ <$> s.u.ask x)) _
  rw [up_map, up_map]
  exact Sim.map _ _ ((sim_ask x).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, by rw [q.1], q.2, rfl⟩)
theorem tr_bindKey (rid p) : Tr (aid (.bindKey rid p)) s fun _ s' => s' = s := tr_aid (.bindKey rid p) <| by
  simp only [Aid.under, Aid.serve, true_or, if_true]
  rw [show (blank s.u).Listed rid p = s.u.Listed rid p from rfl]
  split_ifs
  · rw [up_map, up_map]
    exact Sim.map _ _ ((sim_plain (c := .bindKey ..) trivial).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, by rw [q.1], q.2, rfl⟩)
  · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, rfl⟩
theorem tr_runKey (rid p) : Tr (aid (.runKey rid p)) s fun _ s' => s' = s := tr_aid (.runKey rid p) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).Listed rid p = s.u.Listed rid p from rfl, show (blank s.u).fallen = s.u.fallen from rfl]
  split_ifs
  · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, rfl⟩
  · rw [up_map, up_map]
    exact Sim.map _ _ ((sim_plain (c := .key ..) trivial).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, by rw [q.1], q.2, rfl⟩)
  · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, rfl⟩
theorem tr_seedsOf (i x th) : Tr (aid (.seedsOf i x th)) s fun _ s' => s' = s := tr_aid (.seedsOf i x th) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).fallen = s.u.fallen from rfl]
  split_ifs
  · rw [up_map, up_map]
    exact Sim.map _ _ ((sim_plain (c := .seeds ..) trivial).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, by rw [q.1], q.2, rfl⟩)
  · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, rfl⟩
theorem tr_list (rid S) : Tr (aid (.list rid S)) s fun _ s' => ∃ l, s' = { s with u := { s.u with listed := l } } ∧ (l.lookup rid).isSome ∧
    ∀ x, (s.u.listed.lookup x).isSome → (l.lookup x).isSome := tr_aid (.list rid S) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).listed = s.u.listed from rfl]
  split_ifs with c
  · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, _, rfl, c, fun _ => id⟩
  · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, { t with }, _, rfl, by simp, fun x m => by rw [List.lookup_cons]; split; exacts [rfl, m]⟩
def Ghost.drop (γ : Ghost G) (j : Party G) : Ghost G := { γ with opened := γ.opened ∪ {y | y.1 = j} }
/-- The seeds of j are released once the game's dithers of j are set. -/
theorem tr_fall {j} (h : ∀ x salt c, (s.γ.eat (x, salt)).isSome → x.i = j → (s.u.dithers.lookup (x, salt, c)).isSome) :
    Tr (aid (.fall j)) s fun _ s' => s' = ⟨s.z, { s.u with fallen := s.u.fallen ++ [j] }, s.γ.drop j⟩ :=
  tr_aid (.fall j) <| Sim.ret fun _ _ t => ⟨s.γ.drop j, rfl, { t with
    unread := fun _ _ _ e o f => t.unread _ _ _ e (fun m => o (.inl m)) f
    rel := fun _ _ _ m => ⟨.inl (t.rel _ _ _ m).1, (t.rel _ _ _ m).2⟩
    down := fun i m => (List.mem_append.1 m).elim (fun m => ⟨fun rid => .inl ((t.down i m).1 rid), (t.down i m).2⟩) fun m => by
      cases List.mem_singleton.1 m; exact ⟨fun _ => .inr rfl, h⟩ }, rfl⟩
theorem tr_addSeeds (x y c) : Tr (aid (.addSeeds x y c)) s fun _ s' => s' = s :=
  tr_aid (.addSeeds x y c) (Sim.ret fun _ _ t => ⟨s.γ, rfl, t, rfl⟩)
theorem tr_showKey {rid p} (h : ∀ a b, pairOf a b = p → (s.u.streams.lookup (rid, a, b)).isSome) :
    Tr (aid (.showKey rid p)) s fun _ s' => ∃ l, s' = { s with u := { s.u with keys := l } } := tr_aid (.showKey rid p) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).Listed rid p = s.u.Listed rid p from rfl]
  split_ifs with k
  · rw [up_map, up_map]
    refine Sim.map _ _ ((sim_plain (c := .key ..) trivial).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨s.γ, by rw [q.1]; rfl,
      { q.2 with keys := fun z m => (List.mem_append.1 m).elim (q.2.keys z) fun m => ?_ }, _, rfl⟩)
    cases List.mem_singleton.1 m; exact h
  · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, _, rfl⟩
theorem lookup_append {A B : Type} [BEq A] {l l' : List (A × B)} {a} (h : (l.lookup a).isSome) : (l ++ l').lookup a = l.lookup a := by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 h; rw [List.lookup_append, e]; rfl
/-- The list of bound seeds grows. -/
def Grown (s s' : St G) : Prop := ∃ l, s' = { s with u := { s.u with sown := s.u.sown ++ l } }
theorem tr_bindSeed (x c) : Tr (aid (.bindSeed x c)) s fun _ s' => Grown s s' ∧ ((s'.u.sown.lookup x).isSome ∨ ¬ s'.u.Free x ∨ x.i ∈ s'.u.fallen) := tr_aid (.bindSeed x c) <| by
  simp only [Aid.under, Aid.serve, true_or, if_true]
  rw [show (blank s.u).Free x = s.u.Free x from rfl, show (blank s.u).fallen = s.u.fallen from rfl]
  split_ifs with f
  swap; · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, ⟨[], by simp⟩, .inr ((not_and_or.1 f).imp_right not_not.1)⟩
  replace f := f.1
  refine (sim_plain (c := .seeds ..) trivial).bind fun y _ => Sim.of fun T₀ T₀' ⟨e, t₀⟩ => ?_
  subst e
  refine Sim.bind ((sim_plain (γ := s.γ) (u := s.u) (c := .bindSeed ..) trivial).mono (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q => q) fun _ _ =>
    Sim.ret fun T T' q => ⟨s.γ, by rw [q.1]; rfl, ?_, ⟨_, rfl⟩, .inl (by simp [List.lookup_append])⟩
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
    Tr (aid (.showSeed x c)) s fun _ s' => ∃ l, s' = ⟨s.z, { s.u with released := l }, s.γ.open (x.i, x.rid)⟩ := tr_aid (.showSeed x c) <| by
  simp only [Aid.under, Aid.serve]
  rw [show (blank s.u).sown = s.u.sown from rfl]
  cases s.u.sown.lookup x with
  | none => exact Sim.ret fun _ _ t => ⟨_, rfl, t.open _, _, rfl⟩
  | some y =>
    refine Sim.ret fun _ _ t => ⟨_, rfl, { t.open (x.i, x.rid) with rel := fun i rid c' m => ?_ }, _, rfl⟩
    rcases List.mem_cons.1 m with e | m
    · cases e; exact ⟨.inl rfl, h⟩
    · exact (t.open _).rel _ _ _ m
theorem tr_dither {x salt c} (h : (s.γ.eat (x, salt)).isSome → (s.u.dithers.lookup (x, salt, c)).isSome) :
    Tr (aid (.dither x salt c)) s fun _ s' => s' = { s with γ := s.γ.open (x.i, x.rid) } := tr_aid (.dither x salt c) <| by
  simp only [Aid.under, Aid.serve, if_true]
  rw [show (blank s.u).sown = s.u.sown from rfl]
  split_ifs with r
  · rw [up_map, up_map]
    exact Sim.map _ _ ((sim_dither (γ := s.γ.open (x.i, x.rid)) r (.inl rfl) h).mono (fun _ _ t => t.open _) fun _ _ _ _ q => ⟨_, by rw [q.1], q.2, rfl⟩)
  · exact Sim.ret fun _ _ t => ⟨_, rfl, t.open _, rfl⟩
theorem lookup_more {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a} (y : A × B) (h : (l.lookup a).isSome) : ((y :: l).lookup a).isSome := by
  rw [List.lookup_cons]; split
  exacts [rfl, h]
theorem lookup_new {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a a' : A} {b b' : B} (h : ((a', b') :: l).lookup a = some b) :
    a = a' ∧ b = b' ∨ a ≠ a' ∧ l.lookup a = some b := by
  rw [List.lookup_cons] at h; split at h <;> rename_i e
  exacts [.inl ⟨eq_of_beq e, (Option.some.inj h).symm⟩, .inr ⟨by simpa using e, h⟩]
theorem tr_setStreams {rid a b y} (h : ∃ τ, s.γ.tab rid = some τ ∧ τ a b = y) :
    Tr (aid (.setStreams rid a b y)) s fun _ s' => s' = { s with u := { s.u with streams := ((rid, a, b), y) :: s.u.streams } } :=
  tr_aid (.setStreams rid a b y) <| Sim.ret fun _ _ t => ⟨s.γ, rfl, { t with
    setS := fun _ _ _ _ e => (lookup_new e).elim (fun e => by cases e.1; cases e.2; exact h) fun e => t.setS _ _ _ _ e.2
    keys := fun z m _ _ e => lookup_more _ (t.keys z m _ _ e) }, rfl⟩
theorem tr_setDither {x salt c y} (h : ¬ s.u.Free x ∨ ∃ v, s.γ.eat (x, salt) = some v ∧ v c = y) :
    Tr (aid (.setDither x salt c y)) s fun _ s' => (∃ l, s' = { s with u := { s.u with dithers := l ++ s.u.dithers } }) ∧
      (s'.u.dithers.lookup (x, salt, c)).isSome := tr_aid (.setDither x salt c y) <| by
  simp only [Aid.under, Aid.serve]
  split_ifs with k
  · exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, ⟨[], rfl⟩, k⟩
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
    refine le_trans (le_of_eq (avg_const (fibre x.i y) _).symm) (avg_le_avg fun w _ => v _ _ T T' ⟨s.γ, rfl, { t with
      eat := fun y salt' τ c' e' => by rw [other fun q => by cases q; rw [e] at e'; cases e']; exact t.eat _ _ _ _ e'
      setD := fun _ _ _ _ e => (lookup_new e).elim (fun e => by cases e.1; exact .inl n) fun e => t.setD _ _ _ _ e.2
      rel := rel, down := dn }, ⟨[_], rfl⟩, by simp⟩)
  · obtain rfl : τ c = y := h.elim (fun n => (n (t.reg x salt (by simp [e])).1).elim) fun ⟨_, e', q⟩ => by rw [e] at e'; cases e'; exact q
    obtain ⟨no, law⟩ := t.eat _ _ _ c e
    rw [k] at no
    refine le_trans (le_of_eq (fill_true (ν := T.ν) _ no).symm) ?_
    rw [law k]
    have off {z} {w} (n : z ≠ Sum.inl (Cell.dither x salt c)) : (T.put (.inl (.dither x salt c)) w) z = T z := put_ne _ _ n
    refine avg_le_avg fun w _ => v _ _ (T.put (.inl (.dither x salt c)) w) T' ⟨s.γ, rfl, { t with
      same := fun z n => (off fun q => n (by subst q; simp [Ghost.Eaten, e])).trans (t.same z n)
      tab := fun rid a b => (off (z := .inl (.streams rid a b)) nofun).trans (t.tab ..)
      eat := fun y salt' τ' c' e' => ?_
      unread := fun y salt' c' e' o f => (off fun q => by cases q; rw [e] at e'; cases e').trans (t.unread _ _ _ e' o f)
      setD := fun _ _ _ _ e' => (lookup_new e').elim (fun q => by cases q.1; exact .inr (by simp [e])) fun q => t.setD _ _ _ _ q.2
      rel := rel, down := dn }, ⟨[_], rfl⟩, by simp⟩
    by_cases q : (y, salt', c') = (x, salt, c)
    · cases q; exact ⟨(put_self ..).trans (by simp), fun u => by simp at u⟩
    · dsimp only; rw [other q]; exact ⟨(off fun u => q (by cases u; rfl)).trans (t.eat _ _ _ _ e').1, (t.eat _ _ _ _ e').2⟩

/-! ## Moves -/
theorem mem_bad {F : Finset (Party G)} {j : Party G} : j ∈ @Setup.corrupt (Bad.of F) G ↔ j ∈ F := by
  simp only [Setup.corrupt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => Fin.ext e ▸ hi, fun h => ⟨j, h, rfl⟩⟩
theorem mem_now {z : Stand G} {j : Party G} : j ∈ @Setup.corrupt (Bad.of z.fallen) G ↔ j ∈ z.falls := mem_bad.trans List.mem_toFinset
theorem host_down (u : Shelf G) (o) (x : Move G) (n : ∀ c r p, x ≠ .reply c r p) (z : Stand G) :
    z.move (lowHooks G) (@fed G (Bad.of z.fallen) true u o) x = down (z.answer (.move x)) := by
  let _ := Bad.of z.fallen
  cases x with
  | reply => exact (n _ _ _ rfl).elim
  | online x =>
    have onl (x : OnlineMove G) : host (fed true u o) (.online x) (z.w, z.s) = down (host (modeX G) (.online x) (z.w, z.s)) := by
      unfold host
      rw [down_map]
      refine congrArg _ ?_
      show (_ <$> State.answer (lowHooks G) x : StateT _ _ _).run _ = down ((_ <$> State.answer realHooks x : StateT _ _ _).run _)
      simp only [StateT.run_map, down_map]; exact congrArg _ (online_down ..)
    cases x with
    | sign c ts m => simp only [Stand.answer, Stand.move, down_map, open_down]
    | _ => simp only [Stand.answer, Stand.move, down_map, onl]
  | look => rfl
  | start j t =>
    simp only [Stand.answer, Stand.move, down_map]
    refine congrArg _ ?_
    unfold begin
    show (ite _ _ _ : StateT _ _ _).run _ = down ((ite _ _ _ : StateT _ _ _).run _)
    split_ifs
    exacts [worldSettle_down (like_fed ..) .., rfl]
  | abort c => simp only [Stand.answer, Stand.move, host, answer]; cases z.w.runs[c]? <;> rfl
theorem ends_falls (x : Move G) (z : Stand G) : Ends (·.2.falls = z.falls) (z.answer (.move x)) := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> exact Ends.map _ ((Ends.any _).mono fun _ _ => rfl)
theorem Ends.and {Z : Type} {W : Z → Type} {P Q : α → Prop} {p : Prog Z W α} (h : Ends P p) (h' : Ends Q p) : Ends (fun a => P a ∧ Q a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
/-- The shelf and the falls stay. -/
def Kept (s s' : St G) : Prop := s'.u = s.u ∧ s'.z.falls = s.z.falls
theorem Kept.trans {s s' s'' : St G} (h : Kept s s') (h' : Kept s' s'') : Kept s s'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
theorem tr_move {x : Move G} {o} (n : ∀ c r p, x ≠ .reply c r p) {E : x.Reply × Stand G → Prop} (e : Ends E (s.z.answer (.move x))) :
    Tr (move x o) s fun y s' => E (y, s'.z) ∧ Kept s s' ∧ s'.γ = s.γ := tr_ask (.inl (.move x, o)) <| by
  show Sim _ (_ <$> Stand.move _ _ _ _) (_ <$> down _) _
  rw [host_down _ _ _ n]
  exact Sim.map _ _ ((Sim.down (e.and (ends_falls x s.z))).mono (fun _ _ t => t) fun _ _ _ _ q =>
    ⟨s.γ, by rw [q.1], q.2.2, q.1 ▸ q.2.1.1, ⟨rfl, q.1 ▸ q.2.1.2⟩, rfl⟩)
theorem tr_fell (j : Party G) : Tr (fell j) s fun y s' => y = none ∧ s' = s ∨ j ∉ s.z.falls ∧ y = some (s.z.history j) ∧ s' = { s with z := s.z.without j } :=
  tr_ask (.inl (.fall j, none)) <| by
  show Sim _ (_ <$> down (pure _)) (_ <$> down (pure _)) _
  by_cases m : s.z.May j
  · simp only [if_pos m]; exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, .inr ⟨fun u => m.1 (List.mem_toFinset.2 u), rfl, rfl⟩⟩
  · simp only [if_neg m]; exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, .inl ⟨rfl, rfl⟩⟩
theorem ends_online (x : OnlineMove G) (z : Stand G) : Ends (·.2.w = z.w) (z.answer (.move (.online x))) := by
  let _ := Bad.of z.fallen
  have onl (x : OnlineMove G) : Ends (·.2.1 = z.w) (host (modeX G) (.online x) (z.w, z.s)) :=
    Ends.map _ (by show Ends _ ((_ <$> State.answer realHooks x : StateT _ _ _).run _); rw [StateT.run_map]; exact Ends.map _ ((Ends.any _).mono fun _ _ => rfl))
  cases x with
  | sign => exact Ends.map _ ((Ends.any _).mono fun _ _ => rfl)
  | _ => exact Ends.map _ (onl _)
theorem ends_look (z : Stand G) : Ends (fun r => r.1.2 = z.w.runs.length ∧ r.2.w = z.w) (z.answer (.move .look)) := ⟨rfl, rfl⟩
/-- A new run that has sent its first message. -/
def Started (z : Stand G) (j : Party G) (t : Task G) (w' : World G) : Prop := w' = z.w ∨ t.Ok ∧ (j ∈ t.parties ∪ t.receivers ∧ j ∉ z.falls) ∧
  w'.tables = z.w.tables ∧ ∃ a, w'.runs = z.w.runs ++ [a] ∧ a.party = j ∧ a.transcript = ⟨t, []⟩ ∧ (∀ k, a.own.1.named k = none) ∧ a.log ≠ [] ∧
    ∀ κ ∈ a.wait, ∀ r l, Shows t j (κ r l) ∧ Speaks 2 (κ r l)
theorem ends_start (j t) (z : Stand G) : Ends (fun r => Started z j t r.2.w) (z.answer (.move (.start j t))) := by
  refine Ends.map _ ?_
  unfold begin
  show Ends _ ((ite _ _ _ : StateT _ _ _).run _)
  split_ifs with h
  swap; · exact .inl rfl
  have sh := shows_party (i := j) h.1
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t j = .send {} k := ⟨_, rfl⟩
  obtain ⟨_, k', e', sp⟩ := speaks_party (t := t) (i := j)
  cases e.symm.trans e'
  rw [e] at sh ⊢
  exact .inr ⟨h.1, ⟨(mem_sdiff.1 h.2.1).1, fun u => (mem_sdiff.1 h.2.1).2 (mem_now.2 u)⟩, rfl, ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], some k, none⟩,
    by show List.set _ _ _ = _; simp; rfl, rfl, rfl, fun _ => rfl, nofun, fun κ e => by cases e; exact fun r l => ⟨sh.2 r l, sp r l⟩⟩
def Aborted (z : Stand G) (c : ℕ) (y : Response G) (w' : World G) : Prop := z.w.runs[c]? = none ∧ w' = z.w ∧ y = .quiet ∨ ∃ a ∈ z.w.runs[c]?,
  w' = { z.w with runs := z.w.runs.set c { a with wait := none } } ∧ ∀ keys d, y = .disclosed keys d →
    a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ keys = (@World.own (Bad.of z.fallen) G z.w a).streams ∧ d = a.own.2
theorem ends_abort (c) (z : Stand G) : Ends (fun r => Aborted z c r.1 r.2.w) (z.answer (.move (.abort c))) := by
  refine Ends.map _ (Ends.map _ ?_)
  simp only [answer]
  rcases e : z.w.runs[c]? with _ | a
  · exact .inl ⟨e, rfl, rfl⟩
  refine .inr ⟨a, e, rfl, fun keys d h => ?_⟩
  dsimp only at h
  split_ifs at h with k
  cases h; exact ⟨k.1, k.2.1, rfl, rfl⟩
/-- What the game did with a reply that the run a took: the table, the dithers and the next step. -/
def Took (s : St G) (c : ℕ) (r : Broadcast G) (p : Private G) (o : Option (Sown G × Dig)) (y : Response G) (s' : St G) : Prop :=
  ∃ a κ l w v, s.z.w.runs[c]? = some a ∧ a.wait = some κ ∧ (a.transcript.past = [] → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < s.z.w.runs.length) ∧
    (∀ I ∈ (moved a r).transcript.sid, w = s.z.w ∧ (w.tables.lookup I).isSome ∧ s'.γ.tab = s.γ.tab ∨ s.z.w.tables.lookup I = none ∧
      ∃ τ, w = { s.z.w with tables := (I, τ) :: s.z.w.tables } ∧ s'.γ.tab = o.elim s.γ.tab fun o => update s.γ.tab o.1.rid (some τ)) ∧
    ((¬ Draws a ∧ v = a.own.2 ∨ Draws a ∧ ∀ x ∈ o, s.u.sown.lookup x.1 = none) ∧ s'.γ.eat = s.γ.eat ∨
      Draws a ∧ ∃ x ∈ o, ∃ v', v = nth v' ∧ s'.γ.eat = update s.γ.eat x (some v')) ∧
    s'.γ.opened = s.γ.opened ∧ Settled w c (@owned G (Bad.of s.z.fallen) a r (s.z.names c p) v) (κ r l) y s'.z.w
theorem tr_reply {c r p o} (h : ∀ a ∈ s.z.w.runs[c]?, a.wait.isSome → ∀ x ∈ o,
      (∀ I ∈ (moved a r).transcript.sid, s.z.w.tables.lookup I = none → s.γ.tab x.1.rid = none ∧ (s.u.listed.lookup x.1.rid).isSome) ∧
      (Draws a → s.γ.eat x = none ∧ (x.1.i, x.1.rid) ∉ s.γ.opened ∧ G.committee x.1.i = a.transcript.task.committee)) :
    Tr (move (.reply c r p) o) s fun y s' => Kept s s' ∧ (Exit s.z.w c y s'.z.w ∧ s'.γ = s.γ ∨ Took s c r p o y s') := tr_ask (.inl (.move (.reply c r p), o)) <| by
  let _ := Bad.of s.z.fallen
  show Sim _ (_ <$> _ <$> host _ _ _) (_ <$> down (_ <$> host (modeX G) _ _)) _
  unfold host
  rw [down_map, down_map]
  refine Sim.map _ _ (Sim.map _ _ (Sim.map _ _ ?_))
  obtain ⟨y, w', ex, e⟩ | ⟨a, κ, l, ha, hw, bl, e⟩ := reply_cases s.z.w c r (s.z.names c p)
  · rw [e, e]; exact Sim.ret fun _ _ t => ⟨s.γ, rfl, t, ⟨rfl, rfl⟩, .inl ⟨ex, rfl⟩⟩
  rw [e, e]
  replace h := h a ha (by simp [hw])
  obtain ⟨I, hI⟩ : ∃ I, (moved a r).transcript.sid = some I := by simp [moved, Transcript.sid, List.getLast?_cons]
  simp only [rest, StateT.run_bind, down_bind]
  refine Sim.bind (Q := fun x x' T T' => x = x' ∧ x.2 = s.z.s ∧ ∃ γ, Tie γ s.u T T' ∧ γ.eat = s.γ.eat ∧ γ.opened = s.γ.opened ∧
    (x.1 = s.z.w ∧ (x.1.tables.lookup I).isSome ∧ γ.tab = s.γ.tab ∨ s.z.w.tables.lookup I = none ∧
      ∃ τ, x.1 = { s.z.w with tables := (I, τ) :: s.z.w.tables } ∧ γ.tab = o.elim s.γ.tab fun o => update s.γ.tab o.1.rid (some τ))) ?_ fun x x' => ?_
  · simp only [tabling, hI]
    split_ifs with k
    · exact Sim.ret fun _ _ t => ⟨rfl, rfl, s.γ, t, rfl, rfl, .inl ⟨rfl, k, rfl⟩⟩
    have k := Option.not_isSome_iff_eq_none.1 k
    simp only [StateT.run_map, down_map]
    refine Sim.map _ _ ?_
    rcases o with _ | o
    · show Sim _ (_ <$> down _) (down (_ <$> _)) _
      rw [down_map]
      exact Sim.map _ _ ((Sim.down (Ends.any _)).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨by rw [q.1], rfl, s.γ, q.2.2, rfl, rfl, .inr ⟨k, _, rfl, rfl⟩⟩)
    obtain ⟨no, li⟩ := (h o rfl).1 I hI k
    show Sim _ (((some o).filter fun o => (s.u.listed.lookup o.1.rid).isSome).elim _ _) (down (_ <$> _)) _
    rw [down_map, Option.filter_some, if_pos li, Option.elim_some]
    refine Sim.map _ _ fun T T' W W' t v => ?_
    simp only [true_or, if_true, up_each]
    refine (fresh_table o.1.rid T W (fun τ => run' (W' τ) T') (fun a b => by rw [t.tab, no]; rfl) (fun a b => t.law _ nofun) fun τ T₁ e₁ e₂ => v τ τ ⟨T.ν, T₁⟩ T'
      ⟨rfl, rfl, { s.γ with tab := update s.γ.tab o.1.rid (some τ) }, ?_, rfl, rfl, .inr ⟨k, τ, rfl, rfl⟩⟩).trans (lazy_drawn _ _ _).ge
    refine { t with
      same := fun z n => (e₂ z fun a b e => n (by subst e; simp [Ghost.Eaten])).trans (t.same z fun m => n ?_)
      tab := fun rid a b => ?_
      eat := fun x salt v c e => ⟨(e₂ _ (by intros; intro k; cases k)).trans (t.eat _ _ _ _ e).1, (t.eat _ _ _ _ e).2⟩
      unread := fun x salt c e o f => (e₂ _ (by intros; intro k; cases k)).trans (t.unread _ _ _ e o f)
      setS := fun rid a b y e => ?_ }
    · rcases z with z | z
      · cases z with
        | streams rid a b =>
          by_cases e : rid = o.1.rid
          · subst e; simp [Ghost.Eaten]
          · simpa [Ghost.Eaten, update_of_ne e] using m
        | _ => exact m
      · exact m
    · by_cases e : rid = o.1.rid
      · subst e; simp [e₁]
      · show T₁ _ = _
        rw [e₂ _ fun _ _ k => e (Cell.streams.inj (Sum.inl.inj k)).1, t.tab]; simp [update_of_ne e]
    · obtain ⟨τ', e', e''⟩ := t.setS _ _ _ _ e
      exact ⟨τ', by rw [← e']; exact update_of_ne (fun c => by rw [c, no] at e'; cases e') .., e''⟩
  refine Sim.of fun T₀ T₀' ⟨e, e', γ, t₀, g₁, g₂, tb⟩ => ?_
  subst e
  obtain ⟨w, z⟩ := x
  subst e'
  refine Sim.mono (P := Tie γ s.u) ?_ (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q => q
  have split {m : Type → Type 1} [Monad m] (x y : m (ℕ → Pair)) (f : (ℕ → Pair) → m (Response G × World G)) :
      (if Draws a then x >>= f else y >>= f) = (if Draws a then x else y) >>= f := by split_ifs <;> rfl
  rw [split, split, StateT.run_bind, StateT.run_bind, down_bind]
  refine Sim.bind (Q := fun (x x' : (ℕ → Pair) × State G) T T' => x = x' ∧ x.2 = s.z.s ∧ ∃ γ', Tie γ' s.u T T' ∧ γ'.tab = γ.tab ∧ γ'.opened = γ.opened ∧
    ((¬ Draws a ∧ x.1 = a.own.2 ∨ Draws a ∧ ∀ x ∈ o, s.u.sown.lookup x.1 = none) ∧ γ'.eat = γ.eat ∨
      Draws a ∧ ∃ y ∈ o, ∃ v', x.1 = nth v' ∧ γ'.eat = update γ.eat y (some v'))) ?_ fun x x' => ?_
  · split_ifs with d
    swap; · exact Sim.ret fun _ _ t => ⟨rfl, rfl, γ, t, rfl, rfl, .inl ⟨.inl ⟨d, rfl⟩, rfl⟩⟩
    show Sim _ ((o.filter fun o => (s.u.sown.lookup o.1).isSome).elim (_ <$> down _) _) (down (_ <$> _)) _
    rw [down_map]
    generalize f : Option.filter _ o = o'
    rcases o' with _ | x
    · refine Sim.map _ _ ((Sim.down (Ends.any _)).mono (fun _ _ t => t) fun _ _ _ _ q => ⟨by rw [q.1], rfl, γ, q.2.2, rfl, rfl, .inl ⟨.inr ⟨d, fun x m => ?_⟩, rfl⟩⟩)
      cases m; exact Option.not_isSome_iff_eq_none.1 fun k => by rw [Option.filter_some, if_pos k] at f; cases f
    obtain ⟨rfl, reg⟩ := Option.filter_eq_some_iff.1 f
    obtain ⟨n₁, n₂, n₃⟩ := (h x rfl).2 d
    rw [← g₁] at n₁; rw [← g₂] at n₂
    refine Sim.map _ _ fun T T' W W' t v => ?_
    have e (c) : up ((ditherAt x.1.i ·.1) <$> (Aid.dither x.1 x.2 c).under true (blank s.u)) = ditherAt x.1.i <$> look (.dither x.1 x.2 c) := by
      simp only [Aid.under, Aid.serve, if_true, show (blank s.u).sown = s.u.sown from rfl, reg]; rfl
    simp only [up_each, e]
    refine (fresh_dithers x.1 x.2 64 id T W (fun τ => run' (W' τ) T') injective_id (fun c => ⟨t.unread _ _ _ n₁ n₂ (t.free reg), t.law _ fun _ _ _ q => by cases q; exact n₁⟩)
      fun τ ν e₁ e₂ => v τ τ ⟨ν, T.T⟩ T'
      ⟨rfl, rfl, { γ with eat := update γ.eat x (some τ) }, ?_, rfl, rfl, .inr ⟨d, x, rfl, τ, rfl, rfl⟩⟩).trans (le_of_eq ?_)
    swap
    · have e : G.roundingRow (G.committee x.1.i) = (moved a r).transcript.task.roundingRow := congrArg G.roundingRow n₃
      rw [e]; generalize (each 64 fun _ => dither (moved a r).transcript.task.roundingRow) = q; exact (lazy_drawn _ _ _).symm
    have other {y salt} (e : (γ.eat (y, salt)).isSome) : (y, salt) ≠ x := fun c => by rw [c, n₁] at e; cases e
    have off {y salt} (c) (e : (y, salt) ≠ x) : ν (.inl (.dither y salt c)) = T.ν (.inl (.dither y salt c)) :=
      e₂ _ fun _ k => e (Prod.ext (Cell.dither.inj (Sum.inl.inj k)).1 (Cell.dither.inj (Sum.inl.inj k)).2.1)
    refine { t with
      same := fun z n => t.same z fun m => n ?_
      law := fun z n => (e₂ z fun c e => by simpa using n _ _ _ e).trans (t.law z fun y salt c e => ?_)
      eat := fun y salt v c e => ?_
      unread := fun y salt c e o f => ?_
      setD := fun y salt c d e => (t.setD _ _ _ _ e).imp_right fun m => by simpa only [update_of_ne (other m)] using m
      rel := fun i rid c m => ⟨(t.rel _ _ _ m).1, fun y salt e e₃ e₄ => (t.rel _ _ _ m).2 y salt ?_ e₃ e₄⟩
      reg := fun y salt e => ?_
      down := fun i m => ⟨(t.down i m).1, fun y salt c e e₃ => (t.down i m).2 y salt c ?_ e₃⟩ }
    · rcases z with z | z
      · cases z with
        | dither y salt c => simpa [Ghost.Eaten, update_of_ne (other m)] using m
        | _ => exact m
      · exact m
    · by_cases k : (y, salt) = x
      · rw [k]; exact n₁
      · exact (update_of_ne k ..).symm.trans (n _ _ _ e)
    · by_cases k : (y, salt) = x
      · subst k; simp only [update_self, Option.some.injEq] at e; subst e
        refine ⟨(t.unread _ _ _ n₁ n₂ (t.free reg)).trans (Eq.symm (Option.not_isSome_iff_eq_none.1 fun m => ?_)), fun _ => e₁ c⟩
        obtain ⟨_, m⟩ := Option.isSome_iff_exists.1 m
        exact (t.setD _ _ _ _ m).elim (· (t.free reg)) fun q => by simp [n₁] at q
      · have := t.eat _ _ _ c ((update_of_ne k ..).symm.trans e); exact ⟨this.1, fun q => (off c k).trans (this.2 q)⟩
    · have k : (y, salt) ≠ x := fun k => by subst k; simp at e
      exact t.unread _ _ _ ((update_of_ne k ..).symm.trans e) o f
    · have k : (y, salt) ≠ x := fun k => by subst k; subst e₃ e₄; exact n₂ (t.rel _ _ _ m).1
      simpa only [update_of_ne k] using e
    · by_cases k : (y, salt) = x
      · subst k; exact ⟨t.free reg, reg⟩
      · exact t.reg y salt (by simpa only [update_of_ne k] using e)
    · have k : (y, salt) ≠ x := fun k => by subst k; subst e₃; exact n₂ ((t.down _ m).1 _)
      simpa only [update_of_ne k] using e
  refine Sim.of fun T₀ T₀' ⟨e, e', γ', t₀, g₃, g₄, dt⟩ => ?_
  subst e
  obtain ⟨v, z⟩ := x
  subst e'
  rw [worldSettle_down (like_fed ..)]
  refine (Sim.down (γ := γ') (u := s.u) (settled ..)).mono (fun _ _ e => e.1 ▸ e.2 ▸ t₀) fun _ _ _ _ q => ⟨γ', by rw [q.1], q.2.2, ⟨rfl, rfl⟩,
    .inr ⟨a, κ, l, w, v, ha, hw, bl, fun I' m => ?_, by rw [← g₁]; exact dt, g₄.trans g₂, q.1 ▸ q.2.1⟩⟩
  cases hI.symm.trans m
  simpa only [g₃] using tb
end MoulinMajority.Adaptive.Sealed.OnBytes.Settle
