import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SettleBooks
/-! # A fall keeps what the books know -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V} {k : Kern G} {s : St G} {b : Books D}

/-! ## The game after a fall -/
theorem Inv.cast {B : Bad} (h : @Inv G B k s) : @Inv G (Bad.of k.fallen.toFinset) k s :=
  @Inv.mk G (Bad.of _) k s (@Pre.mk G (Bad.of _) k s h.below h.noroot h.root h.once h.based h.eat h.opened h.failed h.uniq h.sub h.vault
    fun _ => mem_bad.trans (List.mem_toFinset.trans (h.vault ▸ .rfl))) h.order
theorem Inv.fell {B : Bad} (h : @Inv G B k s) (j : Party G) :
    @Inv G (Bad.of (k.fallen ++ [j]).toFinset) { k with fallen := k.fallen ++ [j] } { s with z := s.z.without j } := by
  have at' (c : ℕ) : ∀ a' ∈ (s.z.without j).w.runs[c]?, ∃ a ∈ s.z.w.runs[c]?, a'.wait = if a.party = j then none else a.wait := fun a' m => by
    obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans m); exact ⟨a, e, rfl⟩
  have ov {c} (v : Over s c) : Over { s with z := s.z.without j } c := fun a' m => by
    obtain ⟨a, e, w⟩ := at' c a' m; rw [w, v a e, ite_self]
  have ln : (s.z.without j).w.runs.length = s.z.w.runs.length := List.length_map _
  refine @Inv.mk G (Bad.of _) _ _ (@Pre.mk G (Bad.of _) _ _ (fun x m => ⟨fun i c e => ln ▸ (h.below x m).1 i c e, (h.below x m).2⟩) h.noroot
    (fun rid t root i c e e' => ?_) h.once h.based h.eat (fun i rid m => ?_) (fun rid i m => ?_) h.uniq (fun i m => List.mem_append_left _ (h.sub i m))
    (congrArg (· ++ [j]) h.vault) fun _ => mem_bad.trans (List.mem_toFinset.trans (h.vault ▸ .rfl))) fun i => ?_
  · obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ e e'
    have live (w : (if a.party = j then none else a.wait).isSome) : a.party ≠ j ∧ a.wait.isSome := by
      split_ifs at w with q; exacts [(by cases w), ⟨q, w⟩]
    have same {κ} (m : κ ∈ (if a.party = j then none else a.wait)) : κ ∈ a.wait := by
      split_ifs at m; exacts [(by cases m), m]
    refine ⟨b₁, b₂, b₃, b₄, ln ▸ b₅, _, (List.getElem?_map ..).trans (congrArg _ ma), r.seat, r.task, fun w x n => ?_, fun κ m => r.shows κ (same m),
      r.fresh, fun p m => ?_, fun κ m => r.speaks κ (same m), fun w n => ?_⟩
    · have n' := List.mem_append.not.1 n
      dsimp only
      rw [if_neg fun q => q.2.elim (fun q => n' (.inr (by simp [q]))) (live w).1]
      exact r.named (live w).2 x fun m => n' (.inl m)
    · obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := r.base p m
      exact ⟨d₁, d₂, d₃, fun w => d₄ (live w).2, d₅⟩
    · exact (List.mem_append.1 n).elim (r.stands (live w).2) fun q => (live w).1 (r.seat.trans (List.mem_singleton.1 q))
  · exact (h.opened i rid m).imp (List.mem_append_left _) fun ⟨p, e, v⟩ => ⟨p, e, v.imp_right ov⟩
  · obtain ⟨a₁, ⟨p, e, v⟩, a₃⟩ := h.failed _ _ m
    exact ⟨fun x n => a₁ x fun q => n (List.mem_append_left _ q), ⟨p, e, ov v⟩, a₃⟩
  · have : (s.z.without j).w.runs.map (·.party) = s.z.w.runs.map (·.party) := List.map_map.trans rfl
    rw [runsOf, this]; exact h.order i
theorem rows_at {A B C : Type} [BEq A] [LawfulBEq A] (P : A → Prop) [DecidablePred P] (f : B → C) {l : List (A × B)} {a c}
    (h : ((l.filter fun y => P y.1).map fun y => (y.1, f y.2)).lookup a = some c) : ∃ b, l.lookup a = some b ∧ c = f b := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    obtain ⟨a', b⟩ := y
    have pa : P a := by
      obtain ⟨y, m, e⟩ := List.mem_map.1 (mem_of_lookup h)
      cases e; simpa using (List.mem_filter.1 m).2
    by_cases q : a = a'
    · subst q
      rw [List.filter_cons_of_pos (by simpa using pa), List.map_cons, List.lookup_cons_self] at h
      exact ⟨b, List.lookup_cons_self, (Option.some.inj h).symm⟩
    · rw [List.lookup_cons, beq_false_of_ne q]
      refine ih ?_
      rw [List.filter_cons] at h; split_ifs at h
      · rwa [List.map_cons, List.lookup_cons, beq_false_of_ne q] at h
      · exact h
theorem runs_at {C : Type} (j : Party G) (w : World G) (F : PrepRun G → C) (d : C) :
    (runsOf j w).map (fun c => w.runs[c]?.elim d F) = (w.runs.filter (·.party = j)).map F := by
  have f : w.runs.filter (·.party = j) = (w.runs.zipIdx.filter (·.1.party = j)).map Prod.fst := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 w.runs, List.filter_map]
    rfl
  rw [f, runsOf, List.zipIdx_map, List.filter_map, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun x m => ?_
  have := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 m).1
  simp only [comp, Prod.map, id, this, Option.elim]
theorem zip_at {A B C : Type} (f : A → Option ℕ) (g : ℕ → C) (h : B → C) (rest : List ℕ) (L : List A) : ∀ P : List B,
    P.map h = (L.filterMap f ++ rest).map g → (∀ r ∈ L, (f r).isSome) →
      (∀ x ∈ L.zip P, ∃ c, f x.1 = some c ∧ h x.2 = g c) ∧ ∀ r ∈ L, ∃ o, (r, o) ∈ L.zip P := by
  induction L with
  | nil => exact fun _ _ _ => ⟨nofun, nofun⟩
  | cons r L ih =>
    intro P e u
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (u r (.head _))
    rw [List.filterMap_cons_some hc] at e
    rcases P with _ | ⟨o, P⟩
    · cases e
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    obtain ⟨a, b⟩ := ih P e₂ fun r m => u r (.tail _ m)
    refine ⟨fun x m => ?_, fun x m => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨c, hc, e₁⟩, a x m]
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨o, .head _⟩, (b x m).imp fun _ => .tail _]

/-! ## The values that a fall shows are set -/
/-- The shelf gains values and shown keys. -/
def More (s s' : St G) : Prop := Wider s s' ∧ s'.γ = s.γ ∧ s'.u.sown = s.u.sown
theorem More.refl : More s s := ⟨.refl, rfl, rfl⟩
theorem More.trans {s' s'' : St G} (h : More s s') (h' : More s' s'') : More s s'' :=
  ⟨⟨h.1.toWider₀.trans h'.1.toWider₀, h'.1.fixed.trans h.1.fixed⟩, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
theorem tr_for {A : Type} {P : A → St G → Prop} {f : A → PUnit → Calls G (ForInStep PUnit)} (up : ∀ a s s', P a s → More s s' → P a s') (l : List A)
    (h : ∀ a ∈ l, ∀ s', More s s' → Tr (f a ⟨⟩) s' fun r s'' => r = .yield ⟨⟩ ∧ More s' s'' ∧ P a s'') :
    Tr (forIn l ⟨⟩ f) s fun _ s' => More s s' ∧ ∀ a ∈ l, P a s' := by
  induction l generalizing s with
  | nil => exact .ret ⟨.refl, nofun⟩
  | cons a l ih =>
    rw [List.forIn_cons]
    refine (h a (.head _) s .refl).bind fun r s₁ ⟨e, m, p⟩ => ?_
    subst e
    exact (ih fun x mx s₂ m₂ => h x (.tail _ mx) s₂ (m.trans m₂)).mono fun _ s₂ q =>
      ⟨m.trans q.1, fun x mx => (List.mem_cons.1 mx).elim (fun e => e ▸ up _ _ _ p q.1) (q.2 x)⟩
theorem tr_settling (B : Bad) [Bad] (h : Inv k s) (e₁ : k.roots = b.roots) (e₂ : k.base = b.base) (j : Party G) (y : Shown G)
    (rows : ∀ I row, y.rows.lookup I = some row → ∃ τ, s.z.w.tables.lookup I = some τ ∧ row = fun i => (τ j i, τ i j))
    (prep : y.prep.map (·.2) = (s.z.w.runs.filter (·.party = j)).map (·.own.2)) :
    Tr (@settling G V D b B j y) s fun _ s' => More s s' ∧
      ∀ x salt c, (s'.γ.eat (x, salt)).isSome → x.i = j → (s'.u.dithers.lookup (x, salt, c)).isSome := by
  unfold settling
  refine (tr_for (P := fun _ _ => True) (fun _ _ _ _ _ => trivial) _ fun ⟨rid, t, root⟩ m s₁ m₁ => ?one).bind fun _ s₁ ⟨m₁, _⟩ => ?two
  case one =>
    dsimp only
    split
    swap; · exact .ret ⟨rfl, .refl, trivial⟩
    rename_i row e
    obtain ⟨τ, hτ, rfl⟩ := rows _ _ e
    obtain ⟨i, c, q⟩ := (h.below _ (mem_of_lookup hτ)).2
    simp only [OnBytes.sidOf] at q; split_ifs at q
    have tb : s.γ.tab rid = some τ :=
      (h.root rid t root i c (h.uniq (rid, t, root) (e₁ ▸ (List.mem_filter.1 m).1)).1 (Option.some.inj q)).2.2.2.1.symm.trans hτ
    refine (tr_for (P := fun _ _ => True) (fun _ _ _ _ _ => trivial) _ fun i _ s₂ m₂ => ?_).bind fun _ _ q => .ret ⟨rfl, q.1, trivial⟩
    have tb₂ : s₂.γ.tab rid = some τ := by rw [m₂.2.1, m₁.2.1]; exact tb
    refine (tr_setStreams (by exact ⟨τ, tb₂, rfl⟩)).bind fun _ _ e => ?_
    subst e
    refine (tr_setStreams (by exact ⟨τ, tb₂, rfl⟩)).bind fun _ _ e => ?_
    subst e
    refine (tr_showKey fun x y e => ?_).bind fun _ _ ⟨l, e⟩ => ?_
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pair_cases e
      exacts [lookup_more _ (by simp), by simp]
    subst e
    exact .ret ⟨rfl, ⟨{ Wider.refl (s := s₂) with streams := fun _ m => lookup_more _ (lookup_more _ m) }, rfl, rfl⟩, trivial⟩
  obtain ⟨pre, ord⟩ := h.order j
  obtain ⟨z₁, z₂⟩ := zip_at (fun r : Dig × Task G × (Party G → ℕ ⊕ ℕ) => (r.2.2 j).getLeft?) (fun c => s.z.w.runs[c]?.elim 0 (·.own.2)) (·.2) pre.reverse
    (b.roots.filter fun r => (r.2.2 j).isLeft) y.prep.reverse (by
      have : (b.roots.filter fun r => (r.2.2 j).isLeft).filterMap (fun r => (r.2.2 j).getLeft?) = b.roots.filterMap fun r => (r.2.2 j).getLeft? := by
        rw [List.filterMap_filter]; congr 1; funext r; cases r.2.2 j <;> rfl
      rw [List.map_reverse, prep, ← runs_at j s.z.w (·.own.2) 0, ← ord, this, ← e₁, ← List.map_reverse, List.reverse_append, List.reverse_reverse])
    fun r m => by have := (List.mem_filter.1 m).2; revert this; cases r.2.2 j <;> simp
  refine (tr_for (P := fun (r : (Dig × Task G × (Party G → ℕ ⊕ ℕ)) × Private G × (ℕ → Pair)) s => ∀ p ∈ b.base.lookup (r.1.1, j), ∀ x ∈ p.drawn, p.rounds → ∀ c, (s.u.dithers.lookup (x.1, x.2, c)).isSome)
    (fun _ _ _ u v p m x m' r c => v.1.dithers _ (u p m x m' r c)) _ fun ⟨r, o⟩ m s₂ m₂ => ?three).bind
    fun _ s₂ ⟨m₂, q⟩ => .ret ⟨m₁.trans m₂, fun x salt c e f => ?four⟩
  case three =>
    dsimp only
    split
    swap; · rename_i n; exact .ret ⟨rfl, .refl, fun p m => (n p m).elim⟩
    rename_i p e
    rcases z : p.drawn with _ | x
    · exact .ret ⟨rfl, .refl, fun q m x m' => by cases e.symm.trans m; rw [z] at m'; cases m'⟩
    by_cases u : p.rounds
    swap; · simp only [Option.filter_some, u]; exact .ret ⟨rfl, .refl, fun q m _ _ v => by cases e.symm.trans m; exact (u v).elim⟩
    simp only [Option.filter_some, u, if_true, Option.elim]
    obtain ⟨c, hc, ho⟩ := z₁ _ m
    obtain ⟨-, -, -, -, -, a, ma, ra⟩ := h.root _ _ _ j c (h.uniq r (e₁ ▸ (List.mem_filter.1 (List.of_mem_zip m).1).1)).1 (Sum.getLeft?_eq_some_iff.1 hc)
    have m₃ := m₁.trans m₂
    refine (tr_dithers (d := o.2) ?_).bind fun _ _ q => .ret ⟨rfl, ?_, fun p' m' _ m'' _ => by cases e.symm.trans m'; cases z.symm.trans m''; exact q.2⟩
    · rw [show o.2 = a.own.2 by rw [ma] at ho; exact ho, m₃.2.1]
      exact ((ra.base p (e₂ ▸ e)).2.2.2.2 x z u).imp_left fun n f => n (m₃.1.free _ f)
    · obtain ⟨⟨l, l', rfl⟩, -⟩ := q
      exact ⟨Filled.wider ⟨l, l', rfl⟩, rfl, rfl⟩
  case four =>
    rw [(m₁.trans m₂).2.1] at e
    obtain ⟨p, mp, d, r⟩ := h.eat x salt e
    rw [f] at mp
    obtain ⟨t, root, x₁, x₂⟩ := h.based _ _ p mp
    obtain ⟨o, m⟩ := z₂ (x.rid, t, root) (List.mem_filter.2 ⟨e₁ ▸ mem_of_lookup x₁, by simp [x₂]⟩)
    exact q _ m p (e₂ ▸ mp) _ d r c
theorem Inv.dropped [Bad] (h : Inv k s) {j} (m : j ∈ s.z.falls) : Inv k ⟨s.z, { s.u with fallen := s.u.fallen ++ [j] }, s.γ.drop j⟩ := by
  refine ⟨⟨h.below, h.noroot, fun rid t root i c x x' => ?_, h.once, h.based, h.eat, fun i rid u => ?_, h.failed, h.uniq,
    fun i u => (List.mem_append.1 u).elim (h.sub i) fun u => List.mem_singleton.1 u ▸ m, h.vault, h.now⟩, h.order⟩
  · obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ x x'
    exact ⟨b₁, b₂, b₃, b₄, b₅, a, ma, { r with }⟩
  · exact u.elim (h.opened i rid) fun e => .inl ((show i = j from e) ▸ m)
theorem idle_rerun (j l κ d t) : ∀ H : Hist G, Idle (rerun D j l κ d t H) := by
  have c (x : Need G) : Idle (calmly κ x) := by cases x; exacts [idle_online _, .ret _, .ret _, .ret _]
  intro H
  induction H with
  | nil => exact .via c _
  | cons e H ih => unfold rerun; split_ifs <;> first | exact .ret _ | exact ih.bind fun _ => .via c _
theorem idle_truth (j l x) (L : Label) : Idle (truth b j l x L) := by
  cases L with
  | failed =>
    unfold truth
    exact Idle.bind (idle_seedsOf _ _ _) fun _ => Idle.bind (Idle.mapM (fun k => idle_runKey x.1.rid (pairOf j k)) _) fun _ => .ret _
  | view =>
    unfold truth
    refine Idle.bind (idle_seedsOf _ _ _) fun seeds => Idle.bind (Idle.each fun _ => Idle.bind (idle_runKey _ _) fun _ =>
      Idle.bind (idle_call _) fun _ => Idle.bind (idle_call _) fun _ => .ret _) fun κ => ?_
    have rest (d : Sessions.Coins G) : Idle (do
        let y ← rerun D j l κ d x.1.t (x.2.2.take 32); let m := bodyOf y.1.1
        let f := faceOf y.2 0
        pure (x.1.bytes j D m seeds (← if j ∈ f.echo then each G.n fun k => b.echo j k x.1.th (D.wire.said f j (m.entry k)) else pure 0)) : Calls G Bytes) :=
      Idle.bind (idle_rerun _ _ _ _ _ _) fun _ => by
        dsimp only; split_ifs
        exacts [Idle.bind (Idle.each fun _ => idle_echo _ _ _ _) fun _ => .ret _, Idle.bind (Idle.ret _) fun _ => .ret _]
    dsimp only
    split_ifs
    exacts [Idle.bind (Idle.map _ (.each fun _ => .map _ (idle_call _))) rest, Idle.bind (Idle.ret _) rest]
/-- The invariant at the parties that the books hold as fallen. -/
def Now (b : Books D) (s : St G) : Prop := @Inv G (Bad.of b.vault.fallen.toFinset) (kern b) s
theorem tri_falling (j) (h : Now b s) : Tri (falling (D := D) j) b s fun _ => Now := Tri.got <| by
  refine Tri.lift (tr_fell j) fun y s₁ q => ?_
  obtain ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ := q
  · exact Tr.ret h
  let _ := Bad.of (b.vault.fallen ++ [j]).toFinset
  have h₁ := Inv.fell h j
  refine Tri.lift (tr_settling _ h₁ rfl rfl j _ (fun I row e => ?_) (List.map_map.trans ?_)) fun _ s₂ ⟨m, st⟩ => Tri.lift (tr_fall st) fun _ s₃ e => ?_
  · exact rows_at (fun I : SessionId G => j ∈ I.1.parties ∪ I.1.receivers) (fun τ : Table G => fun i => (τ j i, τ i j)) e
  · show _ = ((s.z.w.runs.map _).filter _).map _
    rw [List.filter_map, List.map_map]; rfl
  have h₃ : Inv { kern b with fallen := b.vault.fallen ++ [j] } s₃ :=
    e ▸ (h₁.wider m.1 fun _ _ u => .inl (m.2.1 ▸ u)).dropped (m.1.falls ▸ List.mem_append_right _ (.head _))
  refine Tri.lift (P := fun v s' => v.fallen = b.vault.fallen ++ [j] ∧ Still' s₃ s') ?_ fun v s₄ ⟨ev, u⟩ => Tri.lift (Idle.mapM (fun z => ?_) _ s₄) fun out s₅ u' => ?_
  · exact (Idle.mapM (fun _ => (idle_cell (by trivial)).bind fun _ => (idle_cell (by trivial)).bind fun _ => .ret _) _ s₃).bind fun _ _ u => .ret ⟨rfl, u⟩
  · generalize List.find? _ _ = o
    cases o; exacts [.ret _, .map _ (idle_mark _ _ _ _)]
  obtain ⟨keys, fl, so, dr⟩ := v
  subst ev
  refine Tri.bind (Q := fun _ b' s' => Inv (kern b') s') (Tr.ret (h₃.still (u.trans u'))) fun _ b' s' h' => Tri.mono (Q := fun _ b' s' => Inv (kern b') s') ?_ fun _ _ _ => Inv.cast
  revert b' s'
  show Keeps _
  refine (Keeps.forIn (fun _ _ => (Keeps.idle (idle_truth _ _ _ _)).bind fun _ => (Quiet.keeps fun _ => quiet_opening _ _ _ _ _).bind fun _ => .ret _) _ _).bind fun _ =>
    (Keeps.forIn (fun _ _ => (keeps_ending _ _).bind fun _ => .ret _) _ _).bind fun _ => (Keeps.forIn (fun z _ => ?_) _ _).bind fun _ => .ret _
  have rest (m) : Keeps (D := D) (opening z.1.1 z.1.2.1 (among z.2 z.1.1) z.1.2.2 m >>= fun _ => pure (ForInStep.yield PUnit.unit)) :=
    (Quiet.keeps fun _ => quiet_opening _ _ _ _ _).bind fun _ => .ret _
  dsimp only
  split
  exacts [(keeps_plain _ _).bind rest, (keeps_shownBy _ _).bind rest]
theorem tr_front (x) (h : Now b s) : Tr (front x b) s fun r s' => Now r.2 s' := by
  let _ := Bad.of b.vault.fallen.toFinset
  cases x with
  | oracle z => cases z; exacts [.map _ ((idle_online _ s).mono fun _ _ => Inv.still h), .map _ ((idle_ask _ s).mono fun _ _ => Inv.still h)]
  | step i run x => simp only [front]; split_ifs; exacts [.map _ ((keeps_stepping i x b s h).mono fun _ _ _ => Inv.cast), .ret h]
  | corrupt j => simp only [front]; split_ifs; exacts [.ret h, .map _ (tri_falling j h)]
  | ideal _ x => exact x.elim
end MoulinMajority.Adaptive.Sealed.OnBytes.Settle
