import MoulinMajority.Sealed.Adaptive.Moves.Proof.SettleInv
/-! # The moves of the books keep what they know -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {k : Kern G} {s s' : St G}

theorem same_st (z : s'.z = s.z) (u : Kept s s') (g : s'.γ = s.γ) (d : s'.d = s.d) : s' = s := by
  obtain ⟨_, _, _, _⟩ := s'; obtain ⟨_, _, _, _⟩ := s; obtain ⟨u, -⟩ := u; dsimp only at *; rw [z, u, g, d]
theorem tc_count : Tc (move .look) s fun c s' => c.2 = s.z.w.runs.length ∧ s' = s :=
  (tc_move (x := .look) (fun _ _ _ e => by cases e) (ends_count s.z)).mono fun _ _ d q => ⟨q.1.1, same_st q.1.2 q.2.1 q.2.2 d⟩
theorem tc_look : Tc (move (.online .look)) s fun c s' => c.2.1.length = (lates s.z.s).length ∧ s' = s :=
  (tc_move (x := .online .look) (fun _ _ _ e => by cases e) (ends_late s.z)).mono fun _ _ d q => ⟨q.1.1, same_st q.1.2 q.2.1 q.2.2 d⟩
theorem tc_late : Tc lateRuns s fun n s' => n = (lates s.z.s).length ∧ s' = s := .map _ tc_look
theorem tc_stores : Tc stores s fun _ s' => s' = s := .map _ (tc_look.mono fun _ _ _ q => q.2)
theorem tc_ora (x) : Tc (move (.online (.ora x))) s fun _ s' => s' = s :=
  (tc_move (x := .online (.ora x)) (fun _ _ _ e => by cases e) (ends_ora x s.z)).mono fun _ _ d q => same_st q.1 q.2.1 q.2.2 d
/-- The dictionary has numbers for the public part x. -/
def Has (d : Dict G) (x : KeyInfo) : Prop := (d.runs.lookup x.runNo).isSome ∧ (d.keys.lookup x.keyNo).isSome
/-- What the dictionary holds of the parties of runs, of wide integers and of stored shares. -/
structure Lk (z : Stand G) (used : Used G) (wide : Party G × Source × Dig → Option Vals) (d : Dict G) : Prop where
  (early : d.early = z.w.runs.map (·.party)) (later : d.later = (lates z.s).map (·.1)) (zero : Zero z.w)
  used : ∀ x, x ∈ used ↔ (d.wides.lookup x).isSome
  wide : ∀ x, ((d.wides.lookup x).join = none → wide x = none) ∧ ∀ c ∈ (d.wides.lookup x).join, ∃ v, (lates z.s)[c]? = some (x.1, v) ∧ wide x = some v
  stored : ∀ x ∈ d.stored, Has d x
abbrev St.Lk (s : St G) : Prop := Settle.Lk s.z s.γ.used s.γ.wide s.d
def New (t : Task G) (j : Party G) (a : PrepRun G) : Prop := a.party = j ∧ a.transcript = ⟨t, []⟩ ∧ (∀ k, a.own.1.named k = none) ∧ a.log ≠ [] ∧
  ∀ κ ∈ a.wait, ∀ r l, Shows t j (κ r l) ∧ Speaks 2 (κ r l) ∧ Clean t (κ r l)
def Begun (t : Task G) (L : List (Party G)) (s : St G) (l : List (Party G × (ℕ ⊕ ℕ))) (s' : St G) : Prop :=
  Wider s s' ∧ s'.γ = s.γ ∧ (∀ j c, (j, .inl c) ∈ l → j ∈ L ∧ s.z.w.runs.length ≤ c ∧ t.Ok ∧ ∃ a ∈ s'.z.w.runs[c]?, New t j a) ∧
    ∀ j j' c, (j, .inl c) ∈ l → (j', .inl c) ∈ l → j = j'
/-- The dictionary notes the task t and the parties of the new runs, and nothing else. -/
def Noted (t : Task G) (s : St G) (l : List (Party G × (ℕ ⊕ ℕ))) (s' : St G) : Prop := (∃ x y, s'.d = { s.d with tasks := x, early := y }) ∧ (s'.u = s.u ∧ (s.Lk → s'.Lk)) ∧
  (∀ c < s.z.w.runs.length, s'.d.tasks.lookup c = s.d.tasks.lookup c) ∧ ∀ j c, (j, .inl c) ∈ l → s'.d.tasks.lookup c = some t ∧ ∀ x ∈ keyIn t, x ∈ s.d.stored
abbrev startOne (t : Task G) (j : Party G) : Deeds G (Party G × (ℕ ⊕ ℕ)) := (fun c => (j, c.elim (.inr 0) Sum.inl)) <$> deed (.start j t)
theorem tr_starting (t j) : Tr (startOne t j) s fun y s' => (Begun (s.d.task false t) [j] s [y] s' ∧ Noted t s [y] s') ∧ ∀ c, y.2 = .inl c → c < s'.z.w.runs.length := by
  refine .map _ (tr_deed _ ?_)
  simp only [Step.translate]
  split_ifs with sd
  swap; · exact .ret ⟨⟨⟨.refl, rfl, fun _ _ m => by simp at m, fun _ _ _ m => by simp at m⟩, ⟨_, _, rfl⟩, ⟨rfl, id⟩, fun _ _ => rfl, fun _ _ m => by simp at m⟩, nofun⟩
  generalize s.d.task false t = t'
  refine tc_count.bind fun c _ _ ⟨e₁, q⟩ => ?_
  subst q
  refine (tc_move (x := .start j t') (fun _ _ _ e => by cases e) (ends_start j t' _)).bind fun _ s₂ _ ⟨⟨w₂, z₂⟩, ⟨u, fl⟩, g⟩ => tc_count.bind fun c' _ _ ⟨e₃, q⟩ => .ret ?_
  subst q
  dsimp only at w₂ z₂
  obtain w | ⟨ok, cm, tb, a, rs, n⟩ := w₂
  · rw [if_neg (by rw [e₁, e₃, w]; exact lt_irrefl _)]
    exact ⟨⟨⟨Calm.wider ⟨w, ⟨u, fl⟩, g⟩, g, fun _ _ m => by simp at m, fun _ _ _ m => by simp at m⟩, ⟨_, _, rfl⟩,
      ⟨u, fun h => ⟨w ▸ h.early, z₂ ▸ h.later, w ▸ h.zero, g ▸ h.used, by rw [g, z₂]; exact h.wide, h.stored⟩⟩, fun _ _ => rfl, fun _ _ m => by simp at m⟩, nofun⟩
  have ln := congrArg List.length rs
  rw [List.length_append, List.length_singleton] at ln
  rw [if_pos (by rw [e₁, e₃, ln]; omega), e₁]
  dsimp only [Option.elim]
  refine ⟨⟨⟨⟨tb, by rw [ln]; omega, fun c h => by rw [rs, List.getElem?_append_left h], by rw [g], by rw [g], by rw [g], by rewrite [u]; exact fun _ => id,
    by rewrite [u]; exact fun _ => id, by rewrite [u]; exact fun _ => id, fl, by rw [u], by rewrite [u]; exact fun _ => id⟩, g, fun j' c m => ?_, fun _ _ _ m m' => by simp at m m'; rw [m.1, m'.1]⟩,
    ⟨_, _, rfl⟩, ⟨u, fun h => ⟨by rw [rs, List.map_append, ← h.early, ← n.1]; rfl, z₂ ▸ h.later, fun y m => h.zero y (cm ▸ m), g ▸ h.used, by rw [g, z₂]; exact h.wide, h.stored⟩⟩,
    fun c h => ?_, fun _ c m => ?_⟩, fun c e => ?_⟩
  · cases List.mem_singleton.1 m
    exact ⟨.head _, le_rfl, ok, a, by rw [rs]; simp, n⟩
  · rw [List.lookup_cons, beq_false_of_ne h.ne]
  · cases List.mem_singleton.1 m; exact ⟨List.lookup_cons_self, sd⟩
  · cases e; rw [ln]; omega
theorem tr_starts (t) (L : List (Party G)) : Tr (L.mapM (startOne t)) s fun l s' => Begun (s.d.task false t) L s l s' ∧ Noted t s l s' := by
  induction L generalizing s with
  | nil => exact .ret ⟨⟨.refl, rfl, nofun, nofun⟩, ⟨_, _, rfl⟩, ⟨rfl, id⟩, fun _ _ => rfl, nofun⟩
  | cons j L ih =>
    rw [List.mapM_cons]
    refine (tr_starting t j).bind fun y s₁ ⟨⟨⟨w₁, g₁, a₁, _⟩, ⟨x₁, y₁, d₁⟩, k₁, n₁, m₁⟩, lt⟩ => ih.bind fun l s₂ ⟨⟨w₂, g₂, a₂, b₂⟩, ⟨x₂, y₂, d₂⟩, k₂, n₂, m₂⟩ => .ret
      ⟨⟨w₁.trans w₂, g₂.trans g₁, fun j' c m => ?_, fun i i' c m m' => ?_⟩, ⟨x₂, y₂, by rw [d₂, d₁]⟩, ⟨k₂.1.trans k₁.1, k₂.2 ∘ k₁.2⟩,
        fun c h => (n₂ c (h.trans_le w₁.len)).trans (n₁ c h), fun j' c m => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨x₁, x₂, x₃, a, x₄, x₅⟩ := a₁ j' c (.head _)
        exact ⟨by simp [List.mem_singleton.1 x₁], x₂, x₃, a, (w₂.runs c (lt c rfl)).trans x₄, x₅⟩
      · have e : s₁.d.task false t = s.d.task false t := by rw [d₁]; cases t <;> rfl
        obtain ⟨x₁, x₂, x₃⟩ := e ▸ a₂ j' c m
        exact ⟨.tail _ x₁, w₁.len.trans x₂, x₃⟩
    · rcases List.mem_cons.1 m with e | n <;> rcases List.mem_cons.1 m' with e' | n'
      · exact congrArg Prod.fst (e.trans e'.symm)
      · exact absurd (lt c (by rw [← e])) (not_lt.2 (a₂ _ _ n').2.1)
      · exact absurd (lt c (by rw [← e'])) (not_lt.2 (a₂ _ _ n).2.1)
      · exact b₂ _ _ _ n n'
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨(n₂ c (lt c rfl)).trans (m₁ _ _ (.head _)).1, (m₁ _ _ (.head _)).2⟩, ⟨(m₂ _ _ m).1, by have := (m₂ _ _ m).2; rwa [d₁] at this⟩]
/-- What a reply does beside the run that takes it. -/
def Moved (s : St G) (c : ℕ) (o : Sown G × Dig × Bool) (s' : St G) : Prop :=
  s'.γ.real = s.γ.real ∧ s'.u = s.u ∧ s'.z.w.runs.map (·.party) = s.z.w.runs.map (·.party) ∧ Widened s c o s'
theorem seats_set {l : List (PrepRun G)} {c a a'} (h : l[c]? = some a) (e : a'.party = a.party) : (l.set c a').map (·.party) = l.map (·.party) := by
  rw [List.map_set, e]; exact set_same (by rw [List.getElem?_map, h]; rfl)
theorem tc_moved {c r p o} {s₀ : St G} (e₀ : s = s₀.late (.reply c r p)) (h : ∀ a ∈ s.z.w.runs[c]?, a.wait.isSome →
      (∀ I ∈ (moved a r).transcript.sid, s.z.w.tables.lookup I = none → s.γ.tab o.1.rid = none ∧ (s.u.listed.lookup o.1.rid).isSome) ∧
      (Draws a → ∀ x ∈ batchOf o, s.γ.eat x = none ∧ (x.1.i, x.1.rid) ∉ s.γ.opened ∧ G.committee x.1.i = a.transcript.task.committee) ∧
      o.1.i ∉ s.u.fallen ∧ ∀ κ ∈ a.wait, ∀ r l, Clean a.transcript.task (κ r l)) :
    Tc (move (.reply c r p) (some o)) s₀ fun y s' => Kept s s' ∧ Moved s₀ c o s' ∧ (Exit s.z.w c y s'.z.w ∧ Same s.γ s'.γ ∨ Took s c r p o y s') := by
  refine (tc_reply e₀ h).mono fun y s' _ ⟨u, ⟨g, w₁, w₂, w₃⟩, q⟩ => ⟨u, ?_, q⟩
  have st : s'.z.w.runs.map (·.party) = s.z.w.runs.map (·.party) := by
    obtain ⟨⟨-, ⟨w, -⟩ | ⟨a, ma, w⟩⟩, -⟩ | ⟨a, κ, l, w, v, ma, -, tb, -, -, -, a', rs, pa, -⟩ := q
    · rw [w]
    · rw [w]; exact seats_set ma rfl
    obtain ⟨I, hI⟩ : ∃ I, (moved a r).transcript.sid = some I := by simp [moved, Transcript.sid, List.getLast?_cons]
    have : w.runs = s.z.w.runs := by obtain ⟨rfl, -⟩ | ⟨-, _, rfl, -⟩ := tb I hI <;> rfl
    rw [rs, this]; exact seats_set ma pa
  subst e₀
  have keeps (a) := @rename_keeps G (Bad.of s₀.z.fallen) a p.named
  refine ⟨g, u.1, st.trans (List.ext_getElem? fun n => ?_), w₁, w₂, w₃.imp_right fun ⟨a, ma, x, e₁, e₂⟩ => ?_⟩
  · rw [List.getElem?_map, List.getElem?_map, late_get, Option.map_map]
    refine congrArg (Option.map · _) (funext fun a => ?_)
    dsimp only [comp]; split_ifs; exacts [(keeps a).1, rfl]
  · rw [late_get] at ma
    obtain ⟨b, mb, rfl⟩ := Option.map_eq_some_iff.1 ma
    rw [if_pos rfl, (keeps b).1] at e₁; rw [if_pos rfl, (keeps b).2.1] at e₂
    exact ⟨b, mb, x, e₁, e₂⟩
variable [Bad]
theorem Inv.rooted (h : Inv k s) {rid t l} (n : k.roots.lookup rid = none) (li : (s.u.listed.lookup rid).isSome) (b : Begun t (honest (t.parties ∪ t.receivers)) s l s') :
    Inv { k with roots := (rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots } s' := by
  obtain ⟨w, g, a, inj⟩ := b
  have h' := h.wider w fun _ _ m => .inl (g ▸ m)
  have off {y} (u : y ≠ rid) : ((rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots).lookup y = k.roots.lookup y := by
    rw [List.lookup_cons, beq_false_of_ne u]
  have mem {j c} (e : (l.lookup j).getD (.inr 0) = .inl c) : (j, .inl c) ∈ l := by
    rcases x : l.lookup j with _ | y <;> rw [x] at e
    · cases e
    · exact (show y = _ from e) ▸ mem_of_lookup x
  have nb (j) : k.base.lookup (rid, j) = none := Option.eq_none_iff_forall_ne_some.2 fun p m => by
    obtain ⟨_, _, e, -⟩ := h.based _ _ p m; rw [n] at e; cases e
  have lt {j c} (m : (j, Sum.inl c) ∈ l) : c < s'.z.w.runs.length := let ⟨_, _, _, _, e, _⟩ := a j c m; (List.getElem?_eq_some_iff.1 e).1
  refine ⟨h'.below, fun y e => ?_, fun y t' root j c e e' => ?_, fun y t' root j y' t'' root' j' c e e' x x' => ?_, fun y j p m => ?_, h'.eat, h'.opened, h'.failed,
    fun y m => let ⟨t', r, e, z⟩ := h'.flow y m; ⟨t', r, (off fun c => by rw [c, n] at e; cases e).trans e, z⟩, h'.tabbed, h'.sub, h'.vault, h'.now⟩
  · exact h'.noroot y ((off fun c => by subst c; simp at e).symm.trans e)
  · rcases lookup_new e with ⟨rfl, x⟩ | ⟨-, e⟩
    · cases x
      obtain ⟨x₁, x₂, x₃, b, x₄, x₅, x₆, x₇, x₈, x₉⟩ := a j c (mem e')
      have hj : j ∈ (t.parties ∪ t.receivers) \ G.corrupt := by simpa only [honest, mem_sort] using x₁
      refine ⟨x₃, (mem_sdiff.1 hj).1, w.list _ li, ?_, fun j c e => lt (mem e), b, x₄, x₅, by rw [x₆], fun _ i _ => x₇ i,
        fun κ m => ⟨fun r l => (x₉ κ m r l).1, x₈⟩, fun _ => ⟨by rw [x₆], nb j⟩, fun p m => (by rw [nb] at m; cases m),
        fun κ m r l => by rw [x₆]; exact (x₉ κ m r l).2.1, fun _ f => (mem_sdiff.1 hj).2 ((h'.now _).2 f), fun κ m r l => (x₉ κ m r l).2.2⟩
      rw [h'.noroot _ n, w.tables]
      refine Option.eq_none_iff_forall_ne_some.2 fun τ m => absurd ((h.below _ (mem_of_lookup m)).1 j c ?_) (not_lt.2 x₂)
      simp only [sidOf, if_pos (mem_sdiff.1 hj).1, e']
    · obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h'.root _ _ _ _ _ e e'
      exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with }⟩
  · rcases lookup_new e with ⟨q, z⟩ | ⟨-, f⟩ <;> rcases lookup_new e' with ⟨q', z'⟩ | ⟨-, f'⟩
    · cases z; cases z'; rw [q, q', inj _ _ _ (mem x) (mem x')]
    · cases z; exact absurd ((h.root _ _ _ _ _ f' x').2.2.2.2.1 _ _ x') (not_lt.2 (a _ _ (mem x)).2.1)
    · cases z'; exact absurd ((h.root _ _ _ _ _ f x).2.2.2.2.1 _ _ x) (not_lt.2 (a _ _ (mem x')).2.1)
    · exact h.once _ _ _ _ _ _ _ _ _ f f' x x'
  · obtain ⟨t', root, e, e'⟩ := h.based _ _ p m
    exact ⟨t', root, (off fun c => by rw [c, n] at e; cases e).trans e, e'⟩
theorem Runs.ready (h : Inv k s) {rid t root j c a} (r : Runs k s rid t root j c a) {x : Sown G} (xi : x.i = j) (w : a.wait.isSome) :
    x.i ∉ s.u.fallen ∧ ∀ κ ∈ a.wait, ∀ r l, Clean a.transcript.task (κ r l) := ⟨fun m => r.stands w (xi ▸ h.sub _ m), r.task ▸ r.clean⟩
theorem tc_deal {s₀ : St G} {rid t root i no named} {x : Sown G} {v₀ : Dig} {fl rd : Bool} (e₀ : s = s₀.late (.reply no { nonces := root, sid := rid } ⟨named, 0, ∅⟩)) (h : Inv k s)
    (hf : fl → t.attempts = 0) (hr : rd ↔ i ∈ t.rounders ∧ t.attempts ≠ 0) (e : k.roots.lookup rid = some (t, root)) (e' : root i = .inl no)
    (n : k.dealt.lookup (rid, i) = none) (nm : ∀ j ∉ G.corrupt, named j = none) (xr : x.rid = rid) (xi : x.i = i) :
    Tc (move (.reply no { nonces := root, sid := rid } ⟨named, 0, ∅⟩) (some (x, v₀, fl))) s₀ fun y s' => Moved s₀ no (x, v₀, fl) s' ∧
      Inv { k with base := ((rid, i), ⟨no, rd, none, false, none⟩) :: k.base, dealt := ((rid, i), bodyOf y) :: k.dealt } s' := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨p₀, nb⟩ := r.fresh n
  have sid : (moved a { nonces := root, sid := rid }).transcript.sid = some (sidOf t root rid) := by simp [moved, Transcript.sid, p₀, r.task, sidOf]
  have nd : ¬ Draws a := fun d => by rw [Draws, p₀] at d; cases d.1
  have de {y} (z : Dig × Party G) (u : z ≠ (rid, i)) : (((rid, i), y) :: k.dealt).lookup z = k.dealt.lookup z := by rw [List.lookup_cons, beq_false_of_ne u]
  have ne {x salt} (u : x.i = i) (v : x.rid = rid) : ¬ (s.γ.eat (x, salt)).isSome := fun m => by
    obtain ⟨⟨p, m, -⟩, -⟩ := h.eat x salt m; rw [u, v, nb] at m; cases m
  have no' (w : a.wait.isSome) : (i, rid) ∉ s.γ.opened := fun m => by
    obtain f | ⟨p, m, -⟩ := h.opened _ _ m
    exacts [r.stands w f, by rw [nb] at m; cases m]
  have nf : ¬ (k.failed.lookup (rid, i)).isSome := fun m => by obtain ⟨-, ⟨p, m, -⟩, -⟩ := h.failed _ _ m; rw [nb] at m; cases m
  refine (tc_moved e₀ fun b mb w => ?_).mono fun y s' _ ⟨u, gr, q⟩ => ⟨gr, ?_⟩
  · cases ma.symm.trans mb
    exact ⟨fun I m z => by cases sid.symm.trans m; rw [xr, ← b₄]; exact ⟨z, b₃⟩, fun d => (nd d).elim, r.ready h xi w⟩
  have dead {a'} (rs : s'.z.w.runs = s.z.w.runs.set no a') (tb : s'.z.w.tables = s.z.w.tables) (g : Same s.γ s'.γ) (w : a'.wait = none) (p : a'.party = a.party)
      (d : a'.transcript = a.transcript) := h.step (s' := s') (p' := ⟨no, rd, none, false, none⟩) (dealt := ((rid, i), bodyOf y) :: k.dealt)
    e e' u rs g.opened (.inl ⟨tb, g.tab⟩) (fun _ m => .inl (g.flow ▸ m)) rfl (fun _ _ _ => by rw [g.eat]) (fun _ _ u v m => (ne u v (g.eat ▸ m)).elim) de
    ⟨p ▸ r.seat, d ▸ r.task, by simp [w], by simp [w], by simp, fun p m => by
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m; exact ⟨rfl, hr, nofun, by simp [w], nofun⟩, by simp [w], by simp [w], by simp [w]⟩
    (fun _ => .inr w) fun m => (nf m).elim
  obtain ⟨⟨-, ⟨w, z⟩ | ⟨b, mb, w⟩⟩, g⟩ | ⟨b, κ, l, w, v, mb, hw, tb, dt, op, se⟩ := q
  · have : a.wait = none := (z a ma).elim id fun z => Option.eq_none_iff_forall_ne_some.2 fun κ m => (r.shows κ m).2 z
    exact dead (a' := a) (by rw [w]; exact (set_same ma).symm) (by rw [w]) g this rfl rfl
  · cases ma.symm.trans mb; exact dead (a' := { a with wait := none }) (by rw [w]) (by rw [w]) g rfl rfl rfl
  cases ma.symm.trans mb
  obtain ⟨c₁, a', c₂, c₃, c₄, c₅, c₆, -, c₈, -⟩ := settled_wait se rfl ((r.shows κ hw).1 ..)
  have wt : a.wait.isSome := by simp [hw]
  have eat : s'.γ.eat = s.γ.eat := dt.elim (·.2) fun d => (nd d.1).elim
  have tb := tb _ sid
  have rs : s'.z.w.runs = s.z.w.runs.set no a' := by rw [c₂]; obtain ⟨rfl, -⟩ | ⟨-, _, rfl, -⟩ := tb <;> rfl
  refine h.step (a' := a') e e' u rs op ?_ (fun y m => ?_) rfl (fun _ _ _ => by rw [eat])
    (fun _ _ u v m => (ne u v (eat ▸ m)).elim) de ⟨c₃.trans r.seat, by rw [c₄]; exact r.task, fun _ j m => ?_, c₆, by simp, fun p m => ?_,
      by rw [c₄]; exact c₈ _ (r.speaks κ hw ..), fun _ => u.2 ▸ r.stands wt,
      settled_clean se rfl (r.clean κ hw _ _) a' (by rw [rs]; exact List.getElem?_set_self (b₅ _ _ e'))⟩ (fun m => (no' wt m).elim) fun m => (nf m).elim
  · rw [c₁]; exact tb.imp (fun ⟨x, _, y, _⟩ => ⟨by rw [x], y⟩) fun ⟨_, τ, x, y, _⟩ => ⟨τ, by rw [x], by rw [y, ← xr]⟩
  · obtain ⟨-, -, -, z⟩ | ⟨-, _, -, -, z⟩ := tb
    exacts [.inl (z ▸ m), (z y m).imp_right fun q => ⟨q.1.trans xr, hf q.2⟩]
  · have z : (s.z.names no ⟨named, 0, ∅⟩).named j = none := by
      have := nm j fun c => m (u.2 ▸ (h.now j).1 c)
      unfold Stand.names; split_ifs
      exacts [by simp [this], this]
    simp only [c₅, owned, p₀, List.length_nil, if_true, z, ite_self]
  simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
  refine ⟨rfl, hr, nofun, fun _ => ⟨by rw [c₄]; exact sid, ?_, fun _ _ => by rw [c₄]; simp [owned, moved, p₀], nofun⟩, nofun⟩
  obtain ⟨rfl, x, y, -⟩ | ⟨-, τ, -, y, -⟩ := tb
  · rw [y, ← b₄]; exact x
  · rw [y]; simp [xr]
/-- What the books may do with the dithers that a message of party j shows. -/
def Can (k : Kern G) (s : St G) (j : Party G) (rid : Dig) (y : Message G) : Option (Option (Sown G × Dig)) → Prop
  | some (some o) => ∀ (c : Fin 64) d, y.seeds c = some d → (∃ p ∈ k.base.lookup (rid, j), p.drawn = some o) ∧ (¬ s.u.Free o.1 ∨ ∃ v, s.γ.eat o = some v ∧ v c = d)
  | some none => (k.failed.lookup (rid, j)).isSome
  | none => True
theorem tc_feed {s₀ : St G} {j} {p : Base G} {r handed salt} {x : Sown G} (z₀ : s = s₀.late (.reply p.no r ⟨fun _ => none, handed, ∅⟩)) (h : Inv k s)
    (e₀ : k.base.lookup (x.rid, j) = some p) (xi : x.i = j) (nf : k.failed.lookup (x.rid, j) = none) (reg : (s.u.sown.lookup x).isSome ∨ ¬ s.u.Free x ∨ x.i ∈ s.u.fallen) :
    Tc (move (.reply p.no r ⟨fun _ => none, handed, ∅⟩) (some (x, salt, false))) s₀ fun y s' => Moved s₀ p.no (x, salt, false) s' ∧ ∀ load (c : Bool), (c ↔ ∃ b, y = .sent b) →
      let k' := { k with base := ((x.rid, j), { p with load := load, drawn := if c then some (p.drawn.getD (x, salt)) else p.drawn }) :: k.base }
      Inv k' s' ∧ Can k' s' j x.rid (bodyOf y) (some (some (p.drawn.getD (x, salt)))) := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r'⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, d₃, d₄, d₅⟩ := r'.base p e₀
  have grp (c : Prop) [Decidable c] : ∀ y ∈ (if c then some (p.drawn.getD (x, salt)) else p.drawn), y.1.i = j ∧ y.1.rid = x.rid := fun y m => by
    split_ifs at m
    · cases m; rcases z : p.drawn with _ | y
      exacts [⟨xi, rfl⟩, d₃ y z]
    · exact d₃ y m
  have keep (c : Prop) [Decidable c] {y} (m : p.drawn = some y) : (if c then some (p.drawn.getD (x, salt)) else p.drawn) = some y := by rw [m]; simp
  have fr : ¬ k.dealt.lookup (x.rid, j) = none := fun z => by rw [(r'.fresh z).2] at e₀; cases e₀
  have first (w : a.wait.isSome) (d : a.transcript.past.length = 1) : p.drawn = none := Option.eq_none_iff_forall_ne_some.2 fun y m => by
    have := (d₄ w).2.2.2 y m; omega
  have ne {y salt} (u : y.i = j) (v : y.rid = x.rid) (m : (s.γ.eat (y, salt)).isSome) : (p.drawn = some (y, salt) ∧ p.rounds) ∧ (s.γ.tab x.rid).isSome := by
    obtain ⟨⟨q, m, z⟩, tb⟩ := h.eat y salt m; rw [u, v] at m; cases e₀.symm.trans m; exact ⟨z, v ▸ tb⟩
  have pos (w : a.wait.isSome) : a.transcript.past ≠ [] := fun z => by have := (d₄ w).1; simp [Transcript.sid, z] at this
  have op' (w : a.wait.isSome) (m : (j, x.rid) ∈ s.γ.opened) : p.drawn.isSome := by
    obtain f | ⟨q, m, z⟩ := h.opened _ _ m
    · exact (r'.stands w f).elim
    cases e₀.symm.trans m
    exact z.resolve_right fun z => by rw [z a ma] at w; cases w
  refine (tc_moved z₀ fun b mb w => ?_).mono fun y s' _ ⟨u, gr, q⟩ => ⟨gr, fun load c hc => ?_⟩
  · cases ma.symm.trans mb
    refine ⟨fun I m z => ?_, fun d y my => ?_, r'.ready h xi w⟩
    on_goal 2 => cases my; refine ⟨Option.not_isSome_iff_eq_none.1 fun m => ?_, fun m => ?_, ?_⟩
    · rw [moved_sid (pos w), (d₄ w).1] at m; cases m; rw [← b₄]; exact ⟨z, b₃⟩
    · have := (ne xi rfl m).1.1; rw [first w d.1] at this; cases this
    · have := op' w (xi ▸ m); rw [first w d.1] at this; cases this
    · have := d.2.1; rw [r'.seat, r'.task] at this
      rw [xi, r'.task]; exact (mem_filter.1 (b₁.1 ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 this))))).2
  obtain ⟨⟨ns, q⟩, g⟩ | ⟨b, κ, l, w, v, mb, hw, tb, dt, op, se⟩ := q
  · have no : ¬ c = true := fun u => let ⟨b, e⟩ := hc.1 u; ns b e
    simp only [if_neg no]
    have dead {a'} (rs : s'.z.w.runs = s.z.w.runs.set p.no a') (tb : s'.z.w.tables = s.z.w.tables) (w : a'.wait = none) (q : a'.party = a.party)
        (d : a'.transcript = a.transcript) (o : a'.own = a.own) := h.step (s' := s') (p' := { p with load := load }) (dealt := k.dealt)
      e e' u rs g.opened (.inl ⟨tb, g.tab⟩) (fun _ m => .inl (g.flow ▸ m)) rfl (fun _ _ _ => by rw [g.eat]) (fun _ _ u v m => ne u v (g.eat ▸ m)) (fun _ _ => rfl)
      ⟨q ▸ r'.seat, d ▸ r'.task, by simp [w], by simp [w], fun z => (fr z).elim, fun p m => by
        simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
        exact ⟨rfl, d₂, d₃, by simp [w], by rw [u.1, g.eat, o]; exact d₅⟩, by simp [w], by simp [w], by simp [w]⟩ (fun _ => .inr w) fun m => by simp [nf] at m
    refine ⟨?_, fun c d z => by cases y <;> first | cases z | exact (ns _ rfl).elim⟩
    obtain ⟨w, z⟩ | ⟨b, mb, w⟩ := q
    · have : a.wait = none := (z a ma).elim id fun z => Option.eq_none_iff_forall_ne_some.2 fun κ m => (r'.shows κ m).2 z
      exact dead (a' := a) (by rw [w]; exact (set_same ma).symm) (by rw [w]) this rfl rfl rfl
    · cases ma.symm.trans mb; exact dead (a' := { a with wait := none }) (by rw [w]) (by rw [w]) rfl rfl rfl rfl
  cases ma.symm.trans mb
  have wt : a.wait.isSome := by simp [hw]
  obtain ⟨c₁, a', c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := settled_wait se rfl ((r'.shows κ hw).1 ..)
  obtain ⟨rfl, -, tab, fl⟩ | ⟨z, -⟩ := tb _ ((moved_sid (pos wt)).trans (d₄ wt).1)
  swap; · have := (d₄ wt).2.1; rw [← b₄, z] at this; cases this
  have now (f : p.rounds) : (if c then some (p.drawn.getD (x, salt)) else p.drawn) = some (p.drawn.getD (x, salt)) := by
    rcases z : p.drawn with _ | o
    · have sp := r'.speaks κ hw r l
      rw [(d₄ wt).2.2.1 f z] at sp
      rw [if_pos (hc.2 (c₉ (.inr sp)))]
    · simp
  have key : p.rounds → ¬ s'.u.Free (p.drawn.getD (x, salt)).1 ∨ ∃ v', s'.γ.eat (p.drawn.getD (x, salt)) = some v' ∧ v = nth v' := fun f => by
    obtain ⟨f₁, f₂⟩ := d₂.1 f
    rw [u.1]
    obtain ⟨⟨nd, rfl⟩ | ⟨d, un⟩, ea⟩ | ⟨d, _, ⟨⟩, v', rfl, ea⟩ := dt
    · rcases z : p.drawn with _ | y
      · exact (nd ⟨(d₄ wt).2.2.1 f z, by rw [r'.seat, r'.task]; exact f₁, by rw [r'.task]; exact f₂⟩).elim
      · rw [ea]; exact d₅ y z f
    · rw [first wt d.1]
      exact .inl ((reg.resolve_left (by simp [un _ rfl])).resolve_right fun c => r'.stands wt (xi ▸ h.sub _ c))
    · rw [first wt d.1]; exact .inr ⟨v', by simp [ea], rfl⟩
  refine ⟨h.step (a' := a') e e' u c₂ op (.inl ⟨c₁, tab⟩) (fun _ m => .inl (fl ▸ m)) rfl (fun y salt' n => ?_) (fun y salt' f₁ f₂ m => ⟨?_, (d₄ wt).2.1⟩) (fun _ _ => rfl)
    ⟨c₃.trans r'.seat, by rw [c₄]; exact r'.task, fun _ i m => ?_, c₆, fun z => (fr z).elim, fun q m => ?_,
      by rw [c₄]; exact c₈ _ (r'.speaks κ hw ..), fun _ => u.2 ▸ r'.stands wt,
      settled_clean se rfl (r'.clean κ hw _ _) a' (by rw [c₂]; exact List.getElem?_set_self (b₅ _ _ e'))⟩ (fun m => .inl ?_) fun m => by simp [nf] at m, fun c d z => ?_⟩
  · obtain ⟨-, ea⟩ | ⟨-, _, ⟨⟩, v', -, ea⟩ := dt <;> rw [ea]
    exact update_of_ne (fun c => n (by cases c; exact ⟨xi, rfl⟩)) ..
  · obtain ⟨-, ea⟩ | ⟨d, _, ⟨⟩, v', -, ea⟩ := dt <;> rw [ea] at m
    · have := (ne f₁ f₂ m).1; exact ⟨keep _ this.1, this.2⟩
    by_cases c : (y, salt') = (x, salt)
    · cases c
      have f := d₂.2 ⟨by have := d.2.1; rwa [r'.seat, r'.task] at this, by have := d.2.2; rwa [r'.task] at this⟩
      exact ⟨(now f).trans (by rw [first wt d.1]; rfl), f⟩
    · rw [update_of_ne c] at m; have := (ne f₁ f₂ m).1.1; rw [first wt d.1] at this; cases this
  · simp only [c₅, owned, if_neg (List.length_eq_zero_iff.not.2 (pos wt))]; exact r'.named wt i (u.2 ▸ m)
  · simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
    refine ⟨rfl, d₂, grp _, fun _ => ⟨by rw [c₄]; exact (moved_sid (pos wt)).trans (d₄ wt).1, tab ▸ (d₄ wt).2.1, fun f z => ?_, fun y m => ?_⟩, fun y m f => ?_⟩
    · rw [now f] at z; cases z
    · have := List.length_pos_iff.2 (pos wt); rw [c₄]; simp only [owned, moved, List.length_cons]; omega
    · cases (now f).symm.trans m; rw [c₅]; exact key f
  · obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 (op' wt m)
    exact Option.isSome_iff_exists.2 ⟨y, keep _ z⟩
  · obtain ⟨-, f₁, f₂, rfl⟩ := c₇ c d z
    have f := d₂.2 ⟨f₁, f₂⟩
    exact ⟨⟨_, List.lookup_cons_self, now f⟩, (key f).imp_right fun ⟨v', x₁, x₂⟩ => ⟨v', x₁, by simp [owned, x₂, nth]⟩⟩
theorem tc_key {s₀ : St G} {j} {p : Base G} {r q v} {x : Sown G} (z₀ : s = s₀.late (.reply p.no r q)) (h : Inv k s) (e₀ : k.base.lookup (x.rid, j) = some p)
    (xi : x.i = j) (nr : ¬ p.rounds) : Tc (move (.reply p.no r q) (some (x, v, true))) s₀ fun _ s' => Moved s₀ p.no (x, v, true) s' ∧ ∀ load,
      Inv { k with base := ((x.rid, j), { p with load := load }) :: k.base } s' := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r'⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, d₃, d₄, d₅⟩ := r'.base p e₀
  have fr : ¬ k.dealt.lookup (x.rid, j) = none := fun z => by rw [(r'.fresh z).2] at e₀; cases e₀
  have ne {y salt} (u : y.i = j) (v : y.rid = x.rid) (m : (s.γ.eat (y, salt)).isSome) : False := by
    obtain ⟨⟨q, m, z⟩, -⟩ := h.eat y salt m; rw [u, v] at m; cases e₀.symm.trans m; exact nr z.2
  have pos (w : a.wait.isSome) : a.transcript.past ≠ [] := fun z => by have := (d₄ w).1; simp [Transcript.sid, z] at this
  have ov (m : (k.failed.lookup (x.rid, j)).isSome) : a.wait = none := by
    obtain ⟨-, ⟨q, m, z⟩, -⟩ := h.failed _ _ m; cases e₀.symm.trans m; exact z a ma
  have op' (w : a.wait.isSome) (m : (j, x.rid) ∈ s.γ.opened) : p.drawn.isSome := by
    obtain f | ⟨q, m, z⟩ := h.opened _ _ m
    · exact (r'.stands w f).elim
    cases e₀.symm.trans m
    exact z.resolve_right fun z => by rw [z a ma] at w; cases w
  refine (tc_moved z₀ fun b mb w => ?_).mono fun y s' _ ⟨u, gr, q⟩ => ⟨gr, fun load => ?_⟩
  · cases ma.symm.trans mb
    refine ⟨fun I m z => ?_, fun _ => nofun, r'.ready h xi w⟩
    rw [moved_sid (pos w), (d₄ w).1] at m; cases m; rw [← b₄]; exact ⟨z, b₃⟩
  have dead {a'} (rs : s'.z.w.runs = s.z.w.runs.set p.no a') (tb : s'.z.w.tables = s.z.w.tables) (g : Same s.γ s'.γ) (w : a'.wait = none) (q : a'.party = a.party)
      (d : a'.transcript = a.transcript) := h.step (s' := s') (p' := { p with load := load }) (dealt := k.dealt)
    e e' u rs g.opened (.inl ⟨tb, g.tab⟩) (fun _ m => .inl (g.flow ▸ m)) rfl (fun _ _ _ => by rw [g.eat]) (fun _ _ u v m => (ne u v (g.eat ▸ m)).elim) (fun _ _ => rfl)
    ⟨q ▸ r'.seat, d ▸ r'.task, by simp [w], by simp [w], fun z => (fr z).elim, fun p m => by
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m; exact ⟨rfl, d₂, d₃, by simp [w], fun _ _ f => (nr f).elim⟩,
      by simp [w], by simp [w], by simp [w]⟩ (fun _ => .inr w) fun _ => ⟨w, g.eat⟩
  obtain ⟨⟨-, ⟨w, z⟩ | ⟨b, mb, w⟩⟩, g⟩ | ⟨b, κ, l, w, v, mb, hw, tb, dt, op, se⟩ := q
  · have : a.wait = none := (z a ma).elim id fun z => Option.eq_none_iff_forall_ne_some.2 fun κ m => (r'.shows κ m).2 z
    exact dead (a' := a) (by rw [w]; exact (set_same ma).symm) (by rw [w]) g this rfl rfl
  · cases ma.symm.trans mb; exact dead (a' := { a with wait := none }) (by rw [w]) (by rw [w]) g rfl rfl rfl
  cases ma.symm.trans mb
  have wt : a.wait.isSome := by simp [hw]
  obtain ⟨c₁, a', c₂, c₃, c₄, c₅, c₆, -, c₈, -⟩ := settled_wait se rfl ((r'.shows κ hw).1 ..)
  obtain ⟨rfl, -, tab, fl⟩ | ⟨z, -⟩ := tb _ ((moved_sid (pos wt)).trans (d₄ wt).1)
  swap; · have := (d₄ wt).2.1; rw [← b₄, z] at this; cases this
  have ea : s'.γ.eat = s.γ.eat := dt.elim (·.2) fun ⟨_, _, m, _⟩ => by cases m
  refine h.step (a' := a') e e' u c₂ op (.inl ⟨c₁, tab⟩) (fun _ m => .inl (fl ▸ m)) rfl (fun _ _ _ => by rw [ea]) (fun _ _ u v m => (ne u v (ea ▸ m)).elim) (fun _ _ => rfl)
    ⟨c₃.trans r'.seat, by rw [c₄]; exact r'.task, fun _ i m => ?_, c₆, fun z => (fr z).elim, fun q m => ?_,
      by rw [c₄]; exact c₈ _ (r'.speaks κ hw ..), fun _ => u.2 ▸ r'.stands wt,
      settled_clean se rfl (r'.clean κ hw _ _) a' (by rw [c₂]; exact List.getElem?_set_self (b₅ _ _ e'))⟩
    (fun m => .inl (op' wt m)) fun m => by rw [ov m] at wt; cases wt
  · simp only [c₅, owned, if_neg (List.length_eq_zero_iff.not.2 (pos wt))]; exact r'.named wt i (u.2 ▸ m)
  · simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
    refine ⟨rfl, d₂, d₃, fun _ => ⟨by rw [c₄]; exact (moved_sid (pos wt)).trans (d₄ wt).1, tab ▸ (d₄ wt).2.1, fun z => (nr z).elim, fun y m => ?_⟩, fun _ _ f => (nr f).elim⟩
    have := List.length_pos_iff.2 (pos wt); rw [c₄]; simp only [owned, moved, List.length_cons]; omega
theorem Inv.rebase (h : Inv k s) {rid j p p' a'} (e₀ : k.base.lookup (rid, j) = some p) (e₁ : p'.no = p.no) (e₂ : p'.rounds = p.rounds) (e₃ : p'.drawn = p.drawn)
    (u : Kept s s') (g : s'.γ = s.γ) (tb : s'.z.w.tables = s.z.w.tables) (rs : s'.z.w.runs = s.z.w.runs.set p.no a')
    (ha : ∀ a ∈ s.z.w.runs[p.no]?, a' = a ∨ a' = { a with wait := none }) : Inv { k with base := ((rid, j), p') :: k.base } s' := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨-, -, -, -, -, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, d₃, d₄, d₅⟩ := r.base p e₀
  have ov (v : Over s p.no) : a'.wait = none := (ha a ma).elim (fun c => c ▸ v a ma) fun c => c ▸ rfl
  refine h.step (dealt := k.dealt) e e' u rs (by rw [g]) (.inl ⟨tb, by rw [g]⟩) (fun _ m => .inl (g ▸ m)) e₁ (fun _ _ _ => by rw [g]) (fun x salt f₁ f₂ m => ?_) (fun _ _ => rfl) ?_
    (fun m => ?_) fun m => ⟨?_, by rw [g]⟩
  · obtain ⟨⟨q, m, z⟩, tb⟩ := h.eat x salt (g ▸ m); rw [f₁, f₂] at m; cases e₀.symm.trans m; exact ⟨e₃ ▸ e₂ ▸ z, f₂ ▸ tb⟩
  · have fr (z : k.dealt.lookup (rid, j) = none) : False := by rw [(r.fresh z).2] at e₀; cases e₀
    obtain rfl | rfl := ha a ma
    · refine ⟨r.seat, r.task, u.2 ▸ r.named, r.shows, fun z => (fr z).elim, fun q m => ?_, r.speaks, u.2 ▸ r.stands, r.clean⟩
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
      rw [e₂, e₃, u.1, g]; exact ⟨e₁, d₂, d₃, d₄, d₅⟩
    · refine ⟨r.seat, r.task, nofun, nofun, fun z => (fr z).elim, fun q m => ?_, nofun, nofun, nofun⟩
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
      rw [e₂, e₃, u.1, g]; exact ⟨e₁, d₂, d₃, nofun, d₅⟩
  · obtain f | ⟨q, m, z⟩ := h.opened _ _ m
    · exact .inr (ov fun b mb => by cases ma.symm.trans mb; exact Option.not_isSome_iff_eq_none.1 fun w => r.stands w f)
    cases e₀.symm.trans m; exact z.imp (e₃ ▸ id) ov
  · obtain ⟨-, ⟨q, m, z⟩, -⟩ := h.failed _ _ m; cases e₀.symm.trans m; exact ov z
/-- What a disclosure of party j shows. -/
def Shown'' (s : St G) (rid : Dig) (j : Party G) (p : Base G) (keys : Party G → PairStreams × PairStreams) (d : ℕ → Pair) : Prop :=
  (∀ i ∉ s.z.falls, rid ∉ s.γ.flow ∧ ∃ τ, s.γ.tab rid = some τ ∧ keys i = (τ j i, τ i j)) ∧
    ∀ x ∈ p.drawn, p.rounds → ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ d = nth v
theorem tc_abort (h : Inv k s) {rid j p} (e₀ : k.base.lookup (rid, j) = some p) : Tc (move (.abort p.no)) s fun y s' =>
    (s'.γ = s.γ ∧ s'.u = s.u ∧ (s.Lk → s'.Lk) ∧ Inv k s') ∧ Over s' p.no ∧ ∀ keys d, y = .disclosed keys d → Shown'' s' rid j p keys d := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨-, -, -, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, -, d₄, d₅⟩ := r.base p e₀
  refine (tc_move (x := .abort p.no) (fun _ _ _ e => by cases e) (ends_stop p.no s.z)).mono fun y s' dd ⟨⟨q, zs⟩, u, g⟩ => ?_
  obtain ⟨n, -⟩ | ⟨b, mb, w, q⟩ := q
  · cases n.symm.trans ma
  cases ma.symm.trans mb
  dsimp only at w q zs
  refine ⟨⟨g, u.1, fun l => ?_, (h.rebase e₀ rfl rfl rfl u g (by rw [w]) (by rw [w]) fun b mb => by cases ma.symm.trans mb; exact .inr rfl).again e₀⟩, fun b mb => ?_, fun keys d z => ?_⟩
  · rw [St.Lk, g, dd]
    exact ⟨by rw [w]; exact l.early.trans (seats_set (a' := { a with wait := none }) ma rfl).symm, zs ▸ l.later, by rw [w]; exact l.zero, l.used, zs ▸ l.wide, l.stored⟩
  · rw [w, Option.mem_def, List.getElem?_set_self (b₅ _ _ e')] at mb; cases mb; rfl
  obtain ⟨wt, at', rfl, rfl⟩ := q keys d z
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (d₄ wt).2.1
  rw [Shown'', g, u.1, u.2]
  refine ⟨fun i m => ⟨fun f => ?_, τ, hτ, ?_⟩, d₅⟩
  · obtain ⟨_, _, x, y⟩ := h.flow rid f; cases e.symm.trans x; exact at' (r.task ▸ y)
  simp only [World.own, (d₄ wt).1, Option.bind_some, b₄, hτ, r.named wt i m, if_neg (mem_now.not.2 m), r.seat, Option.getD_some, Option.getD_none]
theorem Inv.fail (h : Inv k s) {rid j p keys} (e₀ : k.base.lookup (rid, j) = some p) (ov : Over s p.no)
    (st : ∀ i ∉ s.z.falls, (s.u.streams.lookup (rid, j, i)).isSome ∧ (s.u.streams.lookup (rid, i, j)).isSome)
    (dt : ∀ x ∈ p.drawn, p.rounds → ∀ c, (s.u.dithers.lookup (x.1, x.2, c)).isSome) : Inv { k with failed := ((rid, j), keys) :: k.failed } s := by
  refine ⟨h.below, h.noroot, fun rid t root j c x x' => ?_, h.once, h.based, h.eat, h.opened, fun rid' j' m => ?_, h.flow, h.tabbed, h.sub, h.vault, h.now⟩
  · obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
    exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with }⟩
  obtain ⟨y, m⟩ := Option.isSome_iff_exists.1 m
  obtain ⟨e, -⟩ | ⟨-, m⟩ := lookup_new m
  swap; · exact h.failed _ _ (by simp [m])
  cases e
  refine ⟨st, ⟨p, e₀, ov⟩, fun c x salt m f₁ f₂ => ?_⟩
  obtain ⟨⟨q, m, z⟩, -⟩ := h.eat x salt m
  rw [f₁, f₂] at m; cases e₀.symm.trans m
  exact dt _ z.1 z.2 c
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
