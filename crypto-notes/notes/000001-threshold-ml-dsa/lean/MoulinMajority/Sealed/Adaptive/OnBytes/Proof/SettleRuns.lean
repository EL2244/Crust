import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SettleInv
/-! # The moves of the books keep what they know -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {k : Kern G} {s s' : St G}

theorem Wider₀.trans {s'' : St G} (h : Wider₀ s s') (h' : Wider₀ s' s'') : Wider₀ s s'' :=
  ⟨h'.tables.trans h.tables, h.len.trans h'.len, fun c u => (h'.runs c (u.trans_le h.len)).trans (h.runs c u), h'.tab.trans h.tab, h'.eat.trans h.eat,
    fun x f => h.free x (h'.free x f), fun x f => h'.streams x (h.streams x f), fun x f => h'.dithers x (h.dithers x f),
    h'.falls.trans h.falls, h'.down.trans h.down, fun x f => h'.list x (h.list x f)⟩
theorem tr_online (x : OnlineMove G) (o) : Tr (move (.online x) o) s fun _ => Still' s := tr_move (x := .online x) (fun _ _ _ e => by cases e) (ends_online x s.z)
theorem tr_late : Tr lateRuns s fun _ => Still' s := .map _ (tr_online _ _)
def New (t : Task G) (j : Party G) (a : PrepRun G) : Prop := a.party = j ∧ a.transcript = ⟨t, []⟩ ∧ (∀ k, a.own.1.named k = none) ∧ a.log ≠ [] ∧
  ∀ κ ∈ a.wait, ∀ r l, Shows t j (κ r l) ∧ Speaks 2 (κ r l)
def starting (t : Task G) (j : Party G) : Calls G (Party G × (ℕ ⊕ ℕ)) := do
  let c ← move .look; let _ ← move (.start j t); let c' ← move .look
  pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0)
def Begun (t : Task G) (L : List (Party G)) (s : St G) (l : List (Party G × (ℕ ⊕ ℕ))) (s' : St G) : Prop :=
  Wider₀ s s' ∧ s'.γ = s.γ ∧ (∀ j c, (j, .inl c) ∈ l → j ∈ L ∧ s.z.w.runs.length ≤ c ∧ t.Ok ∧ ∃ a ∈ s'.z.w.runs[c]?, New t j a) ∧
    (∀ j j' c, (j, .inl c) ∈ l → (j', .inl c) ∈ l → j = j') ∧ l.map (·.1) = L ∧
    ∀ j, runsOf j s'.z.w = runsOf j s.z.w ++ l.filterMap fun y => if y.1 = j then y.2.getLeft? else none
theorem tr_starting (t j) : Tr (starting t j) s fun y s' => Begun t [j] s [y] s' ∧ ∀ c, y.2 = .inl c → c < s'.z.w.runs.length := by
  refine (tr_move (x := .look) (fun _ _ _ e => by cases e) (ends_look s.z)).bind fun c s₁ ⟨⟨e₁, w₁⟩, u₁, g₁⟩ => (tr_move (x := .start j t) (fun _ _ _ e => by cases e) (ends_start j t s₁.z)).bind fun _ s₂ ⟨w₂, u₂, g₂⟩ =>
    (tr_move (x := .look) (fun _ _ _ e => by cases e) (ends_look s₂.z)).bind fun c' s₃ ⟨⟨e₃, w₃⟩, u₃, g₃⟩ => .ret ?_
  dsimp only at e₁ e₃ w₁ w₂ w₃
  have g : s₃.γ = s.γ := g₃.trans (g₂.trans g₁)
  obtain ⟨u, fl⟩ : Kept s s₃ := u₁.trans (u₂.trans u₃)
  rw [Started, w₁] at w₂
  obtain w | ⟨ok, -, tb, a, rs, n⟩ := w₂
  · rw [if_neg (by rw [e₁, e₃, w]; exact lt_irrefl _)]
    exact ⟨⟨(Still'.wider ⟨w₃.trans w, ⟨u, fl⟩, g⟩).toWider₀, g, fun _ _ m => by simp at m, fun _ _ _ m => by simp at m, rfl, fun i => by simp [w₃, w]⟩, nofun⟩
  have ln : s₂.z.w.runs.length = s.z.w.runs.length + 1 := by rw [rs]; simp
  rw [if_pos (by rw [e₁, e₃, ln]; omega), e₁]
  refine ⟨⟨⟨by rw [w₃, tb], by rw [w₃, ln]; omega, fun c h => by rw [w₃, rs, List.getElem?_append_left h], by rw [g], by rw [g], by rw [u]; exact fun _ => id,
    by rw [u]; exact fun _ => id, by rw [u]; exact fun _ => id, fl, by rw [u], by rw [u]; exact fun _ => id⟩, g, fun j' c m => ?_,
    fun _ _ _ m m' => by simp at m m'; rw [m.1, m'.1], rfl, fun i => ?_⟩, fun c e => ?_⟩
  · cases List.mem_singleton.1 m
    exact ⟨.head _, le_rfl, ok, a, by rw [w₃, rs]; simp, n⟩
  · simp only [runsOf, w₃, rs, List.map_append, List.zipIdx_append, List.filter_append, List.map_cons, List.map_nil, n.1]
    by_cases q : j = i <;> simp [q]
  · cases e; rw [w₃, ln]; omega
theorem tr_starts (t) (L : List (Party G)) : Tr (L.mapM (starting t)) s (Begun t L s) := by
  induction L generalizing s with
  | nil => exact .ret ⟨Wider.refl.toWider₀, rfl, nofun, nofun, rfl, fun _ => by simp⟩
  | cons j L ih =>
    rw [List.mapM_cons]
    refine (tr_starting t j).bind fun y s₁ ⟨⟨w₁, g₁, a₁, _, m₁, o₁⟩, lt⟩ => ih.bind fun l s₂ ⟨w₂, g₂, a₂, b₂, m₂, o₂⟩ => .ret ⟨w₁.trans w₂, g₂.trans g₁, fun j' c m => ?_, fun i i' c m m' => ?_,
      by rw [List.map_cons, m₂]; exact congrArg (· :: L) (by simpa using m₁), fun i => by rw [o₂, o₁, List.append_assoc, ← List.filterMap_append]; rfl⟩
    · rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨x₁, x₂, x₃, a, x₄, x₅⟩ := a₁ j' c (.head _)
        exact ⟨by simp [List.mem_singleton.1 x₁], x₂, x₃, a, (w₂.runs c (lt c rfl)).trans x₄, x₅⟩
      · obtain ⟨x₁, x₂, x₃⟩ := a₂ j' c m
        exact ⟨.tail _ x₁, w₁.len.trans x₂, x₃⟩
    · rcases List.mem_cons.1 m with e | n <;> rcases List.mem_cons.1 m' with e' | n'
      · exact congrArg Prod.fst (e.trans e'.symm)
      · exact absurd (lt c (by rw [← e])) (not_lt.2 (a₂ _ _ n').2.1)
      · exact absurd (lt c (by rw [← e'])) (not_lt.2 (a₂ _ _ n).2.1)
      · exact b₂ _ _ _ n n'
theorem picked {l : List (Party G × (ℕ ⊕ ℕ))} (nd : (l.map (·.1)).Nodup) (j : Party G) :
    (l.filterMap fun y => if y.1 = j then y.2.getLeft? else none) = ((l.lookup j).getD (.inr 0)).getLeft?.toList := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨i, x⟩ := y
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases q : i = j
    · subst q
      have : (l.filterMap fun y => if y.1 = i then y.2.getLeft? else none) = [] :=
        List.filterMap_eq_nil_iff.2 fun y m => if_neg fun e => nd.1 (List.mem_map.2 ⟨y, m, e⟩)
      rw [List.filterMap_cons, this, List.lookup_cons_self]; cases x <;> simp
    · rw [List.filterMap_cons, List.lookup_cons, beq_false_of_ne (Ne.symm q), ← ih nd.2]; simp [q]
variable [Bad]
theorem Inv.rooted (h : Inv k s) {rid t l} (n : k.roots.lookup rid = none) (li : (s.u.listed.lookup rid).isSome) (b : Begun t (honest t.parties) s l s') :
    Inv { k with roots := (rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots } s' := by
  obtain ⟨w, g, a, inj, ml, ord⟩ := b
  have h' := h.toPre.wider w fun _ _ m => .inl (g ▸ m)
  have off {y} (u : y ≠ rid) : ((rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots).lookup y = k.roots.lookup y := by
    rw [List.lookup_cons, beq_false_of_ne u]
  have mem {j c} (e : (l.lookup j).getD (.inr 0) = .inl c) : (j, .inl c) ∈ l := by
    rcases x : l.lookup j with _ | y <;> rw [x] at e
    · cases e
    · exact (show y = _ from e) ▸ mem_of_lookup x
  have nb (j) : k.base.lookup (rid, j) = none := Option.eq_none_iff_forall_ne_some.2 fun p m => by
    obtain ⟨_, _, e, -⟩ := h.based _ _ p m; rw [n] at e; cases e
  have lt {j c} (m : (j, Sum.inl c) ∈ l) : c < s'.z.w.runs.length := let ⟨_, _, _, _, e, _⟩ := a j c m; (List.getElem?_eq_some_iff.1 e).1
  refine ⟨⟨h'.below, fun y e => ?_, fun y t' root j c e e' => ?_, fun y t' root j y' t'' root' j' c e e' x x' => ?_, fun y j p m => ?_, h'.eat, h'.opened, h'.failed,
    fun r m => ?_, h'.sub, h'.vault, h'.now⟩, fun j => ?_⟩
  rotate_right 2
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨List.lookup_cons_self, w.list _ li⟩
    · exact ⟨(off fun c => by have := (h.uniq r m).1; rw [c, n] at this; cases this).trans (h.uniq r m).1, (h'.uniq r m).2⟩
  · rw [ord, picked (ml ▸ sort_nodup ..), List.filterMap_cons]
    obtain ⟨pre, e⟩ := h.order j
    refine ⟨pre, ?_⟩
    rw [← e]
    cases ((l.lookup j).getD (.inr 0)).getLeft? <;> simp
  · exact h'.noroot y ((off fun c => by subst c; simp at e).symm.trans e)
  · rcases lookup_new e with ⟨rfl, x⟩ | ⟨-, e⟩
    · cases x
      obtain ⟨x₁, x₂, x₃, b, x₄, x₅, x₆, x₇, x₈, x₉⟩ := a j c (mem e')
      have hj : j ∈ t.parties \ G.corrupt := by simpa only [honest, mem_sort] using x₁
      refine ⟨x₃, (mem_sdiff.1 hj).1, mem_union_left _ (mem_sdiff.1 hj).1, ?_, fun j c e => lt (mem e), b, x₄, x₅, by rw [x₆], fun _ i _ => x₇ i,
        fun κ m => ⟨fun r l => (x₉ κ m r l).1, x₈⟩, fun _ => ⟨by rw [x₆], nb j⟩, fun p m => (by rw [nb] at m; cases m),
        fun κ m r l => by rw [x₆]; exact (x₉ κ m r l).2, fun _ f => (mem_sdiff.1 hj).2 ((h'.now _).2 f)⟩
      rw [h'.noroot _ n, w.tables]
      refine Option.eq_none_iff_forall_ne_some.2 fun τ m => absurd ((h.below _ (mem_of_lookup m)).1 j c ?_) (not_lt.2 x₂)
      simp only [sidOf, if_pos (mem_union_left _ (mem_sdiff.1 hj).1), e']
    · obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h'.root _ _ _ _ _ e e'
      exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with }⟩
  · rcases lookup_new e with ⟨q, z⟩ | ⟨-, f⟩ <;> rcases lookup_new e' with ⟨q', z'⟩ | ⟨-, f'⟩
    · cases z; cases z'; rw [q, q', inj _ _ _ (mem x) (mem x')]
    · cases z; exact absurd ((h.root _ _ _ _ _ f' x').2.2.2.2.1 _ _ x') (not_lt.2 (a _ _ (mem x)).2.1)
    · cases z'; exact absurd ((h.root _ _ _ _ _ f x).2.2.2.2.1 _ _ x) (not_lt.2 (a _ _ (mem x')).2.1)
    · exact h.once _ _ _ _ _ _ _ _ _ f f' x x'
  · obtain ⟨t', root, e, e'⟩ := h.based _ _ p m
    exact ⟨t', root, (off fun c => by rw [c, n] at e; cases e).trans e, e'⟩
theorem set_same {A : Type} {l : List A} {c a} (h : l[c]? = some a) : l.set c a = l := by
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact List.set_getElem_self u
theorem moved_sid {a : PrepRun G} {r} (h : a.transcript.past ≠ []) : (moved a r).transcript.sid = a.transcript.sid := by
  simp only [moved, Transcript.sid, List.getLast?_cons_of_ne_nil h]; rfl
theorem settled_wait {w : World G} {c a κ y w' t j} (h : Settled w c a κ y w') (n : a.wait = none) (sh : Shows t j κ) : w'.tables = w.tables ∧ ∃ a', w'.runs = w.runs.set c a' ∧
    a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ (∀ κ ∈ a'.wait, (∀ r l, Shows t j (κ r l)) ∧ a'.log ≠ []) ∧
    (∀ (c : Fin 64) d, (bodyOf y).seeds c = some d → a'.wait.isSome ∧ j ∈ t.rounders ∧ t.attempts ≠ 0 ∧ d = a.own.2 c) ∧
    (∀ m, Speaks (2 - m) κ → ∀ κ' ∈ a'.wait, ∀ r l, Speaks (2 - (m + 1)) (κ' r l)) ∧ (a'.wait.isSome ∨ Speaks 1 κ → ∃ b, y = .sent b) := by
  obtain ⟨h₁, a', h₂, h₃, h₄, h₅, ⟨h₆, -, h₇, h₉⟩ | ⟨f, κ', o, rfl, h₆, h₇, rfl, h₈⟩⟩ := h
  · refine ⟨h₁, a', h₂, h₃, h₄, h₅, fun κ m => (by rw [h₆, n] at m; cases m), fun c d e => ?_, fun _ _ κ m => (by rw [h₆, n] at m; cases m),
      fun u => u.elim (fun u => by rw [h₆, n] at u; cases u) fun ⟨_, _, e, _⟩ => (h₉ _ _ e).elim⟩
    cases y with
    | sent b => rw [bodyOf, h₇ b rfl] at e; cases e
    | _ => cases e
  · exact ⟨h₁, a', h₂, h₃, h₄, h₅, fun κ m => by cases h₆.symm.trans m; exact ⟨sh.2, h₇⟩, fun c d e => ⟨by simp [h₆], h₈ ▸ sh.1 o c d e⟩, fun m sp κ e r l => by
      cases h₆.symm.trans e
      rcases m with _ | _ | m
      · obtain ⟨_, _, e, sp⟩ := sp; cases e; exact sp r l
      · trivial
      · rw [show 2 - (m + 1 + 1 + 1) = 0 by omega]; trivial, fun _ => ⟨_, rfl⟩⟩
theorem tr_deal (h : Inv k s) {rid t root i no named} {x : Sown G} (e : k.roots.lookup rid = some (t, root)) (e' : root i = .inl no)
    (n : k.dealt.lookup (rid, i) = none) (nm : ∀ j ∉ G.corrupt, named j = none) (ro : Bool) (hro : ro ↔ i ∈ t.rounders ∧ t.attempts ≠ 0) (xr : x.rid = rid) :
    Tr (move (.reply no { nonces := root, sid := rid } ⟨named, 0, ∅⟩) (some (x, 0))) s fun y s' =>
      Inv { k with base := ((rid, i), ⟨no, ro, none, false, none⟩) :: k.base, dealt := ((rid, i), bodyOf y) :: k.dealt } s' := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨p₀, nb⟩ := r.fresh n
  have sid : (moved a { nonces := root, sid := rid }).transcript.sid = some (sidOf rid t root) := by simp [moved, Transcript.sid, p₀, r.task, sidOf]
  have nd : ¬ Draws a := fun d => by rw [Draws, p₀] at d; cases d.1
  have de {y} (z : Dig × Party G) (u : z ≠ (rid, i)) : (((rid, i), y) :: k.dealt).lookup z = k.dealt.lookup z := by rw [List.lookup_cons, beq_false_of_ne u]
  have ne {x salt} (u : x.i = i) (v : x.rid = rid) : ¬ (s.γ.eat (x, salt)).isSome := fun m => by
    obtain ⟨p, m, -⟩ := h.eat x salt m; rw [u, v, nb] at m; cases m
  have no' (w : a.wait.isSome) : (i, rid) ∉ s.γ.opened := fun m => by
    obtain f | ⟨p, m, -⟩ := h.opened _ _ m
    exacts [r.stands w f, by rw [nb] at m; cases m]
  have nf : ¬ (k.failed.lookup (rid, i)).isSome := fun m => by obtain ⟨-, ⟨p, m, -⟩, -⟩ := h.failed _ _ m; rw [nb] at m; cases m
  refine (tr_reply fun b mb _ y my => ?_).mono fun y s' ⟨u, q⟩ => ?_
  · cases ma.symm.trans mb; cases my
    exact ⟨fun I m z => by cases sid.symm.trans m; rw [xr, ← b₄]; exact ⟨z, (h.uniq _ (mem_of_lookup e)).2⟩, fun d => (nd d).elim⟩
  have dead {a'} (rs : s'.z.w.runs = s.z.w.runs.set no a') (tb : s'.z.w.tables = s.z.w.tables) (g : s'.γ = s.γ) (w : a'.wait = none) (p : a'.party = a.party)
      (d : a'.transcript = a.transcript) (o : a'.own = a.own) := h.step (s' := s') (p' := ⟨no, ro, none, false, none⟩) (dealt := ((rid, i), bodyOf y) :: k.dealt)
    e e' u rs (by rw [g]) (.inl ⟨tb, by rw [g]⟩) rfl (fun _ _ _ => by rw [g]) (fun _ _ u v m => (ne u v (g ▸ m)).elim) de
    ⟨p ▸ r.seat, d ▸ r.task, by simp [w], by simp [w], by simp, fun p m => by
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m; exact ⟨rfl, hro, nofun, by simp [w], nofun⟩, by simp [w], by simp [w]⟩
    (fun _ => .inr w) fun m => (nf m).elim
  obtain ⟨⟨-, ⟨w, z⟩ | ⟨b, mb, w⟩⟩, g⟩ | ⟨b, κ, l, w, v, mb, hw, -, tb, dt, op, se⟩ := q
  · have : a.wait = none := (z a ma).elim id fun z => Option.eq_none_iff_forall_ne_some.2 fun κ m => (r.shows κ m).2 z
    exact dead (a' := a) (by rw [w]; exact (set_same ma).symm) (by rw [w]) g this rfl rfl rfl
  · cases ma.symm.trans mb; exact dead (a' := { a with wait := none }) (by rw [w]) (by rw [w]) g rfl rfl rfl rfl
  cases ma.symm.trans mb
  obtain ⟨c₁, a', c₂, c₃, c₄, c₅, c₆, -, c₈, -⟩ := settled_wait se rfl ((r.shows κ hw).1 ..)
  have wt : a.wait.isSome := by simp [hw]
  have eat : s'.γ.eat = s.γ.eat := dt.elim (·.2) fun d => (nd d.1).elim
  have tb := tb _ sid
  refine h.step (a' := a') e e' u (by rw [c₂]; obtain ⟨rfl, -⟩ | ⟨-, _, rfl, -⟩ := tb <;> rfl) op ?_ rfl (fun _ _ _ => by rw [eat])
    (fun _ _ u v m => (ne u v (eat ▸ m)).elim) de ⟨c₃.trans r.seat, by rw [c₄]; exact r.task, fun _ j m => ?_, c₆, by simp, fun p m => ?_,
      by rw [c₄]; exact c₈ _ (r.speaks κ hw ..), fun _ => u.2 ▸ r.stands wt⟩ (fun m => (no' wt m).elim) fun m => (nf m).elim
  · rw [c₁]; exact tb.imp (fun ⟨x, _, y⟩ => ⟨by rw [x], y⟩) fun ⟨_, τ, x, y⟩ => ⟨τ, by rw [x], by rw [y, ← xr]; rfl⟩
  · have z : (s.z.names no ⟨named, 0, ∅⟩).named j = none := by
      have := nm j fun c => m (u.2 ▸ (h.now j).1 c)
      unfold Stand.names; split_ifs
      exacts [by simp [this], this]
    simp only [c₅, owned, p₀, List.length_nil, if_true, z, ite_self]
  simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
  refine ⟨rfl, hro, nofun, fun _ => ⟨by rw [c₄]; exact sid, ?_, fun _ => by rw [c₄]; simp [owned, moved, p₀], nofun⟩, nofun⟩
  obtain ⟨rfl, x, y⟩ | ⟨-, τ, -, y⟩ := tb
  · rw [y, ← b₄]; exact x
  · rw [y]; simp [xr]
/-- What the books may do with the dithers that a message of party j shows. -/
def Can (k : Kern G) (s : St G) (j : Party G) (rid : Dig) (y : Message G) : Option (Option (Sown G × Dig)) → Prop
  | some (some o) => ∀ (c : Fin 64) d, y.seeds c = some d → (∃ p ∈ k.base.lookup (rid, j), p.drawn = some o) ∧ (¬ s.u.Free o.1 ∨ ∃ v, s.γ.eat o = some v ∧ v c = d)
  | some none => (k.failed.lookup (rid, j)).isSome
  | none => True
theorem tr_feed (h : Inv k s) {j p r handed salt} {x : Sown G} (e₀ : k.base.lookup (x.rid, j) = some p) (xi : x.i = j) (nf : k.failed.lookup (x.rid, j) = none)
    (reg : (s.u.sown.lookup x).isSome ∨ ¬ s.u.Free x ∨ x.i ∈ s.u.fallen) :
    Tr (move (.reply p.no r ⟨fun _ => none, handed, ∅⟩) (some (x, salt))) s fun y s' => ∀ load (c : Bool), (c ↔ ∃ b, y = .sent b) →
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
  have ne {y salt} (u : y.i = j) (v : y.rid = x.rid) (m : (s.γ.eat (y, salt)).isSome) : p.drawn = some (y, salt) ∧ p.rounds := by
    obtain ⟨q, m, z⟩ := h.eat y salt m; rw [u, v] at m; cases e₀.symm.trans m; exact z
  have pos (w : a.wait.isSome) : a.transcript.past ≠ [] := fun z => by have := (d₄ w).1; simp [Transcript.sid, z] at this
  refine (tr_reply fun b mb w y my => ?_).mono fun y s' ⟨u, q⟩ load c hc => ?_
  · cases ma.symm.trans mb; cases my
    refine ⟨fun I m z => ?_, fun d => ⟨Option.not_isSome_iff_eq_none.1 fun m => ?_, fun m => ?_, ?_⟩⟩
    · rw [moved_sid (pos w), (d₄ w).1] at m; cases m; rw [← b₄]; exact ⟨z, (h.uniq _ (mem_of_lookup e)).2⟩
    · have := (ne xi rfl m).1; rw [first w d.1] at this; cases this
    · obtain f | ⟨q, m, z⟩ := h.opened _ _ m
      · exact r'.stands w (xi ▸ f)
      rw [xi] at m; cases e₀.symm.trans m
      rw [first w d.1] at z; rw [z.resolve_left nofun a ma] at w; cases w
    · rw [xi, r'.task]; exact (mem_filter.1 (b₁.1 b₂)).2
  obtain ⟨⟨ns, q⟩, g⟩ | ⟨b, κ, l, w, v, mb, hw, -, tb, dt, op, se⟩ := q
  · have no : ¬ c = true := fun u => let ⟨b, e⟩ := hc.1 u; ns b e
    simp only [if_neg no]
    have dead {a'} (rs : s'.z.w.runs = s.z.w.runs.set p.no a') (tb : s'.z.w.tables = s.z.w.tables) (w : a'.wait = none) (q : a'.party = a.party)
        (d : a'.transcript = a.transcript) (o : a'.own = a.own) := h.step (s' := s') (p' := { p with load := load }) (dealt := k.dealt)
      e e' u rs (by rw [g]) (.inl ⟨tb, by rw [g]⟩) rfl (fun _ _ _ => by rw [g]) (fun _ _ u v m => ne u v (g ▸ m)) (fun _ _ => rfl)
      ⟨q ▸ r'.seat, d ▸ r'.task, by simp [w], by simp [w], fun z => (fr z).elim, fun p m => by
        simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
        exact ⟨rfl, d₂, d₃, by simp [w], by rw [u.1, g, o]; exact d₅⟩, by simp [w], by simp [w]⟩ (fun _ => .inr w) fun m => by simp [nf] at m
    refine ⟨?_, fun c d z => by cases y <;> first | cases z | exact (ns _ rfl).elim⟩
    obtain ⟨w, z⟩ | ⟨b, mb, w⟩ := q
    · have : a.wait = none := (z a ma).elim id fun z => Option.eq_none_iff_forall_ne_some.2 fun κ m => (r'.shows κ m).2 z
      exact dead (a' := a) (by rw [w]; exact (set_same ma).symm) (by rw [w]) this rfl rfl rfl
    · cases ma.symm.trans mb; exact dead (a' := { a with wait := none }) (by rw [w]) (by rw [w]) rfl rfl rfl rfl
  cases ma.symm.trans mb
  have wt : a.wait.isSome := by simp [hw]
  obtain ⟨c₁, a', c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := settled_wait se rfl ((r'.shows κ hw).1 ..)
  obtain ⟨rfl, -, tab⟩ | ⟨z, -⟩ := tb _ ((moved_sid (pos wt)).trans (d₄ wt).1)
  swap; · have := (d₄ wt).2.1; rw [← b₄, z] at this; cases this
  have now : (if c then some (p.drawn.getD (x, salt)) else p.drawn) = some (p.drawn.getD (x, salt)) := by
    rcases z : p.drawn with _ | o
    · have sp := r'.speaks κ hw r l
      rw [(d₄ wt).2.2.1 z] at sp
      rw [if_pos (hc.2 (c₉ (.inr sp)))]
    · simp
  have key : p.rounds → ¬ s'.u.Free (p.drawn.getD (x, salt)).1 ∨ ∃ v', s'.γ.eat (p.drawn.getD (x, salt)) = some v' ∧ v = nth v' := fun f => by
    obtain ⟨f₁, f₂⟩ := d₂.1 f
    rw [u.1]
    obtain ⟨⟨nd, rfl⟩ | ⟨d, un⟩, ea⟩ | ⟨d, _, ⟨⟩, v', rfl, ea⟩ := dt
    · rcases z : p.drawn with _ | y
      · exact (nd ⟨(d₄ wt).2.2.1 z, by rw [r'.seat, r'.task]; exact f₁, by rw [r'.task]; exact f₂⟩).elim
      · rw [ea]; exact d₅ y z f
    · rw [first wt d.1]
      exact .inl ((reg.resolve_left (by simp [un _ rfl])).resolve_right fun c => r'.stands wt (xi ▸ h.sub _ c))
    · rw [first wt d.1]; exact .inr ⟨v', by simp [ea], rfl⟩
  simp only [now]
  refine ⟨h.step (a' := a') e e' u c₂ op (.inl ⟨c₁, tab⟩) rfl (fun y salt' n => ?_) (fun y salt' f₁ f₂ m => ?_) (fun _ _ => rfl)
    ⟨c₃.trans r'.seat, by rw [c₄]; exact r'.task, fun _ i m => ?_, c₆, fun z => (fr z).elim, fun q m => ?_,
      by rw [c₄]; exact c₈ _ (r'.speaks κ hw ..), fun _ => u.2 ▸ r'.stands wt⟩ (fun _ => .inl rfl) fun m => by simp [nf] at m,
    fun c d z => ⟨⟨_, List.lookup_cons_self, rfl⟩, ?_⟩⟩
  · obtain ⟨-, ea⟩ | ⟨-, _, ⟨⟩, v', -, ea⟩ := dt <;> rw [ea]
    exact update_of_ne (fun c => n (by cases c; exact ⟨xi, rfl⟩)) ..
  · obtain ⟨-, ea⟩ | ⟨d, _, ⟨⟩, v', -, ea⟩ := dt <;> rw [ea] at m
    · have := ne f₁ f₂ m; exact ⟨by rw [this.1]; rfl, this.2⟩
    by_cases c : (y, salt') = (x, salt)
    · cases c
      exact ⟨by rw [first wt d.1]; rfl, d₂.2 ⟨by have := d.2.1; rwa [r'.seat, r'.task] at this, by have := d.2.2; rwa [r'.task] at this⟩⟩
    · rw [update_of_ne c] at m; have := (ne f₁ f₂ m).1; rw [first wt d.1] at this; cases this
  · simp only [c₅, owned, if_neg (List.length_eq_zero_iff.not.2 (pos wt))]; exact r'.named wt i (u.2 ▸ m)
  · simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
    refine ⟨rfl, d₂, by simpa using grp True, fun _ => ⟨by rw [c₄]; exact (moved_sid (pos wt)).trans (d₄ wt).1, tab ▸ (d₄ wt).2.1, nofun, fun y m => ?_⟩, fun y m f => ?_⟩
    · have := List.length_pos_iff.2 (pos wt); rw [c₄]; simp only [owned, moved, List.length_cons]; omega
    · cases m; rw [c₅]; exact key f
  · obtain ⟨-, f₁, f₂, rfl⟩ := c₇ c d z
    exact (key (d₂.2 ⟨f₁, f₂⟩)).imp_right fun ⟨v', x₁, x₂⟩ => ⟨v', x₁, by simp [owned, x₂, nth]⟩
theorem Inv.rebase (h : Inv k s) {rid j p p' a'} (e₀ : k.base.lookup (rid, j) = some p) (e₁ : p'.no = p.no) (e₂ : p'.rounds = p.rounds) (e₃ : p'.drawn = p.drawn)
    (u : Kept s s') (g : s'.γ = s.γ) (tb : s'.z.w.tables = s.z.w.tables) (rs : s'.z.w.runs = s.z.w.runs.set p.no a')
    (ha : ∀ a ∈ s.z.w.runs[p.no]?, a' = a ∨ a' = { a with wait := none }) : Inv { k with base := ((rid, j), p') :: k.base } s' := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨-, -, -, -, -, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, d₃, d₄, d₅⟩ := r.base p e₀
  have ov (v : Over s p.no) : a'.wait = none := (ha a ma).elim (fun c => c ▸ v a ma) fun c => c ▸ rfl
  refine h.step (dealt := k.dealt) e e' u rs (by rw [g]) (.inl ⟨tb, by rw [g]⟩) e₁ (fun _ _ _ => by rw [g]) (fun x salt f₁ f₂ m => ?_) (fun _ _ => rfl) ?_
    (fun m => ?_) fun m => ⟨?_, by rw [g]⟩
  · obtain ⟨q, m, z⟩ := h.eat x salt (g ▸ m); rw [f₁, f₂] at m; cases e₀.symm.trans m; exact e₃ ▸ e₂ ▸ z
  · have fr (z : k.dealt.lookup (rid, j) = none) : False := by rw [(r.fresh z).2] at e₀; cases e₀
    obtain rfl | rfl := ha a ma
    · refine ⟨r.seat, r.task, u.2 ▸ r.named, r.shows, fun z => (fr z).elim, fun q m => ?_, r.speaks, u.2 ▸ r.stands⟩
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
      rw [e₂, e₃, u.1, g]; exact ⟨e₁, d₂, d₃, d₄, d₅⟩
    · refine ⟨r.seat, r.task, nofun, nofun, fun z => (fr z).elim, fun q m => ?_, nofun, nofun⟩
      simp only [List.lookup_cons_self, Option.mem_def, Option.some.injEq] at m; subst m
      rw [e₂, e₃, u.1, g]; exact ⟨e₁, d₂, d₃, nofun, d₅⟩
  · obtain f | ⟨q, m, z⟩ := h.opened _ _ m
    · exact .inr (ov fun b mb => by cases ma.symm.trans mb; exact Option.not_isSome_iff_eq_none.1 fun w => r.stands w f)
    cases e₀.symm.trans m; exact z.imp (e₃ ▸ id) ov
  · obtain ⟨-, ⟨q, m, z⟩, -⟩ := h.failed _ _ m; cases e₀.symm.trans m; exact ov z
omit [Bad] in
theorem pair_cases {a b i j : Party G} (h : pairOf a b = pairOf i j) : a = i ∧ b = j ∨ a = j ∧ b = i := by
  simp only [pairOf, Prod.mk.injEq] at h
  rcases le_total a b with u | u <;> rcases le_total i j with v | v <;> simp_all
/-- What a disclosure of party j shows. -/
def Shown'' (s : St G) (rid : Dig) (j : Party G) (p : Base G) (keys : Party G → PairStreams × PairStreams) (d : ℕ → Pair) : Prop :=
  (∀ i ∉ s.z.falls, ∃ τ, s.γ.tab rid = some τ ∧ keys i = (τ j i, τ i j)) ∧ ∀ x ∈ p.drawn, p.rounds → ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ d = nth v
theorem tr_abort (h : Inv k s) {rid j p} (e₀ : k.base.lookup (rid, j) = some p) : Tr (move (.abort p.no)) s fun y s' =>
    Inv k s' ∧ Over s' p.no ∧ ∀ keys d, y = .disclosed keys d → Shown'' s' rid j p keys d := by
  obtain ⟨t, root, e, e'⟩ := h.based _ _ _ e₀
  obtain ⟨-, -, -, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨-, d₂, -, d₄, d₅⟩ := r.base p e₀
  refine (tr_move (x := .abort p.no) (fun _ _ _ e => by cases e) (ends_abort p.no s.z)).mono fun y s' ⟨q, u, g⟩ => ?_
  obtain ⟨n, -⟩ | ⟨b, mb, w, q⟩ := q
  · cases n.symm.trans ma
  cases ma.symm.trans mb
  dsimp only at w q
  refine ⟨(h.rebase e₀ rfl rfl rfl u g (by rw [w]) (by rw [w]) fun b mb => by cases ma.symm.trans mb; exact .inr rfl).again e₀, fun b mb => ?_, fun keys d z => ?_⟩
  · rw [w, Option.mem_def, List.getElem?_set_self (b₅ _ _ e')] at mb; cases mb; rfl
  obtain ⟨wt, at', rfl, rfl⟩ := q keys d z
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (d₄ wt).2.1
  rw [Shown'', g, u.1, u.2]
  refine ⟨fun i m => ⟨τ, hτ, ?_⟩, d₅⟩
  simp only [World.own, (d₄ wt).1, Option.bind_some, b₄, hτ, r.named wt i m, if_neg (mem_now.not.2 m), r.seat, Option.getD_some, Option.getD_none]
/-- The values on the shelf grow, and nothing else changes. -/
def Filled (s s' : St G) : Prop := ∃ l l', s' = { s with u := { s.u with streams := l ++ s.u.streams, dithers := l' ++ s.u.dithers } }
theorem lookup_after {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a} (l' : List (A × B)) (h : (l.lookup a).isSome) : ((l' ++ l).lookup a).isSome := by
  induction l' with
  | nil => exact h
  | cons y l' ih => exact lookup_more y ih
theorem Filled.wider (h : Filled s s') : Wider s s' := by
  obtain ⟨l, l', rfl⟩ := h
  exact { Wider.refl (s := s) with streams := fun _ => lookup_after l, dithers := fun _ => lookup_after l' }
theorem Filled.trans {s'' : St G} (h : Filled s s') (h' : Filled s' s'') : Filled s s'' := by
  obtain ⟨l, l', rfl⟩ := h; obtain ⟨m, m', rfl⟩ := h'; exact ⟨m ++ l, m' ++ l', by simp⟩
theorem tr_fill {n : ℕ} {f : Fin n → Calls G α} {P : Fin n → St G → Prop} (up : ∀ i s s', P i s → Filled s s' → P i s')
    (h : ∀ i s', Filled s s' → Tr (f i) s' fun _ s'' => Filled s' s'' ∧ P i s'') : Tr (each n f) s fun _ s' => Filled s s' ∧ ∀ i, P i s' := by
  induction n generalizing s with
  | zero => exact .ret ⟨⟨[], [], rfl⟩, nofun⟩
  | succ n ih =>
    exact (h 0 s ⟨[], [], rfl⟩).bind fun _ s₁ v => (ih (fun i => up i.succ) fun i s₂ w => h i.succ s₂ (v.1.trans w)).bind fun _ _ w =>
      .ret ⟨v.1.trans w.1, Fin.cases (up 0 _ _ v.2 w.1) w.2⟩
theorem tr_sets {rid j p keys d} (h : Shown'' s rid j p keys d) : (∀ i, i ∈ G.corrupt ↔ i ∈ s.z.falls) → Tr (each G.n fun i => if i ∈ G.corrupt then pure () else do
      aid (.setStreams rid j i (keys i).1); aid (.setStreams rid i j (keys i).2)) s fun _ s' => Filled s s' ∧
      ∀ i, i ∉ G.corrupt → (s'.u.streams.lookup (rid, j, i)).isSome ∧ (s'.u.streams.lookup (rid, i, j)).isSome := fun now => by
  refine tr_fill (fun i _ _ u v n => ⟨v.wider.streams _ (u n).1, v.wider.streams _ (u n).2⟩) fun i s' ⟨l, l', e⟩ => ?_
  subst e
  split_ifs with c
  · exact .ret ⟨⟨[], [], rfl⟩, fun n => (n c).elim⟩
  obtain ⟨τ, x, y⟩ := h.1 i fun m => c ((now i).2 m)
  rw [y]
  refine (tr_setStreams (by exact ⟨τ, x, rfl⟩)).bind fun _ _ e => ?_
  subst e
  refine (tr_setStreams (by exact ⟨τ, x, rfl⟩)).mono fun _ _ e => ?_
  subst e
  exact ⟨⟨[_, _], [], rfl⟩, fun _ => ⟨lookup_more _ (by simp), by simp⟩⟩
theorem tr_dithers {x : Sown G × Dig} {d : ℕ → Pair} (h : ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ d = nth v) :
    Tr (each 64 fun c => aid (.setDither x.1 x.2 c (d c))) s fun _ s' => Filled s s' ∧ ∀ c, (s'.u.dithers.lookup (x.1, x.2, c)).isSome := by
  refine tr_fill (fun i _ _ u v => v.wider.dithers _ u) fun c s' ⟨l, l', e⟩ => ?_
  subst e
  have h' : ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat (x.1, x.2) = some v ∧ v c = d c := h.imp id fun ⟨v, e, e'⟩ => ⟨v, e, by rw [e', nth, dif_pos c.2]⟩
  exact (tr_setDither (by exact h')).mono fun _ _ ⟨⟨l, e⟩, q⟩ => ⟨⟨[], l, e⟩, q⟩
theorem Inv.fail (h : Inv k s) {rid j p keys} (e₀ : k.base.lookup (rid, j) = some p) (ov : Over s p.no)
    (st : ∀ i ∉ s.z.falls, (s.u.streams.lookup (rid, j, i)).isSome ∧ (s.u.streams.lookup (rid, i, j)).isSome)
    (dt : ∀ x ∈ p.drawn, p.rounds → ∀ c, (s.u.dithers.lookup (x.1, x.2, c)).isSome) : Inv { k with failed := ((rid, j), keys) :: k.failed } s := by
  refine ⟨⟨h.below, h.noroot, fun rid t root j c x x' => ?_, h.once, h.based, h.eat, h.opened, fun rid' j' m => ?_, h.uniq, h.sub, h.vault, h.now⟩, h.order⟩
  · obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
    exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with }⟩
  obtain ⟨y, m⟩ := Option.isSome_iff_exists.1 m
  obtain ⟨e, -⟩ | ⟨-, m⟩ := lookup_new m
  swap; · exact h.failed _ _ (by simp [m])
  cases e
  refine ⟨st, ⟨p, e₀, ov⟩, fun c x salt m f₁ f₂ => ?_⟩
  obtain ⟨q, m, z⟩ := h.eat x salt m
  rw [f₁, f₂] at m; cases e₀.symm.trans m
  exact dt _ z.1 z.2 c
/-- Seeds of party j may be shown at place c. -/
theorem tr_show (h : Inv k s) {x : Sown G} {c} (o : ∃ p ∈ k.base.lookup (x.rid, x.i), p.drawn.isSome ∨ Over s p.no) (st : SetAt s x.i x.rid c) :
    Tr (aid (.showSeed x c)) s fun _ s' => Inv k s' ∧ Wider s s' ∧ s'.u.sown = s.u.sown := (tr_showSeed st).mono fun _ _ ⟨l, e⟩ => by
  subst e
  have w : Wider s ⟨s.z, { s.u with released := l }, s.γ.open (x.i, x.rid)⟩ := { Wider.refl (s := s) with }
  exact ⟨h.wider w fun _ _ m => m.elim (fun e => by cases e; exact .inr (.inr o)) .inl, w, rfl⟩
theorem tr_seeds (h : Inv k s) {j} {a : Proc G} {y o} (can : Can k s j a.rid y o) : Tr (each 64 fun c => match y.seeds c, o with
      | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed (a.sown j) c)
      | some _, some none => aid (.showSeed (a.sown j) c)
      | _, _ => pure 0) s fun _ => Inv k := by
  refine (tr_each (I := fun s => Inv k s ∧ Can k s j a.rid y o) (fun c s ⟨h, can⟩ => ?_) ⟨h, can⟩).mono fun _ _ q => q.1
  split
  · rename_i d o e _ _
    refine (tr_setDither (can c d e).2).bind fun _ s₁ ⟨⟨l, e₁⟩, set⟩ => ?_
    have f : Filled s s₁ := ⟨[], l, e₁⟩
    have h₁ := h.wider f.wider fun _ _ m => .inl (by subst e₁; exact m)
    obtain ⟨⟨p, m, dr⟩, -⟩ := can c d e
    refine (tr_show h₁ ⟨p, m, .inl (by simp [dr])⟩ fun x salt z f₁ f₂ => ?_).mono fun _ s₂ ⟨h₂, w, sw⟩ => ⟨h₂, fun c d e => ⟨⟨p, m, dr⟩, ?_⟩⟩
    · obtain ⟨q, m', z⟩ := h₁.eat x salt z
      rw [f₁, f₂] at m'; cases m.symm.trans m'; cases dr.symm.trans z.1
      exact set
    · rw [w.eat, f.wider.eat]
      exact (can c d e).2.imp_left fun n z => n (f.wider.free _ (w.free _ z))
  · obtain ⟨-, ⟨p, m, ov⟩, st⟩ := h.failed _ _ can
    exact (tr_show h ⟨p, m, .inr ov⟩ (st c)).mono fun _ _ q => ⟨q.1, can⟩
  · exact .ret ⟨h, can⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Settle
