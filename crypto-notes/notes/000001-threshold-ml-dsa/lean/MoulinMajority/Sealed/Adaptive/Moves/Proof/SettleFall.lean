import MoulinMajority.Sealed.Adaptive.Moves.Proof.SettleBooks
/-! # A fall keeps what the books know -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {D : Gear G} {k : Kern G} {s : St G} {b : Books D}

/-! ## The game after a fall -/
theorem Inv.cast {B : Bad} (h : @Inv G B k s) : @Inv G (Bad.of k.fallen.toFinset) k s :=
  @Inv.mk G (Bad.of _) k s h.below h.noroot h.root h.once h.based h.eat h.opened h.failed h.flow h.tabbed h.sub h.vault
    fun _ => mem_bad.trans (List.mem_toFinset.trans (h.vault ▸ .rfl))
theorem All.cast {B : Bad} (h : @All G B k s) : @All G (Bad.of k.fallen.toFinset) k s := ⟨Inv.cast h.1, h.2⟩
theorem Inv.fell {B : Bad} (h : @Inv G B k s) (j : Party G) :
    @Inv G (Bad.of (k.fallen ++ [j]).toFinset) { k with fallen := k.fallen ++ [j] } { s with z := s.z.without j } := by
  have at' (c : ℕ) : ∀ a' ∈ (s.z.without j).w.runs[c]?, ∃ a ∈ s.z.w.runs[c]?, a'.wait = if a.party = j then none else a.wait := fun a' m => by
    obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans m); exact ⟨a, e, rfl⟩
  have ov {c} (v : Over s c) : Over { s with z := s.z.without j } c := fun a' m => by
    obtain ⟨a, e, w⟩ := at' c a' m; rw [w, v a e, ite_self]
  have ln : (s.z.without j).w.runs.length = s.z.w.runs.length := List.length_map _
  refine @Inv.mk G (Bad.of _) _ _ (fun x m => ⟨fun i c e => ln ▸ (h.below x m).1 i c e, (h.below x m).2⟩) h.noroot
    (fun rid t root i c e e' => ?_) h.once h.based h.eat (fun i rid m => ?_) (fun rid i m => ?_) h.flow h.tabbed (fun i m => List.mem_append_left _ (h.sub i m))
    (congrArg (· ++ [j]) h.vault) fun _ => mem_bad.trans (List.mem_toFinset.trans (h.vault ▸ .rfl))
  · obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r⟩ := h.root _ _ _ _ _ e e'
    have live (w : (if a.party = j then none else a.wait).isSome) : a.party ≠ j ∧ a.wait.isSome := by
      split_ifs at w with q; exacts [(by cases w), ⟨q, w⟩]
    have same {κ} (m : κ ∈ (if a.party = j then none else a.wait)) : κ ∈ a.wait := by
      split_ifs at m; exacts [(by cases m), m]
    refine ⟨b₁, b₂, b₃, b₄, ln ▸ b₅, _, (List.getElem?_map ..).trans (congrArg _ ma), r.seat, r.task, fun w x n => ?_, fun κ m => r.shows κ (same m),
      r.fresh, fun p m => ?_, fun κ m => r.speaks κ (same m), fun w n => ?_, fun κ m => r.clean κ (same m)⟩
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
theorem All.fell {B : Bad} (h : @All G B k s) (j : Party G) :
    @All G (Bad.of (k.fallen ++ [j]).toFinset) { k with fallen := k.fallen ++ [j] } { s with z := s.z.without j } := by
  have l : lates (s.z.without j).s = lates s.z.s := List.map_map.trans (List.map_congr_left fun a _ => by dsimp only [comp]; split_ifs <;> rfl)
  exact ⟨Inv.fell h.1 j, { h.2.1 with }, h.2.2.early.trans (show (s.z.without j).w.runs.map (·.party) = _ from List.map_map.trans rfl).symm, l ▸ h.2.2.later, h.2.2.zero, h.2.2.used, l ▸ h.2.2.wide, h.2.2.stored⟩
theorem tr_fell (j : Party G) : Tr (deed (.fall j)) s fun y s' =>
    y = none ∧ s' = s ∨ y = some (s.d.held false j (s.z.history j)) ∧ s' = { s with z := s.z.without j } :=
  tr_deed _ <| Tc.bind (p := .ask (.inl (.fall j, none)) .ret) (tc_fell j) fun _ _ _ q => .ret <| by
    obtain ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ := q
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
theorem pick_at {A B : Type} (f : A → Party G) (g : A → B) (j : Party G) (l : List A) : ∀ (c : ℕ) (a), l[c]? = some a → f a = j →
    ((l.filter (f · = j)).map g)[((l.map f).take c).count j]? = some (g a) := by
  induction l with
  | nil => nofun
  | cons x l ih =>
    rintro (_ | c) a e q
    · cases e; simp [q]
    · have := ih c a e q
      by_cases u : f x = j <;> simpa [u, List.count_cons] using this
/-- What the fall of j shows, in the words of the books. -/
structure Facts (k : Kern G) (s : St G) (j : Party G) (y : Held G) : Prop where
  rows : ∀ rid t root row, k.roots.lookup rid = some (t, root) → y.rows rid = some row →
    ∃ τ, s.γ.tab rid = some τ ∧ row = (fun i => (τ j i, τ i j)) ∧ (isBatch t → rid ∉ s.γ.flow)
  has : ∀ rid t root, k.roots.lookup rid = some (t, root) → (s.γ.tab rid).isSome → j ∈ everyone t → (y.rows rid).isSome
  dither : ∀ c, ∀ a ∈ s.z.w.runs[c]?, a.party = j → y.dither c = a.own.2
  wide : ∀ u th, y.wide u th = s.γ.wide (j, u, th)
theorem All.facts [Bad] (h : All k s) (j) : Facts k s j (s.d.held false j (s.z.history j)) := by
  refine ⟨fun rid t root row e q => ?_, fun rid t root e tb m => ?_, fun c a m q => ?_, fun u th => ?_⟩
  · obtain ⟨x, e₁, e₂⟩ := Option.bind_eq_some_iff.1 q
    cases e.symm.trans (h.2.1.sids _ _ e₁)
    obtain ⟨τ, hτ, rfl⟩ := rows_at (fun I : SessionId G => j ∈ I.1.parties ∪ I.1.receivers) (fun τ : Table G => fun i => (τ j i, τ i j)) e₂
    obtain ⟨i, c, q⟩ := (h.1.below _ (mem_of_lookup hτ)).2
    simp only [sidOf] at q; split_ifs at q
    obtain ⟨ok, -, -, tb, -⟩ := h.1.root _ _ _ i c (h.at e) (Option.some.inj q)
    refine ⟨τ, by rw [← tb, (h.2.1.tasks _ _ _ i c e (Option.some.inj q)).2.1]; exact hτ, rfl, fun g f => ?_⟩
    obtain ⟨_, _, x, y⟩ := h.1.flow _ f
    cases (h.at e).symm.trans x
    exact (batch_attempts ok).1 ((h.2.1.alike _ _ _ e).batch.2 g) y
  · obtain ⟨i, q⟩ := h.1.tabbed _ tb
    obtain ⟨p, q⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨_, _, x, x'⟩ := h.based q
    cases e.symm.trans x
    obtain ⟨rid', r⟩ := Option.isSome_iff_exists.1 (h.2.1.rids _ _ p q)
    obtain ⟨sd, t', root', i', y, y'⟩ := h.2.1.back _ _ r
    cases h.1.once _ _ _ _ _ _ _ _ _ (h.at e) (h.at y) x' y'
    obtain ⟨z, sd⟩ := Option.isSome_iff_exists.1 sd
    cases e.symm.trans (h.2.1.sids _ _ sd)
    obtain ⟨τ, tb⟩ := Option.isSome_iff_exists.1 tb
    have := (h.1.root _ _ _ _ _ (h.at e) x').2.2.2.1.trans tb
    rw [(h.2.1.tasks _ _ _ _ _ e x').2.1] at this
    simp only [Dict.held, sd, Option.bind_some]
    exact List.lookup_isSome_iff.2 ⟨_, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_of_lookup this, decide_eq_true ((alike_task s.d t).all ▸ m)⟩, rfl⟩, beq_self_eq_true _⟩
  · simp only [Dict.held, h.2.2.early, Stand.history]
    rw [if_pos (by rw [List.getElem?_map, m, ← q]; rfl), pick_at (·.party) (·.own) j _ c a m q]; rfl
  · rcases e : (s.d.wides.lookup (j, u, th)).join with _ | c
    · simp only [Dict.held, e, (h.2.2.wide _).1 e]; rfl
    obtain ⟨v, m, w⟩ := (h.2.2.wide _).2 c e
    obtain ⟨a, ma, q⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans m)
    obtain ⟨pa, rfl⟩ : a.party = j ∧ a.own.2 .wideMask = v := Prod.mk.inj q
    simp only [Dict.held, e, w, h.2.2.later, Stand.history, lates, List.map_map, Option.map_some]
    rw [if_pos (by rw [List.getElem?_map, ma, ← pa]; rfl)]
    exact congrArg (fun o => some (Option.elim o 0 fun x : ℕ × OutputShares => x.2 .wideMask)) (pick_at (·.party) (·.own) j _ c a ma pa)

/-! ## The values that a fall shows are set -/
/-- The shelf gains values and shown keys. -/
def More (s s' : St G) : Prop := Wider s s' ∧ Keep s s' ∧ s'.γ = s.γ ∧ s'.u.fallen = s.u.fallen
theorem More.refl : More s s := ⟨.refl, .refl, rfl, rfl⟩
theorem More.trans {s' s'' : St G} (h : More s s') (h' : More s' s'') : More s s'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
theorem tr_for {A : Type} {P : A → St G → Prop} {f : A → PUnit → Deeds G (ForInStep PUnit)} (up : ∀ a s s', P a s → More s s' → P a s') (l : List A)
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
theorem tr_settling (B : Bad) [Bad] (h : All (kern b) s) {j : Party G} {y : Held G} (f : Facts (kern b) s j y) (z : Stand G) :
    Tr (@settling G D b B j y) { s with z := z } fun _ s' => More { s with z := z } s' ∧
      ∀ x salt c, (s'.γ.eat (x, salt)).isSome → x.i = j → (s'.u.dithers.lookup (x, salt, c)).isSome := by
  unfold settling
  refine (tr_for (P := fun (r : Dig × Task G × (Party G → ℕ ⊕ ℕ)) s' => (s.γ.tab r.1).isSome → ∀ p ∈ b.base.lookup (r.1, j), ∀ x ∈ p.drawn, p.rounds →
    ∀ c, (s'.u.dithers.lookup (x.1, x.2, c)).isSome) (fun _ _ _ u v tb p m x m' r c => v.1.dithers _ (u tb p m x m' r c)) _
    fun ⟨rid, t, root⟩ m s₁ m₁ => ?one).bind fun _ s₁ ⟨m₁, q⟩ => .ret ⟨m₁, fun x salt c e i => ?two⟩
  case two =>
    rw [m₁.2.2.1] at e
    obtain ⟨⟨p, mp, d, r⟩, tb⟩ := h.1.eat x salt e
    rw [i] at mp
    obtain ⟨t, root, x₁, x₂⟩ := h.based mp
    obtain ⟨-, -, -, -, -, a, -, ra⟩ := h.1.root _ _ _ _ _ (h.at x₁) x₂
    have := (ra.base p mp).2.1.1 r
    rw [(h.2.1.alike _ _ _ x₁).rounders, (h.2.1.alike _ _ _ x₁).attempts] at this
    refine q (x.rid, t, root) (List.mem_filter.2 ⟨mem_of_lookup x₁, decide_eq_true ⟨(mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 this.1)), ?_⟩⟩) tb p mp _ d r c
    cases t <;> first | rfl | exact (this.2 rfl).elim
  obtain ⟨m, g⟩ := List.mem_filter.1 m
  have e₀ := h.2.1.uniq _ m
  obtain ⟨g₁, g₂⟩ := of_decide_eq_true g
  dsimp only
  split
  swap
  · rename_i n
    exact .ret ⟨rfl, .refl, fun tb => let ⟨row, e⟩ := Option.isSome_iff_exists.1 (f.has _ _ _ e₀ tb (mem_union_left _ g₁)); (n row e).elim⟩
  rename_i row e
  obtain ⟨τ, tb, rfl, nf⟩ := f.rows _ _ _ _ e₀ e
  refine (tr_for (P := fun _ _ => True) (fun _ _ _ _ _ => trivial) _ fun i _ s₂ m₂ => ?_).bind fun _ s₂ ⟨m₂, _⟩ => ?_
  · have g : s₂.γ = s.γ := m₂.2.2.1.trans m₁.2.2.1
    refine (tr_setStreams (by rw [g]; exact ⟨nf g₂, τ, tb, rfl⟩)).bind fun _ _ e => ?_
    subst e
    refine (tr_setStreams (by dsimp only; rw [g]; exact ⟨nf g₂, τ, tb, rfl⟩)).bind fun _ _ e => ?_
    subst e
    refine (tr_showKey fun x y e => ?_).bind fun _ _ ⟨l, e⟩ => ?_
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pair_cases e
      exacts [lookup_more _ (by simp), by simp]
    subst e
    exact .ret ⟨rfl, ⟨{ Wider.refl (s := s₂) with streams := fun _ m => lookup_more _ (lookup_more _ m) }, { Keep.refl (s := s₂) with }, rfl, rfl⟩, trivial⟩
  split
  swap; · rename_i n; exact .ret ⟨rfl, m₂, fun _ p m => (n p m).elim⟩
  rename_i p e
  rcases q : p.drawn with _ | x
  · exact .ret ⟨rfl, m₂, fun _ _ m x m' => by cases e.symm.trans m; rw [q] at m'; cases m'⟩
  by_cases u : p.rounds
  swap; · simp only [Option.filter_some, u]; exact .ret ⟨rfl, m₂, fun _ _ m _ _ v => by cases e.symm.trans m; exact (u v).elim⟩
  simp only [Option.filter_some, u, if_true, Option.elim]
  obtain ⟨_, _, x₁, x₂⟩ := h.based e
  obtain ⟨-, -, -, -, -, a, ma, ra⟩ := h.1.root _ _ _ _ _ (h.at x₁) x₂
  have m₃ := m₁.trans m₂
  refine (tr_dithers (d := y.dither p.no) ?_).bind fun _ _ v => .ret ⟨rfl, m₂.trans ?_, fun _ p' m' _ m'' _ => by cases e.symm.trans m'; cases q.symm.trans m''; exact v.2⟩
  · rw [f.dither _ a ma ra.seat, m₃.2.2.1]
    exact ((ra.base p e).2.2.2.2 x q u).imp_left fun n f => n (m₃.1.free _ f)
  · exact ⟨v.1.wider, v.1.keep, by obtain ⟨l, l', rfl⟩ := v.1; exact ⟨rfl, rfl⟩⟩
theorem All.dropped [Bad] (h : All k s) {j} (m : j ∈ s.z.falls) : All k ⟨s.z, { s.u with fallen := s.u.fallen ++ [j] }, s.γ.drop j, s.d⟩ := by
  refine ⟨⟨h.1.below, h.1.noroot, fun rid t root i c x x' => ?_, h.1.once, h.1.based, h.1.eat, fun i rid u => ?_, h.1.failed, h.1.flow, h.1.tabbed,
    fun i u => (List.mem_append.1 u).elim (h.1.sub i) fun u => List.mem_singleton.1 u ▸ m, h.1.vault, h.1.now⟩, { h.2.1 with }, h.2.2⟩
  · obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, r⟩ := h.1.root _ _ _ _ _ x x'
    exact ⟨b₁, b₂, b₃, b₄, b₅, a, ma, { r with }⟩
  · exact u.elim (h.1.opened i rid) fun e => .inl ((show i = j from e) ▸ m)

/-! ## Cells that the books read after a fall -/
variable {P : Shelf G → Ghost G → Prop}
/-- Party j has fallen, and the game has read none of the cells that the books read in place of what y lacks. -/
def After (b : Books D) (j : Party G) (y : Held G) (u : Shelf G) (γ : Ghost G) : Prop := j ∈ u.fallen ∧ (∀ x th, y.wide x th = γ.wide (j, x, th)) ∧
  ∀ rid i, ((y.rows rid).filter fun _ => ∃ r ∈ b.roots.lookup rid, i ∈ everyone r.1) = none → ¬ ((γ.tab rid).isSome ∧ u.Listed rid (pairOf j i))
theorem pair_mem {a c : Party G} {Q : Party G → Prop} : (Q (pairOf a c).1 ∧ Q (pairOf a c).2 ↔ Q a ∧ Q c) ∧ (Q a → Q (pairOf a c).1 ∨ Q (pairOf a c).2) := by
  unfold pairOf
  rcases le_total a c with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨.rfl, .inl⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨And.comm, .inr⟩
theorem idle_shown {j y} (rid i) : Idle (After b j y) (b.shown j y rid i) := by
  unfold Books.shown
  split
  · exact .ret _
  rename_i e
  have sw : pairOf i j = pairOf j i := by rw [pairOf, min_comm, max_comm]; rfl
  exact (Idle.of fun _ h => tr_extra (c := .flow ..) ⟨pair_mem.2 h.1, h.2.2 _ _ e⟩).bind fun _ =>
    (Idle.of fun _ h => tr_extra (c := .flow ..) (by unfold Safe; dsimp only; rw [sw]; exact ⟨pair_mem.2 h.1, h.2.2 _ _ e⟩)).bind fun _ => .ret trivial
theorem idle_behind {j y} (u th) : Idle (After b j y) (y.behind j u th) := by
  unfold Held.behind
  rcases e : y.wide u th with _ | w
  exacts [.of fun _ h => tr_extra (c := .wide ..) ⟨h.1, (h.2.1 _ _).symm.trans e⟩, .of fun _ h => tr_given ((h.2.1 _ _).symm.trans e)]
theorem idle_fell (c : Chest G) (j) {ref wide} (h : ∀ rid i, Idle P (ref rid i)) (h' : ∀ u th, Idle P (wide u th)) :
    Idles P (c.fell shelved extra true j ref wide) (·.vault.fallen = c.vault.fallen ++ [j]) := by
  unfold Chest.fell
  refine (Idle.mapM (fun _ => .map _ (idle_value _)) _).bind fun _ => Idle.bind (.mapM (fun ⟨_, _, _, sure⟩ => ?one) _) fun _ => ?two
  case one =>
    refine (idle_extra (by trivial)).bind fun _ => (h _ _).bind fun _ => ?_
    cases sure
    exacts [(idle_extra (by trivial)).bind fun _ => (idle_extra (by trivial)).bind fun _ => Idle.mapM (fun ⟨_, _⟩ => .map _ (idle_extra (by trivial))) _,
      Idle.mapM (fun ⟨_, _⟩ => .map _ (idle_extra (by trivial))) _]
  refine (Idle.mapM (fun _ => (idle_shelved (by trivial)).bind fun _ => (idle_extra (by trivial)).bind fun _ => (h' _ _).bind fun _ => .ret trivial) _).bind fun _ =>
    Idles.bind (E := fun v : Vault G => v.fallen = c.vault.fallen ++ [j]) ?_ fun _ e => Idles.ret e
  exact (Idle.mapM (fun _ => (idle_shelved (by trivial)).bind fun _ => (idle_shelved (by trivial)).bind fun _ => .ret trivial) _).bind fun _ => .ret rfl
theorem idle_calmly (κ) (x : Need G) : Idle P (calmly κ x) := by cases x; exacts [idle_ora _, .ret _, .ret _, .ret _]
theorem idle_rerun (j l κ d t) : ∀ H : Path G, Idle P (rerun D j l κ d t H) := by
  intro H
  induction H with
  | nil => exact .via (idle_calmly κ) _
  | cons e H ih => unfold rerun; split_ifs <;> first | exact .ret _ | exact ih.bind fun _ => Idle.via (idle_calmly κ) _
theorem idle_rerunKey (j a v κ) {wide} (h : ∀ th, Idle P (wide th)) : ∀ H : Path G, Idle P (rerunKey j a v κ wide H) := by
  intro H
  induction H with
  | nil => exact .map _ (.via (idle_calmly κ) _)
  | cons e H ih =>
    unfold rerunKey
    refine ih.bind fun _ => ?_
    split_ifs
    exacts [.ret trivial, (Idle.map _ (h _)).bind fun _ => Idle.via (idle_calmly κ) _, (Idle.ret _).bind fun _ => Idle.via (idle_calmly κ) _]
theorem Idle.ite {c : Prop} [Decidable c] {p q : Deeds G α} (h : Idle P p) (h' : Idle P q) : Idle P (if c then p else q) := by split_ifs <;> assumption
theorem idle_truth {j y} (h : ∀ u th, Idle P (Held.behind y j u th)) (x) (L : Label) : Idle P (truth b j y x L) := by
  unfold truth
  extract_lets a batch key v salt jp
  have last (seeds) : Idle P (jp seeds) := by
    have hk (i) : Idle P (key i) := idle_under _ _ _ _ _
    clear_value key
    dsimp -zeta only [jp]
    refine Idle.ite (Idle.bind (.mapM hk _) fun _ => .ret trivial) (Idle.bind (.each fun i => ?_) fun κ => ?_)
    · refine Idle.ite (.map _ (Idle.ite (.ret _) ?_)) (Idle.ite ?_ ?_)
      · exact (idle_extra (by trivial)).bind fun _ => (idle_extra (by trivial)).bind fun _ => .ret trivial
      · exact (hk _).bind fun _ => (idle_ask _).bind fun _ => (idle_ask _).bind fun _ => .ret trivial
      · exact (idle_flow _ _ _ _ _ _).bind fun _ => (idle_flow _ _ _ _ _ _).bind fun _ => .ret trivial
    extract_lets -underBinder +onlyGivenNames jq
    have fin (z) : Idle P (jq z) := Idle.ite (Idle.bind (.each fun _ => idle_echo _ _ _ _ _ _) fun _ => .ret trivial) (.ret _)
    clear_value jq
    refine Idle.ite ?_ (Idle.bind (.map _ (idle_rerunKey _ _ _ _ (h _) _)) fin)
    extract_lets -underBinder +onlyGivenNames jr
    have mid (d) : Idle P (jr d) := Idle.bind (idle_rerun _ _ _ _ _ _) fin
    clear_value jr
    exact Idle.ite (Idle.bind (.map _ (.each fun _ => .map _ (idle_call _))) mid) (Idle.bind (.ret _) mid)
  clear_value jp
  exact Idle.ite (Idle.bind (idle_seedsOf _ _ _) last) (Idle.bind (.ret _) last)
/-- The invariant at the parties that the books hold as fallen. -/
def Now (b : Books D) (s : St G) : Prop := @All G (Bad.of b.chest.vault.fallen.toFinset) (kern b) s
theorem tri_falling (j) (h : Now b s) : Tri (falling (W := D) j) b s fun _ => Now := Tri.got <| by
  refine Tri.lift (tr_fell j) fun y s₁ q => ?_
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := q
  · exact Tr.ret h
  have f := @All.facts G _ _ (Bad.of _) h j
  generalize s.d.held false j (s.z.history j) = y at f
  refine Tri.lift (@tr_settling G D s b _ (Bad.of _) h j y f _) fun _ s₂ ⟨m, st⟩ => Tri.lift (tr_fall st) fun _ s₃ e => ?_
  let _ := Bad.of (b.chest.vault.fallen ++ [j]).toFinset
  have h₂ := (All.fell h j).wider m.1 (fun _ _ u => .inl (m.2.2.1 ▸ u)) m.2.1
  have h₃ : All { kern b with fallen := b.chest.vault.fallen ++ [j] } s₃ := e ▸ h₂.dropped (m.1.falls ▸ List.mem_append_right _ (.head _))
  have af : After b j y s₃.u s₃.γ := by
    subst e
    refine ⟨List.mem_append_right _ (.head _), fun x th => (f.wide x th).trans (by rw [← show s₂.γ = s.γ from m.2.2.1]; rfl), fun rid i n ⟨tb, S, q, w⟩ => ?_⟩
    obtain ⟨t, root, x₁, x₂⟩ := h₂.2.1.listed rid S q
    have w := (pair_mem (Q := (· ∈ S))).1.1 w
    obtain ⟨row, r⟩ := Option.isSome_iff_exists.1 (f.has _ _ _ x₁ (by rw [← show s₂.γ = s.γ from m.2.2.1]; exact tb) (x₂ w.1))
    rw [r, Option.filter_some, if_pos (decide_eq_true ⟨_, x₁, x₂ w.2⟩)] at n; cases n
  refine Tri.lift (Idle.mapM (fun _ => .map _ (idle_shown _ _)) _ s₃ af) fun refs s₄ ⟨_, u₄⟩ =>
    Tri.lift (idle_fell _ j idle_shown idle_behind s₄ (u₄.carry af)) fun c s₅ ⟨ev, u₅⟩ => Tri.lift (Idle.run (.mapM (fun z => ?_) _) s₅) fun out s₆ u₆ => ?_
  · generalize List.find? _ _ = o
    cases o; exacts [.ret _, .map _ (idle_mark _ _ _ _ _ _)]
  have u := u₄.trans (u₅.trans u₆)
  rw [ev]
  refine Tri.bind (Q := fun _ b' s' => kern b' = { kern b with fallen := b.chest.vault.fallen ++ [j] } ∧ s' = s₆) (Tr.ret ⟨by rw [kern, ev]; rfl, rfl⟩) fun _ b' s' ⟨e₁, e₂⟩ =>
    (Quiet.forIn (P := After b j y) (fun _ _ => (Quiet.lift (idle_truth idle_behind _ _)).bind fun _ => (quiet_opening _ _ _ _ _ _).bind fun _ => .ret _) _ _ b' s' e₁
      (e₂ ▸ u.carry af)).bind fun _ b'' s'' ⟨e₃, u'⟩ => Tri.mono (Q := fun _ b' s' => All (kern b') s') ?_ fun _ _ _ => All.cast
  have h₇ : All (kern b'') s'' := e₃ ▸ (h₃.still u).still (e₂ ▸ u')
  revert h₇
  refine (show Keeps _ from (Keeps.forIn (fun _ _ => (keeps_ending _ _).bind fun _ => .ret _) _ _).bind fun _ => (Keeps.forIn (fun z _ => ?_) _ _).bind fun _ => .ret _) b'' s''
  have rest (m) : Keeps (D := D) (opening z.1.1 z.1.2.1 (among z.2 z.1.1) z.1.2.2 z.2.seat.ring m >>= fun _ => pure (ForInStep.yield PUnit.unit)) :=
    (Quiet.keeps fun _ => quiet_opening _ _ _ _ _ _).bind fun _ => .ret _
  dsimp only
  split
  exacts [(keeps_plain _ _).bind rest, (keeps_shownBy _ _).bind rest]
theorem tr_front (x) (h : Now b s) : Tr (inFront x b) s fun r s' => Now r.2 s' := by
  let _ := Bad.of b.chest.vault.fallen.toFinset
  cases x with
  | oracle z =>
    rcases z with (z | z) | z
    exacts [.map _ (((idle_ora _).run s).mono fun _ _ => All.still h), .map _ (((idle_ask _).run s).mono fun _ _ => All.still h),
      .map _ (((idle_more _ _).run s).mono fun _ _ => All.still h)]
  | step i run x => simp only [inFront]; split_ifs; exacts [.map _ ((keeps_stepping i x b s h).mono fun _ _ _ => All.cast), .ret h]
  | corrupt j => simp only [inFront]; split_ifs; exacts [.ret h, .map _ (tri_falling j h)]
  | ideal c x => exact .ret h
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
