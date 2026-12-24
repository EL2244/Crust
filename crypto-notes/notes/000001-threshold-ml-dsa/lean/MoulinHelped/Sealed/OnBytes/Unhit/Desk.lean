import MoulinHelped.Sealed.OnBytes.Unhit.Line
/-! # The steps of a machine lie on lines -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.NoHit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} (N : Setting G V) (i : Party G) (s : Store G)

def runs (q : Steps G β) : Octets G β := (q.via (Want.real i s.2.1 s.2.2)).via N.oracle
theorem runs_bind (q : Steps G α) (f : α → Steps G β) : runs N i s (q >>= f) = runs N i s q >>= fun a => runs N i s (f a) := by
  rw [runs, Hop.via_bind, Hop.via_bind]; rfl
/-- The identifier is the hash of the task and of nonces that hold the own one. -/
def Began (L : Notes G) (a : Proc G) : Prop := ∃ u : Party G → Dig, u i = a.nonce ∧ Has N L (.hash (.rid a.parts ((a.t.parties.sort (· ≤ ·)).map u))) a.rid
/-- The process has read its task, and its nonce comes from its draw. -/
def Drew (L : Notes G) (a : Proc G) : Prop := i ∈ a.t.parties ∧ N.form.wire.task (s.1.map (·.2.1)) a.parts = some a.t ∧
  (∃ u, Has N L (.draw s.2.2 a.source) u ∧ Has N L (.nonce u i (a.source.1 % 2 ^ 64)) a.nonce) ∧ (a.depth ≠ 0 → Began N i L a)
variable {N i s}
theorem Drew.mono {L L' : Notes G} {a} (h : Drew N i s L a) (u : L ⊆ L') : Drew N i s L' a :=
  ⟨h.1, h.2.1, let ⟨x, y, z⟩ := h.2.2.1; ⟨x, y.mono u, z.mono u⟩, fun d => let ⟨x, y, z⟩ := h.2.2.2 d; ⟨x, y, z.mono u⟩⟩
theorem Drew.source (hG : G.Ok) (hN : N.Apart) {L : Notes G} (A : Hop.Apart opening64 L) {a b} (h : Drew N i s L a) (h' : Drew N i s L b)
    (d : a.depth ≠ 0) (d' : b.depth ≠ 0) (e : a.rid = b.rid) : a.source = b.source := by
  obtain ⟨u, hu, x⟩ := h.2.2.2 d; obtain ⟨u', hu', x'⟩ := h'.2.2.2 d'
  obtain ⟨e₁, e₂⟩ := Raw.rid.inj (Point.hash.inj (Has.eq hG hN A x (e ▸ x')))
  have t : a.t = b.t := Option.some.inj (h.2.1.symm.trans (e₁ ▸ h'.2.1))
  rw [← t] at e₂
  have n : a.nonce = b.nonce := hu.symm.trans ((List.map_inj_left.1 e₂ i ((mem_sort _).2 h.1)).trans hu')
  obtain ⟨w, y, z⟩ := h.2.2.1; obtain ⟨w', y', z'⟩ := h'.2.2.1
  cases (Point.nonce.inj (Has.eq hG hN A z (n ▸ z'))).1
  exact (Point.draw.inj (Has.eq hG hN A y y')).2
theorem depth_zero (a : Proc G) : a.depth = 0 ↔ a.memory.batch.isSome = false := by
  unfold Proc.depth; split <;> simp_all
theorem logs_take {a : Proc G} {L : Notes G} (h : Drew N i s L a) (armed) (x : Input G V) :
    Logs (runs N i s (a.take i N.form s.1 armed x)) L fun y L' => L ⊆ L' ∧ ∀ z ∈ y, Drew N i s L' z.2 ∧ z.2.source = a.source ∧
      (a.depth ≠ 0 → z.2.depth ≠ 0 ∧ z.2.rid = a.rid) := by
  have any {γ} (q : Steps G γ) {L₀ L : Notes G} (u : L₀ ⊆ L) : Logs (runs N i s q) L fun _ L' => L₀ ⊆ L' :=
    (Logs.grow (Hop.leaves_true _) u).mono fun _ _ u => u.1
  by_cases hx : x matches .first ..
  swap
  · refine (Logs.grow (leaves_via (leaves_via (later_take a armed x hx) _) _) (List.Subset.refl L)).mono fun y L' u => ⟨u.1, fun z m => ?_⟩
    obtain ⟨⟨e₁, e₂, e₃, e₄⟩, e₅, e₆⟩ := u.2 z m
    have d : z.2.depth = 0 ↔ a.depth = 0 := by rw [depth_zero, depth_zero, e₆]
    have := h.mono u.1
    exact ⟨by simpa only [Drew, Began, e₁, e₂, e₃, e₄, e₅, ne_eq, d] using this, e₂, fun v => ⟨mt d.1 v, e₅⟩⟩
  cases x <;> try cases hx
  rename_i nonces list
  unfold Proc.take; split
  · exact ⟨List.Subset.refl _, nofun⟩
  dsimp only; split_ifs with d
  swap; · exact ⟨List.Subset.refl _, nofun⟩
  unfold Proc.begin
  rw [runs_bind]
  refine (any _ (List.Subset.refl L)).bind fun _ L₁ u₁ => ?_
  split
  · exact ⟨u₁, fun z m => by cases m; exact ⟨h.mono u₁, rfl, fun v => (v d).elim⟩⟩
  rename_i ok
  rw [runs_bind]
  refine Logs.bind (p := N.value _ >>= pure) ((logs_hash _ L₁).bind fun _ _ u => u) fun rid L₂ u₂ => ?_
  have keep {γ} (q : Steps G γ) {f : γ → Steps G (Option (Word G × Proc G))} {L₃ : Notes G} (u : L₂ ⊆ L₃) {P}
      (k : ∀ y L₄, L₂ ⊆ L₄ → Logs (runs N i s (f y)) L₄ P) : Logs (runs N i s (q >>= f)) L₃ P := by
    rw [runs_bind]; exact (any q u).bind k
  refine keep _ (List.Subset.refl _) fun _ _ u => keep _ u fun _ _ u => keep _ u fun _ _ u => keep _ u fun _ _ u => keep _ u fun _ L₄ u => ?_
  have w := List.Subset.trans (List.Subset.trans u₁ u₂.1) u
  have := h.mono w
  exact ⟨w, fun z m => by
    cases m
    exact ⟨⟨this.1, this.2.1, this.2.2.1, fun _ => ⟨nonces, not_not.1 (not_or.1 ok).2, u₂.2.mono u⟩⟩, rfl, fun v => (v d).elim⟩⟩

variable (N i s)
/-- The processes of a desk come from different draws of the list dr, and the numbers ag of past steps lie below the age of their process. -/
structure Lined (L : Notes G) (d : Desk G V) (ag : Dig → List ℕ) (dr : List (Fin (2 ^ 64) × Dig)) : Prop where
  drew : ∀ p, ∀ a ∈ d.procs p, Drew N i s L a ∧ ∃ x ∈ dr, a.source.1 % 2 ^ 64 = x.1 ∧ a.source.2 = x.2
  apart : ∀ p p', ∀ a ∈ d.procs p, ∀ a' ∈ d.procs p', a.source = a'.source → p = p'
  below : ∀ rid, ∀ n ∈ ag rid, ∃ p, ∃ a ∈ d.procs p, a.depth ≠ 0 ∧ a.rid = rid ∧ n < a.age
  line : ∀ rid, (ag rid).Nodup
/-- The numbers after a step that says y. -/
def aged (y : Option (Task G × Dig × ℕ)) (ag : Dig → List ℕ) (rid : Dig) : List ℕ := match y with
  | some (_, x, n) => if x = rid then n :: ag rid else ag rid
  | none => ag rid
variable {N i s}
theorem Lined.mono {L L' : Notes G} {d d' : Desk G V} {ag dr dr'} (h : Lined N i s L d ag dr) (u : L ⊆ L') (v : dr ⊆ dr') (e : d'.procs = d.procs) :
    Lined N i s L' d' ag dr' :=
  ⟨fun p a m => let ⟨x, y, z, w⟩ := h.drew p a (e ▸ m); ⟨x.mono u, y, v z, w⟩, e ▸ h.apart, e ▸ h.below, h.line⟩
/-- Process p, which was a, becomes b. -/
theorem Lined.put {L : Notes G} {d : Desk G V} {ag ag' dr p a b} (h : Lined N i s L d ag dr) (e : d.procs p = some a) (hb : Drew N i s L b) (src : b.source = a.source)
    (kept : a.depth ≠ 0 → b.depth ≠ 0 ∧ b.rid = a.rid ∧ a.age ≤ b.age) (new : ∀ rid, ∀ n ∈ ag' rid, n ∈ ag rid ∨ b.depth ≠ 0 ∧ b.rid = rid ∧ n < b.age)
    (line : ∀ rid, (ag' rid).Nodup) : Lined N i s L { d with procs := update d.procs p (some b) } ag' dr := by
  have back (q) (c) (m : c ∈ update d.procs p (some b) q) : q = p ∧ c = b ∨ q ≠ p ∧ c ∈ d.procs q := by
    by_cases v : q = p
    · subst v; rw [update_self] at m; cases m; exact .inl ⟨rfl, rfl⟩
    · rw [update_of_ne v] at m; exact .inr ⟨v, m⟩
  refine ⟨fun q c m => ?_, fun q q' c m c' m' v => ?_, fun rid n m => ?_, line⟩
  · rcases back q c m with ⟨-, rfl⟩ | ⟨-, m⟩
    exacts [⟨hb, src ▸ (h.drew p a e).2⟩, h.drew q c m]
  · rcases back q c m with ⟨x, y⟩ | ⟨-, n⟩ <;> rcases back q' c' m' with ⟨x', y'⟩ | ⟨-, n'⟩
    exacts [x.trans x'.symm, x ▸ h.apart _ _ a e _ n' (src.symm.trans (y ▸ v)), x' ▸ h.apart _ _ _ n a e ((y' ▸ v).trans src), h.apart _ _ _ n _ n' v]
  · rcases new rid n m with m | m
    · obtain ⟨q, c, mc, x, y, z⟩ := h.below rid n m
      by_cases v : q = p
      · subst v; cases e.symm.trans mc
        exact ⟨q, b, update_self .., (kept x).1, (kept x).2.1.trans y, z.trans_le (kept x).2.2⟩
      · exact ⟨q, c, (update_of_ne v ..).trans mc, x, y, z⟩
    · exact ⟨p, b, update_self .., m⟩
theorem Lined.erase {L : Notes G} {d : Desk G V} {ag dr} (h : Lined N i s L d ag dr) (p) : Lined N i s L (d.erase p) ag dr := by
  unfold Desk.erase
  cases e : d.procs p with
  | none => exact h.mono (List.Subset.refl _) (List.Subset.refl _) (by rw [Option.map_none, ← e]; exact update_eq_self ..)
  | some a => exact h.put e (h.drew p a e).1 rfl (fun v => ⟨v, rfl, le_rfl⟩) (fun _ _ => .inl) h.line
theorem logs_give (hG : G.Ok) (hN : N.Apart) {L : Notes G} {d : Desk G V} {ag dr} (h : Lined N i s L d ag dr) (p x) :
    Logs (runs N i s (d.give i N.form s.1 p x)) L fun y L' => L ⊆ L' ∧ (Hop.Apart opening64 L' → Lined N i s L' y.2 (aged y.1.2 ag) dr) := by
  rw [Desk.give]; split
  swap; · exact ⟨List.Subset.refl _, fun _ => h⟩
  rename_i a e
  rw [runs_bind]
  refine (logs_take (h.drew p a e).1 _ x).bind fun y L' u => ?_
  have h' := h.mono u.1 (List.Subset.refl _) rfl
  rcases y with _ | ⟨w, b⟩
  · exact ⟨u.1, fun _ => h'⟩
  obtain ⟨hb, src, kept⟩ := u.2 _ rfl
  refine ⟨u.1, fun A => ?_⟩
  dsimp only at hb src kept ⊢
  split_ifs with z
  · exact h'.put (b := { b with age := 0 }) e hb src (fun v => ((kept v).1 z).elim) (fun _ _ => .inl) h.line
  refine h'.put (b := { b with age := a.age + 1 }) e hb src (fun v => ⟨z, (kept v).2, Nat.le_succ _⟩) (fun rid n m => ?_) fun rid => ?_
  · simp only [aged] at m; split_ifs at m with v
    exacts [(List.mem_cons.1 m).elim (fun k => .inr ⟨z, v, k ▸ Nat.lt_succ_self _⟩) .inl, .inl m]
  · simp only [aged]; split_ifs with v
    swap; · exact h.line rid
    refine List.nodup_cons.2 ⟨fun m => ?_, h.line rid⟩
    obtain ⟨q, c, mc, x, y, k⟩ := h'.below rid _ m
    cases h'.apart _ _ c mc a e (((h'.drew q c mc).1.source hG hN A hb x z (y.trans v.symm)).trans src)
    cases e.symm.trans mc
    exact lt_irrefl _ k
/-- The order that a bid gives. -/
def Obeys : Command (types G V) ⊕ Bid → Command (types G V) ⊕ Order G V → Prop
  | .inl c, o => o = .inl c
  | .inr (.copy ..), _ => True
  | .inr (.feed p y), o => o = .inr (.feed p y)
  | .inr (.open p _ period seed), o => o = .inr (.copy p p) ∨ ∃ t k parts, o = .inr (.start p t (period + 2 ^ 64 * k, seed) parts)
theorem obeys (pub x) : Leaves (Obeys x) (ordered N pub x) := by
  rcases x with c | ⟨p, task, period, seed⟩ | _ | _
  · exact rfl
  · refine Hop.leaves_bind (P := fun o => Obeys (V := V) (.inr (.open p task period seed)) (.inr o)) ?_ fun _ h => h
    rw [Setting.order]; split
    · refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
      split_ifs
      exacts [.inr ⟨_, _, _, rfl⟩, .inr ⟨_, _, _, rfl⟩, .inl rfl]
    · exact .inl rfl
  · exact trivial
  · exact rfl
/-- The draws after a bid. -/
def drawn : Command (types G V) ⊕ Bid → List (Fin (2 ^ 64) × Dig) → List (Fin (2 ^ 64) × Dig)
  | .inr (.open _ _ period seed), dr => (period, seed) :: dr | _, dr => dr
theorem drawn_sub (x : Command (types G V) ⊕ Bid) (dr) : dr ⊆ drawn x dr := by
  unfold drawn; split
  exacts [List.subset_cons_self .., List.Subset.refl _]
theorem logs_step (hG : G.Ok) (hN : N.Apart) {L : Notes G} {d : Desk G V} {ag dr} (h : Lined N i s L d ag dr) {x o} (ob : Obeys x o)
    (nc : ∀ p p', x ≠ .inr (.copy p p')) (nd : (drawn x dr).Nodup) :
    Logs (runs N i s (d.step i N.form s.1 o)) L fun y L' => L ⊆ L' ∧ (Hop.Apart opening64 L' → Lined N i s L' y.2 (aged y.1.2 ag) (drawn x dr)) := by
  have r := List.Subset.refl L
  rcases x with c | ⟨p, task, period, seed⟩ | _ | ⟨p, y⟩
  · cases ob; cases c <;> exact ⟨r, fun _ => h.mono r (List.Subset.refl _) rfl⟩
  · obtain rfl | ⟨t, k, parts, rfl⟩ := ob
    · refine ⟨r, fun _ => h.mono r (drawn_sub ..) ?_⟩
      dsimp only; split
      exacts [update_eq_self .., rfl]
    rw [Desk.step]; split
    swap; · exact ⟨r, fun _ => h.mono r (drawn_sub ..) rfl⟩
    rename_i ok
    have two : Logs (runs N i s (want (.nonce (period + 2 ^ 64 * k, seed)))) L fun v L₂ => L ⊆ L₂ ∧ ∃ u, Has N L₂ (.draw s.2.2 (period + 2 ^ 64 * k, seed)) u ∧
        Has N L₂ (.nonce u i ((period + 2 ^ 64 * k) % 2 ^ 64)) v := by
      refine (logs_draw s.2.2 (period + 2 ^ 64 * k, seed) L).bind fun u L₁ u₁ => ?_
      refine (logs_nonce u i ((period + 2 ^ 64 * k) % 2 ^ 64) L₁).bind fun v L₂ u₂ => ?_
      exact ⟨List.Subset.trans u₁.1 u₂.1, u, u₁.2.mono u₂.1, u₂.2⟩
    rw [map_eq_pure_bind, runs_bind]
    refine two.bind fun v L₂ u => ⟨u.1, fun _ => ?_⟩
    have h' := h.mono u.1 (List.Subset.refl _) rfl
    have md : (period + 2 ^ 64 * k : ℕ) % 2 ^ 64 = period := by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt period.2
    have fresh (q) (c) (m : c ∈ d.procs q) : c.source ≠ (period + 2 ^ 64 * k, seed) := fun e => by
      obtain ⟨-, x, mx, e₁, e₂⟩ := h.drew q c m
      rw [e] at e₁ e₂
      exact (List.nodup_cons.1 nd).1 ((Prod.ext (Fin.ext (md.symm.trans e₁)) e₂ : (period, seed) = x) ▸ mx)
    have back (q) (b c : Proc G) (m : c ∈ update d.procs p (some b) q) : q = p ∧ c = b ∨ q ≠ p ∧ c ∈ d.procs q := by
      by_cases v : q = p
      · subst v; rw [update_self] at m; cases m; exact .inl ⟨rfl, rfl⟩
      · rw [update_of_ne v] at m; exact .inr ⟨v, m⟩
    refine ⟨fun q c m => ?_, fun q q' c m c' m' w => ?_, fun rid n m => ?_, h.line⟩
    · rcases back q _ c m with ⟨-, rfl⟩ | ⟨-, m⟩
      exacts [⟨⟨ok.2.1.2.2.1, ok.2.2, u.2, fun w => (w rfl).elim⟩, _, .head _, md, rfl⟩,
        let ⟨x, y, z, w⟩ := h'.drew q c m; ⟨x, y, .tail _ z, w⟩]
    · rcases back q _ c m with ⟨x, y⟩ | ⟨-, n⟩ <;> rcases back q' _ c' m' with ⟨x', y'⟩ | ⟨-, n'⟩
      exacts [x.trans x'.symm, (fresh _ _ n' (by rw [← w, y])).elim, (fresh _ _ n (by rw [w, y'])).elim, h.apart _ _ _ n _ n' w]
    · obtain ⟨q, c, mc, z⟩ := h.below rid n m
      exact ⟨q, c, (update_of_ne (fun e => by rw [e, ok.1] at mc; cases mc) ..).trans mc, z⟩
  · exact (nc _ _ rfl).elim
  · cases ob
    rw [Desk.step, runs_bind]
    refine (Logs.grow (Hop.leaves_true _) r).bind fun z L₁ u₁ => ?_
    rw [runs_bind]
    refine (logs_give hG hN (h.mono u₁.1 (List.Subset.refl _) rfl) p z).bind fun w L₂ u₂ => ⟨List.Subset.trans u₁.1 u₂.1, fun A => ?_⟩
    dsimp only; split
    exacts [(u₂.2 A).erase p, u₂.2 A]
end MoulinHelped.Sealed.OnBytes.NoHit
