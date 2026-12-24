import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Shapes
-- A copy of `Glaze.Centred.Game.Proof.Argument.Argues.Steps` at the constants of ML-DSA-87.
/-! # Each step makes allowed uses alone, and keeps the invariants -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {G : Ghost Γ} {id : B32} {run : ℕ}
  {C : Finset (Party Γ.ρ)} {cap : ℕ}

theorem After.same {x r} (h : Sound i k r.2 G) (sz : Sized G) (sh : ∀ t, Shadow s t → Shadow r.2 (track g i k run x r.1 t)) :
    After g i k run x s G r G := ⟨h, sz, .refl .., .inl rfl, sh⟩
theorem face_eq {p p' : Round Γ} (f : face p' = face p) : p'.set = p.set ∧ p'.order = p.order ∧ p'.own = p.own ∧ p'.lines = p.lines ∧
    p'.seed = p.seed ∧ p'.lam = p.lam ∧ p'.links = p.links ∧ (p'.step = 1 ↔ p.step = 1) := by simpa [face] using f
/-- What holds after one of the steps 3 to 7. -/
def Turned (g : Fixed Γ) (k : Public) (i : Party Γ.ρ) (x : In₂ Γ) (s : State₂ Γ) (G : Ghost Γ) (r : Said₂ Γ × State₂ Γ) : Prop :=
  Sound i k r.2 G ∧ ∀ t, Shadow s t → Shadow r.2 (t.1, Hop.eval (asMoves g) (follow k t.2 x r.1))
theorem turned {x y p p'} (h : Sound i k s G) (e : s.2 id = some p) (low : 2 ≤ p.step) (high : p.step ≠ 7) (up : 2 ≤ p'.step)
    (same : p'.set = p.set ∧ p'.order = p.order ∧ p'.own = p.own ∧ p'.lines = p.lines)
    (f : ∀ (t : State₂ Γ) q, t.2 id = some q → face q = face p → ∃ q', Hop.eval (asMoves g) (follow k t.2 x y) = update t.2 id (some q') ∧
      q'.seed = p'.seed ∧ q'.lam = p'.lam ∧ q'.links = p'.links ∧ (q'.set, q'.order, q'.own, q'.lines, q'.step) = (q.set, q.order, q.own, q.lines, q.step)) :
    Turned g k i x s G (y, s.1, update s.2 id (some p')) := by
  refine ⟨h.turn e (Grows.refl none G).toRises rfl rfl same.1 same.2.1 (by omega) high (by omega)
    (same.1 ▸ same.2.2.2 ▸ (h.round id p e).2.2.2 low), fun t ht => ?_⟩
  obtain ⟨q, e', fq⟩ := ht.of e (by omega)
  obtain ⟨q', e₁, e₂, e₃, e₄, e₅⟩ := f t q e' fq
  rw [e₁]
  refine ht.turn (fun id' n => update_of_ne n ..) ?_ fun x b ct n c os => h.unproved e high
  obtain ⟨f₁, f₂, f₃, f₄, -, -, -, f₈⟩ := face_eq fq
  simp only [Prod.mk.injEq] at e₅
  have : (p'.step = 1) = (p.step = 1) := propext (by omega)
  simp [Option.filter_some, show 1 ≤ p'.step by omega, face, *]
theorem pool_turns (h : Sound i k s G) (x : In₂ Γ) (hx : (∃ y, x = .pool3 id y) ∨ (∃ y, x = .pool4 id y) ∨ (∃ y, x = .pool5 id y) ∨
    (∃ y, x = .pool6 id y) ∨ ∃ y, x = .pool7 id y) : Quiet (Turned g k i x s G) (poolAt g i id x s) := by
  have still : Turned g k i x s G (.inner .refused, s) := ⟨h, fun t ht => by
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ := hx <;> exact ht⟩
  unfold poolAt
  cases e : s.2 id with
  | none => exact still
  | some p =>
    have keep (t : State₂ Γ) (q) (e : t.2 id = some q) : t.2 = update t.2 id (some q) := by rw [← e, update_eq_self]
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ := hx <;>
      simp only [Option.elim_some, Round.next, via_bind, via_members, via_ora₂, members_pure, pure_bind, via_pure, via_ite, via_each,
        each_pure, via_sample] <;> split <;> try exact still
    all_goals rename_i m
    · refine turned h e (by omega) (by omega) (by simp) ⟨rfl, rfl, rfl, rfl⟩ fun t q e' f => ?_
      simp only [follow, e', Option.elim_some, eval_bind, move₂, eval_call, asMoves, eval_pure, Option.map_some]
      obtain ⟨f₁, f₂, -, f₄, -, -, f₇, -⟩ := face_eq f
      exact ⟨_, rfl, by rw [f₁, f₂, f₄, h.key], by rw [f₁, f₂, f₄, h.key], f₇, rfl⟩
    · refine turned h e (by omega) (by omega) (by simp) ⟨rfl, rfl, rfl, rfl⟩ fun t q e' f => ?_
      simp only [follow, e', eval_pure, Option.map_some]
      obtain ⟨-, -, -, -, f₅, f₆, -⟩ := face_eq f
      exact ⟨_, rfl, by simp only [f₅, f₆, and_self]⟩
    · refine Quiet.map (P := fun r => ∃ a b c, r = some (.commit c, { p with step := 5, share := a, salt := b, commit := c }))
        (Quiet.draw fun _ _ => ⟨_, _, _, rfl⟩) ?_
      rintro _ ⟨a, b, c, rfl⟩
      exact turned h e (by omega) (by omega) (by simp) ⟨rfl, rfl, rfl, rfl⟩ fun t q e' f =>
        ⟨q, keep t q e', by simp only [face_eq f, and_self]⟩
    · exact turned h e (by omega) (by omega) (by simp) ⟨rfl, rfl, rfl, rfl⟩ fun t q e' f =>
        ⟨q, keep t q e', by simp only [face_eq f, and_self]⟩
    · exact turned h e (by omega) (by omega) (by dsimp only; split <;> omega) ⟨rfl, rfl, rfl, rfl⟩ fun t q e' f =>
        ⟨q, keep t q e', by simp only [face_eq f, and_self]⟩
/-- The inputs on which a step may call coins or board. -/
def Special : Command (types Γ) ⊕ In₂ Γ → Prop
  | .inr (.pool1 ..) | .inr (.pool2 ..) | .inr (.prove ..) | .inr (.answer ..) => True
  | _ => False
theorem calm (h : Sound i k s G) (sz : Sized G) {x} (hx : ¬ Special x) :
    Quiet (fun r => After g i k run x s G r G) (stepAt g i run x s) := by
  rw [step_eq]
  rcases x with t | x
  · exact (plain_command h t).map fun r hr => .same hr.1 sz hr.2
  cases x <;> try exact (hx trivial).elim
  · exact (pool_turns h _ (.inl ⟨_, rfl⟩)).mono fun r hr => .same hr.1 sz hr.2
  · exact (pool_turns h _ (.inr (.inl ⟨_, rfl⟩))).mono fun r hr => .same hr.1 sz hr.2
  · exact (pool_turns h _ (.inr (.inr (.inl ⟨_, rfl⟩)))).mono fun r hr => .same hr.1 sz hr.2
  · exact (pool_turns h _ (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))).mono fun r hr => .same hr.1 sz hr.2
  · exact (pool_turns h _ (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))).bind fun r hr => (plain_ready hr.1).map fun r' hr' =>
      .same hr'.1 sz fun t ht => hr'.2 t (hr.2 t ht)
  · exact (plain_commit h _).map fun r hr => .same hr.1 sz hr.2
  · exact (plain_reveal h _ _ _).map fun r hr => .same hr.1 sz hr.2
  · exact (plain_score h _ _).map fun r hr => .same hr.1 sz hr.2

theorem entries_shape {v : Vault Γ} {S B} {d : Draws Γ B} (hd : d ∈ (entries i v S B).support) (n) :
    (d n).1.κ = Γ.Δ.shape B.row (Γ.Δ.rest v.key S i) := by
  have : d n ∈ (listed (Γ.Δ.shape B.row (Γ.Δ.rest v.key S i))).support := by
    rw [PMF.mem_support_iff, entries, each_apply] at hd
    exact prod_ne_zero_iff.1 hd n (mem_univ _)
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 this
  obtain ⟨j, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨j', -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  rw [(PMF.mem_support_pure_iff ..).1 h]
theorem step_join (hK : ∀ r, 5 ≤ (Γ.row r).K) (hi : i ∉ C) (h : Sound i k s G) (sz : Sized G) {S B} (room : Room cap i (.inr (.pool1 id S B)) G.2) :
    Wp (Ready C cap i) (Goes C i) (stepAt g i run (.inr (.pool1 id S B)) s) G (After g i k run (.inr (.pool1 id S B)) s G) := by
  have refused (t) (ht : Shadow s t) : track g i k run (.inr (.pool1 id S B)) (.inner .refused) t = t := by
    have : ledgerAt g k i run (.inr (.join id S B)) (.inner .refused) t = t.1.2.1 := by
      rw [ht.ledgerAt, control, ht.ledger]; split <;> rfl
    exact congrArg (fun l => ((t.1.1, l, t.1.2.2), t.2)) this
  by_cases m : s.1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row
  swap; · rw [join_still m]; exact After.same h sz fun t ht => (refused t ht).symm ▸ ht
  rw [join_form m]
  obtain ⟨z, n⟩ := G
  refine ⟨trivial, fun c ⟨z', n'⟩ ⟨hc, e⟩ => ?_⟩
  obtain rfl : n' = n := e
  obtain ⟨gr, sz'⟩ := coins_grow (x := ⟨.take id S B, rfl⟩) hc sz
  have h' := h.grow gr.toRises (fun id x => gr.took _ _ (h.committed id x)) h.proved
  rcases c with _ | c
  · exact ⟨h', sz', gr, .inl rfl, fun t ht => (refused t ht).symm ▸ ht⟩
  obtain ⟨new, tk, rfl⟩ := took hc
  have none : s.2 id = none := Option.eq_none_iff_forall_ne_some.2 fun p e => new (h.round id p e).1
  have put {p : Round Γ} {l v G} (h : Sound i k ((s.1.1, l, v), s.2) G) (a : Took G.1 id i ∧ p.order = orderAt G.1 id ∧
      (1 ≤ p.step → (id, i) ∈ G.2.committed ∧ G.2.size id = some (orderAt G.1 id).shape) ∧ p.step ≤ 1) :
      Sound i k ((s.1.1, l, v), update s.2 id (some p)) G := by
    refine ⟨h.key, fun id' q e => ?_, fun id' x e => ?_, h.committed, h.proved⟩ <;> by_cases e' : id' = id
    · subst e'; obtain rfl : p = q := by simpa using e
      exact ⟨a.1, a.2.1, a.2.2.1, fun l => by omega⟩
    · exact h.round id' q (by simpa [update_of_ne e'] using e)
    · subst e'; obtain ⟨q, e₁, -⟩ := h.held id' x e; cases none.symm.trans e₁
    · simpa [update_of_ne e'] using h.held id' x e
  intro d hd
  show Wp _ _ (if _ then _ else _) _ _
  split
  swap
  · refine ⟨put h' ⟨tk, rfl, nofun, Nat.zero_le _⟩, sz', gr, .inl rfl, fun t ht => ?_⟩
    rw [refused t ht]
    refine ht.turn (fun _ _ => rfl) ?_ fun x _ _ _ _ _ e => by cases m.1.symm.trans e
    rw [ht.rounds id, none]; rfl
  have fresh : (id, i) ∉ n'.committed := fun x => new (h.committed id x)
  have κ (j) (hj : j < (orderAt z' id).size) (p) : (filled (d.leaves p) j).1.κ = Γ.Δ.shape (orderAt z' id).row (Γ.Δ.rest s.1.2.2.key S i) := by
    simp only [filled, Draws.leaves, Draws.at, dif_pos hj, Option.map_some, Option.getD_some]; exact entries_shape hd _
  refine ⟨⟨tk, hi, fresh, (room _ _ _ rfl).1, hK _, sz'.small id, (room _ _ _ rfl).2 fresh, fun B' e => (sz'.size id B' e).2.symm,
    fun j hj => (κ j hj _).trans (κ 0 (Nat.zero_lt_of_lt hj) _).symm⟩, fun root G' e a _ b _ => ?_⟩
  subst e
  obtain ⟨sz'', keep⟩ := sz'.sizing (id := id) (n' := n'.after (.commit id i (orderAt z' id).shape (filled (d.leaves (opened g i s.1.2.2.pair id S (orderAt z' id) c))))) tk.ne rfl
  have gr' : Grows (some i) (z', n') (z', n'.after (.commit id i (orderAt z' id).shape (filled (d.leaves (opened g i s.1.2.2.pair id S (orderAt z' id) c))))) :=
    ⟨⟨fun _ h => ⟨h, rfl⟩, fun _ _ h => h, keep, Set.subset_insert .., subset_rfl⟩, fun l hl =>
      ⟨fun id' x => x.resolve_left fun e => hl (by rw [(Prod.mk.inj e).2]), fun _ _ h => h, fun _ h => h⟩⟩
  have own (id') (x : (id', i) ∈ insert (id, i) n'.committed) : Took z' id' i := x.elim (fun e => (Prod.mk.inj e).1 ▸ tk) (h'.committed id')
  refine ⟨?_, sz'', gr.trans gr', .inr ⟨id, S, _, rfl, fresh, Set.mem_insert .., rfl⟩, fun t ht => ?_⟩
  · refine (put (p := entered g i id (opened g i s.1.2.2.pair id S (orderAt z' id) c) root (a, b)) (h'.grow gr'.toRises own h'.proved)
      ⟨tk, rfl, fun _ => ⟨Set.mem_insert .., update_self ..⟩, le_rfl⟩).holds (id := id) (Grows.refl .none _).toRises own
      ⟨_, update_self .., rfl, rfl, le_rfl, fun x => (x rfl).elim, fun _ => ⟨fun x => (x rfl).elim, nofun⟩⟩ fun id' j x => ?_
    split
    · subst id'; obtain ⟨y, e, -⟩ := h.proved id j x; cases m.1.symm.trans e
    · exact x
  · have l : ledgerAt g k i run (.inr (.join id S (orderAt z' id))) (.line (entered g i id (opened g i s.1.2.2.pair id S (orderAt z' id) c) root (a, b)).own) t
        = (holds s id { set := S, order := orderAt z' id } s.1.2.2).1.2.1 := by rw [ht.ledgerAt, control, if_pos m]; rfl
    refine (congrArg (fun l => Shadow _ ((t.1.1, l, t.1.2.2), _)) l).mpr ?_
    refine Shadow.plain (s := (s.1, update s.2 id (some _))) (t := (t.1, update t.2 id (some _))) (x := { set := S, order := orderAt z' id })
      (ht.turn (fun id' n => update_of_ne n ..) (by rw [update_self]; rfl) fun x _ _ _ _ _ e => ?_) nofun
    cases m.1.symm.trans e
theorem step_list (hK : ∀ r, 5 ≤ (Γ.row r).K) (h : Sound i k s G) (sz : Sized G) (lines) :
    Wp (Ready C cap i) (Goes C i) (stepAt g i run (.inr (.pool2 id lines)) s) G (After g i k run (.inr (.pool2 id lines)) s G) := by
  by_cases m : ∃ p, s.2 id = some p ∧ p.step = 1 ∧ lines i = p.own
  swap; · rw [list_still fun p e n => m ⟨p, e, n⟩]; exact After.same h sz fun t ht => ht
  obtain ⟨p, e, m⟩ := m
  rw [list_form e m]
  refine (Wp.each (I := fun j G' => G'.1 = G.1 ∧ Sized G' ∧ Grows (some i) G G' ∧ G'.2.committed = G.2.committed ∧ G'.2.proved = G.2.proved ∧
    G'.2.count = G.2.count ∧ ∀ l ∈ p.set, l.val < j → (id, l, (lines l).1) ∈ G'.2.accepted) (fun l G' ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ => ?loop)
    ⟨rfl, sz, .refl .., rfl, rfl, rfl, nofun⟩).bind fun _ G' ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ => ?rest
  case loop =>
    split
    · refine ⟨⟨hK _, a₂.small id, fun B e => (a₂.size id B e).2.symm⟩, fun _ G'' e' => ?_⟩
      subst e'
      obtain ⟨sz', keep⟩ := a₂.sizing (id := id) (n' := G'.2.after (.accept (id, l, (lines l).1) (orderAt G'.1 id).shape))
        (a₁ ▸ (h.round id p e).1.ne) rfl
      refine ⟨a₁, sz', a₃.trans ⟨⟨fun _ h => ⟨h, rfl⟩, fun _ _ h => h, keep, subset_rfl, Set.subset_insert ..⟩,
        fun _ _ => ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩⟩, a₄, a₅, a₆, fun l' hl lt => ?_⟩
      by_cases e' : l' = l
      · exact .inl (by rw [e'])
      · exact .inr (a₇ l' hl (by have := Fin.val_ne_of_ne e'; omega))
    · refine ⟨a₁, a₂, a₃, a₄, a₅, a₆, fun l' hl lt => a₇ l' hl ?_⟩
      have : l'.val ≠ l.val := Fin.val_ne_of_ne fun e' => ‹¬ _› (e' ▸ hl)
      omega
  case rest =>
    refine ⟨h.turn e a₃.toRises a₄ a₅ rfl rfl m.1.ge (by omega) (by simp) fun l hl => a₇ l hl l.2, a₂, a₃, .inl a₆, fun t ht => ?_⟩
    obtain ⟨q, e', f⟩ := ht.of e m.1.ge
    refine ht.turn (fun id' n => update_of_ne n ..) ?_ fun x b ct n c os => h.unproved e (by omega)
    show (update t.2 id _ id).map face = _
    simp [e', face, face_eq f]
theorem step_prove (tame : g.Tame) (h : Sound i k s G) (sz : Sized G) (b n os) :
    Wp (Ready C cap i) (Goes C i) (stepAt g i run (.inr (.prove id b n os)) s) G (After g i k run (.inr (.prove id b n os)) s G) := by
  obtain ⟨x, p, ct, c, m⟩ | ⟨s', e, m⟩ := prove_cases (g := g) (run := run) (id := id) h b n os
  swap; · rw [e]; exact After.same m.1 sz m.2
  rw [prove_form m]
  obtain ⟨picks, o, st, pk, -⟩ := m.stage
  obtain ⟨q, e₁, -, -, e₄, -, e₆⟩ := h.held id x m.held
  obtain rfl := Option.some_inj.1 (m.round.symm.trans e₁)
  have nd : p.order.number b n / ((G.2.size id).getD 0).K = b := by
    rw [((h.round id p e₁).2.2.1 e₄).2, ← (h.round id p e₁).2.1]
    exact number_div b (m.order ▸ ((e₆ b).2 ct picks o st n c pk).1)
  refine ⟨⟨((h.round id p e₁).2.2.1 e₄).1, fun y => ?_, tame _ _ _, ((e₆ b).2 ct picks o st n c pk).2⟩, fun ok G' e => ?_⟩
  · obtain ⟨x', e', sp⟩ := h.proved id _ y
    obtain rfl := Option.some_inj.1 (m.held.symm.trans e')
    rw [claimAt, nd, st] at sp; exact sp
  subst e
  have gr : Grows (some i) G (G.1, { G.2 with proved := insert (id, i, p.order.number b n / ((G.2.size id).getD 0).K) G.2.proved }) :=
    ⟨⟨fun _ h => ⟨h, rfl⟩, fun _ _ h => h, fun _ _ h => h, subset_rfl, subset_rfl⟩, fun l hl =>
      ⟨fun _ h => h, fun id' j y => y.resolve_left fun e => hl (by rw [(Prod.mk.inj (Prod.mk.inj e).2).1]), fun _ h => h⟩⟩
  have snd (y) (hy : Spent y) := h.staged (b := b) (y := y) (v := s.1.2.2) m.held gr.toRises rfl (.inl (by simp [st]))
    (fun _ _ _ e => (e ▸ hy).elim) (.inr ⟨hy, by rw [nd]⟩)
  cases ok
  · refine ⟨snd _ trivial, ⟨sz.small, sz.size⟩, gr, .inl rfl, fun t ht => ?_⟩
    have l : ledgerAt g k i run (.inr (.prove id b n os)) (.inner .refused) t = s.1.2.1.staged id x b .used := by rw [ht.ledgerAt, m.code]; rfl
    exact (congrArg (fun l => Shadow _ ((t.1.1, l, t.1.2.2), _)) l).mpr (ht.staged m.held nofun)
  · refine ⟨snd _ trivial, ⟨sz.small, sz.size⟩, gr, .inl rfl, fun t ht => ?_⟩
    have l : ledgerAt g k i run (.inr (.prove id b n os)) (.proved (.proved ct n c (os i)) ((p.coins (p.order.number b n)).link p.lam)) t =
      s.1.2.1.staged id x b (.proved ct n c os) := by rw [ht.ledgerAt, m.code]; rfl
    refine (congrArg (fun l => Shadow _ ((t.1.1, l, t.1.2.2), _)) l).mpr ?_
    obtain ⟨q, e', f⟩ := ht.of e₁ e₄
    refine ht.holds (r := update t.2 id ((t.2 id).map _)) (fun id' => ?_) fun id' y b' ct' n' c' os' p₁ p₂ a₁ a₂ a₃ a₄ => ?_
    all_goals by_cases e'' : id' = id
    · subst e''; rw [update_self, e']; rfl
    · rw [update_of_ne e'']
    · subst e''
      obtain rfl := Option.some_inj.1 (e₁.symm.trans a₃)
      rw [update_self, e', Option.map_some, Option.some_inj] at a₄
      subst a₄
      have o : q.order = p.order := (face_eq f).2.1
      by_cases w : p.order.number b' n' = p.order.number b n
      · funext j; simp [o, w, Coin.link]
      · simp only [update_of_ne (show q.order.number b' n' ≠ q.order.number b n from o ▸ w)]
        obtain rfl : _ = y := by simpa [holds] using a₁
        refine ht.link id' x b' ct' n' c' os' p q m.held ?_ e₁ e'
        by_cases w' : b' = b
        · subst w'; simp only [update_self, Stage.proved.injEq] at a₂; exact (w (by rw [a₂.2.1])).elim
        · simpa [update_of_ne w'] using a₂
    · exact ht.link id' y b' ct' n' c' os' p₁ p₂ (by simpa [holds, update_of_ne e''] using a₁) a₂ a₃ (by simpa [update_of_ne e''] using a₄)
theorem step_answer (tame : g.Tame) (h : Sound i k s G) (sz : Sized G) (b replies) :
    Wp (Ready C cap i) (Goes C i) (stepAt g i run (.inr (.answer id b replies)) s) G (After g i k run (.inr (.answer id b replies)) s G) := by
  by_cases m : ∃ x ct n c os, s.1.2.1.pools id = some x ∧ x.stage b = .proved ct n c os
  swap
  · have m' := fun x ct n c os e st => m ⟨x, ct, n, c, os, e, st⟩
    rw [answer_still m']; exact After.same h sz (plain_still h (answer_code m' _)).2
  obtain ⟨x, ct, n, c, os, e, st⟩ := m
  obtain ⟨p, e₁, e₂, e₃, e₄, e₅, e₆⟩ := h.held id x e
  obtain ⟨z, hz⟩ := answer_form (g := g) (i := i) (run := run) e e₁ e₃ st
  obtain ⟨r₁, -, r₃, r₄⟩ := h.round id p e₁
  rw [hz]
  refine (Wp.each (I := fun _ G' => G' = G) (fun l G' e' => ?_) rfl).bind fun ok G' e' => ?_ <;> subst e'
  · split
    · unfold checking
      cases received i s id b replies l
      · rfl
      · exact ⟨⟨r₁, (r₃ e₄).2, r₄ (by rw [e₅ ((e₆ b).1 (by simp [st])).1]; norm_num) l (e₂ ▸ mem_of_mem_erase ‹_›), tame _ _ _⟩,
          fun _ _ e => e⟩
    · rfl
  · refine After.same (h.staged e (Grows.refl none _).toRises rfl (.inl (by simp [st])) nofun (.inr ⟨trivial, Set.subset_insert ..⟩)) sz
      fun t ht => ?_
    have l (y) : ledgerAt g k i run (.inr (.answer id b)) y t = s.1.2.1.staged id x b .used := by
      simp only [ht.ledgerAt, control, e, st, eval_bind]; split <;> rfl
    exact (congrArg (fun l => Shadow _ ((t.1.1, l, t.1.2.2), _)) (l _)).mpr (ht.staged e nofun)
/-- **Each step makes allowed uses alone, and keeps the invariants.** -/
theorem steps (hK : ∀ r, 5 ≤ (Γ.row r).K) (tame : g.Tame) (hi : i ∉ C) (h : Sound i k s G) (sz : Sized G) {x} (room : Room cap i x G.2) :
    Wp (Ready C cap i) (Goes C i) (stepAt g i run x s) G (After g i k run x s G) := by
  by_cases hx : Special x
  swap; · exact Wp.quiet (calm h sz hx) fun _ h => h
  rcases x with t | x; · exact hx.elim
  cases x <;> try exact hx.elim
  exacts [step_join hK hi h sz room, step_list hK h sz _, step_prove tame h sz _ _ _, step_answer tame h sz _ _]

end Glaze.Game.Argument.Host
