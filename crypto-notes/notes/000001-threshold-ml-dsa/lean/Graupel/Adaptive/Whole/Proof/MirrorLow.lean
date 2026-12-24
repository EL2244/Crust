import Graupel.Adaptive.Whole.Proof.MirrorLowBase
/-! # Each request keeps the invariant of the state below front -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory At Live Content Fixed Seeds Handle handle Grows Step at'_inj at'_kind at'_data pair plain)
variable {E : Evaluator}
namespace World
variable {G : World E} {l : List (HashInput E)} {A : Set (Digest × Attempt)} {m m' : Memory E} {γ γ' : Gate.Record}
/-- The invariant after the request x. -/
abbrev Kept (G : World E) (l : List (HashInput E)) (A : Set (Digest × Attempt)) (m : Memory E) (γ : Gate.Record) (x : Wide.Call E) : Prop := G.Low l A (G.ask m γ x).2.1 (G.ask m γ x).2.2
theorem put_asked {j B a y} (e : y.asked = (m.tries j B a).asked) (k B' a') : ((m.put j B a y).tries k B' a').asked = (m.tries k B' a').asked := by
  rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact e, rfl]
theorem upd_opener {k o} (n : G.Item m k o) (k') : ∀ o' ∈ update m.opener k (some o) k', o' ∈ m.opener k' ∨ G.Item m k' o' := fun o' u => by
  by_cases c : k' = k
  · subst c; obtain rfl : o = o' := by simpa using u
    exact .inr n
  · exact .inl (by rwa [update_of_ne c] at u)
theorem upd_opened {f : Handle → Bool} {k k'} (n : k' ≠ k) (o : update f k true k') : f k' := by rwa [update_of_ne n] at o
variable (h : G.Low l A m γ) (ap : Apart G.F l)
include h
theorem Low.idle {x} (e : (G.ask m γ x).2 = (m, γ)) : G.Kept l A m γ x := by unfold Kept; rw [e]; exact h
/-- A step that changes no view that was taken and opens nothing. -/
theorem Low.plain (s : Step G.P m m') (same : ∀ j B a, (m'.tries j B a).asked = (m.tries j B a).asked) (o : m'.opened = m.opened) :
    (∀ j B a, ∀ w ∈ (m'.tries j B a).asked, w ∈ (m.tries j B a).asked ∨
      HasView G.P l w.1 ∧ w.1.μ = G.D.mu G.P.T.pk w.2 ∧ (B.rid G.P, a) ∈ A) ∧
    ∀ j B a W, took m' j B a = some W → ∀ u ∈ m'.at' j B a, m'.opened u.2.1 →
      (took m j B a = some W ∧ m.opened u.2.1) ∨ (γ'.freed (W.view G.P) j a).isSome :=
  ⟨fun j B a _ u => .inl (same j B a ▸ u), fun j B a W t u _ q => .inl ⟨by rw [took, ← same]; exact t, o ▸ q⟩⟩
theorem keeps_reveal (j s L) : G.Kept l A m γ (.reveal j s L) := by
  have st := G.ask_step m γ (.reveal j s L)
  unfold Kept ask at *; rw [ans_reveal] at st ⊢
  split at st
  · rename_i y e; split at st
    · rename_i k q
      split_ifs at st ⊢
      · exact h.of st h.flags (opener := upd_opener (.inl ⟨j, s, y, e, q, rfl⟩))
          (frees := fun _ _ _ _ t _ u o => .inl ⟨t, upd_opened (at'_kind u q) o⟩)
      · exact h
    · exact h
  · exact h
theorem keeps_bare (j s) : G.Kept l A m γ (.bare j s) := by
  have st := G.ask_step m γ (.bare j s)
  unfold Kept ask at *; rw [ans_bare] at st ⊢
  split at st
  · rename_i y k e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e, k, q, rfl, rfl⟩ := e
    split_ifs at st ⊢
    · exact h.of st h.flags (opener := upd_opener (.inl ⟨j, s, y, e, q, rfl⟩))
        (frees := fun _ _ _ _ t _ u o => .inl ⟨t, upd_opened (at'_kind u q) o⟩)
    · exact h
  · exact h
theorem keeps_toss (j s o) : G.Kept l A m γ (.toss j s o) := by
  by_cases c : ∃ t no own L, m.slot j s = some ⟨t, no, own, some L, none⟩ ∧ m.Free j
  · obtain ⟨t, no, own, L, e, f⟩ := c
    have st := G.ask_step m γ (.toss j s o)
    unfold Kept ask at *; rw [ans_toss _ _ _ _ _ _ _ _ e f] at st ⊢
    cases q : G.D.tossed G.P t L o <;> rw [q] at st
    exacts [h, h.of st h.flags]
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, _, _, _, ‹_›, f⟩]; rfl
    · rfl
theorem keeps_bind (j s) (p : G.Pre l A m (.bind j s)) : G.Kept l A m γ (.bind j s) := by
  have st := G.ask_step m γ (.bind j s)
  unfold Kept ask at *; rw [ans_bind] at st ⊢
  cases e : (m.slot j s).bind (·.B) with
  | none => exact h
  | some B =>
    simp only [e, Option.elim] at st ⊢
    split_ifs at st ⊢
    · obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      refine h.of st h.flags (bound := fun k B' u => ?_)
      by_cases c : k = j ∧ B' = B
      · exact .inr (c.2 ▸ p y e1 B e2)
      · by_cases c' : k = j
        · subst c'; exact .inl (by simpa [update_of_ne fun e => c ⟨rfl, e⟩] using u)
        · exact .inl (by simpa [update_of_ne c'] using u)
    · exact h
theorem keeps_fix (j B) (a : Attempt) : G.Kept l A m γ (.fix j B a) := by
  by_cases c : ∃ s y b, ∃ k : Handle, m.bound j B = some s ∧ m.slot j s = some y ∧ B.blocks[a.val / 7]? = some b ∧
      handle (some a.position) (y.no + a / 7) = some k ∧ m.Free j ∧ (m.tries j B a).fixed = none
  · obtain ⟨s, y, b, k, e1, e2, e3, e4, f, n⟩ := c
    have st := G.ask_step m γ (.fix j B a)
    unfold Kept ask at *; rw [ans_fix _ _ _ _ _ _ _ _ e1 e2 e3 e4 f n] at st ⊢
    have := h.plain (γ' := γ) st (put_asked rfl) rfl
    exact h.of st h.flags (asked := this.1) (frees := this.2)
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; split
    · rename_i u e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨s, e1, y, e2, b, e3, k, e4, rfl⟩ := e
      rw [if_neg fun f => c ⟨s, y, b, k, e1, e2, e3, e4, f⟩]; rfl
    · rfl
theorem keeps_ask (j B x I msg) (p : G.Pre l A m (.ask j B x I msg)) : G.Kept l A m γ (.ask j B x I msg) := by
  by_cases c : m.Free j ∧ I.Nonempty ∧ ∀ a ∈ I, (m.tries j B a).asked = none ∧ On (· ∈ B.t.signers) (x a).2 ∧
      ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2
  · have st := G.ask_step m γ (.ask j B x I msg)
    unfold Kept ask at *; rw [ans_ask _ _ _ _ _ _ _ _ _ _ c] at st ⊢
    generalize hμ : G.D.mu G.P.T.pk msg = μ at st ⊢
    change Step G.P m (m.many j B I fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) }) at st
    show G.Low l A (m.many j B I fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) }) γ
    refine h.of st h.flags (asked := fun k B' a w u => ?_) (frees := fun k B' a W q u e o => .inl ⟨?_, o⟩)
    · rw [Memory.many_tries] at u; split_ifs at u with d
      · obtain ⟨rfl, rfl, d⟩ := d; obtain rfl := Option.some.inj u; exact .inr ⟨hμ ▸ p.1, hμ.symm, p.2 a d⟩
      · exact .inl u
    · unfold took at q ⊢; rw [Memory.many_tries] at q; split_ifs at q with d
      · obtain ⟨rfl, rfl, d⟩ := d
        have e : m.at' k B' a = some u := (Wide.at'_many (by exact fun _ => rfl)).symm.trans e
        rcases h.good.seals.w e o with v | v
        · cases z : m.settled B' a with
          | none => simp [z] at v
          | some H =>
            obtain ⟨-, -, -, -, W', -, -, all⟩ := h.good.pads.settled z
            simpa [(c.2.2 a d).1] using all k (by simpa [z] using v)
        · exact absurd v c.1.2
      · exact q
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; rw [if_neg c]; rfl
theorem keeps_steer (j B a o) : G.Kept l A m γ (.steer j B a o) := by
  by_cases c : ∃ u k own W msg, m.at' j B a = some (u, k, own) ∧ (m.tries j B a).asked = some (W, msg) ∧
      m.Free j ∧ (m.tries j B a).sent ∧ (m.tries j B a).steered = none
  · obtain ⟨u, k, own, W, msg, e1, e2, g⟩ := c
    obtain ⟨rfl, -, -, ⟨u', e3, e4⟩, -⟩ := h.good.chain.asked e2
    obtain rfl : (u, k, own) = u' := Option.some.inj (e1.symm.trans e3)
    obtain ⟨d1, d2, d3, -⟩ := at'_data e1
    have r : (m.opener k).getD (G.D.opW u.j u.s (u.B.rid G.P) u.a) = G.D.opW j u.s (W.rid G.P) a := by
      cases q : m.opener k
      · exact congrArg₂ (fun (p : Party × Attempt) B => G.D.opW p.1 u.s (Fixed.rid G.P B) p.2) (Prod.ext d1 d3 : (_, _) = (j, a)) d2
      · exact h.opener _ _ _ _ e1 _ q
    have st := G.ask_step m γ (.steer j W.toFixed a o)
    obtain ⟨m₁, z, e⟩ := ans_steer G.D G.κ G.P m γ j a o e1 e2 g e4 r
    have it := upd_opener (G := G) (.inr ⟨j, _, a, _, e1, rfl, rfl⟩)
    have pk {m₂ : Memory E} (c : m₂.tries = m.tries) {p r'} (q : G.D.steered G.P j W a o r' = some p) (k B' a') :
        ∀ v ∈ ((m₂.put j W.toFixed a { m.tries j W.toFixed a with steered := some (o, p) }).tries k B' a').steered,
          v ∈ (m.tries k B' a').steered ∨ ∃ w ∈ (m.tries k B' a').asked, ∃ r, G.D.steered G.P k w.1 a' v.1 r = some v.2 := fun v u => by
      rw [Memory.put_tries, c] at u; split_ifs at u with d
      · obtain ⟨rfl, rfl, rfl⟩ := d; cases u; exact .inr ⟨_, e2, _, q⟩
      · exact .inl u
    unfold Kept ask at *; rw [e] at st ⊢
    cases q : G.D.steered G.P j W a o (G.D.opW j u.s (W.rid G.P) a) <;> rw [q] at st <;> rcases z with rfl | rfl
    · exact h
    · exact h.of st h.flags (opener := it)
    · have := h.plain (γ' := γ) st (put_asked rfl) rfl
      exact h.of st h.flags (asked := this.1) (frees := this.2) (picked := pk rfl q)
    · have := h.plain (γ' := γ) st (put_asked (m := { m with opener := update m.opener k (some (G.D.opW j u.s (W.rid G.P) a)) }) rfl) rfl
      exact h.of st h.flags (asked := this.1) (frees := this.2) (opener := it) (picked := pk rfl q)
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, _, _, _, _, ‹_›, ‹_›, f⟩]; rfl
    · rfl
theorem keeps_mark (i) : G.Kept l A m γ (.mark i) := by
  by_cases c : m.Free i ∧ #m.book.marked + 1 < G.P.n
  · have st := G.ask_step m γ (.mark i)
    unfold Kept ask at *; rw [ans_mark _ _ _ _ _ _ c] at st ⊢
    exact h.of st h.flags (shown := fun k u => ⟨mem_insert_of_mem u.1, fun e => c.1.2 (Option.some.inj e ▸ u.1)⟩)
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; rw [if_neg c]; rfl
theorem keeps_finish : G.Kept l A m γ .finish := by
  by_cases c : ∃ i, m.falling = some i ∧ m.Bare i ∧ ∀ x ∈ m.book.seen, i ∉ m.book.honest Wide.Input.set x
  · obtain ⟨i, e, g⟩ := c
    have st := G.ask_step m γ .finish
    unfold Kept ask at *; rw [ans_finish _ _ _ _ _ e g h.keys] at st ⊢
    refine h.of st h.flags (shown := fun k u => ⟨u.1, nofun⟩) (keys := fun p k u => ?_)
    dsimp only at u; split_ifs at u with d d'
    · cases u; obtain ⟨rfl, d⟩ := d; exact .inr (by rw [min_eq_left d, max_eq_right d])
    · cases u; obtain ⟨rfl, d⟩ := d'; exact .inr (by rw [min_eq_right d, max_eq_left d])
    · exact .inl u
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, ‹_›, f⟩]; rfl
    · rfl
omit h in
theorem note_cases (m : Memory E) (B a H μ l') : note G.κ G.P m B a H μ l' = m ∨
    (∀ k ∈ H, ∃ y ∈ m.live k B a, Wide.frees G.P G.κ y l') ∧ note G.κ G.P m B a H μ l' = { m with freed := μ :: m.freed } := by
  unfold note Wide.Code.note; split_ifs with c
  exacts [.inr ⟨c, rfl⟩, .inl rfl]
theorem keeps_sync (j B a k) : G.Kept l A m γ (.sync j B a k) := by
  have st := G.ask_step m γ (.sync j B a k)
  unfold Kept ask at *; rw [ans_sync] at st ⊢
  split at st
  · rename_i i x e e'
    dsimp only at st ⊢
    split at st
    · rename_i g
      rw [if_pos g]
      have mk := h.good.pads.falling i e
      have fl : m.bad = false ∧ (m.book.drop Wide.Input.set x i).bad = false ∧ γ.bad = false :=
        ⟨h.flags.1, by simp [Book.drop, h.flags.2.1, g.1, mk, g.2.1, g.2.2.1], h.flags.2.2⟩
      split at st
      · rename_i W o v' a' ct hv
        dsimp only at st ⊢
        split_ifs at st ⊢ with c
        · rcases note_cases (G := G) { m with book := m.book.drop Wide.Input.set (.lock W o v' a' ct hv) i } B a _ W.μ _ with
            q | ⟨all, q⟩ <;> rw [q] at st ⊢
          · exact h.of st fl
          refine h.of st fl (freed := fun μ u => (List.mem_cons.1 u).symm.imp id fun z => ?_)
          obtain ⟨rfl, rfl, rfl⟩ := h.good.chain.input e'
          have v : ∃ l', v' a' = some l' := by
            simp only [Memory.input, Wide.Input.masked, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e'
            obtain ⟨y, -, v, d, d'⟩ := e'
            exact ⟨v.2, (Wide.Input.lock.inj d').2.2.1 ▸ (h.good.chain.closed d).2⟩
          obtain ⟨l', v⟩ := v
          refine ⟨W, o, v', a', ct, hv, l', z, g.1, v, fun k u => ?_⟩
          obtain ⟨u1, u2⟩ := mem_sdiff.1 u
          have : k ∈ (m.book.honest Wide.Input.set (.lock W o v' a' ct hv)).erase i := mem_erase.2 ⟨fun d => u2 (d ▸ mk),
            mem_sdiff.2 ⟨u1, fun d => u2 (mem_inter.1 (h.good.pads.out _ d)).1⟩⟩
          obtain ⟨y, y1, y2⟩ := all k this
          exact ⟨c.2 this, y, y1, (congrArg (·.getD 0) v : (v' a').getD 0 = l') ▸ y2⟩
        · exact h.of st fl
      · exact h.of st fl
    · rw [if_neg ‹_›]; exact h
  · exact h
include ap
theorem keeps_coin (j s t) (p : G.Pre l A m (.coin j s t)) : G.Kept l A m γ (.coin j s t) := by
  have st := G.ask_step m γ (.coin j s t)
  unfold Kept ask at *; rw [ans_coin] at st ⊢
  cases e : (handle none m.next : Option Handle) <;> simp only [e] at st ⊢
  · exact h
  split_ifs at st ⊢
  · refine h.of st ⟨?_, h.flags.2⟩ (tasks := fun t' u => (List.mem_cons.1 u).symm.imp id fun e => by rw [e]; exact p)
    simp only [h.flags.1, Bool.false_or, decide_eq_false_iff_not]
    exact fun ⟨t', u, n, q⟩ => n (task_inj (P := G.P) ap (h.tasks t' u).1 p.1 q)
  · exact h
theorem keeps_settle (W a) : G.Kept l A m γ (.settle W a) := by
  have st := G.ask_step m γ (.settle W a)
  unfold Kept ask at *; rw [ans_settle] at st ⊢
  split_ifs at st ⊢ with c
  swap; · exact h
  obtain ⟨c1, c2, ⟨k, c3⟩, c4, -⟩ := c
  have hx : HasInput G.P l (.w W.toFixed a) := (h.view (c4 k c3)).1
  have out : Wide.Input.w W.toFixed a ∉ m.book.seen := fun q => by simpa [c2] using h.good.pads.fresh _ _ q
  have o : (m.book.touch (Wide.Input.name G.P) Wide.Input.set (.w W.toFixed a)).out (.w W.toFixed a) = m.book.marked ∩ W.t.signers := by
    rw [Book.touch_out, if_pos ⟨rfl, out⟩]; rfl
  refine h.of st ⟨h.flags.1, ?_, h.flags.2.2⟩ (count := .inr ⟨_, a, c2, rfl, (inter_comm ..).trans_subset o.ge, rfl⟩)
    (seen := fun x u => ((Book.all_seen ..).1 u).symm.imp id fun e => by rw [e]; exact hx)
    (mus := fun μ u => (List.mem_cons.1 u).symm.imp id fun e => ⟨W, a, _, by simp, e, c4⟩)
    (shown := fun k u => ⟨(Book.all_marked ..).symm ▸ u.1, u.2⟩)
  simp only [Book.all, touch_ok ap h.flags.2.1 h.seen hx, Bool.false_or, decide_eq_false_iff_not, Book.honest, o]
  rintro (q | q)
  · exact out q
  · have : k ∈ W.t.signers \ (m.book.marked ∩ W.t.signers) := by simpa using c3
    exact absurd (q ▸ this : k ∈ (∅ : Finset Party)) (notMem_empty k)
theorem keeps_unseal (j B a) : G.Kept l A m γ (.unseal j B a) := by
  have st := G.ask_step m γ (.unseal j B a)
  unfold Kept ask at *; rw [ans_unseal] at st ⊢
  split at st
  swap; · exact h
  rename_i u k c e
  dsimp only at st ⊢
  by_cases g : ¬ m.opened k ∧ (j ∈ (m.settled B a).getD ∅ ∨ m.falling = some j)
  swap; · rw [if_neg g]; exact h
  rw [if_pos g] at st ⊢
  obtain ⟨d1, d2, d3, d4, -⟩ := at'_data e
  have r : (m.opener k).getD (G.D.opW u.j u.s (u.B.rid G.P) u.a) = G.D.opW j u.s (B.rid G.P) a := by
    cases q : m.opener k
    · exact congrArg₂ (fun (p : Party × Attempt) B => G.D.opW p.1 u.s (Fixed.rid G.P B) p.2) (Prod.ext d1 d3 : (_, _) = (j, a)) d2
    · exact h.opener _ _ _ _ e _ q
  have b : (if j ∈ (m.settled B a).getD ∅ then m.book else (B.t.signers.erase j).sort.foldl (fun b k =>
      b.edge (Wide.Input.name G.P) Wide.Input.set (.w, ⟨B.rid G.P, a, 0⟩) (min j k) (max j k)) m.book) = m.book := by
    split_ifs with q
    · rfl
    have mk := h.good.pads.falling j (g.2.resolve_left q)
    have no (x) (u : x ∈ m.book.seen) (n : x.name G.P = (.w, ⟨B.rid G.P, a, 0⟩)) : j ∉ m.book.honest Wide.Input.set x := fun v => by
      obtain rfl := name_inj (P := G.P) (y := .w B a) ap (h.seen x u) (h.bound j B (Option.isSome_of_mem d4)) n
      obtain ⟨H, z⟩ := Option.isSome_iff_exists.1 (h.good.pads.fresh _ _ u)
      exact (mem_sdiff.1 v).2 (h.gone B a H z (mem_sdiff.2 ⟨(mem_sdiff.1 v).1, by simpa [z] using q⟩))
    generalize (B.t.signers.erase j).sort = L
    induction L with
    | nil => rfl
    | cons k L ih =>
      rw [List.foldl_cons, edge_ok h.flags.2.1, ih]
      · rcases le_total j k with v | v; exacts [.inl (by rwa [min_eq_left v]), .inr (by rwa [max_eq_left v])]
      · intro x u n v v'
        rcases le_total j k with z | z
        exacts [absurd (by rwa [min_eq_left z] at v) (no x u n), absurd (by rwa [max_eq_left z] at v') (no x u n)]
  simp only [r, b] at st ⊢
  have it := upd_opener (G := G) (.inr ⟨j, _, a, _, e, rfl, rfl⟩)
  have other {j' B' a' u'} (e' : m.at' j' B' a' = some u') (n : ¬ (j' = j ∧ B' = B ∧ a' = a)) : u'.2.1 ≠ k :=
    fun q => n (at'_inj h.good.slots h.good.chain e' e q)
  cases w : (m.tries j B a).asked with
  | none =>
    refine h.of st h.flags (opener := it) (frees := fun j' B' a' W t u' e' o => .inl ⟨t, upd_opened (other e' ?_) o⟩)
    rintro ⟨rfl, rfl, rfl⟩; simp [took, w] at t
  | some y =>
    have t : took m j B a = some y.1 := by rw [took, w]; rfl
    obtain rfl := (h.good.chain.asked w).1
    have at1 (d j' a') : ((γ.free (y.1.view G.P) j a (G.D.opW j u.s (y.1.rid G.P) a)).freed d j' a') =
        if d = y.1.view G.P ∧ j' = j ∧ a' = a then some (G.D.opW j u.s (y.1.rid G.P) a) else γ.freed d j' a' := by
      simp only [Gate.Record.free]
      by_cases h1 : d = y.1.view G.P <;> by_cases h2 : j' = j <;> by_cases h3 : a' = a <;> simp [h1, h2, h3]
    refine h.of (γ' := γ.free ..) st ⟨h.flags.1, h.flags.2.1, ?_⟩ (opener := it) (free := ⟨fun d j' a' q => ?_, fun d j' a' o q => ?_⟩)
      (frees := fun j' B' a' W t' u' e' o => ?_)
    · simp only [Gate.Record.free, h.flags.2.2, Bool.false_or, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      refine Option.eq_none_iff_forall_ne_some.2 fun o q => ?_
      obtain ⟨W, q1, q2, u', q3, q4, -⟩ := h.free _ j a o q
      obtain rfl := view_inj (P := G.P) ap (h.view q2) (h.view t) q1
      obtain rfl : u' = (u, k, c) := Option.some.inj (q3.symm.trans e)
      exact g.1 q4
    · rw [at1]; split_ifs; exacts [rfl, q]
    · rw [at1] at q; split_ifs at q with z
      · obtain ⟨rfl, rfl, rfl⟩ := z; cases q
        exact .inr ⟨y.1, rfl, t, _, e, update_self .., rfl⟩
      · exact .inl q
    · by_cases z : j' = j ∧ B' = y.1.toFixed ∧ a' = a
      · obtain ⟨rfl, rfl, rfl⟩ := z
        obtain rfl : y.1 = W := Option.some.inj (t.symm.trans t')
        exact .inr (by rw [at1, if_pos ⟨rfl, rfl, rfl⟩]; rfl)
      · exact .inl ⟨t', upd_opened (other e' z) o⟩
theorem keeps_emit (j W) (p : Tidy m) : G.Kept l A m γ (.emit j W) := by
  by_cases c : ∃ s, m.bound j W.toFixed = some s ∧ m.Free j ∧ W.I.Nonempty ∧
      ∀ a ∈ W.I, (m.tries j W.toFixed a).asked.map (·.1) = some W ∧ ¬ (m.tries j W.toFixed a).sent
  swap
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, ‹_›, f⟩]; rfl
    · rfl
  obtain ⟨s, e, g⟩ := c
  have st := G.ask_step m γ (.emit j W)
  unfold Kept ask at *; rw [ans_emit _ _ _ _ _ _ _ e g] at st ⊢
  change Step G.P m (m.many j W.toFixed W.I fun y => { y with sent := true }) at st
  have same (k B a) : ((m.many j W.toFixed W.I fun y => { y with sent := true }).tries k B a).asked = (m.tries k B a).asked := by
    rw [Memory.many_tries]; split_ifs <;> rfl
  have tk (k B a) : took (m.many j W.toFixed W.I fun y => { y with sent := true }) k B a = took m k B a := congrArg _ (same k B a)
  have tidy : Tidy (m.many j W.toFixed W.I fun y => { y with sent := true }) :=
    ⟨fun V n ⟨k, a, q⟩ c => p.1 V n ⟨k, a, tk .. ▸ q⟩ fun k q a u => tk .. ▸ c k q a u,
      fun B a H q k v n u z => p.2 B a H q k v n u ((Wide.at'_many (by exact fun _ => rfl)).symm.trans z)⟩
  have now : Sent (m.many j W.toFixed W.I fun y => { y with sent := true }) j W :=
    ⟨g.2.1, fun a u => ⟨(tk ..).trans (g.2.2 a u).1, by rw [Memory.many_tries, if_pos ⟨rfl, rfl, u⟩]⟩⟩
  have new : (W.view G.P, j) ∉ γ.sent := fun q => by
    obtain ⟨W', q, ⟨a, q1⟩, q2⟩ := h.sent _ q
    obtain ⟨a', u⟩ := g.2.1
    obtain rfl := view_inj (P := G.P) ap (h.view (q2 a q1).1) (h.view (g.2.2 a' u).1) q
    exact (g.2.2 a q1).2 (q2 a q1).2
  have pl {γ'} := h.plain (γ' := γ') st same rfl
  have sent : γ.sent ⊆ (W.view G.P, j) :: γ.sent ∧ ∀ z ∈ (W.view G.P, j) :: γ.sent, z ∈ γ.sent ∨ ∃ V : Content E, V.view G.P = z.1 ∧
      Sent (m.many j W.toFixed W.I fun y => { y with sent := true }) z.2 V :=
    ⟨List.subset_cons_self .., fun z u => (List.mem_cons.1 u).symm.imp id fun q => by rw [q]; exact ⟨W, rfl, now⟩⟩
  show G.Low l A (m.many j W.toFixed W.I fun y => { y with sent := true }) (Gate.Record.send ..)
  unfold Gate.Record.send; dsimp only
  split_ifs with q <;> refine Low.shows ap (by exact g.1.1) tidy _ ?_ List.mem_cons_self
  · refine h.of st ⟨h.flags.1, h.flags.2.1, by simp [h.flags.2.2, new]⟩ (asked := (pl (γ' := γ)).1) (frees := pl.2) (sent := sent)
      (star := fun d i y u => ?_)
    by_cases z : d = W.view G.P ∧ i = j
    · obtain ⟨rfl, rfl⟩ := z
      refine .inr ⟨W, s, e, rfl, now, ?_⟩
      simp only [update_self, Option.mem_def, Option.some.injEq] at u
      exact u.symm.trans (Prod.ext rfl (funext fun a => by by_cases z : a ∈ W.I <;> simp only [z, if_true, if_false]))
    · by_cases z' : d = W.view G.P
      · subst z'; exact .inl (by simpa [update_of_ne fun e => z ⟨rfl, e⟩] using u)
      · exact .inl (by simpa [update_of_ne z'] using u)
  · refine h.of st ⟨h.flags.1, h.flags.2.1, ?_⟩ (asked := (pl (γ' := γ)).1) (frees := pl.2) (sent := sent)
    simp only [h.flags.2.2, new, decide_false, Bool.false_or, decide_eq_false_iff_not]
    rintro ⟨a, u, n⟩
    refine n ((h.all_freed ap g.1.1 p e (fun a u => (g.2.2 a u).1) (fun k v => h.read _ ?_) a u).trans (by rw [if_pos u]))
    exact by_contra fun n => q ⟨k, v, n⟩
omit ap in
theorem Low.signer {j B a y} (e : m.live j B a = some y) : j ∈ y.W.t.signers := by
  obtain ⟨-, -, -, d, b, -⟩ := h.good.chain.live e
  exact (congrArg (·.t.signers) d).symm ▸ (h.good.slots.signer b).1
theorem keeps_tell (j B a) (p : G.Pre l A m (.tell j B a)) : G.Kept l A m γ (.tell j B a) := by
  by_cases c : ∃ y, m.live j B a = some y ∧ m.Free j ∧ ¬ (m.tries j B a).told
  · obtain ⟨y, e, g⟩ := c
    have st := G.ask_step m γ (.tell j B a)
    unfold Kept ask at *; rw [ans_tell _ _ _ _ _ _ _ _ e g] at st ⊢
    obtain ⟨-, -, d1, d2, -⟩ := h.good.chain.live e
    have := (h.calm g.1.1).send ap (p y e) (h.signer e) g.1.2 fun q => g.2 (by
      have := h.good.pads.sent _ _ q
      rw [Memory.Sent, if_neg nofun] at this
      exact d1 ▸ d2 ▸ this.2 rfl)
    have pl := h.plain (γ' := γ) st (put_asked rfl) rfl
    exact h.of st ⟨h.flags.1, this.bad, h.flags.2.2⟩ (asked := pl.1) (frees := pl.2) (seen := fun x u => .inr (this.seen x u))
      (shown := fun k u => ⟨(Book.send_marked ..).symm ▸ u.1, u.2⟩)
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, ‹_›, f⟩]; rfl
    · rfl
theorem keeps_close (j B a v') (p : G.Pre l A m (.close j B a v')) : G.Kept l A m γ (.close j B a v') := by
  by_cases c : ∃ y l', m.live j B a = some y ∧ v' a = some l' ∧ m.Free j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none
  swap
  · refine h.idle ?_
    simp only [ask, ans, Wide.Code.serve]; split
    · rw [if_neg fun f => c ⟨_, _, ‹_›, ‹_›, f⟩]; rfl
    · rfl
  obtain ⟨y, l', e, v, g⟩ := c
  have st := G.ask_step m γ (.close j B a v')
  unfold Kept ask at *; rw [ans_close _ _ _ _ _ _ _ _ _ e v g] at st ⊢
  obtain ⟨-, -, d1, d2, -⟩ := h.good.chain.live e
  have new {x : Wide.Input E} (b : x.batch = y.W.toFixed) (a' : x.attempt = y.a) (k : x.masked = .lock ∨ x.masked = .response) :
      j ∉ m.book.sent x := fun q => by
    have := h.good.pads.sent _ _ q
    rw [Memory.Sent, if_neg (by rcases k with k | k <;> rw [k] <;> nofun), b, a', d1, d2] at this
    rcases k with k | k <;> simp [k, Memory.input, g.2.2] at this
  have c1 := (h.calm g.1.1).send ap (p y e l' v).2 (h.signer e) g.1.2 (new rfl rfl (.inr rfl))
  have c2 := c1.send ap (p y e l' v).1 (h.signer e) (by simpa using g.1.2) (by
    rw [Book.send_sent, if_neg nofun]; exact new rfl rfl (.inl rfl))
  have fl : m.bad = false ∧ _ ∧ γ.bad = false := ⟨h.flags.1, c2.bad, h.flags.2.2⟩
  have mk : ((m.book.send (Wide.Input.name G.P) Wide.Input.set (y.onResponse G.P v') j).send (Wide.Input.name G.P) Wide.Input.set
    (y.onLock G.P v' l') j).marked = m.book.marked := (Book.send_marked ..).trans (Book.send_marked ..)
  have same := put_asked (m := m) (j := j) (B := B) (a := a) (y := { m.tries j B a with closed := some (v', l') }) rfl
  dsimp only at st ⊢
  split_ifs at st ⊢ with q
  · rcases note_cases (G := G) _ B a _ y.W.μ l' with z | ⟨all, z⟩ <;> rw [z] at st ⊢
    · have pl := h.plain (γ' := γ) st same rfl
      exact h.of st fl (asked := pl.1) (frees := pl.2) (seen := fun x u => .inr (c2.seen x u)) (shown := fun k u => ⟨mk.symm ▸ u.1, u.2⟩)
    have pl := h.plain (γ' := γ) st same rfl
    refine h.of st fl (asked := pl.1) (frees := pl.2) (seen := fun x u => .inr (c2.seen x u)) (shown := fun k u => ⟨mk.symm ▸ u.1, u.2⟩)
      (freed := fun μ u => (List.mem_cons.1 u).symm.imp id fun z => ⟨y.W, y.o, v', y.a, _, _, l', z, (Book.send_seen ..).2 (.inl rfl),
        d1 ▸ v, fun k u => ?_⟩)
    obtain ⟨u1, u2⟩ := mem_sdiff.1 u
    have hon := mem_sdiff.2 ⟨u1, fun d => u2 (mem_inter.1 ((h.good.step st).pads.out (y.onLock G.P v' l') d)).1⟩
    refine ⟨?_, by rw [d1, d2]; exact all k hon⟩
    by_cases z : k = j
    · exact z ▸ (Book.send_sent ..).symm ▸ (if_pos rfl).symm ▸ mem_insert_self ..
    · exact q (mem_erase.2 ⟨z, hon⟩)
  · have pl := h.plain (γ' := γ) st same rfl
    exact h.of st fl (asked := pl.1) (frees := pl.2) (seen := fun x u => .inr (c2.seen x u)) (shown := fun k u => ⟨mk.symm ▸ u.1, u.2⟩)
omit ap in
/-- An oracle call gets the table's value. It reads a pad or shows a gate value under a shown key, or changes nothing. -/
theorem Low.ora (z : Query) : (G.ask m γ (.ora z)).1 = G.D.query z ∧ ((G.ask m γ (.ora z)).2 = (m, γ) ∨
    (∃ n i k, (m.keys (i, k)).isSome ∧ (G.ask m γ (.ora z)).2 = ({ m with book := m.book.edge (Wide.Input.name G.P) Wide.Input.set n i k }, γ)) ∨
    ∃ e, (m.keys e.1).isSome ∧ (G.ask m γ (.ora z)).2 = (m, γ.show e)) := by
  rcases z with z | ⟨k, x⟩
  · cases z <;> exact ⟨rfl, .inl rfl⟩
  by_cases c : m.keys (pair x) = some k
  swap
  · simp only [ask, ans, Wide.Code.serve, Wide.Code.oracle, if_neg c]; exact ⟨rfl, .inl rfl⟩
  obtain rfl := h.keys _ k c
  have s := Option.isSome_of_mem c
  simp only [ask, ans, Wide.Code.serve, Wide.Code.oracle, if_pos c]
  rcases x with ⟨i, j, n, x⟩ | ⟨i, j, d, t⟩ | ⟨i, z, u, x⟩
  · exact ⟨rfl, .inr (.inl ⟨_, i, j, s, rfl⟩)⟩
  · exact ⟨rfl, .inr (.inr ⟨((i, j), d, t), s, rfl⟩)⟩
  have bare : m.Bare i := let q := (h.good.seals.keys _ s).elim id id; h.good.seals.bare i q.1 q.2
  cases u <;> try exact ⟨rfl, .inl rfl⟩
  all_goals
    simp only [Wide.Code.shown, eval_map]
    refine ⟨?_, .inl trivial⟩
    cases e : m.owner G.P ⟨i, z, _, x⟩ with
    | none => rfl
    | some q =>
      simp only [Memory.owner, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
      first
        | obtain ⟨y, e1, rfl, e2⟩ := e
          obtain ⟨o, v⟩ := Option.isSome_iff_exists.1 (h.good.seals.opened q (bare.1 z y e1 q e2))
          show (m.opener q).getD 0 = _
          rw [v]; exact h.coin i z y e1 q e2 o v
        | obtain ⟨y, -, B, -, u, e1, ⟨rfl, e2⟩, rfl⟩ := e
          obtain ⟨o, v⟩ := Option.isSome_iff_exists.1 (h.good.seals.opened _ (bare.2 B _ u e1))
          show (m.opener u.2.1).getD 0 = _
          rw [v, e2]; exact h.opener i B _ u e1 o v
theorem keeps_ora (z) (p : G.Pre l A m (.ora z)) : G.Kept l A m γ (.ora z) := by
  rcases (h.ora z).2 with e | ⟨n, i, k, s, e⟩ | ⟨e, s, q⟩
  · exact h.idle e
  · have q := h.good.seals.keys _ s
    have no {x j} (u : x ∈ m.book.seen) (v : j ∈ m.book.marked) : j ∉ m.book.honest Wide.Input.set x := fun d =>
      nomatch p.1.symm.trans (h.good.pads.synced x u j v d)
    rw [edge_ok h.flags.2.1 (q.imp (·.1) (·.1)) fun x u _ a b => q.elim (fun c => absurd a (no u c.1)) fun c => absurd b (no u c.1)] at e
    exact h.idle e
  · unfold Kept; rw [q]
    exact h.show ap p.1 p.2 ((h.good.seals.keys _ s).imp id .inl)
end World
theorem keeps : Keeps := fun _ _ _ _ _ _ x ap h p => by
  cases x
  exacts [World.keeps_ora h ap _ p, World.keeps_coin h ap _ _ _ p, World.keeps_reveal h .., World.keeps_toss h .., World.keeps_bind h _ _ p,
    World.keeps_fix h .., World.keeps_ask h _ _ _ _ _ p, World.keeps_settle h ap .., World.keeps_bare h .., World.keeps_unseal h ap ..,
    World.keeps_emit h ap _ _ p, World.keeps_steer h .., World.keeps_tell h ap _ _ _ p, World.keeps_close h ap _ _ _ _ p,
    World.keeps_mark h _, World.keeps_sync h .., World.keeps_finish h]
theorem reads : Reads := fun _ _ _ _ _ _ z _ h => ⟨(h.ora z).1, by
  rcases (h.ora z).2 with e | ⟨_, _, _, -, e⟩ | ⟨_, -, e⟩ <;> rw [e] <;> rfl⟩
end Graupel.Falls.Mirror
