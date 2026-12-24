import Nunatak.Engine.Keygen.Proof.Bind.Hidden
/-! # The binding in both directions and in time, and the finder of collisions -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Function Common Nunatak.Protocol Nunatak.Whole Sound
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb Y α β : Type} {L : ℕ}

/-! ## Notes -/

section Notes
variable {c : Party} {s s' s'' : List (Run G κ Y)}
theorem Grows.trans {n n' n'' : Note κ} (a : Grows n n') (b : Grows n' n'') : Grows n n'' :=
  ⟨b.roles.trans a.roles, fun j h x => b.own j h (a.own j h x), fun j h x => b.peer j h (a.peer j h x),
    fun j g x => ⟨(b.digest j g (a.digest j g x).1).1, (b.digest j g (a.digest j g x).1).2.trans (a.digest j g x).2⟩,
    fun j h x => b.passed j h (a.passed j h x), fun j x => b.opened j (a.opened j x)⟩
theorem More.then (a : More s s') (b : More s' s'') : More s s'' := fun m r e =>
  let ⟨r', e', g⟩ := a m r e; let ⟨r'', e'', g'⟩ := b m r' e'; ⟨r'', e'', g.trans g'⟩
theorem More.formed (h : More s s') {a : ℕ} {j : Party} : Formed (s.map Run.note) a j → Formed (s'.map Run.note) a j := by
  rintro ⟨n, en, d⟩
  obtain ⟨r, e, rfl⟩ := note_at en
  obtain ⟨r', e', g⟩ := h a r e
  obtain ⟨v, d⟩ := Option.isSome_iff_exists.1 d
  exact ⟨_, at_note e', by rw [(g.digest j v d).1]; rfl⟩
theorem More.silent (h : More s s') {k : ℕ} {i : Party} (q : Silent (s'.map Run.note) k i) : Silent (s.map Run.note) k i := by
  intro n en
  obtain ⟨r, e, rfl⟩ := note_at en
  obtain ⟨r', e', g⟩ := h k r e
  obtain ⟨a, b⟩ := q _ (at_note e')
  refine ⟨?_, fun x => b (g.opened i x)⟩
  rcases o : r.note.own i with _ | v
  · rfl
  · rw [g.own i v o] at a; cases a
/-- Party `i` of run `k` has the fresh string `f`. -/
def FreshAt (s : List (Run G κ Y)) (k : ℕ) (i : Party) (f : Str32) : Prop := ∃ r, s[k]? = some r ∧ (r.run.party i).fresh = f
theorem Next.freshAt {W} (h : Next c W s s') {k : ℕ} {i : Party} {f : Str32} : FreshAt s k i f → FreshAt s' k i f := by
  have set {m : ℕ} {r r' : Run G κ Y} (e : s[m]? = some r) (a : (r'.run.party i).fresh = (r.run.party i).fresh) :
      FreshAt s k i f → FreshAt (s.set m r') k i f := by
    rintro ⟨u, eu, x⟩
    by_cases y : m = k
    · subst y
      obtain rfl := Option.some.inj (e.symm.trans eu)
      exact ⟨r', List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, a.trans x⟩
    · exact ⟨u, (List.getElem?_set_ne y).trans eu, x⟩
  cases h with
  | still => exact id
  | start ρ w _ =>
    exact fun ⟨u, eu, x⟩ => ⟨u, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 eu).1, eu], x⟩
  | @deliver m r j bad peer d src y g e hj live hy =>
    refine set e ?_
    by_cases x : i = j
    · subst x
      rcases hy.1 with rfl | ⟨z, out, st', rfl, f, -⟩ <;> simp only [nextRun, Run.after, update_self]
      exacts [rfl, f.1.2.2.1]
    · exact congrArg PState.fresh ((hy.1.moved _).2 i x)
  | opens j e => exact set e rfl
/-- A paired instance heard its own fresh string. -/
theorem paired_fresh (t : Inv c s) {k a : ℕ} {i : Party} (p : Paired c (s.map Run.note) k i a) :
    ∃ r u, s[k]? = some r ∧ s[a]? = some u ∧ (r.note.own i).isSome ∧
      (u.note.heard (third i c) i).1 = (r.run.party i).fresh := by
  obtain ⟨n, n', en, en', d, -, -, h⟩ := p
  obtain ⟨r, e, rfl⟩ := note_at en
  obtain ⟨u, e', rfl⟩ := note_at en'
  have g := ((t r (List.mem_of_getElem? e)).2 i).1
  exact ⟨r, u, e, e', by rw [g.mine d]; rfl, by rw [h]; exact g.fresh _ (g.mine d)⟩
theorem shared_clash (t : Inv c s) (h : Shared c (s.map Run.note)) : Clash c s := by
  obtain ⟨a, j, k, k', hj, ne, ⟨n₁, n₂, e₁, e₂, -, d₂, -, h₂⟩, m₁, m₂, f₁, f₂, -, g₂, -, h₂'⟩ := h
  obtain rfl := Option.some.inj (e₁.symm.trans f₁)
  obtain ⟨u, eu, rfl⟩ := note_at e₂
  obtain ⟨u', eu', rfl⟩ := note_at f₂
  have a₁ := ((t u (List.mem_of_getElem? eu)).2 (third j c)).1
  have a₂ := ((t u' (List.mem_of_getElem? eu')).2 (third j c)).1
  refine ⟨k, k', u, u', _, ne, (third_facts j c hj).1, eu, eu', ?_⟩
  rw [← a₁.fresh _ (a₁.mine d₂), ← a₂.fresh _ (a₂.mine g₂), h₂, h₂']
theorem passed_cases (t : Inv c s) {k a : ℕ} {i : Party} {n : Note κ} (e : (s.map Run.note)[k]? = some n)
    (pa : n.passed i = some a) : i ≠ c ∧ (Collides (s.map Run.note) ∨ Paired c (s.map Run.note) k i a) := by
  obtain ⟨r, er, rfl⟩ := note_at e
  obtain ⟨hi, u, g, eu, x, y⟩ := ((t r (List.mem_of_getElem? er)).2 i).2 a pa
  refine ⟨hi, (Classical.em _).imp_right fun nc => ?_⟩
  have same : (u.note.roles, u.note.heard (third i c)) = (r.note.roles, r.note.heard i) := by_contra fun ne =>
    nc ⟨_, List.mem_map_of_mem (List.mem_of_getElem? eu), _, List.mem_map_of_mem (List.mem_of_getElem? er), _, _, g, y, x, ne⟩
  exact ⟨_, _, e, at_note eu, by simp [x], by simp [y], (Prod.mk.inj same).1, (Prod.mk.inj same).2⟩
theorem mem_rare (l : List Str32) {n : ℕ} (h : l.length ≤ n) : mean (unif Str32) (fun f => ind (f ∈ l)) ≤ n / 2 ^ 256 := by
  let S : Set Str32 := {x | x ∈ l}
  have : mean (unif Str32) (fun f => ind (f ∈ S)) ≤ n / 2 ^ 256 := by
    refine (mean_unif_set S n ?_).trans_eq (by rw [card_bits])
    rw [show S = ↑l.toFinset by simp [S], Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le _).trans h
  exact this
theorem pick_spec {l : List (Bytes × Option Str64)} {y y'} (hy : y ∈ l) (hy' : y' ∈ l) (h : y.2.isSome ∧ y.2 = y'.2 ∧ y.1 ≠ y'.1) :
    ∃ z ∈ l, ∃ z' ∈ l, (z.2.isSome ∧ z.2 = z'.2 ∧ z.1 ≠ z'.1) ∧ pick l = (z.1, z'.1) := by
  unfold pick
  generalize w : List.find? _ (l ×ˢ l) = o
  rcases o with _ | ⟨z, z'⟩
  · exact absurd (decide_eq_true h) (List.find?_eq_none.1 w (y, y') (List.mem_product.2 ⟨hy, hy'⟩))
  · have m := List.mem_product.1 (List.mem_of_find?_eq_some w)
    have p := List.find?_some w
    exact ⟨z, m.1, z', m.2, of_decide_eq_true p, rfl⟩
end Notes

/-! ## The game with its past -/

variable [Fintype Yb] [Nonempty Yb] (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ)
/-- The runs with the earlier notes. -/
abbrev Trace (G : FieldQ) (κ : Kem) (Yb : Type) (L : ℕ) := Runs G κ Yb L × List (List (Note κ))
/-- The host with the earlier notes, over the oracles. -/
def tracedOn (x : Call G κ ⊕ Ask G κ Yb) (u : Trace G κ Yb L) : OProg G κ (Two Call.Reply Ask.Reply x × Trace G κ Yb L) :=
  (fun y => (y.1, y.2, u.1.map Run.note :: u.2)) <$> hostOn c C nm Mac F expandA dg (fun _ => draws) x u.1
theorem timed_eq (E : α → List (List (Note κ)) → List (Note κ) → Prop) (B : Adversary G κ Yb α) :
    timed c C nm Mac F expandA dg E B = (Env.random Call.law).Pr ((fun y => E y.1 y.2.2 (y.2.1.map Run.note)) <$>
      B.serve (tracedOn c C nm Mac F expandA dg) ([], [])) := by
  unfold timed
  rw [via_map, via_serve]
  congr 3
  funext x u
  rw [traced, via_map, host_eq, via_oracle _ fun _ => rfl]
  rfl
theorem untrace (B : Adversary G κ Yb α) (u : Trace G κ Yb L) : (fun r => (r.1, r.2.1)) <$> B.serve (tracedOn c C nm Mac F expandA dg) u =
    B.serve (hostOn c C nm Mac F expandA dg fun _ => draws) u.1 :=
  serve_abs Prod.fst (fun x s => by rw [tracedOn, Functor.map_map]; exact id_map _) B u
theorem same_game : SameGame := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg α E B
  rw [timed_eq, chance_eq, ← untrace c C nm Mac F expandA dg B ([], []), Functor.map_map]
theorem traced_inv (B : Adversary G κ Yb α) :
    Leaves (fun y => Inv c y.2.1) (B.serve (tracedOn c C nm Mac F expandA dg) ([], [])) :=
  leaves_serve (Inv := fun u : Trace G κ Yb L => Inv c u.1) (fun x u hu => leaves_map _ (leaves_mono
    (host_next c C nm Mac F expandA dg (W := fun _ => True) (leaves_all (fun _ => trivial) _) x) fun _ h => h.inv hu)) B nofun
theorem traced_length {B : Adversary G κ Yb α} {n : ℕ} (hn : B.Calls isStart n) :
    Leaves (fun y => y.2.1.length ≤ n) (B.serve (tracedOn c C nm Mac F expandA dg) ([], [])) :=
  leaves_mono (leaves_serve_calls (Inv := fun m (u : Trace G κ Yb L) => u.1.length + m ≤ n)
    (fun x u m l i => leaves_map _ (leaves_mono (host_length c C nm Mac F expandA dg _ x u.1) fun y e => by dsimp only; omega))
    hn (by simp)) fun _ ⟨_, h⟩ => le_self_add.trans h
/-- An event of the game with its past lies in the union of two. -/
theorem timed_le {A A₁ A₂ : α → List (List (Note κ)) → List (Note κ) → Prop} (B : Adversary G κ Yb α)
    (h : ∀ y past (s : Runs G κ Yb L), Inv c s → A y past (s.map Run.note) → A₁ y past (s.map Run.note) ∨ A₂ y past (s.map Run.note)) :
    timed c C nm Mac F expandA dg A B ≤ timed c C nm Mac F expandA dg A₁ B + timed c C nm Mac F expandA dg A₂ B := by
  simp only [timed_eq]
  exact Env.pr_le_add_of_imp _ _ fun y hy => h _ _ _ (law_leaves _ (traced_inv c C nm Mac F expandA dg B) y hy)

/-! ## One instance and an older digest -/

theorem mem_traced {x} {u : Trace G κ Yb L × Table G κ} {y} (hy : y ∈ (under (ro Call.law) (tracedOn c C nm Mac F expandA dg) x u).support)
    {P : Two Call.Reply Ask.Reply x × Runs G κ Yb L → Prop}
    (h : Leaves P (hostOn c C nm Mac F expandA dg (fun _ => draws) x u.1.1)) :
    P (y.1, y.2.1.1) ∧ y.2.1.2 = u.1.1.map Run.note :: u.1.2 := by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hz
  exact ⟨lawWith_leaves h _ w hw, rfl⟩
theorem older_rare {B : Adversary G κ Yb α} {n : ℕ} (hn : B.Calls isStart n) (k : ℕ) {i : Party} (hi : i ≠ c) :
    (Env.random Call.law).Pr ((fun y => ∃ a, Paired c (y.2.1.map Run.note) k i a ∧ Older c y.2.2 k i a) <$>
      B.serve (tracedOn c C nm Mac F expandA dg) ([], [])) ≤ n / 2 ^ 256 := by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  have next (x) (s : Runs G κ Yb L) := host_next c C nm Mac F expandA dg (W := fun _ => True) (new := fun _ => draws) (s := s)
    (leaves_all (fun _ => trivial) _) x
  have key := hidden_value (h := under (ro Call.law) (tracedOn c C nm Mac F expandA dg)) (ν := unif Str32)
    (fill := fun f u => ((fill k i f u.1.1, u.1.2), u.2)) (ε := n / 2 ^ 256) (o := isStart)
    (W := fun m u => Inv c u.1.1 ∧ Silent (u.1.1.map Run.note) k i ∧ u.1.1.length + m ≤ n ∧
      ∀ N ∈ u.1.2, ∀ a j, Formed N a j → Formed (u.1.1.map Run.note) a j)
    (E := fun u => ∃ a, Paired c (u.1.1.map Run.note) k i a ∧ Older c u.1.2 k i a) ?_ ?_ hn (s := (([], []), fun _ => none))
    ⟨nofun, nofun, by simp, nofun⟩
  · rw [pr_serve, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
    exact (mean_const (unif Str32) _).ge.trans key
  · rintro m u f ⟨t, q, -⟩ ⟨a, p, -⟩
    obtain ⟨r, -, e, -, o, -⟩ := paired_fresh (inv_fill k i f t q) p
    rw [← fill_notes k i f] at q
    simp [(q _ (at_note e)).1] at o
  rintro x ⟨⟨s, past⟩, T⟩ m l ⟨t, q, len, old⟩
  dsimp only at t q len old
  by_cases sh : Shows k i s x
  · have lt : k < s.length := by
      rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact sh.elim | exact sh.2.2 | skip
      obtain ⟨-, -, r, e, -⟩ := sh
      exact (List.getElem?_eq_some_iff.1 e).1
    refine .inr ⟨fun f => f ∈ s.map fun r => (r.note.heard (third i c) i).1,
      fun f u => Inv c u.1.1 ∧ More s u.1.1 ∧ ¬ Silent (u.1.1.map Run.note) k i ∧ FreshAt u.1.1 k i f ∧
        ∀ N ∈ u.1.2, Silent N k i → ∀ a j, Formed N a j → Formed (s.map Run.note) a j, ?_, fun f y hy => ?_, ?_, ?_⟩
    · exact mem_rare _ ((List.length_map _).trans_le (le_self_add.trans len))
    · have t' := inv_fill k i f t q
      have sh' : Shows k i (fill k i f s) x := by
        rcases x with _ | _ | _ | _ | _ | _ | _
        case inr.deliver =>
          obtain ⟨a, b, r, e, live⟩ := sh
          obtain ⟨f', p⟩ := tweak_party k i f k r i
          exact ⟨a, b, _, by rw [fill_get, e]; rfl, by rw [p]; exact live⟩
        case inr.opens => exact ⟨sh.1, sh.2.1, lt.trans_eq (fill_length k i f s).symm⟩
        all_goals exact sh.elim
      obtain ⟨⟨nx, ns⟩, e⟩ := mem_traced c C nm Mac F expandA dg hy (leaves_and (next x _)
        (host_shown k i C nm Mac F expandA dg hi t' ((fill_notes k i f s).symm ▸ q) x sh'))
      refine ⟨nx.inv t', (more_fill k i f s).then (nx.tidy fun r hr => (t' r hr).1).2, ns,
        nx.freshAt ⟨_, by rw [fill_get, List.getElem?_eq_getElem lt]; rfl, tweak_fresh ..⟩, fun N hN _ => ?_⟩
      rw [e, fill_notes] at hN
      rcases List.mem_cons.1 hN with rfl | hN
      exacts [fun _ _ => id, old N hN]
    · rintro f x u ⟨t', mo, ns, fr, ol⟩ y hy
      obtain ⟨nx, e⟩ := mem_traced c C nm Mac F expandA dg hy (next x _)
      have mo' := (nx.tidy fun r hr => (t' r hr).1).2
      refine ⟨nx.inv t', mo.then mo', fun a => ns (mo'.silent a), nx.freshAt fr, fun N hN => ?_⟩
      rw [e] at hN
      rcases List.mem_cons.1 hN with rfl | hN
      exacts [fun a => absurd a ns, ol N hN]
    · rintro f u ⟨t', mo, -, ⟨r, er, rfl⟩, ol⟩ ⟨a, p, N, hN, sN, fN⟩
      obtain ⟨r', v, e, ev, -, h⟩ := paired_fresh t' p
      obtain rfl := Option.some.inj (er.symm.trans e)
      obtain ⟨_, en, d₀⟩ := ol N hN sN _ _ fN
      obtain ⟨r₀, e₀, rfl⟩ := note_at en
      obtain ⟨v', ev', g⟩ := mo a r₀ e₀
      obtain rfl := Option.some.inj (ev.symm.trans ev')
      obtain ⟨δ, d₁⟩ := Option.isSome_iff_exists.1 d₀
      exact List.mem_map.2 ⟨r₀, List.mem_of_getElem? e₀, by rw [← h, (g.digest _ δ d₁).2]⟩
  refine .inl ⟨fun φ => ?_, fun y hy => ?_⟩
  · by_cases st : isStart x ∧ s.length = k
    · obtain ⟨e, rfl⟩ := st
      obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by
        rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases e
      have tw (f : Str32) (v cs key) : tweak s.length i f s.length (⟨started ρ (v, cs, key), blank ρ⟩ : Run G κ (Yb × Wire.Link L)) =
          ⟨started ρ (update v i f, cs, key), blank ρ⟩ := by
        simp only [tweak, if_true, started, Run.mk.injEq, Keygen.Run.mk.injEq, and_true, true_and]
        funext j
        by_cases a : j = i
        · subst a; simp only [update_self]; rfl
        · simp only [update_of_ne a]
      simp only [under, tracedOn, hostOn, draws, map_bind, map_pure, mean_map, mean_lawWith_sample_seq, mean_lawWith_pure,
        fill_out s.length i _ le_rfl, fill_concat, tw, mean_const]
      rw [← Control.mean_update i, mean_comm]
      refine congrArg _ (funext fun v => ?_)
      rw [mean_comm]
      exact congrArg _ (funext fun cs => mean_comm ..)
    · simp only [under, tracedOn, host_fill k i _ C nm Mac F expandA dg s x sh st, mean_map, mean_lawWith_map, fill_notes]
      exact mean_comm ..
  · obtain ⟨⟨⟨nx, q'⟩, ln⟩, e⟩ := mem_traced c C nm Mac F expandA dg hy (leaves_and (leaves_and (next x _)
      (host_silent k i C nm Mac F expandA dg q x sh)) (host_length c C nm Mac F expandA dg _ x s))
    have mo := (nx.tidy fun r hr => (t r hr).1).2
    refine ⟨nx.inv t, q', by dsimp only at ln; omega, fun N hN a j h => mo.formed ?_⟩
    rw [e] at hN
    rcases List.mem_cons.1 hN with rfl | hN
    exacts [h, old N hN a j h]

/-! ## The claims on order -/

theorem recent : Recent := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg α B n hn
  replace hn : B.Calls isStart n := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h) hn
  obtain ⟨n₁, n₂, -, -, -, all⟩ := Control.parties c
  let p := B.serve (tracedOn c C nm Mac F expandA dg) ([], [])
  let A (i : Party) (k : ℕ) (y : α × Trace G κ Yb L) : Prop := ∃ a, Paired c (y.2.1.map Run.note) k i a ∧ Older c y.2.2 k i a
  have one {i : Party} (hi : i ≠ c) : (Env.random Call.law).Pr ((fun y => ∃ k ∈ Finset.range n, A i k y) <$> p) ≤ n * (n / 2 ^ 256) :=
    (pr_exists_le _ p _ (A i)).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      older_rare c C nm Mac F expandA dg hn k hi).trans_eq (by rw [Finset.card_range, nsmul_eq_mul]))
  rw [timed_eq]
  refine (Env.pr_le_add_of_imp _ p (B := fun y => ∃ k ∈ Finset.range n, A (c + 1) k y)
    (C := fun y => ∃ k ∈ Finset.range n, A (c + 2) k y) fun y hy ⟨k, i, a, hi, pa, ol⟩ => ?_).trans
      ((add_le_add (one n₁) (one n₂)).trans_eq (by ring))
  have l : k ∈ Finset.range n := by
    obtain ⟨_, _, e, -⟩ := pa
    have := (List.getElem?_eq_some_iff.1 e).1
    rw [List.length_map] at this
    exact Finset.mem_range.2 (this.trans_le (law_leaves _ (traced_length c C nm Mac F expandA dg hn) y hy))
  rcases all i with rfl | rfl | rfl
  exacts [absurd rfl hi, .inl ⟨k, l, a, pa, ol⟩, .inr ⟨k, l, a, pa, ol⟩]
theorem both_ways : Mutual := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg α B n hn
  replace hn : B.Calls isStart n := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h) hn
  have a := Env.pr_le_add_of_imp (Env.random Call.law) (B.serve (hostOn c C nm Mac F expandA dg fun _ => draws) [])
    (A := fun y => Unbound c (y.2.map Run.note) ∨ Shared c (y.2.map Run.note)) (B := fun y => Collides (y.2.map Run.note))
    (C := fun y => Clash c y.2) fun y hy h =>
      have t := law_leaves _ (play_inv c C nm Mac F expandA dg _ B) y hy
      h.elim (unbound_cases t) fun h => .inr (shared_clash t h)
  have b := clash_rare c C nm Mac F expandA dg B hn
  rw [chance_eq, chance_eq]
  exact a.trans (add_le_add le_rfl b)
theorem replays : Replays := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg α B n hn
  rw [← same_game]
  refine (timed_le c C nm Mac F expandA dg (A₂ := fun _ => Stale c) B fun _ past s t ⟨k, i, m, a, e, pa, ol⟩ => ?_).trans
    (add_le_add le_rfl (recent G κ Yb L C nm Mac F expandA c dg α B n hn))
  obtain ⟨hi, h⟩ := passed_cases t e pa
  exact h.imp_right fun h => ⟨k, i, a, hi, h, ol⟩
theorem matched : Matched := by
  intro G κ Yb _ _ L C nm Mac F expandA c α B n d q hn hd hq
  have a := timed_le c C nm Mac F expandA byOracle B (A := fun _ past N => Unbound c N ∨ Shared c N ∨ Replayed c past N)
    (A₁ := fun _ _ N => Unbound c N ∨ Shared c N) (A₂ := fun _ => Stale c) fun _ past s t h => by
      rcases h with h | h | ⟨k, i, m, a, e, pa, ol⟩
      exacts [.inl (.inl h), .inl (.inr h), (Classical.em _).elim (fun h => .inl (.inl h)) fun nu =>
        .inr ⟨k, i, a, (passed_cases t e pa).1, by_contra fun x => nu ⟨k, i, m, a, e, pa, fun h => x ((h a).2 rfl)⟩, ol⟩]
  rw [same_game G κ Yb L C nm Mac F expandA c byOracle α fun _ N => Unbound c N ∨ Shared c N] at a
  have b := both_ways G κ Yb L C nm Mac F expandA c byOracle α B n hn
  have e := birthday G κ Yb L C nm Mac F expandA c α B d q hd hq
  have r := recent G κ Yb L C nm Mac F expandA c byOracle α B n hn
  have : (n : ℝ) ^ 2 / 2 ^ 254 = n ^ 2 / 2 ^ 255 + n ^ 2 / 2 ^ 255 := by ring
  linarith
theorem reduces_later (red : Reduces) : ReducesLater := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg B n hn
  have a := timed_le c C nm Mac F expandA dg B (A := WinsLater c) (A₁ := fun y _ N => Wins c y N) (A₂ := fun _ => Stale c)
    fun y past s t ⟨g, m, e, pa, no, h⟩ => (Classical.em _).elim .inr fun ns => .inl ⟨g, m, e, pa, no, fun a n' p e' o => by
      obtain ⟨b, pb⟩ := Option.isSome_iff_exists.1 pa
      exact ns ⟨_, _, a, (passed_cases t e pb).1, p, h a n' p e' o⟩⟩
  rw [same_game G κ Yb L C nm Mac F expandA c dg _ (Wins c)] at a
  have b := red G κ Yb L C nm Mac F expandA c dg B n hn
  have r := recent G κ Yb L C nm Mac F expandA c dg _ B n hn
  have : (n : ℝ) ^ 2 / 2 ^ 254 = n ^ 2 / 2 ^ 255 + n ^ 2 / 2 ^ 255 := by ring
  linarith

/-! ## The finder -/

section Finder
variable (f : Roles → (Party → Hello κ) → Str64)
/-- Each digest in a note is the value of `f` at its input. -/
def Fixed (s : Runs G κ Yb L) : Prop := ∀ r ∈ s, ∀ j g, r.note.digest j = some g → g = f r.note.roles (r.note.heard j)
theorem host_fixed (x) (s : Runs G κ Yb L) (h : Fixed f s) :
    Leaves (fun y => Fixed f y.2) (hostOn c C nm Mac F expandA (byFunction f) (fun _ => draws) x s) := by
  rcases x with x | ρ | ⟨k, i, bad, peer, d, src, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩ | ⟨k, i⟩
  · exact fun _ => h
  · refine leaves_map _ (leaves_all (fun w r hr => (List.mem_append.1 hr).elim (h r) fun a j g e => ?_) _)
    rw [List.mem_singleton.1 a] at e
    cases e
  · simp only [hostOn]
    rcases e : s[k]? with _ | r
    · exact h
    dsimp only
    split
    · exact h
    refine leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
    rw [mark_eq, Functor.map_map]
    have old := h r (List.mem_of_getElem? e)
    have key : Leaves (fun g => ∀ v, g = some v → v = f r.note.roles (hears c i bad peer r.note))
        (digestOf c (byFunction (G := G) f) i bad peer y.1 (r.run.party i).stage r.note) := by
      unfold digestOf
      split
      · intro v hv; cases hv; rfl
      · intro v hv; cases hv
    refine leaves_map _ (leaves_mono key fun g hg u hu => (List.mem_or_eq_of_mem_set hu).elim (h u) fun x j v hv => ?_)
    subst x
    dsimp only at hv ⊢
    by_cases one : (r.run.party i).stage = 1
    swap
    · obtain ⟨e₁, e₂, e₃⟩ := noteAfter_late c bad peer src y.1 i one (Checks c s r i d src) r.note g
      rw [e₃] at hv
      rw [e₁, e₂]
      exact old j v hv
    rw [noteAfter, if_pos one] at hv ⊢
    dsimp only at hv ⊢
    by_cases x : j = i
    · subst x
      rw [update_self] at hv ⊢
      exact hg v hv
    · rw [update_of_ne x] at hv ⊢
      exact old j v hv
  iterate 3 exact h
  simp only [hostOn]
  rcases e : s[k]? with _ | r
  · exact h
  dsimp only
  split
  · exact h
  · refine fun u hu => (List.mem_or_eq_of_mem_set hu).elim (h u) fun a => ?_
    rw [a]
    exact h r (List.mem_of_getElem? e)
end Finder
theorem toCollision_eq (h : Bytes → Str64) (code : Heard κ → Bytes) (B : Adversary G κ Yb α) :
    toCollision c C nm Mac F expandA h code B = (fun y => pick (entries code (y.2.map Run.note))) <$>
      B.serve (hostOn c C nm Mac F expandA (byHash h code) fun _ => draws) [] := by
  unfold toCollision play
  rw [via_map, via_serve]
  congr 2
  funext x s
  rw [host_eq]
  exact via_oracle _ fun _ => rfl
theorem picks {h : Bytes → Str64} {code : Heard κ → Bytes} (inj : Injective code) {s : Runs G κ Yb L}
    (fx : Fixed (fun ρ hs => h (code (ρ, hs))) s) (hc : Collides (s.map Run.note)) :
    (pick (entries code (s.map Run.note))).1 ≠ (pick (entries code (s.map Run.note))).2 ∧
      h (pick (entries code (s.map Run.note))).1 = h (pick (entries code (s.map Run.note))).2 := by
  have mem : ∀ z ∈ entries code (s.map Run.note), ∀ g, z.2 = some g → g = h z.1 := by
    intro z hz g e
    obtain ⟨_, hn, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    exact fx r hr i g e
  obtain ⟨n, hn, n', hn', i, i', g, e, e', ne⟩ := hc
  have at' {n : Note κ} (hn : n ∈ s.map Run.note) (i : Party) :
      (code (n.roles, n.heard i), n.digest i) ∈ entries code (s.map Run.note) :=
    List.mem_flatMap.2 ⟨n, hn, List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩⟩
  obtain ⟨z, hz, z', hz', ⟨p₁, p₂, p₃⟩, w⟩ := pick_spec (at' hn i) (at' hn' i')
    ⟨by rw [e]; rfl, e.trans e'.symm, fun x => ne (inj x)⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 p₁
  rw [w]
  exact ⟨p₃, (mem _ hz v hv).symm.trans (mem _ hz' v (p₂ ▸ hv))⟩
theorem finds : Finds := by
  intro G κ Yb _ _ L C nm Mac F expandA c h code α B inj
  have fx := leaves_serve (Inv := Fixed fun ρ hs => h (code (ρ, hs)))
    (host_fixed c C nm Mac F expandA fun ρ hs => h (code (ρ, hs))) B (s := []) nofun
  rw [chance_eq, collision, toCollision_eq, byHash]
  generalize B.serve _ [] = p at fx ⊢
  have e : (do let (x, x') ← (fun y : α × Runs G κ Yb L => pick (entries code (y.2.map Run.note))) <$> p
               pure (x ≠ x' ∧ (← (pure (h x) : OProg G κ Str64)) = (← pure (h x')))) =
      (fun y => (pick (entries code (y.2.map Run.note))).1 ≠ (pick (entries code (y.2.map Run.note))).2 ∧
        h (pick (entries code (y.2.map Run.note))).1 = h (pick (entries code (y.2.map Run.note))).2) <$> p := by
    rw [bind_map_left, ← bind_pure_comp]
    rfl
  rw [e]
  exact Env.pr_mono_map _ _ fun y hy => picks inj (law_leaves _ fx y hy)
end Nunatak.Engine.Keygen.Bind
