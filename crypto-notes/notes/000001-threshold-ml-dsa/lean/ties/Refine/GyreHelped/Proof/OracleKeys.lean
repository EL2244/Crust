import Refine.GyreHelped.Proof.OracleGather
/-! # Hidden keys: their points are apart until the forger calls one -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

variable {N : ℕ}

/-- The calls at a point that some keys would hide. -/
def shaped {C : Finset (Fin N)} : Spot C → Bool
  | .pub z => decide (∃ key, Hid C key z)
  | _ => false

section Inputs
variable {C : Finset (Fin N)} (hN : N ≤ 1024)
include hN
theorem le4_inj {a b : Fin N} (h : le 4 a.val = le 4 b.val) : a = b :=
  Fin.ext (le_inj (by have := a.2; omega) (by have := b.2; omega) h)
theorem padInp_inj {k k' d d' : Bytes} {a b a' b' : Fin N} (h : padInp k a b d = padInp k' a' b' d') :
    k = k' ∧ min a b = min a' b' ∧ max a b = max a' b' ∧ d = d' := by
  simp only [padInp, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at h
  exact ⟨h.1, le4_inj hN h.2.1, le4_inj hN h.2.2.1, h.2.2.2⟩
theorem hon_inj {k k' d d' : Bytes} {x y : Hon C} (h : padInp k x.1.1 x.1.2 d = padInp k' y.1.1 y.1.2 d') : k = k' ∧ x = y ∧ d = d' := by
  obtain ⟨h1, h2, h3, h4⟩ := padInp_inj hN h
  rw [min_eq_left x.2.1.le, min_eq_left y.2.1.le] at h2
  rw [max_eq_right x.2.1.le, max_eq_right y.2.1.le] at h3
  exact ⟨h1, Subtype.ext (Prod.ext h2 h3), h4⟩
theorem drawInp_inj {k k' d d' : Bytes} {j j' : Fin N} (h : drawInp k d j = drawInp k' d' j') : k = k' ∧ d = d' ∧ j = j' := by
  simp only [drawInp, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at h
  exact ⟨h.1, h.2.1, le4_inj hN h.2.2⟩
omit hN in
theorem pad_ne_draw {k k' d d' : Bytes} {a b j : Fin N} : padInp k a b d ≠ drawInp k' d' j := fun h =>
  absurd (congrArg Prod.fst h) (show label "pad" ≠ label "draw" by decide)
end Inputs

section Fixed
variable {C : Finset (Fin N)} (key : Fin N → Fin N → Bytes)
/-- The input of the stream of an honest pair. -/
abbrev pin (d : Bytes) (x : Hon C) : Inp := padInp (key x.1.1 x.1.2) x.1.1 x.1.2 d
/-- The table of points against the table of spots. -/
structure Apart (T : Table N) (T' : Tab (Spot.V (C := C))) : Prop where
  pub : ∀ z, ¬ Hid C key z → T z = T' (.pub z)
  head : ∀ d x, T (.head (pin key d x)) = (T' (.grp d)).map fun u => (u x).1
  tail : ∀ d x, T (.tail (pin key d x)) = (T' (.grp d)).map fun u => (u x).2
  seed : ∀ d (j : {j // j ∉ C}), T (.head (drawInp (key j j) d j.1)) = T' (.seed d j)
/-- A hidden point was called as a public one. -/
def Hit (T' : Tab (Spot.V (C := C))) : Prop := ∃ z, Hid C key z ∧ T' (.pub z) ≠ none
variable {key}
theorem hid_head (d) (x : Hon C) : Hid C key (.head (pin key d x)) := .inl ⟨x, d, .inl rfl⟩
theorem hid_tail (d) (x : Hon C) : Hid C key (.tail (pin key d x)) := .inl ⟨x, d, .inr rfl⟩
theorem hid_seed (d) (j : {j // j ∉ C}) : Hid C key (.head (drawInp (key j j) d j.1)) := .inr ⟨j, j.2, d, rfl⟩

theorem Hit.stays (z : Spot C) {T'} (h : Hit key T') : ∀ r ∈ (lawOf (peek Spot.law z T')).support, Hit key r.2 := fun r hr => by
  rw [lawOf_peek] at hr
  obtain ⟨y, h1, h2⟩ := h
  refine ⟨y, h1, ?_⟩
  rw [(mem_ro _ hr).1]
  by_cases c : Spot.pub y = z
  · subst c; simp
  · rwa [update_of_ne c]

theorem Sim.then_right {α β γ : Type} {Rel : α → β → Prop} {Rel₂ : α → γ → Prop} {p : Pg α} {q : Pg β} {g : β → γ} (h : Sim Rel p q)
    (i : ∀ a b, Rel a b → Rel₂ a (g b)) : Sim Rel₂ p (q >>= fun b => Pure.pure (g b)) := by
  simpa only [bind_pure] using h.bind (f := Pure.pure) fun a b r => Sim.pure (i a b r)
theorem apart_step (hN : N ≤ 1024) (z : Spot C) {T T'} (h : Apart key T T') :
    Sim (fun r r' => (r.1 = r'.1 ∧ Apart key r.2 r'.2) ∨ Hit key r'.2) ((ren key z).serve (peek (Point.law N)) T) (peek Spot.law z T') := by
  cases z with
  | pub z =>
    rw [ren, serve_call]
    by_cases c : Hid C key z
    · refine Coupled.of_forall _ fun r hr _ => .inr ⟨z, c, ?_⟩
      rw [show Env.closed.law _ = _ from lawOf_peek _ _ _] at hr
      rw [(mem_ro _ hr).1]; simp
    have e := h.pub z c
    have ne {y} (hy : Hid C key y) : y ≠ z := fun t => c (t ▸ hy)
    rcases e' : T z with _ | v
    · rw [peek_none _ e', peek_none _ (e ▸ e')]
      refine Sim.same (sample (z.law N)) fun v => .pure (.inl ⟨rfl, fun y hy => ?_, fun d x => ?_, fun d x => ?_, fun d j => ?_⟩) <;> dsimp only
      · by_cases t : y = z
        · subst t; simp only [update_self]
        · rw [update_of_ne t, update_of_ne (by simpa using t), h.pub y hy]
      · rw [update_of_ne (ne (hid_head d x)), update_of_ne (by simp), h.head]
      · rw [update_of_ne (ne (hid_tail d x)), update_of_ne (by simp), h.tail]
      · rw [update_of_ne (ne (hid_seed d j)), update_of_ne (by simp), h.seed]
    · rw [peek_some _ e', peek_some _ (e ▸ e')]
      exact .pure (.inl ⟨rfl, h⟩)
  | seed d j =>
    rw [ren, serve_call]
    have e := h.seed d j
    rcases e' : T (.head (drawInp (key j j) d j.1)) with _ | v
    · rw [peek_none _ e', peek_none _ (e ▸ e')]
      refine Sim.same (sample (unif Head)) fun v => .pure (.inl ⟨rfl, fun y hy => ?_, fun d x => ?_, fun d x => ?_, fun d' j' => ?_⟩) <;> dsimp only
      · rw [update_of_ne fun t => hy (by rw [t]; exact hid_seed d j), update_of_ne (by simp), h.pub y hy]
      · rw [update_of_ne fun t => pad_ne_draw (Point.head.inj t), update_of_ne (by simp), h.head]
      · rw [update_of_ne (by simp), update_of_ne (by simp), h.tail]
      · by_cases t : d' = d ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := t; simp only [update_self]
        · rw [update_of_ne fun u => t (by
            obtain ⟨-, u1, u2⟩ := drawInp_inj hN (Point.head.inj u); exact ⟨u1, Subtype.ext u2⟩), update_of_ne (by simpa using t), h.seed]
    · rw [peek_some _ e', peek_some _ (e ▸ e')]
      exact .pure (.inl ⟨rfl, h⟩)
  | grp d =>
    change Sim _ ((gather (both (pin key d) N) univ.toList).serve _ T) _
    rcases e : T' (.grp d) with _ | u
    · rw [peek_none _ e]
      have fresh := gather_fresh (pin (C := C) key d) (T := T) (fun x y t => (hon_inj hN t).2.1) (nodup_toList univ) fun x _ =>
        ⟨by rw [h.head, e]; rfl, by rw [h.tail, e]; rfl⟩
      refine Sim.then_right (g := fun u => (u, update T' (.grp d) (some u))) fresh fun r u ⟨e1, e2⟩ =>
        .inl ⟨funext fun x => (e1 x (by simp)).1, fun y hy => ?_, fun d' x => ?_, fun d' x => ?_, fun d' j => ?_⟩
      all_goals dsimp only
      · rw [e2 y fun x _ => ⟨fun t => hy (t ▸ hid_head d x), fun t => hy (t ▸ hid_tail d x)⟩, update_of_ne (by simp), h.pub y hy]
      · by_cases t : d' = d
        · subst t; rw [(e1 x (by simp)).2.1, update_self]; rfl
        · rw [e2 _ fun y _ => ⟨fun u => t (hon_inj hN (Point.head.inj u)).2.2, by simp⟩, update_of_ne (by simpa using t), h.head]
      · by_cases t : d' = d
        · subst t; rw [(e1 x (by simp)).2.2, update_self]; rfl
        · rw [e2 _ fun y _ => ⟨by simp, fun u => t (hon_inj hN (Point.tail.inj u)).2.2⟩, update_of_ne (by simpa using t), h.tail]
      · rw [e2 _ fun y _ => ⟨fun u => pad_ne_draw (Point.head.inj u).symm, by simp⟩, update_of_ne (by simp), h.seed]
    · rw [peek_some _ e, gather_known (pin key d) (u := u) fun x _ => ⟨by rw [h.head, e]; rfl, by rw [h.tail, e]; rfl⟩]
      exact .pure (.inl ⟨by simp, h⟩)

theorem apart_start (T : Table N) : Apart key T (emb C T) ∨ Hit key (emb C T) := by
  by_cases c : Hit key (emb C T)
  · exact .inr c
  have none {z} (hz : Hid C key z) : T z = none := by_contra fun t => c ⟨z, hz, t⟩
  exact .inl ⟨fun _ _ => rfl, fun d x => none (hid_head d x), fun d x => none (hid_tail d x), fun d j => none (hid_seed d j)⟩

theorem fixed_le {α : Type} (hN : N ≤ 1024) (X : Split C α) (T : Table N) {F : α → ℝ≥0∞} (h1 : ∀ a, F a ≤ 1) :
    mean (lawWith (ro (Point.law N)) (X.via (ren key)) T) (fun r => F r.1) ≤
      mean (lawWith (ro Spot.law) X (emb C T)) fun r => F r.1 + ind (Hit key r.2) := by
  have := Sim.serve_bad (fun z T' h => Hit.stays (key := key) z h) (fun z T T' h => apart_step hN z h) X (apart_start T)
    (fun r => F r.1) (fun r => F r.1 + ind (Hit key r.2)) (fun r => h1 _) fun r r' e => by
      rcases e with ⟨e, -⟩ | e
      · rw [e]; exact le_self_add
      · rw [ind_pos e]; exact (h1 _).trans le_add_self
  rw [one_mul, add_zero, ← serve_via] at this
  rwa [← lawOf_serve_peek, ← lawOf_serve_peek]
end Fixed

theorem hid_chance (hN : N ≤ 1024) (C : Finset (Fin N)) (pair : Pairs N (Fin 32 → Fin 256)) (z : Point) :
    mean (unif (Pairs N (Fin 32 → Fin 256))) (fun hidden => ind (Hid C (pairKey C pair hidden) z)) ≤ (2 ^ 256)⁻¹ := by
  have pk (hidden) (x : Hon C) : pairKey C pair hidden x.1.1 x.1.2 = ofFn (hidden x.1.1 x.1.2) := by
    rw [pairKey, if_neg (not_or.2 x.2.2), min_eq_left x.2.1.le, max_eq_right x.2.1.le]
  have sk (hidden) {j} (hj : j ∉ C) : pairKey C pair hidden j j = ofFn (hidden j j) := by
    rw [pairKey, if_neg (by simpa using hj), min_self, max_self]
  by_cases c : ∃ h₀, Hid C (pairKey C pair h₀) z
  swap
  · exact mean_le _ fun hidden _ => (ind_neg fun t => c ⟨hidden, t⟩).le.trans bot_le
  obtain ⟨h₀, c⟩ := c
  obtain ⟨a, b, one⟩ : ∃ a b, ∀ h, Hid C (pairKey C pair h) z → h a b = h₀ a b := by
    rcases c with ⟨x, d, c⟩ | ⟨j, hj, d, rfl⟩
    · refine ⟨x.1.1, x.1.2, fun h t => ?_⟩
      have : ∃ (y : Hon C) (d' : Bytes), pin (pairKey C pair h₀) d x = pin (pairKey C pair h) d' y := by
        rcases c with rfl | rfl <;> rcases t with ⟨y, d', t | t⟩ | ⟨j, -, d', t⟩
        exacts [⟨y, d', Point.head.inj t⟩, (by cases t), absurd (Point.head.inj t) pad_ne_draw, (by cases t), ⟨y, d', Point.tail.inj t⟩, (by cases t)]
      obtain ⟨y, d', t⟩ := this
      obtain ⟨t1, rfl, -⟩ := hon_inj hN t
      rw [pk, pk] at t1
      exact (List.ofFn_injective t1).symm
    · refine ⟨j, j, fun h t => ?_⟩
      rcases t with ⟨y, d', t | t⟩ | ⟨j', -, d', t⟩
      · exact absurd (Point.head.inj t).symm pad_ne_draw
      · cases t
      · obtain ⟨t1, -, rfl⟩ := drawInp_inj hN (Point.head.inj t)
        rw [sk _ hj, sk _ hj] at t1
        exact (List.ofFn_injective t1).symm
  have law := Layer.map_unif_onto (AddMonoidHom.mk' (fun h : Pairs N (Fin 32 → Fin 256) => h a b) fun _ _ => rfl) fun w => ⟨fun _ _ => w, rfl⟩
  calc _ ≤ mean (unif (Pairs N (Fin 32 → Fin 256))) fun h => ind (h a b = h₀ a b) := mean_mono _ fun h _ => ind_mono (one h)
    _ = mean (unif (Fin 32 → Fin 256)) fun w => ind (w = h₀ a b) := by rw [← law, mean_map]; rfl
    _ = (2 ^ 256)⁻¹ := by
      rw [mean_ind_eq, unif_apply, show Fintype.card (Fin 32 → Fin 256) = 256 ^ 32 by simp, Nat.cast_pow,
        show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-- The public points in the table that some keys would hide. -/
def called (C : Finset (Fin N)) (T' : Tab (Spot.V (C := C))) : Set Point := {z | (∃ key, Hid C key z) ∧ T' (.pub z) ≠ none}
theorem called_grows {C : Finset (Fin N)} (x : Spot C) (T') : ∀ r ∈ (ro Spot.law x T').support,
    (called C r.2).encard ≤ (called C T').encard + (1 * (shaped x).toNat : ℕ) := fun r hr => by
  rw [(mem_ro _ hr).1]
  have off : (∀ z, (∃ key, Hid C key z) → Spot.pub z ≠ x) → (called C (update T' x (some r.1))).encard ≤ (called C T').encard + (1 * (shaped x).toNat : ℕ) :=
    fun h => (Set.encard_le_encard (t := called C T') fun z hz => ⟨hz.1, by have := hz.2; rwa [update_of_ne (h z hz.1)] at this⟩).trans le_self_add
  cases x with
  | pub y =>
    by_cases c : ∃ key, Hid C key y
    · refine (Set.encard_le_encard (t := insert y (called C T')) fun z hz => ?_).trans ((Set.encard_insert_le _ _).trans (by simp [shaped, c]))
      by_cases t : z = y
      · exact .inl t
      · exact .inr ⟨hz.1, by have := hz.2; rwa [update_of_ne (by simpa using t)] at this⟩
    · exact off fun z hz t => c (Spot.pub.inj t ▸ hz)
  | grp d => exact off fun _ _ => by simp
  | seed d j => exact off fun _ _ => by simp

theorem keys_le {α : Type} (hN : N ≤ 1024) (C : Finset (Fin N)) (pair : Pairs N (Fin 32 → Fin 256)) (X : Split C α) {Q₀ Q : ℕ}
    (hX : X.Calls shaped Q) (T : Table N) (hT : Tab.size T ≤ Q₀) {F : α → ℝ≥0∞} (h1 : ∀ a, F a ≤ 1) :
    mean (unif (Pairs N (Fin 32 → Fin 256))) (fun hidden =>
        mean (lawWith (ro (Point.law N)) (X.via (ren (pairKey C pair hidden))) T) fun r => F r.1) ≤
      mean (lawWith (ro Spot.law) X (emb C T)) (fun r => F r.1) + (Q₀ + Q : ℕ) * (2 ^ 256)⁻¹ := by
  refine (mean_mono _ fun hidden _ => fixed_le hN X T h1).trans ?_
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  rw [mean_add, mean_const]
  gcongr
  have size : (called C r.2).encard ≤ (Q₀ + Q : ℕ) := by
    refine (lawWith_grows (μ := fun T' => (called C T').encard) called_grows hX.law _ r hr).trans ?_
    rw [one_mul, Nat.cast_add]
    gcongr
    exact (Set.encard_le_encard fun z hz => hz.2).trans hT
  have hf := Set.finite_of_encard_le_coe size
  have hc : hf.toFinset.card ≤ Q₀ + Q := by rw [hf.encard_eq_coe_toFinset_card] at size; exact_mod_cast size
  calc _ ≤ mean (unif (Pairs N (Fin 32 → Fin 256))) fun hidden => ind (∃ z ∈ hf.toFinset, Hid C (pairKey C pair hidden) z) :=
        mean_mono _ fun hidden _ => ind_mono fun ⟨z, h1, h2⟩ => ⟨z, hf.mem_toFinset.2 ⟨⟨_, h1⟩, h2⟩, h1⟩
    _ ≤ ∑ z ∈ hf.toFinset, mean _ fun hidden => ind (Hid C (pairKey C pair hidden) z) := mean_ind_exists_le ..
    _ ≤ ∑ _z ∈ hf.toFinset, (2 ^ 256)⁻¹ := sum_le_sum fun z _ => hid_chance hN C pair z
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr

section Calls
variable {C : Finset (Fin N)}
theorem pub_calls {α : Type} {p : Reading N α} (h : p.Calls (fun z => decide (∃ key, Hid C key z)) 0) : (pub p : Split C α).Calls shaped 0 :=
  Prog.Calls.via (k := 1) (o' := shaped) (g := fun z => call (R := Spot.V) (.pub z))
    (fun z => (Prog.Calls.call _).mono (by simp [shaped])) h
theorem chain_calls (id msg l) : (chain id msg l : Reading N _).Calls (fun z => decide (∃ key, Hid C key z)) 0 := by
  have dig (z) : (call (R := Point.V N) (.dig z)).Calls (fun z => decide (∃ key, Hid C key z)) 0 :=
    .call_zero (by simp [Hid]) 0
  induction l with
  | nil => exact (dig _).bind fun _ => .pure _ 0
  | cons r l ih => exact ih.bind fun _ => (dig _).bind fun _ => .pure _ 0
theorem padFrom_calls (hN : N ≤ 1024) (key j d) {l : List (Fin N)} (hl : ∀ i ∈ l, i ∈ C) :
    (padFrom key j d l).Calls (fun z => decide (∃ key, Hid C key z)) 0 := by
  induction l with
  | nil => exact .pure _ 0
  | cons i l ih =>
    have ne (x : Hon C) (k d') : padInp (key i) j i d ≠ padInp k x.1.1 x.1.2 d' := fun t => by
      obtain ⟨-, h2, h3, -⟩ := padInp_inj hN t
      rw [min_eq_left x.2.1.le] at h2
      rw [max_eq_right x.2.1.le] at h3
      have hi := hl i List.mem_cons_self
      rcases le_total j i with c | c
      · exact x.2.2.2 (by rw [← h3, max_eq_right c]; exact hi)
      · exact x.2.2.1 (by rw [← h2, min_eq_right c]; exact hi)
    refine (Prog.Calls.call_zero ?_ 0).bind fun _ => (Prog.Calls.call_zero ?_ 0).bind fun _ =>
      (ih fun k hk => hl k (List.mem_cons_of_mem _ hk)).bind fun _ => .pure _ 0
    all_goals
      refine decide_eq_false ?_
      rintro ⟨k, ⟨x, d', t | t⟩ | ⟨j', -, d', t⟩⟩ <;>
        first | exact ne x _ _ (Point.head.inj t) | exact ne x _ _ (Point.tail.inj t) | exact pad_ne_draw (Point.head.inj t) | cases t
theorem lock_calls (d) (j : Fin N) (g) : (call (R := Spot.V (C := C)) (.pub (.head (lockInp d j g)))).Calls shaped 0 := by
  refine .call_zero ?_ 0
  simp only [shaped, decide_eq_false_iff_not]
  rintro ⟨k, ⟨x, d', t | t⟩ | ⟨j', -, d', t⟩⟩
  · exact absurd (congrArg Prod.fst (Point.head.inj t)) (show label "lock" ≠ label "pad" by decide)
  · cases t
  · exact absurd (congrArg Prod.fst (Point.head.inj t)) (show label "lock" ≠ label "draw" by decide)
end Calls
theorem relay_zero {P : Setting} {C : Finset (Fin P.N)} {τ ω : Type} {st j small step} {known : Option τ} {ans : τ → Split C (Bytes × ω)}
    (h : ∀ x, (ans x).Calls shaped 0) : (relayWith C st j small step known ans).Calls shaped 0 := by
  unfold relayWith
  refine .ite (.pure _ 0) (.ite (.pure _ 0) ?_)
  split
  · exact (h _).bind fun _ => .pure _ 0
  · exact .pure _ 0
theorem answer_zero {P : Setting} {C key} {ρ : Type} {ids j a msg replies} {back : Bytes → Split C (ρ × Recs P)} {out}
    (h : ∀ d, (back d).Calls shaped 0) : (answer P C key ids j a msg replies back out).Calls shaped 0 :=
  (pub_calls (chain_calls _ _ _)).bind fun d => (h d).bind fun _ =>
    (pub_calls (padFrom_calls P.signers.2.2 _ _ _ fun _ hi => of_decide_eq_true (List.mem_filter.1 hi).2)).bind fun _ => .pure _ 0

theorem mid_calls (P : Setting) (C K share key) (B : Prog (Query P.N) Query.Reply (Bytes × Bytes)) {Q : ℕ}
    (hB : B.Calls Query.isHash Q) (st) : (B.serve (mid P C K share key) st).Calls shaped Q := by
  have grp (d) : (call (R := Spot.V (C := C)) (.grp d)).Calls shaped 0 := .call_zero rfl 0
  rw [← one_mul Q]
  refine Prog.Calls.serve (fun x st => ?_) hB st
  cases x with
  | handoff id d S named coord => exact .ite (.pure _ 0) fun _ _ _ _ => trivial
  | round1 j msg b =>
    refine relay_zero fun a => answer_zero fun d => ?_
    unfold back1
    split
    · exact .ite ((grp d).bind fun _ => .pure _ 0) (.pure _ 0)
    · exact .pure _ 0
  | round2 j b =>
    refine relay_zero fun a => answer_zero fun d => ?_
    unfold back2
    split
    · split
      · exact .ite ((grp d).bind fun _ => .pure _ 0) (.pure _ 0)
      · exact .pure _ 0
    · exact .pure _ 0
  | round3 j b =>
    simp only [mid]
    split
    · exact .pure _ 0
    refine relay_zero fun a => answer_zero fun d => ?_
    unfold back3
    split
    · split
      · exact .ite (.ite ((Prog.Calls.call_zero rfl 0).bind fun _ => (lock_calls _ _ _).bind fun _ => (grp d).bind fun _ => .pure _ 0)
          (.pure _ 0)) (.pure _ 0)
      · exact .pure _ 0
    · exact .pure _ 0
  | hash z => exact (Prog.Calls.call_one _).map
end Refine.GyreHelped
