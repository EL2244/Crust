import Refine.GlazeJoined.Proof.Steer.Base
/-! # The places of largest low part -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

/-- y comes before x: it has the larger value, or the lower place at a tie. -/
def Before (f : ℕ → ℤ) (y x : ℕ) : Prop := f x < f y ∨ f x = f y ∧ y < x
/-- L lists in order the first n of the places below m. -/
structure Top (f : ℕ → ℤ) (n m : ℕ) (L : List ℕ) : Prop where
  (order : L.Pairwise (Before f)) (below : ∀ y ∈ L, y < m) (length : L.length = min n m) (all : L.length < n → ∀ x < m, x ∈ L)
  (rest : ∀ x < m, x ∉ L → ∀ y ∈ L, Before f y x)
variable {f : ℕ → ℤ} {n m : ℕ}
theorem Top.skip {A z} (h : Top f n m (A ++ [z])) (hn : A.length + 1 = n) (hz : f m ≤ f z) : Top f n (m + 1) (A ++ [z]) := by
  have l := h.length
  rw [List.length_append, List.length_singleton] at l
  refine ⟨h.order, fun y hy => (h.below y hy).trans (Nat.lt_succ_self _), by simp; omega, by simp; omega, fun x hx hx' y hy => ?_⟩
  by_cases c : x = m
  · have := h.below y hy
    rcases List.mem_append.1 hy with a | a
    · have := (List.pairwise_append.1 h.order).2.2 y a z (by simp)
      unfold Before at *; subst c; omega
    · obtain rfl := List.mem_singleton.1 a; unfold Before; subst c; omega
  · exact h.rest x (by omega) hx' y hy
theorem Top.insert {A₁ A₂ B} (h : Top f n m (A₁ ++ A₂ ++ B)) (hB : B = [] ∧ (A₁ ++ A₂).length < n ∨ ∃ z, B = [z] ∧ (A₁ ++ A₂).length + 1 = n ∧ f z < f m)
    (h1 : ∀ y ∈ A₁.getLast?, f m ≤ f y) (h2 : ∀ y ∈ A₂, f y < f m) : Top f n (m + 1) (A₁ ++ m :: A₂) := by
  have l := h.length
  obtain ⟨p12, -, pB⟩ := List.pairwise_append.1 h.order
  obtain ⟨p1, p2, q12⟩ := List.pairwise_append.1 p12
  have up : ∀ y ∈ A₁, Before f y m := fun y hy => by
    have lt := h.below y (by simp [hy])
    obtain ⟨C, z, rfl⟩ := (List.eq_nil_or_concat A₁).resolve_left (List.ne_nil_of_mem hy)
    have := h1 z (by simp)
    rw [List.concat_eq_append] at hy p1
    rcases List.mem_append.1 hy with a | a
    · have := (List.pairwise_append.1 p1).2.2 y a z (by simp)
      unfold Before at *; omega
    · obtain rfl := List.mem_singleton.1 a; unfold Before; omega
  refine ⟨List.pairwise_append.2 ⟨p1, List.pairwise_cons.2 ⟨fun y hy => .inl (h2 y hy), p2⟩, fun y hy x hx => ?_⟩, fun y hy => ?_, ?_, fun c x hx => ?_,
    fun x hx hx' y hy => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact up y hy
    · exact q12 y hy x hx
  · have := fun a => h.below y a
    simp only [List.mem_append, List.mem_cons] at hy this
    rcases hy with a | a | a
    · have := this (.inl (.inl a)); omega
    · omega
    · have := this (.inl (.inr a)); omega
  · rcases hB with ⟨rfl, c⟩ | ⟨z, rfl, c, -⟩ <;> simp only [List.length_append, List.length_cons, List.length_nil] at * <;> omega
  · rcases hB with ⟨rfl, d⟩ | ⟨z, rfl, d, -⟩
    · by_cases e : x = m
      · simp [e]
      · have := h.all (by simpa using d) x (by omega)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        tauto
    · simp only [List.length_append, List.length_cons] at c d; omega
  · simp only [List.mem_append, List.mem_cons, not_or] at hx' hy
    have xm : x < m := by omega
    by_cases c : x ∈ B
    · rcases hy with a | rfl | a
      · exact pB y (by simp [a]) x c
      · rcases hB with ⟨rfl, -⟩ | ⟨z, rfl, -, d⟩
        · cases c
        · exact .inl (List.mem_singleton.1 c ▸ d)
      · exact pB y (by simp [a]) x c
    · have out : x ∉ A₁ ++ A₂ ++ B := by simp [hx'.1, hx'.2.2, c]
      rcases hy with a | rfl | a
      · exact h.rest x xm out y (by simp [a])
      · rcases hB with ⟨rfl, d⟩ | ⟨z, rfl, -, d⟩
        · exact absurd (h.all (by simpa using d) x xm) out
        · have := h.rest x xm out z (by simp)
          unfold Before at *; omega
      · exact h.rest x xm out y (by simp [a])

def place (p : ℕ) : ℕ × ℕ := (p / 256, p % 256)
theorem grid_eq (k : ℕ) : grid k 256 = (List.range (256 * k)).map place := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Glaze.Steer.grid_succ, ih, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    exact congrArg _ (List.map_congr_left fun i hi => by have := List.mem_range.1 hi; simp only [place, Function.comp, Prod.mk.injEq]; omega)
theorem place_inj {a b : ℕ} (h : place a = place b) : a = b := by simp only [place, Prod.mk.injEq] at h; omega
theorem argmax_first {α : Type} {R : α → α → Prop} {g : α → ℤ} {l : List α} {y} (h : l.Pairwise R) (hy : y ∈ l)
    (h' : ∀ a ∈ l, g a < g y ∨ g a = g y ∧ ¬ R a y) : l.argmax g = some y := by
  refine List.argmax_eq_some_iff.2 ⟨hy, fun a ha => by have := h' a ha; omega, fun a ha le => not_lt.1 fun lt => ?_⟩
  have := List.pairwise_iff_getElem.1 h _ _ (List.idxOf_lt_length_iff.2 ha) (List.idxOf_lt_length_iff.2 hy) lt
  rw [List.getElem_idxOf, List.getElem_idxOf] at this
  exact ((h' a ha).resolve_left (by omega)).2 this
theorem near_top (S : Key) (lo : ℕ → ℕ → ℤ) {L : List ℕ} (h : Top (fun p => |lo (p / 256) (p % 256)|) n (256 * S.P.k) L) (j : ℕ) (hj : j ≤ L.length) :
    near S lo j = (L.take j).map place := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < L.length := hj
    rw [near, ih hj'.le, List.take_succ_eq_append_getElem hj', List.map_append, List.map_singleton]
    congr 2
    have split : L = L.take j ++ L[j] :: L.drop (j + 1) := by rw [← List.drop_eq_getElem_cons hj', List.take_append_drop]
    have po := h.order
    rw [split] at po
    obtain ⟨-, p2, p3⟩ := List.pairwise_append.1 po
    have first (p : ℕ) (hp : p < 256 * S.P.k) (out : p ∉ L.take j) : p = L[j] ∨ Before (fun p => |lo (p / 256) (p % 256)|) L[j] p := by
      by_cases c : p ∈ L
      · rw [split, List.mem_append, List.mem_cons] at c
        exact (c.resolve_left out).imp id ((List.pairwise_cons.1 p2).1 p)
      · exact .inr (h.rest p hp c _ (List.getElem_mem _))
    set G := (grid S.P.k 256).filter (· ∉ (L.take j).map place) with hG
    have mem (x) : x ∈ G ↔ ∃ p < 256 * S.P.k, p ∉ L.take j ∧ x = place p := by
      simp only [hG, grid_eq, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, not_exists, not_and]
      exact ⟨fun ⟨⟨p, a, b⟩, c⟩ => ⟨p, a, fun d => c p d b, b.symm⟩, fun ⟨p, a, b, c⟩ => ⟨⟨p, a, c.symm⟩, fun x d e => b (place_inj (e.trans c) ▸ d)⟩⟩
    have sorted : G.Pairwise fun a b => 256 * a.1 + a.2 < 256 * b.1 + b.2 := by
      rw [hG, grid_eq]
      exact (List.pairwise_map.2 (List.pairwise_lt_range.imp fun {a b} c => by simp only [place]; omega)).filter _
    have my : place L[j] ∈ G := (mem _).2 ⟨_, h.below _ (List.getElem_mem _), fun c => by
      have := p3 _ c L[j] List.mem_cons_self
      unfold Before at this; omega, rfl⟩
    rw [argmax_first sorted my fun a ha => ?_, Option.getD_some]
    obtain ⟨p, a1, a2, rfl⟩ := (mem a).1 ha
    rcases first p a1 a2 with rfl | c
    · exact .inr ⟨rfl, lt_irrefl _⟩
    · simp only [Before, place] at c ⊢; omega

abbrev Entry := I32 × Usize
theorem swap_next {T : Type} (s : Slice T) (C A : List T) (z x : T) (h : s.val = C ++ z :: x :: A) (a b : Usize) (ha : a.val = C.length)
    (hb : b.val = C.length + 1) : core.slice.Slice.swap s a b ⦃ t => t.val = C ++ x :: z :: A ⦄ := by
  have l : s.val.length = C.length + 2 + A.length := by rw [h]; simp; omega
  unfold core.slice.Slice.swap
  step as ⟨u, eu⟩
  step as ⟨v, ev⟩
  step as ⟨s1, e1⟩
  have : s1.val.length = s.val.length := by rw [e1]; simp
  step as ⟨s2, e2⟩
  rw [e2, e1, eu, ev]
  simp [h, ha, hb, List.set_append]
/-- The new entry moves up past all smaller ones. -/
theorem rise (body : Vec Entry × Usize → Result (ControlFlow (Vec Entry × Usize) (Vec Entry))) (size : I32)
    (hb : body = fun (v, a) => steer.nearest_loop0_loop0.body size v a) (A : List Entry) (x : Entry) (v : Vec Entry) (hv : v.val = A ++ [x]) (a : Usize)
    (ha : a.val = A.length) : loop body (v, a) ⦃ u => ∃ A₁ A₂, A = A₁ ++ A₂ ∧ u.val = A₁ ++ x :: A₂ ∧ (∀ y ∈ A₁.getLast?, size.val ≤ y.1.val) ∧
      ∀ y ∈ A₂, y.1.val < size.val ⦄ := by
  subst hb
  refine loop.spec_decr_nat (fun s => s.2.val) (fun s => ∃ A₁ A₂, A = A₁ ++ A₂ ∧ s.1.val = A₁ ++ x :: A₂ ∧ s.2.val = A₁.length ∧
    ∀ y ∈ A₂, y.1.val < size.val) _ _ _ ?_ ⟨A, [], by simp, hv, ha, nofun⟩
  rintro ⟨v, a⟩ ⟨A₁, A₂, e1, e2, e3, e4⟩
  dsimp only at e2 e3 ⊢
  simp only [steer.nearest_loop0_loop0.body, lift]
  split
  · rename_i c
    have c : 0 < a.val := by scalar_tac
    obtain ⟨C, z, rfl⟩ := (List.eq_nil_or_concat A₁).resolve_left (by rintro rfl; simp at e3; omega)
    rw [List.concat_eq_append] at *
    rw [List.length_append, List.length_singleton] at e3
    have lv : v.val.length = C.length + 2 + A₂.length := by rw [e2]; simp; omega
    step as ⟨i, ei⟩
    have ci : i.val = C.length := by omega
    step with vec_read v i (by omega) as ⟨y1, y2, ey⟩
    have gz : (y1, y2) = z := by rw [ey, e2, ci]; simp
    subst gz
    split
    · rename_i d
      simp only [alloc.vec.Vec.deref_mut, bind_tc_ok]
      step as ⟨i2, e5⟩
      step with swap_next v.slice C A₂ (y1, y2) x (e2.trans (by simp)) i2 a (by omega) e3 as ⟨s1, e6⟩
      step as ⟨a1, e10⟩
      refine ⟨⟨C, (y1, y2) :: A₂, by simp [e1], e6, by omega, fun y hy => ?_⟩, by omega⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact d
        · exact e4 y hy
    · rename_i d
      exact (spec_ok _).2 ⟨_, _, e1, e2, fun y hy => by
        rw [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hy
        subst hy; exact not_lt.1 d, e4⟩
  · rename_i c
    have : A₁ = [] := List.length_eq_zero_iff.1 (by scalar_tac)
    exact (spec_ok _).2 ⟨_, _, e1, e2, by simp [this], e4⟩

theorem nearest_spec (lo : Slice (Std.Array I32 256#usize)) (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 8) (g : ℕ → ℕ → ℤ) (h : Has (·.val) lo.val k g)
    (hg : ∀ r i, |g r i| < 2 ^ 30) (n : Usize) (hn : n.val = 10) : steer.nearest lo n ⦃ v =>
      Top (fun p => |g (p / 256) (p % 256)|) 10 (256 * k) (nats v.val) ⦄ := by
  set f : ℕ → ℤ := fun p => |g (p / 256) (p % 256)| with hf
  have big := usize_big
  have ll : lo.len.val = k := by simpa using h.1
  unfold steer.nearest
  step as ⟨i1, e1⟩
  unfold steer.nearest_loop0
  refine spec_bind (index_loop _ (fun m (v : Vec Entry) => Top f 10 m (v.val.map (·.2.val)) ∧ ∀ y ∈ v.val, y.1.val = f y.2.val)
    (fun v => Top f 10 (256 * k) (v.val.map (·.2.val))) _ _ _ (by simp) ⟨⟨.nil, nofun, rfl, nofun, nofun⟩, nofun⟩ ?_ ?_) fun v hv => ?_
  · rintro p it it' v hp e ⟨a, b⟩
    have lv : v.val.length ≤ 10 := by have := a.length; rw [List.length_map] at this; omega
    simp only [steer.nearest_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    step with slice_read lo i (by rw [h.1]; omega) as ⟨row, er⟩
    step with read_spec row j (by omega : j.val < 256) as ⟨x, ex⟩
    have gx : x.val = g (p.val / 256) (p.val % 256) := by rw [ex, er, ei, ej]; exact h.2 _ (by omega) _ (by omega)
    refine spec_bind (?_ : WP.spec _ fun s : I32 => s.val = f p.val) fun size hs => ?_
    · have := abs_lt.1 (gx ▸ hg _ _)
      unfold core.num.I32.abs
      simp only [f, ← gx]
      split
      · step as ⟨y, e⟩
        rw [e, abs_of_neg ‹_›]
      · exact (spec_ok _).2 (abs_of_nonneg (by omega)).symm
    have put (body) (hb : body = fun (v, a) => steer.nearest_loop0_loop0.body size v a) (B : List Entry) (eB : v.val = v.val.take 9 ++ B)
        (hB : B = [] ∧ v.val.length < 10 ∨ ∃ z, B = [z] ∧ v.val.length = 10 ∧ z.1.val < size.val) :
        (do let i4 ← n - 1#usize
            let near1 ← alloc.vec.Vec.truncate Global v i4
            let near2 ← alloc.vec.Vec.push near1 (size, p)
            let a ← alloc.vec.Vec.len near2 - 1#usize
            let near3 ← loop body (near2, a)
            ok (cont (it', near3)) : Result (ControlFlow (Span × Vec Entry) (Vec Entry))) ⦃ r => ∃ s', r = cont (it', s') ∧
          Top f 10 (p.val + 1) (s'.val.map (·.2.val)) ∧ ∀ y ∈ s'.val, y.1.val = f y.2.val ⦄ := by
      step as ⟨i4, e4⟩
      step as ⟨v1, ev1⟩
      rw [show i4.val = 9 by omega] at ev1
      have l1 : v1.val.length ≤ 9 := by rw [ev1]; simp
      step as ⟨v2, ev2⟩
      have l2 : v2.len.val = v1.val.length + 1 := by simp [ev2]
      step as ⟨a', ea⟩
      step with rise body size hb v1.val (size, p) v2 ev2 a' (by omega) as ⟨A₁, A₂, u, u1, u2, u3, u4⟩
      rw [← ev1, u1] at eB
      have sub (y) (hy : y ∈ A₁ ∨ y ∈ A₂ ∨ y ∈ B) : y.1.val = f y.2.val := b y (by rw [eB]; simpa [or_assoc] using hy)
      refine ⟨_, rfl, ?_, fun y hy => ?_⟩
      · rw [eB, List.map_append, List.map_append] at a
        rw [u2, List.map_append, List.map_cons]
        have len := congrArg List.length eB
        refine a.insert ?_ (fun y hy => ?_) fun y hy => ?_
        · rcases hB with ⟨rfl, c⟩ | ⟨z, rfl, c, d⟩
          · exact .inl ⟨rfl, by simp at len ⊢; omega⟩
          · exact .inr ⟨_, rfl, by simp at len ⊢; omega, by rw [← sub z (by simp), ← hs]; exact d⟩
        · rw [List.getLast?_map] at hy
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
          rw [← hs, ← sub z (.inl (List.mem_of_getLast? hz))]; exact u3 z hz
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          rw [← hs, ← sub z (.inr (.inl hz))]; exact u4 z hz
      · rw [u2, List.mem_append, List.mem_cons] at hy
        rcases hy with c | rfl | c
        · exact sub y (.inl c)
        · exact hs
        · exact sub y (.inr (.inl c))
    split
    · rename_i c
      have c : v.val.length < 10 := by scalar_tac
      exact put _ rfl [] (by rw [List.take_of_length_le (by omega), List.append_nil]) (.inl ⟨rfl, c⟩)
    · rename_i c
      have c : v.val.length = 10 := by scalar_tac
      rw [if_pos (by scalar_tac)]
      step as ⟨i4, e4⟩
      step with vec_read v i4 (by omega) as ⟨z1, z2, ez⟩
      have eB : v.val = v.val.take 9 ++ [(z1, z2)] := by
        rw [ez, show i4.val = 9 by omega, getElem!_pos v.val 9 (by omega), ← List.take_succ_eq_append_getElem, List.take_of_length_le (by omega)]
      split
      · rename_i d; exact put _ rfl _ eB (.inr ⟨_, rfl, c, d⟩)
      · rename_i d
        refine (spec_ok _).2 ⟨_, rfl, ?_, b⟩
        have z := b (z1, z2) (by rw [ez, getElem!_pos v.val _ (by omega)]; exact List.getElem_mem _)
        rw [eB, List.map_append, List.map_singleton] at a ⊢
        exact a.skip (by simp; omega) (by rw [← hs, ← z]; exact not_lt.1 d)
  · rintro it it' v e ⟨a, -⟩
    simp only [steer.nearest_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [e1, ll] at a⟩
  have lv : v.val.length = 10 := by have := hv.length; rw [List.length_map] at this; omega
  unfold steer.nearest_loop1
  refine index_loop _ (fun m (o : Vec Usize) => nats o.val = (v.val.map (·.2.val)).take m) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' o hj e a
    have lo : o.val.length ≤ j.val := by have := congrArg List.length a; simp [nats] at this; omega
    simp only [steer.nearest_loop1.body, e, bind_tc_ok]
    step as ⟨z1, z2, ez⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, List.take_succ_eq_append_getElem (by simp; omega), ← a, List.getElem_map, ← ez]
    simp [nats]
  · intro it it' o e a
    simp only [steer.nearest_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [a, List.take_of_length_le (by simp; omega)]⟩

end Refine.GlazeJoined.Steers
