import Refine.MoulinMajority.Proof.Packed.Field
import Refine.MoulinMajority.Proof.Packed.State
import Rust.MoulinMajority.Funs.PackedMod
open Moulin Moulin.Proof.Nonce MoulinMajority.Packed
/-! # The products of signs, and claims under plain masks -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Eng (RelationsIs Writing Pending)
variable {G : MoulinMajority.Setup} {t : MoulinMajority.Task G} {v : MoulinMajority.Dealt} {p : packed.Packed} {seen : List MoulinMajority.OpenedRelation} {wait : List Pending} {cur : List (MoulinMajority.Affine × MoulinMajority.Affine)}

/-- The state holds the dealt plain points, and the roots with their inverses. -/
structure Signed (p : packed.Packed) (t : MoulinMajority.Task G) (v : MoulinMajority.Dealt) : Prop where
  layout : LayoutIs p.l t
  plain : Fps p.work.plain.val (count t false).1 (v false)
  given : ∃ n, 2 * roots t ≤ n ∧ Fps p.given.val n fun e => v false ((count t false).1 + e)
/-- The state with other relations on plain points. -/
abbrev written (p : packed.Packed) (r : relations.Relations) : packed.Packed := { p with work := { p.work with relations := r } }

@[step] theorem half_spec : engine.HALF ⦃ x => Fp1 x (2 : Fp)⁻¹ ⦄ := by
  unfold engine.HALF
  step as ⟨p, hp⟩; step as ⟨p1, hp1⟩
  have e1 : p1.val = (P : ℤ) := by
    rw [← hp, hp1]
    simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 p (by rw [hp]; simp [P]; scalar_tac)
  have : P = 16476570255361 + 0 := by simp [P]
  step as ⟨p2, hp2⟩; step as ⟨p3, hp3⟩
  refine spec_mono (Pts.from_p p3 (k := 8238285127681) (by rw [hp3, hp2, e1]; simp [P])) fun x hx => Pts.fp1_congr hx ?_
  exact eq_inv_of_mul_eq_one_left (by decide +kernel)
theorem in_block_spec (h : LayoutIs p.l t) (n e q : Usize) (hn : n.val ≤ 32) (he : e.val ≤ 32) (hq : q.val < 2 ^ 20) :
    p.in_block n e q ⦃ r => r.val = inBlock t n.val e.val q.val ⦄ := by
  have F := h.facts; have m := h.max; have := F.c_le; have := F.c_pos; have ec := h.c
  have pa : hadamard.PALEY.val = 44 := by unfold hadamard.PALEY; rfl
  have : hadamard.PALEY.val * p.l.c.val = 44 * polysPerUnit t := by rw [pa, ec]
  unfold packed.Packed.in_block
  step as ⟨b, hb⟩; step as ⟨i, hi⟩
  have : n.val * i.val ≤ 32 * 2 ^ 20 := Nat.mul_le_mul hn (by rw [hi]; exact (Nat.div_le_self _ _).trans hq.le)
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  have : b.val * i2.val ≤ 44 * 128 * (32 * 2 ^ 20 + 32) := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  have : i4.val ≤ q.val := by rw [h4]; exact Nat.mod_le _ _
  step as ⟨r, hr⟩
  rw [hr, h3, h4, h2, h1, hi, hb, pa, ec]; rfl
theorem sign_spec (S : Signed p t v) (W : Writing p.work.relations v seen wait cur false) {w : U64} {a : Fp} (hw : Fp1 w a) (n : Usize)
    (hn : n.val < roots t) (hc : cur.length < 255) (room : (Eng.pairsOf seen wait ++ cur).length + seen.length + wait.length + 1 < 2 ^ 32) :
    p.sign w n ⦃ p' => ∃ r, p' = written p r ∧ Writing r v seen wait (cur ++ [MoulinMajority.Packed.sign t a n.val]) false ⦄ := by
  have h := S.layout; have F := h.facts; have m := h.max; have cs := F.counts; have er := h.roots
  obtain ⟨k, k1, k2⟩ := S.given
  have c3 : (count t false).1 = rest t false + start t 11 + 24 := rfl
  have s4 : roots t ≤ start t 11 := (show roots t = start t 4 by simp [start, zeroed]).trans_le (start_mono t (by omega))
  unfold packed.Packed.sign
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (h.rest_spec false) fun i hi => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (fps_vec S.plain i1 (by omega)) fun x hx => spec_bind (Circ.mul_spec _ _ _ _ hw hx) fun f hf => ?_
  step as ⟨i2, h2⟩
  refine spec_bind (fps_vec k2 i2 (by omega)) fun y hy => ?_
  refine spec_bind (Eng.product_spec W (p := (MoulinMajority.Packed.sign t a n.val).1) (q := (MoulinMajority.Packed.sign t a n.val).2) ?_ ?_ hc room) fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
  · rw [h1, hi] at hf; exact hf
  · rw [h2, er] at hy
    have e : place t false 3 = (count t false).1 := by simp [place, Finset.sum_range_succ, gives_false]
    rw [← e] at hy; exact hy
theorem signs_spec (S : Signed p t v) (W : Writing p.work.relations v seen wait cur false) (w : Array I64 14#usize) {u : Fin 14 → ℤ}
    (hw : ∀ e : Fin 14, (w.val[e.val]'(by simp)).val = u e) (q : Usize) (hq : q.val < polysPerVector t) (hc : cur.length ≤ 200)
    (room : (Eng.pairsOf seen wait ++ cur).length + seen.length + wait.length + 14 < 2 ^ 32) :
    p.signs w q ⦃ p' => ∃ r, p' = written p r ∧ Writing r v seen wait (cur ++ signs t u q.val) false ⦄ := by
  have sg : dist.SIGNS.val = 14 := law_counts.1
  have F := S.layout.facts; have := F.B_le
  unfold packed.Packed.signs packed.Packed.signs_loop
  refine Circ.span_loop _ (fun k (p' : packed.Packed) => ∃ r, p' = written p r ∧ Writing r v seen wait (cur ++ (signs t u q.val).take k) false)
    _ _ _ _ (by simp) ⟨_, rfl, by simpa using W⟩ (fun e it it' p' _ he ex ⟨r, e1, I⟩ => ?_) fun it it' p' ex ⟨r, e1, I⟩ => ?_
  · subst e1
    have he : e.val < 14 := by omega
    unfold packed.Packed.signs_loop.body
    simp only [ex, bind_tc_ok]
    step as ⟨x, hx⟩
    refine spec_bind (Pts.from_p x (k := u ⟨e.val, he⟩) (by rw [hx]; exact hw ⟨e.val, he⟩)) fun f hf => spec_bind half_spec fun g hg =>
      spec_bind (Circ.mul_spec _ _ _ _ hg hf) fun y hy => spec_bind runs_spec fun n hn => ?_
    refine spec_bind (in_block_spec (p := written p r) S.layout n e q (by omega) (by omega) (by omega)) fun b hb => ?_
    have lt := F.inBlock_lt (n := 22) (e := e.val) (by omega) hq
    rw [hn] at hb
    have len : ((signs t u q.val).take e.val).length = e.val := by simp [signs]; omega
    refine spec_bind (sign_spec (p := written p r) ⟨S.layout, S.plain, S.given⟩ I hy b (by unfold roots; omega) (by simp [len]; omega)
      (by simp only [List.length_append, len] at room ⊢; omega)) fun p2 ⟨r2, e2, W2⟩ => (spec_ok _).2 ⟨_, rfl, r2, e2, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [signs] using he), ← List.append_assoc]
    convert W2 using 3
    simp only [signs, List.getElem_ofFn, hb, div_eq_inv_mul]
  · unfold packed.Packed.signs_loop.body
    simp only [ex, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r, e1, by rwa [List.take_of_length_le (by simp [signs, sg])] at I⟩
theorem weights_v : ∀ e : Fin 14, (dist.V.val[e.val]'(by simp)).val = V e := by
  exact law_V
theorem weights_m : ∀ e : Fin 14, (dist.M.val[e.val]'(by simp)).val = M e := by
  exact law_M
/-- The products written so far close into a claim under plain mask number m. -/
theorem masked_spec {w : coins.Work} (ok : Ok t) (hp : Fps w.plain.val (count t false).1 (v false)) {m : ℕ}
    (hn : w.next.val = rest t false + m) (hm : m < start t 11) (W : Writing w.relations v seen wait cur false) {x : U64} {y : MoulinMajority.Affine}
    (hx : Fp1 x (y v)) (room : (Eng.pairsOf seen wait ++ cur).length + seen.length + wait.length + 1 < 2 ^ 32) :
    w.masked x ⦃ w' => w'.plain = w.plain ∧ w'.next.val = w.next.val + 1 ∧ RelationsIs w'.relations v seen (wait ++ [⟨cur, y, plainValue t m⟩]) false ⦄ := by
  have cs := ok.facts.counts; have := usize_big
  have c3 : (count t false).1 = rest t false + start t 11 + 24 := rfl
  unfold coins.Work.masked
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (fps_vec hp w.next (by omega)) fun f hf => ?_
  refine spec_bind (Eng.close_spec W (vh := y) (mh := plainValue t m) hx (by rw [hn] at hf; exact hf) room) fun r hr => ?_
  step as ⟨i, hi⟩
  exact ⟨hi, hr⟩
/-- The work has written the claims l of this round after those that lead it, under the masks from number first on. -/
structure WorkAt (t : MoulinMajority.Task G) (v : MoulinMajority.Dealt) (seen : List MoulinMajority.OpenedRelation) (lead : List Pending) (first : ℕ) (w : coins.Work) (l : List (MoulinMajority.Relation MoulinMajority.Affine)) : Prop where
  plain : Fps w.plain.val (count t false).1 (v false)
  next : w.next.val = rest t false + (first + l.length)
  relations : RelationsIs w.relations v seen (lead ++ masked t first l) false
  short : ∀ c ∈ l, c.pairs.length ≤ 16
theorem pairs_masked (lead : List Pending) (first : ℕ) {l : List (MoulinMajority.Relation MoulinMajority.Affine)} (h : ∀ c ∈ l, c.pairs.length ≤ 16) :
    (Eng.pairsOf seen (lead ++ masked t first l)).length ≤ (Eng.pairsOf seen lead).length + 16 * l.length := by
  have : ∀ (z : List (MoulinMajority.Relation MoulinMajority.Affine)) (s : ℕ), (∀ c ∈ z, c.pairs.length ≤ 16) →
      ((z.zipIdx s).flatMap fun y => y.1.pairs).length ≤ 16 * z.length := fun z => by
    induction z with
    | nil => simp
    | cons c z ih =>
      intro s h
      have := ih (s + 1) fun c hc => h c (List.mem_cons_of_mem _ hc); have := h c List.mem_cons_self
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_cons]; omega
  have := this l 0 h
  simp only [Eng.pairsOf, masked, List.flatMap_append, List.length_append, List.flatMap_map]; omega
theorem timing (ok : Ok t) {lead : List Pending} {first cap : ℕ} (hc : first + cap ≤ start t 11)
    (room : (Eng.pairsOf seen lead).length + seen.length + lead.length + 17 * cap < 2 ^ 32) : Timing (· v) (WorkAt t v seen lead first) cap := by
  refine ⟨fun w l x y X Y W hl hx hy => ?_⟩
  have len := pairs_masked (t := t) (seen := seen) lead first W.short
  have lm : (masked t first l).length = l.length := by simp [masked]
  unfold coins.Work.times
  refine spec_bind (Eng.product_spec W.relations (p := X) (q := Y) hx hy (by simp) (by simp only [List.length_append, List.length_nil, lm]; omega)) fun r hr => ?_
  refine spec_mono (masked_spec (w := { w with relations := r }) ok W.plain W.next (by omega) hr (y := 0) Circ.zero_fp
    (by simp only [List.length_append, List.length_nil, List.length_cons, lm]; omega)) fun w' ⟨e1, e2, e3⟩ => ⟨e1 ▸ W.plain, ?_, ?_, ?_⟩
  · rw [e2, W.next]; simp; omega
  · simpa [masked, List.zipIdx_append, timesClaim] using e3
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    exacts [W.short c hc, by rw [List.mem_singleton.1 hc]; simp [timesClaim]]
end Refine.Moulin.Packed
