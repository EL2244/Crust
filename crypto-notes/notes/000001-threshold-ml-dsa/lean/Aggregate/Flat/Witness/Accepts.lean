import Aggregate.Flat.Proof.Bounds
import Aggregate.Flat.Witness.Live
import Aggregate.Outer.Proof.Reader.WitLevels
import Fips204.Witness.Parts
open Aggregate.Flat.Proof Aggregate.Iop.WordReading

/-! # Control: the flat check accepts some proof of each statement, on one constant value of the hash -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Circuit.Rounds.Prot Aggregate.Reader Aggregate.Reader.Wit
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E2 E4 lam)

/-- **The check can accept.** Some statement passes the tests on sizes, and for each such statement some values of the
hash and some proof make the verifier accept. This tests shapes and lengths, since the hash is constant. -/
def Accepts : Prop :=
  (∃ x : Claim, x.Sized) ∧ ∀ x : Claim, x.Sized → ∃ R π, Outer.Ends R (system.verify x π) True

namespace Live
variable {A B : Type}

/-- Some messages lead to an output that meets `Q`, where each run of draws reads the words `y`. -/
def Goes (y : ℕ → Word) (Q : A → Prop) : Prot A → List Step → Prop
  | .done o, ss => ss = [] ∧ ∃ x ∈ o, Q x
  | .send _ k, .msg _ :: ss => ∃ m, Goes y Q (k m) ss
  | .chal C _ k, .draw (C := C') d :: ss => ∃ h : C' = C, Goes y Q (k (cast h (d.run fun i => y i))) ss
  | _, _ => False

variable {y : ℕ → Word} {Q : A → Prop}
theorem g_ret {x : A} (h : Q x) : Goes y Q (ret x) [] := ⟨rfl, x, rfl, h⟩
theorem g_send {M M' : Type} {d : Decode M'} {k : M → Prot A} {ss} (m : M) (h : Goes y Q (k m) ss) :
    Goes y Q (.send M k) (.msg d :: ss) := ⟨m, h⟩
theorem g_draw {C : Type} [Fintype C] [Nonempty C] {d : Decode C} {k : C → Prot A} {ss}
    (h : Goes y Q (k (d.run fun i => y i)) ss) : Goes y Q (draw C k) (.draw d :: ss) := ⟨rfl, h⟩
theorem g_check {b : Prop} [Decidable b] {p : Prot A} {ss} (hb : b) (h : Goes y Q p ss) : Goes y Q (check b p) ss := by
  rwa [check, if_pos hb]
theorem g_bind {q : A → Prot B} {R : B → Prop} {ss'} (hq : ∀ x, Q x → Goes y R (q x) ss') :
    ∀ {p : Prot A} {ss}, Goes y Q p ss → Goes y R (p.bind q) (ss ++ ss')
  | .done _, _, ⟨rfl, x, rfl, h⟩ => hq x h
  | .send _ _, .msg _ :: _, ⟨m, h⟩ => ⟨m, g_bind hq h⟩
  | .chal _ _ _, .draw _ :: _, ⟨e, h⟩ => ⟨e, g_bind hq h⟩

/-- The words after the tested word. -/
def y1 (i : ℕ) : Word := y0 (1 + i)
theorem g_grind {g : ℕ} (hg : g / 64 < 8) : ∀ {p : Prot A} {ss}, Goes y1 Q p ss → Goes y0 Q (grind g p) (tested ss)
  | .done _, _, ⟨rfl, h⟩ => ⟨rfl, h⟩
  | .send _ _, .msg _ :: _, ⟨m, h⟩ => ⟨m, g_grind hg h⟩
  | .chal _ _ _, .draw _ :: _, ⟨rfl, h⟩ => ⟨rfl, g_check (passes_zero hg) (g_grind hg h)⟩
theorem g_ground {g : ℕ} (hg : g / 64 < 8) {C : Type} [Fintype C] [Nonempty C] {d : Decode C} {k : C → Prot A} {ss}
    (h : Goes y0 Q (k (d.run fun i => y1 i)) ss) : Goes y0 Q (ground g C k) (.draw (Decode.word.pair d) :: ss) :=
  ⟨rfl, g_check (passes_zero hg) h⟩

/-- The step takes the words `ws` and `w` bits of nonces, and gives a value that meets `P`. -/
def Takes (a : Act A) (ws : List Word) (w : ℕ) (P : A → Prop) : Prop :=
  ∀ t r, t.rest = ws ++ r → t.taken + w ≤ 64 * t.block.length →
    ∃ x t', a.on g0 t = some (x, t') ∧ P x ∧ t'.rest = r ∧ Took w t t'
theorem Takes.bind {a : Act A} {k : A → Act B} {ws ws' w w'} {R : B → Prop} (ha : Takes a ws w Q)
    (hk : ∀ x, Q x → Takes (k x) ws' w' R) : Takes (a >>= k) (ws ++ ws') (w + w') R := by
  intro t r ht hb
  obtain ⟨x, t1, h1, h2, h3, h4⟩ := ha t _ (ht.trans (List.append_assoc ..)) (by omega)
  obtain ⟨z, t2, h5, h6, h7, h8⟩ := hk x h2 t1 r h3 (by rw [h4.1, h4.2.1]; omega)
  exact ⟨z, t2, by rw [Act.on_bind, h1]; exact h5, h6, h7, h4.trans h8⟩
theorem takes_recv {M : Type} (d : Decode M) (v : Fin d.w → Word) : Takes (recv d) (List.ofFn v) 0 (· = d.run v) := by
  intro t r ht _
  refine ⟨_, { t with rest := r, link.msg := t.link.msg ++ List.ofFn v }, ?_, rfl, rfl, .zero rfl rfl rfl⟩
  have e : (hint d.w).on g0 t = some (List.ofFn v, { t with rest := r }) := by
    show (if _ then _ else _) = _
    rw [if_pos (by simp [ht]), ht, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  rw [recv, Act.on_bind, e]
  exact congrArg (fun x => some (d.run x, _)) (funext fun i => by simp [List.getD_eq_getElem?_getD])

theorem takes_walk : ∀ {p : Prot A} {ss : List Step} {gs : List ℕ}, Follows p ss → Goes y0 Q p ss → AllFit 1280 102 ss →
    gs.length = WordReading.rounds ss → ∃ ws, Takes (walk p ss gs) ws (gs.map width).sum Q
  | .done _, _, gs, _, ⟨rfl, x, rfl, h⟩, _, hl => by
    obtain rfl : gs = [] := List.length_eq_zero_iff.1 hl
    exact ⟨[], fun t r ht _ => ⟨x, t, by rw [walk]; rfl, h, ht, .zero rfl rfl rfl⟩⟩
  | .send _ k, _, gs, hf, hg, ha, hl => by
    obtain ⟨d, ss, rfl, on, hf⟩ := follows_send_inv hf
    obtain ⟨m, hg⟩ := hg
    obtain ⟨v, rfl⟩ := on m
    obtain ⟨ws, h⟩ := takes_walk (gs := gs) (hf _) hg (allFit_cons.1 ha).2 hl
    rw [walk_send, ← Nat.zero_add (gs.map width).sum]
    exact ⟨_, (takes_recv d v).bind fun x hx => hx ▸ h⟩
  | .chal _ _ k, _, gs, hf, hg, ha, hl => by
    obtain ⟨d, ss, rfl, -, hf⟩ := follows_chal_inv hf
    obtain ⟨_, hg⟩ := hg
    obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨ws, h⟩ := takes_walk (gs := gs) (hf _) hg (allFit_cons.1 ha).2 (Nat.succ.inj hl)
    rw [walk_chal, List.map_cons, List.sum_cons]
    exact ⟨[] ++ ws, Takes.bind (z_draws g d (allFit_cons.1 ha).1) fun x hx => hx ▸ h⟩

/-! ## The rounds before the opening -/

theorem elem_zero : (Decode.elem e2).run (fun i => y1 i) = 0 := e2_zero
theorem reads_two : ∀ a ≤ 2, point ((reads e2 a).run fun i => y1 i) = 0 := by
  intro a ha
  funext k
  unfold point
  split
  · have : k < 2 := by omega
    refine (congrArg e2 (Prod.ext ?_ ?_)).trans e2_zero
    · show y0 (1 + (k * 2 + 0)) = 0
      interval_cases k <;> decide
    · show y0 (1 + (k * 2 + 1)) = 0
      interval_cases k <;> decide
  · rfl
theorem drawF_zero {w : Fin 6 → Word} (h : ∀ i, ∃ j, w i = y0 j) : drawF w = 0 := by
  unfold drawF ofCoords
  refine sum_eq_zero fun t ht => mul_eq_zero_of_left ?_ _
  obtain ⟨j, e⟩ := h ⟨t, mem_range.1 ht⟩
  have a := y0_row j 0 (depth := 23) (by norm_num)
  have b := y0_row j 1 (depth := 23) (by norm_num)
  simp only [point, dif_pos (mem_range.1 ht), e]
  rw [Nat.mul_zero, pow_zero, Nat.div_one] at a
  rw [a, show (y0 j).val / 2 ^ 32 % 2 ^ 23 = 0 from b]
  simp

theorem g_ringRounds (step : ℕ → F → F → F → F → F) (m) {I J : F → Prop} (hJ : ∀ c, J c → I c)
    (h : ∀ k c, I c → J (step k c (readF m) (readF m) 0)) : ∀ (ks : List ℕ) (c : F), I c → (ks = [] → J c) →
    Goes y0 (fun o => J o.1 ∧ o.2 = 0) (ringRounds step ks (c, 0)) ((List.range ks.length).flatMap fun _ =>
      [.msg ((Decode.pi 3 Decode.word).pair (Decode.pi 3 Decode.word)), .draw (Decode.word.pair (Decode.pi 6 Decode.word))])
  | [], _, _, e => g_ret ⟨e rfl, rfl⟩
  | k :: ks, c, hc, _ => by
    rw [List.length_cons, flatMap_const_succ]
    refine g_send (m, m) (g_ground (by norm_num) ?_)
    rw [show drawF ((Decode.pi 6 Decode.word).run fun i => y1 i) = 0 from drawF_zero fun _ => ⟨_, rfl⟩,
      show Function.update (0 : ℕ → F) k 0 = 0 from Function.update_eq_self k 0]
    exact g_ringRounds step m hJ h ks _ (hJ _ (h k c hc)) fun _ => h k c hc

theorem g_ring (P : Pub) : Goes y0 (fun o => ∀ y t, o.V y t = 0) P.ring P.ringSteps := by
  have e : P.ringSteps = .draw (Decode.word.pair (Decode.pi P.n (Decode.pi 6 Decode.word))) ::
      .draw (Decode.word.pair (Decode.pi 8 (Decode.pi 6 Decode.word))) ::
      (((List.range (List.range P.n).reverse.length).flatMap fun _ => [.msg ((Decode.pi 3 Decode.word).pair (Decode.pi 3 Decode.word)),
        .draw (Decode.word.pair (Decode.pi 6 Decode.word))]) ++
      (((List.range (List.range 8).reverse.length).flatMap fun _ => [.msg ((Decode.pi 3 Decode.word).pair (Decode.pi 3 Decode.word)),
        .draw (Decode.word.pair (Decode.pi 6 Decode.word))]) ++ [.msg (Decode.pi (2 ^ P.r) (Decode.pi 6 Decode.word))])) := by
    simp only [Pub.ringSteps, tested, List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.length_reverse,
      List.length_range, List.range_add, List.flatMap_append, List.flatMap_map, List.cons_append, List.nil_append,
      List.append_assoc]
  rw [e]
  refine g_ground (by norm_num) (g_ground (by norm_num) (g_bind (fun a ha => ?_)
    (g_ringRounds _ 0 (I := fun _ => True) (J := fun _ => True) (fun _ => id) (fun _ _ => id) _ _ trivial fun _ => trivial)))
  generalize point (drawF ∘ (Decode.pi 8 (Decode.pi 6 Decode.word)).run fun i => y1 i) = ρ
  obtain ⟨m, hm⟩ := readF_surj (-(524091 * (∑ j ∈ range P.s, eqR P.n a.2 j) * ∑ m ∈ range 5, P.weight ρ a.2 0 m) +
    (∑ j ∈ range P.s, eqR P.n a.2 j) * ∑ k ∈ range 6, P.weight ρ a.2 0 (6 + k))
  refine g_bind (fun b hb => ?_) (g_ringRounds _ m (I := fun _ => True)
    (J := (· = readF m)) (fun _ _ => trivial) (fun _ _ _ => ?_) _ _ trivial fun e => absurd e (by decide))
  · refine g_send 0 (g_check ?_ (g_ret fun y t => ?_))
    · rw [hb.1, hb.2, hm]
      simp [point, ofCoords]
    · simp [point]
  · simp

theorem g_over {M : Type} {d : Decode M} (g : E2 → E2 → M → E2 → E2) (m : M) {c : E2} (h : g 0 c m 0 = c) :
    ∀ (ks : List ℕ) {n : ℕ}, ks.length = n → Goes y1 (· = (c, 0))
      (overCoords (fun τ c => send M fun m => draw E2 fun y => ret (g τ c m y, y)) ks (c, 0))
      ((List.range n).flatMap fun _ => [.msg d, .draw (Decode.elem e2)])
  | [], _, rfl => g_ret rfl
  | k :: ks, _, rfl => by
    rw [List.length_cons, flatMap_const_succ]
    refine g_send m (g_draw ?_)
    have := g_over (d := d) g m h ks rfl
    rw [elem_zero]
    show Goes y1 _ (overCoords _ ks (g 0 c m 0, Function.update 0 k 0)) _
    rwa [h, show Function.update (0 : ℕ → E2) k 0 = 0 from Function.update_eq_self k 0]

theorem eqv_zero (n j : ℕ) (hj : j < 2 ^ n) : eqv n (0 : ℕ → E2) j = if j = 0 then 1 else 0 := by
  unfold eqv
  split_ifs with h
  · simp [h]
  · obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero h
    exact prod_eq_zero (mem_range.2 (by
      by_contra c
      rw [Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))] at hb
      cases hb)) (if_pos hb)
theorem join_zero (a : ℕ) (v : ℕ → E4) : join a v 0 = v 0 := by
  rw [join, sum_eq_single 0 (fun j hj h => by rw [eqv_zero a j (mem_range.1 hj), if_neg h]; simp) (by simp),
    eqv_zero a 0 (by positivity)]
  simp

theorem g_layers {nr : ℕ} (h3 : 3 ≤ nr) : ∀ (as : List ℕ), (∀ a ∈ as, a = 1 ∨ a = 2) → ∀ (np : ℕ) (ρ : E2),
    Goes y1 (fun o => o.1 = 1 ∧ o.2.2 = 0) (layersDown nr as np (1, ρ, 0)) (layerSteps nr as np)
  | [], _, _, _ => g_ret ⟨rfl, rfl⟩
  | a :: as, ha, np, ρ => by
    rw [layersDown, layerSteps, List.append_assoc]
    refine g_bind (fun c hc => ?_) (g_over (fun p c (m : Fin (2 ^ a) → E2) y => c + p * ∑ i, m i + ∑ i, m i * y ^ ((i : ℕ) + 1))
      0 (by simp) _ ((layerCoords_perm h3 np).length_eq.trans List.length_range))
    refine g_send 1 (g_draw (g_check (by simp [hc]) ?_))
    have e : point (((reads e2 a).pair (Decode.elem e2)).run fun i => y1 i).1 = 0 :=
      reads_two a (by have := ha a List.mem_cons_self; omega)
    rw [e, hc, join_zero, show point (1 : Fin (2 ^ a) → E4) 0 = 1 from dif_pos (by positivity),
      show shiftIn nr a (0 : ℕ → E2) 0 = 0 from funext fun k => by simp [shiftIn]]
    exact g_layers h3 as (fun b hb => ha b (List.mem_cons_of_mem _ hb)) _ _

theorem g_plain (n : ℕ) : Goes y1 (· = (0, 0)) (plainRounds n (0 : E2))
    ((List.range n).flatMap fun _ => [.msg (two e2), .draw (Decode.elem e2)]) :=
  g_over (fun _ c (m : E2 × E2) y => m.1 + y * (c + m.2 + y * m.2)) 0 (by simp) _ List.length_range
theorem g_diff (c : E2) (ks : List ℕ) {n : ℕ} (h : ks.length = n) {p : ℕ → E2} (hp : p = 0) : Goes y1 (· = (c, 0))
    (overCoords eqRoundDiff ks (c, p)) ((List.range n).flatMap fun _ => [.msg (two e2), .draw (Decode.elem e2)]) := by
  subst hp
  exact g_over (fun p c (m : E2 × E2) y => c + p * m.1 + y * (m.1 + m.2 + y * m.2)) 0 (by simp) _ h
theorem g_four (c : E2) (n : ℕ) {p : ℕ → E2} (hp : p = 0) : Goes y1 (· = (c, 0))
    (overCoords (eqRound 4) (List.range n) (c, p)) ((List.range n).flatMap fun _ => [.msg (reads e2 4), .draw (Decode.elem e2)]) := by
  subst hp
  exact g_over (fun p c (m : Fin 4 → E2) y => c + p * ∑ i, m i + ∑ i, m i * y ^ ((i : ℕ) + 1)) 0 (by simp) _ List.length_range

theorem g_bottomWith (nr w : ℕ) {tail : (Fin 4 → E4) → (ℕ → E2) → Prot OnBits → Prot OnBits} {ts} (a : E4)
    (ht : ∀ o, Goes y1 (fun _ => True) (tail (fun _ => a) 0 (ret o)) ts) (ρ : E2) :
    Goes y1 (fun _ => True) (bottomWith nr w tail (1, ρ, 0)) (bottomStepsWith nr w ts) := by
  have l0 (ρ : E2) : lam ρ 0 = 0 := (Link.lamL ρ).map_zero
  have two : (1 + 1 : E4) = 0 := by rw [← map_one (algebraMap E2 E4), ← map_add, CharTwo.add_self_eq_zero, map_zero]
  unfold bottomWith bottomStepsWith
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [two, l0]
  refine g_bind (fun o ho => ?_) (g_plain (w + 8))
  subst ho
  refine g_send ((1, 0), 0) (g_check (by simp [l0]) (g_draw ?_))
  rw [elem_zero]
  refine g_bind (fun a ha => ?_) (g_diff _ (List.range' 1 (nr + w + 3)) List.length_range'
    (funext fun k => by simp [Function.update_apply]))
  subst ha
  refine g_bind (ss := [.msg (WordReading.two e2), .draw (Decode.elem e2)]) (Q := (· = (1, 0))) (fun e he => ?_) ?_
  swap
  · refine g_send (1, 1) (g_draw (g_check (by simp) (g_ret ?_)))
    rw [elem_zero]; simp
  subst he
  refine g_bind (fun c hc => ?_) (g_diff _ (List.range (nr + w + 4)) List.length_range rfl)
  subst hc
  refine g_send 0 (g_check (by simp [CharTwo.add_self_eq_zero]) (g_draw (g_check (by simp [drop, cat]) ?_)))
  refine g_bind (fun s hs => ?_) (g_four _ (w + 4) (funext fun k => by simp [drop]))
  subst hs
  exact g_send (fun _ => a) (g_check (by simp [drop, cat]) (ht _))
theorem g_bottom (nr w : ℕ) (H : ℕ → E4) (ρ : E2) : Goes y1 (fun _ => True) (bottom nr w H (1, ρ, 0)) (bottomSteps nr w) := by
  refine g_bottomWith nr w (H 0) (fun _ => g_draw ?_) ρ
  refine g_check ?_ (g_ret trivial)
  rw [reads_two 2 le_rfl, show cat 2 (0 : ℕ → E2) 0 = 0 from funext fun k => ite_self _, join_zero, join_zero]
  rfl

theorem g_link {P : Pub} (h : P.Ok) {o : Rows} (ho : ∀ y t, o.V y t = 0) : Goes y0 (fun _ => True) (P.link o) P.linkSteps := by
  refine g_ground (by norm_num) (g_grind (by norm_num) ?_)
  have e : point (((Decode.pi 6 (WordReading.map quad e4)).pair ((reads e2 P.r).pair (Decode.elem e2))).run fun i => y1 i).2.1 = 0 := by
    funext k
    unfold point
    split
    · refine Eq.trans (congrArg e2 (Prod.ext ?_ ?_)) e2_zero
      · show y0 (1 + (24 + (k * 2 + 0))) = 0
        exact if_neg (by omega)
      · show y0 (1 + (24 + (k * 2 + 1))) = 0
        exact if_neg (by omega)
    · rfl
  simp only [e, ho, pow_zero, prod_const_one, join_zero]
  refine g_bind (fun c hc => ?_) (g_layers (by have := Link.sizes h; omega) _ (fun _ => layers_mem) _ _)
  obtain ⟨a, ρ, p⟩ := c
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ p = 0 := hc
  rw [← List.append_nil (bottomSteps _ _)]
  exact g_bind (fun _ _ => g_ret trivial) (g_bottom _ _ _ ρ)

theorem g_many {M σ : Type} {d : Decode M} (step : ℕ → σ → M → E2 → σ) (m : M) {I J : σ → Prop} (hJ : ∀ c, J c → I c)
    (h : ∀ k c, I c → J (step k c m 0)) : ∀ (ks : List ℕ) (st : σ × (ℕ → E2)) {n : ℕ}, ks.length = n → I st.1 →
    (ks = [] → J st.1) → Goes y1 (fun o => J o.1) (boolRounds step ks st)
      ((List.range n).flatMap fun _ => [Step.msg d, .draw (Decode.elem e2)])
  | [], _, _, rfl, _, e => g_ret (e rfl)
  | k :: ks, st, _, rfl, hc, _ => by
    rw [List.length_cons, flatMap_const_succ]
    refine g_send m (g_draw ?_)
    rw [elem_zero]
    exact g_many step m hJ h ks _ rfl (hJ _ (h k _ hc)) fun _ => h k _ hc

theorem g_boolean {P : Pub} (h : P.Ok) (l : Inner.Link E2) : Goes y0 (fun c => c.2.2 = 0) (P.boolean l) P.booleanSteps := by
  have zero {M : Type} {d : Decode M} (step : ℕ → E2 → M → E2 → E2) (m : M) (h : ∀ k, step k 0 m 0 = 0) (ks st n) (e : ks.length = n)
      (h0 : st.1 = 0) := g_many (d := d) step m (I := (· = 0)) (J := (· = 0)) (fun _ => id) (fun k c hc => hc ▸ h k) ks st e h0
    fun _ => h0
  simp only [Pub.booleanSteps, List.range_one, List.flatMap_singleton, List.append_assoc, List.cons_append, List.nil_append,
    tested_draw, tested_msg]
  unfold Pub.boolean
  refine g_ground (by norm_num) (g_ground (by norm_num) (g_send 0 (g_ground (by norm_num) (g_grind (by norm_num) ?_))))
  refine g_bind (fun s₁ h₁ => ?_) (g_many _ 0 (I := (·.1 = 0)) (J := (· = 0)) (fun _ e => by rw [e]; rfl)
    (fun k c hc => by simp [eqStep, plainStep, hc, Prod.ext_iff]) _ _ (by simp) (by simp [Bool8.skip, point])
    (by have := (Link.sizes h).2.2.1; have := h.1; intro e; simp at e; simp [e] at this))
  refine g_send 0 (g_check (by simp [h₁]) (g_draw (g_bind (fun s₂ h₂ => g_bind (fun s₃ h₃ => ?_)
    (zero _ 0 (by simp [laneStep]) _ _ _ (by simp) h₂)) (zero _ 0 (by simp [eqStep]) _ _ _ (by simp) (by simp [eqStep, h₁])))))
  refine g_send 0 (g_check (by simp [h₃]) (g_draw (g_bind (fun s hs => ?_)
    (zero _ 0 (by simp [plainStep]) _ _ _ (by simp) (by simp)))))
  refine g_send 0 (g_draw (g_bind (fun t ht => ?_)
    (zero _ 0 (by simp [plainStep]) _ _ _ (by simp) (by simp [plainStep, elem_zero]))))
  refine g_send (?_, 0) (g_check (by simp [ht]) (g_draw (g_check ?_ (g_ret rfl))))
  swap
  rw [id, elem_zero, add_zero, one_mul, zero_mul, zero_mul, add_zero]

theorem g_front {P : Pub} (h : P.Ok) : Goes y0 (fun o => o.1 = 0) P.front P.steps := by
  rw [Pub.steps, List.append_assoc, List.append_assoc]
  refine g_bind (fun o ho => g_bind (fun l _ => g_bind (fun c hc => ?_) (g_boolean h l)) (g_link h ho)) (g_ring P)
  refine g_send 0 (g_check (by simp [hc]) (g_ground (by decide) (g_ret ?_)))
  simp

/-! ## The opening -/

/-- The tests on the levels that the run needs. -/
def Fines : ℕ → List Lv → Prop
  | _, [] => True
  | before, lv :: ls => Fine (before - lv.k) lv ∧ Fines (before - lv.k) ls
theorem foldBits_eq : ∀ c, foldBits c = ((foldGrinds c).map width).sum
  | 0 => rfl
  | c + 1 => by rw [foldBits, foldBits_eq c]; rfl
theorem z_levels (cols : ℕ) : ∀ (ls : List Lv) (i before : ℕ), ls ≠ [] → Fines before ls →
    ∃ n, ∀ om0 (st : St E2 5), st.claim = 0 → st.hv = 0 → Z (Ref.levels cols om0 i before ls 0 st) n
      (((ls.flatMap fun l => l.gq :: foldGrinds (l.k - 1)) ++ List.replicate (lastVars before ls) (powG 2)).map width).sum
      fun _ => True
  | [lv], i, before, _, h => ⟨_, fun om0 st h1 h2 => by
    have := z_lastLevel cols om0 i before lv st h.1 h1 h2
    rw [Ref.levels]
    convert this using 1
    simp [foldBits_eq, lastVars]
    omega⟩
  | lv :: lv' :: more, i, before, _, h => by
    obtain ⟨n, hn⟩ := z_levels cols (lv' :: more) (i + 1) (before - lv.k) (by simp) h.2
    refine ⟨_, fun om0 st h1 h2 => Z.bind n _ (z_nextLevel cols i before lv st h.1 h1 h2)
      (fun x hx => hx.1 ▸ hn om0 x.2 hx.2.1 hx.2.2) rfl ?_⟩
    rw [List.flatMap_cons, List.append_assoc, List.map_append, List.sum_append, List.map_cons, List.sum_cons, foldBits_eq,
      add_comm (width lv.gq)]
    rfl
theorem fines : ∀ x ∈ systems, Fines (x.2.1 + 13) x.2.2.2 := by
  simp only [systems, List.forall_mem_cons, Fines, Fine, List.not_mem_nil]
  norm_num

theorem rounds_accepts {fr : Prot (E2 × (ℕ → E2))} {ss gs} (fo : Follows fr ss) (go : Goes y0 (fun o => o.1 = 0) fr ss)
    (hg : gs.length = WordReading.rounds ss) {kd : Kind} (cols : ℕ) (hf : AllFit 1280 102 ss) (hn : kd.levels ≠ [])
    (hl : Fines kd.mu kd.levels) : let bits := ((gs ++ kd.levels.flatMap (fun l => l.gq :: foldGrinds (l.k - 1)) ++
      List.replicate (lastVars kd.mu kd.levels) (powG 2)).map width).sum
    ∃ ws, ∀ t : Tx, t.rest = ws → t.taken = 0 → bits ≤ 64 * t.block.length →
      (afterKnown fr ss gs kd cols bits).on g0 t ≠ none := by
  intro bits
  obtain ⟨ws, hw⟩ := takes_walk (gs := gs) fo go hf hg
  obtain ⟨n, lev⟩ := z_levels cols kd.levels 0 kd.mu hn hl
  obtain ⟨all, hall⟩ : ∃ all, Takes (do
      let _ ← recv Decode.word
      let root ← recv quad
      let pt ← Ref.points
      let hv ← recv (Decode.points e2 5)
      let o ← walk fr ss gs
      Ref.levels cols (fun p => ∑ y ∈ range (2 ^ kd.mu), eqv kd.mu p y * o.2 y) 0 kd.mu kd.levels root
        ⟨o.1, [], [], [], [], pt, hv, pt, 0⟩) all (0 + (0 + (0 + (0 + ((gs.map width).sum + (((kd.levels.flatMap
      fun l => l.gq :: foldGrinds (l.k - 1)) ++ List.replicate (lastVars kd.mu kd.levels) (powG 2)).map width).sum)))))
      fun _ => True := ⟨_,
    Takes.bind (z_recv _) fun _ _ => Takes.bind (z_recv _) fun root hr => Takes.bind z_points fun pt _ =>
      Takes.bind (z_recv _) fun hv hh => hw.bind fun o ho => (show root = 0 from hr) ▸ lev _ _ ho (hh.trans points_zero)⟩
  refine ⟨all, fun t h1 h2 h3 => ?_⟩
  have e : 0 + (0 + (0 + (0 + ((gs.map width).sum + (((kd.levels.flatMap fun l => l.gq :: foldGrinds (l.k - 1)) ++
      List.replicate (lastVars kd.mu kd.levels) (powG 2)).map width).sum)))) = bits := by
    simp only [bits, List.map_append, List.sum_append]; omega
  obtain ⟨_, t', a, -, b, c⟩ := hall t [] (h1.trans (List.append_nil _).symm) (by rw [e, h2]; omega)
  have f := (Act.on_bind _ (fun _ => Ref.finish bits) g0 t).trans
    (congrArg (fun r : Option (Unit × Tx) => r.bind fun x => (Ref.finish bits).on g0 x.2) a)
  simp only [Ref.points, bind_assoc, pure_bind, ← levels_eq] at f
  refine (f.trans ?_).trans_ne (Option.some_ne_none ((), t'))
  exact (on_need _ g0 t').trans (if_pos ⟨by rw [c.1, e, h2, zero_add], b⟩)

theorem byte_known (x : Claim) : ∃ y, systems.lookup x.byte.val = some y := by
  have : ∀ n ∈ [6, 8, 10], ∀ c ∈ [0, 1], (systems.lookup ((224 + n + c) % 256)).isSome := by decide
  exact Option.isSome_iff_exists.1 (this _ (by split_ifs <;> simp) x.small.toNat (by cases x.small <;> simp))

theorem run_accepts {Z : Suite} {R c : ℕ} (hZ : Z.Numbers R c) {b : Cls} {y} (hy : Z.systems.lookup b.val = some y) {fr}
    (fo : Follows (fr y) (Z.steps y)) (go : Goes y0 (fun o => o.1 = 0) (fr y) (Z.steps y))
    (hg : (Z.grinds y).length = WordReading.rounds (Z.steps y)) (hl : Fines (y.1 + 13) y.2.2) (s known) :
    ∃ π, (Z.run b fr s known π).on g0 ≠ none := by
  have hm := mem_of_lookup hy
  have fit := fit_of _ (hZ.2 _ hm).1.2.1
  rw [checkSteps, allFit_append, allFit_append] at fit
  obtain ⟨ws, h⟩ := rounds_accepts fo go hg (kd := kind y) ((s + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6)) fit.1.2
    (by have := (hZ.2 _ hm).2.1.2.1; intro e; simp [kind] at e; simp [e] at this) hl
  simp only [Suite.run, hy, Option.elim_some, kind] at h ⊢
  generalize (List.map width _).sum = bits at h ⊢
  have hz : ∀ m, Nat.ofDigits (2 ^ 64) ((List.replicate m (0 : Word)).map Fin.val) = 0 := fun m => by
    rw [List.map_replicate]; exact Nat.ofDigits_replicate_zero
  refine ⟨List.replicate ((bits + 63) / 64) 0 ++ ws, ?_⟩
  rw [List.take_left' List.length_replicate, List.drop_left' List.length_replicate, hz,
    if_pos ⟨by simp, by positivity⟩, Calls.on_bind]
  have := h ⟨⟨b, none, 0, 0, known⟩, List.replicate ((bits + 63) / 64) 0, 0, ws, fun _ _ => none, fun _ => none⟩
    rfl rfl (by rw [List.length_replicate]; omega)
  exact fun e => this (Option.map_eq_none_iff.1 e)

theorem verify_accepts {x : Claim} (hx : x.Sized) : ∃ π, (verify x π u0).on g0 ≠ none := by
  obtain ⟨y, hy⟩ := byte_known x
  have ok := (pub_ok hx hy).1
  simp only [verify, if_pos hx]
  exact run_accepts plain_numbers (y := y) hy (shaped _ ok).2.2.2.1 (g_front ok) (shaped _ ok).2.2.2.2
    (fines _ (mem_of_lookup hy)) _ _

theorem ends_const {O C β : Type} (φ : Cell Srt → C) (f : O → β) (u : Val) : ∀ p : Calls O,
    Outer.Ends (fun _ => some u) ((f <$> Outer.prog p).via fun c => Common.call (R := fun _ => Val) (φ c))
      (f (p.on fun _ => u))
  | .ret _ => rfl
  | .call _ n => ⟨u, rfl, ends_const φ f u (n u)⟩

set_option maxRecDepth 100000 in
theorem matrix_ends : Fips204.Twin.matrix Fips204.ml65 (List.replicate 32 0) (fun _ => true) = true := by decide +kernel

end Live

open Aggregate.Flat.Live in
theorem accepts : Accepts := by
  refine ⟨⟨⟨[List.replicate 1952 0], {0}, fun _ => [], true⟩, by decide, singleton_nonempty 0,
    singleton_subset_iff.2 (mem_range.2 one_pos), fun pk h => ?_⟩, fun x hx => ?_⟩
  · obtain rfl := List.mem_singleton.1 h
    obtain ⟨A, hA, -⟩ := Fips204.Twin.matrix_spec matrix_ends
    exact ⟨List.length_replicate, _, by
      rw [show (Fips204.pkDecode Fips204.ml65 (List.replicate 1952 0)).1 = List.replicate 32 0 by rw [Fips204.pkDecode]; decide +kernel, hA]; rfl⟩
  · obtain ⟨π, h⟩ := verify_accepts hx
    refine (Outer.ends_named core _ cv (π := π) ⟨fun _ => some u0, u0, rfl, u0, rfl, ?_⟩).imp fun _ h => ⟨π, h⟩
    rw [← eq_true h]
    exact ends_const _ (· ≠ none) _ _

end Aggregate.Flat
