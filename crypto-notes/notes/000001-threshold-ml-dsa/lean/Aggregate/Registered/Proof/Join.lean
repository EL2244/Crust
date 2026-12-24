import Aggregate.Registered.Proof.OpenShape
import Aggregate.Registered.Proof.Play
import Aggregate.Registered.Proof.RoundsSound
import Aggregate.Registered.Proof.Trees
open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-! # The registered form: the parts listing -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.StreamProof Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Flat
open Aggregate.Flat3 (Plan FollowsQ nine five andThen fq_after keeps_then tree_after nine_ok five_ok)
open Aggregate.Iop.Fields (K)

section
variable {R R' S A : Type} (f : ℕ → R → R')
theorem follows_through [Flat3.Frame] : ∀ {q : Iop R' S} {ss}, FollowsQ q ss → FollowsQ (through f q) ss
  | .done o, ss, h => by cases o <;> cases ss <;> exact h
  | .send _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := Flat3.fq_send h
    exact ⟨rfl, h1, fun m => follows_through (h2 m)⟩
  | .commit _ _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2, h3⟩ := Flat3.fq_commit h
    exact ⟨rfl, h1, h2, fun m => follows_through (h3 m)⟩
  | .chal _ _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := Flat3.fq_chal h
    exact ⟨⟨rfl, h1⟩, fun m => follows_through (h2 m)⟩
  | .read _ _ _ _, _, h => Flat3.followsQ_read fun _ => follows_through (Flat3.fq_read h _)
theorem keeps_through {p : Plan} : ∀ {q : Iop R' S} {r c o}, p.Keeps q r c o → p.Keeps (through f q) r c o
  | .done _, _, _, _, _ => trivial
  | .send _ _, _, _, _, h => fun m => keeps_through (h m)
  | .commit _ _ _, _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, fun m => keeps_through (h.2.2.2 m)⟩
  | .chal _ _ _, _, _, _, h => fun m => keeps_through (h m)
  | .read _ _ _ _, _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => keeps_through (h.2.2.2.2 _)⟩
theorem doomed_through {κ} {Q : S → Prop} {q : Iop R' S} : ∀ {ws : ℕ → ℕ → R},
    Doomed κ Q (q.tree fun i x => f i (ws i x)) → Doomed κ Q ((through f q).tree ws) := by
  induction q with
  | done => exact id
  | send _ _ ih => exact fun h m => ih m (h m)
  | commit i _ k ih =>
    refine fun {ws} h m => ih m.2 ?_
    convert h (fun x => f i (m.1 x), m.2) using 2
    funext j x
    by_cases e : j = i
    · subst e; simp
    · simp [Function.update_of_ne e]
  | chal _ _ _ ih => exact fun h => doomed_chal_of_bad _ h fun x hc => ih x (not_not.1 hc)
  | read _ _ _ _ ih => exact fun h => ih _ h
theorem then_after {B : Type} (g : B → Iop R A) (k : A → Iop R S) :
    ∀ p : Prot B, andThen (Iop.after p g) k = Iop.after p fun b => andThen (g b) k
  | .done none => rfl
  | .done (some _) => rfl
  | .send M c => congrArg (Iop.send M) (funext fun m => then_after g k (c m))
  | .chal C μ c => congrArg (Iop.chal C μ) (funext fun m => then_after g k (c m))
theorem bind_bind {B C : Type} (q : A → Prot B) (r : B → Prot C) :
    ∀ p : Prot A, (p.bind q).bind r = p.bind fun a => (q a).bind r
  | .done none => rfl
  | .done (some _) => rfl
  | .send M k => congrArg (Prot.send M) (funext fun m => bind_bind q r (k m))
  | .chal C μ k => congrArg (Prot.chal C μ) (funext fun m => bind_bind q r (k m))
theorem ret_bind {B : Type} (a : A) (q : A → Prot B) : (ret a).bind q = q a := rfl
theorem ground_bind {C B : Type} [Fintype C] [Nonempty C] (g : ℕ) (k : C → Prot A) (q : A → Prot B) :
    (ground g C k).bind q = ground g C fun x => (k x).bind q :=
  congrArg (Prot.chal _ _) (funext fun x => by
    beta_reduce
    unfold check; split <;> rfl)
end

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] {c : Coins E} {y : Sys} {P : Pub}

/-- The lines of the rounds over the primes and of the product trees, for a field of Q elements. -/
def Lines (c : Coins E) (Q : ℕ) (y : Sys) : Prop := let e := y.n + 6 - y.r
  2 * nine.ε ≤ c.κ ∧ 2 * five.ε ≤ c.κ ∧ c.g₂ ≤ 56 ∧ (y.n + 8) * nine.ε * passing c.nonce ≤ c.κ ∧
    4095 * five.ε * passing c.nonce ≤ c.κ ∧ y.gr ≤ 56 ∧
    (miss y.n ^ y.tq + (y.tq + 1) * max nine.ε five.ε) * Iop.pass y.gr ≤ c.κ ∧ y.top - c.less ≤ 56 ∧
    (2 ^ y.top + 14 + y.r : ℕ) / Q * Iop.pass (y.top - c.less) ≤ c.κ ∧ 22 / (Q : ℚ) ≤ c.κ ∧
    17 * 2 ^ (e - 4) * (9 * 40957 * 2 ^ 41) < 2 ^ y.top ∧ 68 ≤ y.top
/-- The statement has the sizes of the system. -/
def Fits (y : Sys) (P : Pub) : Prop := P.Ok ∧ P.n = y.n ∧ P.r = y.r ∧ P.top = y.top ∧ P.tq = y.tq

theorem nine_seven : nine.Ok 8380417 7 := ⟨by decide, nine_ok.2⟩
theorem five_four : five.Ok p 4 := ⟨by decide, five_ok.2⟩
theorem root_two {m k : ℕ} (hk : k ≠ 0) :
    (AdjoinRoot.root (Polynomial.X ^ k - Polynomial.C 2 : Polynomial (ZMod m))) ^ k = 2 := by
  have := AdjoinRoot.eval₂_root (Polynomial.X ^ k - Polynomial.C 2 : Polynomial (ZMod m))
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at this
  exact this.trans (map_ofNat _ 2)

theorem whole_eq (w) : listing c y P w =
    .after (Iop.draw (Fin (P.n + 13) → E) fun p₁ => .send E fun v₁ =>
      (P.first nine five c.nonce).map fun o => (p₁, v₁, o)) fun a => .commit 2 Unit fun _ =>
    .after (Iop.draw (Fin (P.n + 6 + 3) → E) fun p₂ => .send E fun v₂ =>
      ground y.gr (P.Query nine five) fun d => .ret (p₂, v₂, d)) fun b =>
    .read 0 P.tq (fun i => position (b.2.2.1 i)) fun rows =>
    .after ((P.second nine five a.2.2 b.2.2 fun i j => rows i j).bind fun u => (P.rows nine five u).trees (P.top - c.less))
      fun l => back c y P w ⟨point a.1, point b.1, a.2.1, b.2.1, l⟩ := by
  simp only [listing, front, then_after, andThen]

variable (h : c.Ok) (hy : y ∈ c.classes) (hP : Fits y P)
include h hy hP

theorem back_doomed {w a} {ws : ℕ → ℕ → ℕ → Word}
    (hd : (∀ t ∈ y.near₁ P.slots fun x j => Fields.word (ws 1 x j), ¬ (OnBlock y.n a.link.1 (y.slot t) ∧
        Sampled y.n a.p₁ a.v₁ (y.slot t) ∧ ∀ j < P.s, ((bool8 c.Y P.s w).inSlot j).check (y.slot t j))) ∨
      ∀ t ∈ y.near₂ fun x j => Fields.word (ws 2 x j), ¬ (y.Sampled₂ a.p₂ a.v₂ (y.entry t) ∧
        a.link.2.1.Holds (y.n + 6) (y.entry t) ∧ a.link.2.2.Holds (y.n + 6) (y.entry t))) :
    Doomed (ENNReal.ofReal c.κ) (fun _ => True) ((back c y P w a).tree ws) := by
  have hs : P.slots ≤ 2 ^ y.n := hP.2.1 ▸ hP.1.2.2.1
  rw [back, tree_after, hP.2.1]
  rcases hd with hd | hd
  · exact Doomed.bind (fun o ho => doomed_through _ (Coins.opening_doomed h hy hs (fun _ _ => rfl) (fun _ _ => rfl)
      fun t ht _ _ e => ho ⟨t, ht, e.1⟩)) (Coins.boolean_list h hy ((Nat.le_add_right _ _).trans hs) _ _ _ _ _ _ hd)
  · exact Doomed.bind (fun o _ => doomed_through _ (Coins.opening_doomed h hy hs (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ t ht e => hd t ht e.2)) (doomed_of_false _ _)

attribute [local irreducible] Pub.second Pub.first Rows.trees back Pub.True in
/-- If each table near the word of the slots fails for some list that tree 0 holds, the check is doomed. -/
theorem whole_doomed (hL : Lines c (Fintype.card E) y) {w} {ws : ℕ → ℕ → ℕ → Word}
    (hn : ∀ t ∈ y.near₁ P.slots fun x j => Fields.word (ws 1 x j),
      ∃ L : Keys, L.Tree P.n (fun x j => ws 0 x j) ∧ ¬ Witness c P L w (y.slot t)) :
    Doomed (ENNReal.ofReal c.κ) (fun _ => True) ((listing c y P w).tree ws) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := hL
  have fit := hP
  obtain ⟨ok, en, er, et, eq⟩ := hP
  have hs : P.slots ≤ 2 ^ y.n := en ▸ ok.2.2.1
  obtain ⟨n, r, top, tq, s, rd, posn, shown⟩ := P
  obtain rfl : n = y.n := en
  obtain rfl : r = y.r := er
  obtain rfl : top = y.top := et
  obtain rfl : tq = y.tq := eq
  set P : Pub := ⟨y.n, y.r, y.top, y.tq, s, rd, posn, shown⟩
  have free {A : Type} {q : Prot A} {k : A → Prot Unit} (hk : ∀ a, Doomed (ENNReal.ofReal c.κ) (fun _ => True) (k a)) :
      Doomed (ENNReal.ofReal c.κ) (fun _ => True) (q.bind k) := Doomed.bind (fun a _ => hk a) (doomed_of_false _ _)
  have w1 (m) : Function.update ws 2 m 1 = ws 1 := Function.update_of_ne (by norm_num) _ _
  have w0 (m) : Function.update ws 2 m 0 = ws 0 := Function.update_of_ne (by norm_num) _ _
  rw [whole_eq, tree_after]
  show Doomed _ _ (Iop.draw (Fin (y.n + 13) → E) fun p₁ => Prot.bind (.send E _) _)
  refine doomed_draw_of _ (Coins.pins₁ h hy hs fun x j => Fields.word (ws 1 x j)) fun p₁ pin v₁ => ?_
  by_cases one : ∃ t ∈ y.near₁ P.slots fun x j => Fields.word (ws 1 x j), Sampled y.n (point p₁) v₁ (y.slot t) ∧
      ∀ j < P.s, ((bool8 c.Y P.s w).inSlot j).check (y.slot t j)
  swap
  · refine Doomed.bind (R := fun a => a.1 ≠ p₁ ∨ a.2.1 ≠ v₁) (fun a ha m => ?_)
      ((doomed_of_false _ _).map fun _ e => by simp at e)
    obtain ⟨rfl, rfl⟩ : a.1 = p₁ ∧ a.2.1 = v₁ := by simpa using ha
    simp only [tree_after, Iop.tree]
    exact free fun b => free fun l => back_doomed h hy fit (.inl fun t ht e => one ⟨t, w1 _ ▸ ht, e.2⟩)
  obtain ⟨t, ht, st, ct⟩ := one
  obtain ⟨L, tL, nL⟩ := hn t ht
  have RS := roundsSound nine five P L (y.slot t) c.κ nine_seven five_four rfl rfl (root_two (by norm_num))
    (root_two (by norm_num)) ok l1 l2
  refine Doomed.bind (R := fun a => a.1 ≠ p₁ ∨ a.2.1 ≠ v₁ ∨ P.True nine five L (y.slot t) a.2.2) (fun a ha m => ?_)
    ((RS.1 _ (fun g hg => by
      unfold Coins.nonce at hg; split at hg <;> cases hg; exact l3) l4 l5 fun e => nL ⟨e, ct⟩).map fun _ e => by simpa using e)
  obtain ⟨rfl, rfl, ho⟩ : a.1 = p₁ ∧ a.2.1 = v₁ ∧ ¬ P.True nine five L (y.slot t) a.2.2 := by simpa only [not_or, not_not] using ha
  simp only [tree_after, Iop.tree, w0]
  show Doomed _ _ (Iop.draw (Fin (y.n + 6 + 3) → E) fun p₂ => Prot.bind (.send E _) _)
  refine doomed_draw_of _ (Coins.pins₂ h hy fun x j => Fields.word (m.1 x j)) fun p₂ pin' v₂ => ?_
  show Doomed _ _ (Prot.bind (ground _ _ _) _)
  rw [ground_bind]
  simp only [ret_bind, bind_bind]
  by_cases two : ∃ b ∈ y.near₂ fun x j => Fields.word (m.1 x j), y.Sampled₂ (point p₂) v₂ (y.entry b)
  swap
  · exact doomed_chal_of_bad ∅ (by simp [Pr]) fun d _ => doomed_check.2 fun _ =>
      free fun _ => free fun l => back_doomed h hy fit (.inr fun b hb e => two ⟨b, by rwa [Function.update_self] at hb, e.1⟩)
  obtain ⟨b, hb, sb⟩ := two
  rw [← ground_bind]
  refine Doomed.bind (fun u hu => ?_) (RS.2 y.gr (fun x j => (ws 0 x j).val) (y.entry b) a.2.2 l6 l7 tL ho)
  obtain ⟨short, bad⟩ := Classical.not_imp.1 hu
  have sz : y.r + (P.e - 4) - 2 = y.n ∧ y.r + (P.e - 4) + 4 = y.n + 6 := by
    have := ok.1
    simp only [P, Pub.e, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this ⊢
    omega
  refine Doomed.bind (fun l hl => back_doomed h hy fit ?_) (trees_sound E _ (y.slot t) (y.entry b) _ (2 ^ y.top) c.κ
    (rows_ok nine_seven five_four ok u) l8 l9 l10 l11 (Nat.pow_le_pow_right two_pos l12) short (fun _ _ _ =>
      (node_lt nine_seven five_four u _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))) bad)
  by_cases on : OnBlock y.n l.1 (y.slot t)
  · refine .inr fun b' hb' e => hl ⟨sz.1.symm ▸ on, ?_⟩
    obtain rfl : b' = b := by_contra fun ne => pin' ⟨b', by rwa [Function.update_self] at hb', b, hb, ne, v₂, e.1, sb⟩
    exact sz.2.symm ▸ e.2
  · refine .inl fun t' ht' e => on ?_
    obtain rfl : t' = t := by_contra fun ne => pin ⟨t', w1 _ ▸ ht', t, ht, ne, _, e.2.1, st⟩
    exact e.1

variable [Fact (c.hw ≤ 8)]
omit [CharP E 2] h hy hP in
theorem follows_root {R S : Type} (i) (k : Unit → Iop R S) (ss) (hk : ∀ m, FollowsQ (F := frame c) (k m) ss) :
    FollowsQ (F := frame c) (.commit i Unit k) (.msg c.root :: ss) :=
  ⟨rfl, fun _ => ⟨0, rfl⟩, (Nat.mul_one _).ge, hk⟩
omit h hy hP [Fact (c.hw ≤ 8)] [CharP E 2] [Algebra K E] in
theorem follows_early : Follows (Iop.draw (Fin (P.n + 13) → E) fun p₁ => .send E fun v₁ =>
    (P.first nine five c.nonce).map fun o => (p₁, v₁, o)) (early c P) :=
  follows_draw (pi_uniform _ (elemOf_uniform _)) fun _ => follows_send (Keeps.surjective (elemOf_uniform _)) fun _ =>
    follows_map (follows_first _ _ _ _) _
omit h hy hP [Fact (c.hw ≤ 8)] [CharP E 2] [Algebra K E] in
theorem follows_middle : Follows (Iop.draw (Fin (P.n + 6 + 3) → E) fun p₂ => .send E fun v₂ =>
    ground y.gr (P.Query nine five) fun d => .ret (p₂, v₂, d)) [.draw (Decode.pi (P.n + 6 + 3) c.el), .msg c.el,
      .draw (Decode.word.pair (P.queryDec nine five))] :=
  follows_draw (pi_uniform _ (elemOf_uniform _)) fun _ => follows_send (Keeps.surjective (elemOf_uniform _)) fun _ =>
    follows_ground (pair_uniform StreamProof.word_uniform (queryDec_uniform _ _ _)) fun _ => follows_ret _
omit h hy [Fact (c.hw ≤ 8)] [CharP E 2] [Algebra K E] in
theorem follows_late (o d rows) : Follows ((P.second nine five o d rows).bind fun u =>
    (P.rows nine five u).trees (E := E) (P.top - c.less)) (P.secondSteps nine five ++ treeSteps c.el P.r (P.e - 4)) :=
  follows_bind (fun u => trees_shaped E c.el (P.rows nine five u) _ (elemOf_uniform _) (rows_ok nine_seven five_four hP.1 u))
    (follows_second _ _ _ _ _ _)
omit h hy [CharP E 2] in
theorem follows_front : FollowsQ (F := frame c) (front c y P) (frontSteps c P) := by
  letI := frame c
  refine fq_after (fun _ => follows_root _ _ _ fun _ => fq_after (fun _ => Flat3.followsQ_read fun _ => ?_) follows_middle)
    follows_early
  rw [← List.append_nil (_ ++ _)]
  exact fq_after (rest := []) (fun _ => by rw [FollowsQ]) (follows_late hP _ _ _)
omit hP in
theorem follows_back (w a) : FollowsQ (F := frame c) (back c y P w a) (backSteps c y P) :=
  letI := frame c
  fq_after (fun _ => follows_through _ (Coins.follows_opening h hy follows_root _ _ _ _ _ _))
    (follows_boolean (elemOf_uniform _) (listOf_onto _) _ _ _ _)
omit hP [Fact (c.hw ≤ 8)] in
theorem keeps_back (w a) : (trees c y P).Keeps (back c y P w a) (WordReading.rounds (frontSteps c P)) 3 1 :=
  keeps_then (follows_boolean (elemOf_uniform _) (listOf_onto _) _ _ _ _) fun _ => keeps_through _
    (Coins.keeps_opening h hy ⟨rfl, fun j d e => by simp [trees, e], fun j a e => by
      simp only [trees, show ¬ 3 + j < 2 by omega, show 3 + j ≠ 2 by omega, if_false, List.getD_eq_getElem?_getD,
        Nat.add_sub_cancel_left]
      rw [e]; rfl⟩ _ _ _ _ _ _)
omit [Fact (c.hw ≤ 8)] in
theorem keeps_whole (w) : (trees c y P).Keeps (listing c y P w) 0 2 0 := by
  rw [whole_eq]
  refine keeps_then follows_early fun a => ⟨rfl, by show 2 < 3 + _; omega, by simp [trees], fun _ =>
    keeps_then (follows_middle (c := c)) fun b => ⟨rfl, by norm_num, by simp [trees], fun i =>
      (position_lt _).trans (by simp [trees]), fun rows => keeps_then (follows_late hP _ _ _) fun l => ?_⟩⟩
  convert keeps_back (P := P) h hy w _ using 1
  simp only [frontSteps, rounds_append, WordReading.rounds]
  omega

end Aggregate.Registered
