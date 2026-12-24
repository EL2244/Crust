import SeedEngine.Specified.Proof.JoinCallsSet
import SeedEngine.Setup.Proof.SetLong
/-! Labels by use and long streams: few labels of seeds, and the terms for the function on parts and for the cipher. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open SeedEngine.Setting (asks)
open Setup.Setting (Serves Gate Look Draw front hiddenSets)
open Setup.Proof (calls_ask calls_fetch)
open Setup.Proof.Sets (calls_draws serve_none leaves_result leaves_state Grow step_grow Held)
open Keyed.Proof (Named seedLabels calls_via_one Ends.bind Ends.seq Ends.map Ends.map' Ends.via Ends.mono)
open Common.Prog (Calls)
open Join
namespace JoinSets

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α : Type} {RB : B → Type}
  (X : E.Profile) (I : Intake E)

/-- The names of batches grow by at most `k`. -/
def More (W : Finset E.Dg) (k : ℕ) (s : E.Real) : Prop := ∃ W', W ⊆ W' ∧ #W' ≤ #W + k ∧ Named W' s

/-- The starts. -/
abbrev starts : S.Act → Bool := Act.mark Setting.Call.starts

theorem named_aside {W : Finset E.Dg} (i n p y) (s : E.Real) (h : Named W s) :
    Common.Leaves (fun r => Named W r.2) (asks X (.aside i n p y) s) :=
  Ends.mono (Keyed.Proof.stepped_asks _ s) fun _ k => let ⟨_, a, b, c⟩ := h.step k; eq_of_subset_of_card_le a b ▸ c

theorem named_code {W : Finset E.Dg} (c : Down S P) {s} (hs : Named W s) :
    Common.Leaves (fun r => More W (mark (B := B) starts (.inr c)).toNat r.2) (code X I c s) := by
  have same (b : Bool) : More W b.toNat s := ⟨W, Subset.rfl, le_self_add, hs⟩
  rcases c with n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, k, u, r⟩
  · exact same _
  · by_cases hc : Void c
    · obtain ⟨a, e⟩ := code_void X I (S := S) hc r s
      rw [e]; exact same _
    · rw [code_run X I hc]
      exact Ends.via (taking_ind X I (J := Named W) (M := fun c p => Common.Leaves (fun r => More W c.starts.toNat r.2) p) (named_aside X) hs
        (Ends.mono (Keyed.Proof.stepped_asks c s) fun _ => hs.step)
        fun i n _ e y s' _ h => Ends.mono (Keyed.Proof.stepped_asks (.reply i n e y) s') fun _ => h.step (c := .reply i n e y)) _
  · simp only [code, salted]
    split_ifs
    · exact Ends.seq _ fun _ => Ends.seq _ fun _ => same _
    · exact same _
  all_goals exact Ends.map _ fun _ => same _

variable (T : Serves E S.short P) (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (C : Finset E.Sets)

/-- A result shows the name of its run. -/
def Shows : (c : (B ⊕ P.Look) ⊕ Down S P) → Two (Two RB Look.Ans) Down.Ans c → P.Func → Prop
  | .inl (.inr (.result m)), a, s => ∀ x ∈ a, s.name m = some x.name
  | _, _, _ => True

theorem both_leaves (c) (u : (Z.σ × P.Func) × E.Real) {W : Finset E.Dg} (hs : Named W u.2) :
    Common.Leaves (fun r => Grow u.1.2 r.2.1.2 ∧ Shows c r.1 r.2.1.2 ∧ More W (mark starts c).toNat r.2.2) (both X I T F opens Z C c u) := by
  have same (b : Bool) : More W b.toNat u.2 := ⟨W, Subset.rfl, le_self_add, hs⟩
  have low (c) : Common.Leaves (fun r => Grow u.1.2 r.2) ((front opens Z c u.1.1).serve Setup.Setting.step u.1.2) :=
    leaves_state (step_grow u.1.2) _ fun _ _ => id
  rcases c with (c | m | ⟨m, l, y⟩) | c
  · exact Ends.map' (Ends.via (low _) _) fun _ h => ⟨h, trivial, same _⟩
  · have res : Common.Leaves (fun r => ∀ x ∈ (r.1.1 : Option P.Result), r.2.name m = some x.name)
        ((front opens Z (.inr (.result m)) u.1.1).serve Setup.Setting.step u.1.2) := by
      refine Ends.bind (P := fun r => ∀ x ∈ (r.1 : Option P.Result), r.2.name m = some x.name)
        (c := Setup.Setting.step (.inl (.look (.result m))) u.1.2) ?_ fun _ h => Keyed.Proof.Ends.pure h
      simp only [Setup.Setting.step]
      split
      · rename_i e
        rintro _ _ ⟨⟩
        exact (Setup.Proof.Promise.kept_iff.1 e).2.1
      · rintro _ ⟨⟩
    exact Ends.map' (Ends.via (Keyed.Proof.Ends.and (low _) res) _) fun _ h => ⟨h.1, h.2, same _⟩
  · exact Ends.map' (Ends.via (low _) _) fun _ h => ⟨h, trivial, same _⟩
  · refine Ends.map' (P := fun r => More W (mark (B := B) starts (.inr c)).toNat r.2) ?_ fun _ h => ⟨fun _ _ => id, trivial, h⟩
    rw [parties_eq]
    exact Ends.via (named_code X I c hs) _

theorem gate_leaves (c t) (u : (Z.σ × P.Func) × E.Real) {W : Finset E.Dg} (hs : Named W u.2) (ht : Held t u.1.2) :
    Common.Leaves (fun r => (∀ n, t.name = some n → r.1.2.name = some n) ∧ Held r.1.2 r.2.1.2 ∧ More W (Top.mark starts c).toNat r.2.2)
      ((gate (RB := RB) T c t).serve (both X I T F opens Z C) u) := by
  have other {c : Top S P} (hc : ∀ i m, c ≠ .admit i m) : Common.Leaves (fun r => (∀ n, t.name = some n → r.1.2.name = some n) ∧
      Held r.1.2 r.2.1.2 ∧ More W (Top.mark (B := B) starts (.inr c)).toNat r.2.2)
      ((gate (RB := RB) T (.inr c) t).serve (both X I T F opens Z C) u) := by
    rcases gate_top (RB := RB) T hc t with ⟨a, e⟩ | ⟨d, f, p, e⟩ <;> rw [e]
    · exact ⟨fun _ => id, ht, W, Subset.rfl, le_self_add, hs⟩
    · refine Ends.bind (both_leaves X I T F opens Z C _ u hs) fun r h => ⟨fun _ => id, ht.grow h.1, ?_⟩
      cases p <;> exact h.2.2
  rcases c with (c | m | ⟨m, l, y⟩) | c | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | ⟨i, k, v⟩
  · exact Ends.bind (both_leaves X I T F opens Z C _ u hs) fun r h => ⟨fun _ => id, ht.grow h.1, h.2.2⟩
  · refine Ends.bind (both_leaves X I T F opens Z C _ u hs) fun r h => ?_
    obtain ⟨_ | a, v⟩ := r
    · exact ⟨fun _ => id, ht.grow h.1, h.2.2⟩
    · show (_ ∧ _ ∧ _)
      dsimp only
      split_ifs <;> exact ⟨fun _ => id, ht.grow h.1, h.2.2⟩
  · simp only [gate, Setup.Setting.gate]
    split_ifs
    · refine Ends.bind (both_leaves X I T F opens Z C (.inl (.inr (.result m))) u hs) fun r h => ?_
      obtain ⟨_ | a, v⟩ := r
      · exact ⟨fun _ => id, ht.grow h.1, h.2.2⟩
      · obtain ⟨g, -, W', z₁, z₂, z₃⟩ := h
        show Common.Leaves _ (Prog.serve _ (ite _ _ _) _)
        split_ifs
        · exact ⟨fun _ => id, ht.grow g, W', z₁, z₂, z₃⟩
        · exact Ends.bind (both_leaves X I T F opens Z C (.inl (.inr (.read m l y))) v z₃) fun r ⟨g', _, W'', y₁, y₂, y₃⟩ =>
            ⟨fun _ => id, (ht.grow g).grow g', W'', z₁.trans y₁, y₂.trans z₂, y₃⟩
    · exact Ends.bind (both_leaves X I T F opens Z C _ u hs) fun r h => ⟨fun _ => id, ht.grow h.1, h.2.2⟩
  · exact other nofun
  · exact other nofun
  · refine Ends.bind (both_leaves X I T F opens Z C (.inl (.inr (.result m))) u hs) fun r h => ?_
    obtain ⟨_ | a, v⟩ := r
    · exact ⟨fun _ => id, ht.grow h.1, h.2.2⟩
    · obtain ⟨g, sh, W', z₁, z₂, z₃⟩ := h
      show Common.Leaves _ (Prog.serve _ (ite _ _ _) _)
      split_ifs with q
      · have nm (n) (e : t.name = some n) : some a.name = some n := (q.2.2.resolve_right fun d => nomatch e.symm.trans d.1).symm.trans e
        refine Ends.bind (both_leaves X I T F opens Z C (.inr (.fix a.name)) v z₃) fun r ⟨g', _, W'', y₁, y₂, y₃⟩ =>
          ⟨nm, fun j m' e => ⟨a.name, rfl, ?_⟩, W'', z₁.trans y₁, y₂.trans z₂, y₃⟩
        by_cases d : j = i
        · subst d
          cases (Function.update_self ..).symm.trans e
          exact g' _ _ (sh a rfl)
        · obtain ⟨n, b, b'⟩ := ht j m' ((Function.update_of_ne d ..).symm.trans e)
          exact nm n b ▸ g' _ _ (g _ _ b')
      · exact ⟨fun _ => id, ht.grow g, W', z₁, z₂, z₃⟩
  all_goals exact other nofun

/-- The label that a read under a label of another step brings. -/
def extra : (B ⊕ P.Look) ⊕ Top S P → Finset S.short.Label
  | .inr (.stream _ a x) => {.inr (a, x)}
  | _ => ∅
omit [E.Chosen] in
theorem card_extra (c : (B ⊕ P.Look) ⊕ Top S P) : (Top.mark starts c).toNat + #(extra c) ≤ (Top.mark Act.brings c).toNat := by
  rcases c with c | c | _ | _ | _ | _ | _ <;> exact le_rfl

/-- All calls below the code but looks, messages and the call that names the set-up. -/
def isDown : S.Act → Bool := fun _ => true

theorem gate_seeded (a : E.KeyName) (c t) (u : (Z.σ × P.Func) × E.Real) {W : Finset E.Dg} (hs : Named W u.2) (ht : Held t u.1.2)
    {L : Finset S.short.Label} (h₁ : seedLabels S.short a W ⊆ L) (h₂ : extra c ⊆ L) :
    ((gate (RB := RB) T c t).serve (both X I T F opens Z C) u).Calls (Sum.elim (Sum.elim (fun _ => false) fun z =>
      (S.OfSeed z.2 ∧ S.short.keyOf z.2 = a) ∧ z ∉ t.name.toFinset ×ˢ L) fun _ => false) 0 := by
  by_cases hc : Top.mark isDown c = false
  · refine serve_none (o := mark isDown) ?_ (by simpa [hc] using gate_mark T isDown (fun _ _ _ => rfl) c t) u
    rintro (c | _ | _ | _ | _ | _ | _) s e
    · exact (calls_draws _ _ _).map
    · trivial
    all_goals cases e
  rcases c with c | c
  · exact absurd rfl hc
  rcases gate_top (RB := RB) T (c := c) (by rintro i m rfl; exact hc rfl) t with ⟨_, e⟩ | ⟨d, f, p, e⟩ <;> rw [e]
  · trivial
  refine Calls.bind (a := 0) (b := 0) (p := both X I T F opens Z C (.inr d) u) (Calls.map ?_) fun _ => trivial
  rw [parties_eq]
  have fresh (w : E.Use) (h : (S.OfSeed (.inl w) ∧ S.short.keyOf (.inl w) = a) ∧ .inl w ∉ L) : ∃ n U, w = .seed n U ∧ n ∉ W := by
    obtain ⟨⟨⟨U, k⟩, k'⟩, k''⟩ := h
    cases w <;> cases k
    exact ⟨_, U, rfl, fun hn => k'' (h₁ (mem_filter.2 ⟨mem_univ _, _, hn, U, rfl, k'⟩))⟩
  refine calls_via_one (o := Sum.elim (fun _ => false) fun y => (S.OfSeed y.2 ∧ S.short.keyOf y.2 = a) ∧ y.2 ∉ L) ?_
    (code_asks X I (o' := fun y => ∃ n U, y.2.2 = .seed n U ∧ n ∉ W) (fun j q w h => ?_) (fun c' _ _ _ => ?_) (fun i m b x e => ?_)
      fun i k w _ s _ e d => ?_)
  · rintro (z | ⟨j, l⟩)
    · exact calls_ask (k := id) _ le_rfl
    · show ((whose d j).elim _ _ : Open S P _).Calls _ _
      cases e' : whose d j with
      | none => trivial
      | some m =>
        obtain ⟨n, b, b'⟩ : ∃ n, t.name = some n ∧ u.1.2.name m = some n := by
          cases p with
          | run => exact ht j m e'
          | clock => exact ht j m e'
          | stream i _ _ _ k => cases e'; exact ht i m k
          | _ => cases e'
        refine (calls_request T F C _ _ j m l fun h => ?_).mono (Nat.one_mul _).le
        simp only [Sum.elim_inr, decide_eq_true_eq, b, b', Option.getD_some] at h ⊢
        exact ⟨h.1, fun k => h.2 (mem_product.2 ⟨by simp, k⟩)⟩
  · exact decide_eq_true (fresh w (of_decide_eq_true h))
  · exact taking_ind X I (J := Named W) (M := fun _ p => p.Calls _ 0) (named_aside X) hs (Keyed.Proof.asks_named hs c')
      fun _ _ _ _ _ _ _ h => Keyed.Proof.asks_named h _
  · subst e
    cases p
    simp [h₂ (mem_singleton_self _)]
  · refine (congrArg Bool.toNat (decide_eq_false fun h => ?_)).le
    obtain ⟨n, U, rfl, hn⟩ := fresh w h
    obtain ⟨r, g, rfl⟩ := realStage_some e
    exact hn (d.2 ▸ hs.1 i k r g)

theorem served_distinct (a : E.KeyName) {n : ℕ} (A : Joint S P B RB α) {m : ℕ} (hm : A.Calls (Top.mark Act.brings) m) (t)
    (u : (Z.σ × P.Func) × E.Real) (w) {W : Finset E.Dg} (V : Finset S.short.Label) (hs : Named W u.2) (ht : Held t u.1.2)
    (hW : #W + #V + m ≤ n) {s : Finset (P.Dg × S.short.Label)} (sub : s ⊆ t.name.toFinset ×ˢ (seedLabels S.short a W ∪ V)) :
    Keyed.Distinct (fun z => S.OfSeed z.2 ∧ S.short.keyOf z.2 = a) n
      (((A.serve (gate T) t).serve (both X I T F opens Z C) u).serve (keeps (Draw.law P)) w) s := by
  induction A generalizing m t u w W V s with
  | ret x => trivial
  | draw l k ih => exact fun b => ih b (hm b) t u w V hs ht hW sub
  | ask c k ih =>
    have e₁ := hm.1
    have e₂ := card_extra c
    have e₃ := card_union_le V (extra c)
    have e₄ := card_union_le (seedLabels S.short a W) (V ∪ extra c)
    have e₅ := Keyed.Proof.card_seedLabels (K := S.short) a W
    have e₆ : #(t.name.toFinset ×ˢ (seedLabels S.short a W ∪ (V ∪ extra c))) ≤ #(seedLabels S.short a W ∪ (V ∪ extra c)) := by
      rw [card_product]
      cases t.name <;> simp
    rw [show (Prog.ask c k).serve (gate T) t = gate T c t >>= fun r => (k r.1).serve (gate T) r.2 from rfl, serve_seq, serve_seq]
    refine Keyed.Proof.distinct_bind (e₆.trans (by omega))
      (serve_none (fun x w e => ?_) (gate_seeded X I T F opens Z C a c t u hs ht (L := seedLabels S.short a W ∪ (V ∪ extra c)) subset_union_left
        (subset_union_right.trans subset_union_right)) w)
      (leaves_result (gate_leaves X I T F opens Z C c t u hs ht) w) (fun r ⟨nm, ht', W', z₁, z₂, hs'⟩ s' sub' =>
        ih r.1.1.1 (hm.2 _) _ _ _ (V ∪ extra c) hs' ht' (by omega) (sub'.trans (product_subset_product (fun x hx => ?_)
          (union_subset_union_left (Keyed.Proof.seedLabels_mono a z₁)))))
      (sub.trans (product_subset_product_right (union_subset_union_right subset_union_left)))
    · rcases x with x | z
      · exact (Calls.call_zero (by cases x; exacts [rfl, by simpa using e]) 0).map
      · exact calls_fetch (Draw.law P) z w _
    · exact Option.mem_toFinset.2 (nm x (Option.mem_toFinset.1 hx))

/-- A solver asks for at most one new label of a seed for each start and each read under a label of another step. -/
theorem solver_distinct {A : Joint S P B RB Prop} (a : E.KeyName) {n : ℕ} (hn : A.Calls (Top.mark Act.brings) n) :
    Keyed.Distinct (fun z => S.OfSeed z.2) n (setSolver T X I F opens Z C a A) ∅ := by
  refine Keyed.Proof.distinct_toKey _ (fun z : P.Dg × S.short.Label => S.short.keyOf z.2) _ _ a _ ?_
  rw [revealed_eq]
  intro s
  refine Keyed.Proof.distinct_map _ ?_
  rw [gated, serve_map]
  refine Keyed.Proof.distinct_map _ ?_
  rw [serve_map, serve_map]
  refine Keyed.Proof.distinct_map _ (served_distinct X I T F opens Z C a A hn _ _ _ (W := ∅) ∅ ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
    (fun _ _ h => by cases h) (by simp) (empty_subset _))
  · rcases h with h | h <;> cases h
  · cases h
end JoinSets
open JoinSets Keyed Keyed.Proof

theorem byUse : ByUse := by
  intro E _ Y S P T X I L B RB opens Z C A n hn
  have h₂ (z : P.Dg × S.short.Label) (_ : S.OfSeed z.2) := L.count z
  have split : setTerms T X I L.fn opens Z C A =
      ∑ a ∈ hiddenSets C, prf Y.oracle L.F₀ (((setSolver T X I L.fn opens Z C a A).via L.π.asking).via (expanding L.gen)) +
      ∑ U ∈ C, ∑ m ∈ range (L.parts * n),
        prg L.gen Y.oracle (toLabel L.gen L.long m ((setSolver T X I L.fn opens Z C (.inl U) A).via L.π.asking)) := by
    rw [setTerms, ← Setup.Proof.Sets.sum_sets, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    refine (inParts _ _ _ _ _ L.π Y.oracle _ _).trans ?_
    rcases a with U | p
    · exact longStreams _ _ _ _ _ _ Y.oracle L.F₀ L.gen L.long _ _ L.plain
        ((partCalls _ _ _ _ L.π _ L.parts n).2.2 _ L.long L.seeds h₂ (solver_distinct X I T L.fn opens Z C _ hn))
    · have kc := keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × S.short.Label) => L.fn z.1 k z.2) (fun z => S.short.keyOf z.2) ∅ (hiddenSets C)
        (.inr p) (revealed T X I L.fn opens Z C A) 0
      have z : Distinct (fun z => S.OfSeed z.2) 0 (setSolver T X I L.fn opens Z C (.inr p) A) ∅ :=
        (longCalls _ _ _ _ _ (fun _ => id) _ _ 0 0).2.2.2.2 (kc.1.of_le fun x => by
          rcases x with y | ⟨m, l⟩
          · simp
          · simp only [Sum.elim_inr, decide_eq_true_eq]
            rintro ⟨U, k⟩ e
            cases k.symm.trans e)
      exact longStreams _ _ _ _ _ _ Y.oracle L.F₀ L.gen L.long _ 0 L.plain ((partCalls _ _ _ _ L.π _ L.parts 0).2.2 _ L.long L.seeds h₂ z)
  rw [split, Form.terms, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    ((L.parts * n : ℕ) * (L.blocks * (L.blocks - 1) / 2 / Fintype.card L.Blk : ℝ)) fun U _ => ?_).trans
    (le_of_eq (by rw [nsmul_eq_mul, Form.squares]; push_cast; ring)))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun m _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, card_range])))
  have k := longCalls _ _ _ _ L.Y₀ L.gen L.long ((setSolver T X I L.fn opens Z C (.inl U) A).via L.π.asking) m 0
  exact (inCounterMode _ _ _ _ _ _ Y.oracle L.enc L.long L.counter L.Y₀ L.gen L.blocks L.len L.cipher _ k.2.1 k.2.2.1).1

end SeedEngine.Specified.Proof
