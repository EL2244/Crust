import SeedEngine.Setup.Proof.Whole
import SeedEngine.Setup.Proof.Promise
import SeedEngine.Keyed.Proof.Queries
/-! The calls of the solvers for hidden seeds and hidden keys for covers. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common
open _root_.SeedEngine.Setup.Setting
open SeedEngine.Setting (hiddenKeys asks perKey)
open Common.Prog (Calls)
open Keyed.Proof (IsFix Inv Named seedLabels calls_via_one calls_serve_two)
open Keyed.Proof renaming Ends.bind → Ends.bind, Ends.seq → Ends.seq, Ends.map → Ends.map, Ends.map' → Ends.map', Ends.pure → Ends.pure,
  Ends.via → Ends.via
namespace Sets
open Gated

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (X : E.Profile) (F : P.Dg → K.Fn)
  {B α : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)

theorem both_asks {c : E.Call} (hc : ¬ IsFix c) (r s) : onBoth T X F opens S C (.inr (.run c r)) s =
    (fun x => (x.1, s.1, x.2)) <$> (asks X c s.2).via fun
      | .inl z => .ask (.inl (.inl z)) .ret
      | .inr (j, p, u) => K.read p u <$> (r j).elim (pure (Classical.arbitrary _)) fun m => openRead T F C s.1.2 j m (.inl u) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

theorem calls_draws {Q β : Type} {R : Q → Type} (o : Q → Bool) (p : Prog P.Draw (Draw.Ans P) β) (n : ℕ) :
    (p.via (R' := Two R (Draw.Ans P)) fun z => .ask (.inr z) .ret).Calls (Sum.elim o fun _ => false) n :=
  (Calls.via (k := 0) (m := 0) (o := fun _ => false) (fun _ => calls_ask (k := id) _ le_rfl) (Calls.none ..)).mono (by simp)

/-- A read is at most one call, for its own label. -/
theorem calls_open (o : E.Hash ⊕ P.Dg × K.Label → Bool) (s i m l) {b : Bool} (h : ∀ n, o (.inr (n, l)) → b) :
    (openRead T F C s i m l).Calls (Sum.elim o fun _ => false) b.toNat :=
  .ite (calls_ask (k := id) _ (by simpa using le (h _)))
    ((calls_fromRun T F (k := 0) (fun _ => calls_draws o _ 0) (fun _ _ _ => calls_draws o _ 0) ..).mono (by simp))

theorem calls_run {o : E.Ask → Bool} {o' : E.Hash ⊕ P.Dg × K.Label → Bool} (h₁ : ∀ z, o' (.inl z) → o (.inl z))
    (h₂ : ∀ j p u n, o' (.inr (n, .inl u)) → o (.inr (j, p, u))) (c : E.Call) (r s) {n : ℕ} (h : (asks X c s.2).Calls o n) :
    (onBoth T X F opens S C (.inr (.run c r)) s).Calls (Sum.elim o' fun _ => false) n := by
  by_cases hc : IsFix c
  · obtain ⟨k, rfl⟩ := hc; trivial
  rw [both_asks T X F opens S C hc]
  refine (calls_via_one ?_ h).map
  rintro (z | ⟨j, p, u⟩)
  · exact calls_ask (k := id) _ (by simpa using le (h₁ z))
  · refine Calls.map ?_
    cases r j
    exacts [trivial, calls_open T F C o' _ _ _ _ (h₂ j p u)]

variable {A : Joint K P B RB α}
theorem revealed_reads {a : E.KeyName} (ha : a ∈ hiddenSets C) {m q : ℕ} (hm : A.Calls (Top.mark SeedEngine.Setting.Call.reads) m)
    (hq : A.Calls (fun | .inr (.stream ..) => true | _ => false) q) :
    (revealed T X F opens S C A).Calls (Sum.elim (fun _ => false) fun z => K.keyOf z.2 = a) (m + q) := by
  have one : perKey a = 1 := by
    rcases a with U | b | U
    · rfl
    · obtain ⟨x, y⟩ := mem_sdiff.1 ha
      exact (y (mem_filter.2 ⟨by simpa [hiddenKeys] using x, b, rfl⟩)).elim
    · rfl
  refine Calls.sample_bind fun s => calls_aside (Calls.map ?_)
  have a₁ := Calls.serve (gate_mark (RB := RB) T _) hm ⟨none, fun _ => none, fun _ => False⟩
  have a₂ := Calls.serve (calls_gate (RB := RB) T (fun | .inr (.stream ..) => true | _ => false) _
    (fun _ => rfl) (fun _ => rfl) (fun c => by rcases c with c | _ | _ <;> exact id) (fun _ _ h => by cases h) fun _ _ _ _ => id) hq
    ⟨none, fun _ => none, fun _ => False⟩
  have e := Calls.serve (o' := Sum.elim (Sum.elim (fun _ => false) fun z => K.keyOf z.2 = a) fun _ => false)
    (h := onBoth T X F opens S C) (k := 1) (fun c s => ?_) (a₁.or a₂)
    ((s, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩), .first (Classical.arbitrary _))
  · simpa using e
  · rcases c with c | n | ⟨c, r⟩ | ⟨i, m, b, x⟩
    · exact (calls_draws _ _ _).map
    · trivial
    · refine (calls_run T X F opens S C (fun _ h => h) (fun _ _ _ _ h => h) c r s (Keyed.Proof.stepReads E X c s.2 a)).mono ?_
      simp only [mark, one]
      cases c.reads <;> simp
    · exact ((calls_open T F C _ _ _ _ _ (b := true) fun _ _ => rfl).mono (by simp [mark])).map

theorem inv_both (c) (s : (S.σ × P.Func) × E.Real) (hs : Inv X s.2) :
    Common.Leaves (fun r => Inv X r.2.2) (onBoth T X F opens S C c s) := by
  rcases c with c | n | ⟨c, r⟩ | ⟨i, m, b, x⟩
  · exact Keyed.Proof.Ends.map _ fun _ => hs
  · exact hs.dressed s.2.hid fun _ => rfl
  · by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; exact hs
    · rw [both_asks T X F opens S C hc]
      exact Keyed.Proof.Ends.map' (Keyed.Proof.Ends.via (Keyed.Proof.inv_asks hs c) _) fun _ h => h
  · exact Keyed.Proof.Ends.map _ fun _ => hs

theorem revealed_hashes (hX : X.Shaped) {N : SeedEngine.Setting.Counts} (hN : N.Under Top.mark Top.taken A) :
    (revealed T X F opens S C A).Calls Sum.isLeft (N.calls E) := by
  refine Calls.sample_bind fun s => calls_aside (Calls.map ?_)
  have a₁ := Calls.serve (gate_mark (RB := RB) T _) hN.1 ⟨none, fun _ => none, fun _ => False⟩
  have a₂ := Calls.serve (gate_mark (RB := RB) T _) hN.2.1 ⟨none, fun _ => none, fun _ => False⟩
  rw [Nat.one_mul] at a₁ a₂
  refine calls_serve_two (I := fun s => Inv X s.2) (fun c s hs => ?_) (inv_both T X F opens S C) a₁ a₂ (Inv.first _)
  rcases c with c | n | ⟨c, r⟩ | ⟨i, m, b, x⟩
  · exact (calls_draws _ _ _).map
  · trivial
  · exact calls_run T X F opens S C (fun _ h => h) (fun _ _ _ _ h => by cases h) c r s (Keyed.Proof.asks_hashes' hX hs c)
  · exact ((calls_open T F C _ _ _ _ _ (b := false) fun _ h => by cases h).mono (by simp)).map

/-! ## One name, and distinct labels -/
section Tools
variable {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem serve_none {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, o x = false → (h x s).Calls o' 0) {p : Prog Q R β} (hp : p.Calls o 0) (s : σ) : (p.serve h s).Calls o' 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih =>
    have e : o x = false := by simpa using hp.1
    exact Calls.bind (a := 0) (b := 0) (hh x s e) fun r => ih r.1 (by simpa [e] using hp.2 r.1) r.2
theorem leaves_result {Z : β → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R β} (hp : Common.Leaves Z p) (s : σ) :
    Common.Leaves (fun r => Z r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Ends.seq (h x s) fun r => ih r.1 (hp r.1) r.2
theorem leaves_state {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (keep : ∀ x s, I s → Common.Leaves (fun r => I r.2) (h x s))
    (p : Prog Q R β) {s : σ} (hs : I s) : Common.Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact Ends.bind (keep x s hs) fun r hr => ih r.1 hr
end Tools

/-- Runs keep their names. -/
def Grow (s s' : P.Func) : Prop := ∀ m n, s.name m = some n → s'.name m = some n

theorem step_grow (s₀ : P.Func) (c : P.Both) (s : P.Func) (h : Grow s₀ s) : Common.Leaves (fun r => Grow s₀ r.2) (step c s) := by
  rcases c with (⟨m, i, τ⟩ | m | ⟨m, l, y⟩) | ⟨m, n⟩ | ⟨m, k, t⟩ <;> simp only [step]
  · refine Ends.pure ?_
    dsimp only; split_ifs <;> exact h
  · split
    exacts [fun _ => h, h]
  · split
    · split_ifs
      exacts [h, fun _ => h, h]
    · exact h
  · refine Ends.pure ?_
    dsimp only
    split_ifs with c
    · intro m' n' e
      have := h m' n' e
      rwa [← Function.update_of_ne (a' := m) (fun d : m' = m => by rw [d, c.1] at this; cases this) (some n) s.name] at this
    · exact h
  · refine Ends.pure ?_
    dsimp only
    split
    · split_ifs <;> exact h
    · exact h

/-- A result shows the name of its run. -/
def Shows : (c : (B ⊕ P.Look) ⊕ Down K P) → Two (Two RB Look.Ans) Down.Ans c → P.Func → Prop
  | .inl (.inr (.result m)), a, s => ∀ x ∈ a, s.name m = some x.name
  | _, _, _ => True

theorem both_leaves (c) (u : (S.σ × P.Func) × E.Real) {Z : Finset E.Dg} (hs : Named Z u.2) :
    Common.Leaves (fun r => Grow u.1.2 r.2.1.2 ∧ Shows c r.1 r.2.1.2 ∧
      ∃ Z', Z ⊆ Z' ∧ #Z' ≤ #Z + (mark SeedEngine.Setting.Call.starts c).toNat ∧ Named Z' r.2.2) (onBoth T X F opens S C c u) := by
  have same (b : Bool) : ∃ Z', Z ⊆ Z' ∧ #Z' ≤ #Z + b.toNat ∧ Named Z' u.2 := ⟨Z, Subset.rfl, le_self_add, hs⟩
  have low (c) : Common.Leaves (fun r => Grow u.1.2 r.2) ((front opens S c u.1.1).serve step u.1.2) :=
    leaves_state (step_grow u.1.2) _ fun _ _ => id
  rcases c with (c | m | ⟨m, l, y⟩) | n | ⟨c, r⟩ | ⟨i, m, b, x⟩
  · exact Ends.map' (Ends.via (low _) _) fun _ h => ⟨h, trivial, same _⟩
  · have res : Common.Leaves (fun r => ∀ x ∈ (r.1.1 : Option P.Result), r.2.name m = some x.name)
        ((front opens S (.inr (.result m)) u.1.1).serve step u.1.2) := by
      refine Ends.bind (P := fun r => ∀ x ∈ (r.1 : Option P.Result), r.2.name m = some x.name) (c := step (.inl (.look (.result m))) u.1.2)
        ?_ fun _ h => Ends.pure h
      simp only [step]
      split
      · rename_i e
        rintro _ _ ⟨⟩
        exact (Promise.kept_iff.1 e).2.1
      · rintro _ ⟨⟩
    exact Ends.map' (Ends.via (Keyed.Proof.Ends.and (low _) res) _) fun _ h => ⟨h.1, h.2, same _⟩
  · exact Ends.map' (Ends.via (low _) _) fun _ h => ⟨h, trivial, same _⟩
  · exact ⟨fun _ _ => id, trivial, same _⟩
  · by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc; exact ⟨fun _ _ => id, trivial, same _⟩
    · rw [both_asks T X F opens S C hc]
      exact Ends.map' (Ends.via (Keyed.Proof.stepped_asks c u.2) _) fun _ h => ⟨fun _ _ => id, trivial, hs.step h⟩
  · exact Ends.map _ fun _ => ⟨fun _ _ => id, trivial, same _⟩

/-- Each admitted run has the admitted name. -/
def Held (t : Gate E P) (s : P.Func) : Prop := ∀ j m, t.runs j = some m → ∃ n, t.name = some n ∧ s.name m = some n
omit [E.Chosen] in
theorem Held.grow {t : Gate E P} {s s' : P.Func} (h : Held t s) (g : Grow s s') : Held t s' :=
  fun j m e => let ⟨n, a, b⟩ := h j m e; ⟨n, a, g m n b⟩

theorem gate_leaves (c t) (u : (S.σ × P.Func) × E.Real) {Z : Finset E.Dg} (hs : Named Z u.2) (ht : Held t u.1.2) :
    Common.Leaves (fun r => (∀ n, t.name = some n → r.1.2.name = some n) ∧ Held r.1.2 r.2.1.2 ∧
      ∃ Z', Z ⊆ Z' ∧ #Z' ≤ #Z + (Top.mark SeedEngine.Setting.Call.starts c).toNat ∧ Named Z' r.2.2)
      ((open' (RB := RB) T c t).serve (onBoth T X F opens S C) u) := by
  have here (b : Bool) : ∃ Z', Z ⊆ Z' ∧ #Z' ≤ #Z + b.toNat ∧ Named Z' u.2 := ⟨Z, Subset.rfl, le_self_add, hs⟩
  rcases c with (c | m | ⟨m, l, y⟩) | c | ⟨i, m⟩ | ⟨i, a, x⟩
  · exact Ends.bind (both_leaves T X F opens S C _ u hs) fun r h => ⟨fun _ => id, ht.grow h.1, h.2.2⟩
  · refine Ends.bind (both_leaves T X F opens S C _ u hs) fun r h => ?_
    obtain ⟨_ | a, v⟩ := r
    · exact ⟨fun _ => id, ht.grow h.1, h.2.2⟩
    · show (_ ∧ _ ∧ _)
      dsimp only
      split_ifs <;> exact ⟨fun _ => id, ht.grow h.1, h.2.2⟩
  · simp only [open', gate]
    split_ifs
    · refine Ends.bind (both_leaves T X F opens S C (.inl (.inr (.result m))) u hs) fun r h => ?_
      obtain ⟨_ | a, v⟩ := r
      · exact ⟨fun _ => id, ht.grow h.1, h.2.2⟩
      · obtain ⟨g, -, Z', z₁, z₂, z₃⟩ := h
        show Common.Leaves _ (Prog.serve _ (ite _ _ _) _)
        split_ifs
        · exact ⟨fun _ => id, ht.grow g, Z', z₁, z₂, z₃⟩
        · exact Ends.bind (both_leaves T X F opens S C (.inl (.inr (.read m l y))) v z₃) fun r ⟨g', _, Z'', y₁, y₂, y₃⟩ =>
            ⟨fun _ => id, (ht.grow g).grow g', Z'', z₁.trans y₁, y₂.trans z₂, y₃⟩
    · exact Ends.bind (both_leaves T X F opens S C _ u hs) fun r h => ⟨fun _ => id, ht.grow h.1, h.2.2⟩
  · rcases gate_run (RB := RB) T c t with e | ⟨i, rfl, e⟩ <;> rw [e]
    · exact Ends.bind (both_leaves T X F opens S C _ u hs) fun r h => ⟨fun _ => id, ht.grow h.1, h.2.2⟩
    · exact ⟨fun _ => id, ht, here _⟩
  · refine Ends.bind (both_leaves T X F opens S C (.inl (.inr (.result m))) u hs) fun r h => ?_
    obtain ⟨_ | a, v⟩ := r
    · exact ⟨fun _ => id, ht.grow h.1, h.2.2⟩
    · obtain ⟨g, sh, Z', z₁, z₂, z₃⟩ := h
      show Common.Leaves _ (Prog.serve _ (ite _ _ _) _)
      split_ifs with q
      · have nm (n) (e : t.name = some n) : some a.name = some n := (q.2.2.resolve_right fun d => nomatch e.symm.trans d.1).symm.trans e
        refine Ends.bind (both_leaves T X F opens S C (.inr (.fix a.name)) v z₃) fun r ⟨g', _, Z'', y₁, y₂, y₃⟩ =>
          ⟨nm, fun j m' e => ⟨a.name, rfl, ?_⟩, Z'', z₁.trans y₁, y₂.trans z₂, y₃⟩
        by_cases d : j = i
        · subst d
          cases (Function.update_self ..).symm.trans e
          exact g' _ _ (sh a rfl)
        · obtain ⟨n, b, b'⟩ := ht j m' ((Function.update_of_ne d ..).symm.trans e)
          exact nm n b ▸ g' _ _ (g _ _ b')
      · exact ⟨fun _ => id, ht.grow g, Z', z₁, z₂, z₃⟩
  · simp only [open', gate]
    split
    · split_ifs
      · exact Ends.bind (both_leaves T X F opens S C _ u hs) fun r h => ⟨fun _ => id, ht.grow h.1, h.2.2⟩
      · exact ⟨fun _ => id, ht, here _⟩
    · exact ⟨fun _ => id, ht, here _⟩

variable (K) in
/-- The labels of the seed under the admitted name and the names of batches in a set. -/
def allowed (a : E.KeyName) (o : Option P.Dg) (Z : Finset E.Dg) : Finset (P.Dg × K.Label) := o.toFinset ×ˢ seedLabels K a Z
theorem card_allowed (a : E.KeyName) (o : Option P.Dg) (Z : Finset E.Dg) : #(allowed K a o Z) ≤ #Z := by
  cases o <;> simp [allowed, Keyed.Proof.card_seedLabels]

theorem gate_seeded (a : E.KeyName) (c t) (u : (S.σ × P.Func) × E.Real) {Z : Finset E.Dg} (hs : Named Z u.2) (ht : Held t u.1.2) :
    ((open' (RB := RB) T c t).serve (onBoth T X F opens S C) u).Calls (Sum.elim (Sum.elim (fun _ => false) fun z =>
      (K.Seeded z.2 ∧ K.keyOf z.2 = a) ∧ z ∉ allowed K a t.name Z) fun _ => false) 0 := by
  by_cases hc : Top.mark (fun _ => true) c = false
  · refine serve_none (o := mark fun _ => true) ?_ (by simpa [hc] using gate_mark T (fun _ => true) c t) u
    rintro (c | n | ⟨c, r⟩ | ⟨i, m, b, x⟩) s e
    · exact (calls_draws _ _ _).map
    · trivial
    · cases e
    · exact (calls_open T F C _ _ _ _ _ (b := false) fun _ h => by simp [SeedEngine.Setting.Keying.Seeded] at h).map
  rcases c with c | c | _ | _ <;> try exact absurd rfl hc
  rcases gate_run (RB := RB) T c t with e | ⟨i, rfl, e⟩ <;> rw [e]
  swap
  · trivial
  refine Calls.bind (a := 0) (b := 0) (p := onBoth T X F opens S C (.inr (.run c t.runs)) u) ?_ fun _ => trivial
  by_cases hf : IsFix c
  · obtain ⟨k, rfl⟩ := hf; trivial
  rw [both_asks T X F opens S C hf]
  refine (calls_via_one ?_ (Keyed.Proof.asks_named hs c)).map
  rintro (z | ⟨j, p, w⟩)
  · exact calls_ask (k := id) _ le_rfl
  · refine Calls.map ?_
    cases e' : t.runs j with
    | none => trivial
    | some m =>
      obtain ⟨n, b, b'⟩ := ht j m e'
      refine .ite (calls_ask (k := id) _ ?_)
        ((calls_fromRun T F (k := 0) (fun _ => calls_draws _ _ 0) (fun _ _ _ => calls_draws _ _ 0) ..).mono (by simp))
      refine (le fun h => ?_).trans_eq (Nat.one_mul _)
      simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq, b', Option.getD_some] at h ⊢
      obtain ⟨⟨⟨n', U, d⟩, k⟩, k'⟩ := h
      cases d
      exact ⟨n', U, rfl, fun hn => k' (mem_product.2 ⟨by simp [b], mem_filter.2 ⟨mem_univ _, n', hn, U, rfl, k⟩⟩)⟩

theorem served_distinct (a : E.KeyName) {n : ℕ} (A : Joint K P B RB α) {m : ℕ}
    (hm : A.Calls (Top.mark SeedEngine.Setting.Call.starts) m) (t) (u : (S.σ × P.Func) × E.Real) (w) {Z : Finset E.Dg}
    (hs : Named Z u.2) (ht : Held t u.1.2) (hZ : #Z + m ≤ n) {s : Finset (P.Dg × K.Label)} (sub : s ⊆ allowed K a t.name Z) :
    Keyed.Distinct (fun z => K.Seeded z.2 ∧ K.keyOf z.2 = a) n
      (((A.serve (open' T) t).serve (onBoth T X F opens S C) u).serve (keeps (Draw.law P)) w) s := by
  induction A generalizing m t u w Z s with
  | ret x => trivial
  | draw l k ih => exact fun b => ih b (hm b) t u w hs ht hZ sub
  | ask c k ih =>
    rw [show (Prog.ask c k).serve (open' T) t = open' T c t >>= fun r => (k r.1).serve (open' T) r.2 from rfl, serve_seq, serve_seq]
    refine Keyed.Proof.distinct_bind ((card_allowed a t.name Z).trans (by omega))
      (serve_none (fun x w e => ?_) (gate_seeded T X F opens S C a c t u hs ht) w)
      (leaves_result (gate_leaves T X F opens S C c t u hs ht) w) (fun r ⟨nm, ht', Z', z₁, z₂, hs'⟩ s' sub' =>
        ih r.1.1.1 (hm.2 _) _ _ _ hs' ht' (by have := hm.1; omega) (sub'.trans (product_subset_product (fun x hx => ?_)
          (Keyed.Proof.seedLabels_mono a z₁)))) sub
    · rcases x with x | z
      · exact (Calls.call_zero (by cases x; exacts [rfl, by simpa using e]) 0).map
      · exact calls_fetch (Draw.law P) z w _
    · exact Option.mem_toFinset.2 (nm x (Option.mem_toFinset.1 hx))

theorem revealed_distinct (a : E.KeyName) {n : ℕ} (hn : A.Calls (Top.mark SeedEngine.Setting.Call.starts) n) :
    Keyed.Distinct (fun z => K.Seeded z.2 ∧ K.keyOf z.2 = a) n (revealed T X F opens S C A) ∅ := fun s => by
  refine Keyed.Proof.distinct_map _ ?_
  rw [serve_map]
  refine Keyed.Proof.distinct_map _ (served_distinct T X F opens S C a A hn _ _ _ (Z := ∅) ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
    (fun _ _ h => by cases h) (by simp) (empty_subset _))
  · rcases h with h | h <;> cases h
  · cases h

/-- A solver asks for at most one new label of a seed for each start. -/
theorem solver_distinct {A : Joint K P B RB Prop} (a : E.KeyName) {n : ℕ} (hn : A.Calls (Top.mark SeedEngine.Setting.Call.starts) n) :
    Keyed.Distinct (fun z => K.Seeded z.2) n (setSolver T X F opens S C a A) ∅ :=
  Keyed.Proof.distinct_toKey _ (fun z : P.Dg × K.Label => K.keyOf z.2) _ _ a _ (revealed_distinct T X F opens S C a hn)
end Sets
open Sets

theorem setCalls : SetCalls := fun E _ X hX K P T F B RB opens S C a ha A => by
  have kc := Keyed.Proof.keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × K.Label) => F z.1 k z.2) (fun z => K.keyOf z.2) ∅ (hiddenSets C) a
    (revealed T X F opens S C A)
  exact ⟨(kc 0).1.of_le fun x => by cases x <;> simp,
    fun m q hm hq => (kc _).2.1 ((revealed_reads T X F opens S C ha hm hq).of_le fun x => by cases x <;> simp),
    fun N hN => (kc _).2.2 (revealed_hashes T X F opens S C hX hN), fun n hn => solver_distinct T X F opens S C a hn⟩

end SeedEngine.Setup.Proof
