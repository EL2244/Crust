import LowerBounds.Generic.Dispersed.Proof.Low
/-! # What a step does to the book and to the cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal

section Each
variable {Z V σ : Type} {h h' : Z → σ → PMF (V × σ)} {n : ℕ} {pts : Fin n → Z}
theorem each_still {v : Fin n → V} {s : σ} (e : ∀ i, h (pts i) s = .pure (v i, s)) :
    lawWith (R := fun _ => V) h (each n fun i => call (pts i)) s = .pure (v, s) := by
  induction n with
  | zero => rw [each_zero, lawWith_pure, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    rw [each_succ, lawWith_call_seq, e 0, PMF.pure_bind, lawWith_seq, ih fun i => e i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, s)) (Fin.cons_self_tail v)
theorem each_congr (e : ∀ i s, h (pts i) s = h' (pts i) s) (s : σ) :
    lawWith (R := fun _ => V) h (each n fun i => call (pts i)) s = lawWith (R := fun _ => V) h' (each n fun i => call (pts i)) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [each_succ, lawWith_call_seq, lawWith_call_seq, e 0]
    refine congrArg _ (funext fun r => ?_)
    rw [lawWith_seq, lawWith_seq, ih fun i => e i.succ]; rfl
theorem each_inv {Inv : σ → Prop} (e : ∀ i s, Inv s → ∀ r ∈ (h (pts i) s).support, Inv r.2) {s : σ} (hs : Inv s) :
    ∀ r ∈ (lawWith (R := fun _ => V) h (each n fun i => call (pts i)) s).support, Inv r.2 := by
  induction n generalizing s with
  | zero => intro r hr; rw [each_zero, mem_lawWith_pure] at hr; exact hr ▸ hs
  | succ n ih =>
    intro r hr
    rw [each_succ, mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    rw [lawWith_call] at hx
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    exact ih (fun i => e i.succ) (e 0 s hs x hx) y hy
end Each

theorem fresh_other {Z V : Type} [Fintype V] [Nonempty V] {z : Z} {T : Table Z V} {r : V × Table Z V}
    (hr : r ∈ (fresh Z V z T).support) {y : Z} (hy : y ≠ z) : r.2 y = T y := by
  rcases e : T z with _ | w
  · rw [fresh_none e] at hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact update_of_ne hy _ _
  · rw [fresh_some e] at hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rfl

namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) {τ : Type}
variable (C : Finset (Fin ω.N)) (ks : Fin ω.N → Key F) (sg : Signs S τ) (bl : Blocks F τ) (cl : ω.CellHost)
  (hide : Option ℕ) (pk : S.Γ.PK)

theorem top_out_support {msg : Bytes} {B : Finset (Fin ω.N)} (h : ω.formed msg ∧ ω.Names B) (s : ω.St τ) :
    ∀ r ∈ (ω.top C ks sg bl cl hide pk (.inl (msg, B)) s).support,
      ∃ d ∈ (lawWith (ω.own C ks cl) (ω.dataOf (hide = some (num s.1 (S.rep pk msg))) (S.rep pk msg) B) s.2.1).support,
        r.2.2.1 = d.2 ∧ ((s.1.kept (S.rep pk msg) ≠ none ∧ r.2.1 = s.1.see msg ∧ r.2.2.2 = s.2.2) ∨
          (s.1.kept (S.rep pk msg) = none ∧ ∃ a ∈ (sg msg s.2.2).support,
            ∃ b ∈ (lawWith bl (ω.blocksOf (hide = some (num s.1 (S.rep pk msg))) d.1.1 (S.rep pk msg)) a.2).support,
              r.2.1 = s.1.record (S.rep pk msg) msg a.1 (ω.encode a.1 + pad b.1) ∧ r.2.2.2 = b.2)) := by
  intro r hr
  by_contra hn
  refine (mean_ind_eq_zero _ (fun r' => r' = r)).1 ?_ r hr rfl
  rw [mean_top_out _ _ _ _ _ _ _ _ h]
  refine le_antisymm (mean_le _ fun d hd => ?_) zero_le
  rcases e : s.1.kept (S.rep pk msg) with _ | en
  · refine mean_le _ fun a ha => mean_le _ fun b hb => (ind_neg ?_).le
    rintro rfl
    exact hn ⟨d, hd, rfl, .inr ⟨e, a, ha, b, hb, rfl, rfl⟩⟩
  · refine (ind_neg ?_).le
    rintro rfl
    exact hn ⟨d, hd, rfl, .inl ⟨by simp [e], rfl, rfl⟩⟩

/-- The four ways in which a call changes the book. -/
inductive Move (bk : ω.Book) : ω.Call → ω.Book → Prop
  | stay {x} (h : ω.valueOf pk x = none) : Move bk x bk
  | see {msg B} (h : ω.formed msg ∧ ω.Names B) (e : bk.kept (S.rep pk msg) ≠ none) : Move bk (.inl (msg, B)) (bk.see msg)
  | enter {msg B} (h : ω.formed msg ∧ ω.Names B) (e : bk.kept (S.rep pk msg) = none) (a x) :
      Move bk (.inl (msg, B)) (bk.record (S.rep pk msg) msg a x)
  | give {x} (h : ω.Gives C x) : Move bk (.inr x) (bk.give x)
theorem top_move (x : ω.Call) (s : ω.St τ) : ∀ r ∈ (ω.top C ks sg bl cl hide pk x s).support, ω.Move C pk s.1 x r.2.1 := by
  intro r hr
  rcases x with ⟨msg, B⟩ | x
  · by_cases h : ω.formed msg ∧ ω.Names B
    · obtain ⟨d, -, -, ⟨e, e', -⟩ | ⟨e, a, -, b, -, e', -⟩⟩ := ω.top_out_support C ks sg bl cl hide pk h s r hr
      · exact e' ▸ .see h e
      · exact e' ▸ .enter h e _ _
    · rw [top_refuse _ _ _ _ _ _ _ _ h] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      exact .stay (if_neg h)
  · by_cases h : ω.Gives C x
    · rw [top_token _ _ _ _ _ _ _ _ h] at hr
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .give h
    · rw [top_deny _ _ _ _ _ _ _ _ h] at hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      exact .stay rfl

/-- What always holds of the book. -/
structure Sound (bk : ω.Book) : Prop where
  below : ∀ mu e, bk.kept mu = some e → e.number < bk.count
  once : ∀ mu mu' e e', bk.kept mu = some e → bk.kept mu' = some e' → e.number = e'.number → mu = mu'
  seen : ∀ x ∈ bk.given, x.2.1 ∈ bk.seen
  formed : ∀ m ∈ bk.seen, ω.formed m
theorem sound_start : ω.Sound ω.start := ⟨by simp [start], by simp [start], by simp [start], by simp [start]⟩
variable {ω C pk}
theorem kept_record {bk : ω.Book} {mu msg a x mu' e} (h : (bk.record mu msg a x).kept mu' = some e) :
    (mu' = mu ∧ e = ⟨bk.count, msg, a, x⟩) ∨ (mu' ≠ mu ∧ bk.kept mu' = some e) := by
  by_cases hm : mu' = mu
  · subst hm; simp [Book.record] at h; exact .inl ⟨rfl, h.symm⟩
  · simp [Book.record, update_of_ne hm] at h; exact .inr ⟨hm, h⟩
theorem Move.sound {bk bk' : ω.Book} {x} (m : ω.Move C pk bk x bk') (h : ω.Sound bk) : ω.Sound bk' := by
  cases m with
  | stay => exact h
  | see t e => exact ⟨h.below, h.once, fun x hx => List.mem_cons_of_mem _ (h.seen x hx),
      fun m hm => (List.mem_cons.1 hm).elim (· ▸ t.1) (h.formed m)⟩
  | enter t e a x =>
    refine ⟨fun mu e he => ?_, fun mu mu' e e' he he' hn => ?_, fun x hx => List.mem_cons_of_mem _ (h.seen x hx),
      fun m hm => (List.mem_cons.1 hm).elim (· ▸ t.1) (h.formed m)⟩
    · rcases kept_record he with ⟨-, rfl⟩ | ⟨-, he⟩
      · exact Nat.lt_succ_self _
      · exact (h.below _ _ he).trans (Nat.lt_succ_self _)
    · rcases kept_record he with ⟨rfl, rfl⟩ | ⟨-, he⟩ <;> rcases kept_record he' with ⟨rfl, rfl⟩ | ⟨-, he'⟩
      · rfl
      · exact absurd hn (h.below _ _ he').ne'
      · exact absurd hn (h.below _ _ he).ne
      · exact h.once _ _ _ _ he he' hn
  | give t => exact ⟨h.below, h.once, fun y hy => (List.mem_cons.1 hy).elim (· ▸ List.mem_cons_self)
      fun hy => List.mem_cons_of_mem _ (h.seen y hy), fun m hm => (List.mem_cons.1 hm).elim (· ▸ t.2.1) (h.formed m)⟩
theorem Move.kept {bk bk' : ω.Book} {x} (m : ω.Move C pk bk x bk') {mu e} (h : bk.kept mu = some e) : bk'.kept mu = some e := by
  cases m with
  | enter t e' a x =>
    have : mu ≠ S.rep pk _ := fun hm => by rw [← hm, h] at e'; cases e'
    simp [Book.record, update_of_ne this, h]
  | _ => exact h
theorem Move.given {bk bk' : ω.Book} {x} (m : ω.Move C pk bk x bk') {y} (h : y ∈ bk.given) : y ∈ bk'.given := by
  cases m with
  | give t => exact List.mem_cons_of_mem _ h
  | _ => exact h

/-- The value `μ` has the number `j`. -/
def Post (j : ℕ) (mu : Bytes) (bk : ω.Book) : Prop := ω.Sound bk ∧ ∃ e, bk.kept mu = some e ∧ e.number = j
theorem Move.post {bk bk' : ω.Book} {x} (m : ω.Move C pk bk x bk') {j mu} (h : Post j mu bk) : Post j mu bk' :=
  ⟨m.sound h.1, h.2.imp fun _ he => ⟨m.kept he.1, he.2⟩⟩
theorem Post.num_iff {bk : ω.Book} {j mu} (h : Post j mu bk) (mu' : Bytes) : mu' = mu ↔ num bk mu' = j := by
  obtain ⟨hs, e, he, rfl⟩ := h
  refine ⟨fun hm => by simp [hm, num, he], fun hn => ?_⟩
  rcases he' : bk.kept mu' with _ | e'
  · simp [num, he'] at hn; exact absurd hn (hs.below _ _ he).ne'
  · simp [num, he'] at hn; exact hs.once _ _ _ _ he' he hn
theorem post_enter {bk : ω.Book} (h : ω.Sound bk) {msg B} (t : ω.formed msg ∧ ω.Names B) (e : bk.kept (S.rep pk msg) = none) (a x) :
    Post bk.count (S.rep pk msg) (bk.record (S.rep pk msg) msg a x) :=
  ⟨(Move.enter (C := ∅) t e a x).sound h, ⟨bk.count, msg, a, x⟩, by simp [Book.record], rfl⟩

/-- The count of numbered values stays within the number of values that the opener asks. -/
theorem count_le {α : Type} {n : ℕ} {h : (x : ω.Call) → ω.St τ → PMF (ω.Reply x × ω.St τ)}
    (hm : ∀ x s, ∀ r ∈ (h x s).support, ω.Move C pk s.1 x r.2.1) (p : Prog ω.Call ω.Reply α) {seen : Finset Bytes}
    (hp : Spans (ω.valueOf pk) n p seen) {s : ω.St τ} (hs : s.1.count = #seen ∧ ∀ mu, mu ∈ seen ↔ s.1.kept mu ≠ none) :
    ∀ r ∈ (lawWith h p s).support, r.2.1.count ≤ n := by
  induction p generalizing s seen with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs.1 ▸ hp
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih y.1 (hp y.1) ?_ r hb
    have m := hm x s y hy
    generalize y.2.1 = bk' at m
    cases m with
    | stay e => simpa [e] using hs
    | @see msg B t e =>
      have : seen ∪ (ω.valueOf pk (.inl (msg, B))).toFinset = seen := by
        simp only [valueOf, if_pos t, Option.toFinset_some]
        exact union_eq_left.2 (singleton_subset_iff.2 ((hs.2 _).2 e))
      rw [this]; exact hs
    | @enter msg B t e a x =>
      simp only [valueOf, if_pos t, Option.toFinset_some]
      refine ⟨?_, fun mu => ?_⟩
      · rw [union_comm, ← insert_eq, card_insert_of_notMem fun hm => (hs.2 _).1 hm e, ← hs.1]; rfl
      · rw [mem_union, mem_singleton, hs.2]
        by_cases hm : mu = S.rep pk msg
        · simp [Book.record, hm]
        · simp [Book.record, hm, update_of_ne hm]
    | give t => simpa [valueOf, Book.give] using hs

/-- The event `E_j`. -/
def Event (Λ : Stock S) (C : Finset (Fin ω.N)) (pk : S.Γ.PK) (j : ℕ) (r : (Bytes × S.Γ.Sig) × ω.Book) : Prop :=
  Λ.valid pk (S.rep pk r.1.1) r.1.2 ∧ (∃ sg, r.2.Holds pk r.1.1 j sg) ∧
    (∀ m ∈ r.2.seen, S.rep pk m = S.rep pk r.1.1 → m = r.1.1) ∧ ¬ ω.Signed C r.2.given r.1.1
theorem Post.event_mu {Λ : Stock S} {j mu} {r : (Bytes × S.Γ.Sig) × ω.Book} (h : Post j mu r.2) (e : Event Λ C pk j r) :
    S.rep pk r.1.1 = mu := by
  obtain ⟨-, ⟨sg, x, hx⟩, -⟩ := e
  exact (h.num_iff _).2 (by simp [num, hx])
end Wrap

end LowerBounds.Generic.Dispersed
