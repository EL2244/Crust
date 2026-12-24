import OutsideTables.Proof.Sampled.Steps

/-! # The sampler on messages lies under drawn moves and exact noise -/
noncomputable section
namespace OutsideTables.Sampled
open Common Common.KeyOnly Function Classical Wire
open MoulinCores.Joined (Below)
open MoulinTables (Name Shift Shares Under exactNoise)
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)

/-- The pairs of a helper and an attempt for which noise was drawn. -/
def used (W : Desk R) : Set (p.Helper × Name) := {z | (z.1, z.2.unpair.1) ∈ W.handed ∧ ∃ x, W.book.orders z.2.unpair.1 = some x ∧ z.2.unpair.2 < x.attempts}
structure Tidy (W : Desk R) : Prop where
  few : Few cap W.book
  filed : ∀ z ∈ W.handed, W.book.orders z.2 ≠ none
  sent : ∀ z ∈ used W, z.2 ∈ W.book.committed
def left (W : Desk R) : ℕ := cap * p.M - (used W).ncard
/-- One column of a cell with other moves. -/
def turn (u : Cells p) (b : Name) (a : p.Helper) (v : Fin p.most → Shift) : Cells p := update u b fun i => update (u b i) a (v i)
/-- The moves of named batches that are still to be read have the distribution `μ`, apart from all else. -/
def Steady (μ : PMF Shift) (W : Desk R) (M : PMF (Cells p)) : Prop := ∀ b a, W.named b ≠ none → (a, b) ∉ W.handed →
  ∀ ψ : Cells p → ℝ≥0∞, mean M ψ = mean M fun u => mean (each p.most fun _ => μ) fun v => ψ (turn u b a v)
variable {C C' cap}
theorem Tidy.same {W W' : Desk R} (t : Tidy cap W) (o : ∀ b x, W.book.orders b = some x → W'.book.orders b = some x) (h : W'.handed = W.handed) :
    used W' = used W := by
  ext z
  simp only [used, h, Set.mem_setOf_eq, and_congr_right_iff]
  intro hz
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (t.filed _ hz)
  simp only [hy, o _ _ hy]
theorem Tidy.next {W W' : Desk R} (t : Tidy cap W) (few : Few cap W'.book) (sub : W.book.committed ⊆ W'.book.committed)
    (o : ∀ b x, W.book.orders b = some x → W'.book.orders b = some x) (h : W'.handed = W.handed) : Tidy cap W' ∧ left cap W' = left cap W :=
  ⟨⟨few, fun z hz => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (t.filed z (h ▸ hz))
    simp [o _ _ hy], fun z hz => sub (t.sent z (t.same o h ▸ hz))⟩, by simp only [left, t.same o h]⟩
theorem Tidy.still {W W' : Desk R} (t : Tidy cap W) (s : Still W W') : Tidy cap W' ∧ left cap W' = left cap W :=
  t.next (by unfold Few; rw [s.1.1, s.1.2.1]; exact t.few) s.1.1.ge s.1.2.2 s.2.2
theorem Tidy.opened {W : Desk R} (t : Tidy cap W) (b x ν) : Tidy cap (opened C C' cap W b x ν) ∧ left cap (opened C C' cap W b x ν) = left cap W := by
  obtain ⟨a, c, d⟩ := counted_keeps (C := C) (fun i => ν.split C' (nameOf b i)) (nameOf b) (List.range x.attempts) W.book t.few
  exact t.next a c (fun b x h => d ▸ h) rfl
theorem Tidy.after {W : Desk R} (t : Tidy cap W) {a b x} (o : W.book.orders b = some x) (new : (a, b) ∉ W.handed) (full : Full W b x) :
    let W' : Desk R := { W with handed := insert (a, b) W.handed }
    Tidy cap W' ∧ left cap W' + x.attempts = left cap W := by
  intro W'
  have e : used W' = used W ∪ (fun i => (a, nameOf b i)) '' (range x.attempts : Set ℕ) := by
    ext ⟨l, n⟩
    simp only [used, W', Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_union, Set.mem_image, coe_range, Set.mem_Iio, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | h, y, hy, lt⟩
      · exact .inr ⟨_, by rw [o] at hy; exact Option.some.inj hy ▸ lt, rfl, Nat.pair_unpair n⟩
      · exact .inl ⟨h, y, hy, lt⟩
    · rintro (⟨h, y⟩ | ⟨i, lt, rfl, rfl⟩)
      · exact ⟨.inr h, y⟩
      · simp only [Nat.unpair_pair]; exact ⟨.inl ⟨trivial, trivial⟩, x, o, lt⟩
  have t' : Tidy cap W' := ⟨t.few, fun z hz => hz.elim (fun c => by simp [c, W', o]) (t.filed z), fun z hz => by
    rcases e ▸ hz with h | ⟨i, lt, rfl⟩
    exacts [t.sent z h, full i (by simpa using lt)]⟩
  refine ⟨t', ?_⟩
  have fin : ((Set.univ : Set p.Helper) ×ˢ W.book.committed).Finite := Set.finite_univ.prod t.few.1
  have s : used W' ⊆ Set.univ ×ˢ W.book.committed := fun z hz => ⟨trivial, t'.sent z hz⟩
  have le := Set.ncard_le_ncard s fin
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at le
  have le' : p.M * W.book.committed.ncard ≤ cap * p.M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (t.few.2.1.trans t.few.2.2)
  have c : (used W').ncard = (used W).ncard + x.attempts := by
    rw [e, Set.ncard_union_eq _ ((fin.subset s).subset (e ▸ Set.subset_union_left)) ((Finset.finite_toSet _).image _),
      Set.ncard_image_of_injective _ fun i j h => (Nat.pair_eq_pair.1 (congrArg Prod.snd h)).2, Set.ncard_coe_finset, card_range]
    refine Set.disjoint_left.2 ?_
    rintro _ h ⟨i, -, rfl⟩
    exact new (by simpa using h.1)
  simp only [left]
  omega
theorem Steady.opened {μ} {W : Desk R} {M} (s : Steady μ W M) (b x ν) :
    Steady μ (opened C C' cap W b x ν) (M.bind fun u => (each p.most fun _ => each p.M fun _ => μ).map (merge W b u)) := by
  intro k a hn hc ψ
  simp only [mean_bind, mean_map]
  by_cases old : W.named k = none
  · obtain rfl : k = b := by
      by_contra ne
      exact hn (by simp [Sampled.opened, ne, old])
    refine mean_congr _ fun u _ => ?_
    rw [mean_column μ a]
    refine mean_congr _ fun δ _ => mean_congr _ fun v _ => congrArg ψ ?_
    simp [turn, merge, old]
  · rw [s k a old hc]
    refine mean_congr _ fun u _ => ?_
    rw [mean_comm]
    refine mean_congr _ fun δ _ => mean_congr _ fun v _ => congrArg ψ ?_
    unfold merge
    split_ifs with e
    · have : k ≠ b := fun c => old (c ▸ e)
      simp only [turn, update_of_ne this, update_comm this]
    · rfl
theorem Steady.turned {μ} {W W' : Desk R} {M} (s : Steady μ W M) {a b} (e₁ : W'.named = W.named) (e₂ : W'.handed = insert (a, b) W.handed) (v) :
    Steady μ W' (M.map (turn · b a v)) := by
  intro k l hn hc ψ
  rw [e₂, Set.mem_insert_iff, not_or] at hc
  simp only [mean_map]
  rw [s k l (e₁ ▸ hn) hc.2]
  refine mean_congr _ fun u _ => mean_congr _ fun v' _ => congrArg ψ ?_
  by_cases e : k = b
  · subst e
    have : l ≠ a := fun e => hc.1 (by rw [e])
    simp only [turn, update_self, update_idem, update_comm this]
  · simp only [turn, update_of_ne e, update_of_ne (Ne.symm e), update_comm e]

variable (C C' cap) {sampler : Shares → PMF Pair} {μ : PMF Shift} {F : ℝ}
theorem run_le (under : Under 17 p.dev sampler μ F) {τ : Type} (h : (x : Bytes ⊕ Table R) → τ → PMF (Two (fun _ => Out) Table.Val x × τ))
    (φ : (α × Book p) × τ → ℝ≥0∞) (A : Player R α) : ∀ (W : Desk R) (V : Vault p) (t : τ) (M : PMF (Cells p)), Tidy cap W → Steady μ W M →
    mean (lawWith h (A.serve (hostOf (moveWith sampler C C' Cs cap key)) (W, V)) t) (fun r => φ ((r.1.1, r.1.2.1.book), r.2)) ≤
      .ofReal F ^ left cap W * mean M fun u =>
        mean (lawWith h (A.serve (fun x s => (relay μ x).serve (hostOf (move C C' Cs cap key)) s) (place u W, V)) t) fun r => φ ((r.1.1, r.1.2.1.book), r.2) := by
  have one : 1 ≤ ENNReal.ofReal F := MoulinTables.Sampled.Under.one_le under
  induction A with
  | ret a =>
    intro W V t M _ _
    have e (s : Both R) (g) : mean (lawWith h ((Prog.ret a : Player R α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.1.book), r.2)) = φ ((a, s.1.book), t) :=
      mean_pure _ _
    simp only [e]
    exact le_trans (mean_const M _).ge (le_mul_of_one_le_left' (one_le_pow₀ one))
  | draw d k ih =>
    intro W V t M tw sw
    have e (s : Both R) (g) : mean (lawWith h ((Prog.draw d k : Player R α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.1.book), r.2)) =
        mean d fun b => mean (lawWith h ((k b).serve g s) t) fun r => φ ((r.1.1, r.1.2.1.book), r.2) := mean_bind _ _ _
    simp only [e]
    rw [mean_comm, ← mean_mul]
    exact mean_mono _ fun b _ => ih b W V t M tw sw
  | ask x k ih =>
    intro W V t M tw sw
    have e (s : Both R) (g) : mean (lawWith h ((Prog.ask x k : Player R α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.1.book), r.2)) =
        mean (lawWith h (g x s) t) fun o => mean (lawWith h ((k o.1.1).serve g o.1.2) o.2) fun r => φ ((r.1.1, r.1.2.1.book), r.2) :=
      mean_lawWith_seq _ _ (g x s) (fun o => (k o.1).serve g o.2) t
    simp only [e]
    by_cases px : ∀ a b n, x ≠ .inr (.hand a b n)
    · obtain ⟨a, b⟩ := plain C C' Cs cap key sampler μ px W V
      simp only [a, mean_lawWith_map]
      rw [mean_comm, ← mean_mul]
      refine mean_mono _ fun o ho => ?_
      have s := b.mem h t o ho
      have := ih o.1.1 o.1.2.1 o.1.2.2 o.2 M (tw.still s).1 fun a j x y => sw a j (s.2.1 ▸ x) (s.2.2 ▸ y)
      rwa [(tw.still s).2] at this
    push Not at px
    obtain ⟨a, b, ν, rfl⟩ := px
    simp only [relay, serve_seq, serve_sample, serve_call, bind_map_left, hostOf, with_hand, placed_hand, mean_draw]
    cases o : W.book.orders b with
    | none =>
      simp only [Option.elim_none, lawWith_pure, mean_pure, mean_const]
      exact ih none W V t M tw sw
    | some x =>
      simp only [Option.elim_some]
      by_cases g : W.Ready C a b x
      swap
      · simp only [if_neg g, lawWith_pure, mean_pure, mean_const]
        exact ih none W V t M tw sw
      simp only [if_pos g, mean_lawWith_map]
      obtain ⟨t₁, l₁⟩ := tw.opened (C := C) (C' := C') b x (W.naming b ν)
      have s₁ := sw.opened (C := C) (C' := C') (cap := cap) b x (W.naming b ν)
      have o₁ : (opened C C' cap W b x (W.naming b ν)).book.orders b = some x :=
        (counted_keeps (C := C) (fun i => (W.naming b ν).split C' (nameOf b i)) (nameOf b) (List.range x.attempts) W.book tw.few).2.2 ▸ o
      have n₁ : (opened C C' cap W b x (W.naming b ν)).named b ≠ none := by simp [opened]
      have h₁ : (a, b) ∉ (opened C C' cap W b x (W.naming b ν)).handed := g.2.2.2.1
      generalize opened C C' cap W b x (W.naming b ν) = W₁ at *
      generalize W.naming b ν = ν₁
      generalize hM : (M.bind fun u => (each p.most fun _ => each p.M fun _ => μ).map (merge W b u)) = M₁ at s₁
      have back (ψ : Cells p → ℝ≥0∞) : (mean M fun u => mean (each p.most fun _ => each p.M fun _ => μ) fun δ => ψ (merge W b u δ)) = mean M₁ ψ := by
        simp only [← hM, mean_bind, mean_map]
      rw [← l₁]
      by_cases f : Full W₁ b x
      swap
      · simp only [if_neg f, lawWith_pure, mean_pure]
        exact (ih none W₁ V t M₁ t₁ s₁).trans_eq (congrArg _ (back _).symm)
      simp only [if_pos f]
      obtain ⟨t₂, l₂⟩ := t₁.after o₁ h₁ f
      let G (u : Cells p) (δ : Moves p) := giving C C' Cs key
        (fun m n => exactNoise 17 p.dev (m.shares (ν₁.slot n) n a) (beyond δ n.unpair.2 a)) W₁ V a b x ν₁
      let ψ (u : Cells p) (o : (Option (Handed R) × Both R) × τ) := mean (lawWith h ((k (lift u o.1).1).serve
        (fun x s => (relay μ x).serve (hostOf (move C C' Cs cap key)) s) (lift u o.1).2) o.2) fun r => φ ((r.1.1, r.1.2.1.book), r.2)
      refine le_trans ?_ (mul_le_mul_right (back fun u => mean (lawWith h (G u (u b)) t) (ψ u)).ge _)
      rw [s₁ b a n₁ h₁, ← l₂, pow_add, mul_comm (_ ^ left cap _), mul_assoc]
      refine (below_giving C C' Cs key under W₁ V a b x ν₁ 0 τ h t _).trans (mul_le_mul_right ?_ _)
      rw [mean_draw, mean_comm, ← mean_mul]
      refine mean_mono _ fun v _ => ?_
      have col (δ : Moves p) : G 0 (fun i => update (δ i) a (v i)) = G 0 fun i => update ((0 : Moves p) i) a (v i) := by
        refine congrArg (fun z => giving C C' Cs key z W₁ V a b x ν₁) (funext₂ fun m n => congrArg _ ?_)
        unfold beyond
        split_ifs <;> simp
      have e₂ (u : Cells p) : G (turn u b a v) (turn u b a v b) = G 0 fun i => update ((0 : Moves p) i) a (v i) := by
        rw [turn, update_self]; exact col _
      simp only [e₂]
      rw [mean_comm, ← mean_mul]
      refine mean_mono _ fun o ho => ?_
      have l : Ends (fun r : Option (Handed R) × Both R => r.2.1 = { W₁ with handed := insert (a, b) W₁.handed })
          (G 0 fun i => update ((0 : Moves p) i) a (v i)) := .after _ fun _ => .map (.all _ fun _ => rfl)
      have s := l.mem h t o ho
      have := ih o.1.1 o.1.2.1 o.1.2.2 o.2 _ (s ▸ t₂) (s₁.turned (a := a) (b := b) (by rw [s]) (by rw [s]) v)
      rw [mean_map] at this
      simpa only [ψ, lift, ← s] using this
theorem below (under : Under 17 p.dev sampler μ F) (A : Player R α) : Below (.ofReal F ^ (cap * p.M))
    ((fun r => (r.1, r.2.1.book)) <$> A.serve (hostOf (moveWith sampler C C' Cs cap key)) ({}, {}))
    ((fun r => (r.1, r.2.1.book)) <$> (moving μ A).serve (hostOf (move C C' Cs cap key)) ({}, {})) := fun τ h t φ => by
  have none : used ({} : Desk R) = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h.1
  have := run_le C C' Cs cap key under h φ A {} {} t (.pure 0) ⟨⟨Set.finite_empty, by simp, Nat.zero_le _⟩, nofun, fun _ h => h.1.elim⟩
    fun _ _ e => absurd rfl e
  rw [mean_pure, show left cap ({} : Desk R) = cap * p.M by simp [left, none]] at this
  rw [moving_eq, serve_via, mean_lawWith_map, mean_lawWith_map]
  exact this

end OutsideTables.Sampled
