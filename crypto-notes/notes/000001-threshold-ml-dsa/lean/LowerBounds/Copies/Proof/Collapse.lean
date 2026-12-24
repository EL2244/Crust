import LowerBounds.Copies.Statement.Collapse
import LowerBounds.Copies.Proof.Count
import Common.Threshold.Proof.Simulate
import Common.Threshold.Proof.Serve
/-! # Proof of the collapse

Both games run the same steps in the same order. A relation between their states holds after each move. -/
noncomputable section
namespace LowerBounds.Copies.Collapse
open Classical Common Function Common.Threshold.Witness

section
variable {Q Q' α σ₁ σ₂ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Two hosts that answer each call by one program, and keep a relation between their states. -/
theorem sim (h₁ : (x : Q) → σ₁ → Prog Q' R' (R x × σ₁)) (h₂ : (x : Q) → σ₂ → Prog Q' R' (R x × σ₂)) (Rel : σ₁ → σ₂ → Prop)
    (agree : ∀ x s₁ s₂, Rel s₁ s₂ → ∃ (γ : Type) (q : Prog Q' R' γ) (f₁ : γ → R x × σ₁) (f₂ : γ → R x × σ₂),
      h₁ x s₁ = f₁ <$> q ∧ h₂ x s₂ = f₂ <$> q ∧ ∀ c, (f₁ c).1 = (f₂ c).1 ∧ Rel (f₁ c).2 (f₂ c).2)
    (K₁ : α × σ₁ → Prog Q' R' Prop) (K₂ : α × σ₂ → Prog Q' R' Prop)
    (hK : ∀ a s₁ s₂, Rel s₁ s₂ → (K₁ (a, s₁)).Le (K₂ (a, s₂))) (p : Prog Q R α) (s₁ : σ₁) (s₂ : σ₂) (hs : Rel s₁ s₂) :
    ((p.serve h₁ s₁).bind K₁).Le ((p.serve h₂ s₂).bind K₂) := by
  induction p generalizing s₁ s₂ with
  | ret a => exact hK a s₁ s₂ hs
  | draw d f ih => exact Prog.Le.draw d fun b => ih b s₁ s₂ hs
  | ask x f ih =>
    obtain ⟨γ, q, f₁, f₂, e₁, e₂, hc⟩ := agree x s₁ s₂ hs
    simp only [Prog.serve, e₁, e₂, Prog.bind_map', Prog.bind_assoc]
    refine Prog.Le.bind fun c => ?_
    rw [← (hc c).1]
    exact ih _ _ _ (hc c).2

theorem serve_pass (p : Prog Q R α) (s : σ₁) : p.serve (fun o s => (·, s) <$> call o) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw d f ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
end

namespace Protocol
variable {O ι κ Pub X ρ : Type} {RO : O → Type} (P : Protocol O RO ι Pub X) (early : Pub → P.Network ρ)
  (block : ι → Option κ)

theorem answer_off {off : Set ι} {i : ι} (hi : i ∈ off) (m : P.In) (g) : P.answer off (.inr (i, m)) g = pure (none, g) :=
  if_pos hi
theorem answer_on {off : Set ι} {i : ι} (hi : i ∉ off) (m : P.In) (g) : P.answer off (.inr (i, m)) g =
    (fun r => (some r.1, update g.1 i r.2, m :: g.2)) <$> P.step i m (g.1 i) := if_neg hi

theorem not_held {B : Set κ} {b : κ} {i : ι} (hb : b ∉ B) (hi : block i = some b) : i ∉ held block B :=
  fun ⟨_, h, e⟩ => hb (Option.some.inj (hi.symm.trans e) ▸ h)

/-- The blocks hold the states of their parties. -/
def Holds (B : Set κ) (S : κ → ι → Option P.St) (st : ι → P.St) : Prop :=
  ∀ b ∉ B, ∀ i, S b i = if block i = some b then some (st i) else none

variable {P block} in
theorem Holds.step {B : Set κ} {S : κ → ι → Option P.St} {st : ι → P.St} (h : P.Holds block B S st) {b : κ} {i : ι}
    (hi : block i = some b) (t : P.St) : P.Holds block B (update S b (update (S b) i (some t))) (update st i t) := by
  intro b' hb' j
  by_cases e : b' = b
  · subst e
    by_cases ej : j = i
    · subst ej; simp [hi]
    · simp [update_of_ne ej, h b' hb' j]
  · rw [update_of_ne e, h b' hb' j]
    by_cases ej : j = i
    · subst ej; simp [hi, Ne.symm e]
    · rw [update_of_ne ej]

theorem block_step {B : Set κ} {S : κ → ι → Option P.St} {st : ι → P.St} (h : P.Holds block B S st) {off : Set κ} {b : κ}
    (hb : b ∉ B) (hoff : b ∉ off) {i : ι} (hi : block i = some b) (m : P.In) (l) :
    (P.blocks early block).answer off (.inr (b, i, m)) (S, l) =
      (fun r => (some (some r.1), update S b (update (S b) i (some r.2)), (i, m) :: l)) <$> P.step i m (st i) := by
  rw [answer_on _ hoff]
  simp only [blocks, h b hb i, if_pos hi]
  exact Pg.map_map _ _ _

/-- After the early run, the attacker sees the same answers from the blocks as from the parties. -/
theorem late_le (B : Set κ) (pub : Pub) (r : ρ) (seen : List P.In) (A : (P.blocks early block).Network X)
    (S : κ → ι → Option P.St) (g : (ι → P.St) × List P.In) (hS : P.Holds block B S g.1) (hg : ∀ m ∈ g.2, m ∈ seen) :
    ((A.serve ((P.blocks early block).answer B) (S, [])).bind fun z => (P.valid pub z.1).bind fun ok => .ret
      (ok ∧ ¬ (P.blocks early block).excused (pub, r, seen) z.1 ∧ ∀ m ∈ z.2.2, ¬ P.approves m.2 z.1)).Le
    (((A.via (P.toParty early block B)).serve (P.answer (held block B)) g).bind fun z => (P.valid pub z.1).bind fun ok =>
      .ret (ok ∧ ¬ P.excused pub z.1 ∧ ∀ m ∈ z.2.2, ¬ P.approves m z.1)) := by
  rw [Pg.serve_via]
  refine sim _ _ (fun s g => P.Holds block B s.1 g.1 ∧ ∀ m ∈ g.2, m ∈ seen ∨ ∃ i, (i, m) ∈ s.2) ?_ _ _ ?_ A _ _
    ⟨hS, fun m hm => .inl (hg m hm)⟩
  · rintro (o | ⟨b, i, m⟩) ⟨S, l⟩ g ⟨h1, h2⟩
    · exact ⟨_, call o, _, (·, g), rfl, rfl, fun _ => ⟨rfl, h1, h2⟩⟩
    · by_cases hb : b ∈ B
      · exact ⟨Unit, pure (), fun _ => (none, S, l), fun _ => (none, g), answer_off _ hb _ _, by simp only [toParty, if_pos hb]; rfl,
          fun _ => ⟨rfl, h1, h2⟩⟩
      · by_cases hi : block i = some b
        · refine ⟨_, P.step i m (g.1 i), _, fun r => (some (some r.1), update g.1 i r.2, m :: g.2),
            P.block_step early block h1 hb hb hi m l, ?_, fun c => ⟨rfl, h1.step hi _, fun m' hm' => ?_⟩⟩
          · simp only [toParty, if_neg hb, if_pos hi]
            rw [Pg.serve_map, Pg.serve_call, answer_on _ (not_held block hb hi), Pg.map_map]; rfl
          · rcases List.mem_cons.1 hm' with rfl | hm'
            · exact .inr ⟨i, List.mem_cons_self⟩
            · exact (h2 m' hm').imp id fun ⟨j, hj⟩ => ⟨j, List.mem_cons_of_mem _ hj⟩
        · refine ⟨Unit, pure (), fun _ => (some none, S, (i, m) :: l), fun _ => (some none, g), ?_,
            by simp only [toParty, if_neg hb, if_neg hi]; rfl,
            fun _ => ⟨rfl, h1, fun m' hm' => (h2 m' hm').imp id fun ⟨j, hj⟩ => ⟨j, List.mem_cons_of_mem _ hj⟩⟩⟩
          rw [answer_on _ hb]
          have e : S b i = none := (h1 b hb i).trans (if_neg hi)
          simp only [blocks, e]
          exact congrArg (fun S' => Prog.ret (some none, S', (i, m) :: l)) (update_eq_self b S)
  · rintro x s g ⟨-, h2⟩
    refine Prog.Le.bind fun ok => Prog.Le.ret fun ⟨h0, h3, h4⟩ => ⟨h0, fun h => h3 (.inl h), fun m hm ha => ?_⟩
    rcases h2 m hm with h | ⟨i, h⟩
    · exact h3 (.inr ⟨m, h, ha⟩)
    · exact h4 _ h ha

theorem forges_le (E : Env O RO) (B : Set κ) (A : (P.blocks early block).Attacker) :
    (P.blocks early block).forges E B A ≤ P.forges E (held block B) (P.reduce early block B A) := by
  refine Prog.Le.pr E ?_
  simp only [← Pg.bind_eq, Prog.bind_assoc, reduce]
  refine Prog.Le.bind fun ⟨pub, st⟩ => ?_
  simp only [Prog.serve_bind, Prog.serve_serve, Prog.bind_map', Prog.bind_assoc]
  refine sim _ _ (fun g k => (∀ i, k.1.1 i = if i ∈ held block B then some (g.1 i) else none) ∧
    (∀ i ∉ held block B, k.2.1 i = g.1 i) ∧ k.1.2 = g.2 ∧ ∀ m ∈ k.2.2, m ∈ g.2) ?_ _ _ ?_ (early pub) _ _
    ⟨fun _ => rfl, fun _ _ => rfl, rfl, fun _ h => h⟩
  · rintro (o | ⟨i, m⟩) g ⟨k, g'⟩ ⟨h1, h2, h3, h4⟩
    · exact ⟨_, call o, _, (·, k, g'), rfl, rfl, fun _ => ⟨rfl, h1, h2, h3, h4⟩⟩
    · by_cases hi : i ∈ held block B
      · refine ⟨_, P.step i m (g.1 i), _, fun r => (some r.1, (update k.1 i (some r.2), m :: k.2), g'),
          answer_on _ (Set.notMem_empty i) _ _, ?_, fun c => ⟨rfl, fun j => ?_, fun j hj => ?_, congrArg _ h3,
            fun m' hm' => List.mem_cons_of_mem _ (h4 m' hm')⟩⟩
        · have e : k.1 i = some (g.1 i) := (h1 i).trans (if_pos hi)
          simp only [follow, e]
          rw [Pg.serve_map, Pg.serve_via]
          exact (congrArg _ (congrArg _ (serve_pass _ g'))).trans (by rw [Pg.map_map, Pg.map_map]; rfl)
        · by_cases e : j = i
          · subst e; simp [hi]
          · simpa [update_of_ne e] using h1 j
        · have e : j ≠ i := fun e => hj (e ▸ hi)
          simpa [update_of_ne e] using h2 j hj
      · refine ⟨_, P.step i m (g.1 i), _, fun r => (some r.1, (k.1, m :: k.2), update g'.1 i r.2, m :: g'.2),
          answer_on _ (Set.notMem_empty i) _ _, ?_, fun c => ⟨rfl, fun j => ?_, fun j hj => ?_, congrArg _ h3,
            fun m' hm' => List.mem_cons.2 ((List.mem_cons.1 hm').imp id (h4 m'))⟩⟩
        · have e : k.1 i = none := (h1 i).trans (if_neg hi)
          simp only [follow, e]
          rw [Pg.serve_map, Pg.serve_call, answer_on _ hi, Pg.map_map, Pg.map_map, show g'.1 i = g.1 i from h2 i hi]; rfl
        · by_cases e : j = i
          · subst e; simpa [hi] using h1 j
          · simpa [update_of_ne e] using h1 j
        · by_cases e : j = i
          · subst e; simp
          · simpa [update_of_ne e] using h2 j hj
  · rintro r g ⟨k, g'⟩ ⟨h1, h2, h3, h4⟩
    have e : (fun b => if b ∈ B then some fun i => if block i = some b then k.1 i else none else none) =
        fun b => if b ∈ B then some fun i => if block i = some b then some (g.1 i) else none else none := by
      funext b
      split_ifs with hb
      · congr 1; funext i
        split_ifs with hi
        · exact (h1 i).trans (if_pos ⟨b, hb, hi⟩)
        · rfl
      · rfl
    simp only at h3
    simp only [e, h3]
    refine P.late_le early block B pub r g.2 _ _ g' (fun b hb i => ?_) h4
    show (if block i = some b then some (g.1 i) else none) = _
    split_ifs with hi
    · exact congrArg some (h2 i (not_held block hb hi)).symm
    · rfl

theorem signs_le (E : Env O RO) (late : Pub × ρ × List P.In → P.Network X) :
    P.signsLate early block E late ≤ (P.blocks early block).signs E fun p => (late p).via (P.toBlock early block) := by
  refine Prog.Le.pr E ?_
  simp only [← Pg.bind_eq, Prog.bind_assoc]
  refine Prog.Le.bind fun ⟨pub, st⟩ => Prog.Le.bind fun ⟨r, g⟩ => ?_
  show ((late (pub, r, g.2)).serve _ _ |>.bind fun z => P.valid pub z.1).Le
    ((((late (pub, r, g.2)).via _).serve _ _).bind fun z => P.valid pub z.1)
  rw [Pg.serve_via]
  refine sim _ _ (fun g s => P.Holds block ∅ s.1 g.1) ?_ _ _ (fun _ _ _ _ => Prog.Le.refl _) _ _ _ fun _ _ _ => rfl
  rintro (o | ⟨i, m⟩) g ⟨S, l⟩ h
  · exact ⟨_, call o, _, (·, S, l), rfl, rfl, fun _ => ⟨rfl, h⟩⟩
  · rcases hi : block i with _ | b
    · exact ⟨Unit, pure (), fun _ => (none, g), fun _ => (none, S, l), P.answer_off (off := {i | block i = none}) hi _ _,
        by simp only [toBlock, hi]; rfl,
        fun _ => ⟨rfl, h⟩⟩
    · refine ⟨_, P.step i m (g.1 i), _, fun r => (some r.1, update S b (update (S b) i (some r.2)), (i, m) :: l),
        answer_on _ (by simp [hi]) _ _, ?_, fun c => ⟨rfl, h.step hi _⟩⟩
      simp only [toBlock, hi]
      rw [Pg.serve_map, Pg.serve_call, P.block_step early block h (Set.notMem_empty b) (Set.notMem_empty b) hi, Pg.map_map]
      rfl
end Protocol

theorem collapses : Collapses := fun _ _ _ _ _ _ _ P early block E =>
  ⟨P.forges_le early block E, P.signs_le early block E⟩

theorem blockCount : BlockCount := by
  refine ⟨fun ι L f hf => ?_, fun N f h2 h3 => ⟨(Nat.le_div_iff_mul_le (by omega)).2 (by omega), fun e => ?_⟩⟩
  · obtain ⟨part, hpart⟩ := collapse ι L f hf
    refine ⟨fun i => if i ∈ L then some (part i) else none, fun i => by by_cases h : i ∈ L <;> simp [h], fun b => ?_⟩
    refine le_trans (le_of_eq ?_) (hpart b)
    refine Eq.trans (congrArg Set.ncard ?_) (Set.ncard_coe_finset _)
    ext i
    by_cases h : i ∈ L <;> simp [Protocol.held, h]
  · rw [show N - f - f = 1 by omega, Nat.div_one]
end LowerBounds.Copies.Collapse
