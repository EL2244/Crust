import Ml87.Glaze.Centred.Proof.Plants.Effects
import Ml87.Glaze.Centred.Proof.Plants.Early
-- A copy of `Glaze.Centred.Proof.Plants.Tidy` at the constants of ML-DSA-87.
/-! # What the notes keep while calls come in order, and reads that may come early -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α : Type} {C : Finset (Party Γ.ρ)}

variable {k : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}

variable (C) in
/-- The notes of the machine beside those of the safe. -/
structure Tidy (m : Mach π D R) (b : Notes π Γ.ρ) : Prop where
  owner : m.owner = b.owner
  tossed : ∀ i cm, (b.sec (i, cm)).stage ≠ 0 → (i, cm) ∈ m.tossed
  met : ∀ i cm, (i, cm) ∈ m.met → (b.sec (i, cm)).stage = 4
  opened : ∀ sid i y, m.opened sid i = some y → y.2.sid = sid ∧ m.owner (sid, i) = some y.2.cm ∧ y.2.cms i = y.2.cm ∧ ∀ l, ∀ y' ∈ m.opened sid l, y'.2.cms = y.2.cms
  number : ∀ sid k, m.number sid = some k → k < m.count ∧ (∀ l ∉ C, m.opened sid l ≠ none) ∧ ∀ sid', m.number sid' = some k → sid' = sid
  seed : ∀ sid, m.seed sid ≠ none → m.number sid ≠ none
  drawn : ∀ sid i, (sid, i) ∈ m.drawn → m.seed sid ≠ none ∧ ∃ cm ∈ m.owner (sid, i), (i, cm) ∈ m.met
  passed : m.passed ⊆ m.drawn
  made : ∀ y, m.made y ≠ none → y ∈ m.passed
  told : ∀ sid i l, (sid, i, l) ∈ m.told → m.made (sid, i) ≠ none
  checked : ∀ y ∈ m.checked, m.made y ≠ none
  echo : ∀ sid, (m.echo sid = none ↔ m.parts sid = none) ∧ (m.echo sid ≠ none → m.number sid ≠ none ∧ ∀ l ∉ C, m.made (sid, l) ≠ none)
  showed : ∀ y ∈ m.showed, m.echo y.1 ≠ none ∧ y.2 ∉ C
  filed : m.filed ⊆ m.showed
  record : ∀ kid x, m.record kid = some x → kid ∈ m.named ∧ x ∈ m.asked ∧ ∃ A, m.seed x.sid = some (x.salt, x.rho, A)
  kept : ∀ i kid, (i, kid) ∈ m.kept → ∃ x ∈ m.record kid, (x.sid, i) ∈ m.filed
  loaded : ∀ i kid, (i, kid) ∈ m.loaded → i ∉ C ∧ ∀ l ∉ C, (l, kid) ∈ m.kept
  logs : ∀ kid, m.logs kid ≠ [] → ∃ i, (i, kid) ∈ m.loaded
  keyed : ∀ kid, m.keyed kid ≠ none → kid ∈ m.named
variable {test : ℕ → Pair → Prop} {U : PieceSet Γ.ρ} {n : Numbers} {Qr j : ℕ} {X : Fin R → Full Γ}
variable (C) in
/-- All notes of a state. -/
def Neat (k : ℕ) (s : State π D R R₀) : Prop := Tidy C s.1 s.2.1.1 ∧ s.2.1.1.Fine C k
theorem neat_start : Neat C k (start D R z) := ⟨by constructor <;> simp [start], fine_start⟩
section
variable {Q σ β : Type} {V : Q → Type} {h : Host V σ} {p : Prog Q V α} {s : σ}
theorem mem_ends_seq {f : α → Prog Q V β} {r} (hr : .inr r ∈ (ends h (p >>= f) s).support) :
    ∃ a, .inr a ∈ (ends h p s).support ∧ .inr r ∈ (ends h (f a.1) a.2).support := by
  induction p generalizing s with
  | ret a => exact ⟨(a, s), (PMF.mem_support_pure_iff ..).2 rfl, hr⟩
  | draw l g ih =>
    obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih b e).imp fun a c => ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, c.1⟩, c.2⟩
  | ask x g ih =>
    obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases b with b | b
    · cases (PMF.mem_support_pure_iff ..).1 e
    · exact (ih b.1 e).imp fun a c => ⟨(PMF.mem_support_bind_iff ..).2 ⟨_, hb, c.1⟩, c.2⟩
theorem mem_ends_map {f : α → β} {r} (hr : .inr r ∈ (ends h (f <$> p) s).support) : ∃ a, .inr a ∈ (ends h p s).support ∧ r = (f a.1, a.2) :=
  (mem_ends_seq hr).imp fun _ c => ⟨c.1, Sum.inr.inj ((PMF.mem_support_pure_iff ..).1 c.2)⟩
theorem mem_ends_call {x : Q} {r} (hr : .inr r ∈ (ends h (call x) s).support) : .inr r ∈ (h x s).support := by
  obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rcases b with b | b <;> cases (PMF.mem_support_pure_iff ..).1 e
  exact hb
end
theorem mem_safe {y : Chan π Γ} {s r} (hr : .inr r ∈ (ends (under (D := D) test C n Qr k z u X) (safe y) s).support) :
    s.1.1.Open C R₀ y ∧ (r.1, r.2.1) ∈ (step C k z u y s.1).support ∧ r.2.2 = s.2 := by
  have := mem_ends_call hr
  simp only [world] at this; split at this
  · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 this; cases e; exact ⟨‹_›, ha, rfl⟩
  · cases (PMF.mem_support_pure_iff ..).1 this
theorem mem_stopIf {P v s r} (hr : .inr r ∈ (ends (under (D := D) test C n Qr k z u X) (stopIf P v) s).support) : ¬ P ∧ r.2 = s := by
  unfold stopIf at hr; split at hr
  · exact ((Keeps.stop (P := fun _ => False) _).ends hr).1.elim
  · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨‹_›, rfl⟩
/-- A result of the machine comes from a call in order. -/
theorem mem_joint (j1 : 1 ≤ j) {s : State π D R R₀} {y r} (hr : .inr r ∈ (joint test C U n Qr j k z u X y s).support) : s.1.Allows C n Qr y ∧
    ∃ a, .inr a ∈ (ends (under test C n Qr k z u X) (answer test C U j z X y s.1) s.2).support ∧ r = (a.1.1, a.1.2.after C y a.1.1, a.2) := by
  obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases a with a | a <;> cases e
  unfold machine at ha; split at ha
  · exact ((Keeps.stop (P := fun _ => False) _).ends ha).1.elim
  · next c => obtain ⟨b, hb, rfl⟩ := mem_ends_map ha; exact ⟨not_not.1 fun d => c ⟨j1, d⟩, b, hb, rfl⟩
variable {m m' : Mach π D R} {b b' : Notes π Γ.ρ}
theorem Tidy.alike (h : Tidy C m b) (e : Alike m m') : Tidy C m' b := by
  rw [e]; exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16, h.17, h.18, h.19⟩
theorem Tidy.names (h : Tidy C m b) {A N K} (a : m.asked ⊆ A) (c : m.named ⊆ N) (d : ∀ kid, K kid ≠ none → kid ∈ N) : Tidy C { m with asked := A, named := N, keyed := K } b :=
  { h with record := fun kid x e => ⟨c (h.record kid x e).1, a (h.record kid x e).2.1, (h.record kid x e).2.2⟩, keyed := d }
theorem Tidy.note (h : Tidy C m b) (y) : Tidy C (m.note y) b := by
  cases y <;> first | exact h | exact h.names (Set.subset_insert ..) le_rfl h.keyed | exact h.names le_rfl (Set.subset_insert ..) fun _ c => .inr (h.keyed _ c)
/-- One run of the safe moves on. -/
theorem Tidy.moves (h : Tidy C m b) {i cm s} (e : b'.sec = update b.sec (i, cm) s) (old : (b.sec (i, cm)).stage ≠ 4) (t : (i, cm) ∈ m.tossed) {O M}
    (o : O = b'.owner) (o' : ∀ y cm', m.owner y = some cm' → O y = some cm') (a : m.met ⊆ M) (c : ∀ y ∈ M, y ∈ m.met ∨ y = (i, cm) ∧ s.stage = 4) :
    Tidy C { m with owner := O, met := M } b' := { h with
  owner := o
  tossed := fun l cm' d => by
    by_cases f : (l, cm') = (i, cm)
    · exact f ▸ t
    · exact h.tossed _ _ (by rwa [e, update_of_ne f] at d)
  met := fun l cm' d => by
    rcases c _ d with f | ⟨f, g⟩
    · rw [e, update_of_ne fun g => old (by cases g; exact h.met _ _ f)]; exact h.met _ _ f
    · rw [e, f, update_self, g]
  opened := fun sid l y d => let ⟨p, q, r⟩ := h.opened sid l y d; ⟨p, o' _ _ q, r⟩
  drawn := fun sid l d => let ⟨p, cm', q, r⟩ := h.drawn sid l d; ⟨p, cm', o' _ _ q, a r⟩ }
theorem Tidy.still (h : Tidy C m b) {y : Inner π Γ} (al : m.Allows C n Qr y) (e : Effect C m m' y) (a : y.Ans)
    (hy : ¬ y.moves) : Tidy C (m'.after C y a) b := by
  rcases y with y | y | ⟨c, x⟩ | ⟨i, run, x⟩ | _ | _
  · exact h.alike e
  · exact (h.alike e).note y
  · cases x <;> [exact h.alike e; exact h.alike e; exact (h.alike e).names le_rfl (Set.subset_insert ..) fun _ c => .inr ((h.alike e).keyed _ c)]
  rotate_left
  · exact h.alike e
  · exact h.alike e
  obtain ⟨-, hi, al⟩ := al
  cases x with
  | deal | take | greet | meet => exact (hy rfl).elim
  | ora y => exact (h.alike e).note y
  | describe | sign | verify => exact h.alike e
  | toss => have g := h.alike e; exact { g with tossed := fun _ _ c => .inr (g.tossed _ _ c) }
  | coin r =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    obtain ⟨c, e⟩ := e
    have g : Tidy C { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) } b := { h with
      opened := fun sid l y d => by
        have a := h.opened sid; have b := al.2.2.2
        simp only [Option.mem_def] at a b ⊢
        by_cases f : sid = r.sid
        · subst f; simp only [update_self] at d ⊢; grind [update_apply, Option.mem_def]
        · simp only [update_of_ne f] at d ⊢; exact a l y d
      number := fun sid k d => ⟨(h.number sid k d).1, fun l c => by
        have := (h.number sid k d).2.1 l c
        by_cases f : sid = r.sid
        · subst f; simp only [update_self]; grind [update_apply, Option.mem_def]
        · simpa only [update_of_ne f] using this, (h.number sid k d).2.2⟩ }
    obtain ⟨rfl, -⟩ | ⟨full, new, lt, coins, rfl⟩ := e
    · exact g
    · exact { g with
        number := fun sid k d => by
          by_cases f : sid = r.sid
          · subst f; simp only [update_self, Option.some.injEq] at d; subst d
            exact ⟨Nat.lt_succ_self _, fun l c => let ⟨_, e, _⟩ := full l c; Option.ne_none_iff_exists'.2 ⟨_, e⟩,
              fun sid' d' => by_contra fun f => (g.number _ _ ((update_of_ne f ..).symm.trans d')).1.false⟩
          · obtain ⟨a, b, c⟩ := g.number sid k ((update_of_ne f ..).symm.trans d)
            refine ⟨a.trans (Nat.lt_succ_self _), b, fun sid' d' => ?_⟩
            by_cases f' : sid' = r.sid
            · subst f'; simp only [update_self, Option.some.injEq] at d'; subst d'; exact a.false.elim
            · exact c _ ((update_of_ne f' ..).symm.trans d')
        seed := fun sid d => by have := g.seed sid d; grind [update_apply, Option.mem_def]
        echo := fun sid => by have := g.echo sid; grind [update_apply, Option.mem_def] }
  | draw r coins =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    have g := h.alike e; rw [e] at g ⊢
    exact { g with
      seed := fun sid d => by have := h.seed sid; grind [update_apply, Option.mem_def]
      drawn := fun sid l d => by have := h.drawn sid l; grind [update_apply, Option.mem_def]
      passed := fun y d => by have := @h.passed y; grind
      made := fun y d => .inl (h.made y d)
      record := fun kid x d => by
        obtain ⟨p, q, A, s⟩ := h.record kid x d
        refine ⟨p, q, A, ?_⟩
        by_cases f : x.sid = r.sid
        · rw [f] at s; rw [f]; exact (update_self ..).trans (congrArg some (al.2.2.2.2.2 _ s).symm)
        · exact (update_of_ne f ..).trans s }
  | commit r =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    have g := h.alike e; rw [e] at g ⊢
    exact { g with
      made := fun y d => by have := h.made y; grind [update_apply, Option.mem_def]
      told := fun sid l l' d => by have := h.told sid l l' d; grind [update_apply, Option.mem_def]
      checked := fun y d => by have := h.checked y d; grind [update_apply, Option.mem_def]
      echo := fun sid => by have := h.echo sid; grind [update_apply, Option.mem_def] }
  | agree r l =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    have g := h.alike e; rw [e] at g ⊢
    exact { g with told := fun sid l l' d => by have := h.told sid l l'; grind }
  | check r agree =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    have g := h.alike e; rw [e] at g ⊢
    exact { g with checked := fun y d => by have := h.checked y; grind }
  | «open» r =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    have last {m' : Mach π D R} (g : Tidy C m' b) (d : m'.echo r.sid ≠ none) : Tidy C { m' with showed := insert (r.sid, i) m'.showed } b :=
      { g with showed := fun y c => by have := g.showed y; grind, filed := fun y c => .inr (g.filed c) }
    obtain ⟨d, rfl⟩ | ⟨new, op, p, e⟩ := e
    · exact last h d
    have g : Tidy C { m with echo := update m.echo r.sid (some (r.coms, op)), parts := update m.parts r.sid (some p) } b := { h with
      echo := fun sid => by have := h.echo sid; have := h.seed r.sid; unfold Mach.Mine at al; grind [update_apply, Option.mem_def]
      showed := fun y d => by have := h.showed y d; grind [update_apply, Option.mem_def] }
    obtain rfl | ⟨kid, k, x, -, -, rfl⟩ := e
    · exact last g (by simp)
    · exact last (g.names (Set.subset_insert ..) (Set.subset_insert ..) fun kid' d => by have := h.keyed kid'; grind [update_apply, Option.mem_def]) (by simp)
  | store r lst kid u t =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    have g := h.alike e; rw [e] at g ⊢
    exact { g with
      filed := fun y d => by have := @h.filed y; grind
      record := fun kid' x d => by have := h.record kid' x; unfold Mach.Mine at al; grind [update_apply, Option.mem_def]
      kept := fun l kid' d => by
        rcases d with d | ⟨-, d⟩
        · obtain ⟨x, p, q⟩ := h.kept l kid' d
          by_cases f : kid' = kid
          · subst f; exact ⟨x, (update_self ..).trans (congrArg some (al.2.2.2.1 x p).symm), .inr q⟩
          · exact ⟨x, (update_of_ne f ..).trans p, .inr q⟩
        · cases d; exact ⟨_, update_self .., .inl rfl⟩
      loaded := fun l kid' d => ⟨(h.loaded l kid' d).1, fun l' c => .inl ((h.loaded l kid' d).2 l' c)⟩
      keyed := fun kid' d => .inr (h.keyed kid' d) }
  | load kid =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    have g := h.alike e; rw [e] at g ⊢
    exact { g with loaded := fun l kid' d => by have := h.loaded l kid'; grind, logs := fun kid' d => (h.logs kid' d).imp fun _ c => .inr c }
  | session kid y =>
    dsimp only at al; clear hy; dsimp only [Mach.after]
    have g := h.alike e; rw [e] at g ⊢
    exact { g with logs := fun kid' d => by have := h.logs kid'; grind [update_apply, Option.mem_def] }
theorem Neat.step (j1 : 1 ≤ j) {s : State π D R R₀} (h : Neat C k s) (y) : ∀ r, .inr r ∈ (joint test C U n Qr j k z u X y s).support → Neat C k r.2 := by
  intro r hr
  obtain ⟨al, a, ha, rfl⟩ := mem_joint j1 hr
  refine ⟨?_, ends_inv (I := fun s : Safe π Γ R₀ × Outer D R => s.1.1.Fine C k) (fun x s r i c => ?_) _ h.2 a ha⟩
  swap
  · rcases x with x | x | v
    · simp only [world] at c; split at c
      · obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 c; cases e; exact i.step ‹_› a ha
      · cases (PMF.mem_support_pure_iff ..).1 c
    · obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 c; cases e; exact i
    · cases (PMF.mem_support_pure_iff ..).1 c
  by_cases hy : y.moves
  swap
  · obtain ⟨e, e'⟩ := (keeps_answer y hy).ends ha
    exact e' ▸ h.1.still al e _ hy
  obtain ⟨m, ⟨b, T⟩, s⟩ := s
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _ <;> try (cases hy; done)
  obtain ⟨-, hi, al⟩ := al
  have shape {y : Chan π Γ} {P : Notes π Γ.ρ → Prop} {r} (l : Leaves (fun r => P r.2) (code C k z u y b)) (c : y matches .deal .. | .take .. | .greet .. | .meet ..)
      (hr : r ∈ (Plants.step C k z u y (b, T)).support) : P r.2.1 := by
    cases y <;> first | (cases c; done) | (obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact lawWith_leaves l _ x hx)
  cases x <;> try (cases hy; done)
  case deal cm count keys =>
    obtain ⟨_, h₁, ha⟩ := mem_ends_seq ha
    obtain ⟨c, hc, rfl⟩ := mem_ends_map ((mem_stopIf h₁).2 ▸ ha)
    obtain ⟨o, hs, -⟩ := mem_safe hc
    obtain ⟨e, t, e'⟩ := shape (y := .deal i cm count keys) (P := fun b' => b.owner = b'.owner ∧ ∃ t, b'.sec = update b.sec (i, cm) t) (lv_seq _ fun _ => lv_seq _ fun _ => by exact ⟨rfl, _, rfl⟩) rfl hs
    exact h.1.moves e' (by rw [o.2.1]; norm_num) al (h.1.owner.trans e) (fun _ _ c => c) le_rfl fun _ c => .inl c
  case take cm cms parcels =>
    obtain ⟨c, hc, rfl⟩ := mem_ends_map ha
    obtain ⟨o, hs, -⟩ := mem_safe hc
    obtain ⟨e, t, e'⟩ := shape (y := .take i cm cms parcels) (P := fun b' => b.owner = b'.owner ∧ ∃ t, b'.sec = update b.sec (i, cm) t) (lv_seq _ fun _ => by exact ⟨rfl, _, rfl⟩) rfl hs
    exact h.1.moves e' (by rw [o.2.1]; norm_num) (h.1.tossed _ _ (by rw [o.2.1]; norm_num)) (h.1.owner.trans e) (fun _ _ c => c) le_rfl fun _ c => .inl c
  case greet cm sid =>
    obtain ⟨_, h₁, ha⟩ := mem_ends_seq ha
    obtain ⟨c, hc, rfl⟩ := mem_ends_map ((mem_stopIf h₁).2 ▸ ha)
    obtain ⟨o, hs, -⟩ := mem_safe hc
    obtain ⟨e, t, e'⟩ := shape (y := .greet i cm sid) (P := fun b' => update b.owner (sid, i) (some cm) = b'.owner ∧ ∃ t, b'.sec = update b.sec (i, cm) t)
      (lv_seq _ fun _ => lv_seq _ fun _ => by exact ⟨rfl, _, rfl⟩) rfl hs
    exact h.1.moves e' (by rw [o.2.1]; norm_num) al.2.1 ((congrArg (update · _ _) h.1.owner).trans e)
      (fun y _ c => (update_of_ne (fun f => by rw [f, al.1] at c; cases c) ..).trans c) le_rfl fun _ c => .inl c
  case meet r same =>
    obtain ⟨c, hc, rfl⟩ := mem_ends_map ha
    obtain ⟨o, hs, -⟩ := mem_safe hc
    obtain ⟨x, hx, e⟩ := (PMF.mem_support_map_iff ..).1 hs
    obtain ⟨e₁, t, e₂, e₃⟩ := lawWith_leaves (P := fun y : Prop × Notes π Γ.ρ => b.owner = y.2.owner ∧ ∃ t, y.2.sec = update b.sec (i, r.cm) t ∧ (y.1 → t.stage = 4))
      (p := code C k z u (.meet i r.cm same) b) (lv_seq _ fun _ => by exact ⟨rfl, _, rfl, fun a => if_pos a⟩) _ x hx
    obtain ⟨f₁, f₂⟩ := Prod.mk.inj e
    have g {M} := h.1.moves (M := M) e₂ (by rw [o.2]; norm_num) (h.1.tossed _ _ (by rw [o.2]; norm_num)) (h.1.owner.trans e₁) fun _ _ c => c
    simp only [Mach.after, ← f₁, ← f₂]; split
    · exact g (Set.subset_insert ..) fun _ c => c.symm.imp_right fun d => ⟨d, e₃ ‹_›⟩
    · exact g le_rfl fun _ c => .inl c
/-- The same below a caller. -/
theorem read_early' (y : Low π Γ R₀) (hy : ¬ (y matches .pub (.coin ..) | .pub (.commit ..))) (p : Prog (Inner π Γ) Inner.Ans α) (V : Bool → ℝ≥0∞) (F : α → ℝ≥0∞)
    (m : Mach π D R) (b : Notes π Γ.ρ) (T) (s : Outer D R) : val (joint test C U n Qr j k z u X) V p (F ·.1) (m, (b, T), s) =
      mean (ro Low.law y T) fun r => val (joint test C U n Qr j k z u X) V p (F ·.1) (m, (b, r.2), s) := by
  have e (T) := val_serve (E := V) (under test C n Qr k z u X) (machine test C U n Qr j z X) p (fun r => F r.1.1) m ((b, T), s)
  exact (e T).symm.trans ((read_early _ y hy _ V (fun a : α × Mach π D R => F a.1) b T s).trans (congrArg _ (funext fun r => e r.2)))

end Glaze.Game.Generated.Plants
