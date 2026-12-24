import Block.Active.Proof.Wire.Shape
import Block.Active.Proof.Wire.Advance
/-! # What a start and a step do to the runs -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {α β γ : Type} {F : Face G} {ρ : Rules G} {s : Crs G}

section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop}
theorem leaves_all (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_map {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P' (f a)) p) : Leaves P' (f <$> p) := leaves_bind h fun _ => id
theorem leaves_mono {P₂ : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P₂ a) : Leaves P₂ p := by
  induction p with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_serve {p : Prog Q R α} (h : Leaves P p) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (t : σ) : Leaves (P ·.1) (p.serve k t) := by
  induction p generalizing t with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b) t
  | ask x _ ih => exact leaves_bind (leaves_all (P := fun _ => True) (k x t) fun _ => trivial) fun r _ => ih r.1 (h r.1) r.2
theorem leaves_via {p : Prog Q R α} (h : Leaves P p) (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via k) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact leaves_bind (leaves_all (P := fun _ => True) (k x) fun _ => trivial) fun r _ => ih r (h r)
theorem leaves_state {B : σ → Prop} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : ∀ x t, B t → Leaves (B ·.2) (k x t)) (p : Prog Q R α) {t : σ}
    (b : B t) : Leaves (B ·.2) (p.serve k t) := by
  induction p generalizing t with
  | ret a => exact b
  | draw _ _ ih => exact fun c => ih c b
  | ask x _ ih => exact leaves_bind (h x t b) fun r c => ih r.1 c
end

/-- The run waits on the echo `e` after `n` replies. -/
def Waits (n : ℕ) (a : Run G) : Prop := ∀ e f, a.wait = some (e, f) → (e = some .one ↔ n = 1) ∧ (n = 0 → e = none) ∧
  ∃ k, ∀ r, Shape (n + 1) k (f r).run
theorem leaves_settle (l : List (Run G)) (c : ℕ) (a : Run G) {n k} {p : Steps G (Kept G)} (hp : Shape n k p.run) :
    Leaves (fun r => ∃ b, r.2.runs = l.set c b ∧ b.party = a.party ∧ b.dg = a.dg ∧ Waits n b ∧ (r.1 = none → b.wait = none ∧ b.kept = a.kept))
      (ofCoins (World.settle (F := F) (real ρ s) ⟨l, [], [], []⟩ c a p)) := by
  rw [World.settle, ofCoins_seq]
  refine leaves_bind (hp.leaves _) ?_
  rintro ((_ | kept) | ⟨m, f⟩) h
  · exact ⟨_, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩⟩
  · show ∃ b, _
    rw [if_neg (show ¬ (real (F := F) ρ s).stops a kept from id)]
    exact ⟨_, rfl, rfl, rfl, nofun, nofun⟩
  · refine ⟨_, rfl, rfl, rfl, ?_, nofun⟩
    rintro _ _ ⟨⟩
    refine ⟨h.1, fun e => ?_, _, h.2.2⟩
    rcases e' : m.echo with _ | x
    exacts [rfl, absurd e (h.2.1 x e').2.2]
theorem sends_first (D : Scene G) (j : Party G) : (∀ x, ∃ m f, (D.party j x).run = .ask (.send m) f) ∧
    ∀ c, ∃ m f, (newcomer (G := G) j c).run = .ask (.send m) f := ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩
theorem leaves_start (hρ : ρ.Ok) (j t W) (h : Parties G) : Leaves (fun r => r.1 = none ∧ r.2.runs = h.runs ∨
    r.1.isSome ∧ ∃ a, r.2.runs = h.runs ++ [a] ∧ a.party = j ∧ a.dg = (t, []) ∧ a.kept = none ∧ Waits 0 a)
      (ofCoins (parties (F := F) ρ s (.start j t W) h)) := by
  rw [parties, Parties.run, ofCoins_fmap, answer]
  refine leaves_map (iteInduction (motive := fun p => Leaves _ (ofCoins p)) (fun c => ?_) fun _ => Or.inl ⟨rfl, rfl⟩)
  rw [ofCoins_seq]
  refine leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) ?_
  rintro (x | _) -
  swap; · exact Or.inl ⟨rfl, rfl⟩
  have key (p : Steps G (Kept G)) (hp : Shape 0 0 p.run) (e : ∃ m f, p.run = .ask (.send m) f) (a : Run G) (ha : a.kept = none) :
      Leaves (fun r => r.1.isSome ∧ ∃ b, r.2.runs = h.runs ++ [b] ∧ b.party = a.party ∧ b.dg = a.dg ∧ b.kept = none ∧ Waits 0 b)
        (ofCoins (World.settle (F := F) (real ρ s) ⟨h.runs ++ [a], [], [], []⟩ h.runs.length a p)) := by
    have := leaves_settle (F := F) (ρ := ρ) (s := s) (h.runs ++ [a]) h.runs.length a hp
    obtain ⟨m, f, e⟩ := e
    rw [World.settle, e] at this ⊢
    obtain ⟨b, h1, h2, h3, h4, -⟩ := this
    refine ⟨rfl, b, by simpa using h1, h2, h3, ?_, h4⟩
    have := congrArg (·[h.runs.length]?) h1
    simp only [List.getElem?_set_self (show h.runs.length < (h.runs ++ [a]).length by simp), Option.some.injEq] at this
    rw [← this]; exact ha
  refine leaves_mono (key _ ?_ ?_ ⟨j, (t, []), x, 0, none, 0, none, none⟩ rfl) fun r q => .inr ⟨by simpa using q.1, q.2⟩
  · split_ifs
    exacts [(shapes G ρ _ t j hρ c.1).1 x, (shapes G ρ _ t j hρ c.1).1 x, (shapes G ρ s t j hρ c.1).2 _]
  · split_ifs
    exacts [(sends_first _ j).1 x, (sends_first _ j).1 x, (sends_first (scene ρ s t) j).2 _]
theorem leaves_step {c r held v y} {h : Parties G} {a e f} (ha : h.runs[c]? = some a) (hw : a.wait = some (e, f)) {n} (hn : Waits n a) :
    Leaves (fun u => ∃ b, u.2.runs = h.runs.set c b ∧ b.party = a.party ∧ b.dg = (a.dg.1, r :: a.dg.2) ∧ Waits (n + 1) b ∧
      (u.1 = none → b.wait = none ∧ b.kept = a.kept)) (ofCoins (parties (F := F) ρ s (.step c r held v y) h)) := by
  obtain ⟨-, -, k, hk⟩ := hn e f hw
  simp only [parties, ha, hw, Parties.run]
  rw [ofCoins_fmap]
  exact leaves_map (leaves_mono (leaves_settle h.runs c _ (hk _)) fun u ⟨b, h1, h2, h3, h4, h5⟩ =>
    ⟨b, h1, h2, h3, h4, fun q => h5 (by simpa using q)⟩)
theorem step_idle {c r held v y} {h : Parties G} (hw : ∀ a ∈ h.runs[c]?, a.wait = none) :
    parties (F := F) ρ s (.step c r held v y) h = pure (none, h) := by
  rcases ha : h.runs[c]? with _ | a
  · simp only [parties, ha]
  · simp only [parties, ha, hw a ha]
theorem pass_idle {c v} {h : Parties G} (hw : ∀ a ∈ h.runs[c]?, a.kept = none) : parties (F := F) ρ s (.pass c v) h = pure (none, h) := by
  rcases ha : h.runs[c]? with _ | a
  · simp only [parties, ha]
  · simp only [parties, ha, hw a ha, Option.isSome_none, Bool.false_eq_true, false_and, and_false, if_false]
theorem leaves_pass (c v) (h : Parties G) : Leaves (·.2.runs = h.runs) (ofCoins (parties (F := F) ρ s (.pass c v) h)) := by
  rcases ha : h.runs[c]? with _ | a
  · simp only [parties, ha]; exact rfl
  simp only [parties, ha]
  split_ifs
  · rw [ofCoins_fmap]; exact leaves_map (leaves_all _ fun r => by dsimp only; split_ifs <;> rfl)
  · exact rfl
theorem leaves_base (x) (h : Parties G) : Leaves (·.2.runs = h.runs) (ofCoins (parties (F := F) ρ s (.base x) h)) := by
  rw [parties, ofCoins_fmap]; exact leaves_map (leaves_all _ fun _ => rfl)
end MoulinBlock.EngineWire.Apart
