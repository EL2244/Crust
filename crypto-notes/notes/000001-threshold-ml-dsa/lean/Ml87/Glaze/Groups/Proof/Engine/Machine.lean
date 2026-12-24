import Ml87.Glaze.Common.Tools.Same
import Ml87.Glaze.Common.Threshold.Proof.Simulate
import Ml87.Glaze.Groups.Statement.Early
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Machine` for keys on small groups.
/-! # One form for all games over a session: a machine answers the calls of the session -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open scoped ENNReal
variable {Γ : Setting} {τ : Testing} {S S' : Session Γ} {α β γ δ : Type}

/-! ## Related draws and programs -/
/-- Where related values are in order, the means are in order. -/
def Tied (r : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop := ∀ (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞),
  (∀ a ∈ p.support, ∀ b ∈ p'.support, r a b → φ a ≤ φ' b) → mean p φ ≤ mean p' φ'
namespace Tied
variable {r r' : α → β → Prop} {p : PMF α} {p' : PMF β} {V : γ → δ → Prop}
theorem pure {a : α} {b : β} (h : r a b) : Tied r (.pure a) (.pure b) := fun φ φ' k => by
  rw [mean_pure, mean_pure]; exact k a (by simp) b (by simp) h
theorem mono (h : Tied r p p') (hr : ∀ a ∈ p.support, ∀ b ∈ p'.support, r a b → r' a b) : Tied r' p p' :=
  fun φ φ' k => h φ φ' fun a ha b hb t => k a ha b hb (hr a ha b hb t)
theorem refl (p : PMF α) : Tied (· = ·) p p := fun _ _ k => mean_mono p fun a ha => k a ha a ha rfl
theorem bind {f : α → PMF γ} {f' : β → PMF δ} (h : Tied r p p') (hf : ∀ a ∈ p.support, ∀ b ∈ p'.support, r a b → Tied V (f a) (f' b)) :
    Tied V (p.bind f) (p'.bind f') := fun φ φ' k => by
  rw [mean_bind, mean_bind]
  exact h _ _ fun a ha b hb t => hf a ha b hb t φ φ' fun c hc d hd v =>
    k c ((PMF.mem_support_bind_iff ..).2 ⟨a, ha, hc⟩) d ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hd⟩) v
theorem draw (ν : PMF α) {f : α → PMF γ} {f' : α → PMF δ} (hf : ∀ a ∈ ν.support, Tied V (f a) (f' a)) : Tied V (ν.bind f) (ν.bind f') :=
  (refl ν).bind fun a ha _ _ e => e ▸ hf a ha
theorem map {f : α → γ} {f' : β → δ} (h : Tied (fun a b => V (f a) (f' b)) p p') : Tied V (p.map f) (p'.map f') := h.bind fun _ _ _ _ t => pure t
theorem mapL {V : γ → β → Prop} {f : α → γ} (h : Tied (fun a b => V (f a) b) p p') : Tied V (p.map f) p' := by
  have := map (f' := id) h; rwa [PMF.map_id] at this
theorem mapR {V : α → δ → Prop} {f : β → δ} (h : Tied (fun a b => V a (f b)) p p') : Tied V p (p'.map f) := by
  have := map (f := id) h; rwa [PMF.map_id] at this
theorem self (ν : PMF α) {V : α → α → Prop} (h : ∀ a ∈ ν.support, V a a) : Tied V ν ν := (refl ν).mono fun a ha _ _ e => e ▸ h a ha
theorem both (ν : PMF α) {f : α → γ} {f' : α → δ} (h : ∀ a ∈ ν.support, V (f a) (f' a)) : Tied V (ν.map f) (ν.map f') :=
  map ((refl ν).mono fun a ha _ _ e => e ▸ h a ha)
theorem eq {p p' : PMF α} (h : Tied (· = ·) p p') : p = p' := by
  have le (a) : p a ≤ p' a := by
    have := h (fun x => if x = a then 1 else 0) (fun x => if x = a then 1 else 0) fun _ _ _ _ e => e ▸ le_rfl
    simpa only [mean, mul_ite, mul_one, mul_zero, tsum_ite_eq] using this
  refine PMF.ext fun a => (le a).eq_of_not_lt fun lt => ?_
  have := ENNReal.tsum_lt_tsum (f := p) (g := p') (by rw [p.tsum_coe]; exact ENNReal.one_ne_top) le lt
  rw [p.tsum_coe, p'.tsum_coe] at this; exact this.false
/-- A program beside two hosts that keep a relation. -/
theorem run {Q σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')} {I : σ → σ' → Prop}
    (step : ∀ x s s', I s s' → Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (h x s) (h' x s')) (p : Prog Q R α) {s s'} (hs : I s s') :
    Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (lawWith h p s) (lawWith h' p s') := by
  induction p generalizing s s' with
  | ret a => exact pure ⟨rfl, hs⟩
  | draw l k ih => exact draw l fun b _ => ih b hs
  | ask x k ih => exact (step x s s' hs).bind fun a _ b _ t => t.1 ▸ ih a.1 t.2
end Tied
section
variable {O : Type} {RO : O → Type}
/-- Two programs on one set of calls, whose results are related. -/
def Like (r : α → β → Prop) (p : Prog O RO α) (p' : Prog O RO β) : Prop := ∀ (σ : Type) (h : (x : O) → σ → PMF (RO x × σ)) (s : σ),
  Tied (fun a b => r a.1 b.1 ∧ a.2 = b.2) (lawWith h p s) (lawWith h p' s)
namespace Like
variable {r r' : α → β → Prop} {p : Prog O RO α} {p' : Prog O RO β} {V : γ → δ → Prop}
theorem pure {a : α} {b : β} (h : r a b) : Like r (Pure.pure a : Prog O RO α) (Pure.pure b) := fun _ _ _ => Tied.pure ⟨h, rfl⟩
theorem mono (h : Like r p p') (hr : ∀ a b, r a b → r' a b) : Like r' p p' := fun σ g s => (h σ g s).mono fun _ _ _ _ t => ⟨hr _ _ t.1, t.2⟩
theorem bind {f : α → Prog O RO γ} {f' : β → Prog O RO δ} (h : Like r p p') (hf : ∀ a b, r a b → Like V (f a) (f' b)) : Like V (p >>= f) (p' >>= f') :=
  fun σ g s => by rw [lawWith_seq, lawWith_seq]; exact (h σ g s).bind fun a _ b _ t => t.2 ▸ hf _ _ t.1 σ g a.2
theorem map {f : α → γ} {f' : β → δ} (h : Like (fun a b => V (f a) (f' b)) p p') : Like V (f <$> p) (f' <$> p') := h.bind fun _ _ t => pure t
theorem mapL {V : γ → β → Prop} {f : α → γ} (h : Like (fun a b => V (f a) b) p p') : Like V (f <$> p) p' := by
  have := map (f' := id) h; rwa [id_map] at this
theorem mapR {V : α → δ → Prop} {f : β → δ} (h : Like (fun a b => V a (f b)) p p') : Like V p (f <$> p') := by
  have := map (f := id) h; rwa [id_map] at this
theorem of_same {p p' : Prog O RO α} (h : p.Same p') : Like (· = ·) p p' := fun σ g s => by
  rw [h σ g s]; exact (Tied.refl _).mono fun _ _ _ _ e => ⟨congrArg _ e, congrArg _ e⟩
theorem refl (p : Prog O RO α) : Like (· = ·) p p := of_same (.refl p)
theorem same {p p' : Prog O RO α} (h : Like (· = ·) p p') : p.Same p' := fun σ g s => ((h σ g s).mono fun _ _ _ _ t => Prod.ext t.1 t.2).eq
theorem left {q : Prog O RO α} (e : q.Same p) (h : Like r p p') : Like r q p' := fun σ g s => e σ g s ▸ h σ g s
theorem right {q : Prog O RO β} (h : Like r p p') (e : p'.Same q) : Like r p q := fun σ g s => e σ g s ▸ h σ g s
theorem sample {l : PMF α} {l' : PMF β} (h : Tied r l l') : Like r (sample l : Prog O RO α) (sample l') := fun _ _ _ =>
  Tied.map (h.mono fun _ _ _ _ t => ⟨t, rfl⟩)
theorem sure {a : α} {l : PMF β} (h : ∀ b ∈ l.support, r a b) : Like r (Pure.pure a : Prog O RO α) (Common.sample l) := fun σ g s φ φ' k => by
  rw [mean_lawWith_pure, mean_lawWith_sample, ← mean_const l (φ (a, s))]
  exact mean_mono l fun b hb => k _ (by simp) (b, s) (mem_lawWith_sample.2 ⟨hb, rfl⟩) ⟨h b hb, rfl⟩
theorem serve {Q σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → Prog O RO (R x × σ)} {h' : (x : Q) → σ' → Prog O RO (R x × σ')} {I : σ → σ' → Prop}
    (step : ∀ x s s', I s s' → Like (fun a b => a.1 = b.1 ∧ I a.2 b.2) (h x s) (h' x s')) (p : Prog Q R α) {s s'} (hs : I s s') :
    Like (fun a b => a.1 = b.1 ∧ I a.2 b.2) (p.serve h s) (p.serve h' s') := by
  induction p using Prog.induction_do generalizing s s' with
  | hp a => exact pure ⟨rfl, hs⟩
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left]; exact (refl _).bind fun a _ e => e ▸ ih a hs
  | hc x k ih => simp only [serve_seq, serve_call]; exact (step x s s' hs).bind fun a b t => t.1 ▸ ih a.1 t.2
end Like
end

/-! ## Machines -/
/-- What answers the calls to the session `S`, for a fixed set of corrupt parties. -/
structure Machine (S : Session Γ) where
  (σ : Type) (start : PMF σ)
  net : (x : S.Net) → σ → PMF (S.Reply x × σ)
  own : Party Γ.ρ → (x : Run Γ) → σ → PMF (x.Ans × σ)
abbrev Oracles (Γ : Setting) := Prog (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ)
/-- Log, parties, machine and board. -/
abbrev Hall (τ : Testing) (S : Session Γ) (σ : Type) := Log (scheme₂ Γ τ S) × (Party Γ.ρ → State₂ Γ) × σ × Board Γ
variable (τ) (C : Finset (Party Γ.ρ)) (m : Machine S) (Qa Qs : ℕ)
def Machine.link (i : Party Γ.ρ) : (x : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → m.σ × Board Γ → Oracles Γ (Two (Hashes₂ Γ) Ask₂.Ans x × m.σ × Board Γ)
  | .inl x, z => (·, z) <$> call x
  | .inr (.inl x), z => sample ((m.own i x z.1).map fun r => (r.1, r.2, z.2))
  | .inr (.inr x), z => sample ((board τ (· ∈ C) (some i) x z.2).map fun r => (r.1, z.1, r.2))
def Machine.ideal (c : Option (Party Γ.ρ)) : (x : S.Net ⊕ Ask₂ Γ) → m.σ × Board Γ → PMF (S.Ans x × m.σ × Board Γ)
  | .inl x, z => (m.net x z.1).map fun r => (r.1, r.2, z.2)
  | .inr (.inl x), z => c.elim (pure (x.refuse, z)) fun i => (m.own i x z.1).map fun r => (r.1, r.2, z.2)
  | .inr (.inr x), z => (board τ (· ∈ C) c x z.2).map fun r => (r.1, z.1, r.2)
def Allowed (w : Log (scheme₂ Γ τ S)) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) : Prop :=
  i ∉ C ∧ (model₂ Γ τ S Qa Qs).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
def Machine.answer : (x : Move (scheme₂ Γ τ S)) → Hall τ S m.σ → Oracles Γ (x.Reply × Hall τ S m.σ)
  | .oracle x, g => (·, g) <$> call x
  | .corrupt _, g => pure (none, g)
  | .step i run x, g => if Allowed τ C Qa Qs g.1 i run x then
      (fun r => (some (r.1.1, []), g.1.add (.step i run x r.1.1 []), @update _ _ (fun a b => Classical.propDecidable (a = b)) g.2.1 i r.1.2, r.2)) <$>
        (step₂ true i run x (g.2.1 i)).serve (m.link τ C i) g.2.2
    else pure (none, g)
  | .ideal c x, g => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, g.1, g.2.1, r.2)) <$> sample (m.ideal τ C c x g.2.2) else pure (none, g)
/-- The verdict, which reads the log alone. -/
def verdict (f : Forgery (types Γ)) (w : Log (scheme₂ Γ τ S)) : Oracles Γ Prop :=
  (fun v => v ∧ (model₂ Γ τ S Qa Qs).New w w.Approved false 0 f) <$> (model₂ Γ τ S Qa Qs).valid w 0 f
/-- The deal, with the input of the adversary. -/
def opening : Oracles Γ (((types Γ).Pub × (Party Γ.ρ → Option (State₂ Γ))) × (Party Γ.ρ → State₂ Γ)) :=
  (fun r => ((r.1, fun i => if i ∈ C then some (r.2 i, fun _ => none) else none), fun i => (r.2 i, fun _ => none))) <$> dealing
def first (pub : (types Γ).Pub) : Log (scheme₂ Γ τ S) := ⟨pub, C.toList.map .corrupt⟩
variable (B : Adversary (scheme₂ Γ τ S) (Forgery (types Γ)))
def Machine.from (x : ((types Γ).Pub × (Party Γ.ρ → Option (State₂ Γ))) × (Party Γ.ρ → State₂ Γ)) (z : m.σ) : Oracles Γ Prop :=
  (B x.1).serve (m.answer τ C Qa Qs) (first τ C x.1.1, x.2, z, {}) >>= fun r => verdict τ Qa Qs r.1 r.2.1
def Machine.game : Oracles Γ Prop := opening C >>= fun x => sample m.start >>= m.from τ C Qa Qs B x

/-- Machines that keep a relation give one game. -/
theorem Machine.tied {m m' : Machine S} {I : m.σ → m'.σ → Prop}
    (net : ∀ x z z', I z z' → Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (m.net x z) (m'.net x z'))
    (own : ∀ i x z z', I z z' → Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (m.own i x z) (m'.own i x z')) (x) {z z'} (h : I z z') :
    (m.from τ C Qa Qs B x z).Same (m'.from τ C Qa Qs B x z') := by
  let J (z : m.σ × Board Γ) (z' : m'.σ × Board Γ) := I z.1 z'.1 ∧ z.2 = z'.2
  have link (i x) (z z') (h : J z z') : Like (fun a b => a.1 = b.1 ∧ J a.2 b.2) (m.link τ C i x z) (m'.link τ C i x z') := by
    rcases x with x | x | x
    · exact Like.map ((Like.refl _).mono fun _ _ e => ⟨e, h⟩)
    · exact .sample (.map ((own i x _ _ h.1).mono fun _ _ _ _ t => ⟨t.1, t.2, h.2⟩))
    · simp only [Machine.link, ← h.2]; exact .sample (.both _ fun _ _ => ⟨rfl, h.1, rfl⟩)
  have ideal (c x) (z z') (h : J z z') : Tied (fun a b => a.1 = b.1 ∧ J a.2 b.2) (m.ideal τ C c x z) (m'.ideal τ C c x z') := by
    rcases x with x | x | x
    · exact .map ((net x _ _ h.1).mono fun _ _ _ _ t => ⟨t.1, t.2, h.2⟩)
    · cases c
      · exact .pure ⟨rfl, h⟩
      · exact .map ((own _ x _ _ h.1).mono fun _ _ _ _ t => ⟨t.1, t.2, h.2⟩)
    · simp only [Machine.ideal, ← h.2]; exact .both _ fun _ _ => ⟨rfl, h.1, rfl⟩
  refine Like.same <| (Like.serve (I := fun g g' => g.1 = g'.1 ∧ g.2.1 = g'.2.1 ∧ J g.2.2 g'.2.2) (fun y g g' t => ?_) _ ⟨rfl, rfl, h, rfl⟩).bind
    fun a b t => by rw [t.1, t.2.1]; exact .refl _
  obtain ⟨w, st, z⟩ := g; obtain ⟨w', st', z'⟩ := g'; obtain ⟨rfl, rfl, t⟩ := t
  rcases y with y | ⟨i, run, y⟩ | i | ⟨c, y⟩ <;> simp only [Machine.answer]
  · exact Like.map ((Like.refl _).mono fun _ _ e => ⟨e, rfl, rfl, t⟩)
  · split
    · exact Like.map ((Like.serve (link i) _ t).mono fun a b u => by rw [u.1]; exact ⟨rfl, rfl, rfl, u.2⟩)
    · exact .pure ⟨rfl, rfl, rfl, t⟩
  · exact .pure ⟨rfl, rfl, rfl, t⟩
  · split
    · exact Like.map ((Like.sample (ideal c y _ _ t)).mono fun a b u => by rw [u.1]; exact ⟨rfl, rfl, rfl, u.2⟩)
    · exact .pure ⟨rfl, rfl, rfl, t⟩
theorem Machine.tied_game {m m' : Machine S} {I : m.σ → m'.σ → Prop} (start : Tied I m.start m'.start)
    (net : ∀ x z z', I z z' → Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (m.net x z) (m'.net x z'))
    (own : ∀ i x z z', I z z' → Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (m.own i x z) (m'.own i x z')) :
    (m.game τ C Qa Qs B).Same (m'.game τ C Qa Qs B) :=
  Prog.Same.right _ fun x => Like.same ((Like.sample start).bind fun _ _ h => .of_same (Machine.tied τ C Qa Qs B net own x h))

end Glaze.Game.Joined.OnEngine
