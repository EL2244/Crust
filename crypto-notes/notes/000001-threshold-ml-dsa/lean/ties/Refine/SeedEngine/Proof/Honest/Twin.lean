import Refine.SeedEngine.Statement.HonestSealed
import Refine.SeedEngine.Proof.Honest.Sending
/-! # States that differ in guards, print, kept bytes and sum take the same steps -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- Guards and a print. -/
abbrev Dress := Option program.sealed.Seals × Option Bytes
namespace Party
def dressed (x : Party) (σ : Dress) (a b : Bytes) : Party :=
  { x with plan := { x.plan with seals := σ.1 }, print := σ.2, kept := a, sum := b }
/-- The draws after the test of Join. -/
def begun (aes : Cipher) (k : keys.Keys) (x : Party) : Halts (Move Unit) :=
  let m := drawn aes x.plan k .Mask x.rid (drawn aes x.plan k .Source x.rid x.mem)
  if x.plan.link.isSome then do
    need (StartNeeds x.plan x.me m)
    pure (.ok (), { x with mem := linkStart x.plan x.me m, link := some (.start x.plan) })
  else pure (.ok (), { x with mem := m })
/-- The state after the message of a round. -/
def gone (x : Party) : Party :=
  { x with stage := .Sent, mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else x.mem.points w }

variable (x : Party) (σ : Dress) (a b : Bytes) (aes : Cipher) (k : keys.Keys)
theorem dressed_begun : (x.dressed σ a b).begun aes k = (fun o => (o.1, o.2.dressed σ a b)) <$> x.begun aes k := by
  unfold begun
  simp only [apply_ite (Functor.map (f := Halts) _), map_bind]
  rfl
theorem dressed_round : (x.dressed σ a b).round k = (fun o => (o.1, o.2.dressed σ a b)) <$> x.round k := by
  unfold round
  simp only [apply_ite (Functor.map (f := Halts) _), map_bind]
  rfl
theorem dressed_taken (r) : (x.dressed σ a b).taken r = (fun o => (o.1, o.2.dressed σ a b)) <$> x.taken r := by
  unfold taken
  simp only [apply_ite (Functor.map (f := Halts) _), map_bind]
  rfl
theorem dressed_linkStep : (x.dressed σ a b).linkStep = (fun o => (o.1, o.2.dressed σ a b)) <$> x.linkStep := by
  obtain ⟨P, me, _, _, _, _, _, mem, link, _, _, _, _, _, _, _⟩ := x
  cases link with
  | none => rfl
  | some y =>
    simp only [linkStep, dressed, apply_ite (Functor.map (f := Halts) _), map_bind]
    refine ite_congr rfl (fun _ => bind_congr fun _ => ?_) fun _ => rfl
    show pure (match linkSums P me y mem with | .ok m => _ | .error e => _) = _
    cases linkSums P me y mem <;> rfl
theorem dressed_weighRows : (x.dressed σ a b).weighRows = (·.dressed σ a b) <$> x.weighRows := by
  unfold weighRows
  show (match x.coins with | none => _ | some c => _) = _
  cases x.coins with
  | none => rfl
  | some c => simp only [map_bind]; rfl
theorem dressed_prepare : (x.dressed σ a b).prepare = (fun o => (o.1, o.2.dressed σ a b)) <$> x.prepare := by
  have f : (x.dressed σ a b).form = x.form.dressed σ a b := rfl
  unfold prepare
  simp only [apply_ite (Functor.map (f := Halts) _), map_bind, f, dressed_linkStep, bind_map_left, pure_bind, dressed_weighRows]
  rfl
theorem dressed_verdict : (x.dressed σ a b).verdict aes k = (fun o => (o.1, o.2.dressed σ o.2.kept b)) <$> x.verdict aes k := by
  unfold verdict
  by_cases c : x.Prepares
  · simp only [if_pos c, if_pos (show (x.dressed σ a b).Prepares from c), map_bind]
    rfl
  · simp only [if_neg c, if_neg (show ¬ (x.dressed σ a b).Prepares from c), map_bind]
    rfl

variable {x aes k}
theorem finish_dressed {σ b reply g} (h : ((x.dressed σ x.kept b).finish reply).1 = .ok g ∧ ((x.dressed σ x.kept b).finish reply).2.stage = .Passed) :
    (x.finish reply).1 = .ok g ∧ (x.finish reply).2.stage = .Passed := by
  unfold finish at h ⊢
  generalize e : (if x.stage ≠ .Verdict then _ else _ : Except Abort Bytes) = o
  generalize e' : (if (x.dressed σ x.kept b).stage ≠ .Verdict then _ else _ : Except Abort Bytes) = o' at h
  obtain rfl : o = o' := e.symm.trans e'
  cases o <;> exact h
theorem settle_ok (h : x.settle.1 = .ok ()) : x.stage = .Ready ∧ x.settle.2 = x.form := by
  unfold settle at h ⊢
  split
  · exact ⟨‹_›, rfl⟩
  · rename_i d; rw [if_neg d] at h; cases h
theorem ready_ok {m : Halts (Move Unit)} {y} : (fun a => ends (a.1, { a.2 with stage := .Ready })) <$> m = .ok (.ok (), y) ↔
    ∃ w, m = .ok (.ok (), w) ∧ y = { w with stage := .Ready } := by
  refine ⟨fun h => ?_, fun ⟨w, e, e'⟩ => by rw [e, e']; rfl⟩
  obtain ⟨⟨e, w⟩, e1, e2⟩ := halts_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ends_ok e2)
  exact ⟨w, e1, rfl⟩
theorem join_ok (on : x.On k) (hs : x.stage = .Joined) (hl : x.kept.length = 32) {y} : x.take aes k x.kept = .ok (.ok (), y) ↔
    ∃ w, x.begun aes (bareKeys k) = .ok (.ok (), w) ∧ y = { w with stage := .Ready } := by
  rw [take, if_pos ⟨on, hs⟩, joined, if_neg (not_not.2 hl), if_neg (not_not.2 rfl), ready_ok]
  rfl
theorem take_ok (on : x.On k) (hs : x.stage = .Sent) {all reply} (hu : x.untagged (repliedTo x.plan (x.done + 1) x.me) all = .ok reply) {y} :
    x.take aes k all = .ok (.ok (), y) ↔ ∃ w, x.taken reply = .ok (.ok (), w) ∧ y = { w with stage := .Ready } := by
  rw [take, if_neg (by rw [hs]; simp), if_pos ⟨on, hs⟩, takenTagged, hu, ready_ok]
theorem send_ok (on : x.On k) (hs : x.stage = .Prepared) (hd : x.done ≠ rounds x.plan) {m y} : x.send aes k = .ok (.ok m, y) ↔
    ∃ b z, x.round (bareKeys k) = .ok (.ok b, z) ∧ m = (z.seal k b).1 ∧ y = (z.seal k b).2.gone := by
  have same {b z} (e : x.round k = .ok (.ok b, z)) : (z.seal k b).2.plan = x.plan ∧ (z.seal k b).2.done = x.done := by
    obtain ⟨_, _, _, e1⟩ := round_keeps e
    obtain ⟨_, e2⟩ := z.seal_state k b
    rw [e2, show z = _ from e1]
    exact ⟨rfl, rfl⟩
  refine ⟨fun h => ?_, fun ⟨b, z, e, e1, e2⟩ => ?_⟩
  · obtain ⟨-, w, e1, e2⟩ := Party.sent hs h
    rw [if_neg hd] at e1 e2
    obtain ⟨b, z, e3, e4⟩ := sealedRound_ok e1
    have s := same e3
    rw [e4] at s
    refine ⟨b, z, e3, by rw [e4], ?_⟩
    rw [e2, e4, ← s.1, ← s.2]
    rfl
  · replace e : x.round k = .ok (.ok b, z) := e
    simp only [send, message, on, hs, hd, not_true, if_false, if_true, pure_bind, sealedRound, e, e1, e2]
    rw [← (same e).1, ← (same e).2]
    rfl
theorem last_ok (on : x.On k) (hs : x.stage = .Prepared) (hd : x.done = rounds x.plan) {m y} (e : x.verdict aes k = .ok (.ok m, y)) :
    x.send aes k = .ok (.ok m, { y with stage := .Verdict
                                        mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else y.mem.points w }) := by
  simp only [send, message, on, hs, if_pos hd, not_true, if_false, if_true, pure_bind, e]
  rfl
end Party

/-- x wears σ, y wears τ, and they differ in nothing else but kept bytes and sum. -/
def Twin (σ τ : Dress) (x y : Party) : Prop := (∃ a b, y = x.dressed τ a b) ∧ ∃ a b, x = y.dressed σ a b
namespace Twin
variable {σ τ : Dress} {x y : Party} (h : Twin σ τ x y)
include h
theorem symm : Twin τ σ y x := ⟨h.2, h.1⟩
theorem step {α : Type} {F : Party → Halts (Move α)} (hF : ∀ x σ a b, F (x.dressed σ a b) = (fun o => (o.1, o.2.dressed σ a b)) <$> F x)
    {r x'} (e : F x = .ok (r, x')) : ∃ y', F y = .ok (r, y') ∧ Twin σ τ x' y' := by
  obtain ⟨⟨a, b, rfl⟩, a', b', ex⟩ := h
  refine ⟨x'.dressed τ a b, by rw [hF, e]; rfl, ⟨a, b, rfl⟩, a', b', ?_⟩
  have := hF (x.dressed τ a b) σ a' b'
  rw [← ex, hF, e] at this
  exact (Prod.mk.inj (Except.ok.inj this)).2
theorem map (f : Party → Party) (hf : ∀ x σ a b, f (x.dressed σ a b) = (f x).dressed σ a b) : Twin σ τ (f x) (f y) := by
  obtain ⟨⟨a, b, e⟩, a', b', e'⟩ := h
  exact ⟨⟨a, b, by rw [e, hf]⟩, a', b', by rw [e', hf]⟩
theorem sum (s : Bytes) : Twin σ τ { x with sum := s } y := by
  obtain ⟨⟨a, b, e⟩, a', b', e'⟩ := h
  exact ⟨⟨a, b, e⟩, a', s, congrArg (fun z : Party => { z with sum := s }) e'⟩
theorem gift {x'} (e : Gift x x') : ∃ y', Gift y y' ∧ Twin σ τ x' y' := by
  have g (f : Party → Party) (hf) := h.map f hf
  obtain ⟨⟨a, b, rfl⟩, -⟩ := h
  cases e with
  | give w ring c d v h1 h2 h3 h4 => exact ⟨_, .give w ring c d v h1 h2 h3 h4, g (·.give w v) fun _ _ _ _ => rfl⟩
  | «show» p c d v h1 h2 h3 => exact ⟨_, .show p c d v h1 h2 h3, g (·.show p v) fun _ _ _ _ => rfl⟩
  | picks p l h1 => exact ⟨_, .picks p l h1, g (·.show p _) fun _ _ _ _ => rfl⟩
  | enter w ring c d v h1 h2 h3 => exact ⟨_, .enter w ring c d v h1 h2 h3, g (·.enter w v) fun _ _ _ _ => rfl⟩
  | hand p ring c d v h1 h2 h3 => exact ⟨_, .hand p ring c d v h1 h2 h3, g (·.hand p v) fun _ _ _ _ => rfl⟩
  | factors i l h1 => exact ⟨_, .factors i l h1, g (·.giveFactors i _) fun _ _ _ _ => rfl⟩
theorem settle (e : x.settle.1 = .ok ()) : y.settle.1 = .ok () ∧ Twin σ τ x.settle.2 y.settle.2 := by
  obtain ⟨s, e⟩ := Party.settle_ok e
  have t := h.map Party.form fun _ _ _ _ => rfl
  obtain ⟨⟨a, b, rfl⟩, -⟩ := h
  have : (x.dressed τ a b).settle = (.ok (), (x.dressed τ a b).form) := by rw [Party.settle, if_pos (by exact s)]; rfl
  rw [this, e]
  exact ⟨rfl, t⟩
theorem same : y.plan = { x.plan with seals := τ.1 } ∧ y.print = τ.2 ∧ y.me = x.me ∧ y.setup = x.setup ∧ y.done = x.done ∧ y.g = x.g ∧
    y.stage = x.stage ∧ y.mem = x.mem ∧ y.lists = x.lists ∧ y.claims = x.claims ∧ y.link = x.link := by
  obtain ⟨⟨a, b, rfl⟩, -⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Twin
theorem Twin.of (x : Party) (τ : Dress) (a b : Bytes) : Twin (x.plan.seals, x.print) τ x (x.dressed τ a b) := ⟨⟨a, b, rfl⟩, x.kept, x.sum, rfl⟩

end Refine.SeedEngine.Batch
