import Refine.Yedoma.Statement.Give
import Refine.Yedoma.Proof.Basics
/-! # give returns on a run on the last plan -/
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Rust yedoma Refine.Yedoma.Sign
open _root_.seed_engine.program (Wire Public Ring)
open Common (q)

theorem planes_length (m n : ℕ) (f : ℕ → ℕ → Bool) : (planes m n f).length = m * upTo n 64 := by
  simp [planes, packed, List.length_flatMap]
theorem values_fit {m n : ℕ} [NeZero m] (v : Common.Vec n (ZMod m)) : Residues m (n * 256) (values v) :=
  ⟨by simp [values], by simp only [values, List.mem_ofFn]; rintro _ ⟨k, rfl⟩; exact ZMod.val_lt _⟩
theorem Residues.get {m n : ℕ} {l : List ℕ} (h : Residues m n l) (hm : 0 < m) (i : ℕ) : l[i]! < m := by
  by_cases hi : i < l.length
  · rw [getElem!_pos l i hi]; exact h.2 _ (List.getElem_mem hi)
  · rw [getElem!_neg l i hi]; exact hm
theorem Residues.piece {m n : ℕ} {l : List ℕ} (h : Residues m n l) {a b : ℕ} (hab : a + b ≤ n) : Residues m b ((l.drop a).take b) :=
  ⟨by simp [h.1]; omega, fun x hx => h.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩
theorem held_lt {x : Facts} {p : Profile} {part r j : ℕ} (h : j ∈ x.heldIn p part r) : j < (partShape part).slots :=
  List.mem_range.1 (List.mem_filter.1 h).1
theorem held_length (x : Facts) (p : Profile) (part r : ℕ) : (x.heldIn p part r).length ≤ (partShape part).slots := by
  simpa [Facts.heldIn, partShape] using List.length_filter_le _ (List.range (shape (partKind part)).slots)
theorem shape_small (part : ℕ) : (partShape part).slots ≤ 26 ∧ 2 ^ (partShape part).inner ≤ 64 ∧ (partShape part).rows ≤ 24 ∧
    (partShape part).places ≤ 1536 := by
  match part with
  | 0 | 1 | _ + 2 => simp [partShape, partKind, shape, Shape.rows]
theorem near_fits {h : Held} {p : Profile} (hf : h.Fits p) {part : ℕ} (hp : part < 3) : (h.near part).Fits p (partKind part) := by
  obtain ⟨a, b, c, d, e⟩ := hf
  match part, hp with
  | 0, _ => exact a.2.2.2
  | 1, _ => have := c.2.2.2.2.2.2.2.2; rw [b] at this; exact this
  | 2, _ => have := e.2.2.2.2.2.2.2.2; rw [d] at this; exact this
theorem top_le {p : Profile} (h : p.Valid) (r : ℕ) : (p.top r).2 ≤ 1536 := by
  have : 1 ≤ p.slots := by rcases h.packs with h | h <;> omega
  have e : upTo 1536 p.slots ≤ 1536 := by
    unfold upTo; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  simp only [Profile.top]; split <;> omega

variable [X : Engine]
/-- The points of a wanted vector have its ring and lanes. -/
def Shaped (m : ℕ) (ring : Ring) (c : ℕ) : List U64 ⊕ List ℕ → Prop
  | .inl l => ring = .Bit ∧ l.length = m * upTo c 64
  | .inr l => (ring = .Residue ∨ ring = .Short) ∧ Residues (modulus ring) c l

theorem points_fit {k m} {s : Script} {held gate} (h : Supplied k m s held gate) {w : Want} (hw : w.Fair s) :
    w.count s ≤ 6144 ∧ Shaped m w.ring (w.count s) (points k m s held gate w) := by
  have fits : ∀ a < s.tries.length, held[a]!.Fits s.p := fun a ha => by
    have : a < held.length := h.items.1 ▸ ha
    rw [getElem!_pos held a this]; exact h.items.2.1 _ (List.getElem_mem this)
  cases w with
  | top a r first n =>
    have := top_le h.asks.1.1 r
    exact ⟨by obtain ⟨_, _, _⟩ := hw; simp only [Want.count]; omega, rfl, planes_length ..⟩
  | mark a part side =>
    obtain ⟨ha, hp, hs, hv⟩ := hw
    have := (shape_small part).1
    refine ⟨by simp only [Want.count]; split <;> omega, rfl, ?_⟩
    match side, hs with
    | 0, _ | 1, _ | 2, _ => simp only [markSide, planes_length, Want.count, hv.1]; simp
  | shifts a part r =>
    obtain ⟨ha, hp, _⟩ := hw
    refine ⟨(shape_small part).2.2.2.trans (by omega), .inr rfl, ?_⟩
    match part, hp with
    | 0, _ | 1, _ | 2, _ => exact values_fit _
  | inner a part r =>
    obtain ⟨ha, hp, _⟩ := hw
    have n := near_fits (fits a ha) hp
    have := shape_small part
    have := held_length s.tries[a]!.facts s.p part r
    refine ⟨by simp only [Want.count]; nlinarith, .inr rfl, ?_, ?_⟩
    · simp only [Want.count, List.length_flatMap]
      rw [List.map_congr_left (g := fun _ => 2 ^ (partShape part).inner)]
      · simp
      · intro j hj
        have := held_lt hj
        refine (Residues.piece n.2.2.1 ?_).1
        show _ ≤ (partShape part).slots * 2 ^ (partShape part).inner
        rw [← Nat.mul_succ, mul_comm]; exact Nat.mul_le_mul_right _ this
    · intro x hx
      obtain ⟨j, _, hx⟩ := List.mem_flatMap.1 hx
      exact n.2.2.1.2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  | outer a part r =>
    obtain ⟨ha, hp, _⟩ := hw
    have n := near_fits (fits a ha) hp
    have := shape_small part
    have := held_length s.tries[a]!.facts s.p part r
    refine ⟨by simp only [Want.count]; nlinarith, .inr rfl, by simp [Want.count, List.length_flatMap], ?_⟩
    intro x hx
    obtain ⟨i, _, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact Residues.get n.2.1 (by decide) _
  | masks a part r =>
    obtain ⟨ha, hp, _⟩ := hw
    have n := near_fits (fits a ha) hp
    have := shape_small part
    have := held_length s.tries[a]!.facts s.p part r
    refine ⟨by simp only [Want.count]; omega, .inr rfl, by simp [Want.count], ?_⟩
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact Residues.get n.2.2.2.1 (by decide) _
  | low a r first n =>
    obtain ⟨_, _, _, _, _, hn, _⟩ := hw
    exact ⟨by simp only [Want.count]; omega, .inl rfl, Residues.piece (values_fit (m := q) _) hn⟩
  | release a r first n =>
    obtain ⟨_, _, _, _, hn, _⟩ := hw
    exact ⟨by simp only [Want.count]; omega, .inl rfl, Residues.piece (values_fit (m := q) _) hn⟩
  | band first n =>
    obtain ⟨hb, sure, doubt, e, hn, _, _⟩ := hw
    have d : s.doubts = doubt := by simp [Script.doubts, e]
    refine ⟨by simp only [Want.count]; omega, .inl rfl, by simp [Want.count, d]; omega, ?_⟩
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact Residues.get (h.items.2.2 hb) (by decide) _

/-- Steps that each keep what a run shows keep it in turn. -/
theorem plays_forM {γ : Type} {E : Sight} {x : Seen} (f : γ → Play.Plays Unit) (l : List γ)
    (h : ∀ c ∈ l, E.Plays x (f c) fun _ r => E.Runs r x) : E.Plays x (l.forM f) fun _ r => E.Runs r x := by
  induction l with
  | nil => exact fun r hr => ⟨(), r, rfl, hr⟩
  | cons c l ih =>
    intro r hr
    obtain ⟨_, r', e, hr'⟩ := h c (by simp) r hr
    obtain ⟨_, r'', e', hr''⟩ := ih (fun c hc => h c (by simp [hc])) r' hr'
    exact ⟨(), r'', (run_bind (x := f c) (f := fun _ => l.forM f)).2 ⟨_, _, e, e'⟩, hr''⟩

omit X in
theorem giveReturns : GiveReturns := by
  intro _ E S k m s held gate x ⟨n, _, sound, node, _⟩ h fits stage done
  refine plays_forM _ _ fun w hw => ?_
  obtain ⟨fair, there⟩ := sound.wants.2 w hw
  obtain ⟨small, shaped⟩ := points_fit h fair
  have deg : SeedEngine.degreeOf x.net.terms = m := by
    rw [h.share.2.2, SeedEngine.degreeOf, Profile.degree, fits.2.1, fits.2.2.2]
  have m8 : m ≤ 8 := by rw [← deg, SeedEngine.degreeOf, SeedEngine.degree]; split_ifs <;> omega
  have g := S.gives x w.1 _ (node ▸ there) (by show w.2.count s < 2 ^ 24; omega)
  have now : x.Until s.done := ⟨stage, done.le⟩
  cases e : points k m s held gate w.2 with
  | inl l =>
    rw [e] at shaped
    have : upTo (w.2.count s) 64 ≤ 96 := by unfold upTo; omega
    refine g.1 l shaped.1 rfl now (by rw [shaped.2, deg]; rfl) ?_
    rw [shaped.2]
    exact lt_of_le_of_lt (Nat.mul_le_mul m8 this) (by decide)
  | inr l =>
    rw [e] at shaped
    exact g.2.1 l shaped.1 rfl now shaped.2.1 shaped.2.2

end Refine.Yedoma.Proof.Give
