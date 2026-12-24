import Ml87.Glaze.Groups.Proof.Wire.PlaysRules
-- A copy of `Ml87.Glaze.Joined.Proof.Wire.PlaysWorld` for keys on small groups.
/-! # The runs on real messages after a start and after a step -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Next Moves)
open Moulin.Engine.Redraw (runAfter tagsAfter after_eq runAfter_same)
open MoulinUnaided.EngineWire (Suite Parties)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {h : Parties (setup Γ C)} {D D' : Channel Γ C} {c : ℕ} {a b : Lane (setup Γ C)}

def onRuns (l : List (Lane (setup Γ C))) : World (setup Γ C) := ⟨l, [], [], []⟩
theorem erased {w : World (setup Γ C)} (o : Orderly (rules r) s w) : Orderly (rules r) s (onRuns w.runs) :=
  ⟨⟨o.sane.length, o.sane.seat, o.sane.cap, o.sane.nonce, o.sane.kept, nofun, nofun⟩, o.batch, o.stage, o.mute, nofun⟩
theorem Sound.idle {w : World (setup Γ C)} (o : Sound r s D w) {e k} (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) : a.kept = none :=
  by_contra fun q => by simpa [hw] using o.orderly.sane.kept a (List.mem_of_getElem? ha) (Option.isSome_iff_ne_none.2 q)
theorem shift_step (o : Sound r s D (sheet h)) (ha : h.runs[c]? = some a) {e k x g z} (hw : a.wait = some (e, k)) (tk : Took a b x) (first : b.first = a.first) (rest : b.rest = a.rest)
    (hg : g.body = x.body) (g0 : e ≠ some .four → g.g = 0) (hz : Next (k g).run z) (hn : a.dg.2 = [] → x.nonces a.party = .inl c ∧ ∀ j i, x.nonces j = .inl i → i < h.runs.length) :
    Shift r s (some c) (sheet h) (onRuns (h.runs.set c (runAfter (plainly r s) b z))) := by
  obtain ⟨e₁, e₂, e₃, e₄, -, e₆⟩ := runAfter_same (μ := plainly r s) b z
  have mem := List.mem_of_getElem? ha
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have hk := o.idle ha hw
  have sane : (onRuns (h.runs.set c (runAfter (plainly r s) b z))).Sane (rules r) := by
    refine o.orderly.sane.set (τ := []) ha (e₁.trans tk.party) (by rw [e₂, tk.dg]) (by rw [e₂, tk.dg]; exact List.suffix_cons ..) (fun y hy => ?_) (fun q => ?_) (by simp [hk]) nofun
    · rw [e₁, tk.party]; rw [e₂, tk.dg] at hy
      by_cases hd : a.dg.2 = []
      · obtain rfl : x = y := by simpa [hd] using hy
        exact hn hd
      · exact o.orderly.sane.nonce c a ha y (by simpa [List.getLast?_cons_of_ne_nil hd] using hy)
    · rcases z with (_ | κ) | ⟨m, f⟩
      · rfl
      · simp only [runAfter]; split <;> rfl
      · exact absurd q (by simp [runAfter, tk.kept])
  refine ⟨o.orderly.set (τ := []) sane ha rfl rfl hk (by rw [e₂, tk.dg]) ?_ (after_final hz (o.orderly.mute a mem e k hw g)).1 nofun, fun a' q => ?_, fun c' a' q => ?_, fun c' b' q n => ?_⟩
  · rcases o.orderly.stage a mem with y | ⟨σ, y⟩
    · exact y.reply hw tk hg (g0 (y.wait e k hw).1) hz
    · exact .inr ⟨σ, y.reply hw tk hg hz⟩
  · obtain q | rfl := List.mem_or_eq_of_mem_set q
    exacts [o.timed _ q, (o.timed a mem).reply hw tk hz]
  · by_cases n : c = c'
    · subst n; cases ha.symm.trans q
      refine ⟨_, List.getElem?_set_self lt, ⟨e₁.trans tk.party, by rw [e₂, tk.dg], e₃.trans tk.draws, (e₆ (by rw [tk.dg]; exact List.cons_ne_nil _ _)).trans first,
        by rw [e₂, tk.dg]; exact List.suffix_cons .., fun _ => e₄.trans rest, fun u => by rw [hw] at u; cases u⟩, fun σ y => y.reply hw tk hg hz, fun u => absurd rfl u, ?_⟩
      rw [e₂, tk.dg]; exact past_cons.le
    · exact ⟨a', (List.getElem?_set_ne n).trans q, .refl _, fun _ y => y, fun _ => rfl, by omega⟩
  · have := (List.getElem?_eq_some_iff.1 q).1
    simp only [onRuns, List.length_set] at this
    exact absurd (List.getElem?_eq_none_iff.1 n) (not_le.2 this)
theorem shift_start (o : Sound r s D (sheet h)) {j t W x z} (ht : t.to = none) (hs : (sheet h).Starts (rules r) j t) (hz : Next ((plainly r s).steps (rules r) { s with W := W } h.runs.length j t x).run z)
    (hx : x ∈ (Moulin.Engine.lawD false (Moulin.Engine.drawn j)).support) : let b := runAfter (plainly r s) (.fresh j t x) z
    Shift r s none (sheet h) (onRuns (h.runs ++ [b])) ∧ b.wait ≠ none ∧ b.party = j ∧ b.dg = (t, []) ∧ b.kept = none := by
  intro b
  have hj : j ∈ t.old := by simpa [Moulin.Engine.Task.new, ht] using (Finset.mem_sdiff.1 hs.2.1).1
  have e : (plainly r s).steps (rules r) { s with W := W } h.runs.length j t x = (Moulin.Engine.scene (rules r) { s with W := W } t).party j x := by
    unfold Moulin.Engine.Mode.steps; rw [if_pos hj]; exact ite_self _
  have hm : Moves (rules r) { s with W := W } (plainly r s) (.start j t) (sheet h) _ := .start hs (by rwa [show (plainly r s).exact _ = false from rfl, Bool.and_false]) hz
  have o₁ : Orderly (rules r) { s with W := W } (sheet h) := Orderly.congr (s := s) (by rfl) o.orderly
  have o₂ := o₁.moves (ρ := rules r) (fits Γ C) plain_real hm fun _ _ q => by cases q; exact ht
  have o' := erased (Orderly.congr (s := { s with W := W }) (s' := s) (by rfl) o₂)
  rw [after_eq, show (((sheet h).push (.fresh j t x)).runs.set (sheet h).runs.length b) = h.runs ++ [b] by simp [World.push, sheet]] at o'
  obtain ⟨tm, alive⟩ := timed_start (μ := plainly r s) ht (e ▸ hz)
  obtain ⟨e₁, e₂, -⟩ := runAfter_same (μ := plainly r s) (.fresh j t x) z
  refine ⟨⟨o', fun a q => ?_, fun c a q => ⟨a, ?_, .refl _, fun _ y => y, fun _ => rfl, by omega⟩, fun c a q n => ?_⟩, alive, e₁, e₂, ?_⟩
  · obtain q | q := List.mem_append.1 q
    exacts [o.timed _ q, List.mem_singleton.1 q ▸ tm]
  · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1).trans q
  · have := List.mem_of_getElem? ((List.getElem?_append_right (List.getElem?_eq_none_iff.1 n)).symm.trans q)
    rw [List.mem_singleton.1 this, e₂]; rfl
  · exact by_contra fun q => alive (o'.sane.kept b (List.mem_append_right _ (.head _)) (Option.isSome_iff_ne_none.2 q))
theorem Noted.push (n : Noted D (sheet h)) (e₁ : D'.nonces = D.nonces) (e₂ : D'.listed = D.listed) (hb : b.dg.2 = []) : Noted D' (onRuns (h.runs ++ [b])) := by
  have old {c : ℕ} {a} (q : (h.runs ++ [b])[c]? = some a) (ne : a.dg.2 ≠ []) : h.runs[c]? = some a := by
    by_cases l : c < h.runs.length
    · exact (List.getElem?_append_left l).symm.trans q
    · have := List.mem_of_getElem? ((List.getElem?_append_right (not_lt.1 l)).symm.trans q)
      exact absurd (List.mem_singleton.1 this ▸ hb) ne
  refine ⟨fun c ns q => ?_, fun c a q ne => e₁ ▸ n.begun c a (old q ne) ne, fun c a k q ne u => e₂ ▸ n.listed c a k (old q ne) ne u⟩
  obtain ⟨⟨a, ha, u⟩, v⟩ := n.nonces c ns (e₁ ▸ q)
  exact ⟨⟨a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha, u⟩, fun j k w => (v j k w).trans_le (by simp [onRuns, sheet])⟩
theorem Noted.stepped (n : Noted D (sheet h)) (ha : h.runs[c]? = some a) (e₁ : D'.nonces = D.nonces) (e₂ : ∀ c', c' ≠ c → D'.listed c' = D.listed c') (hb : b.party = a.party) (hc : D.nonces c ≠ none)
    (hl : ∀ k, b.wait = some (none, k) → D'.listed c = []) : Noted D' (onRuns (h.runs.set c b)) := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨fun c' ns q => ?_, fun c' a' q ne => ?_, fun c' a' k q ne u => ?_⟩
  · obtain ⟨⟨a', ha', u⟩, v⟩ := n.nonces c' ns (e₁ ▸ q)
    refine ⟨?_, fun j k w => (v j k w).trans_eq (List.length_set ..).symm⟩
    by_cases m : c = c'
    · subst m; cases ha.symm.trans ha'; exact ⟨b, List.getElem?_set_self lt, hb ▸ u⟩
    · exact ⟨a', (List.getElem?_set_ne m).trans ha', u⟩
  · by_cases m : c = c'
    · exact e₁ ▸ m ▸ hc
    · exact e₁ ▸ n.begun c' a' ((List.getElem?_set_ne m).symm.trans q) ne
  · by_cases m : c = c'
    · subst m; cases (List.getElem?_set_self lt).symm.trans q; exact hl k u
    · exact (e₂ c' (Ne.symm m)).trans (n.listed c' a' k ((List.getElem?_set_ne m).symm.trans q) ne u)
theorem few (ok : Γ.OnLines) (S : Finset (Party Γ.ρ)) : #S ≤ 256 := by
  have : Γ.ρ.N ≤ 128 := by have := ok.1; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  exact (card_le_univ S).trans (by rw [Fintype.card_fin]; omega)
/-- A run that waits at List, Toss or Link passes the tests of the channel code. -/
theorem Sound.fed (o : Sound r s D (sheet h)) (ha : h.runs[c]? = some a) (hw : a.wait ≠ none) (p : past a.dg ∈ Set.Icc 0 2) :
    a.dg.2 ≠ [] ∧ D.nonces c ≠ none ∧ D.listed c = [] ∧ (∃ σ, Stands (rules r) s σ a) ∧ ∃ k, a.wait = some (none, k) := by
  have long := (long_of_past p.1).1
  have ne : a.dg.2 ≠ [] := fun q => by rw [q] at long; cases long
  obtain y | ⟨σ, y⟩ := o.orderly.stage a (List.mem_of_getElem? ha)
  · have := y.short; omega
  obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  obtain rfl := (y.waits hw p.1 p.2).1
  exact ⟨ne, o.noted.begun c a ha ne, o.noted.listed c a k ha ne hw, ⟨σ, y⟩, k, hw⟩

end Glaze.Game.Joined.OnEngine.Wire
