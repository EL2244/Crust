import Ml87.Glaze.Moulin.Proof.Engine.RedrawObey
import Ml87.Glaze.Moulin.Proof.Engine.RedrawGateView
import Ml87.Glaze.Joined.Proof.Engine.Stands
-- A copy of `Glaze.Joined.Proof.Engine.Orderly` at the constants of ML-DSA-87.
/-! # What holds of all runs of the engine's game -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Moulin (Fp)
open Moulin.Engine (Setup Mode World Crs Halt Next PartyProg Var Moves fourth_if)
open Moulin.Engine.Redraw (runAfter tagsAfter after_eq runAfter_same Obeys)
variable {G : Setup} {L : Type} {ρ : Moulin.Engine.Rules G} {s : Crs G} {μ : Mode (bare G)} {w w' : World G} {σ : Var → Fp}

def Act.move : Act G → Moulin.Engine.Move (bare G)
  | start j t => .start j t | reply c x held => .reply c x held 0 | coin e d => .coin e d | pass c => .pass c () | look => .look
theorem moves_replied {c x held} {y} (h : y ∈ (replied μ c x held w).support) : Moves ρ s μ (.reply c x held 0) w y.2 ∧
    (y.1.isSome → ∃ a b, w.runs[c]? = some a ∧ y.2.runs[c]? = some b ∧ b.dg = (a.dg.1, x :: a.dg.2) ∧ (b.wait ≠ none ∨ b.kept ≠ none)) := by
  unfold replied at h
  rcases ha : w.runs[c]? with _ | a
  · simp only [ha, Option.bind_eq_bind, Option.bind_none, Option.elim_none] at h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨.stay .., nofun⟩
  rcases hw : a.wait with _ | ⟨e, k⟩
  · simp only [ha, hw, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.elim_none] at h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨.stay .., nofun⟩
  simp only [ha, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some] at h
  split at h
  swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨.refuse ha (by rw [hw]; rfl), nofun⟩
  next ok =>
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  generalize hy : (if e = some .four then fourth w a.dg else (0, w)) = y at hz ⊢
  have four : if e = some .four then w.Fourth a.dg y.1 y.2 else y.1 = 0 ∧ y.2 = w := by
    subst hy; split; exacts [fourth_spec .., ⟨rfl, rfl⟩]
  refine ⟨.reply ha hw ok four (next_upTo hz), fun q => ⟨a, _, rfl, by
    rw [after_eq, List.getElem?_set_self ((fourth_if four).1 ▸ (List.getElem?_eq_some_iff.1 ha).1)], (runAfter_same ..).2.1, ?_⟩⟩
  rcases z with (_ | κ) | ⟨m, f⟩
  · cases q
  · simp only [World.after, runAfter] at q ⊢
    split at q
    · cases q
    · next n => rw [if_neg n]; exact .inr nofun
  · exact .inl nofun
theorem moves_acted {pass x} {l : L} {y} (h : y ∈ (acted ρ s μ pass x w l).support) : Moves ρ s μ x.move w y.2.1 := by
  cases x with
  | start j t =>
    simp only [acted] at h
    split at h
    · next ok =>
      obtain ⟨x, hx, h1⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨_, h2, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      exact .start ok hx (next_upTo hz)
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .stay ..
  | reply c x held => obtain ⟨_, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact (moves_replied h').1
  | coin e d =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    split_ifs with h1 h2
    · subst h2; exact .four h1.1 h1.2.1 (h1.2.2 rfl) (fourth_spec ..)
    · exact .stay ..
    · exact .stay ..
  | pass c =>
    simp only [acted] at h
    rcases ha : w.runs[c]? with _ | a <;> simp only [ha, Option.elim_none, Option.elim_some] at h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .stay ..
    split at h
    · next g =>
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      dsimp only; split
      exacts [.pass ha g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2, .stay ..]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .stay ..
  | look => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .stay ..

/-- No message of the code carries the last echo. -/
def Mute (p : PartyProg G (Option (Ended G))) : Prop := ∃ hs, Obeys (fun _ m => m.echo ≠ some .final) (fun _ _ => True) hs p
theorem Mute.next {p : PartyProg G (Option (Ended G))} (h : Mute p) {m k} (hz : Next p (.inr (m, k))) : m.echo ≠ some .final ∧ ∀ r, Mute (k r) :=
  let ⟨_, h⟩ := h; ⟨(h.next hz).1, fun r => ⟨_, (h.next hz).2 r⟩⟩
variable (ρ s) in
structure Orderly (w : World G) : Prop where
  sane : w.Sane ρ
  batch : ∀ a ∈ w.runs, a.dg.1.to = none
  stage : ∀ a ∈ w.runs, Young ρ s a ∨ ∃ σ, Stands ρ s σ a
  mute : ∀ a ∈ w.runs, ∀ e k, a.wait = some (e, k) → ∀ r, Mute (k r).run
  final : ∀ τ ∈ w.tags, τ.echo = .final → ∃ b ∈ w.runs, b.party = τ.party ∧ b.dg = τ.dg ∧ b.kept.isSome
theorem orderly_empty : Orderly ρ s ⟨[], [], [], []⟩ := ⟨Moulin.Engine.sane_empty, nofun, nofun, nofun, nofun⟩
theorem took_heard (hw : w.Sane ρ) {a : Lane G} (ha : a ∈ w.runs) {e k} (h : a.wait = some (e, k)) (v : World G) (x off) : Took a (v.heard μ a e x off) x :=
  ⟨rfl, rfl, rfl, by_contra fun q => by simpa [h] using hw.kept a ha (Option.isSome_iff_ne_none.2 q)⟩
/-- A run keeps its shares. -/
theorem Stands.moves {x} (hw : w.Sane ρ) (hm : Moves ρ s μ x w w') {c : ℕ} {a b : Lane G} (ha : w.runs[c]? = some a) (hb : w'.runs[c]? = some b) (h : Stands ρ s σ a) :
    Stands ρ s σ b := by
  by_cases t : x.Touches c
  swap; · exact Option.some.inj ((hm.other t ha).symm.trans hb) ▸ h
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  cases hm with
  | stay => exact Option.some.inj (ha.symm.trans hb) ▸ h
  | start | four | pass => exact t.elim
  | reply h1 h2 _ h4 h5 =>
    obtain rfl := t; obtain rfl := Option.some.inj (ha.symm.trans h1)
    rw [after_eq, List.getElem?_set_self ((fourth_if h4).1 ▸ lt)] at hb
    cases hb
    exact h.reply h2 (took_heard hw (List.mem_of_getElem? ha) h2 ..) rfl h5
  | refuse h1 | audit h1 =>
    obtain rfl := t; obtain rfl := Option.some.inj (ha.symm.trans h1)
    rw [World.drop, List.getElem?_set_self lt] at hb
    cases hb; exact h.drop
theorem Orderly.set (h : Orderly ρ s w) {v : World G} (hv : v.Sane ρ) {c : ℕ} {a b : Lane G} {τ} (ha : w.runs[c]? = some a) (hr : v.runs = w.runs.set c b) (ht : v.tags = τ ++ w.tags)
    (hk : a.kept = none) (e : b.dg.1 = a.dg.1) (stage : Young ρ s b ∨ ∃ σ, Stands ρ s σ b) (mute : ∀ e k, b.wait = some (e, k) → ∀ r, Mute (k r).run)
    (final : ∀ t ∈ τ, t.echo = .final → b.party = t.party ∧ b.dg = t.dg ∧ b.kept.isSome) : Orderly ρ s v := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have mem {a'} (q : a' ∈ v.runs) : a' ∈ w.runs ∨ a' = b := List.mem_or_eq_of_mem_set (hr ▸ q)
  refine ⟨hv, fun a' q => ?_, fun a' q => ?_, fun a' q => ?_, fun t q f => ?_⟩
  · obtain q | rfl := mem q; exacts [h.batch _ q, e ▸ h.batch _ (List.mem_of_getElem? ha)]
  · obtain q | rfl := mem q; exacts [h.stage _ q, stage]
  · obtain q | rfl := mem q; exacts [h.mute _ q, mute]
  · obtain q | q := List.mem_append.1 (ht ▸ q)
    · exact ⟨b, hr ▸ List.mem_of_getElem? (List.getElem?_set_self lt), final t q f⟩
    · obtain ⟨b', hb, u⟩ := h.final t q f
      obtain ⟨c', hc⟩ := List.mem_iff_getElem?.1 hb
      have ne : c ≠ c' := by rintro rfl; cases ha.symm.trans hc; rw [hk] at u; cases u.2.2
      exact ⟨b', hr ▸ List.mem_of_getElem? ((List.getElem?_set_ne ne).trans hc), u⟩
theorem after_final {a : Lane G} {z : Halt G (Option (Ended G))} {p} (hz : Next p z) (hp : Mute p) : (∀ e k, (runAfter μ a z).wait = some (e, k) → ∀ r, Mute (k r).run) ∧
    ∀ t ∈ tagsAfter μ a z, t.echo = .final → (runAfter μ a z).party = t.party ∧ (runAfter μ a z).dg = t.dg ∧ (runAfter μ a z).kept.isSome := by
  refine ⟨fun e k q r => ?_, fun t q f => ?_⟩
  · obtain ⟨m, f, rfl, -, rfl⟩ := (runAfter_cases μ a z).1 e k q; exact (hp.next hz).2 r
  rcases z with (_ | κ) | ⟨m, k⟩
  · cases q
  · simp only [tagsAfter, runAfter] at q ⊢
    split at q
    · cases q
    · next n => rw [if_neg n, List.mem_singleton.1 q]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 q
    obtain rfl : e = _ := f
    exact absurd (Option.mem_filter_iff.1 (Option.mem_toList.1 he)).1 (hp.next hz).1
theorem Orderly.moves {x} (hρ : ρ.Ok) (hμ : ∀ c, μ.code c = fun D => D.party) (h : Orderly ρ s w) (hm : Moves ρ s μ x w w') (hx : ∀ j t, x = .start j t → t.to = none) :
    Orderly ρ s w' := by
  have sane := h.sane.moves hm
  have dropped {c : ℕ} {a} (ha : w.runs[c]? = some a) (hk : a.kept = none) (sane : (w.drop c a).Sane ρ) : Orderly ρ s (w.drop c a) :=
    h.set (τ := []) sane ha rfl rfl hk rfl ((h.stage a (List.mem_of_getElem? ha)).imp Young.drop fun ⟨σ, q⟩ => ⟨σ, q.drop⟩) nofun nofun
  cases hm with
  | stay => exact h
  | @start _ j t x z hs _ hz =>
    have ht := hx j t rfl
    have hj : j ∈ t.old := by simpa [Moulin.Engine.Task.new, ht] using (Finset.mem_sdiff.1 hs.2.1).1
    have e : μ.steps ρ s w.runs.length j t x = (Moulin.Engine.scene ρ s t).party j x := by unfold Mode.steps; rw [hμ, if_pos hj, ite_self]
    rw [e] at hz
    have mute : Mute ((Moulin.Engine.scene ρ s t).party j x).run :=
      ⟨_, ((Moulin.Engine.Redraw.obeys_member (hρ t hs.1) hj x).sends fun _ _ q => q.2.2.2.1).mono fun _ _ _ _ => trivial⟩
    have o : Orderly ρ s (w.push (.fresh j t x)) := by
      have mem {a} (q : a ∈ (w.push (.fresh j t x)).runs) : a ∈ w.runs ∨ a = .fresh j t x := (List.mem_append.1 q).imp_right List.mem_singleton.1
      refine ⟨h.sane.push hs x, fun a q => ?_, fun a q => ?_, fun a q => ?_, fun τ q f => ?_⟩
      · obtain q | rfl := mem q; exacts [h.batch _ q, ht]
      · obtain q | rfl := mem q; exacts [h.stage _ q, .inl ⟨Nat.zero_le _, rfl, nofun⟩]
      · obtain q | rfl := mem q; exacts [h.mute _ q, nofun]
      · obtain ⟨b, hb, u⟩ := h.final τ q f; exact ⟨b, List.mem_append_left _ hb, u⟩
    exact o.set sane (a := .fresh j t x) (by simp [World.push]) (congrArg _ (after_eq ..)) (congrArg _ (after_eq ..)) rfl (congrArg _ (runAfter_same ..).2.1)
      (.inl (young_start (hρ t hs.1) ht hz)) (after_final hz mute).1 (after_final hz mute).2
  | @reply _ c a e k r held off g v z ha hw _ h4 hz =>
    have mem := List.mem_of_getElem? ha
    have tk := took_heard (μ := μ) h.sane mem hw v r off
    have mute := h.mute a mem e k hw (v.got μ a e r held off g)
    refine h.set (b := runAfter μ (v.heard μ a e r off) z) (τ := tagsAfter μ (v.heard μ a e r off) z) sane ha (by rw [after_eq, (fourth_if h4).1]) (by rw [after_eq, (fourth_if h4).2.1]) tk.kept (by rw [(runAfter_same ..).2.1]; rfl) ?_
      (after_final hz mute).1 (after_final hz mute).2
    rcases h.stage a mem with y | ⟨σ, y⟩
    · exact y.reply hw tk rfl (by rw [if_neg (y.wait e k hw).1] at h4; exact h4.1) hz
    · exact .inr ⟨σ, y.reply hw tk rfl hz⟩
  | refuse ha hw => exact dropped ha (by_contra fun q => by simpa [h.sane.kept _ (List.mem_of_getElem? ha) (Option.isSome_iff_ne_none.2 q)] using hw) sane
  | audit ha hk => exact dropped ha hk sane
  | four _ _ _ h4 => obtain ⟨e1, e2, -⟩ := h4.frame; exact ⟨sane, e1 ▸ h.batch, e1 ▸ h.stage, e1 ▸ h.mute, e1 ▸ e2 ▸ h.final⟩
  | pass => exact ⟨sane, h.batch, h.stage, h.mute, h.final⟩
/-- At the gate each honest member has ended a run on the digest. -/
theorem Orderly.gate (h : Orderly ρ s w) {c a} (g : Gate w c a) {j} (hj : j ∈ a.dg.1.old \ G.C) :
    ∃ b ∈ w.runs, b.party = j ∧ b.dg = a.dg ∧ b.kept.isSome ∧ w.run a.dg j = some b := by
  have old := (Finset.mem_sdiff.1 hj).1
  obtain ⟨τ, hτ, rfl, he, hd⟩ := (World.tag_isSome_old old).1 (g.2.2.2.2 j (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ old, (Finset.mem_sdiff.1 hj).2⟩))
  obtain ⟨b, hb, e1, e2, k⟩ := h.final τ hτ he
  refine ⟨b, hb, e1, e2.trans hd, k, ?_⟩
  rw [← hd, ← e2, ← e1]
  refine Moulin.Engine.Redraw.run_self h.sane hb fun q => ?_
  rcases h.stage b hb with y | ⟨σ, y⟩
  · rw [y.kept] at k; cases k
  · have := y.long; rw [q] at this; cases this

end Glaze.Game.Joined.OnEngine
