import Ml87.Glaze.Moulin.Proof.Engine.InnerTag
import Ml87.Glaze.Moulin.Proof.Engine.RunInvGrow
-- A copy of `Moulin.Proof.Engine.RunInv`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β : Type} {ρ : Rules G} {s : Crs G} {μ : Mode F}
variable (ρ) in
structure World.Sane (w : World G) : Prop where
  length : w.runs.length ≤ ρ.nb
  seat : ∀ a ∈ w.runs, a.dg.1.Ok ∧ a.party ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C
  cap : w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) ≤ G.R
  nonce : ∀ (c : ℕ) (a : Run G), w.runs[c]? = some a → ∀ r ∈ a.dg.2.getLast?,
    r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length
  kept : ∀ a ∈ w.runs, a.kept.isSome → a.wait = none
  passed : ∀ c ∈ w.passed, ∃ a ∈ w.runs[c]?, a.Leads ∧ a.kept.isSome
  tags : ∀ τ ∈ w.tags, ∃ a ∈ w.runs, a.party = τ.party ∧ a.dg.1 = τ.dg.1 ∧ τ.dg.2 <:+ a.dg.2
theorem sane_empty : (World.empty (G := G)).Sane ρ := by
  constructor <;> simp [World.empty]
theorem countP_set_same {l : List α} {p : α → Bool} {c : ℕ} {a b : α} (ha : l[c]? = some a) (h : p b = p a) :
    (l.set c b).countP p = l.countP p := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  have : (l.set c b).map p = l.map p := by
    rw [List.map_set, h, ← List.map_set, List.set_getElem_self]
  have e := congrArg (List.countP id) this
  rwa [List.countP_map, List.countP_map] at e
theorem World.Sane.set {w : World G} (h : w.Sane ρ) {c : ℕ} {a b : Run G} {τ : List (Tag G)} (ha : w.runs[c]? = some a)
    (hs : b.party = a.party) (ht : b.dg.1 = a.dg.1) (hd : a.dg.2 <:+ b.dg.2)
    (hn : ∀ r ∈ b.dg.2.getLast?, r.nonces b.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
    (hk : b.kept.isSome → b.wait = none) (hk' : a.kept.isSome → b.kept.isSome) (hτ : ∀ t ∈ τ, t.party = b.party ∧ t.dg = b.dg) :
    World.Sane ρ { w with runs := w.runs.set c b, tags := τ ++ w.tags } := by
  have hc := (List.getElem?_eq_some_iff.1 ha).1
  have hb : b ∈ w.runs.set c b := List.mem_of_getElem? (List.getElem?_set_self hc)
  have hl : b.Leads ↔ a.Leads := by simp only [Run.Leads, hs, ht]
  refine ⟨by simpa using h.length, fun a' h' => ?_, ?_, fun c' a' h' => ?_, fun a' h' => ?_, fun c' h' => ?_, fun t h' => ?_⟩
  · obtain h' | rfl := List.mem_or_eq_of_mem_set h'
    · exact h.seat _ h'
    · rw [hs, ht]; exact h.seat _ (List.mem_of_getElem? ha)
  · exact (countP_set_same ha (by simp only [hl, ht])).trans_le h.cap
  · simp only [List.length_set]
    by_cases e : c = c'
    · subst e; obtain rfl := Option.some.inj ((List.getElem?_set_self hc).symm.trans h'); exact hn
    · exact h.nonce c' a' ((List.getElem?_set_ne e).symm.trans h')
  · obtain h' | rfl := List.mem_or_eq_of_mem_set h'
    · exact h.kept _ h'
    · exact hk
  · obtain ⟨a', ha', h1, h2⟩ := h.passed c' h'
    by_cases e : c = c'
    · subst e; obtain rfl := Option.some.inj (ha.symm.trans ha')
      exact ⟨b, List.getElem?_set_self hc, hl.2 h1, hk' h2⟩
    · exact ⟨a', (List.getElem?_set_ne e).trans ha', h1, h2⟩
  · obtain h' | h' := List.mem_append.1 h'
    · exact ⟨b, hb, (hτ t h').1.symm, by rw [(hτ t h').2], by rw [(hτ t h').2]⟩
    · obtain ⟨a', ha', h1, h2, h3⟩ := h.tags t h'
      obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 ha'
      by_cases e : c = c'
      · subst e; obtain rfl := Option.some.inj (ha.symm.trans hc')
        exact ⟨b, hb, hs.trans h1, ht.trans h2, h3.trans hd⟩
      · exact ⟨a', List.mem_of_getElem? ((List.getElem?_set_ne e).trans hc'), h1, h2, h3⟩
theorem World.Sane.push {w : World G} {j t} (h : w.Sane ρ) (hs : w.Starts ρ j t) (x) : (w.push (.fresh j t x)).Sane ρ := by
  have old {c : ℕ} {a : Run G} (ha : w.runs[c]? = some a) : (w.runs ++ [Run.fresh j t x])[c]? = some a := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha]
  refine ⟨by simpa [World.push] using hs.2.2.1, fun a h' => ?_, ?_, fun c a h' r hr => ?_, fun a h' => ?_, fun c h' => ?_,
    fun τ h' => ?_⟩
  · obtain h' | h' := List.mem_append.1 h'
    · exact h.seat _ h'
    · rw [List.mem_singleton.1 h']; exact ⟨hs.1, hs.2.1⟩
  · simp only [World.push, List.countP_append, List.countP_singleton]
    split_ifs with e
    · have e' := of_decide_eq_true e; exact hs.2.2.2 e'
    · exact h.cap
  · by_cases e : c < w.runs.length
    · obtain ⟨h1, h2⟩ := h.nonce c a ((List.getElem?_append_left e).symm.trans h') r hr
      exact ⟨h1, fun j i e => (h2 j i e).trans_le (by simp [World.push])⟩
    · have := List.mem_of_getElem? ((List.getElem?_append_right (not_lt.1 e)).symm.trans h')
      rw [List.mem_singleton.1 this] at hr; simp [Run.fresh] at hr
  · obtain h' | h' := List.mem_append.1 h'
    · exact h.kept _ h'
    · rw [List.mem_singleton.1 h']; exact fun _ => rfl
  · obtain ⟨a, ha, h1⟩ := h.passed c h'; exact ⟨a, old ha, h1⟩
  · obtain ⟨a, ha, h1⟩ := h.tags τ h'; exact ⟨a, List.mem_append_left _ ha, h1⟩
theorem World.Sane.drop {w : World G} (h : w.Sane ρ) {c : ℕ} {a : Run G} (ha : w.runs[c]? = some a) : (w.drop c a).Sane ρ :=
  h.set (τ := []) (b := { a with wait := none }) ha rfl rfl (List.suffix_refl _) (h.nonce c a ha) (fun _ => rfl) id (by simp)
theorem World.Sane.fourth {w w' : World G} {d g} (h : w.Sane ρ) (h' : w.Fourth d g w') : w'.Sane ρ := by
  obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := h'
  · exact h
  · exact ⟨h.length, h.seat, h.cap, h.nonce, h.kept, h.passed, h.tags⟩
theorem World.Sane.started {w : World G} {j t} (h : w.Sane ρ) (hs : w.Starts ρ j t) (x y) :
    ((w.push (.fresh j t x)).after μ w.runs.length (.fresh j t x) y).2.Sane ρ := by
  obtain ⟨b, τ, e, h1, h2, -, -, -, -, h3, h4⟩ := after_spec μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
  rw [e]
  exact (h.push hs x).set (a := .fresh j t x) (by simp [World.push]) h1 (by rw [h2]) (by rw [h2])
    (by rw [h2]; simp [Run.fresh]) (h3 rfl) (by simp [Run.fresh]) (by rw [h1, h2]; exact h4)
theorem World.Sane.replied {w : World G} {c : ℕ} {a : Run G} {e k} {r : Common G} (h : w.Sane ρ) (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k))
    (hr : a.dg.2 = [] → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) (off y) :
    (w.after μ c (w.heard μ a e r off) y).2.Sane ρ := by
  obtain ⟨b, τ, e', h1, h2, -, -, -, -, h3, h4⟩ := after_spec μ w c (w.heard μ a e r off) y
  have hk : a.kept = none := by
    by_contra hk
    simpa [hw] using h.kept a (List.mem_of_getElem? ha) (Option.isSome_iff_ne_none.2 hk)
  rw [e']
  refine h.set ha h1 (by rw [h2]; rfl) (by rw [h2]; exact List.suffix_cons _ _) (fun r' hr' => ?_) (h3 hk) (by simp [hk])
    (by rw [h1, h2]; exact h4)
  rw [h1]; rw [h2] at hr'
  by_cases hd : a.dg.2 = []
  · obtain rfl : r = r' := by simpa [World.heard, hd] using hr'
    exact hr hd
  · exact h.nonce c a ha r' (by simpa [World.heard, List.getLast?_cons_of_ne_nil hd] using hr')
theorem World.Sane.moves {x : Move F} {w w' : World G} (h : w.Sane ρ) (hm : Moves ρ s μ x w w') : w'.Sane ρ := by
  cases hm with
  | stay => exact h
  | start hs => exact h.started hs _ _
  | @reply _ c a e k r held off g v y ha hw hA h4 =>
    have hv : v.Sane ρ := by
      split_ifs at h4
      · exact h.fourth h4
      · rw [h4.2]; exact h
    have e := (fourth_if h4).1
    exact hv.replied (e ▸ ha) hw (e ▸ hA.1) _ _
  | refuse ha | audit ha => exact h.drop ha
  | four _ _ _ h4 => exact h.fourth h4
  | pass ha h1 h2 =>
    refine ⟨h.length, h.seat, h.cap, h.nonce, h.kept, fun c hc => ?_, h.tags⟩
    obtain rfl | hc := List.mem_cons.1 hc
    · exact ⟨_, ha, h1, h2⟩
    · exact h.passed c hc
theorem World.Sane.unique {w : World G} (h : w.Sane ρ) {c c' : ℕ} {a a' : Run G} {r} (ha : w.runs[c]? = some a) (ha' : w.runs[c']? = some a')
    (hs : a.party = a'.party) (hr : a.dg.2.getLast? = some r) (hr' : a'.dg.2.getLast? = some r) : c = c' :=
  Sum.inl.inj ((h.nonce c a ha r hr).1.symm.trans (hs ▸ (h.nonce c' a' ha' r hr').1))
theorem World.Sane.unique_near {w : World G} (h : w.Sane ρ) {c c' : ℕ} {a a' : Run G} (ha : w.runs[c]? = some a)
    (ha' : w.runs[c']? = some a') (hs : a.party = a'.party) (hn : a.dg.2 ≠ []) (hr : a.dg.rid.near = a'.dg.rid.near) : c = c' := by
  have e := List.getLast?_eq_some_getLast hn
  obtain ⟨r', h1, h2, -⟩ := Digest.first_of_near hr (a.dg.rid_getLast?.trans e)
  rw [Digest.rid_getLast?] at h1
  exact Sum.inl.inj ((h.nonce c a ha _ e).1.symm.trans (hs ▸ h2 ▸ (h.nonce c' a' ha' r' h1).1))
theorem World.Sane.eq_of_near {w : World G} (h : w.Sane ρ) {a a' : Run G} (ha : a ∈ w.runs) (ha' : a' ∈ w.runs)
    (hs : a.party = a'.party) (hn : a.dg.2 ≠ []) (hr : a.dg.rid.near = a'.dg.rid.near) : a = a' := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha; obtain ⟨c', hc'⟩ := List.getElem?_of_mem ha'
  obtain rfl := h.unique_near hc hc' hs hn hr
  exact Option.some.inj (hc.symm.trans hc')
theorem World.Sane.run_of_tag {w : World G} (h : w.Sane ρ) {τ : Tag G} (hτ : τ ∈ w.tags) (hn : τ.dg.2 ≠ []) :
    ∃ a ∈ w.runs, a.party = τ.party ∧ a.dg.1 = τ.dg.1 ∧ τ.dg.2 <:+ a.dg.2 ∧ a.dg.2 ≠ [] ∧ a.dg.rid = τ.dg.rid := by
  obtain ⟨a, ha, h1, h2, l, h3⟩ := h.tags τ hτ
  refine ⟨a, ha, h1, h2, ⟨l, h3⟩, fun e => hn (List.append_eq_nil_iff.1 (h3.trans e)).2, ?_⟩
  rw [Digest.rid, Digest.rid, h2, ← h3, List.getLast?_append_of_ne_nil _ hn]
theorem World.Sane.tags_near {w : World G} (h : w.Sane ρ) {τ τ' : Tag G} (hτ : τ ∈ w.tags) (hτ' : τ' ∈ w.tags)
    (hs : τ.party = τ'.party) (hn : τ.dg.2 ≠ []) (hr : τ.dg.rid.near = τ'.dg.rid.near) :
    ∃ a ∈ w.runs, a.party = τ.party ∧ a.dg.1 = τ.dg.1 ∧ a.dg.1 = τ'.dg.1 ∧ τ.dg.2 <:+ a.dg.2 ∧ τ'.dg.2 <:+ a.dg.2 ∧
      τ.dg.rid = τ'.dg.rid := by
  have hn' : τ'.dg.2 ≠ [] := fun e => by
    have := Digest.length_of_near hr
    simp only [Digest.rid, e, List.getLast?_eq_some_getLast hn] at this; cases this
  obtain ⟨a, ha, h1, h2, h3, h4, h5⟩ := h.run_of_tag hτ hn
  obtain ⟨a', ha', h1', h2', h3', -, h5'⟩ := h.run_of_tag hτ' hn'
  obtain rfl := h.eq_of_near ha ha' (h1.trans (hs.trans h1'.symm)) h4 (by rw [h5, h5', hr])
  exact ⟨a, ha, h1, h2, h2', h3, h3', h5.symm.trans h5'⟩
theorem World.Sane.tag_dg {w : World G} (h : w.Sane ρ) {τ τ' : Tag G} (hτ : τ ∈ w.tags) (hτ' : τ' ∈ w.tags)
    (hs : τ.party = τ'.party) (hr : τ.dg.near = τ'.dg.near) : τ.dg = τ'.dg := by
  have hl := Digest.length_of_near hr
  by_cases hn : τ.dg.2 = []
  · exact Prod.ext (Digest.fst_of_near hr) (hn.trans (List.eq_nil_of_length_eq_zero (by rw [← hl, hn]; rfl)).symm)
  obtain ⟨a, -, -, -, -, h1, h2, -⟩ := h.tags_near hτ hτ' hs hn (Digest.rid_of_near hr)
  exact Prod.ext (Digest.fst_of_near hr) ((List.suffix_of_suffix_length_le h1 h2 hl.le).eq_of_length hl)
theorem World.Sane.nearTag_eq {w : World G} (h : w.Sane ρ) {e d j} (ht : (w.tag e d j).isSome) : w.nearTag e d j = w.tag e d j := by
  obtain ⟨τ, hτ, h1, -, h3⟩ := World.tag_isSome.1 ht
  refine List.find?_congr fun τ' hτ' => decide_eq_decide.2 (and_congr_right fun e1 => and_congr_right fun _ => ⟨fun e => ?_, Digest.near_of_held⟩)
  rw [h.tag_dg hτ' hτ (e1.trans h1.symm) (e.trans (Digest.near_of_held h3).symm), h3]
variable (ρ s μ) in
inductive Reach : World G → Prop
  | empty (h : ρ.Ok) : Reach .empty
  | step {x w w'} : Reach w → Moves ρ s μ x w w' → Reach w'
theorem Reach.ok {w : World G} (h : Reach ρ s μ w) : ρ.Ok := by
  induction h with
  | empty h => exact h
  | step _ _ ih => exact ih
theorem Reach.sane {w : World G} (h : Reach ρ s μ w) : w.Sane ρ := by
  induction h with
  | empty => exact sane_empty
  | step _ hm ih => exact ih.moves hm

variable {H : Bytes → Out} {U : Upper F} {φ φ' : Payoff U α}
theorem earns_mono {I : World G → Prop} (hI : ∀ x w w', I w → Moves ρ s μ x w w' → I w')
    (h : ∀ f w u, I w → φ f w u ≤ φ' f w u) (A : Att F α) {w} (hw : I w) (u) :
    earns H U ρ s μ φ A w u ≤ earns H U ρ s μ φ' A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_ret, earns_ret]; exact h f w u hw
  | coin n k ih => rw [earns_coin, earns_coin]; exact mean_mono _ fun i _ => ih i hw u
  | ask x K ih => rw [earns_ask, earns_ask]; exact mean_mono _ fun r hr => ih _ (hI x w _ hw (moves_of_law hr)) _
theorem earns_le {I : World G → Prop} (hI : ∀ x w w', I w → Moves ρ s μ x w w' → I w') {c : ℝ≥0∞}
    (h : ∀ f w u, I w → φ f w u ≤ c) (A : Att F α) {w} (hw : I w) (u) : earns H U ρ s μ φ A w u ≤ c :=
  (earns_mono (φ' := fun _ _ _ => c) hI h A hw u).trans (mean_const _ c).le
theorem earns_couple {μ' : Mode F} {Lost : World G → Prop} {T : World G → U.σ → World G → U.σ → Prop}
    (hL : ∀ x w w', Lost w → Moves ρ s μ x w w' → Lost w') (h0 : ∀ f w u, Lost w → φ f w u = 0)
    (hφ : ∀ f w u w' u', T w u w' u' → φ f w u ≤ φ' f w' u')
    (hT : ∀ x w u w' u', T w u w' u' → ∀ g g' : x.Reply → World G → U.σ → ℝ≥0∞,
      (∀ r v t v' t', T v t v' t' → g r v t ≤ g' r v' t') → (∀ r v t, Lost v → g r v t = 0) →
      mean (lawMove H U ρ s μ x w u) (fun r => g r.1.1 r.1.2 r.2) ≤
        mean (lawMove H U ρ s μ' x w' u') fun r => g' r.1.1 r.1.2 r.2)
    (A : Att F α) {w u w' u'} (h : T w u w' u') : earns H U ρ s μ φ A w u ≤ earns H U ρ s μ' φ' A w' u' := by
  induction A generalizing w u w' u' with
  | ret f => rw [earns_ret, earns_ret]; exact hφ f w u w' u' h
  | coin n k ih => rw [earns_coin, earns_coin]; exact mean_mono _ fun i _ => ih i h
  | ask x K ih =>
    rw [earns_ask, earns_ask]
    exact hT x w u w' u' h (fun r v t => earns H U ρ s μ φ (K r) v t) (fun r v t => earns H U ρ s μ' φ' (K r) v t)
      (fun r _ _ _ _ h => ih r h) fun r v t hv => le_zero_iff.1 (earns_le hL (fun f w u h => (h0 f w u h).le) _ hv t)
end Moulin.Engine
