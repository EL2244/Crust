import MoulinHelped.Adaptive.Proof.WrapFade
/-! # Looks and falls -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

theorem lazy_look (z : Stand G × τ) : K.lazy g C (.move .look) z = PMF.pure ((z.1.w.tags, z.1.w.runs.length), z) := by
  refine (PMF.pure_bind _ _).trans ?_
  exact (congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
theorem follows_look (S : Set K g C) : Follows K g C (.move .look) := fun z b y good => by
  refine pair_good S good (lazy_look z) rfl (m' := b) (y' := y) ?_ fun _ => good
  have e : b.z.w.runs.length = z.1.w.runs.length := by rw [good.mind]; exact List.length_map _
  have e' : b.z.w.tags = z.1.w.tags := by rw [good.mind]; rfl
  simp only [play, e, e']; rfl

theorem filter_map_same {α β : Type} (l : List α) (φ : α → α) (p : α → Bool) (f : α → β) (hp : ∀ a, p (φ a) = p a)
    (hf : ∀ a, p a → f (φ a) = f a) : ((l.map φ).filter p).map f = (l.filter p).map f := by
  rw [List.filter_map, List.map_map, show p ∘ φ = p from funext hp]
  exact List.map_congr_left fun a ha => hf a (List.mem_filter.1 ha).2
theorem veilO_side {a : OnlineRun G} : (veilO C a).party = a.party := by unfold veilO; split_ifs <;> rfl
variable {z : Stand G} {j : Party G}
theorem history_veil (hj : j ∈ C) : (veil C z).history j = z.history j := by
  unfold Stand.history
  congr 1
  · refine filter_map_same _ _ _ _ (fun _ => rfl) fun y _ => ?_
    simp only [veilT, merge, hj, true_or, or_true, if_true]
  · refine filter_map_same _ _ _ _ (fun a => by simp) fun a ha => ?_
    rw [veilP_in ((of_decide_eq_true ha).symm ▸ hj)]
  · refine filter_map_same _ _ _ _ (fun a => by simp only [veilO_side]) fun a ha => ?_
    rw [veilO, if_pos ((of_decide_eq_true ha).symm ▸ hj)]
  · refine filter_map_same _ _ _ _ (fun a => rfl) fun a ha => ?_
    simp only [if_pos (show a.1 ∈ C from (of_decide_eq_true ha).symm ▸ hj)]
  · refine filter_map_same _ _ _ _ (fun _ => rfl) fun y _ => ?_
    simp only [veilT, merge, hj, true_or, or_true, if_true]
  · show ((z.s.fast.marks.filter _).filter _).map _ = _
    rw [List.filter_filter]
    congr 2
    funext y
    by_cases e : y.1.1 = j <;> simp [e, hj]
theorem leave_veil (hj : j ∈ C) (a : PrepRun G) : (veil C z).leave j (veilP C a) = veilP C (z.leave j a) := by
  have e (i : Party G) (h : i = j ∨ a.party = j) : (ownAt z.fallen (veilW C z.w) (veilP C a)).streams i = (ownAt z.fallen z.w a).streams i :=
    streams_veil' (h.imp (fun q => by rw [q]; exact hj) fun q => by rw [q]; exact hj) veilP_party (by rw [veilP_transcript]) (by rw [veilP_own])
  have e' : ((veil C z).leave j (veilP C a)).own.1.named = (z.leave j a).own.1.named := funext fun i => by
    simp only [Stand.leave, veilP_transcript, veilP_party, veilP_own]
    exact if_ctx_congr Iff.rfl (fun h => congrArg some (e i h.2)) fun _ => rfl
  by_cases ha : a.party ∈ C
  · rw [veilP_in (a := z.leave j a) ha]; rw [veilP_in ha] at e' ⊢
    unfold Stand.leave at e' ⊢
    simp only at e'
    rw [e']
  · rw [veilP_out (a := z.leave j a) ha]; rw [veilP_out ha] at e' ⊢
    unfold Stand.leave at e' ⊢
    simp only at e'
    rw [e']
/-- A run after the commit point, as the fall of j leaves it. -/
def ended (j : Party G) (a : OnlineRun G) : OnlineRun G := if a.party = j then { a with wait := none, result := none } else a
theorem without_s : (z.without j).s = { z.s with
    runs := z.s.runs.map (ended j), fast.waits := z.s.fast.waits.filter fun y => ∀ a ∈ z.s.runs[y.1]?, a.party ≠ j } := rfl
theorem without_veil (hj : j ∈ C) : (veil C z).without j = veil C (z.without j) := by
  have e1 : ((veil C z).without j).w.runs = (veil C (z.without j)).w.runs := by
    show (z.w.runs.map (veilP C)).map ((veil C z).leave j) = (z.w.runs.map (z.leave j)).map (veilP C)
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun a _ => leave_veil hj a
  have e2 : ((veil C z).without j).s.runs = (veil C (z.without j)).s.runs := by
    show (z.s.runs.map (veilO C)).map (ended j) = (z.s.runs.map (ended j)).map (veilO C)
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp, ended, veilO_side]
    unfold veilO
    split_ifs <;> rfl
  have e3 : ((veil C z).without j).w = (veil C (z.without j)).w := congrArg (fun l => { (veil C z).w with runs := l }) e1
  have e5 : ((veil C z).without j).s.fast.waits = (veil C (z.without j)).s.fast.waits := by
    refine List.filter_congr fun y _ => decide_eq_decide.2 ?_
    show (∀ a ∈ (z.s.runs.map (veilO C))[y.1]?, a.party ≠ j) ↔ _
    rw [List.getElem?_map]
    rcases z.s.runs[y.1]? with _ | a <;> simp [veilO_side]
  have e4 : ((veil C z).without j).s = (veil C (z.without j)).s :=
    congrArg₂ (fun l u => { (veil C z).s with runs := l, fast.waits := u }) e2 e5
  exact congrArg₂ (fun w s => { veil C (z.without j) with w := w, s := s }) e3 e4
theorem fades_without (hj : j ∈ C) : Fades C z.fallen (z.without j).fallen z.w (z.without j).w := by
  refine ⟨⟨rfl, rfl, rfl, List.length_map _⟩, fun n a b ha hb => ?_⟩
  rw [without_runs, List.getElem?_map, ha] at hb
  obtain rfl := Option.some.inj hb
  refine ⟨?_, (renames_leave (z := z) (j := j)).wait a⟩
  have e := freeze_leave (D := C) (z := z) (a := a) hj
  show Run.mk _ _ _ _ _ _ = Run.mk _ _ _ _ _ _
  congr 1
theorem lookup_filter {β : Type} {c : ℕ} {q : ℕ × β → Bool} : ∀ l : List (ℕ × β), (∀ y ∈ l, y.1 = c → q y) → (l.filter q).lookup c = l.lookup c
  | [], _ => rfl
  | (n, k) :: l, h => by
    have ih := lookup_filter l fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases e : c = n
    · subst e
      rw [List.filter_cons_of_pos (h _ List.mem_cons_self rfl), List.lookup_cons_self, List.lookup_cons_self]
    · have : (c == n) = false := beq_false_of_ne e
      by_cases hq : q (n, k)
      · simp only [List.filter_cons_of_pos hq, List.lookup_cons, this, ih]
      · simp only [List.filter_cons_of_neg hq, List.lookup_cons, this, ih]
theorem Sides.without {u : FastState G} (side : Sides K C z.s z.links u) (hj : j ∈ C) : Sides K C (z.without j).s z.links u := by
  have p (a : OnlineRun G) : (ended j a).party = a.party := by unfold ended; split_ifs <;> rfl
  have get (c : ℕ) : (z.without j).s.runs[c]? = (z.s.runs[c]?).map (ended j) := List.getElem?_map
  refine ⟨side.marks, fun c b hb hC => ?_, fun y hy => lt_of_lt_of_eq (side.bound y hy) ?_, fun y hy => ?_, side.linked, side.pads⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((get c).symm.trans hb)
    rw [p] at hC
    have e : num C (z.without j).s c = num C z.s c := by
      simp only [num, without_s, ← List.map_take, List.countP_map, Function.comp_def, p]
    rw [e, side.waits c a ha hC]
    refine (lookup_filter _ fun y _ e => (decide_eq_true_iff).2 ?_).symm
    intro b hb q
    refine hC ?_
    rw [e, Option.mem_def, ha] at hb
    cases hb
    exact q ▸ hj
  · simp only [without_s, List.countP_map, Function.comp_def, p]
  · obtain ⟨hy, keep⟩ := List.mem_filter.1 hy
    obtain ⟨a, ha, e⟩ := side.idle y hy
    exact ⟨a, by rw [get, ha]; exact congrArg some (if_neg (of_decide_eq_true keep a ha)), e⟩
theorem Far.without {opened} {h : Held G} (far : Far K C z.s z.links opened h) (hj : j ∈ C) : Far K C (z.without j).s z.links opened h := by
  have p (a : OnlineRun G) : (ended j a).party = a.party := by unfold ended; split_ifs <;> rfl
  refine ⟨far.runs.trans ?_, far.tags, far.stored, far.sessions, far.spent, ?_, far.fast.without hj⟩
  · have := filter_map_same z.s.runs (ended j) (·.party ∉ C) id (fun a => by simp only [p]) fun a ha =>
      if_neg fun e : a.party = j => of_decide_eq_true ha (by rw [e]; exact hj)
    rw [List.map_id, List.map_id] at this
    exact this.symm
  · show List.Forall₂ Ghost ((z.s.runs.map (ended j)).filter _) _
    rw [List.filter_map, List.forall₂_map_left_iff, show (fun a : OnlineRun G => decide (a.party ∈ C)) ∘ ended j = fun a => decide (a.party ∈ C) from
      funext fun a => by simp only [Function.comp, p]]
    refine far.ghosts.imp fun a γ t => ?_
    unfold ended
    split_ifs
    · exact ⟨fun _ => rfl, fun q => by simp at q⟩
    · exact t
theorem Homes.without {L} (h : Homes L z.s) : Homes L (z.without j).s := fun b hb => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  have := h a ha
  split_ifs <;> exact this
theorem follows_fall (S : Set K g C) (j) : Follows K g C (.fall j) := fun z b y good => by
  have h1 : K.lazy g C (.fall j) z = PMF.pure (if z.1.May j then (some (z.1.history j), z.1.without j, z.2) else (none, z)) :=
    PMF.pure_bind _ _
  have may : b.z.May j ↔ z.1.May j := by rw [good.mind]; rfl
  by_cases hm : z.1.May j
  · rw [if_pos hm] at h1
    by_cases hj : j ∈ C
    · refine pair_good S good h1 rfl (m' := { b with z := b.z.without j }) (y' := y) ?_ fun sane => ?_
      · simp only [play, if_pos (may.2 hm), if_pos hj]
        rw [good.mind, history_veil hj]; rfl
      · exact ⟨by rw [good.mind]; exact without_veil hj, good.same, ⟨sane, by rw [Stand.fallen_without]; exact insert_subset hj good.sane.2⟩,
          good.near.fade (fades_without hj), good.buffer.fade (fades_without hj), good.far.without hj, good.homes.without, good.lost⟩
    · refine pair_dead h1 rfl (y' := y) ?_ (.inl fun s => hj (s (by rw [Stand.fallen_without]; exact mem_insert_self _ _)))
      simp only [play, if_pos (may.2 hm), if_neg hj]; rfl
  · rw [if_neg hm] at h1
    refine pair_good S good h1 rfl (m' := b) (y' := y) ?_ fun _ => good
    simp only [play, if_neg (mt may.1 hm)]; rfl
theorem good_init (t : τ) (h : K.Inv t) : Good K C (.init, t) ⟨.init, []⟩ (.empty, .init, t) :=
  ⟨rfl, ⟨rfl, h⟩, ⟨Stand.sane_init, empty_subset _⟩,
    ⟨rfl, rfl, rfl, fun _ ⟨_, e, _⟩ => (nomatch e), fun _ _ => rfl, fun _ _ e => (nomatch e)⟩,
    ⟨⟨rfl, List.nodup_nil, fun _ e => (nomatch e)⟩, fun _ _ e => (nomatch e), fun _ e => (nomatch e)⟩,
    ⟨rfl, rfl, rfl, fun _ e => e, ⟨rfl, Nat.zero_le _⟩, .nil, rfl, fun _ _ e => (nomatch e), fun _ e => (nomatch e), fun _ e => (nomatch e),
      fun _ ⟨_, e, _⟩ => (nomatch e), fun _ _ => (if_neg fun ⟨_, e, _⟩ => (nomatch e)).symm⟩, fun _ e => (nomatch e), rfl⟩
end MoulinHelped.Adaptive.Wrap
