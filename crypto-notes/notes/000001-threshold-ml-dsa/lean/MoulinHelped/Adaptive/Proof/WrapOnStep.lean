import MoulinHelped.Adaptive.Proof.WrapSides
/-! # One step after the commit point in both games -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {a a' b γ : OnlineRun G} {p : PostCommit G (Option ReadyBatch)} {s s' x : State G} {c : ℕ} {v : OutputShares} {ρ ρ' : Response G}
  {L : List (Task G)}

/-- The static state holds the parts of parties outside C. -/
structure Cut (C : Finset (Party G)) (s s' : State G) : Prop where
  runs : s'.runs = s.runs.filter (·.party ∉ C)
  tags : s'.tags = s.tags.filter (·.1 ∉ C)
  stored : s'.stored = s.stored.filter (·.1 ∉ C)
  sessions : s'.sessions ⊆ s.sessions
theorem Far.cut {links o} {h : Held G} (far : Far K C s links o h) : Cut C s h.s := ⟨far.runs, far.tags, far.stored, far.sessions⟩
theorem fin_form : ∃ w l r o, fin g a p ρ = { a with wait := w, log := l, result := r, own := (a.own.1, o) } := by
  unfold fin
  rcases p.head g with _ | _ | _ | _
  exacts [⟨_, _, _, _, rfl⟩, ⟨_, _, _, a.own.2, rfl⟩, ⟨_, _, _, a.own.2, rfl⟩, ⟨_, _, _, a.own.2, rfl⟩]
@[simp] theorem fin_party : (fin g a p ρ).party = a.party := by obtain ⟨_, _, _, _, e⟩ := fin_form (g := g) (a := a) (p := p) (ρ := ρ); rw [e]
@[simp] theorem lift_party : (lift g C a p v b).party = b.party := by obtain ⟨_, e⟩ := lift_form (g := g) (C := C) (a := a) (p := p) (v := v) (b := b); rw [e]
theorem tagsOf_party : ∀ y ∈ tagsOf g a p ρ, y.1 = a.party := by
  unfold tagsOf
  rcases p.head g with _ | _ | _ | _ <;> simp only <;> try (split_ifs)
  all_goals simp
/-- The move is 0 at the runs of C. -/
theorem lift_in (S : Set K g C) (homes : Homes L s) (ha : a ∈ s.runs) (hb : b ∈ s.runs) (hC : b.party ∈ C) : lift g C a p v b = b := by
  unfold lift
  rcases p.head g with _ | _ | _ | _ <;> try rfl
  simp only [bumpRun]
  obtain ⟨t, ht, e, -⟩ := homes a ha
  obtain ⟨t', ht', e', m⟩ := homes b hb
  split
  · rename_i T key k hk
    split_ifs with hno
    · rw [hno] at ht'
      obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
      rw [e', ← e, hk] at m
      have : zeroOn C key.committee b.party = 0 :=
        @Z_corrupt (Bad.of C) G (S.fit.ok S.bears) _ _ (mem_inter.2 ⟨m rfl, by rw [corrupt_of]; exact hC⟩)
      rw [this, zero_smul, add_zero]
    · rfl
  · rfl
theorem after_homes (homes : Homes L s) (h : s.runs[c]? = some a) : Homes L (afterO g C a p s c v).2 := by
  have one (b) (hb : b ∈ s.runs) : Home L (lift g C a p v b).own.1 (lift g C a p v b).transcript.task (lift g C a p v b).party := by
    obtain ⟨_, e⟩ := lift_form (g := g) (C := C) (a := a) (p := p) (v := v) (b := b); rw [e]; exact homes b hb
  intro b hb
  rcases List.mem_or_eq_of_mem_set hb with hb | rfl
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact one b' hb'
  · obtain ⟨_, _, _, _, e⟩ := fin_form (g := g) (a := lift g C a p v a) (p := p) (ρ := say g (lift g C a p v a) p)
    rw [e]; exact one a (List.mem_of_getElem? h)

theorem veilO_own (o) (hb : b.party ∉ C) : veilO C { b with own := (b.own.1, o) } = veilO C b := by simp only [veilO, if_neg hb]
@[simp] theorem veilO_who : (veilO C b).party = b.party := by unfold veilO; split_ifs <;> rfl
theorem veilO_form : ∃ o, veilO C b = { b with own := (b.own.1, o) } := by unfold veilO; split_ifs; exacts [⟨b.own.2, rfl⟩, ⟨_, rfl⟩]
theorem veilO_idem : veilO C (veilO C b) = veilO C b := by
  by_cases hb : b.party ∈ C <;> simp only [veilO, hb, if_true, if_false]
theorem veilS_idem : veilS C (veilS C s) = veilS C s := by
  simp only [veilS, List.map_map]
  congr 2
  · funext b; exact veilO_idem
  · funext y; by_cases hy : y.1 ∈ C <;> simp [hy]
  · simp only [List.filter_filter, Bool.and_self]
theorem veilO_eq (e : veilO C a' = veilO C a) : (∃ o, a' = { a with own := (a.own.1, o) }) ∧ (a.party ∈ C → a' = a) := by
  have hp : a'.party = a.party := by simpa using congrArg (·.party) e
  by_cases ha : a.party ∈ C
  · have : a' = a := by simpa only [veilO, hp, ha, if_true] using e
    exact ⟨⟨a.own.2, this⟩, fun _ => this⟩
  · refine ⟨⟨a'.own.2, ?_⟩, fun h => (ha h).elim⟩
    simp only [veilO, hp, ha, if_false] at e
    obtain ⟨j, d, ⟨n, o⟩, l, w, r⟩ := a
    obtain ⟨j', d', ⟨n', o'⟩, l', w', r'⟩ := a'
    simp_all
theorem veilO_fin (e : veilO C a' = veilO C a) : veilO C (fin g a' p ρ) = veilO C (fin g a p ρ) := by
  obtain ⟨⟨o, rfl⟩, hin⟩ := veilO_eq e
  by_cases ha : a.party ∈ C
  · rw [hin ha]
  · unfold fin veilO
    rcases p.head g with _ | _ | _ | _ <;> simp only [OnlineRun.ready, ha, if_false]
/-- The blank state after the step follows from the blank state before it and the reply. -/
theorem after_veil (keep : ∀ b ∈ s.runs, b.party ∈ C → lift g C a p v b = b) (h : s.runs[c]? = some a) (e : veilS C x = veilS C s)
    (h' : x.runs[c]? = some a') : veilS C (given g x c a' p (afterO g C a p s c v).1) = veilS C (afterO g C a p s c v).2 ∧
      (a.party ∈ C → (x.ends g c a' p).1 = (afterO g C a p s c v).1) := by
  have er : x.runs.map (veilO C) = s.runs.map (veilO C) := congrArg (·.runs) e
  have ea : veilO C a' = veilO C a := by simpa only [List.getElem?_map, h, h', Option.map_some, Option.some.injEq] using congrArg (·[c]?) er
  have one (b) (hb : b ∈ s.runs) : veilO C (lift g C a p v b) = veilO C b := by
    by_cases hC : b.party ∈ C
    · rw [keep b hb hC]
    · obtain ⟨_, e⟩ := lift_form (g := g) (C := C) (a := a) (p := p) (v := v) (b := b); rw [e, veilO_own _ hC]
  obtain ⟨⟨o, ho⟩, hin⟩ := veilO_eq ea
  have ha := List.mem_of_getElem? h
  refine ⟨?_, fun hC => by rw [ends_say, hin hC, afterO, keep a ha hC]⟩
  have own := called_own (g := g) (a := a) (p := p) o
  rw [← ho] at own
  have et : x.tags = s.tags := congrArg (·.tags) e
  have ep : x.reports = s.reports := congrArg (·.reports) e
  have es : x.sessions = s.sessions := congrArg (·.sessions) e
  have en : x.attemptsSpent = s.attemptsSpent := congrArg (·.attemptsSpent) e
  have eo : x.stored.map (fun y => (y.1, y.2.1, if y.1 ∈ C then y.2.2 else 0)) = s.stored.map fun y => (y.1, y.2.1, if y.1 ∈ C then y.2.2 else 0) :=
    congrArg (·.stored) e
  have ed : (veilS C x).fast = (veilS C s).fast := congrArg (·.fast) e
  simp only [veilS] at ed
  rw [given_eq h', called_form x]
  simp only [afterO]
  rw [called_form s]
  simp only [veilS, List.map_set, List.map_append, er, eo, et, ep, es, en, ed, own.1, own.2.1, veilO_fin (ea.trans (one a ha).symm), List.map_map]
  congr 2
  · exact (List.map_congr_left one).symm
  · rw [ho]; rfl
  · by_cases hC : a.party ∈ C
    · rw [hin hC]
    · have f (b : OnlineRun G) (hb : b.party = a.party) : (none'.called g b p).stored.map (fun y => (y.1, y.2.1, if y.1 ∈ C then y.2.2 else 0)) =
          ((none'.called g b p).stored.map fun y => (y.1, y.2.1)).map fun y => (y.1, y.2, (0 : Vals)) := by
        rw [List.map_map]
        exact List.map_congr_left fun y hy => by simp [called_party y hy, hb, hC]
      rw [f a' (by rw [ho]), f a rfl, own.2.2]

theorem filter_lift (q : Party G → Bool) (l : List (OnlineRun G)) :
    (l.map (lift g C a p v)).filter (fun b => q b.party) = (l.filter fun b => q b.party).map (lift g C a p v) := by
  rw [List.filter_map]; simp only [Function.comp_def, lift_party]
theorem countP_lift (q : Party G → Bool) (l : List (OnlineRun G)) :
    ((l.map (lift g C a p v)).take c).countP (fun b => q b.party) = (l.take c).countP fun b => q b.party := by
  rw [← List.map_take, List.countP_map]; simp only [Function.comp_def, lift_party]
theorem filter_keep (keep : ∀ b ∈ s.runs, b.party ∈ C → lift g C a p v b = b) :
    (s.runs.map (lift g C a p v)).filter (·.party ∈ C) = s.runs.filter (·.party ∈ C) := by
  rw [filter_lift (fun j => decide (j ∈ C))]
  exact (List.map_congr_left fun b hb => keep b (List.mem_filter.1 hb).1 (by simpa using (List.mem_filter.1 hb).2)).trans (List.map_id _)
theorem Cut.at (cut : Cut C s s') (h : s.runs[c]? = some a) (ha : a.party ∉ C) : s'.runs[num C s c]? = some a := by
  rw [cut.runs]; exact filter_at h (by simpa using ha)
theorem after_out (cut : Cut C s s') (keep : ∀ b ∈ s.runs, b.party ∈ C → lift g C a p v b = b) (h : s.runs[c]? = some a) (ha : a.party ∉ C) :
    let r := afterO g C a p s c v; let r' := afterO g C a p s' (num C s c) v
    r'.1 = r.1 ∧ Cut C r.2 r'.2 ∧ r'.2.attemptsSpent = s'.attemptsSpent ∧ r.2.runs.filter (·.party ∈ C) = s.runs.filter (·.party ∈ C) := by
  have hl : (s.runs.map (lift g C a p v))[c]? = some (lift g C a p v a) := by rw [List.getElem?_map, h]; rfl
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [afterO]
    rw [filter_set_yes hl (by simpa using ha) (by simpa using ha), filter_lift (fun j => decide (j ∉ C)), countP_lift (fun j => decide (j ∉ C)), cut.runs]
    rfl
  · simp only [afterO]
    rw [List.filter_append, cut.tags, (List.filter_eq_self (l := tagsOf ..)).2 fun y hy => by simpa [tagsOf_party y hy] using ha]
  · simp only [afterO]
    rw [called_form s, called_form s']
    simp only
    rw [List.filter_append, cut.stored, (List.filter_eq_self (l := (none'.called g a p).stored)).2 fun y hy => by simpa [called_party y hy] using ha]
  · simp only [afterO]
    rw [called_form s, called_form s']
    exact List.append_subset.2 ⟨List.subset_append_left .., List.Subset.trans cut.sessions (List.subset_append_right ..)⟩
  · simp only [afterO]; rw [called_form s']
  · simp only [afterO]
    rw [filter_set_no hl (by simpa using ha) (by simpa using ha), filter_keep keep]
theorem lift_congr (e : γ.transcript = a.transcript) (e' : γ.own.1 = a.own.1) : lift g C γ p v = lift g C a p v := by
  unfold lift bumpRun; rw [e, e']
theorem after_in (cut : Cut C s s') (keep : ∀ b ∈ s.runs, b.party ∈ C → lift g C a p v b = b) (h : s.runs[c]? = some a) (ha : a.party ∈ C)
    {ext : List (OnlineRun G)} {k : ℕ} (e : γ.transcript = a.transcript) (e' : γ.own.1 = a.own.1) (hx : x.runs = s'.runs ++ ext) :
    let r := afterO g C a p s c v; let r' := afterO g C γ p x (s'.runs.length + k) v
    Cut C r.2 { s' with runs := r'.2.runs.take s'.runs.length } ∧
      r'.2.runs.drop s'.runs.length = (ext.map (lift g C a p v)).set k (fin g (lift g C a p v γ) p r'.1) ∧
      r.2.runs.filter (·.party ∈ C) = (s.runs.filter (·.party ∈ C)).set (gnum C s c) (fin g a p r.1) := by
  have hl : (s.runs.map (lift g C a p v))[c]? = some (lift g C a p v a) := by rw [List.getElem?_map, h]; rfl
  have er : (afterO g C γ p x (s'.runs.length + k) v).2.runs = s'.runs.map (lift g C a p v) ++
      (ext.map (lift g C a p v)).set k (fin g (lift g C a p v γ) p (afterO g C γ p x (s'.runs.length + k) v).1) := by
    simp only [afterO, hx, lift_congr e e', List.map_append]
    rw [List.set_append_right _ _ (by simp)]
    simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [er, List.take_left' (List.length_map _)]
    simp only [afterO]
    rw [filter_set_no hl (by simpa using ha) (by simpa using ha), filter_lift (fun j => decide (j ∉ C)), cut.runs]
  · simp only [afterO]
    rw [List.filter_append, cut.tags, (List.filter_eq_nil_iff (l := tagsOf ..)).2 fun y hy => by simpa [tagsOf_party y hy] using ha]; rfl
  · simp only [afterO]
    rw [called_form s]
    simp only
    rw [List.filter_append, cut.stored, (List.filter_eq_nil_iff (l := (none'.called g a p).stored)).2 fun y hy => by simpa [called_party y hy] using ha]; rfl
  · simp only [afterO]
    rw [called_form s]
    exact List.Subset.trans cut.sessions (List.subset_append_right ..)
  · rw [er, List.drop_left' (List.length_map _)]
  · simp only [afterO]
    rw [filter_set_yes hl (by simpa using ha) (by simpa using ha), filter_keep keep, countP_lift (fun j => decide (j ∈ C)),
      keep a (List.mem_of_getElem? h) ha]
    rfl
theorem Ghost.lifted (h : Ghost b γ) : Ghost b (lift g C a p v γ) := by
  obtain ⟨_, e⟩ := lift_form (g := g) (C := C) (a := a) (p := p) (v := v) (b := γ); rw [e]; exact ⟨h.once, h.same⟩
/-- A run and its shadow, in the middle of a step. -/
structure Mid (a γ : OnlineRun G) : Prop where
  same : γ.party = a.party ∧ γ.transcript = a.transcript ∧ γ.own.1 = a.own.1
  idle : a.wait = none ∧ a.result = none ∧ γ.wait = none ∧ γ.result = none
  head : γ.log.head?.map (·.1) = a.log.head?.map (·.1)
theorem Mid.fin (h : Mid a γ) : Ghost (fin g a p ρ) (fin g (lift g C b p v γ) p ρ') := by
  obtain ⟨_, e⟩ := lift_form (g := g) (C := C) (a := b) (p := p) (v := v) (b := γ); rw [e]
  unfold Wrap.fin
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6, h7⟩, h8⟩ := h
  rcases p.head g with _ | _ | _ | _
  · exact ⟨fun e => by simp [OnlineRun.ready, h4] at e, fun _ => ⟨h1, h2, h3, h6.trans h4.symm, rfl, h8⟩⟩
  · exact ⟨fun _ => h5, fun _ => ⟨h1, h2, h3, h6.trans h4.symm, h7.trans h5.symm, h8⟩⟩
  · exact ⟨fun _ => h5, fun _ => ⟨h1, h2, h3, rfl, h7.trans h5.symm, rfl⟩⟩
  · exact ⟨fun _ => h5, fun _ => ⟨h1, h2, h3, h6.trans h4.symm, h7.trans h5.symm, h8⟩⟩
theorem lawOf_inv (S : Set K g C) {t : τ} (inv : K.Inv t) (d no) : ∀ r ∈ (lawOf K g p d no t).support, K.Inv r.2 := by
  unfold lawOf
  rcases p.head g with _ | _ | _ | _
  case send => exact S.fine.ahead_inv _ _ _ _ inv
  all_goals intro r hr; rw [PMF.mem_support_pure_iff] at hr; rw [hr]; exact inv
end MoulinHelped.Adaptive.Wrap
