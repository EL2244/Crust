import MoulinHelped.Adaptive.Proof.SaneRun
/-! # A start, an end and a reply keep each run fine -/
open Common MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Fallen
open Classical Finset Shared.Games
variable {G : Setup} {ρ : Task G → Plan} {w y2 : World G} {c : ℕ} {a b'' : PrepRun G} {r : Broadcast G} {p : Private G}
  {q : PreCommit G (PrepResult G)} {j : Party G}

theorem tidy_quiet (hw : w.TidyF ρ) (ha : w.runs[c]? = some a) :
    ({ w with runs := w.runs.set c { a with wait := none } } : World G).TidyF ρ := by
  have hS : Swap w { w with runs := w.runs.set c { a with wait := none } } c a { a with wait := none } :=
    ⟨ha, rfl, rfl, rfl, fun _ => rfl, .inl rfl⟩
  have hN := hw.named
  have hN' := hS.named hN (fun r hr => (hN c a ha).2 r hr)
  have hAp := hS.apart hN hN' rfl rfl
  have fine (c' : ℕ) (x x' : PrepRun G) (hx : w.runs[c']? = some x) (hx' : ({ w with runs := w.runs.set c { a with wait := none } } : World G).runs[c']? = some x')
      (e : x' = x ∨ x' = { x with wait := none }) : World.FineF ρ { w with runs := w.runs.set c { a with wait := none } } c' x' := by
    have f := hw.runs c' x hx
    have same : x'.party = x.party ∧ x'.transcript = x.transcript ∧ x'.own = x.own ∧ x'.log = x.log ∧ x'.result = x.result := by
      rcases e with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := same
    have hst : steps ρ x' = steps ρ x := by simp only [steps, e1, e2]
    refine ⟨?_, ?_, fun r hr => ?_, fun hp => ?_, ?_, fun k hk => ?_, fun κ => ?_, ?_, fun n r y hr hy => ?_, ?_⟩
    · rw [e1, e2]; exact f.task
    · rw [e1, e2, e3]; exact f.gone
    · rw [e2] at hr; rw [e1, hS.length]; exact f.nonce r hr
    · rw [e2] at hp ⊢; rw [e1]
      refine ⟨(mate_iff hN').2 ⟨List.mem_of_getElem? hx', e1, ?_, by rw [e2]⟩, (f.mate hp).2⟩
      rw [e2]; exact Transcript.rid_isSome.2 hp
    · rw [hst, e4, e2]; exact f.sent
    · rcases e with rfl | rfl
      · rw [hst, e2]; exact f.wait k hk
      · simp at hk
    · rw [hst, e5, e2]; exact f.kept κ
    · rw [e4, e2]; exact f.length
    · rw [e2] at hr ⊢; rw [e4] at hy
      obtain ⟨t1, t2⟩ := f.tested n r y hr hy
      refine ⟨by rw [e1]; exact t1, fun j hj => ?_⟩
      rw [e1] at hj ⊢
      refine ⟨fun h2 h3 q => (t2 j hj).1 h2 h3 ?_, (t2 j hj).2⟩
      have := (hAp x' j).1 q
      simpa [World.KeysDiffer, e1, e2, e3] using this
    · rw [e1, e2, e3]; exact f.early
  refine ⟨fun c' x' hx' => ?_, ?_, hw.tables, ?_, ?_, ?_⟩
  · rcases hS.get_iff.1 hx' with ⟨rfl, rfl⟩ | ⟨hc, hx⟩
    · exact fine _ a _ ha hx' (.inr rfl)
    · exact fine c' x' x' hx hx' (.inl rfl)
  · exact ⟨by rw [hS.length]; exact hw.count.1, by rw [hS.countP_eq _ rfl]; exact hw.count.2⟩
  · intro I hI; exact (hS.exists_iff Iff.rfl).2 (hw.drawn I hI)
  · intro τ; rw [hw.tags τ]; exact (hS.exists_iff Iff.rfl).symm
  · refine ⟨hw.passed.1, fun I => ?_⟩; rw [hw.passed.2 I]; exact (hS.exists_iff Iff.rfl).symm
theorem seen_quiet (hw : w.Seen) (ha : w.runs[c]? = some a) : ({ w with runs := w.runs.set c { a with wait := none } } : World G).Seen := by
  intro x hx y hy
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hw x hx y hy
  · exact hw a (List.mem_of_getElem? ha) y hy
theorem idle_quiet (hw : w.Idle) : ({ w with runs := w.runs.set c { a with wait := none } } : World G).Idle := by
  intro x hx h
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hw x hx h
  · rfl
theorem tidy_begun (hw : w.TidyF ρ) {t : Task G} (ht : t.Ok) (hj : j ∈ (t.parties ∪ t.receivers) \ G.corrupt) (hn : w.runs.length < G.maxRuns) :
    (w.begun ρ j t).TidyF ρ := by
  obtain ⟨k₀, hk₀⟩ := member_first (ρ t) t j
  set a₀ : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], ((ρ t).party t j).cont, none⟩ with ha₀
  have hruns : (w.begun ρ j t).runs = w.runs ++ [a₀] := rfl
  have get {c : ℕ} {x : PrepRun G} : (w.begun ρ j t).runs[c]? = some x ↔ w.runs[c]? = some x ∨ c = w.runs.length ∧ x = a₀ := by
    rw [hruns]
    rcases Nat.lt_trichotomy c w.runs.length with hc | rfl | hc
    · rw [List.getElem?_append_left hc]
      exact ⟨.inl, fun q => q.elim id fun q => absurd q.1 (by omega)⟩
    · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_none le_rfl]
      simp [eq_comm]
    · rw [List.getElem?_append_right hc.le, List.getElem?_eq_none (by omega : w.runs.length ≤ c),
        List.getElem?_eq_none (by simp; omega)]
      constructor
      · intro h; cases h
      · rintro (h | ⟨h, -⟩); cases h; omega
  have fine_old (c : ℕ) (x : PrepRun G) (hx : w.runs[c]? = some x) : World.FineF ρ (w.begun ρ j t) c x := by
    have f := hw.runs c x hx
    refine ⟨f.task, f.gone, fun r hr => ?_, fun hp => ?_, f.sent, f.wait, f.kept, f.length, fun n r y hr hy => ?_, f.early⟩
    · exact ⟨(f.nonce r hr).1, fun j i h' => by rw [hruns, List.length_append]; have := (f.nonce r hr).2 j i h'; simp; omega⟩
    · rw [begun_mate]; exact f.mate hp
    · obtain ⟨t1, t2⟩ := f.tested n r y hr hy
      exact ⟨t1, fun j hj => ⟨fun h2 h3 q => (t2 j hj).1 h2 h3 ((begun_apart x j).1 q), (t2 j hj).2⟩⟩
  have fine_new : World.FineF ρ (w.begun ρ j t) w.runs.length a₀ := by
    refine ⟨⟨ht, (mem_sdiff.1 hj).1⟩, fun _ hp => absurd rfl hp, fun r hr => by simp [ha₀] at hr, fun hp => absurd rfl hp, ?_, fun k hk => ?_, fun κ => ?_, by simp [ha₀],
      fun n r y hr hy => by simp [ha₀] at hr, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun i _ _ h => absurd rfl h⟩⟩
    · simp only [steps, ha₀, Transcript.gots, List.reverse_nil, List.map_nil, List.map_cons, List.reverse_cons]; rw [hk₀]; rfl
    · have hk' : k = k₀ := by simp only [ha₀, hk₀, PartySteps.cont, Option.mem_def, Option.some.injEq] at hk; exact hk.symm
      subst hk'
      exact ⟨{}, by simp only [steps, ha₀, Transcript.gots, List.reverse_nil, List.map_nil, PartySteps.after_nil]; exact hk₀⟩
    · simp only [steps, ha₀, Transcript.gots, List.reverse_nil, List.map_nil, PartySteps.after_nil, hk₀]; simp
  refine ⟨fun c x hx => ?_, ?_, hw.tables, fun I hI => ?_, fun τ => ?_, ?_⟩
  · rcases get.1 hx with hx | ⟨rfl, rfl⟩
    · exact fine_old c x hx
    · exact fine_new
  · exact ⟨by rw [hruns, List.length_append, List.length_singleton]; omega,
      hw.count.2.trans (by rw [hruns, List.countP_append]; exact Nat.le_add_right _ _)⟩
  · obtain ⟨x, hx, e⟩ := hw.drawn I hI
    exact ⟨x, by rw [hruns]; exact List.mem_append_left _ hx, e⟩
  · show τ ∈ w.tags ↔ _
    rw [hw.tags τ, hruns]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨x, hx, q⟩; exact ⟨x, .inl hx, q⟩
    · rintro ⟨x, hx | rfl, n, y, hy, hs, e⟩
      · exact ⟨x, hx, n, y, hy, hs, e⟩
      · rcases n with _ | n
        · simp [ha₀] at hy; subst hy; simp at hs
        · simp [ha₀] at hy
  · refine ⟨hw.passed.1, fun I => ?_⟩
    show I ∈ w.committed.map (·.1) ↔ _
    rw [hw.passed.2 I, hruns]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨x, hx, q⟩; exact ⟨x, .inl hx, q⟩
    · rintro ⟨x, hx | rfl, q⟩
      · exact ⟨x, hx, q⟩
      · simp [ha₀] at q
theorem seen_begun (hw : w.Seen) {t : Task G} : (w.begun ρ j t).Seen := by
  intro x hx y hy
  rcases List.mem_append.1 hx with hx | hx
  · exact hw x hx y hy
  · obtain rfl := List.mem_singleton.1 hx
    obtain rfl := List.mem_singleton.1 hy
    rfl
theorem idle_begun (hw : w.Idle) {t : Task G} (hj : j ∉ G.corrupt) : (w.begun ρ j t).Idle := by
  intro x hx h
  rcases List.mem_append.1 hx with hx | hx
  · exact hw x hx h
  · obtain rfl := List.mem_singleton.1 hx
    exact absurd h hj
theorem apart_keep (hw : w.TidyF ρ) (hS : Swap w y2 c a b'') (hN' : y2.Named)
    (hnamed : a.transcript.past ≠ [] → b''.own.1.named = a.own.1.named) {x x' : PrepRun G} (hxs : x'.party = x.party) (hxr : x'.transcript.sid = x.transcript.sid)
    (hxn : x'.own.1.named = x.own.1.named) (hm : (w.peerRun x.transcript j).isSome) : y2.KeysDiffer x' j ↔ w.KeysDiffer x j := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨hmr, hms, hmi, hme⟩ := (mate_iff hw.named).1 hm
  obtain ⟨cm, hcm⟩ := List.mem_iff_getElem?.1 hmr
  obtain ⟨m', hm', hn'⟩ : ∃ m', y2.peerRun x'.transcript j = some m' ∧ m'.own.1.named = m.own.1.named := by
    by_cases e : cm = c
    · subst e; rw [hS.get] at hcm; cases hcm
      have hp : a.transcript.past ≠ [] := Transcript.rid_isSome.1 hmi
      refine ⟨b'', (mate_iff hN').2 ⟨List.mem_of_getElem? hS.get_self, hS.seat.trans hms, ?_, ?_⟩, hnamed hp⟩
      · rw [hS.rid hp]; exact hmi
      · rw [hS.rid hp, hme, hxr]
    · exact ⟨m, (mate_iff hN').2 ⟨List.mem_of_getElem? (by rw [hS.get_ne e]; exact hcm), hms, hmi, by rw [hme, hxr]⟩, rfl⟩
  simp only [World.KeysDiffer, hm, hm', Option.mem_def, Option.some.injEq, exists_eq_left', hxs, hxn, hn']

theorem named_next (hw : w.TidyF ρ) (T : Takes ρ w c a r p q) (hS : Swap w y2 c a b'')
    (hd : b''.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) : y2.Named := by
  refine hS.named hw.named fun r' hr' => ?_
  rw [hd] at hr'
  rw [hS.seat]
  rcases e : a.transcript.past with _ | ⟨r0, l⟩
  · rw [e] at hr'; simp at hr'; subst hr'; exact (T.nonce (by simp [e])).1
  · rw [e, List.getLast?_cons_cons] at hr'
    exact (hw.named c a T.get).2 r' (by rw [e]; exact hr')
theorem fine_other (hw : w.TidyF ρ) (hS : Swap w y2 c a b'') (hN' : y2.Named)
    (hnamed : a.transcript.past ≠ [] → b''.own.1.named = a.own.1.named) (htags : w.tags <:+ y2.tags)
    {c' : ℕ} (hc : c' ≠ c) {x : PrepRun G} (hx : w.runs[c']? = some x) : y2.FineF ρ c' x := by
  have f := hw.runs c' x hx
  have hx' : y2.runs[c']? = some x := by rw [hS.get_ne hc]; exact hx
  refine ⟨f.task, f.gone, fun r' hr' => ⟨(f.nonce r' hr').1, fun j i h' => by rw [hS.length]; exact (f.nonce r' hr').2 j i h'⟩,
    fun hp => ⟨(mate_iff hN').2 ⟨List.mem_of_getElem? hx', rfl, Transcript.rid_isSome.2 hp, rfl⟩, hS.tables.index (f.mate hp).2⟩,
    f.sent, f.wait, f.kept, f.length, fun n r' y hr hy => ?_, f.early⟩
  obtain ⟨t1, t2⟩ := f.tested n r' y hr hy
  refine ⟨t1, fun j hj => ?_⟩
  obtain ⟨h2, τ, hτ, e1, e2, e3⟩ := t2 j hj
  refine ⟨fun hn h3 q => h2 hn h3 ?_, τ, htags.subset hτ, e1, e2, e3⟩
  have hlt : n < x.transcript.past.length := by simpa using (List.getElem?_eq_some_iff.1 hr).1
  have hm := tag_mate hw hτ e1 e2 (by omega) hlt.le
  exact (apart_keep hw hS hN' hnamed rfl rfl rfl hm).1 q
theorem fine_new (hw : w.TidyF ρ) (T : Takes ρ w c a r p q) (up : a.party ∉ G.corrupt) (hp : w.Plain c p) (hS : Swap w y2 c a b'') (hN' : y2.Named)
    (htags : w.tags <:+ y2.tags) {v : ℕ → Pair} (hv : ¬ Draws a → v = a.own.2)
    (hd : b''.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (hown : b''.own = (heard a r p v).own)
    (hlog : b''.log.reverse.map (·.1) = a.log.reverse.map (·.1) ++ q.sent [])
    (hget : ∀ n < a.log.length, b''.log.reverse[n]? = a.log.reverse[n]?) (hwait : b''.wait = q.cont)
    (hkept : ∀ κ, b''.result = some κ ↔ q = .done κ) (hlen : a.log.length ≤ b''.log.length)
    (hI : (y2.index b''.transcript).isSome) : y2.FineF ρ c b'' := by
  have f := hw.runs c a T.get
  obtain ⟨s, k, bd, hk, h0, hl, hq, hc⟩ := T.step
  have hll := log_length hw T.get h0
  have hseat := hS.seat
  have hnamed : a.transcript.past ≠ [] → b''.own.1.named = a.own.1.named := fun hp => by
    rw [hown]; simp only [heard, if_neg (fun e => hp (List.length_eq_zero_iff.1 e))]
  have hst : steps ρ b'' = steps ρ a := by simp only [steps, hd, hseat]
  have hgots : b''.transcript.gots = a.transcript.gots ++ [(r, r.list)] := by rw [hd, Transcript.gots_cons]
  have hafter : (steps ρ b'').after b''.transcript.gots = q := by rw [hst, hgots]; exact T.after
  refine ⟨?_, fun h => absurd (hseat ▸ h) up, fun r' hr' => ?_, fun hp => ?_, ?_, fun k' hk' => ?_, fun κ => ?_, ?_, fun n r' y hr hy => ?_, ?_⟩
  · rw [hd, hseat]; exact f.task
  · rw [hd] at hr'; rw [hseat, hS.length]
    rcases e : a.transcript.past with _ | ⟨r0, l⟩
    · rw [e] at hr'; simp at hr'; subst hr'; exact T.nonce (by simp [e])
    · rw [e, List.getLast?_cons_cons] at hr'; exact f.nonce r' (by rw [e]; exact hr')
  · exact ⟨(mate_iff hN').2 ⟨List.mem_of_getElem? hS.get_self, rfl, Transcript.rid_isSome.2 hp, rfl⟩, hI⟩
  · rw [hst, hgots, PartySteps.sent_append h0 (r, r.list) [], ← f.sent, hlog, ← hq]
  · rw [hwait] at hk'; rw [hafter]
    cases q <;> simp [PartySteps.cont] at hk'; subst hk'; exact ⟨_, rfl⟩
  · rw [hafter]; exact hkept κ
  · rw [hd]; simp only [List.length_cons]; omega
  · rw [hd] at hr
    simp only [List.reverse_cons] at hr
    rw [hseat]
    rcases Nat.lt_or_ge n a.transcript.past.length with hn | hn
    · rw [List.getElem?_append_left (by simpa using hn)] at hr
      rw [hget n (by omega)] at hy
      obtain ⟨t1, t2⟩ := f.tested n r' y hr hy
      refine ⟨t1, fun j hj => ?_⟩
      obtain ⟨h2, τ, hτ, e1, e2, e3⟩ := t2 j hj
      have hp : a.transcript.past ≠ [] := by intro e; rw [e] at hn; simp at hn
      refine ⟨fun h h3 q => h2 h h3 ((apart_keep hw hS hN' hnamed hseat (by rw [hd, Transcript.rid_cons hp]) (hnamed hp)
        (tag_mate hw hτ e1 e2 (by omega) hn.le)).1 q), τ, htags.subset hτ, e1, ?_, e3⟩
      rw [e2, hd, Transcript.upto_cons hn.le]
    · have hn' : n = a.transcript.past.length := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
      subst hn'
      rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self] at hr
      simp at hr; subst hr
      have hy' : a.log.reverse[a.transcript.past.length]? = some (s, bd) := by
        rw [List.getElem?_reverse (by omega), show a.log.length - 1 - a.transcript.past.length = 0 by omega,
          ← List.head?_eq_getElem?, hl]
      rw [hget _ (by omega), hy'] at hy; cases hy
      obtain ⟨c1, c2⟩ := hc
      refine ⟨fun hls => by by_contra e; exact c1 ⟨hls, e⟩, fun j hj => ?_⟩
      have hj' := Finset.mem_sdiff.1 hj
      obtain ⟨-, c3⟩ := c2 j hj'.1
      obtain ⟨c4, τ, hτ, e1, e2, e3⟩ := c3 hj'.2
      refine ⟨fun h2 _ q => c4 ⟨h2, ?_⟩, τ, htags.subset hτ, e1, ?_, e3⟩
      · have hp : a.transcript.past ≠ [] := by intro e; rw [e] at h2; simp at h2
        have hm := tag_mate hw hτ e1 (by rw [e2, Transcript.upto_length]) (by omega) le_rfl
        exact (apart_keep hw hS hN' hnamed hseat (by rw [hd, Transcript.rid_cons hp]) (hnamed hp) hm).1 q
      · rw [e2, hd, Transcript.upto_cons le_rfl, Transcript.upto_length]
  · rw [hd, hown, hseat]
    simp only [heard, List.length_cons]
    obtain ⟨e1, e2, e3, e4⟩ := f.early
    refine ⟨fun h => by omega, fun h => ?_, fun h => ?_, fun j hj _ hn => ?_⟩
    · rw [show a.transcript.past.length = 0 by omega, Task.hands_zero]; exact e2 (by omega)
    · rw [hv (fun hd' => h ⟨by omega, hd'.2⟩)]
      exact e3 (fun h' => h ⟨by omega, h'.2⟩)
    · by_cases h0 : a.transcript.past.length = 0
      · rw [if_pos h0] at hn
        split_ifs at hn with hc'
        · rcases hc' with h | h | h | h
          · exact absurd h hj
          · exact h
          · exact absurd (hp a T.get (ne_empty_of_mem h) j hj) hn
          · exact absurd (hp a T.get (ne_empty_of_mem h) j hj) hn
        · exact absurd rfl hn
      · rw [if_neg h0] at hn; exact e4 j hj up hn
end MoulinHelped.Adaptive.Fallen
