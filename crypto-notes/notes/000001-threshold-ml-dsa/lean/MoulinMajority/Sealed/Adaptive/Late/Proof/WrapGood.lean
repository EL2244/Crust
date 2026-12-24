import MoulinMajority.Sealed.Adaptive.Late.Proof.WrapCalm
/-! # The relation between the two games after the late names -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap.Named
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {τ α β : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {w w' : World G} {a a' : PrepRun G} {c : ℕ} {r : Broadcast G} {p : Private G} {n n' : Names G}

/-- The run takes new names. -/
abbrev Open (a : PrepRun G) : Prop := a.transcript.past.length = 1 ∧ a.wait.isSome ∧ ¬ a.transcript.task matches .batch ..
abbrev renameAt (F : Finset (Party G)) (a : PrepRun G) (n : Names G) : PrepRun G := @PrepRun.rename G (Bad.of F) Task.plan a n
theorem rename_shut (h : ¬ Open a) : renameAt F a n = a := if_neg h
/-- The names after the new ones. -/
def namedAt (F : Finset (Party G)) (old new : Names G) (j : Party G) := if j ∈ F then (new j).or (old j) else old j
theorem renamed_at (old new : Names G) : @Late.renamed G (Bad.of F) old new = namedAt F old new := funext fun j => by
  unfold Late.renamed namedAt; rw [corrupt_of]
theorem rename_open (h : Open a) : renameAt F a n = { a with
    own := ({ a.own.1 with named := namedAt F a.own.1.named n }, a.own.2)
    log := a.log.modifyHead fun y => (y.1, { y.2 with deal := fun b j => y.2.deal b j +
      (dealOn Task.plan a.transcript.task a.party (namedAt F a.own.1.named n) b j - dealOn Task.plan a.transcript.task a.party a.own.1.named b j) }) } := by
  rw [← renamed_at]; exact if_pos h
theorem at_party : (renameAt F a n).party = a.party := by by_cases h : Open a; exacts [by rw [rename_open h], by rw [rename_shut h]]
theorem at_transcript : (renameAt F a n).transcript = a.transcript := by by_cases h : Open a; exacts [by rw [rename_open h], by rw [rename_shut h]]
theorem at_wait : (renameAt F a n).wait = a.wait := by by_cases h : Open a; exacts [by rw [rename_open h], by rw [rename_shut h]]
theorem at_result : (renameAt F a n).result = a.result := by by_cases h : Open a; exacts [by rw [rename_open h], by rw [rename_shut h]]
/-- The reply to the deal of a key run passes all tests. -/
theorem hears_open [Bad] (hc : w.runs[c]? = some a) (f : w.FineF Task.plan c a) (h : Open a) : ∃ q, w.hears c r p = some (.inr q) := by
  obtain ⟨i, ⟨t, past⟩, own, log, wait, res⟩ := a
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 h.1
  have k : t.slots = 0 := by cases t <;> first | rfl | exact absurd rfl h.2.2
  have s := f.sent
  simp only [steps, Plan.party, Transcript.gots, exchange, bind, PartySteps.bind, k, List.reverse_singleton, List.map_singleton, PartySteps.sent,
    ne_eq, not_true, if_false] at s
  obtain ⟨y₀, l, e, -, s⟩ := List.map_eq_cons_iff.1 s
  obtain ⟨⟨u, m⟩, l', rfl, e₁, s⟩ := List.map_eq_cons_iff.1 s
  cases List.map_eq_nil_iff.1 s
  obtain rfl := List.reverse_eq_iff.1 e
  obtain ⟨κ, rfl⟩ := Option.isSome_iff_exists.1 h.2.1
  dsimp only at e₁
  refine ⟨_, hears_inr.2 ⟨_, hc, take_inr.2 ⟨κ, u, m, rfl, rfl, ?_, rfl⟩, nofun⟩⟩
  subst e₁
  exact ⟨fun u => Bool.false_ne_true u.1, fun j hj => absurd (mem_of_mem_erase hj) (notMem_empty j)⟩
theorem veil_rename : veilP C (renameAt F a n) = renameAt F (veilP C a) n := by
  by_cases h : a.party ∈ C
  · rw [veilP_in h, veilP_in (by rwa [at_party])]
  · rw [veilP_out h, veilP_out (by rwa [at_party])]
    unfold renameAt PrepRun.rename
    dsimp only
    split_ifs <;> rfl
theorem veil_late {z : Stand G} {x : Act G} : veil C (z.late x) = (veil C z).late x := by
  rcases x with (_ | ⟨c, r, p⟩ | _ | _ | _) | _ <;> try rfl
  have : (z.w.runs.modify c (renameAt z.fallen · p.named)).map (veilP C) = (z.w.runs.map (veilP C)).modify c (renameAt z.fallen · p.named) :=
    List.ext_getElem? fun m => by
      simp only [List.getElem?_map, List.getElem?_modify]
      rcases z.w.runs[m]? with _ | a
      · rfl
      · show some (veilP C (if c = m then _ else a)) = some (if c = m then _ else _)
        split_ifs
        exacts [congrArg some veil_rename, rfl]
  exact congrArg (fun l => ({ z with w := { veilW C z.w with runs := l }, s := veilS C z.s } : Stand G)) this
theorem late_set [Bad] (hc : w.runs[c]? = some a) : w.late Task.plan (.reply c r p) = { w with runs := w.runs.set c (a.rename Task.plan p.named) } := by
  have : w.runs.modify c (·.rename Task.plan p.named) = w.runs.set c (a.rename Task.plan p.named) := List.ext_getElem? fun m => by
    rw [List.getElem?_modify, List.getElem?_set]
    split_ifs with e l
    · subst e; rw [hc]; rfl
    · subst e; exact absurd (List.getElem?_eq_some_iff.1 hc).1 l
    · rcases w.runs[m]? with _ | b
      exacts [rfl, rfl]
  simp only [World.late, this]
/-- The static run takes the names that the frozen run holds after its own new names. -/
theorem twin_late (s : F ⊆ C) (ha : a.party ∉ C) (tw : Twin (w.freeze F C a) a') (wait : a.wait.isSome)
    (hn : ∀ i ∈ C, n' i = some ((ownAt F w (renameAt F a n)).streams i)) : Twin (w.freeze F C (renameAt F a n)) (renameAt C a' n') := by
  have e : a' = w.freeze F C a := tw.same.trans (by rw [tw.waits wait])
  by_cases h : Open a
  swap
  · rw [rename_shut h, rename_shut (a := a') (e ▸ h)]; exact tw
  have past : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by have := h.1; omega)
  have past' : (renameAt F a n).transcript.past ≠ [] := by rw [at_transcript]; exact past
  have ha' : (renameAt F a n).party ∉ C := by rw [at_party]; exact ha
  have named : (renameAt F a n).own.1.named = namedAt F a.own.1.named n := by rw [rename_open h]
  have new : namedAt C (w.freeze F C a).own.1.named n' = (w.freeze F C (renameAt F a n)).own.1.named := funext fun i => by
    by_cases hi : i ∈ C
    · rw [namedAt, if_pos hi, hn i hi]
      exact (if_pos ⟨past', .inl hi⟩).symm
    · rw [namedAt, if_neg hi, freeze_far ha hi, freeze_far ha' hi, named, namedAt, if_neg fun u => hi (s u)]
  have deal (b j) : dealOn Task.plan a.transcript.task a.party (w.freeze F C (renameAt F a n)).own.1.named b j -
      dealOn Task.plan a.transcript.task a.party (w.freeze F C a).own.1.named b j =
      dealOn Task.plan a.transcript.task a.party (namedAt F a.own.1.named n) b j - dealOn Task.plan a.transcript.task a.party a.own.1.named b j := by
    refine sub_eq_of_eq_add' (@entry_added (Bad.of F) G _ _ _ _ _ _ _ b j fun k => ?_)
    dsimp only
    by_cases hk : k ∈ C
    · rw [show (w.freeze F C (renameAt F a n)).own.1.named k = _ from if_pos ⟨past', .inl hk⟩,
        show (w.freeze F C a).own.1.named k = _ from if_pos ⟨past, .inl hk⟩]
      simp only [Option.getD_some, World.own, named, at_transcript, at_party, namedAt, corrupt_of]
      split_ifs <;> simp
    · rw [freeze_far ha hk, freeze_far ha' hk, named, namedAt, if_neg fun u => hk (s u)]
      simp
  have same : renameAt C a' n' = w.freeze F C (renameAt F a n) := by
    rw [e, rename_open (show Open (w.freeze F C a) from h), new]
    show _ = { renameAt F a n with own := ({ (renameAt F a n).own.1 with named := (w.freeze F C (renameAt F a n)).own.1.named }, (renameAt F a n).own.2) }
    generalize (w.freeze F C (renameAt F a n)).own.1.named = N at deal ⊢
    rw [rename_open h]
    simp only [← deal]
    rfl
  rw [same]
  refine ⟨rfl, fun _ => rfl, fun u k e' cm => ?_⟩
  have := tw.stays u k (by simpa only [steps, World.freeze, at_transcript, at_party] using e') cm
  rw [e] at this
  exact at_wait.trans this

variable {z : Stand G × τ} {b : Mind G} {y : World G × Held G × τ}
/-- The static adversary takes the names on its blank state. -/
def Mind.late (b : Mind G) (x : Act G) : Mind G := { b with z := b.z.late x }
theorem law_go {σ : Type} {h : (x : Move G) → σ → PMF (x.Reply × σ)} {s : σ} {q} (ha : a.party ∉ C) (hs : c ∉ b.slots) :
    lawWith h (goB g C F (veilW C w) b (veilP C a) c r p q) s = (drawP w (took a r).transcript).bind fun w₁ =>
      (h (.reply c r (told C (ownAt F (veilW C w₁) (@heard (Bad.of F) G (veilP C a) r p 0)) p)) s).bind fun ρ =>
        lawWith h (goRest g C F b (veilP C a) c r p q (veilW C w₁) 0 ρ.1) ρ.2 := by
  have e0 : (took (veilP C a) r).transcript = (took a r).transcript := by simp only [took, veilP_transcript]
  have e1 : (veilP C a).own.2 = 0 := by rw [veilP_out ha]
  rw [goB_parts, go_seq, e0, law_draws_veil, PMF.bind_map]
  congr 1; funext w₁
  simp only [Function.comp, veilP_party, ha, false_and, if_false, pure_bind, e1, not_false_eq_true, hs, and_self, if_true]
  exact go_call ..
/-- A reply that renames nothing in the game with falls renames nothing in the static game. -/
theorem law_shut (good : Good K C z b y) (shut : ∀ a ∈ z.1.w.runs[c]?, ¬ Open a) :
    lawWith (staticLate K g C) (play g C (.move (.reply c r p)) b) y = lawWith (K.static g C) (play g C (.move (.reply c r p)) b) y := by
  rw [play_reply good.mind]
  rcases ha : z.1.w.runs[c]? with _ | a
  · rfl
  rcases h : hearsAt z.1 c r (z.1.names c p) with _ | v | q
  · rfl
  · rfl
  simp only [Option.elim_some, Sum.elim_inr]
  by_cases hC : a.party ∈ C
  · exact (calm_go (.inl (by rwa [veilP_party]))).law y
  by_cases hs : c ∈ b.slots
  · exact (calm_go (.inr hs)).law y
  obtain ⟨a', ha'⟩ := good.near.get ha
  have tw := good.near.twin ha ha' hC hs
  obtain ⟨k, hk⟩ : ∃ k, a.wait = some k := by
    obtain ⟨a₀, hc₀, ht, -⟩ := (@hears_inr (Bad.of z.1.fallen) G _ _ _ _ _).1 h
    obtain rfl : a₀ = a := Option.some.inj (hc₀.symm.trans ha)
    obtain ⟨k, -, -, hk, -⟩ := (@take_inr (Bad.of z.1.fallen) G _ _ _ _ _ _ _ _ _ _ _).1 ht
    exact ⟨k, hk⟩
  have e : a' = z.1.w.freeze z.1.fallen C a := tw.same.trans (by rw [tw.waits (by show a.wait.isSome; rw [hk]; rfl)])
  rw [law_go hC hs, law_go hC hs]
  congr 1; funext w₁
  rw [staticLate, @late_same G (Bad.of C) _ _ _ _ _ fun u hu => by
    obtain rfl : u = a' := Option.some.inj (hu.symm.trans ha')
    exact rename_shut (e ▸ shut a ha)]
  exact congrArg _ (funext fun ρ => calm_rest.law _)
theorem late_shut {z : Stand G} (shut : ∀ a ∈ z.w.runs[c]?, ¬ Open a) : z.late (.move (.reply c r p)) = z := by
  rw [Late.late_eq, naming, @late_same G (Bad.of z.fallen) _ _ _ _ _ fun a ha => rename_shut (shut a ha)]
/-- After the names the two games are related again, and the static game takes its names with the first call. -/
theorem good_late (S : Set K g C) (good : Good K C z b y) (x : Act G) : ∃ w', Good K C (z.1.late x, z.2) (Mind.late b x) (w', y.2) ∧
    lawWith (staticLate K g C) (play g C x (Mind.late b x)) y = lawWith (K.static g C) (play g C x (Mind.late b x)) (w', y.2) := by
  by_cases rep : ∃ c r p, x = .move (.reply c r p)
  swap
  · have e (u : Stand G) : u.late x = u := by
      rcases x with (_ | ⟨c, r, p⟩ | _ | _ | _) | _ <;> first | rfl | exact (rep ⟨c, r, p, rfl⟩).elim
    rw [Mind.late, e, e]
    exact ⟨y.1, good, (calm_play (fun c r p u => rep ⟨c, r, p, u⟩) b).law y⟩
  obtain ⟨c, r, p, rfl⟩ := rep
  have mind : (Mind.late b (.move (.reply c r p))).z = veil C (z.1.late (.move (.reply c r p))) := by rw [veil_late, ← good.mind]; rfl
  by_cases shut : ∀ a ∈ z.1.w.runs[c]?, ¬ Open a
  · have e : Mind.late b (.move (.reply c r p)) = b := by
      rw [late_shut shut, ← good.mind] at mind
      exact congrArg (fun u => ({ b with z := u } : Mind G)) mind
    rw [e, late_shut shut]
    exact ⟨y.1, good, law_shut good shut⟩
  simp only [not_forall, not_not] at shut
  obtain ⟨a, ha, op⟩ := shut
  let _ := Bad.of z.1.fallen
  obtain ⟨a', ha'⟩ := good.near.get ha
  have sane := late_sane' (x := .move (.reply c r p)) good.sane.1
  have hs : c ∉ b.slots := fun hs => by
    obtain ⟨q, h⟩ := hears_open (r := r) (p := p) ha (good.sane.1.tidy.runs c a ha) op
    have := (good.ends S ha hs h).2.1
    have := op.1
    omega
  have form : z.1.late (.move (.reply c r p)) = { z.1 with w := { z.1.w with runs := z.1.w.runs.set c (renameAt z.1.fallen a p.named) } } := by
    rw [Late.late_eq, naming, late_set ha]
  rw [form] at sane mind ⊢
  generalize hb : Mind.late b (.move (.reply c r p)) = b₂ at mind ⊢
  have slots : b₂.slots = b.slots := hb ▸ rfl
  have build (a₂' : PrepRun G) (run : if a.party ∈ C then a₂'.transcript.past = [] ∧ ¬ leads C a₂'.transcript.task a₂'.party else
      Twin (z.1.w.freeze z.1.fallen C (renameAt z.1.fallen a p.named)) a₂') : Good K C
      ({ z.1 with w := { z.1.w with runs := z.1.w.runs.set c (renameAt z.1.fallen a p.named) } }, z.2) b₂
      ({ y.1 with runs := y.1.runs.set c a₂' }, y.2) := by
    have R : Reset C z.1.w y.1 { z.1.w with runs := z.1.w.runs.set c (renameAt z.1.fallen a p.named) } { y.1 with runs := y.1.runs.set c a₂' }
        c a a' (renameAt z.1.fallen a p.named) a₂' := ⟨⟨ha, ha'⟩, ⟨rfl, rfl⟩, at_party, fun _ => by rw [at_transcript], fun _ _ => ⟨rfl, rfl⟩⟩
    have rd {I} (h : Read C { z.1.w with runs := z.1.w.runs.set c (renameAt z.1.fallen a p.named) } I) : Read C z.1.w I :=
      (R.read_inv h).elim id fun e => ⟨a, List.mem_of_getElem? ha, e.1, at_transcript.symm ▸ e.2⟩
    refine good.world (mind.trans (by rw [good.mind]; rfl)) sane (slots ▸ R.near good.near good.near.tags good.near.committed
      (fun I u v => (u (rd v)).elim) (fun I u => good.near.unread I fun v => u (R.read v)) (fun _ _ => Iff.rfl) ?_)
      (slots ▸ R.buffer good.near good.buffer ⟨rfl, rfl⟩ (fun u => (hs u).elim) fun _ => ⟨at_result, at_transcript⟩) rfl
    rw [at_party, if_neg hs]
    exact run
  have get : (z.1.w.runs.set c (renameAt z.1.fallen a p.named))[c]? = some (renameAt z.1.fallen a p.named) := get_set ha
  have op₂ : Open (renameAt z.1.fallen a p.named) := by rw [Open, at_transcript, at_wait]; exact op
  obtain ⟨q, h⟩ := hears_open (r := r) (p := Stand.names { z.1 with w := { z.1.w with runs := z.1.w.runs.set c (renameAt z.1.fallen a p.named) } } c p)
    get (sane.tidy.runs c _ get) op₂
  rw [play_go (z := ({ z.1 with w := { z.1.w with runs := z.1.w.runs.set c (renameAt z.1.fallen a p.named) } }, z.2)) mind get h]
  by_cases hC : a.party ∈ C
  · have := build a' (by rw [if_pos hC]; exact good.near.dummy ha ha' hC)
    rw [set_same ha'] at this
    exact ⟨y.1, this, (calm_go (.inl (by rwa [veilP_party, at_party]))).law y⟩
  have hC₂ : (renameAt z.1.fallen a p.named).party ∉ C := by rwa [at_party]
  have past : (renameAt z.1.fallen a p.named).transcript.past ≠ [] := List.ne_nil_of_length_pos (by have := op₂.1; omega)
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 past)
  have table : (z.1.w.tables.lookup I).isSome := (good.near.isSome ⟨a, List.mem_of_getElem? ha, hC, at_transcript.symm ▸ hI⟩).1
  generalize Stand.names _ c p = p' at h ⊢
  refine ⟨_, build (renameAt C a' (told C (ownAt z.1.fallen (veilW C { z.1.w with runs := z.1.w.runs.set c (renameAt z.1.fallen a p.named) })
    (heard (veilP C (renameAt z.1.fallen a p.named)) r p' 0)) p').named) ?_, ?_⟩
  · rw [if_neg hC]
    refine twin_late good.sane.2 hC (good.near.twin ha ha' hC hs) op.2.1 fun i hi => (if_pos hi).trans (congrArg some ?_)
    refine streams_veil (w := { z.1.w with runs := z.1.w.runs.set c (renameAt z.1.fallen a p.named) }) hi veilP_party ?_ ?_
    · exact (sid_took (by rwa [veilP_transcript])).trans (by rw [veilP_transcript])
    · exact (if_neg (by rw [veilP_transcript, op₂.1]; nofun)).trans (by rw [veilP_own])
  · rw [law_go hC₂ (slots ▸ hs), law_go hC₂ (slots ▸ hs), drawP_old ((sid_took past).trans hI) (by exact table), PMF.pure_bind, PMF.pure_bind, staticLate,
      @late_set G _ _ _ _ _ (Bad.of C) ha']
    exact congrArg _ (funext fun ρ => calm_rest.law _)
end MoulinMajority.Adaptive.Wrap.Named
