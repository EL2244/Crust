import MoulinMajority.Sealed.Adaptive.Late.Proof.Sane
import MoulinMajority.Adaptive.Proof.More
/-! # Growth of the state up to late names -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More.Late
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {w' w'' : World G} {a b : PrepRun G} {c k : ℕ} {x : Act G}

/-- No late name can come to the run. -/
def Firm (a : PrepRun G) : Prop := 2 ≤ a.transcript.past.length ∨ a.transcript.task matches .batch .. ∨ a.wait = none
/-- The state grows, where a run that is not firm may change its names for parties of P and the deal in its log. -/
structure Swells (P : Finset (Party G)) (w w' : World G) : Prop where
  tables : w.tables <:+ w'.tables
  passed : w.committed <+: w'.committed
  runs : ∀ (c : ℕ) (a : PrepRun G), w.runs[c]? = some a → ∃ b : PrepRun G, w'.runs[c]? = some b ∧ b.party = a.party ∧
    b.transcript.task = a.transcript.task ∧ a.transcript.past <:+ b.transcript.past ∧ a.log.map (·.1) <:+ b.log.map (·.1) ∧
    (a.transcript.past ≠ [] → ∀ i ∉ P, b.own.1.named i = a.own.1.named i) ∧
    (Firm a → a.log <:+ b.log ∧ (a.transcript.past ≠ [] → b.own.1.named = a.own.1.named)) ∧
    (2 ≤ a.transcript.past.length → (a.transcript.task.slots = 0 → b.own.1.received = a.own.1.received) ∧ b.own.2 = a.own.2) ∧ (a.wait = none → b = a)
  held : ∀ (c : ℕ) (a b : PrepRun G), w.runs[c]? = some a → w'.runs[c]? = some b → a.transcript.task.slots ≠ 0 → ∀ d j x,
    x < Packed.place a.transcript.task d (a.transcript.past.length + 1) ∨ Packed.place a.transcript.task d 11 ≤ x → b.own.1.received d j x = a.own.1.received d j x
theorem Swells.of (h : w.Grows w') : Swells P w w' :=
  ⟨h.tables, h.passed, fun c a ha => let ⟨b, hb, b1, b2, b3, b4, b5, b6, _, b8⟩ := h.runs c a ha
    ⟨b, hb, b1, b2, b3, b4.map _, fun e i _ => congrFun (b5 e) i, fun _ => ⟨b4, b5⟩, b6, b8⟩, h.held⟩
theorem Swells.refl (w : World G) : Swells P w w := letI := Bad.of P; .of (.refl w)
theorem Swells.trans (h : Swells P w w') (h' : Swells P w' w'') : Swells P w w'' := by
  let _ := Bad.of P
  refine ⟨h.tables.trans h'.tables, h.passed.trans h'.passed, fun c a ha => ?_, fun c a e ha he hk d j x hx => ?_⟩
  swap
  · obtain ⟨b, hb, -, b2, b3, -⟩ := h.runs c a ha
    refine (h'.held c b e hb he (b2 ▸ hk) d j x ?_).trans (h.held c a b ha hb hk d j x hx)
    rw [b2]; exact hx.imp_left fun l => l.trans_le (Packed.place_le_of (Nat.succ_le_succ b3.length_le))
  obtain ⟨b, hb, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h.runs c a ha
  obtain ⟨d, hd, d1, d2, d3, d4, d5, d6, d7, d8⟩ := h'.runs c b hb
  have ne (e : a.transcript.past ≠ []) : b.transcript.past ≠ [] := fun e' => e (List.eq_nil_of_suffix_nil (e' ▸ b3))
  refine ⟨d, hd, d1.trans b1, d2.trans b2, b3.trans d3, b4.trans d4, fun e i hi => (d5 (ne e) i hi).trans (b5 e i hi), fun f => ?_, fun e => ?_, fun e => ?_⟩
  · have f' : Firm b := by
      rcases f with f | f | f
      exacts [.inl (f.trans b3.length_le), .inr (.inl (by rw [b2]; exact f)), .inr (.inr (by rw [b8 f]; exact f))]
    exact ⟨(b6 f).1.trans (d6 f').1, fun e => ((d6 f').2 (ne e)).trans ((b6 f).2 e)⟩
  · have := d7 (e.trans b3.length_le); exact ⟨fun hk => (this.1 (b2 ▸ hk)).trans ((b7 e).1 hk), this.2.trans (b7 e).2⟩
  · obtain rfl := b8 e; exact d8 e
theorem Swells.handed (h : Swells P w w') (ha : w.runs[c]? = some a) (hb : w'.runs[c]? = some b)
    (hn : (if a.transcript.task.slots = 0 then 2 else 10) ≤ a.transcript.past.length) : b.own.1.received = a.own.1.received := by
  let _ := Bad.of P
  by_cases hk : a.transcript.task.slots = 0
  · obtain ⟨b', hb', -, -, -, -, -, -, b6, -⟩ := h.runs c a ha
    cases hb.symm.trans hb'
    exact (b6 (by rwa [if_pos hk] at hn)).1 hk
  · rw [if_neg hk] at hn
    funext d j x
    exact h.held c a b ha hb hk d j x (by rw [Packed.place_high (by omega)]; omega)
theorem Firm.same [Bad] (f : Firm a) (r : Late.Renames a b) : b = a :=
  r.eq_of (by rcases f with f | f | f; exacts [.inl (by omega), .inr (.inr f), .inr (.inl f)])
/-- The late names are such a growth, with the streams of P named. -/
theorem swells_late (sub : z.fallen ⊆ P) : Swells P (cold P z) (cold P (z.late x)) := by
  let _ := Bad.of z.fallen
  have get (c : ℕ) : (cold P (z.late x)).runs[c]? = z.w.runs[c]?.map fun a => z.w.freeze z.fallen P (lateRun Task.plan (naming x) c a) := by
    rw [cold, frozen_runs, List.getElem?_map, late_fallen, late_w, late_get, Option.map_map]
    refine congrArg (Option.map · _) (funext fun a => ?_)
    simp only [comp, World.freeze, own_late]
  refine ⟨(late_w_tables (z := z) (x := x)).symm ▸ List.suffix_rfl, (late_w_committed (z := z) (x := x)).symm ▸ List.prefix_rfl,
    fun c a h => ?_, fun c a b ha hb => ?_⟩
  swap
  · rw [frozen_runs, List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    rw [get, ha] at hb
    cases hb
    exact fun _ d j y _ => congrFun₃ (lateRun_renames (ρ := Task.plan) (x := naming x) (a := a) c).received d j y
  rw [frozen_runs, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨a, h, rfl⟩ := h
  have r := lateRun_renames (ρ := Task.plan) (x := naming x) (a := a) c
  refine ⟨z.w.freeze z.fallen P (lateRun Task.plan (naming x) c a), by rw [get, h]; rfl, ?_⟩
  generalize lateRun Task.plan (naming x) c a = b at r
  refine ⟨r.party, congrArg (·.task) r.transcript, by show _ <:+ b.transcript.past; rw [r.transcript]; exact List.suffix_rfl,
    by show _ <:+ b.log.map _; rw [r.steps]; exact List.suffix_rfl, fun _ i hi => ?_, fun f => ?_, fun _ => ⟨fun _ => r.received, r.dither⟩, fun e => ?_⟩
  · have e := r.honest i (by rw [corrupt_of]; exact fun q => hi (sub q))
    simp only [World.freeze, World.own, r.party, r.transcript, e]
  · obtain rfl := Firm.same (a := a) f r
    exact ⟨List.suffix_rfl, fun _ => rfl⟩
  · rw [Firm.same (a := a) (.inr (.inr e)) r]

section
variable [Bad] {ρ : Task G → Plan}
/-- The messages of a key run up to its deal. -/
theorem young_log (f : w.FineF ρ c a) (len : a.transcript.past.length < 2) (nb : ¬ a.transcript.task matches .batch ..) : ∀ y ∈ a.log, y.1 = {} ∨
    a.transcript.past ≠ [] ∧ y.1 = { body := fun o => { deal := fun b => (ρ a.transcript.task).entry a.transcript.task a.party o b } } := by
  obtain ⟨i, ⟨t, past⟩, own, log, wait, res⟩ := a
  have k : t.slots = 0 := by cases t <;> first | rfl | exact absurd rfl nb
  have s := f.sent
  intro y m
  have m' : y.1 ∈ log.reverse.map (·.1) := List.mem_map_of_mem (List.mem_reverse.2 m)
  rw [s] at m'
  rcases past with _ | ⟨r, _ | ⟨r', past⟩⟩
  · simp only [steps, Plan.party, Transcript.gots, exchange, bind, PartySteps.bind, List.reverse_nil, List.map_nil, PartySteps.sent] at m'
    exact .inl (List.mem_singleton.1 m')
  · simp only [steps, Plan.party, Transcript.gots, exchange, bind, PartySteps.bind, k, List.reverse_singleton, List.map_singleton, PartySteps.sent,
      ne_eq, not_true, if_false] at m'
    exact (List.mem_pair.1 m').imp_right fun e => ⟨nofun, e⟩
  · simp at len
/-- What explains a later state explains an earlier one. -/
theorem seen_redo_back (hG : G.Ok) (hw : w.TidyF ρ) (hn : (w'.tables.map (·.1)).Nodup) (gr : Swells G.corrupt w w')
    (h : (redo w' ω').Seen) (h₀ : (redo w ω).Seen) (h₁ : (redo w' ω).Seen) : (redo w ω').Seen := by
  intro a' ha' y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  rw [redoRun_log] at hy
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨b, hb, s1, s2, s3, s4, s5, firm, s6, s8⟩ := gr.runs c a hc
  have index (hp : a.transcript.past ≠ []) : ∃ k, w.index a.transcript = some k ∧ w'.index b.transcript = some k :=
    let ⟨k, hk⟩ := index_of hw ha hp; ⟨k, hk, (index_rid (sid_of_suffix s2 s3 hp)).trans (index_suffix gr.tables hk)⟩
  by_cases f : Firm a
  swap
  · simp only [Firm, not_or, not_le] at f
    rw [h₀ (redoRun w ω a) (List.mem_map_of_mem ha) y (by rw [redoRun_log]; exact hy)]
    rcases young_log (hw.runs c a hc) f.1 f.2.1 y hy with e | ⟨hp, e⟩
    · rw [e]
    obtain ⟨k, hk, hk'⟩ := index hp
    obtain ⟨y', hy', e'⟩ := List.mem_map.1 (s4.subset (List.mem_map_of_mem hy))
    have u := (h₁ (redoRun w' ω b) (List.mem_map_of_mem (List.mem_of_getElem? hb)) y' (by rw [redoRun_log]; exact hy')).symm.trans
      (h (redoRun w' ω' b) (List.mem_map_of_mem (List.mem_of_getElem? hb)) y' (by rw [redoRun_log]; exact hy'))
    rw [show y'.1 = y.1 from e', e] at u
    rw [e]
    have add (d i) := entry_added (ρ a.transcript.task) a.transcript.task a.party ((redo w ω).own (redoRun w ω a)) ((redo w ω').own (redoRun w ω' a))
      ((redo w' ω).own (redoRun w' ω b)) ((redo w' ω').own (redoRun w' ω' b)) d i fun q => by
        rw [own_redo hn hk', own_redo hn hk', own_redo hw.tables hk, own_redo hw.tables hk]
        by_cases hq : q ∈ G.corrupt
        · simp only [if_pos hq, sub_self, add_zero]
        · simp only [if_neg hq, s5 hp q hq, s1]
          cases a.own.1.named q <;> simp
    generalize (redo w ω).own (redoRun w ω a) = o₁ at add ⊢
    generalize (redo w ω').own (redoRun w ω' a) = o₂ at add ⊢
    generalize (redo w' ω).own (redoRun w' ω b) = o₃ at add u
    generalize (redo w' ω').own (redoRun w' ω' b) = o₄ at add u
    have v (d i) := congrFun₂ (congrArg Message.deal u) d i
    refine congrArg (fun dl => ({ deal := dl } : Message G)) (funext₂ fun d i => ?_)
    dsimp only at v
    rw [add, v, sub_self, add_zero]
  obtain ⟨s4, s5⟩ := firm f
  rw [h (redoRun w' ω' b) (List.mem_map_of_mem (List.mem_of_getElem? hb)) y (by rw [redoRun_log]; exact s4.subset hy)]
  obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
  have lp := (Fallen.log_flight hw hc hn').1
  rcases Nat.eq_zero_or_pos n with n0 | n1
  · subst n0
    exact Fallen.body_sight hG hw hc hn' (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) fun _ d x hx => absurd hx (by simp)
  have hp : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨k, hk, hk'⟩ := index hp
  rw [own_redo hn hk', own_redo hw.tables hk]
  refine Fallen.body_sight hG hw hc hn' (fun _ => ?_) (fun n2 => ⟨?_, fun h0 => (s6 (by omega)).1 h0⟩) fun h0 d x hx => ?_
  · simp only [s1, s5 hp]
  · have two : 2 ≤ a.transcript.past.length := by omega
    simp only [Drawn, s1, s2, two, two.trans s3.length_le, (s6 two).2]
  · exact gr.held c a b hc hb h0 d _ x (.inl (hx.trans_le (Packed.place_le_of (by omega))))
end
/-- The right draws explain each earlier state. -/
theorem seen_back (goal : Goal g P j ω ω' tot zf nf lf) (h : z.Sane) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : Swells P (cold P z) (cold P zf)) :
    @World.Seen (Bad.of z.fallen) G (redo z.w ω') := by
  have own {z : Stand G} (h : z.Sane) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) : @World.Seen (Bad.of P) G (redo (cold P z) ω) := by
    rw [← frozen_redo h.toTidy fed fun _ _ _ _ => rfl, fed]
    exact World.Seen.frozen sub h.seen
  have e := @seen_redo_back G ω ω' _ (cold P zf) (Bad.of P) _ (goal.fit.ok (goal.bears.mono (subset_insert _ _))) (World.TidyF.frozen sub h.tidy)
    (@World.TidyF.tables G (Bad.of _) _ zf.w goal.inv.sane.tidy) (by rw [corrupt_of]; exact gr) goal.pact.seen (own h sub fed)
    (own goal.inv.sane goal.inv.sub goal.inv.fed.redo)
  rw [← frozen_redo h.toTidy fed goal.pact.rows] at e
  intro a ha y hy
  rw [← frozen_own sub]
  exact e _ (List.mem_map_of_mem ha) y hy
/-- A run that has ended before its commit echo holds the same on both sides. -/
theorem own_ended (goal : Goal g P j ω ω' tot zf nf lf) (h : z.Tidy) (_sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : Swells P (cold P z) (cold P zf))
    (ha : a ∈ z.w.runs) (idle : a.wait = none) (early : ¬ a.Locked) :
    @World.own (Bad.of z.fallen) G (redo z.w ω') (redoRun z.w ω' a) = @World.own (Bad.of z.fallen) G z.w a := by
  by_cases hp : a.party ∈ P
  · exact own_fixed goal.pact h fed ha hp
  by_cases hq : a.transcript.past = []
  · exact @own_redo_new G _ _ _ (Bad.of z.fallen) hq
  obtain ⟨k, hk⟩ := @index_of G _ _ (Bad.of z.fallen) _ h.tidy ha hq
  by_cases same : ω' k = ω k
  · let _ := Bad.of z.fallen
    have e := own_redo (ω := ω) h.tidy.tables hk
    rw [fed, redoRun_fed fed ha] at e
    rw [own_redo h.tidy.tables hk, e, same]
  obtain ⟨a₀, h₀, i₀, r₀, -⟩ := goal.pact.passed k same
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 r₀
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨b, hb, -, -, -, -, -, -, -, s8⟩ := gr.runs c (z.w.freeze z.fallen P a) (by rw [frozen_runs, List.getElem?_map, hc]; rfl)
  obtain rfl := s8 idle
  let _ := Bad.of P
  have m := Fallen.mate_under (goal.fit.ok (goal.bears.mono (subset_insert _ _))) (World.TidyF.frozen goal.inv.sub goal.inv.sane.tidy)
    (a := zf.w.freeze zf.fallen P a₀) (List.mem_map_of_mem h₀) hκ (List.mem_of_getElem? hb) (by rwa [corrupt_of])
    (Transcript.rid_isSome.2 hq) (sid_of_index (w := zf.w) i₀ (index_suffix (w := cold P z) (w' := cold P zf) gr.tables hk))
  exact absurd m.2.locked early
end MoulinMajority.Adaptive.More.Late
