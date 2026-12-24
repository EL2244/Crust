import MoulinUnaided.Proof.Shared.LinkWitEngine
import MoulinUnaided.Proof.Shared.LinkWitFore
open Moulin.Engine MoulinUnaided.Engine.Witness
noncomputable section
namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Engine.Witness.Enter
open _root_.Common (ofCoins)
variable {G : Setup} {F : Face G} {α β : Type} {K : After F α} {O : (z : K.Z) → K.V z} {ρ ρ' : Rules G} {s s' s₀ : Crs G}
  {w w' : World G} {z z' : K.σ} {c : ℕ} {a : Run G} {j : Party G} {t : Moulin.Engine.Task G} {y : Seen G}
theorem shown_run (r : Halt G) : shown (run a) r = shown a r := by
  rcases r with (_ | _) | _ <;> simp only [shown, sight, show (run a).dg.1.new = _ from at_new _]
theorem put_world (r : Halt G) : put (world w) c (run a) r = world (put w c a r) := by
  rcases r with (_ | _) | ⟨m, k⟩ <;> simp only [put, world, List.map_set, List.map_append]
  · rfl
  · rfl
  · congr 2
    simp only [tagged, List.map_map, show ∀ e : Echo, e.senders (run a).dg.1 = _ from fun _ => senders_at _]
    rfl
theorem get_world : (world w).runs[c]? = w.runs[c]?.map run := List.getElem?_map ..
theorem len_world : (world w).runs.length = w.runs.length := List.length_map _
theorem opens_world (h : ρ'.nb = ρ.nb) : Opens ρ' (world w) j (t.at 0) ↔ Opens ρ w j t := by
  simp only [Opens, at_ok, at_old, at_new, at_to, len_world, count_world, h]
theorem Starts.world (h : Starts ρ s j t w y w') (hn : ρ'.nb = ρ.nb)
    (hs : Opens ρ w j t → steps (scene ρ' s' (t.at 0)) j = steps (scene ρ s t) j) : Starts ρ' s' j (t.at 0) (Carry.world w) y (Carry.world w') := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, x, r, h1, h2, rfl, rfl⟩
  · exact .inl ⟨mt (opens_world hn).1 h, rfl, rfl⟩
  · refine .inr ⟨(opens_world hn).2 h, x, r, h1, hs h ▸ h2, (shown_run (a := fresh j t x) r).symm, ?_⟩
    rw [← put_world, len_world]
    simp only [Carry.world, List.map_append]
    rfl
theorem sums_world {e off} : sums (world w) (run a) e off = sums w a e off := by
  simp only [sums, show (run a).dg = dig a.dg from rfl, show (dig a.dg).1.old = _ from at_old _, seals_world]
  rfl
theorem Replies.world {r held off} (h : Replies c r held off w y w') : Replies c r held off (Carry.world w) y (Carry.world w') := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨a, ha, e, k, hw, h⟩
  · refine .inl ⟨fun b hb => ?_, rfl, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (get_world ▸ hb)
    exact h a ha
  have ht : Tests (Carry.world w) c (run a) e r ↔ Tests w c a e r := by
    simp only [Tests, len_world, show (run a).dg = dig a.dg from rfl, show (run a).party = a.party from rfl, tests_world]
    rfl
  have hn : next (Carry.world w) (run a) e r off = run (next w a e r off) := by rw [next, sums_world]; rfl
  have hg : got (Carry.world w) (run a) e r held off = got w a e r held off := by
    simp only [got, sums_world, show (run a).dg = dig a.dg from rfl, coin_world, dig_near]
    rw [show (Carry.world w).fours = w.fours.map (Prod.map dig id) from rfl, lookup_dig]
    rfl
  refine .inr ⟨run a, by rw [Option.mem_def, get_world, ha]; rfl, e, k, hw, h.imp ?_ ?_⟩
  · rintro ⟨h0, rfl, rfl⟩
    exact ⟨mt ht.1 h0, rfl, (put_world _).symm⟩
  · rintro ⟨h0, q, h1, rfl, rfl⟩
    exact ⟨ht.2 h0, q, hg ▸ h1, by rw [hn, shown_run], by rw [hn, put_world]⟩
variable (ρ s₀) in
def entered (w : World G) (c : ℕ) : Option (Outputs G) := w.runs[c]?.bind fun a =>
  if a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg then w.entry ρ s₀ a else none
def passes {T : Type} (w : World G) (c : ℕ) (y : Option T) : World G := if y.isSome then { w with passed := c :: w.passed } else w
theorem goes_gate {v y} : Goes K O ρ s s₀ (.pass c v) w z y w' z' ↔ w' = passes w c y ∧
    (entered ρ s₀ w c).elim (y = none ∧ z' = z) fun e => Walk O (K.enter v e z) (y, z') := by
  have no : Under O K.around (ofCoins (pure (none, w) : Mid F (Option F.T × World G))) z (y, w') z' ↔
      w' = passes w c y ∧ y = none ∧ z' = z := under_cpure.trans
    ⟨fun ⟨e, e'⟩ => by cases e; exact ⟨rfl, rfl, e'⟩, fun ⟨e, e', e''⟩ => by subst e'; exact ⟨congrArg _ e, e''⟩⟩
  unfold Goes entered
  rcases ha : w.runs[c]? with _ | a <;> simp only [Moulin.Engine.answer, ha]
  · exact no
  rw [Option.bind_some]
  split
  · rw [under_cmap]
    show (∃ b, Under O K.around (ofCoins ((w.entry ρ s₀ a).elim (pure none) fun e => Common.Coin.call (Top.enter v e))) z b z' ∧ _) ↔ _
    rcases w.entry ρ s₀ a with _ | e
    · exact ⟨fun ⟨b, h, e⟩ => by obtain ⟨rfl, h'⟩ := under_cpure.1 h; cases e; exact ⟨rfl, rfl, h'⟩,
        fun ⟨e, e', e''⟩ => ⟨none, under_cpure.2 ⟨rfl, e''⟩, by subst e'; exact congrArg _ e⟩⟩
    · exact ⟨fun ⟨b, h, e⟩ => by cases e; exact ⟨rfl, under_ccall.1 h⟩, fun ⟨e, h⟩ => ⟨y, under_ccall.2 h, congrArg _ e⟩⟩
  · exact no
theorem entered_world : entered ρ' s' (world w) c = (entered ρ s w c).map fun e => { e with t := e.t.at 0 } := by
  unfold entered
  rw [get_world]
  rcases w.runs[c]? with _ | a
  · rfl
  simp only [Option.map_some, Option.bind_some, leads_run, show (run a).dg = dig a.dg from rfl, tagged_world, entry_world ρ ρ' s s',
    show (run a).kept = a.kept from rfl, show (world w).passed = w.passed from rfl]
  split <;> rfl
theorem passes_world {T : Type} {y : Option T} : passes (world w) c y = world (passes w c y) := by
  unfold passes; split <;> rfl
def dropped (w : World G) (c : ℕ) : World G := (w.runs[c]?.filter (·.kept.isNone)).elim w fun a => put w c a (.inl none)
theorem goes_audit {y} (h : Goes K O ρ s s₀ (.audit c) w z y w' z') : w' = dropped w c ∧ z' = z := by
  obtain ⟨e, e'⟩ := under_cpure.1 h
  refine ⟨(congrArg Prod.snd e).trans ?_, e'⟩
  unfold dropped
  cases w.runs[c]?.filter _ <;> rfl
theorem audit_world : ∃ y, Goes K O ρ s s₀ (.audit c) (world w) z y (world (dropped w c)) z := by
  refine ⟨_, under_cpure.2 ⟨Prod.ext rfl ?_, rfl⟩⟩
  unfold dropped
  rw [get_world]
  rcases w.runs[c]? with _ | a
  · rfl
  by_cases h : a.kept.isNone
  · simp only [Option.map_some, Option.filter, show (run a).kept = a.kept from rfl, h, if_true, Option.elim_some]
    exact (put_world _).symm
  · simp only [Option.map_some, Option.filter, show (run a).kept = a.kept from rfl, h]
    rfl

theorem hops_bind {q : PartyProg G β} {f : β → PartyProg G α} {x r} (h : Enter.Hops q (.inl x)) (h' : Enter.Hops (f x) r) :
    Enter.Hops (q >>= f) r := by
  generalize e : Sum.inl x = u at h
  induction h with
  | ret a => cases e; exact h'
  | coin i _ ih => exact .coin i (ih e)
  | draw z hz _ ih => exact .draw z hz (ih e)
  | fly m k => cases e
def Once (es : List (Option Echo)) : Prop := (es.filterMap (·.map Whole.LatticeCommit.number)).Nodup
theorem first_stop {D : Scene G} {n x r} (hL : D.L.Fits D.t) (hP : Plain D.t D.L n) (hj : j ∈ D.t.old ∪ D.t.new)
    (hx : Enter.Hops (drawn j) (.inl x)) (hr : Enter.Hops (steps D j x).run r) :
    ∃ es, Stop.Obeys (j ∈ D.t.old) r es Keeps ∧ Once es ∧ (j ∈ D.t.old → ∃ l, es = l ++ [some .two, none, some .three, none]) := by
  refine ⟨_, (obeys_crew hL hP hj).hops ?_, ?_, fun ho => ⟨(List.range' 0 (n + 3)).map (echoAt D.t n j), by
    rw [show n + 7 = n + 3 + 4 by omega, ← List.range'_append_1, List.map_append]
    simp [List.range', echoAt, ho]⟩⟩
  · unfold crew
    unfold steps at hr
    split
    · rw [if_pos ‹_›] at hr
      rw [liftM_eq, run_lift_bind]
      exact hops_bind hx hr
    · rwa [if_neg ‹_›] at hr
  · rw [Once, List.filterMap_map]
    refine (List.nodup_range' ..).filterMap fun i i' b h h' => ?_
    simp only [Function.comp, echoAt] at h h'
    split_ifs at h h' <;> simp only [Option.map_some, Option.map_none, Option.mem_def, Option.some.injEq, reduceCtorEq] at h h' <;>
      first | omega | exact absurd (h.trans h'.symm) (by decide)
end MoulinUnaided.Engine.Shared.Carry
