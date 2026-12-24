import Ml87.Glaze.Moulin.Proof.Engine.RunCapFours
import Ml87.Glaze.Moulin.Proof.Engine.RunWholeOpen
-- A copy of `Moulin.Proof.Engine.RunCapCount`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {α : Type} {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G}
theorem Fours.next {p : PartyProg G α} {n m k} (h : Fours p n) (hn : Next p (.inr (m, k))) :
    (∀ got, Fours (k got) n) ∧ (m.echo = some .four → ∃ n', n = n' + 1 ∧ ∀ got, Fours (k got) n') := by
  induction h with
  | ret => cases hn
  | coin _ ih => cases hn with | coin i h => exact ih i h
  | draw _ ih => cases hn with | draw i h => exact ih i h
  | fly h h' => cases hn; exact ⟨h', fun e => (h e).elim⟩
  | four h => cases hn; exact ⟨fun g => (h g).succ, fun _ => ⟨_, rfl, h⟩⟩
def World.Spent (w : World G) (a : Run G) : Prop :=
  (∃ τ ∈ w.tags, τ.echo = .four ∧ τ.party = a.party ∧ τ.dg.rid = a.dg.rid) ∨ a.dg.1.to = none
structure World.Counted (w : World G) : Prop where
  late : ∀ τ ∈ w.tags, τ.echo = .four → τ.dg.2 ≠ []
  once : ∀ τ ∈ w.tags, ∀ τ' ∈ w.tags, τ.echo = .four → τ'.echo = .four → τ.party = τ'.party → τ.dg.rid = τ'.dg.rid → τ.dg = τ'.dg
  left : ∀ a ∈ w.runs, ∀ e (k : Got G → Steps G (Kept G)), a.wait = some (e, k) → (e = some .four → a.dg.1.to.isSome) ∧
    ∀ got, Fours (k got).run 1 ∧ (w.Spent a → Fours (k got).run 0)
theorem after_wait (w : World G) (c : ℕ) (a : Run G) (y) : ∃ b τs, (w.after μ c a y).2 =
    { w with runs := w.runs.set c b, tags := τs ++ w.tags } ∧ b.party = a.party ∧ b.dg = a.dg ∧
    (∀ e k, b.wait = some (e, k) → ∃ m, y = .inr (m, k) ∧ e = m.echo) ∧ ∀ τ ∈ τs, τ.echo = .four →
      τ.party = a.party ∧ τ.dg = a.dg ∧ ∃ m k, y = .inr (m, k) ∧ m.echo = some .four := by
  rcases y with (_ | kept) | ⟨m, k⟩
  · exact ⟨_, [], rfl, rfl, rfl, nofun, by simp⟩
  · by_cases h : μ.stops a kept
    · exact ⟨{ a with wait := none }, [], by simp only [World.after, h, if_true], rfl, rfl, nofun, by simp⟩
    · exact ⟨{ a with wait := none, kept := kept }, [⟨a.party, .final, a.dg, 0, none⟩],
        by simp only [World.after, h, if_false], rfl, rfl, nofun, by simp⟩
  · refine ⟨_, _, rfl, rfl, rfl, fun e k' h => by cases h; exact ⟨m, rfl, rfl⟩, fun τ hτ h4 => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hτ
    exact ⟨rfl, rfl, m, k, rfl, h4 ▸ (Option.filter_eq_some_iff.1 (Option.mem_toList.1 he)).1⟩
theorem rid_last {d d' : Digest G} (h : d.rid = d'.rid) : d.1 = d'.1 ∧ d.2.getLast? = d'.2.getLast? := by
  have h2 := congrArg (·.2.head?) h
  simp only [Digest.rid, Option.head?_toList] at h2
  exact ⟨(congrArg (·.1) h :), h2⟩
theorem World.Counted.after (h : w.Counted) {c : ℕ} {a : Run G} {p : PartyProg G (Option (Kept G))} {y} (hc : c < w.runs.length)
    (hs : (w.after μ c a y).2.Sane ρ) (hn : Next p y) (h1 : Fours p 1) (h0 : w.Spent a → Fours p 0)
    (hz : a.dg.2 = [] → ∀ m k, y = .inr (m, k) → m.echo ≠ some .four) : (w.after μ c a y).2.Counted := by
  obtain ⟨b, τs, e, hb1, hb2, hb3, hτ⟩ := after_wait (μ := μ) w c a y
  rw [e] at hs ⊢
  have new (τ) (hm : τ ∈ τs) (h4 : τ.echo = .four) : a.dg.2 ≠ [] ∧ ¬ w.Spent a := by
    obtain ⟨-, -, m, k, rfl, hm⟩ := hτ τ hm h4
    exact ⟨fun hd => hz hd m k rfl hm, fun hS => by obtain ⟨_, h, -⟩ := ((h0 hS).next hn).2 hm; cases h⟩
  refine ⟨fun τ hm h4 => ?_, fun τ hm τ' hm' h4 h4' e1 e2 => ?_, fun b' hb' e' k hw => ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · rw [(hτ τ hm h4).2.1]; exact (new τ hm h4).1
    · exact h.late τ hm h4
  · rcases List.mem_append.1 hm with hm | hm <;> rcases List.mem_append.1 hm' with hm' | hm'
    · rw [(hτ τ hm h4).2.1, (hτ τ' hm' h4').2.1]
    · obtain ⟨e3, e4, -⟩ := hτ τ hm h4
      exact ((new τ hm h4).2 (.inl ⟨τ', hm', h4', e1 ▸ e3, e4 ▸ e2.symm⟩)).elim
    · obtain ⟨e3, e4, -⟩ := hτ τ' hm' h4'
      exact ((new τ' hm' h4').2 (.inl ⟨τ, hm, h4, e1.trans e3, e4 ▸ e2⟩)).elim
    · exact h.once τ hm τ' hm' h4 h4' e1 e2
  · obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb'
    by_cases hcc : c = c'
    · subst hcc
      obtain rfl : b = b' := Option.some.inj ((List.getElem?_set_self hc).symm.trans hc')
      obtain ⟨m, rfl, rfl⟩ := hb3 e' k hw
      have four (h4 : m.echo = some .four) : ¬ w.Spent a ∧ ∀ got, Fours (k got).run 0 :=
        ⟨fun hS => (by obtain ⟨_, h, -⟩ := ((h0 hS).next hn).2 h4; cases h),
          (by obtain ⟨_, h, h'⟩ := (h1.next hn).2 h4; cases h; exact h')⟩
      refine ⟨fun h4 => ?_, fun got => ⟨(h1.next hn).1 got, fun hS => ?_⟩⟩
      · rw [hb2]; exact Option.isSome_iff_ne_none.2 fun hto => (four h4).1 (.inr hto)
      · by_cases h4 : m.echo = some .four
        · exact (four h4).2 got
        · refine ((h0 ?_).next hn).1 got
          rcases hS with ⟨τ, hm, e1, e2, e3⟩ | hS
          · rcases List.mem_append.1 hm with hm | hm
            · obtain ⟨-, -, _, _, h, h'⟩ := hτ τ hm e1; cases h; exact (h4 h').elim
            · exact .inl ⟨τ, hm, e1, e2.trans hb1, hb2 ▸ e3⟩
          · exact .inr (hb2 ▸ hS)
    · have hold := h.left b' (List.mem_of_getElem? ((List.getElem?_set_ne hcc).symm.trans hc')) e' k hw
      refine ⟨hold.1, fun got => ⟨(hold.2 got).1, fun hS => (hold.2 got).2 ?_⟩⟩
      rcases hS with ⟨τ, hm, e1, e2, e3⟩ | hS
      · rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨e4, e5, -⟩ := hτ τ hm e1
          have hr := List.getLast?_eq_some_getLast (new τ hm e1).1
          exact (hcc (hs.unique (List.getElem?_set_self hc) hc' (hb1.trans (e4.symm.trans e2)) (by rw [hb2]; exact hr)
            ((rid_last (e5.symm ▸ e3 : a.dg.rid = b'.dg.rid)).2.symm.trans hr))).elim
        · exact .inl ⟨τ, hm, e1, e2, e3⟩
      · exact .inr hS
theorem World.Counted.of_runs {w' : World G} (h : w.Counted) (h1 : w'.tags = w.tags)
    (h2 : ∀ a ∈ w'.runs, a.wait.isSome → a ∈ w.runs) : w'.Counted :=
  ⟨h1 ▸ h.late, h1 ▸ h.once, fun a ha e k hw => by
    simpa only [World.Spent, h1] using h.left a (h2 a ha (by simp [hw])) e k hw⟩
variable (ρ s μ) in
def Mode.Once : Prop := ∀ c t j x, (ρ.lay t).Fits t → Fours (μ.code c (scene ρ s t) j x).run (if t.to.isSome then 1 else 0)
theorem Reach.counted (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) (h4 : μ.Once ρ s) : w.Counted := by
  induction h with
  | empty => exact ⟨nofun, nofun, nofun⟩
  | @step x w w' hw hm ih =>
    have hs := hw.sane.moves hm
    have drop {c a} : (w.drop c a).Counted := ih.of_runs rfl fun b hb hb' => by
      rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      exacts [hb, by simp at hb']
    cases hm with
    | stay => exact ih
    | refuse => exact drop
    | audit => exact drop
    | pass => exact ih.of_runs rfl fun _ h _ => h
    | four _ _ _ h => exact ih.of_runs h.frame.2.1 fun _ h' _ => h.frame.1 ▸ h'
    | @start _ j t x y hS _ hn =>
      have hp : Fours (μ.steps ρ s w.runs.length j t x).run (if t.to.isSome then 1 else 0) ∧
          ∃ o, Opens j o (μ.steps ρ s w.runs.length j t x) := by
        unfold Mode.steps
        split
        · exact ⟨h4 _ t j x (hw.ok t hS.1), _, hμ _ t j x⟩
        split
        · exact ⟨fours_member (scene ρ s t) j x (hw.ok t hS.1), _, opens_member _ j x⟩
        next hj =>
          have : t.to.isSome := by
            have := (mem_union.1 (mem_sdiff.1 hS.2.1).1).resolve_left hj
            cases ht : t.to <;> simp_all [Task.new]
          exact ⟨(if_pos this).symm ▸ fours_newcomer j _, _, opens_newcomer j _⟩
      refine World.Counted.after (w := w.push _) (ih.of_runs rfl fun a ha hw => ?_) (by simp [World.push]) hs hn ?_ ?_ ?_
      · exact (List.mem_append.1 ha).resolve_right fun h => by rw [List.mem_singleton.1 h] at hw; cases hw
      · have := hp.1; split at this; exacts [this, this.succ]
      · rintro (⟨τ, hm, e1, -, e3⟩ | hto)
        · exact (ih.late τ hm e1 (List.getLast?_eq_none_iff.1 (rid_last e3).2)).elim
        · simpa only [show t.to = none from hto, Option.isSome_none, Bool.false_eq_true, if_false] using hp.1
      · rintro - m k rfl
        obtain ⟨_, ho⟩ := hp.2
        obtain h | ⟨_, _, h, h', -⟩ := ho _ hn <;> cases h
        simp [h']
    | @reply _ c a e k r held off g w1 y ha hk hA hf hn =>
      obtain ⟨e1, e2, -⟩ := fourth_if hf
      have hl := (ih.left a (List.mem_of_getElem? ha) e k hk).2
      refine World.Counted.after (w := w1) (ih.of_runs e2 fun _ h _ => e1 ▸ h) (e1 ▸ (List.getElem?_eq_some_iff.1 ha).1) hs hn
        (hl _).1 (fun hS => (hl _).2 ?_) nofun
      rcases hS with ⟨τ, hm, e3, e4, e5⟩ | hto
      · rw [e2] at hm
        obtain ⟨e6, e7⟩ := rid_last e5
        by_cases hd : a.dg.2 = []
        · obtain ⟨b, hb, e8, -, e9⟩ := hw.sane.tags τ hm
          obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb
          have hr : b.dg.2.getLast? = some r := by
            rw [getLast?_of_suffix e9 (ih.late τ hm e3), e7]; simp [World.heard, hd]
          have := (hw.sane.nonce c' b hc' r hr).1
          rw [e8, e4, show (w1.heard μ a e r off).party = a.party from rfl, (hA.1 hd).1] at this
          cases this; cases ha.symm.trans hc'; simp [hd] at hr
        · refine .inl ⟨τ, hm, e3, e4, e5.trans ?_⟩
          obtain ⟨r', l, hl⟩ := List.exists_cons_of_ne_nil hd
          simp [Digest.rid, World.heard, hl, List.getLast?_cons_cons]
      · exact .inr hto
end Moulin.Engine
