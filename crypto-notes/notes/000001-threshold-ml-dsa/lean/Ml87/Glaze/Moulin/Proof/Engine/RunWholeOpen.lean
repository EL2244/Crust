import Ml87.Glaze.Moulin.Proof.Engine.RunInv
import Ml87.Glaze.Moulin.Proof.Engine.RunShape
-- A copy of `Moulin.Proof.Engine.RunWholeOpen`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {μ : Mode F} {w : World G}
variable (ρ s μ) in
def Mode.Opening : Prop := ∀ c t j x, Opens j True (μ.code c (scene ρ s t) j x)
structure World.Opened (w : World G) : Prop where
  kept : ∀ a ∈ w.runs, a.kept.isSome → 2 ≤ a.dg.2.length
  zero : ∀ a ∈ w.runs, ∀ e (k : Got G → Steps G (Kept G)), a.wait = some (e, k) → a.dg.2 = [] →
    e = none ∧ Second a.party (a.party ∈ a.dg.1.old) a.first fun g => (k g).run
  one : ∀ a ∈ w.runs, ∀ e (k : Got G → Steps G (Kept G)), a.wait = some (e, k) → a.dg.2.length = 1 → e = some .one
  late : ∀ a ∈ w.runs, 2 ≤ a.dg.2.length → w.Tests a.party .one (a.dg.1, a.dg.2.getLast?.toList)
  tag : ∀ τ ∈ w.tags, τ.echo = .one → ∀ r, τ.dg.2 = [r] → τ.party ∈ τ.dg.1.old → ∃ (c : ℕ) (b : Run G),
    w.runs[c]? = some b ∧ b.party = τ.party ∧ b.dg.1 = τ.dg.1 ∧ b.dg.2.getLast? = some r ∧
    ∀ e, r.body.ring (.line (.ua τ.party e)) = b.first (.line (.ua τ.party e))

theorem nearTagged_of_suffix {w w' : World G} (h : w.tags <:+ w'.tags) {e d} (ht : w.NearTagged e d) : w'.NearTagged e d :=
  ht.mono h.subset
theorem tests_of_suffix {w w' : World G} (h : w.tags <:+ w'.tags) {i e d} (ht : w.Tests i e d) : w'.Tests i e d :=
  ht.mono h.subset
theorem getLast?_of_suffix {α} {l l' : List α} (h : l <:+ l') (hn : l ≠ []) : l'.getLast? = l.getLast? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getLast?_append_of_ne_nil _ hn
theorem World.Opened.of_eq {w' : World G} (h : w.Opened) (h1 : w'.runs = w.runs) (h2 : w'.tags = w.tags) : w'.Opened := by
  refine ⟨fun a ha => h.kept a (h1 ▸ ha), fun a ha => h.zero a (h1 ▸ ha), fun a ha => h.one a (h1 ▸ ha),
    fun a ha hl => (World.tests_of_tags h2).2 (h.late a (h1 ▸ ha) hl), fun τ hτ he r hr ho => ?_⟩
  obtain ⟨c, b, hb, hb'⟩ := h.tag τ (h2 ▸ hτ) he r hr ho
  exact ⟨c, b, h1 ▸ hb, hb'⟩
theorem opened_empty : (World.empty (G := G)).Opened := ⟨by simp [World.empty], by simp [World.empty],
  by simp [World.empty], by simp [World.empty], by simp [World.empty]⟩
theorem World.Opened.set (h : w.Opened) {c : ℕ} {a b : Run G} {τ : List (Tag G)} (ha : w.runs[c]? = some a)
    (hab : a.dg.2 ≠ [] → b.party = a.party ∧ b.dg.1 = a.dg.1 ∧ a.dg.2 <:+ b.dg.2 ∧ b.first = a.first)
    (hk : b.kept.isSome → 2 ≤ b.dg.2.length)
    (hz : ∀ e (k : Got G → Steps G (Kept G)), b.wait = some (e, k) → b.dg.2 = [] → e = none ∧ Second b.party (b.party ∈ b.dg.1.old) b.first fun g => (k g).run)
    (ho : ∀ e (k : Got G → Steps G (Kept G)), b.wait = some (e, k) → b.dg.2.length = 1 → e = some .one)
    (hl : 2 ≤ b.dg.2.length → ({ w with runs := w.runs.set c b, tags := τ ++ w.tags } : World G).Tests b.party .one (b.dg.1, b.dg.2.getLast?.toList))
    (hτ : ∀ τ' ∈ τ, τ'.echo = .one → ∀ r, τ'.dg.2 = [r] → τ'.party ∈ τ'.dg.1.old →
      b.party = τ'.party ∧ b.dg.1 = τ'.dg.1 ∧ b.dg.2.getLast? = some r ∧ ∀ e, r.body.ring (.line (.ua τ'.party e)) = b.first (.line (.ua τ'.party e))) :
    World.Opened { w with runs := w.runs.set c b, tags := τ ++ w.tags } := by
  have hc := (List.getElem?_eq_some_iff.1 ha).1
  have suf : w.tags <:+ τ ++ w.tags := List.suffix_append _ _
  refine ⟨fun a' h' => ?_, fun a' h' => ?_, fun a' h' => ?_, fun a' h' hl' => ?_, fun τ' h' he r hr ho' => ?_⟩
  · obtain h' | rfl := List.mem_or_eq_of_mem_set h'
    · exact h.kept _ h'
    · exact hk
  · obtain h' | rfl := List.mem_or_eq_of_mem_set h'
    · exact h.zero _ h'
    · exact hz
  · obtain h' | rfl := List.mem_or_eq_of_mem_set h'
    · exact h.one _ h'
    · exact ho
  · obtain h' | rfl := List.mem_or_eq_of_mem_set h'
    · exact tests_of_suffix (w' := { w with runs := w.runs.set c b, tags := τ ++ w.tags }) suf (h.late _ h' hl')
    · exact hl hl'
  · obtain h' | h' := List.mem_append.1 h'
    · exact ⟨c, b, List.getElem?_set_self hc, hτ τ' h' he r hr ho'⟩
    · obtain ⟨c', b', hb', h1, h2, h3, h4⟩ := h.tag τ' h' he r hr ho'
      by_cases e : c = c'
      · subst e; obtain rfl := Option.some.inj (ha.symm.trans hb')
        have hn : a.dg.2 ≠ [] := fun hn => by simp [hn] at h3
        obtain ⟨e1, e2, e3, e4⟩ := hab hn
        exact ⟨c, b, List.getElem?_set_self hc, e1.trans h1, e2.trans h2,
          (getLast?_of_suffix e3 hn).trans h3, fun e => (h4 e).trans (congrFun e4 _).symm⟩
      · exact ⟨c', b', (List.getElem?_set_ne e).trans hb', h1, h2, h3, h4⟩
theorem World.Opened.drop (h : w.Opened) {c : ℕ} {a : Run G} (ha : w.runs[c]? = some a) : (w.drop c a).Opened := by
  have := h.set (τ := []) (b := { a with wait := none }) ha (fun _ => ⟨rfl, rfl, List.suffix_refl _, rfl⟩) (h.kept a (List.mem_of_getElem? ha))
    (fun _ _ e => by simp at e) (fun _ _ e => by simp at e)
    (fun hl => tests_of_suffix (List.suffix_refl _) (h.late a (List.mem_of_getElem? ha) hl)) (by simp)
  exact this
theorem World.Opened.push (h : w.Opened) (j : Party G) (t : Task G) (x : FirstDraws G) : (w.push (.fresh j t x)).Opened := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha hl => ?_, fun τ hτ he r hr ho => ?_⟩
  · obtain ha | ha := List.mem_append.1 ha
    · exact h.kept a ha
    · rw [List.mem_singleton.1 ha]; simp [Run.fresh]
  · obtain ha | ha := List.mem_append.1 ha
    · exact h.zero a ha
    · rw [List.mem_singleton.1 ha]; simp [Run.fresh]
  · obtain ha | ha := List.mem_append.1 ha
    · exact h.one a ha
    · rw [List.mem_singleton.1 ha]; simp [Run.fresh]
  · obtain ha | ha := List.mem_append.1 ha
    · exact h.late a ha hl
    · rw [List.mem_singleton.1 ha] at hl; simp [Run.fresh] at hl
  · obtain ⟨c, b, hb, hb'⟩ := h.tag τ hτ he r hr ho
    exact ⟨c, b, by simp only [World.push]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1, hb], hb'⟩
theorem Opens.weaken {α} {j : Party G} {own own' : Prop} {p : Steps G α} (h : Opens j own p) (hi : own' → own) : Opens j own' p := by
  intro y hy
  rcases h y hy with h | ⟨m, k, e, he, h2⟩
  · exact .inl h
  · exact .inr ⟨m, k, e, he, fun got y hy => (h2 got y hy).imp id fun ⟨m', k', e', he', ht⟩ => ⟨m', k', e', he', fun ho => ht (hi ho)⟩⟩
theorem mem_of_head {P : Finset (Party G)} {j : Party G} (h : (honest P).head? = some j) : j ∈ P \ G.C := by
  have := List.mem_of_mem_head? h
  simpa [honest] using this
theorem opens_steps (hμ : μ.Opening ρ s) (c : ℕ) (j : Party G) (t : Task G) (x : FirstDraws G) :
    Opens j (j ∈ t.old) (μ.steps ρ s c j t x) := by
  unfold Mode.steps
  split_ifs with h1 h2
  · exact (hμ c t j x).weaken fun _ => trivial
  · exact (opens_member _ j x).weaken fun _ => trivial
  · exact (opens_newcomer j _).weaken fun h => absurd h h2
theorem World.Opened.moves (h : w.Opened) (hs : w.Sane ρ) (hμ : μ.Opening ρ s) {x : Move F} {w' : World G}
    (hm : Moves ρ s μ x w w') : w'.Opened := by
  cases hm with
  | stay => exact h
  | @start _ j t x y hS _ hy =>
    have h1 := h.push j t x
    have ha0 : (w.push (.fresh j t x)).runs[w.runs.length]? = some (.fresh j t x) := by simp [World.push]
    rcases opens_steps hμ _ j t x y hy with rfl | ⟨m, k, rfl, he, h2⟩
    · exact h1.set (τ := []) ha0 (fun hn => absurd rfl hn) (by simp [Run.fresh]) (fun _ _ e => by simp at e)
        (fun _ _ e => by simp at e) (fun hl => by simp [Run.fresh] at hl) (by simp)
    · have ht : (m.echo.filter ((Run.fresh j t x).party ∈ ·.senders (Run.fresh j t x).dg.1)).toList.map
          (fun e => (⟨(Run.fresh j t x).party, e, (Run.fresh j t x).dg, m.dealing, m.coin⟩ : Tag G)) = [] := by simp [he]
      show World.Opened { w.push (.fresh j t x) with runs := _, tags := _ ++ _ }
      rw [ht]
      refine h1.set ha0 (fun hn => absurd rfl hn) (by simp [Run.fresh]) (fun e k hw _ => ?_) (fun _ _ _ e => by simp [Run.fresh] at e)
        (fun hl => by simp [Run.fresh] at hl) (by simp)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
      exact ⟨he, h2⟩
  | @reply _ c a e k r held off g v y ha hw hA h4 hy =>
    obtain ⟨hv1, hv2, -, -⟩ := fourth_if h4
    have hv : v.Opened := h.of_eq hv1 hv2
    have hva : v.runs[c]? = some a := hv1 ▸ ha
    have ham : a ∈ w.runs := List.mem_of_getElem? ha
    have hk0 : a.kept = none := by
      cases hk : a.kept with
      | none => rfl
      | some _ => have := hs.kept a ham (by simp [hk]); rw [hw] at this; cases this
    by_cases h0 : a.dg.2 = []
    · obtain ⟨he0, hsec⟩ := h.zero a ham e k hw h0
      rcases hsec (v.got μ a e r held off g) y hy with rfl | ⟨m', k', rfl, he1, ht⟩
      · dsimp only [World.after]
        refine hv.set hva (fun hn => absurd h0 hn) (fun hk => by simp [World.heard, hk0] at hk) (fun _ _ e => by simp at e)
          (fun _ _ e => by simp at e) (fun hl => by simp [World.heard, h0] at hl) (by simp)
      · dsimp only [World.after]
        refine hv.set hva (fun hn => absurd h0 hn) (fun hk => by simp [World.heard, hk0] at hk)
          (fun _ _ _ e => by simp [World.heard] at e) (fun e' k'' hw' _ => ?_) (fun hl => by simp [World.heard, h0] at hl) ?_
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hw'); exact he1
        · intro τ' hτ' _ r' hr' ho'
          obtain ⟨e2, -, rfl⟩ := List.mem_map.1 hτ'
          have hr'' : r :: a.dg.2 = [r'] := hr'
          rw [h0] at hr''
          obtain rfl : r = r' := (List.cons.inj hr'').1
          refine ⟨rfl, rfl, ?_, fun i => ?_⟩
          · show (r :: a.dg.2).getLast? = some r; rw [h0]; rfl
          · show r.body.ring _ = (if r :: a.dg.2 = [] then m'.body.ring else a.first) _
            rw [if_neg (List.cons_ne_nil _ _)]; exact ht ho' i
    · obtain ⟨b, τ, e', hbs, hbd, -, -, -, hbf, -, hτ⟩ := after_spec μ v c (v.heard μ a e r off) y
      rw [e']
      have hd : (v.heard μ a e r off).dg = (a.dg.1, r :: a.dg.2) := rfl
      refine hv.set hva (fun _ => ⟨hbs, by rw [hbd]; rfl, by rw [hbd]; exact List.suffix_cons _ _, hbf (by simp [hd])⟩) ?_ ?_ ?_ ?_ ?_
      · intro _; rw [hbd, hd]; simp only [List.length_cons]
        have := List.length_pos_of_ne_nil h0; omega
      · intro _ _ _ hb0; rw [hbd, hd] at hb0; simp at hb0
      · intro _ _ _ hb1; rw [hbd, hd] at hb1; simp only [List.length_cons] at hb1
        exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h0
      · intro _
        rw [hbd, hbs, hd]; simp only [List.getLast?_cons_of_ne_nil h0]
        refine tests_of_suffix (w := v) (List.suffix_append _ _) ?_
        by_cases h1 : a.dg.2.length = 1
        · obtain ⟨r1, hr1⟩ := List.length_eq_one_iff.1 h1
          have he := h.one a ham e k hw h1
          have hwt : w.Tests a.party .one a.dg := hA.2 .one (by rw [he]; rfl)
          have : (a.dg.1, a.dg.2.getLast?.toList) = a.dg := Prod.ext rfl (by simp [hr1])
          rw [this]
          exact tests_of_suffix (by rw [hv2]) hwt
        · have h2 : 2 ≤ a.dg.2.length := by have := List.length_pos_of_ne_nil h0; omega
          exact tests_of_suffix (by rw [hv2]) (h.late a ham h2)
      · intro τ' hτ' _ r' hr' _
        obtain ⟨-, e3⟩ := hτ τ' hτ'
        rw [e3, hd] at hr'; simp only at hr'
        exact absurd (List.cons.inj hr').2 h0
  | refuse ha _ | audit ha _ => exact h.drop ha
  | four _ _ _ h4 => exact h.of_eq h4.frame.1 h4.frame.2.1
  | pass => exact h.of_eq rfl rfl
theorem Reach.opened (h : Reach ρ s μ w) (hμ : μ.Opening ρ s) : w.Opened := by
  induction h with
  | empty => exact opened_empty
  | step hr hm ih => exact ih.moves hr.sane hμ hm
end Moulin.Engine
