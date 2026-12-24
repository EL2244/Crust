import Moulin.Proof.Majority.Roster.FlatWorldReply
import Moulin.Proof.Majority.Roster.FlatWorldStep
import MoulinUnaided.Proof.Whole.Flat.WorldPart
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Sides
open Classical Finset Function
open Moulin.Engine.Maj.Sides (renum Aim Renames Ren on_some on_other forall₂_get forall₂_set forall₂_set_left Twin)
variable {G : Setup} {F : Face G} {β γ : Type}

variable {f : Moulin.Engine.Task G → Option (Moulin.Engine.Task G)} {w w' : World G} {c : ℕ} {a : Run G} {y' : Moulin.Engine.Task G}
theorem Part.at (h : Part f w w') (e : w.runs[c]? = some a) (hf : f a.dg.1 = some y') : w'.runs[c]? = some (retask a y') := by
  obtain ⟨b, hb, x⟩ := forall₂_get h.runs e
  rw [hf] at x
  exact hb.trans (congrArg some x)
theorem on_set (e : w.runs[c]? = some a) {b : Run G} (hb : b.dg.1 = a.dg.1) (i : ℕ) :
    (∃ x ∈ (w.runs.set c b)[i]?, (f x.dg.1).isSome) ↔ ∃ x ∈ w.runs[i]?, (f x.dg.1).isSome := by
  by_cases x : c = i
  · subst x; simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, e, hb]
  · simp [List.getElem?_set_ne x]
variable {aim : Aim G} {t : Bool → World G} {s : Bool}
theorem Rel.sides {w₁ w₂ : World G} (runs : ∀ a ∈ w₁.runs, (aim a.dg.1).isSome) (tags : ∀ τ ∈ w₁.tags, (aim τ.dg.1).isSome)
    (kept : ∀ a ∈ w₁.runs, a.kept.isSome → a.dg.2 ≠ []) (passed : ∀ c ∈ w₁.passed, c < w₁.runs.length) (own : Part (aim.on s) w₁ w₂)
    (other : ∀ s' ≠ s, Part (aim.on s') w₁ (t s')) : Rel aim w₁ (update t s w₂) :=
  ⟨runs, tags, kept, passed, fun s' => by
    by_cases e : s' = s
    exacts [by subst e; rwa [update_self], by rw [update_of_ne e]; exact other s' e]⟩
theorem Rel.still (h : Rel aim w t) (s) : Rel aim w (update t s (t s)) := by rwa [update_eq_self]
variable (h : Rel aim w t) (e : w.runs[c]? = some a) (ha : aim a.dg.1 = some (s, y'))
include h e ha
theorem Rel.run : (t s).runs[c]? = some (retask a y') := (h.part s).at e (on_some.2 ha)
theorem Rel.put {b : Run G} (hb : b.dg.1 = a.dg.1) (hk : b.kept.isSome → b.dg.2 ≠ []) (l : List (Tag G)) (hl : ∀ τ ∈ l, τ.dg.1 = a.dg.1) :
    Rel aim { w with runs := w.runs.set c b, tags := l ++ w.tags } (update t s { t s with
      runs := (t s).runs.set c (retask b y'), tags := l.map (fun τ => { τ with dg := (y', τ.dg.2) }) ++ (t s).tags }) := by
  refine Rel.sides (fun x hx => ?_) (fun τ hτ => ?_) (fun x hx => ?_) (by simpa using h.passed) ⟨?_, ?_, fun i => ?_⟩
    fun s' ne => ⟨?_, ?_, fun i => ?_⟩
  · rcases List.mem_or_eq_of_mem_set hx with x | rfl
    exacts [h.runs _ x, by simp [hb, ha]]
  · rcases List.mem_append.1 hτ with x | x
    exacts [by simp [hl τ x, ha], h.tags _ x]
  · rcases List.mem_or_eq_of_mem_set hx with x | rfl
    exacts [h.kept _ x, hk]
  · exact forall₂_set (h.part s).runs c (by rw [hb, on_some.2 ha]; rfl)
  · simp only [List.filterMap_append, (h.part s).tags]
    congr 1
    rw [← List.filterMap_eq_map]
    exact List.filterMap_congr fun τ x => by simp [hl τ x, on_some.2 ha]
  · rw [on_set e hb]; exact (h.part s).passed i
  · exact forall₂_set_left (h.part s').runs e fun x => by rw [hb, on_other ha ne]; exact id
  · simp only [List.filterMap_append, (h.part s').tags]
    rw [(List.filterMap_eq_nil_iff (l := l)).2 fun τ x => by simp [hl τ x, on_other ha ne]]; rfl
  · rw [on_set e hb]; exact (h.part s').passed i
omit h ha in
theorem heads_set {b : Run G} (hb : b.dg.1 = a.dg.1) (hs : b.party = a.party) {w₁ : World G} (x : w₁.runs = w.runs.set c b) :
    heads w₁ = heads w := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [heads, heads, x, List.map_set, hb, hs]
  exact List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_set]; split <;> simp_all
omit h e ha in
theorem twin_advance (x : Bool) (p : PartyProg G β) : Twin Eq (advance (F := F) x p) (advance x p) := by
  induction p with
  | ret b => exact .ret rfl
  | coin n k ih => exact .coin ih
  | ask y k ih => cases y; exacts [.draw ih, .ret rfl]
variable {ρ : Rules G} (hr : Renames aim)
include hr
theorem Rel.settle {b : Run G} (hb : b.dg.1 = a.dg.1) (hs : b.party = a.party) (hk : b.dg.2 ≠ []) (p : Steps G (Kept G)) :
    Twin (fun o o' => o.1 = o'.1 ∧ Rel aim o.2 (update t s o'.2) ∧ heads o.2 = heads w)
      (w.settle (real (F := F) ρ) c b p) ((t s).settle (real ρ) c (retask b y') p) := by
  obtain ⟨n, hn⟩ := (hr.ren s).1 _ _ (hb ▸ on_some.2 ha : aim.on s b.dg.1 = some y')
  have send (x : Echo) : x.senders y' = x.senders b.dg.1 := hn ▸ renum_senders ..
  have new : y'.new = b.dg.1.new := hn ▸ renum_new ..
  simp only [World.settle, show ∀ c, (real (F := F) ρ).exact c = false from fun _ => rfl, Bool.and_false]
  refine (twin_advance false p.run).bind ?_
  rintro ((_ | kept) | ⟨m, k⟩) _ rfl
  · exact .ret ⟨rfl, h.put e ha (b := { b with wait := none }) hb (fun _ => hk) [] (by simp), heads_set e (by exact hb) (by exact hs) rfl⟩
  · dsimp only
    rw [if_neg (show ¬ (real (F := F) ρ).stops b kept from id), if_neg (show ¬ (real (F := F) ρ).stops (retask b y') kept from id)]
    exact .ret ⟨rfl, h.put e ha (b := { b with wait := none, kept := kept }) hb (fun _ => hk) [_] (by simpa using hb),
      heads_set e (by exact hb) (by exact hs) rfl⟩
  · refine .ret ⟨by simp only [retask, new], ?_, heads_set e (by exact hb) (by exact hs) rfl⟩
    have := h.put e ha (b := { b with wait := some (m.echo, k), first := if b.dg.2 = [] then m.body.ring else b.first }) hb (fun _ => hk)
      ((m.echo.filter (b.party ∈ ·.senders b.dg.1)).toList.map (⟨b.party, ·, b.dg, m.dealing, m.coin⟩)) (by simp; intros; subst_vars; exact hb)
    simp only [retask, send, List.map_map] at this ⊢
    exact this
omit h e ha hr

theorem wider : Wider := fun _ _ _ aim w t _ hr h => by
  refine ⟨fun aim' x => ?_, fun e d v s y' ha => Rel.sides h.runs (fun τ hτ => ?_) h.kept h.passed
    ⟨(h.part s).1, ?_, (h.part s).3⟩ fun s' ne => ⟨(h.part s').1, ?_, (h.part s').3⟩⟩
  · have hon (s y) (e : (aim y).isSome) : aim'.on s y = aim.on s y := by rw [Aim.on, x y e, Aim.on]
    refine ⟨fun a e => x _ (h.runs a e) ▸ h.runs a e, fun a e => x _ (h.tags a e) ▸ h.tags a e,
      h.kept, h.passed, fun s => ⟨?_, ?_, fun c => ?_⟩⟩
    · refine (List.forall₂_and_left _ _).2 ⟨h.runs, (h.part s).runs⟩ |>.imp fun a b r => ?_
      rw [hon s _ r.1]; exact r.2
    · exact (h.part s).tags.trans (List.filterMap_congr fun a e => by rw [hon s _ (h.tags a e)])
    · refine ((h.part s).passed c).trans (and_congr_right fun _ => exists_congr fun a => and_congr_right fun e => ?_)
      rw [hon s _ (h.runs a (List.mem_of_getElem? e))]
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hτ
    split <;> exact h.tags z hz
  · simp only [World.fix, (h.part s).2, List.map_filterMap, List.filterMap_map]
    refine List.filterMap_congr fun τ _ => ?_
    by_cases q : τ.echo = e ∧ τ.dg = d
    · simp [q, on_some.2 ha]
    · simp only [comp, q, if_false]
      cases x : aim.on s τ.dg.1 with
      | none => rfl
      | some u =>
        have : ¬ (τ.echo = e ∧ (u, τ.dg.2) = (y', d.2)) := fun z => q ⟨z.1, Prod.ext ((hr.ren s).2 _ _ _ x ((on_some.2 ha).trans
          (congrArg some (congrArg Prod.fst z.2 :).symm))) (congrArg Prod.snd z.2 :)⟩
        simp only [Option.map_some, this, if_false]
  · simp only [World.fix, (h.part s').2, List.filterMap_map]
    refine List.filterMap_congr fun τ _ => ?_
    by_cases q : τ.echo = e ∧ τ.dg = d
    exacts [by simp [q, on_other ha ne], by simp only [comp, q, if_false]]
theorem audits : Audits := fun _ _ ρ aim w t _ _ h c a s y' e ha => by
  simp only [act, answer, Moulin.Engine.answer, e, h.run e ha]
  by_cases k : a.kept.isNone
  · exact ⟨some a.x, _, _, by rw [Option.filter_some, if_pos k]; rfl, by rw [Option.filter_some, if_pos (by exact k)]; rfl,
      h.put e ha (b := { a with wait := none }) rfl (h.kept a (List.mem_of_getElem? e)) [] (by simp),
      heads_set e (b := { a with wait := none }) rfl rfl rfl⟩
  · exact ⟨none, w, t s, by rw [Option.filter_some, if_neg k]; rfl, by rw [Option.filter_some, if_neg (by exact k)]; rfl,
      h.still s, rfl⟩
theorem gates : Gates := fun _ F ρ aim w t hρ hr h c v a s y' e ha => by
  have p := h.part s; have hf := hr.ren s; have hon := on_some.2 ha
  refine ⟨Rel.sides h.runs h.tags h.kept (fun i x => ?_) ⟨p.1, p.2, fun i => ?_⟩
    fun s' ne => ⟨(h.part s').1, (h.part s').2, fun i => ?_⟩, ?_⟩
  · rcases List.mem_cons.1 x with rfl | x
    exacts [(List.getElem?_eq_some_iff.1 e).1, h.passed i x]
  · simp only [pass, List.mem_cons, p.passed i]
    by_cases x : i = c
    exacts [by simp [x, e, hon], by simp [x]]
  · simp only [pass, List.mem_cons, (h.part s').passed i]
    by_cases x : i = c
    exacts [by simp [x, e, on_other ha ne], by simp [x]]
  have test : ((retask a y').Leads ∧ (retask a y').kept.isSome ∧ c ∉ (t s).passed ∧ (t s).Tagged .final (retask a y').dg) ↔
      (a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg) := by
    simp only [retask, p.tagged hf hon, p.passed, Run.Leads, e]
    obtain ⟨n, rfl⟩ := hf.1 _ _ hon
    simp [hon]
  simp only [act, answer, Moulin.Engine.answer, e, h.run e ha, test, real, Moulin.Engine.real]
  split_ifs with x
  · rw [p.entry hf hρ noStr hon (h.kept a (List.mem_of_getElem? e) x.2.1)]
    cases q : w.entry ρ noStr a with
    | none => exact .inl ⟨rfl, rfl⟩
    | some y =>
      refine .inr ⟨y, ?_, x.1, x.2.1, rfl, rfl⟩
      simp only [World.entry, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
      obtain ⟨_, _, _, _, q⟩ := q
      cases q; rfl
  · exact .inl ⟨rfl, rfl⟩
end MoulinUnaided.Engine.Shared.Sides
