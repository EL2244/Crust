import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.IdealOps
-- A copy of `MoulinUnaided.Proof.EngineWire.IdealMoves`, cut to what is used here, with no constant changed.
/-! # Starts, passes and tosses in both forms of the network -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Shared (noStr Early)
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {St St' : Task G → Crs G} {w' w : World G} {n : ℕ → Option ℕ}

theorem Twins.cast {old old' new new' : Prop} {σ} {p p' : Steps G (Kept G)} (e : old = old') (e' : new = new')
    (h : Twins old new (Ends new) σ p p') : Twins old' new' (Ends new') σ p p' := by subst e e'; exact h
theorem Alike.count (h : Alike n w' w) : w'.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) =
    w.runs.countP fun a => a.Leads ∧ a.dg.1.to.isSome := by
  have e (l : List (Run G)) : (l.map trim).countP (fun a => a.Leads ∧ a.dg.1.to.isSome) =
      l.countP fun a => a.Leads ∧ a.dg.1.to.isSome := List.countP_map ..
  rw [← e, h.runs, e]
theorem link_start (hρ : ρ.Ok) (h : Alike n w' w) (j t W W') (hs : { s with W := W } = St t) :
    Link Joint (ofCoins (plain ρ s (.start j t W) w')) ((relay (F := F) (.start j t W') n).serve (net ρ St) w) := by
  have e : (relay (F := F) (.start j t W') n).serve (net ρ St) w = (fun r : Seen G × World G => ((r.1.map fun m => ⟨m.1, none, m.2⟩,
      update n w.runs.length (if j ∈ t.old then none else some 8)), r.2)) <$>
      ofCoins (answer ρ (St t) (real (F := F) ρ noStr) (.start j t) w) := by
    rw [← List.length_map shown]; rfl
  have idle : Alike (update n w.runs.length (if j ∈ t.old then none else some 8)) w' w := h.idle fun a e => by simp at e
  rw [e, plain, logged_eq, hs, answer, answer]
  dsimp only
  by_cases c1 : t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C ∧ w.runs.length < ρ.nb ∧ ((honest t.old).head? = some j ∧ t.to.isSome →
    w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R)
  swap
  · rw [if_neg c1, if_neg (by rw [h.length, h.count]; exact c1)]
    exact .draw_left _ fun _ => .pure ⟨rfl, idle⟩
  rw [if_pos c1, if_pos (by rw [h.length, h.count]; exact c1), ofCoins_seq, ofCoins_seq, bind_assoc, map_bind, h.length]
  refine .right _ ?_
  rintro (x | _)
  swap
  · exact .draw_left _ fun _ => .pure ⟨rfl, idle⟩
  have key {p left four} (tw : Twins (j ∈ t.old) (j ∈ t.new) (Ends (j ∈ t.new)) ⟨0, 0, left, four⟩ p p) (h0 : left ≠ some 0)
      (hl : left.map (· - 1) = if j ∈ t.old then none else some 8) := (link_settle (F := F) (ρ := ρ) (s := s) (s' := noStr)
        (h.push (a := ⟨j, (t, []), x, 0, none, 0, none, none⟩) rfl) (c := w.runs.length) (by simp)
        (a' := ⟨j, (t, []), x, 0, none, 0, none, none⟩) (a := ⟨j, (t, []), x, 0, none, 0, none, none⟩) rfl (lead := False)
        (fun e => absurd rfl e) tw (d := (t, [])) rfl).mono (P₂ := fun r' r => Joint r' ((r.1.map fun m => ⟨m.1, none, m.2⟩,
          update n w.runs.length (if j ∈ t.old then none else some 8)), r.2)) fun r' r ⟨i, e, _, h2, h3, h4⟩ => by
    obtain rfl := h2 rfl
    exact ⟨by simpa only [if_neg h0, Option.filter_none] using h3, by simpa only [reduceCtorEq, if_false, hl] using h4⟩
  simp only [logged_eq] at key
  rw [← id_map (ofCoins _ >>= _)]
  refine .map ?_
  by_cases m : j ∈ t.old
  · have := key (.cast (eq_true m).symm rfl (twins_party (D := scene ρ (St t) t) x (hρ t c1.1).lists)) nofun (by simp [m])
    simp only [if_pos m] at this ⊢
    split_ifs
    exacts [this, this]
  · have m' : j ∈ t.new := (mem_union.1 (mem_sdiff.1 c1.2.1).1).resolve_left m
    have := key (.cast (eq_false m).symm (eq_true m').symm (twins_newcomer (j := j) (t.to.getD 0))) nofun (by simp [m])
    have nh : ¬ (honest t.old).head? = some j := fun e => m (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? e))).1
    simp only [if_neg m, if_neg nh] at this ⊢
    exact this
theorem link_pass (h : Alike n w' w) (c v) :
    Link Joint (ofCoins (plain ρ s (.pass c v) w')) ((relay (F := F) (.pass c v) n).serve (net ρ St) w) := by
  have e : (relay (F := F) (.pass c v) n).serve (net ρ St) w = (fun r : Option F.T × World G => ((r.1, n), r.2)) <$>
      ofCoins (answer ρ noStr (real (F := F) ρ noStr) (.pass c v) w) := rfl
  have g := h.get c
  rw [e, plain, answer, answer]
  cases ha : w.runs[c]? with
  | none =>
    rw [ha, Option.map_none, Option.map_eq_none_iff] at g
    rw [g]; exact .pure ⟨rfl, h⟩
  | some a =>
  obtain ⟨a', ha', g⟩ := Option.map_eq_some_iff.1 (ha ▸ g)
  rw [ha']
  have e1 : a'.party = a.party := (congrArg Run.party g :)
  have e2 : a'.dg = a.dg := (congrArg Run.dg g :)
  have e3 : a'.kept.isSome = a.kept.isSome := by simpa [trim] using congrArg (·.kept.isSome) g
  have e4 : w'.passed = w.passed := (congrArg World.passed h.eq :)
  have iff : (a'.Leads ∧ a'.kept.isSome ∧ c ∉ w'.passed ∧ w'.Tagged .final a'.dg) ↔
      (a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg) := by
    rw [Run.Leads, Run.Leads, e1, e2, e3, e4, ← clean_tagged, h.eq, clean_tagged]
  dsimp only
  by_cases c1 : a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg
  swap
  · rw [if_neg c1, if_neg (mt iff.1 c1)]; exact .pure ⟨rfl, h⟩
  have e5 : (real (F := F) ρ s).pass w' c a' v = (real ρ noStr).pass w c a v := by
    simp only [real]
    rw [← clean_entry w' ρ s, h.eq, g, clean_entry w ρ s noStr]
  rw [if_pos c1, if_pos (iff.2 c1), e5, ofCoins_fmap, ofCoins_fmap, Functor.map_map, e4]
  refine .map ((Link.refl _).mono ?_)
  rintro r _ rfl
  refine ⟨rfl, ?_⟩
  dsimp only
  split_ifs
  exacts [h.passed _, h]
theorem link_base (h : Alike n w' w) (x) :
    Link Joint (ofCoins (plain ρ s (.base x) w')) ((relay (F := F) (.base x) n).serve (net ρ St) w) := by
  have e : (relay (F := F) (.base x) n).serve (net ρ St) w = (fun r : Option (F.R x) × World G => ((r.1, n), r.2)) <$>
      ofCoins (answer ρ noStr (real (F := F) ρ noStr) (.base x) w) := rfl
  rw [e, plain, answer, answer]
  split_ifs
  exacts [.right (call (Top.base x)) fun _ => .pure ⟨rfl, h⟩, .pure ⟨rfl, h⟩]
theorem link_look (h : Alike n w' w) :
    Link Joint (ofCoins (plain ρ s .look w')) ((relay (F := F) .look n).serve (net ρ St) w) := .pure ⟨h.look, h⟩
theorem link_coin (h : Alike n w' w) (e d) : Link (fun r' r => (∀ v, mix e r'.1 v = mix e r.1 v) ∧ Alike n r'.2 r.2)
    (ofCoins (Engine.Shared.answer ρ St' (real (F := F) ρ s) (.coin e d) w')) (net (F := F) ρ St (.coin e d) w) := by
  have tg (j) : (w'.tag e d j).isSome = (w.tag e d j).isSome := by
    have := congrArg (fun x => (World.tag x e d j).isSome) h.eq
    simpa only [clean_tag, Option.isSome_map] using this
  have early : Early w' e d ↔ Early w e d := by
    unfold Early
    cases (honest d.1.old).head? with
    | none => rfl
    | some i => simp only [Option.bind_some, tg]
  have nt : w'.NearTagged .one d.rid ↔ w.NearTagged .one d.rid := by rw [← clean_nearTagged, h.eq, clean_nearTagged]
  rw [net, Engine.Shared.answer, Engine.Shared.answer]
  by_cases c1 : Early w e d
  · rw [if_pos c1, if_pos (early.2 c1), h.coin c1.1]; exact .pure ⟨fun _ => rfl, h⟩
  rw [if_neg c1, if_neg (mt early.1 c1), answer, answer]
  by_cases c2 : (e.pieces d.1 \ G.C).Nonempty ∧ (∀ j ∈ e.pieces d.1 \ G.C, (w.tag e d j).isSome) ∧ (e = .four → w.NearTagged .one d.rid)
  swap
  · rw [if_neg c2, if_neg (by simpa only [tg, nt] using c2)]; exact .pure ⟨fun _ => rfl, h⟩
  rw [if_pos c2, if_pos (by simpa only [tg, nt] using c2)]
  by_cases c3 : e = .four
  · rw [if_pos c3, if_pos c3, ofCoins_fmap, ofCoins_fmap]
    exact .map ((link_four h d s noStr).mono fun _ _ x => ⟨fun v => by simp only [mix, Option.elim, if_pos c3, x.1], x.2.1⟩)
  · rw [if_neg c3, if_neg c3, h.coin c3]; exact .pure ⟨fun _ => rfl, h⟩
end MoulinUnaided.EngineWire
