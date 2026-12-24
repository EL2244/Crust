import Moulin.Proof.Engine.BaseFlow
import MoulinUnaided.Proof.Whole.Flat.WorldStep
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Sides
open Classical Finset Function
open Moulin.Engine.Maj.Sides (renum Aim Renames Ren on_some on_other Twin mid)
open MoulinUnaided.Whole.Marking (Couples)
variable {G : Setup} {F : Face G} {α β γ : Type}

theorem replies : Replies := fun _ F ρ aim w t _ hr h α K O z z' c r held off a s y' e ha four => by
  refine (Twin.couples (R := fun o o' => o.1 = o'.1 ∧ Rel aim o.2 (update t s o'.2) ∧ heads o.2 = heads w) ?_ K O z z').mono
    fun o o' x => ⟨x.1.1, x.2.1, x.2.2, x.1.2⟩
  have hon := on_some.2 ha
  have part := h.part s
  have hf := hr.ren s
  simp only [act, answer, Moulin.Engine.answer, e, h.run e ha]
  rw [show (retask a y').wait = a.wait from rfl]
  cases q : a.wait with
  | none => exact .ret ⟨rfl, h.still s, rfl⟩
  | some x =>
    obtain ⟨x, k⟩ := x
    simp only [retask, part.tests hf hon, ← part.runs.length_eq]
    by_cases u : (a.dg.2 = [] → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧ ∀ n ∈ x, w.Tests a.party n a.dg
    swap
    · rw [if_neg u, if_neg u]
      exact .ret ⟨rfl, h.put e ha (b := { a with wait := none }) rfl (h.kept a (List.mem_of_getElem? e)) [] (by simp),
        heads_set e (b := { a with wait := none }) rfl rfl rfl⟩
    have seals (i) : (Option.map (fun τ : Tag _ => { τ with dg := (y', τ.dg.2) }) (w.nearTag .one a.dg i)).elim 0 (·.dealing a.party) =
        (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) := by cases w.nearTag .one a.dg i <;> rfl
    obtain ⟨n, hn⟩ := hf.1 _ _ hon
    have old : y'.old = a.dg.1.old := hn ▸ renum_old _
    rw [if_pos u, if_pos u]
    have read (w a r) : (real (F := F) ρ).read w a r = none := rfl
    by_cases v : x = some .four
    · obtain ⟨g, g₁, g₂⟩ := four (by rw [q, v]; rfl)
      simp only [if_pos v, World.four, g₁, show (t s).fours.lookup (Digest.near (y', a.dg.2)) = some g from g₂,
        pure_bind, part.nearTag hf hon, part.coin hf hon, seals, old, read]
      exact h.settle e ha hr (b := { a with dg := (a.dg.1, r :: a.dg.2), rest := _, given := _, wait := _ }) rfl rfl (List.cons_ne_nil _ _) _
    · simp only [if_neg v, pure_bind, part.nearTag hf hon, part.coin hf hon, seals, old, read]
      exact h.settle e ha hr (b := { a with dg := (a.dg.1, r :: a.dg.2), rest := _, given := _, wait := _ }) rfl rfl (List.cons_ne_nil _ _) _

theorem Twin.support {R : β → γ → Prop} {p : Mid F β} {q} (h : Twin R p q) (K : After F α) (O z) :
    ∀ o ∈ (mid K O q z).support, (∃ a, R a o.1) ∧ o.2 = z := by
  induction h with
  | ret r => intro o ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨⟨_, r⟩, rfl⟩
  | coin _ ih => intro o ho; obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho; exact ih i o hi
  | draw _ ih => intro o ho; obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho; exact ih i o hi
theorem twin_quiet {p : PartyProg G β} (h : Quiet p) : Twin (fun r r' => ∃ x, r = .inl x ∧ r' = .inl x) (advance (F := F) false p) (advance false p) := by
  induction p with
  | ret b => exact .ret ⟨b, rfl, rfl⟩
  | coin n k ih => exact .coin fun i => ih i (h i)
  | ask y k ih => cases y; exacts [.draw fun i => ih i (h.2 i), absurd h.1 (by simp)]
variable (ρ : Rules G) (S : Crs G) (j : Party G) (y : Moulin.Engine.Task G)
def steps (x : FirstDraws G) : Steps G (Kept G) := if j ∈ y.old then (scene ρ S y).party j x else newcomer j (y.to.getD 0)
theorem steps_fly (x) : ∃ m : Sent G × (Got G → PartyProg G (Option (Kept G))), (steps ρ S j y x).run = .ask (.send m.1) m.2 ∧ m.1.echo = none := by
  unfold steps; split <;> exact ⟨(_, _), rfl, rfl⟩
def opener (x : FirstDraws G) := (steps_fly ρ S j y x).choose
def fresh (x : FirstDraws G) : Run G := ⟨j, (y, []), x, (opener ρ S j y x).1.body.ring, none, 0, some (none, (opener ρ S j y x).2), none⟩
def greets (x : FirstDraws G) : Body G × (Party G → Dealt) :=
  ((opener ρ S j y x).1.body, fun i => if i ∈ y.new ∩ G.C then (opener ρ S j y x).1.dealing (some i) else 0)
def Opens (w : World G) : Prop := y.Ok ∧ j ∈ (y.old ∪ y.new) \ G.C ∧ w.runs.length < ρ.nb ∧
  ((honest y.old).head? = some j ∧ y.to.isSome → w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R)
variable {ρ j y} {w : World G}
theorem start_refused (h : ¬ Opens ρ j y w) : act (F := F) ρ S (.start j y) w = pure (none, w) := if_neg h
theorem settle_first {a : Run G} {p : Steps G (Kept G)} {m k} (e : p.run = .ask (.send m) k) (q : m.echo = none) (n : a.dg.2 = []) :
    World.settle (real (F := F) ρ) { w with runs := w.runs ++ [a] } w.runs.length a p =
      pure (some (m.body, fun i => if i ∈ a.dg.1.new ∩ G.C then m.dealing (some i) else 0),
        { w with runs := w.runs ++ [{ a with wait := some (none, k), first := m.body.ring }] }) := by
  simp only [World.settle, e, advance, pure_bind, q, n, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  rfl
theorem start_taken (h : Opens ρ j y w) : act (F := F) ρ S (.start j y) w = advance false (drawn j) >>= fun r =>
    pure (r.elim (fun x => (some (greets ρ S j y x), { w with runs := w.runs ++ [fresh ρ S j y x] })) fun _ => (none, w)) := by
  refine (if_pos h).trans ?_
  rw [show (real (F := F) ρ).exact w.runs.length = false from rfl, Bool.and_false]
  refine bind_congr ?_
  rintro (x | _)
  swap
  · rfl
  have e : (if (honest y.old).head? = some j then (scene ρ S y).party j x else if j ∈ y.old then (scene ρ S y).party j x
      else newcomer j (y.to.getD 0)) = steps ρ S j y x := by
    split
    · next z => exact (if_pos (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? (Option.mem_def.2 z)))).1).symm
    · rfl
  obtain ⟨p, q⟩ := (steps_fly ρ S j y x).choose_spec
  exact (congrArg (World.settle _ _ _ _) e).trans (settle_first p q rfl)
theorem opener_renum (hρ : ∀ y n, ρ.lay (renum y n) = ρ.lay y) (n x) : opener ρ S j (renum y n) x = opener ρ S j y x := by
  have : steps ρ S j (renum y n) x = steps ρ S j y x := by simp only [steps, scene_renum ρ hρ, member_mark, renum_old, renum_to]
  unfold opener; congr 1; simp only [this]
theorem Part.leads {f : Moulin.Engine.Task G → Option (Moulin.Engine.Task G)} {w' : World G} (hf : Ren f) (h : Part f w w') :
    w'.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) ≤ w.runs.countP fun a => a.Leads ∧ a.dg.1.to.isSome := by
  have := h.runs
  generalize w.runs = l, w'.runs = l' at this
  induction this with
  | nil => rfl
  | @cons a b _ _ r _ ih =>
    simp only [List.countP_cons]
    refine Nat.add_le_add ih ?_
    cases e : f a.dg.1 with
    | none => rw [e] at r; simp [r.2]
    | some u =>
      rw [e] at r; cases (r : b = _)
      obtain ⟨n, rfl⟩ := hf.1 _ _ e
      have : (retask a (renum a.dg.1 n)).Leads = a.Leads := by simp [retask, Run.Leads]
      simp only [this]; simp [retask]
theorem Rel.began {aim : Aim G} {t : Bool → World G} {s y'} (h : Rel aim w t) {a b : Run G} (ha : aim a.dg.1 = some (s, y'))
    (hk : a.kept = none) (hb : Inert b) : Rel aim { w with runs := w.runs ++ [a] }
      (update (update t s { t s with runs := (t s).runs ++ [retask a y'] }) (!s) { t (!s) with runs := (t (!s)).runs ++ [b] }) := by
  have past (s' c) (z : c ∈ w.passed) : (∃ x ∈ (w.runs ++ [a])[c]?, (aim.on s' x.dg.1).isSome) ↔ ∃ x ∈ w.runs[c]?, (aim.on s' x.dg.1).isSome := by
    rw [List.getElem?_append_left (h.passed c z)]
  rw [update_comm (by simp)]
  refine Rel.sides (fun b z => ?_) h.tags (fun b z => ?_) (fun c z => by have := h.passed c z; simp; omega)
    ⟨List.rel_append (h.part s).runs (.cons (by rw [on_some.2 ha]; rfl) .nil), (h.part s).2,
      fun c => ((h.part s).3 c).trans (and_congr_right fun z => (past s c z).symm)⟩ fun s' ne => ?_
  · rcases List.mem_append.1 z with z | z
    exacts [h.runs b z, by cases List.mem_singleton.1 z; exact Option.isSome_iff_exists.2 ⟨_, ha⟩]
  · rcases List.mem_append.1 z with z | z
    exacts [h.kept b z, by cases List.mem_singleton.1 z; simp [hk]]
  obtain rfl : s' = !s := Bool.eq_not_of_ne ne
  rw [update_self]
  exact ⟨List.rel_append (h.part _).runs (.cons (by rw [on_other ha ne]; exact hb) .nil), (h.part _).2,
    fun c => ((h.part _).3 c).trans (and_congr_right fun z => (past _ c z).symm)⟩
theorem starts : Starts := fun G F ρ aim w t hρ hr h α K O z z' z'' S S' j y s y' i ha i₁ i₂ i₃ cap => by
  obtain ⟨n, hn⟩ := hr.1 _ _ ha
  obtain rfl : y' = renum y n := hn
  have len (s) : (t s).runs.length = w.runs.length := (h.part s).runs.length_eq.symm
  have same : Opens ρ j (renum y n) (t s) ↔ Opens ρ j y w := by
    simp only [Opens, len, renum_ok, renum_old, renum_new, renum_to]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      iff_of_true (fun x => ((h.part s).leads (hr.ren s)).trans_lt (cap x)) cap
  by_cases x : Opens ρ j y w
  swap
  · rw [start_refused S x, start_refused S (mt same.1 x)]
    exact .pure ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun q => absurd rfl q⟩
  have idle : Opens ρ i.1 i.2 (t !s) :=
    ⟨i₁, mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 i₂).1, (mem_sdiff.1 i₂).2⟩, len _ ▸ x.2.2.1, fun q => absurd q.1 i₃⟩
  rw [start_taken S x, start_taken S (same.2 x), start_taken S' idle]
  refine (Twin.couples (R := fun o o' => ∃ v, o = (some (greets ρ S j y v), { w with runs := w.runs ++ [fresh ρ S j y v] }) ∧
    o' = (some (greets ρ S j y v), { t s with runs := (t s).runs ++ [retask (fresh ρ S j y v) (renum y n)] }))
    ((twin_quiet (Quiet.drawn j)).bind ?_) K O z z').mono ?_
  · rintro _ _ ⟨v, rfl, rfl⟩
    exact .ret ⟨v, rfl, by simp only [Sum.elim_inl, greets, fresh, retask, opener_renum S hρ, renum_new]⟩
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨v, rfl, rfl⟩, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, nofun, fun _ o ho => ?_⟩
  obtain ⟨⟨_, u, e⟩, e'⟩ := Twin.support (R := fun (_ : Seen G × World G) o' => ∃ u, o' = (some (greets ρ S' i.1 i.2 u),
    { t (!s) with runs := (t (!s)).runs ++ [fresh ρ S' i.1 i.2 u] }))
    ((twin_quiet (Quiet.drawn i.1)).bind (k := fun _ => pure (none, w)) (by rintro _ _ ⟨u, rfl, rfl⟩; exact .ret ⟨u, rfl⟩)) K O z'' o ho
  rw [e]
  exact ⟨nofun, e', h.began (a := fresh ρ S j y v) ha rfl ⟨rfl, i₃⟩, by simp [heads, fresh]⟩
end MoulinUnaided.Engine.Shared.Sides
