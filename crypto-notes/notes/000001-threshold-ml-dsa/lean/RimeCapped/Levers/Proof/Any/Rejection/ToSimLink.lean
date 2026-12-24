import RimeCapped.Levers.Proof.Any.Rejection.ToSimBase
/-! # How the link moves when one record changes, and the members of an armed attempt -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams.Follow
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open scoped ENNReal
variable {G : Sharing} {A : Mat} {g : Seed → Out} {key : Key G} {s : Log G} {a a' : Name G → Held G.ρ} {b : Name G → Cell G}
  {τ : Name G → Sim.Toss G} {rs : Name G → Option Pair} {n : Name G} {u u' : Try G}

theorem put_cases {m : Name G} {v : Try G} (h : (s.put n u').attempts m = some v) : m = n ∧ v = u' ∨ m ≠ n ∧ s.attempts m = some v := by
  by_cases e : m = n
  · subst e; exact .inl ⟨rfl, by simpa [Record.put, eq_comm] using h⟩
  · exact .inr ⟨e, by simpa [Record.put, e] using h⟩
theorem put_self : (s.put n u').attempts n = some u' := by simp [Record.put]
theorem put_ne {m : Name G} (h : m ≠ n) : (s.put n u').attempts m = s.attempts m := by simp [Record.put, h]
/-- An attempt that has responded keeps its record. -/
theorem put_answered (hu : s.attempts n = some u) (old : u.stage ≠ .answered) {m : Name G} (h : ∃ v, s.attempts m = some v ∧ v.stage = .answered) :
    ∃ v, (s.put n u').attempts m = some v ∧ v.stage = .answered := by
  obtain ⟨v, p, q⟩ := h
  exact ⟨v, (put_ne (by rintro rfl; exact old (Option.some.inj (hu.symm.trans p) ▸ q))).trans p, q⟩
/-- The record at n changes. The last premise covers a response. -/
theorem Link.put {b' : Name G → Cell G} {rs' : Name G → Option Pair} (L : Link g key s a b τ rs) (hu : s.attempts n = some u)
    (team : u'.team = u.team) (ha : ∀ m, m ≠ n → a' m = a m)
    (point : u'.kept.isSome → u'.stage ∈ [.shown, .flagged, .answered, .done] → u'.val.w = Row.point (a' n).1 + modq (a' n).2)
    (set : ∀ m, u.team = some m → u'.stage ∈ [.flagged, .answered] → (τ m).coins n.1)
    (coin : u'.stage ∉ [.flagged, .answered, .done] → u.stage ∉ [.flagged, .answered, .done])
    (hb : ∀ m, (b' m).1 = (b m).1 ∧ (b' m).2.1 = (b m).2.1)
    (waits : ∀ m v, (s.put n u').attempts m = some v → v.stage ≠ .answered → (b' m).2.2 = none)
    (drew : ∀ m v T, (s.put n u').attempts m = some v → v.stage = .answered → s.teams m = some T →
      (∀ l ∈ T.S.honest, ∃ v, (s.put n u').attempts (l, T.num l) = some v ∧ v.stage = .answered) ∨
        ∃ z, (b' m).2.2 = some z ∧ (Armed (τ m) ∧ armC (τ m) = T.val → rs' m = some (z + lifted key T.val))) : Link g key (s.put n u') a' b' τ rs' where
  point m v hv k st := by
    rcases put_cases hv with ⟨rfl, rfl⟩ | ⟨e, hv⟩
    exacts [point k st, ha m e ▸ L.point m v hv k st]
  all := L.all
  before m T hT e := (hb m).2 ▸ L.before m T hT e
  after := L.after
  set m v k hv hk st := by
    rcases put_cases hv with ⟨rfl, rfl⟩ | ⟨e, hv⟩
    exacts [set k (team ▸ hk) st, L.set m v k hv hk st]
  coin m v k T hv hk hT am st := by
    rw [(hb k).1]
    rcases put_cases hv with ⟨rfl, rfl⟩ | ⟨e, hv⟩
    exacts [L.coin m u k T hu (team ▸ hk) hT am (coin st), L.coin m v k T hv hk hT am st]
  waits := waits
  drew := drew
/-- The record at n changes, and n has not responded. -/
theorem Link.put' (L : Link g key s a b τ rs) (hu : s.attempts n = some u) (old : u.stage ≠ .answered) (new : u'.stage ≠ .answered)
    (team : u'.team = u.team) (ha : ∀ m, m ≠ n → a' m = a m)
    (point : u'.kept.isSome → u'.stage ∈ [.shown, .flagged, .answered, .done] → u'.val.w = Row.point (a' n).1 + modq (a' n).2)
    (set : ∀ m, u.team = some m → u'.stage ∈ [.flagged, .answered] → (τ m).coins n.1)
    (coin : u'.stage ∉ [.flagged, .answered, .done] → u.stage ∉ [.flagged, .answered, .done]) : Link g key (s.put n u') a' b τ rs := by
  refine L.put hu team ha point set coin (fun _ => ⟨rfl, rfl⟩) (fun m v hv st => ?_) fun m v T hv st hT => ?_
  · rcases put_cases hv with ⟨rfl, rfl⟩ | ⟨e, hv⟩
    exacts [L.waits m u hu old, L.waits m v hv st]
  · rcases put_cases hv with ⟨rfl, rfl⟩ | ⟨e, hv⟩
    · exact absurd st new
    · exact (L.drew m v T hv st hT).imp_left fun h l hl => put_answered hu old (h l hl)
theorem entries_put (ha : ∀ m, m ≠ n → a' m = a m) : (fun m => ((s.put n u').attempts m).map (entry τ (a' m))) =
    update (fun m => (s.attempts m).map (entry τ (a m))) n (some (entry τ (a' n) u')) := funext fun m => by
  by_cases e : m = n
  · subst e; simp [Record.put]
  · simp [Record.put, e, ha m e]
/-- A change of the record that the box does not see. -/
theorem entries_same (hu : s.attempts n = some u) (e : entry τ (a n) u' = entry τ (a n) u) :
    (fun m => ((s.put n u').attempts m).map (entry τ (a m))) = fun m => (s.attempts m).map (entry τ (a m)) := by
  rw [entries_put fun _ _ => rfl, e, update_eq_self_iff, hu]; rfl

/-! ## The members of an armed attempt -/
variable {t : Vec 6 Fq} {shown : Key G} {x : Join G} {c : Challenge}
theorem arm_card (h : n.1 ∈ x.S.honest) : (Sim.arm shown t n.1 x c).h + 1 = #x.S.honest := by
  simp only [Sim.arm, length_toList]; exact card_erase_add_one h
theorem arm_sum {M : Type} [AddCommMonoid M] (h : n.1 ∈ x.S.honest) (h' : x.num n.1 = n.2) (f : Name G → M) :
    ∑ l, f ((Sim.arm shown t n.1 x c).members n l) = ∑ l ∈ x.S.honest, f (l, x.num l) := by
  rw [Fin.sum_univ_succ, ← add_sum_erase _ _ h, h', ← sum_map_toList (x.S.honest.erase n.1), ← Fin.sum_univ_fun_getElem]
  rfl
theorem arm_members (h : n.1 ∈ x.S.honest) (h' : x.num n.1 = n.2) (m : Name G) :
    (∃ l, (Sim.arm shown t n.1 x c).members n l = m) ↔ m.1 ∈ x.S.honest ∧ m.2 = x.num m.1 := by
  constructor
  · rintro ⟨l, rfl⟩
    refine Fin.cases ⟨h, h'.symm⟩ (fun i => ⟨?_, rfl⟩) l
    exact mem_of_mem_erase (mem_toList.1 (List.getElem_mem _))
  · rintro ⟨p, q⟩
    by_cases e : m.1 = n.1
    · exact ⟨0, Prod.ext e.symm (by rw [q, e, h']; rfl)⟩
    · obtain ⟨i, hi⟩ := List.get_of_mem (mem_toList.2 (mem_erase.2 ⟨e, p⟩))
      exact ⟨Fin.succ i, Prod.ext hi (by rw [q, ← hi]; rfl)⟩
theorem arm_forall (h : n.1 ∈ x.S.honest) (h' : x.num n.1 = n.2) (P : Name G → Prop) :
    (∀ l, P ((Sim.arm shown t n.1 x c).members n l)) ↔ ∀ l ∈ x.S.honest, P (l, x.num l) :=
  ⟨fun H l hl => by obtain ⟨i, hi⟩ := (arm_members (shown := shown) (t := t) (c := c) h h' (l, x.num l)).2 ⟨hl, rfl⟩; exact hi ▸ H i,
    fun H l => by
      obtain ⟨p, q⟩ := (arm_members (shown := shown) (t := t) (c := c) h h' _).1 ⟨l, rfl⟩
      have := H _ p; rwa [← q] at this⟩
theorem arm_mates (l) : ((Sim.arm shown t n.1 x c).mates l).1 ∈ x.S.honest.erase n.1 ∧
    ((Sim.arm shown t n.1 x c).mates l).2 = x.num ((Sim.arm shown t n.1 x c).mates l).1 := ⟨mem_toList.1 (List.getElem_mem _), rfl⟩
theorem arm_injective : Injective fun l => ((Sim.arm shown t n.1 x c).members n l).1 := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro e
  · rfl
  · exact absurd e.symm (ne_of_mem_erase (arm_mates (shown := shown) (t := t) (c := c) j).1)
  · exact absurd e (ne_of_mem_erase (arm_mates (shown := shown) (t := t) (c := c) i).1)
  · exact congrArg Fin.succ ((List.nodup_iff_injective_getElem.1 (nodup_toList _)) e)
end RimeCapped.Levers.Any.Teams.Follow
