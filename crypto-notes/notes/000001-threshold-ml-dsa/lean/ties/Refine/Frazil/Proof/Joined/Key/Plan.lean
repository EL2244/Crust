import Refine.Frazil.Proof.Joined.Plan.Begin
import Refine.Frazil.Proof.Keygen.Program
import Refine.Frazil.Proof.Joined.Key.Script
import Refine.Frazil.Proof.Joined.Key.Gifts
import Refine.Frazil.Proof.Joined.Plan.Closed
/-! # The plan of key generation has its parts -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Keygen (Factors size formCount keptAt factorsAt)
variable {c : Program} {G : Plan} {p : Profile} {l : Layout}

theorem mem_pieces {α β : Type} {v : List α} {f : α → β} {n : ℕ} {x : β × ℕ} (h : x ∈ (v.map f).mapIdx fun k w => (w, size p n k)) :
    ∃ k, ∃ hk : k < v.length, x = (f v[k], size p n k) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 h
  exact ⟨k, by simpa using hk, by simp⟩
theorem Three.givable (K : Build.Keeps c G) {x : Factors} {n r} (h : Three c x n n n r) : ∀ y ∈ x.val.map (·, n), Givable G .Large y.1 y.2 r := by
  obtain ⟨u, v, w, e⟩ := List.length_eq_three.1 (show x.val.length = 3 by simp)
  simp only [Three, e] at h
  simp only [e, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl)
  exacts [h.1.givable K le_rfl, h.2.1.givable K le_rfl, h.2.2.givable K le_rfl]
section
variable (K : Build.Keeps c G) (h : Laid p l c)
include K h
theorem Laid.reads (F : FlowOk G) (d : ℕ) : ∀ x ∈ Keygen.reads p l d, Readable G x.1 x.2 d := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    unfold keptAt at hw
    split at hw
    · obtain rfl := Option.some.inj (Option.mem_toList.1 hw)
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
      exact (h.picks k (by omega)).2.readable K F le_rfl
    split at hw
    · obtain rfl := Option.some.inj (Option.mem_toList.1 hw)
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 7 := ⟨d - 7, by omega⟩
      exact (h.tests k (by omega)).2.readable K F le_rfl
    · cases hw
  split at hx
  · obtain rfl := List.mem_singleton.1 hx; exact h.bits.1.readable K F _
  · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨k, hk, rfl⟩ := mem_pieces hx
    exacts [(h.trits.2 k hk).1.readable K F _, (h.trits.2 k hk).2.1.readable K F (by omega)]
  · obtain rfl := List.mem_singleton.1 hx; exact h.gamma.2.1.readable K F le_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [h.gamma.2.1.readable K F (by omega), h.spread.2.2.readable K F (by omega)]
  · obtain rfl := List.mem_singleton.1 hx; exact (h.tests 5 (by omega)).2.readable K F le_rfl
  · cases hx
theorem Laid.sees (d : ℕ) : ∀ x ∈ Keygen.sees p l d, Opened G x.1 .Large x.2 d := by
  have g := grows_of_keeps K
  intro x hx
  unfold Keygen.sees at hx
  split at hx
  · obtain rfl := List.mem_singleton.1 hx; exact grows_opened g h.bits.2
  · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hx; exact grows_opened g (h.trits.2 k hk).2.2
  · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hx; exact grows_opened g (h.moved.2 k hk).2.1
  · obtain rfl := List.mem_singleton.1 hx; exact grows_opened g h.picked.2
  · obtain rfl := List.mem_singleton.1 hx; exact grows_opened g h.masked.2.1
  · obtain rfl := List.mem_singleton.1 hx; exact (grows_opened g h.masked.2.1).mono (by omega)
  · obtain rfl := List.mem_singleton.1 hx; exact grows_opened g h.verdict.2.2
  · cases hx
theorem Laid.gives (d : ℕ) : ∀ x ∈ Keygen.gives p l d, Givable G (if d = 14 then .Residue else .Large) x.1 x.2 d := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    unfold factorsAt at ha
    split at ha
    · obtain rfl := Option.some.inj (Option.mem_toList.1 ha)
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [if_neg (by omega)]; exact (h.picks k (by omega)).1.givable K x hx
    split at ha
    · obtain rfl := Option.some.inj (Option.mem_toList.1 ha)
      subst d; exact h.picked.1.givable K x hx
    split at ha
    · obtain rfl := Option.some.inj (Option.mem_toList.1 ha)
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 6 := ⟨d - 6, by omega⟩
      rw [if_neg (by omega)]; exact (h.tests k (by omega)).1.givable K x hx
    · cases ha
  split at hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨k, hk, rfl⟩ := mem_pieces hx; exact (h.moved.2 k hk).1.givable K le_rfl
    · simp only [zip3, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [h.gamma.1.1.givable K le_rfl, h.gamma.1.2.1.givable K le_rfl, h.gamma.1.2.2.givable K le_rfl]
  · simp only [zip2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [h.spread.1.givable K le_rfl, h.spread.2.1.givable K le_rfl]
  · obtain rfl := List.mem_singleton.1 hx; exact h.masked.1.givable K le_rfl
  · simp only [zip2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [h.verdict.1.givable K le_rfl, h.verdict.2.1.givable K le_rfl]
  · obtain ⟨k, hk, rfl⟩ := mem_pieces hx; exact (h.t.2 k hk).1.givable K le_rfl
  · cases hx
theorem Laid.due (len : l.picks.val.length = 3 ∧ l.tests.val.length = 6) {w : ℕ} (m : w ∈ named l) :
    w ∈ (Keygen.gives p l (node G w).ready.val).map (·.1.val) := by
  have g := grows_of_keeps K
  have key {ring u n r} (y : Giv c ring u n r) (z : u ∈ (Keygen.gives p l r).map (·.1)) :
      u.val ∈ (Keygen.gives p l (node G u.val).ready.val).map (·.1.val) := by
    rw [(g.wired y.1.2).2]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 z
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  have tri {x : Factors} {a b d r} (y : Three c x a b d r) (z : ∀ u ∈ x.val, u ∈ (Keygen.gives p l r).map (·.1)) (m : w ∈ nats x.val) :
      w ∈ (Keygen.gives p l (node G w).ready.val).map (·.1.val) := by
    obtain ⟨u, v, s, e⟩ := List.length_eq_three.1 (show x.val.length = 3 by simp)
    simp only [Three, e] at y
    simp only [nats, e, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at m z
    rcases m with rfl | rfl | rfl
    exacts [key y.1 z.1, key y.2.1 z.2.1, key y.2.2 z.2.2]
  have fac {x : Factors} {r} (e : factorsAt l r = some x) : ∀ u ∈ x.val, u ∈ (Keygen.gives p l r).map (·.1) := fun u hu =>
    List.mem_map.2 ⟨(u, formCount r), List.mem_append_left _ (by simpa [e] using hu), rfl⟩
  have two {a : Array Wire 2#usize} (m : w ∈ nats a.val) : w = (a.val[0]).val ∨ w = (a.val[1]).val := by
    obtain ⟨u, v, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
    simpa [nats, e, eq_comm] using m
  simp only [named, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at m
  rcases m with (((((((⟨x, hx, rfl⟩ | m) | m) | ⟨x, hx, m⟩) | m) | rfl) | ⟨x, hx, m⟩) | m) | ⟨x, hx, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact key (h.moved.2 k hk).1 (by simp [Keygen.gives, sized_fst]; exact .inr (.inl ⟨_, hx⟩))
  · refine tri h.gamma.1 (fun u hu => ?_) m
    obtain ⟨a, b, d, e⟩ := List.length_eq_three.1 (show l.gamma.1.val.length = 3 by simp)
    simp only [Keygen.gives, List.map_append, List.mem_append, e] at hu ⊢
    exact .inr (.inr (by simpa using hu))
  · rcases two m with rfl | rfl
    exacts [key h.spread.1 (by simp [Keygen.gives, zip2]), key h.spread.2.1 (by simp [Keygen.gives, zip2])]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have y := (h.picks k (by omega)).1
    rw [getElem!_pos _ k hk] at y
    exact tri y (fac (by rw [factorsAt, if_pos (by omega), Nat.add_sub_cancel, getElem!_pos _ k hk])) m
  · exact tri h.picked.1 (fac (by simp [factorsAt])) m
  · exact key h.masked.1 (by simp [Keygen.gives])
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have y := (h.tests k (by omega)).1
    rw [getElem!_pos _ k hk] at y
    exact tri y (fac (by rw [factorsAt, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, getElem!_pos _ k hk])) m
  · rcases two m with rfl | rfl
    exacts [key h.verdict.1 (by simp [Keygen.gives, zip2]), key h.verdict.2.1 (by simp [Keygen.gives, zip2])]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact key (h.t.2 k hk).1 (by simp [Keygen.gives, sized_fst]; exact .inr ⟨_, hx⟩)
theorem Laid.rounds (hp : Loose p) (R : Plain G) : 15 ≤ rounds G := by
  have g := grows_of_keeps K
  have x := h.t.2 0 (by have := hp.sizes; rw [h.t.1]; omega)
  obtain ⟨s, hs, f, hf, m⟩ := g.read x.2.2
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hs
  have S := R.steps q hq
  unfold StepOk at S
  rw [step, getElem!_pos _ q hq] at S
  obtain ⟨-, -, -, -, a, -, -, -, -, -, -, -, -, -, -, b, -⟩ := S
  have := (b f hf).2.2 _ (List.mem_append_left _ m)
  have := (g.wired x.1.1.2).2
  omega
end
/-- On all sets the script starts from an empty program, which is guarded and does not pack under a sealed profile. -/
abbrev first (p : Profile) (t : seed_engine.keys.Terms) : Program := unpacked t
  ⟨Script.set (everyone p), 0#u32, Script.set (Keygen.wide₀ p), Script.set (Keygen.narrow₀ p), decide (Folds p)⟩ (Guarded p) (Script.set (everyone p))
theorem plannedOn_eq (E : Engine) (W : Words64) (hp : OnAllSets p) {t} (s : Serves t p) : Keygen.plannedOn p t = (do
    let x ← Keygen.calls p (first p t)
    let y ← Program.finish x.2
    pure (match y with | .Ok plan => .Ok (plan, x.1) | .Err e => .Err e)) := by
  simp only [Keygen.plannedOn, if_pos (And.intro hp.toTabled s), if_pos hp.all, pure_bind]
  exact unpacked_eq E W (hp.valid s) _

theorem plannedOn_ok [X : Ext] (E : Engine) (L : Larger) : PlannedOn := by
  intro W p t cv
  by_cases c : Tabled p ∧ Serves t p
  swap
  · rw [Keygen.plannedOn, if_neg c]; exact .ret fun _ _ e => by cases e
  have hp : OnAllSets p ∧ Serves t p := ⟨cv c.1, c.2⟩
  have v := hp.1.valid hp.2
  rw [plannedOn_eq E W hp.1 hp.2]
  obtain ⟨s₀, pc, -⟩ := unpacked_facts (c := first p t) rfl v (hp.1.one_slot hp.2)
  generalize first p t = c₀ at s₀ pc
  have ev : (Script.set (everyone p)).val = everyone p := Nat.mod_eq_of_lt (everyone_le hp.1)
  refine spec_bind (calls_ok E L W hp.1.toLoose (s₀.mono (by omega))) ?_
  rintro ⟨l, c⟩ ⟨h, go, x, len⟩
  have g := go.goes
  obtain ⟨k, -, b⟩ := h.built
  obtain ⟨f1, f2⟩ := E.closes W c k b
  rw [f1, bind_tc_ok]
  cases hG : Build.finish c with
  | none => exact .ret fun _ _ e => by cases e
  | some G =>
    obtain ⟨r1, r2, r3, K, -⟩ := f2 G hG
    refine .ret fun _ _ e => ?_
    cases e
    have et : G.terms = t := K.fixed.1.trans (g.1.fixed.1.trans (by rw [pc]; rfl))
    have ep := K.fixed.2.1.trans (g.1.fixed.2.trans (congrArg (·.parties) pc))
    have sl := congrArg (Option.map fun x => (x.1.val, x.2)) (K.seals.trans (Build.seals_of_kind g.2.2.1))
    rw [pc, Option.map_map] at sl
    have gr := grows_of_keeps K
    refine ⟨hp.1, et, r1, r2, ⟨?_, by rw [ep]; rfl, et ▸ hp.2⟩, x.reads K r2, x.sees K, x.gives K, grows_opened gr x.rho,
      ⟨x.t.1, fun k hk => grows_opened gr (x.t.2 k hk).2.1⟩, x.rounds K hp.1.toLoose r1.plain,
      ⟨r3, Option.map_eq_none_iff.1 (K.link.trans (if_pos h.bare.2))⟩, fun w hw op => ?_,
      sl.trans (by split <;> simp [ev])⟩
    swap
    · obtain ⟨a, m⟩ := only_finish h hG K (go.frame (fun _ => False) fun u hu => by rw [pc] at hu; simp [Build.new, Build.vec] at hu) w hw op
      exact ⟨a, x.due K len (m.resolve_left id)⟩
    rw [preparers, ep]
    exact ev
theorem planned_ok [X : Ext] (E : Engine) (L : Larger) : Planned := by
  intro W p t
  by_cases c : Listed p ∧ Serves t p
  · rw [← Keygen.Proof.plannedOn_old fun _ => c.1]
    exact spec_mono (plannedOn_ok E L W p t fun _ => c.1.onAllSets) fun _ h G l e => ⟨c.1, (h G l e).2⟩
  · rw [Keygen.planned, if_neg c]; exact .ret fun _ _ e => by cases e

end Refine.Frazil.Joined.Key
