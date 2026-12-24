import Gyre.Records.Proof.FollowPick
import Gyre.Records.Proof.Frame
/-! # The shares that a resharing has sent stay noted -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The transcript `U` begins with the dealings of `V`, and is at least `n` events long. -/
def Script.Past (V U : Script p π) (n : ℕ) : Prop := U.D = V.D ∧ U.heads = V.heads ∧ n ≤ U.rest.length
/-- A process that has sent the shares of a resharing is past that place, and the table holds the shares of the honest newcomers. -/
def Noted (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (s : State p π) (gf : ℕ → Party p → Vec 5 Fq) : Prop :=
  ∀ (n : ℕ) (x : Proc p π), s.procs[n]? = some x → ∀ old R r, x.job = .reshare old R r → ∀ V, .shares V [] ∈ x.said →
    (∃ U ∈ x.script, V.Past U 3) ∧ ∃ v k, (place Γ H E s { x with script := some V }).1 = .tell v k ∧
      ∀ j ∉ p.C, gf n j = fun k : Fin (5 * 256) => (slice v j).getD k 0
theorem place_show {s : State p π} {x : Proc p π} {old R r v nt k} (hj : x.job = .reshare old R r) :
    (place Γ H E s x).1 ≠ .show v nt k := fun h => by
  unfold place at h
  split at h
  · rename_i V _ _ _
    simp only [hj, Job.task, Reshare.program_reshare] at h
    split at h
    · rcases Reshare.moveRest_run (S := Fq) (Reshare.gifts R.com _ _) V.rest with ⟨-, e⟩ | ⟨-, e⟩ | ⟨a, e⟩ | ⟨-, -, -, e⟩ <;> rw [e] at h <;> cases h
    · rw [Plan.stop_run] at h; cases h
  · cases h
theorem stored_stays {s t : State p π} (h : s.disk <+: t.disk) {i a} (c : (s.stored i a).isSome) : t.stored i a = s.stored i a := by
  obtain ⟨l, e⟩ := h
  unfold State.stored at *
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ c)
  rw [← e, List.find?_append, hy]; rfl
theorem place_prefix {s t : State p π} (h : s.disk <+: t.disk) {x : Proc p π} (c : ∀ a ∈ x.job.name, (s.stored x.party a).isSome) :
    place Γ H E t x = place Γ H E s x := by
  have : x.job.name.bind (t.stored x.party) = x.job.name.bind (s.stored x.party) := by
    cases e : x.job.name with
    | none => rfl
    | some a => exact stored_stays h (c a e)
  unfold place; rw [this]
/-- A step extends the transcript, and a resharing claims shares only as it sends them. -/
def Proc.Goes (s : State p π) (mv : Move p π) (x y : Proc p π) : Prop := y.party = x.party ∧ y.job = x.job ∧ y.members = x.members ∧
  (∀ U ∈ x.script, y.points = x.points ∧ ∃ U' ∈ y.script, U.Past U' U.rest.length) ∧
  ∀ old R r, x.job = .reshare old R r → ∀ V, .shares V [] ∈ y.said → .shares V [] ∈ x.said ∨
    (∃ n, mv = .release n) ∧ x.script = some V ∧ y.script = some (V.push .told) ∧ ∃ v k, (place Γ H E s x).1 = .tell v k
theorem test_said (x : Proc p π) (sid D h s a) : Leaves (fun y => y.2.party = x.party ∧ y.2.job = x.job ∧ y.2.members = x.members ∧ y.2.said = x.said)
    (test enc x sid D h s a) := by
  unfold test
  refine lv_seq _ fun _ => lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ => lv_seq _ fun ok => lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ => ?_
  refine lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ => lv_seq _ fun keys => ?_
  refine lv_ite (fun _ => lv_seq _ fun _ => ⟨rfl, rfl, rfl, rfl⟩) fun _ => lv_seq _ fun pts => lv_pure ?_
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem step_goes (n : ℕ) (x : Proc p π) (sid e mv) (s : State p π) :
    Leaves (fun y => y.2.procs = s.procs ∨ ∃ w, y.2.procs = s.procs.set n w ∧ Proc.Goes (Γ := Γ) (H := H) (E := E) s mv x w)
      (step enc Γ H E n x sid e mv s) := by
  have stay (U : Script p π) (h : U ∈ x.script) : x.points = x.points ∧ ∃ U' ∈ x.script, U.Past U' U.rest.length := ⟨rfl, U, h, rfl, rfl, le_rfl⟩
  have tail {V c} (h : ∀ V, c ≠ .shares V []) (m : Claim.shares V [] ∈ c :: x.said) : Claim.shares V [] ∈ x.said :=
    (List.mem_cons.1 m).resolve_left (h V).symm
  unfold step
  rcases hp : place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · cases x.own.bind _ with
    | none => exact .inl rfl
    | some w => exact lv_seq _ fun _ => lv_ite (fun _ => .inl rfl) fun _ => lv_seq _ fun _ => .inl rfl
  · exact lv_ite (fun _ => lv_map _ fun _ => .inl rfl) fun _ => .inl rfl
  · exact lv_ite (fun _ => .inl rfl) fun _ => lv_map _ fun _ => .inr ⟨_, rfl, rfl, rfl, rfl, stay, fun _ _ _ _ _ m => .inl (tail (by simp) m)⟩
  · exact lv_map _ fun _ => by split <;> exact .inl rfl
  · refine lv_ite (fun _ => .inl rfl) fun c => lv_map' (lv_mono (test_said x ..) fun y h => .inr ⟨_, rfl, h.1, h.2.1, h.2.2.1,
      fun U hU => (c (.inr (by rw [hU]; rfl))).elim, fun _ _ _ _ _ m => .inl (h.2.2.2 ▸ m)⟩)
  · split
    · next V _ hV =>
      have next (e) (U : Script p π) (h : U ∈ x.script) : x.points = x.points ∧ ∃ U' ∈ some (V.push e), U.Past U' U.rest.length := by
        obtain rfl : V = U := Option.some.inj (hV.symm.trans h)
        exact ⟨rfl, _, rfl, rfl, rfl, by simp [Script.push]⟩
      split
      · exact lv_ite (fun _ => lv_map _ fun _ => .inl rfl) fun _ => .inl rfl
      · refine lv_pure ?_; dsimp only; split; exacts [.inr ⟨_, rfl, rfl, rfl, rfl, next _, fun _ _ _ _ _ m => .inl m⟩, .inl rfl]
      · exact lv_map _ fun _ => .inr ⟨_, rfl, rfl, rfl, rfl, next _, fun _ _ _ _ _ m => .inl m⟩
      · exact lv_map _ fun _ => .inr ⟨_, rfl, rfl, rfl, rfl, stay, fun _ _ _ _ _ m => .inl (tail (by simp) m)⟩
      · refine lv_map _ fun _ => ?_; dsimp only; split; exacts [.inr ⟨_, rfl, rfl, rfl, rfl, next _, fun _ _ _ _ _ m => .inl m⟩, .inl rfl]
      · exact .inr ⟨_, rfl, rfl, rfl, rfl, next _, fun _ _ _ _ _ m => .inl m⟩
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only
        split <;> exact .inr ⟨_, rfl, rfl, rfl, rfl, stay, fun _ _ _ hj => (place_show hj (congrArg Prod.fst hp)).elim⟩
      · split
        · refine lv_seq _ fun o => ?_
          split
          · refine lv_seq _ fun _ => .inr ⟨_, rfl, rfl, rfl, rfl, next _, fun _ _ _ _ W m => (List.mem_cons.1 m).symm.imp id fun e => ?_⟩
            cases e; exact ⟨⟨_, rfl⟩, hV, rfl, _, _, congrArg Prod.fst hp⟩
          · exact .inl rfl
        · next c =>
          refine lv_seq _ fun _ => lv_pure ?_; dsimp only
          split <;> exact .inr ⟨_, rfl, rfl, rfl, rfl, next _, fun _ _ _ hj => (c _ _ _ hj).elim⟩
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split
        · split <;> exact .inr ⟨_, rfl, rfl, rfl, rfl, next _, fun _ _ _ _ _ m => .inl m⟩
        · exact .inl rfl
      · exact .inl rfl
    · exact .inl rfl
/-- Noting leaves the shares of earlier releases alone. -/
theorem Noted.note {s : State p π} {gf} (N : Noted Γ H E s gf) (mv) : Noted Γ H E s (noted Γ H E s gf mv) := by
  rcases noted_cases (Γ := Γ) (H := H) (E := E) s mv with h | ⟨n, x, v, k, old, R, r, rfl, a, b, c⟩
  · rwa [h]
  rw [noted_tell a b c]
  intro m y hy old' R' r' hj V hV
  obtain ⟨⟨U, hU, l⟩, w⟩ := N m y hy old' R' r' hj V hV
  by_cases e : m = n
  · subst e; obtain rfl : x = y := Option.some.inj (a.symm.trans hy)
    have := (place_tell c hU b).1; have := l.2.2; omega
  · exact ⟨⟨U, hU, l⟩, by rwa [update_of_ne e]⟩
theorem Noted.same {s t : State p π} {gf} (N : Noted Γ H E s gf) (d : s.disk <+: t.disk)
    (holds : ∀ (n : ℕ) (x : Proc p π), s.procs[n]? = some x → ∀ a ∈ x.job.name, (s.stored x.party a).isSome)
    (h : ∀ (n : ℕ) (y : Proc p π), t.procs[n]? = some y → s.procs[n]? = some y ∨ y.said = []) : Noted Γ H E t gf :=
  fun n y hy old R r hj V hV => by
    rcases h n y hy with e | e
    · rw [place_prefix d (x := { y with script := some V }) (holds n y e)]; exact N n y e old R r hj V hV
    · simp [e] at hV
/-- Every move other than dealing keeps the notes, if they were taken before it. -/
theorem drive_noted {s : State p π} {gf} (N : Noted Γ H E s gf) {mv : Move p π} (hm : ¬ mv matches .deal ..) (hg : noted Γ H E s gf mv = gf)
    (holds : ∀ (n : ℕ) (x : Proc p π), s.procs[n]? = some x → ∀ a ∈ x.job.name, (s.stored x.party a).isSome) :
    Leaves (fun y => s.disk <+: y.2.disk → Noted Γ H E y.2 gf) (drive enc Γ H E mv s) := by
  have same {t : State p π} (e : t.procs = s.procs) (d : s.disk <+: t.disk) : Noted Γ H E t gf := N.same d holds fun _ _ h => .inl (e ▸ h)
  have steps (h : mv.Steps) : Leaves (fun y => s.disk <+: y.2.disk → Noted Γ H E y.2 gf) (drive enc Γ H E mv s) := by
    rw [drive_steps enc Γ H E h]
    cases hx : s.procs[mv.proc]? with
    | none => exact same rfl
    | some x =>
      rw [Option.elim_some]
      cases hM : x.members with
      | none => exact same rfl
      | some M =>
        refine lv_mono (step_goes mv.proc x (x.job, M.1) M.2 mv s) fun y h d => h.elim (same · d) fun ⟨w, e, g1, g2, g3, g4, g5⟩ m u hu old R r hj V hV => ?_
        rw [e] at hu
        by_cases c : mv.proc = m
        swap
        · rw [List.getElem?_set_ne c] at hu
          rw [place_prefix d (x := { u with script := some V }) (holds m u hu)]; exact N m u hu old R r hj V hV
        subst c
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hu; obtain rfl : w = u := Option.some.inj hu
        have pl (e : w.points = x.points) : place Γ H E y.2 { w with script := some V } = place Γ H E s { x with script := some V } := by
          rw [← place_prefix d (x := { x with script := some V }) (holds _ x hx)]; simp only [place, g1, g2, g3, e]
        rcases g5 old R r (g2 ▸ hj) V hV with o | ⟨⟨k, rfl⟩, a, b, v, k', f⟩
        · obtain ⟨⟨U, hU, l⟩, f⟩ := N _ x hx old R r (g2 ▸ hj) V o
          obtain ⟨e1, U', hU', l'⟩ := g4 U hU
          exact ⟨⟨U', hU', l'.1.trans l.1, l'.2.1.trans l.2.1, l.2.2.trans l'.2.2⟩, pl e1 ▸ f⟩
        · refine ⟨⟨_, b, rfl, rfl, by simp [Script.push, (place_tell (g2 ▸ hj) a f).1]⟩, v, k', ?_, fun j hj' => ?_⟩
          · rw [pl (g4 V a).1, ← a]; exact f
          · rw [← hg, noted_tell (n := k) hx f (g2 ▸ hj)]; simp only [Move.proc, update_self, if_neg hj']
  cases mv with
  | deal => simp at hm
  | enrol => exact lv_map _ fun _ => same rfl
  | draw =>
    rw [drive_draw]; split
    · exact lv_seq _ fun _ => lv_seq _ fun _ => same rfl
    · exact same rfl
  | start i job links =>
    rw [drive_start]
    cases hb : s.seeds.slot _ with
    | none => exact same rfl
    | some b =>
      refine lv_seq _ fun _ => lv_ite (fun h => lv_seq _ fun _ => lv_seq _ fun _ d => N.same d holds fun n y hy => ?_) fun _ => same rfl
      dsimp only at hy; rw [List.getElem?_append] at hy; split at hy
      · exact .inl hy
      · exact .inr (by rw [List.mem_singleton.1 (List.mem_of_getElem? hy)])
  | receive j sid V =>
    rw [drive_receive]
    refine lv_map _ fun o => ?_
    rcases settle_cases s j sid V o with e | ⟨_, _, _, _, _, -, -, -, e⟩ <;> rw [e] <;> exact same rfl
  | status n => obtain ⟨o, e⟩ := drive_status enc Γ H E n s; rw [e]; exact same rfl
  | _ => exact steps trivial
end Gyre.Records
