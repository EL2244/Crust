import Moulin.Proof.Majority.Roster.FourPlan
import MoulinUnaided.Proof.Box.CalmBaseDeal
import MoulinUnaided.Proof.Box.KeyFactCalls
import MoulinUnaided.Proof.Box.KeyFactStep
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {s : State G} {m : Sim G} {l : List ℕ}

def State.Still (s s' : State G) : Prop := s'.runs = s.runs ∧ s'.held = s.held
theorem still_after (r j u L y yq k) : Yields (fun o => ∀ z ∈ o, s.Still z.2) (s.after r j u L y yq k) := by
  cases k with
  | rho => exact .any fun _ => .any fun _ => .pure (on_some ⟨rfl, rfl⟩)
  | serve => exact .pure (on_some ⟨rfl, rfl⟩)
  | weights => exact .any fun _ => .pure (on_some ⟨rfl, rfl⟩)
  | _ =>
    refine .pure ?_
    split_ifs
    · exact on_some ⟨rfl, rfl⟩
    · nofun
theorem still_net (r j x) : Yields (fun o => s.Still o.2) (answer (.net r j x) s) := by
  refine .onRun (P := s.Still) ⟨rfl, rfl⟩ fun u _ => ?_
  unfold State.step
  dsimp only
  split
  iterate 4 exact .pure (on_some ⟨rfl, rfl⟩)
  · refine .pure ?_
    split_ifs
    · exact on_some ⟨rfl, rfl⟩
    · nofun
  · exact Yields.passing fun _ => still_after ..
  · refine .pure ?_
    split_ifs
    · exact on_some ⟨rfl, rfl⟩
    · nofun
  · exact Yields.passing fun _ => .any fun _ => .pure (on_some ⟨rfl, rfl⟩)
  · exact .pure (on_some ⟨rfl, rfl⟩)
  · exact .pure nofun
theorem still_relay (r j L) : Yields (fun o => s.Still o.2) (answer (.relay r j L) s) := by
  refine .onRun (P := s.Still) ⟨rfl, rfl⟩ fun u _ => ?_
  unfold State.follow
  split
  · exact Yields.passing fun _ => .any fun _ => .pure (on_some ⟨rfl, rfl⟩)
  · refine .pure ?_
    split_ifs
    · exact on_some ⟨rfl, rfl⟩
    · nofun
  · exact .pure nofun
theorem still_turn (c x) : Yields (fun o => s.Still o.2) (answer (.turn c x) s) := by
  refine .onWave (P := s.Still) ⟨rfl, rfl⟩ fun u a _ => ?_
  unfold State.turn
  dsimp only
  split
  · refine .any fun _ => .pure ?_
    split_ifs
    all_goals exact on_some ⟨rfl, rfl⟩
  · exact .pure (on_some ⟨rfl, rfl⟩)
  · exact .pure (on_some ⟨rfl, rfl⟩)
  · exact .pure nofun
theorem still_unpad (c) : Yields (fun o => s.Still o.2) (answer (.unpad c) s) := by
  refine .onWave (P := s.Still) ⟨rfl, rfl⟩ fun u a _ => .pure ?_
  unfold State.unpad
  split
  any_goals split_ifs
  any_goals exact on_some ⟨rfl, rfl⟩
  all_goals nofun

def Sim.Bent (m : Sim G) (l : List ℕ) : Prop := ∀ r, ∀ u ∈ m.s.runs[r]?, u.Keying → r ∉ l →
  OnCurve u.home (-(m.told r).d) fun j => (m.s.held r j).1
theorem Sim.Bent.still (h : m.Bent l) {m' : Sim G} (e : m.s.Still m'.s) (t : m'.told = m.told) : m'.Bent l := by
  unfold Sim.Bent; rw [e.1, e.2, t]; exact h
theorem Sim.Bent.start (h : m.Bent l) {m' : Sim G} {l' u t} (runs : m'.s.runs = m.s.runs ++ [u])
    (held : ∀ r ≠ m.s.runs.length, m'.s.held r = m.s.held r) (told : m'.told = update m.told m.s.runs.length t) (sub : l ⊆ l')
    (new : u.Keying → m.s.runs.length ∉ l' → OnCurve u.home (-t.d) fun j => (m'.s.held m.s.runs.length j).1) : m'.Bent l' := by
  intro r u' e k n
  rw [runs] at e
  rcases lt_trichotomy r m.s.runs.length with lt | rfl | lt
  · rw [held r lt.ne, told, update_of_ne lt.ne]
    exact h r u' ((List.getElem?_append_left lt).symm.trans e) k fun x => n (sub x)
  · obtain rfl : u = u' := by simpa using e
    rw [told, update_self]
    exact new k n
  · rw [Option.mem_def, List.getElem?_eq_none (by simp; omega)] at e; cases e
theorem points_curve (ok : G.Ok) {N : Named G} {P} {d : Dealt G (Sh G)} (sd : (d.map (value P)).Sound (G.t N.ρ) N.g)
    (off : OnCurve N.ρ 0 fun j p => N.off j (.inl p)) :
    OnCurve N.ρ (fun p => d.holds P N.off none (.inl p)) fun j p => d.holds P N.off (some j) (.inl p) :=
  ((Calm.sound_curve ok sd (.funLeft Fp Fp .inl)).add off).congr rfl fun _ _ => rfl
attribute [local irreducible] keygen in
theorem made_sound {x : Script G} {P ρ g} {o : KeygenOut G (Sh G)} (out : x.out (keygen G ρ g) = some o)
    (t : x.True P (keygen G ρ g)) : (o.deal.map (value P)).Sound (G.t ρ) g := by
  have := (sure_making ρ g).values (image_making (value_one P) ρ g) out t
  exact this
theorem hand_sound {x : Script G} {P ρ g} {o : ReshareOut G (Sh G)} (out : x.out (reshare G ρ g) = some o)
    (t : x.True P (reshare G ρ g)) : (o.deal.map (value P)).Sound (G.t ρ) g :=
  (sure_handing ρ g).values (image_handing (value P) ρ g) out t
theorem kept_out {p : Prop} [Decidable p] {n : ℕ} : l ⊆ (if p then l else n :: l) ∧ (n ∉ (if p then l else n :: l) → p) := by
  split_ifs with t
  · exact ⟨fun _ => id, fun _ => t⟩
  · exact ⟨List.subset_cons_self .., fun n => (n List.mem_cons_self).elim⟩

theorem Sim.Bent.judged (ok : G.Ok) (h : m.Bent l) (v) (x : Call G) (a b : State G) (e : a.runs.length = m.s.runs.length) :
    Yields (fun y => y.2.Bent (offs x y.1 a b l)) (Sim.judged v x m) := by
  cases x <;> simp only [Sim.judged]
  · exact .play (.map (.all fun _ => h))
  · refine .play ?_
    simp only [Box.answer, State.toss]
    split_ifs
    · exact .map (.all fun _ => h)
    · exact .pure h
  · unfold Sim.make
    split
    swap
    · exact .pure h
    next N _ _ o hc =>
    simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at hc
    obtain ⟨_, -, _, out, ⟨-, fits, -⟩, -, rfl⟩ := hc
    refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure
      (h.start rfl (fun _ h => update_of_ne h ..) rfl kept_out.1 fun _ n => ?_)
    have y := points_curve ok (made_sound out fits.1) (kept_out.2 (e ▸ n))
    simp only [State.addKeygen, State.start, State.keep, update_self]
    exact (onCurve_shift ok _ _).2 ((y.add (onCurve_const ok _)).congr (by rw [neg_zero, zero_sub, neg_neg]; rfl) fun _ _ => rfl)
  · unfold Sim.batch
    split
    swap
    · exact .pure h
    exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure
      (h.start rfl (fun _ _ => rfl) rfl (fun _ => id) False.elim)
  · unfold Sim.reshare
    split
    swap
    · exact .pure h
    next P k N _ _ o hc =>
    simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at hc
    obtain ⟨_, -, _, out, ⟨-, -, -, -, fits, -⟩, -, rfl⟩ := hc
    refine .any fun _ => .any fun _ => .any fun _ => .pure
      (h.start rfl (fun _ h => update_of_ne h ..) rfl kept_out.1 fun _ n => ?_)
    have y := points_curve ok (hand_sound out fits.1) (kept_out.2 (e ▸ n))
    simp only [State.addReshare, State.start, State.keep, update_self]
    exact (onCurve_shift ok _ _).2 (y.congr (sub_sub_cancel _ _) fun _ _ => rfl)
  · next r j x =>
    refine Yields.bind (P := (·.Bent l)) ?_ fun m' h => .play ((still_net ..).mono fun _ y => h.still y rfl)
    unfold Sim.before
    cases m.s.runs[r]? with
    | none => exact .pure h
    | some u =>
      simp only [Option.elim]
      split
      · split
        · exact .pure h
        · exact .pure h
        · split_ifs
          · exact .pure h
          · exact .map (.all fun _ => h)
        · exact .pure h
      · exact .pure h
  · exact .play ((still_relay ..).mono fun _ y => h.still y rfl)
  · split
    · exact .map (.all fun _ => h)
    · exact .play ((still_turn ..).mono fun _ y => h.still y rfl)
  · split
    · split_ifs
      · refine Yields.bind (P := (·.Bent l)) ?_ fun m' h => .play ((still_unpad ..).mono fun _ y => h.still y rfl)
        unfold Sim.aim
        dsimp only
        split
        · exact .map (.all fun _ => h)
        · exact .map (.all fun _ => h)
        · exact .map (.all fun _ => h)
        · exact .pure h
      · exact .pure h
    · exact .play ((still_unpad ..).mono fun _ y => h.still y rfl)
  · exact .play (.pure h)
end MoulinUnaided.Box
