import Sponge.FiveGames
import Sponge.Core
import Model.PF.Prod
/-! Controls of the statement on five oracles, and its second direction. No theorem uses them. -/
namespace Threshold.Sponge.Five.Control
open Skel Skel.Dist Classical
open E2E (Y unifT)
attribute [local irreducible] unifT perms

/-- A uniform chunk meets a given one with chance 2^-512. -/
theorem point (z : Y) : (unif (MM.univ Y)).E (fun y => ind (decide (z = y))) = 1 / 2 ^ 512 := by
  have c : (MM.univ Y).length = 2 ^ 512 := by
    show MM.card Y = _
    rw [MM.card_fun, MM.card_fin, MM.card_fin]; decide +kernel
  have := lsum_ite_eq (MM.nodup_univ (α := Y)) (MM.mem_univ z) fun _ => (1 : Rat)
  rw [E_unif, c, lsum_congr (g := fun x => if z = x then 1 else 0) fun x _ => by simp [ind], this]
  decide +kernel
theorem sure {T : List (St × St)} (h : Start T) {f : (St → St) → Rat} (e : ∀ π, f π = 1) : (perms T).E f = 1 :=
  (E_congr _ e).trans (start_mass h)
theorem gap : ¬ (1 : Rat) ≤ 1 / 2 ^ 512 + term 2 := by decide +kernel

/-- SHAKE256 and SHA3-256 of the empty string, and the one block that SHAKE256 absorbs for it. -/
def shake : XQ := (.shake256, [], 0)
def sha : XQ := (.shake128, .replicate 168 0 ++ [0], 0)
def first : St := mix (fun _ => 0) ((padded .shake256 []).take 136)
theorem admitted : Upto 1 shake ∧ Upto 1 sha :=
  ⟨⟨⟨nofun, nofun⟩, by decide +kernel⟩, ⟨⟨by unfold IsBytes sha; decide +kernel, fun _ => .inr ⟨0, by decide, [], rfl⟩⟩, by decide +kernel⟩⟩

/-- Calls the permutation on the block, asks the chunk, and compares. -/
noncomputable def match1 : Dis := .ask (.inr (true, first)) fun a => .ask (.inl shake) fun b =>
  .ret (decide (a.map id (fun s (i : Fin 64) => s (.ofNat 200 i)) = b.swap.map (fun _ _ => 0) id ∧ a.isRight ∧ b.isLeft))
theorem chunk (π : St → St) : sponge π shake = fun i : Fin 64 => π first (.ofNat 200 i) := funext fun i => by
  have r : rate .shake256 [] = 136 := by decide
  have l : (padded .shake256 []).length / 136 = 1 := by decide +kernel
  have a : (64 * 0 + i.val) / 136 = 0 := by omega
  have b : (64 * 0 + i.val) % 136 = i.val := by omega
  simp only [shake, sponge_eq, r, l, a, b, Nat.repeat, absorb, first]
theorem match1_paid (π) : Paid (Upto 1) π match1 [] 2 :=
  ⟨by decide, admitted.1, [shake], fun p m => ⟨0, by rw [List.mem_singleton.1 m]; exact ⟨Nat.le_refl _, List.mem_singleton.2 rfl⟩⟩, by decide +kernel⟩
theorem match1_real {T} (h : Start T) : real T match1 = 1 := sure h fun π => by
  simp [match1, Prog.run, Pr, world, answer, chunk, E_bind, E_pure]
/-- **A simulator that asks no oracle fails**, against a distinguisher that keeps the premises. -/
theorem mute_fails : ¬ Indifferentiable (fun _ _ => none) (Upto 1) fun _ N => term N := fun h => gap (by
  have k := h.1 [] match1 2 (.inl rfl) fun π _ => match1_paid π
  rw [match1_real (.inl rfl)] at k
  refine Rat.le_trans k (Rat.add_le_add_right.2 ?_)
  simp only [ideal, match1, Prog.via, both, Sim.step5, Sim.start, List.find?_nil, Prog.map, Prog.bind, Prog.run, Pr, E_bind, E_pure]
  refine E_le_const _ (by decide +kernel) fun u _ => ?_
  rw [E_lazy_none rfl, ← point fun i => u (.ofNat 200 i)]
  exact le_of_eq' (E_congr _ fun y => by simp))
/-- The simulator of the lemma passes this test, but for the term. -/
theorem capped_passes : 1 ≤ ideal (capped 1) pinned match1 + term 2 :=
  match1_real (.inr rfl) ▸ (indifferentiable 1).1 pinned match1 2 (.inr rfl) fun π _ => match1_paid π

/-- As real, with the functions O π. -/
noncomputable def realBy (O : (St → St) → XQ → Y) (T : List (St × St)) (D : Dis) : Rat :=
  (perms T).E fun π => (D.run (fun (_ : Unit) q => .pure (Sum.map (O π) (answer π) q, ())) ()).Pr (·.1)
theorem realBy_sponge : realBy sponge = real := rfl
/-- The five functions, but SHA3-256 has the suffix of SHAKE256. -/
def merged (π : St → St) : XQ → Y := fun (d, M, j) =>
  if d = .shake128 ∧ 168 ≤ M.length ∧ M.getD 168 0 = 0 then sponge π (.shake256, M.drop 169, j) else sponge π (d, M, j)
noncomputable def twins : Dis := .ask (.inl shake) fun a => .ask (.inl sha) fun b => .ret (decide (a = b))
theorem twins_paid (π) : Paid (Upto 1) π twins [] 2 :=
  ⟨admitted.1, admitted.2, [sha, shake], fun p m => ⟨0, by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨Nat.le_refl _, List.mem_cons_self⟩
    · rw [List.mem_singleton.1 m]; exact ⟨Nat.le_refl _, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩, by decide +kernel⟩
/-- **Functions that share a suffix fail, for each rule of the simulator**, against a distinguisher that keeps the premises. -/
theorem merged_fails (next : Rule) {T} (h : Start T) :
    (∀ π, Paid (Upto 1) π twins [] 2) ∧ ¬ realBy merged T twins ≤ ideal next T twins + term 2 := ⟨twins_paid, fun k => gap (by
  have e : ∀ π, merged π sha = merged π shake := fun π => by
    rw [merged.eq_1, merged.eq_1, if_pos (by decide +kernel), if_neg (by decide)]; rfl
  rw [show realBy merged T twins = 1 from sure h fun π => by simp [twins, Prog.run, Pr, e, E_bind, E_pure]] at k
  refine Rat.le_trans k (Rat.add_le_add_right.2 ?_)
  simp only [ideal, twins, Prog.via, both, Prog.bind, Prog.run, Pr, E_bind, E_pure]
  rw [E_lazy_none rfl]
  refine E_le_const _ (by decide +kernel) fun y _ => ?_
  rw [E_lazy_none (by simp only [look]; exact if_neg fun e => by cases congrArg (·.1) e), ← point y]
  exact le_of_eq' (E_congr _ fun y => by simp))⟩

/-- All coins have mass 1. -/
def Total {Q A α : Type} : Prog Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ a, Total (k a)
  | .coin d k => d.mass = 1 ∧ ∀ b, Total (k b)
section
variable {Q A Q' A' α β σ : Type}
theorem Total.bind {T : Prog Q A α} {f : α → Prog Q A β} (h : Total T) (k : ∀ x, Total (f x)) : Total (T.bind f) := by
  induction T with
  | ret x => exact k x
  | ask q c ih => exact fun a => ih a (h a)
  | coin d c ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem Total.via {impl : σ → Q → Prog Q' A' (A × σ)} (k : ∀ s q, Total (impl s q)) {T : Prog Q A α} (h : Total T) : ∀ s, Total (T.via impl s) := by
  induction T with
  | ret x => exact fun _ => trivial
  | ask q c ih => exact fun s => (k s q).bind fun r => ih _ (h _) _
  | coin d c ih => exact fun s => ⟨h.1, fun b => ih b (h.2 b) s⟩
theorem Total.mass {st : Step σ Q A} (k : ∀ s q, (st s q).mass = 1) {T : Prog Q A α} (h : Total T) : ∀ s, (T.run st s).mass = 1 := by
  unfold Dist.mass at *
  induction T with
  | ret x => exact fun _ => E_pure ..
  | ask q c ih => exact fun s => by rw [Prog.run, E_bind]; exact (E_congr _ fun r => ih r.1 (h _) r.2).trans (k s q)
  | coin d c ih => exact fun s => by rw [Prog.run, E_bind, E_congr _ fun b => ih b (h.2 b) s]; exact h.1
theorem flip {d : Dist α} (m : d.mass = 1) (p : α → Bool) : d.E (fun x => ind (!p x)) = 1 - d.Pr p := by
  rw [← m, Dist.mass, Pr, ← E_sub]
  exact E_congr _ fun x => by cases p x <;> decide +kernel
theorem via_map (impl : σ → Q → Prog Q' A' (A × σ)) (f : α → β) (T : Prog Q A α) : ∀ s,
    (T.map f).via impl s = (T.via impl s).map fun r => (f r.1, r.2) := by
  induction T with
  | ret x => exact fun _ => rfl
  | ask q k ih => intro s; simp only [Prog.map, Prog.bind, Prog.via, Orc.bind_bind] at ih ⊢; simp only [ih]
  | coin d k ih => intro s; simp only [Prog.map, Prog.bind, Prog.via] at ih ⊢; simp only [ih]
end
theorem asks_total (f : Nat → XQ) : ∀ l : List Nat, Total (l.mapM fun j => (Prog.ask (f j) .ret : Orc Y))
  | [] => trivial
  | j :: l => by
    rw [List.mapM_cons]
    exact Total.bind (T := .ask (f j) .ret) (fun _ => trivial) fun _ => (asks_total f l).bind fun _ => trivial
theorem both_total (next : Rule) (s : Sim) : ∀ q, Total (both next s q)
  | .inl _ => fun _ => trivial
  | .inr (true, x) => by
    refine Total.bind ?_ fun _ => trivial
    rw [Sim.step5]
    split
    · trivial
    · refine ⟨E2E.PF.unifT_mass, fun u => ?_⟩
      split
      · trivial
      · next p _ =>
        refine Total.bind ?_ fun _ => trivial
        cases parse p
        · trivial
        · exact (asks_total _ _).bind fun _ => trivial
  | .inr (false, y) => by
    refine Total.bind ?_ fun _ => trivial
    rw [Sim.step5]
    split
    · trivial
    · exact ⟨E2E.PF.unifT_mass, fun _ => trivial⟩
theorem paid_not {fit π} {D : Dis} : ∀ {l n}, Paid fit π D l n → Paid fit π (D.map not) l n := by
  induction D with
  | ret x => exact id
  | coin d k ih => exact fun h b m => ih b (h b m)
  | ask q k ih => cases q <;> exact fun h => ⟨h.1, ih _ h.2⟩
/-- **The other direction**, for queries of at most L calls and a distinguisher whose coins all have mass 1: the two chances differ by the term at most. -/
theorem both_ways (L : Nat) {T D N} (h : Start T) (t : Total D) (p : ∀ π, (perms T).Supp π → Paid (Upto L) π D [] N) :
    real T D ≤ ideal (capped L) T D + term N ∧ ideal (capped L) T D ≤ real T D + term N := by
  refine ⟨(indifferentiable L).1 T D N h p, ?_⟩
  have k := (indifferentiable L).1 T (D.map not) N h fun π s => paid_not (p π s)
  have a : real T (D.map not) = 1 - real T D := by
    unfold real
    rw [← start_mass h, Dist.mass, ← E_sub]
    exact E_congr _ fun π => (Prog.E_run_map ..).trans (flip (t.mass (fun _ _ => E_pure ..) _) _)
  have b : ideal (capped L) T (D.map not) = 1 - ideal (capped L) T D := by
    unfold ideal
    rw [via_map]
    refine (Prog.E_run_map ..).trans (flip ((t.via (both_total _) _).mass (fun τ x => ?_) _) _)
    cases e : look τ x
    · exact (E_lazy_none e _).trans (mass_unif E2E.PF.univ_ne)
    · exact E_lazy_some e _
  rw [a, b] at k
  grind
end Threshold.Sponge.Five.Control
/-- info: 'Threshold.Sponge.Five.Control.mute_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Sponge.Five.Control.mute_fails
/-- info: 'Threshold.Sponge.Five.Control.merged_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Sponge.Five.Control.merged_fails
/-- info: 'Threshold.Sponge.Five.Control.both_ways' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Sponge.Five.Control.both_ways
