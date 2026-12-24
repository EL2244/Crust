import Refine.SeedEngine.Proof.Run.Base
/-! # The calls that read the state -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}
namespace Tells
section
variable {m n c : ℕ} {ring : Ring} {d : store.Data} {v : Vec}
theorem asBits (h : IsVec m n ring c d v) : store.Data.words d ⦃ AsBits m n ring c v ⦄ := by
  refine spec_mono (words_spec d) fun l hl => ?_
  unfold AsBits
  split <;> rename_i e
  · obtain ⟨rfl, t⟩ := e; exact hl ▸ h.wordsOf t
  · cases d <;> first | exact hl | skip
    rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h.elim | exact absurd ⟨h.1, nofun⟩ e
theorem asResidues (h : IsVec m n ring c d v) : store.Data.residues d ⦃ AsResidues v ⦄ :=
  spec_mono (residues_spec d) fun _ hl => h.asResidues hl
theorem asP (h : IsVec m n ring c d v) : store.Data.p d ⦃ AsP v ⦄ :=
  spec_mono (dataP_spec d) fun l hl => by unfold AsP; rw [hl]; exact h.asP
theorem asK (h : IsVec m n ring c d v) : store.Data.k d ⦃ AsK ring v ⦄ := by
  refine spec_mono (dataK_spec d) fun l hl => ?_
  unfold AsK
  rw [hl]
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h.elim | (simp [ksOf, elsK, Vec.ks]; done) | skip
  · simp [ksOf, elsK, h.1]
  · rw [if_pos h.1]; exact h.2.2
theorem asF (h : IsVec m n ring c d v) : store.Data.f d ⦃ AsF v ⦄ := by
  refine spec_mono (dataF_spec d) fun l hl => ?_
  unfold AsF
  rw [hl]
  cases d <;> rcases v with _ | _ | _ | _ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> first | exact h.elim | exact ⟨h.2.2.1, h.2.2.2⟩ | exact ⟨nofun, rfl⟩
theorem asWide (h : IsVec m n ring c d v) : store.Data.wide d ⦃ AsWide m n c v ring ⦄ := by
  refine spec_mono (wide_spec d) fun l e => ?_
  cases d <;> cases v <;> first | exact h.elim | skip
  all_goals first
    | (obtain ⟨⟨n, rfl, -⟩, a, b, c⟩ := h; first | exact ⟨e ▸ a, e ▸ b, e ▸ c⟩ | exact ⟨by rw [e]; exact nofun, by rw [e]; rfl⟩)
    | (obtain ⟨rfl, -, b, c⟩ := h; first | exact ⟨e ▸ b, e ▸ c⟩ | exact ⟨by rw [e]; exact nofun, by rw [e]; rfl⟩)
    | (obtain ⟨rfl, -⟩ := h; exact ⟨by rw [e]; exact nofun, by rw [e]; rfl⟩)
    | (cases ring <;> exact ⟨by rw [e]; exact nofun, by rw [e]; rfl⟩)
/-- The same for public vectors, with lists of lane numbers among them. -/
theorem shownBits {u : Shown} (h : IsPublic m u d v) : store.Data.words d ⦃ AsBits m 1 u.ring u.count.val v ⦄ := by
  rcases h with h | ⟨c, a, rfl, -⟩
  · exact asBits h
  · refine spec_mono (words_spec _) fun l hl => ?_
    rw [AsBits, if_neg (by simp [c.2]), hl]
    rfl
theorem shownResidues {u : Shown} (h : IsPublic m u d v) : store.Data.residues d ⦃ AsResidues v ⦄ :=
  spec_mono (residues_spec d) fun _ hl => h.asResidues hl
theorem shownWide {u : Shown} (h : IsPublic m u d v) : store.Data.wide d ⦃ AsWide m 1 u.count.val v u.ring ⦄ := by
  rcases h with h | ⟨c, a, rfl, -, rfl⟩
  · exact asWide h
  · refine spec_mono (wide_spec _) fun l hl => ?_
    rw [c.2]
    exact ⟨by rw [hl]; exact nofun, by rw [hl]; rfl⟩
theorem looseEq (a : Kind) (j : Usize) : Kind.Insts.CoreCmpPartialEqKind.eq a (.Loose j) ⦃ b => (b = true ↔ a = .Loose j) ⦄ := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant, lift]
theorem gets_spec (R : Core r x) (p : Usize) (hp : p.val < x.plan.steps.val.length) : run.Run.gets r p
    ⦃ b => (b = true ↔ (step x.plan p.val).kind = .Loose r.me ∧ (step x.plan p.val).round.val ≤ x.done) ⦄ := by
  unfold run.Run.gets
  rw [R.fixed.1]
  step with step_at p hp as ⟨s, hs⟩
  step with looseEq as ⟨b, hb⟩
  split <;> rename_i e
  · step with step_at p hp as ⟨s', hs'⟩
    simp [← hs, hs', hb.1 e, ← R.view.2.1]
  · simp [← hs, mt hb.2 e]
/-- All of a list, or none of it. -/
theorem all_or_none {T : Type} (all : Slice T) (b : Bool) : (do
    let i ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← i * all.len
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) all { «end» := i2 } : Result (Slice T))
    ⦃ l => l.val = if b then all.val else [] ⦄ := by
  have := all.property
  step as ⟨i, hi⟩
  have : i.val = if b then 1 else 0 := by cases b <;> simp_all
  have e : i.val * all.val.length = if b then all.val.length else 0 := by cases b <;> simp_all
  step as ⟨j, hj⟩
  · split at e <;> simp only [Slice.len_val, Slice.length, e] <;> omega
  have hj : j.val = if b then all.val.length else 0 := by simpa [e] using hj
  step as ⟨l, hl⟩
  · split at hj <;> simp only [Slice.length] <;> omega
  cases b <;> simp_all
end
theorem private_k_spec (R : Core r x) (p : Usize) (hp : p.val < x.plan.steps.val.length) : run.Run.private_k r p ⦃ AsK (step x.plan p.val).ring
    (if (step x.plan p.val).kind = .Loose r.me ∧ (step x.plan p.val).round.val ≤ x.done then x.mem.handed p.val else .none) ⦄ := by
  unfold run.Run.private_k
  step with cell_spec r.store.handed p (R.store.handed.1 ▸ hp) as ⟨d, hd⟩
  step with asK (hd ▸ R.store.hand hp) as ⟨all, ha⟩
  step with gets_spec R p hp as ⟨b, hb⟩
  refine spec_mono (all_or_none all b) fun l hl => ?_
  cases b
  · rw [if_neg (by simpa using hb)]; simp [AsK, hl, elsK, Vec.ks]
  · rw [if_pos (hb.1 rfl)]; simpa [AsK, hl] using ha
theorem private_f_spec (R : Core r x) (p : Usize) (hp : p.val < x.plan.steps.val.length) : run.Run.private_f r p ⦃ AsF
    (if (step x.plan p.val).kind = .Loose r.me ∧ (step x.plan p.val).round.val ≤ x.done then x.mem.handed p.val else .none) ⦄ := by
  unfold run.Run.private_f
  step with cell_spec r.store.handed p (R.store.handed.1 ▸ hp) as ⟨d, hd⟩
  step with asF (hd ▸ R.store.hand hp) as ⟨all, ha⟩
  step with gets_spec R p hp as ⟨b, hb⟩
  refine spec_mono (all_or_none all b) fun l hl => ?_
  cases b
  · rw [if_neg (by simpa using hb)]; simp [AsF, hl, elsF, Vec.fs, RedF]
  · rw [if_pos (hb.1 rfl)]; simpa [AsF, hl] using ha
theorem weights_spec (L : Option.Rel (IsLinked x.plan) r.link x.link) (i : Usize) : run.Run.weights r i ⦃ l => l.val.map (nats ·.val) = x.link.elim [] (·.weights.getD i.val []) ⦄ := by
  unfold run.Run.weights
  generalize r.link = a at *
  generalize x.link = b at *
  cases L with
  | none => exact spec_mono (empty_spec _) fun l hl => by simp [hl]
  | @some s y L =>
    have e := L.1
    dsimp only
    split <;> rename_i c
    · have c : i.val < s.weights.val.length := by simpa using c
      step as ⟨v, hv⟩
      simp [← e, nats3, hv, List.getD_eq_getElem?_getD, c]
    · have c : s.weights.val.length ≤ i.val := by simpa using c
      exact spec_mono (empty_spec _) fun l hl => by simp [hl, ← e, nats3, List.getD_eq_getElem?_getD, c]
end Tells

theorem slot_weight_spec (h : Framed x.plan) (R : Core r x) (U : U32) (s : Usize) (hU : U.val < 2 ^ x.plan.terms.n.val)
    (hs : s.val < x.plan.terms.slots.val) : run.Run.slot_weight r U s ⦃ y => elK y = weightE x.plan.terms U.val x.me s.val ⦄ := by
  unfold run.Run.slot_weight
  rw [R.fixed.1]
  have := (degree_of h.terms).2
  have := h.slots_bounds
  have := R.me_lt h
  have e := R.fixed.2.1
  step with slot_spec _ s h.terms hs as ⟨a, ha⟩
  step with lagrange_atE_spec x.plan.terms.n.val r.small U r.me a R.fixed.2.2.2.2 ha (by unfold deg; omega) hU (by omega) (R.me_lt32 h) as ⟨b, hb⟩
  exact spec_mono (embedK_spec r.small b R.fixed.2.2.2.2 hb) fun y hy => by rw [hy, e]; rfl
theorem senders_lt {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) : (step P p).senders.val < 2 ^ P.terms.n.val := by
  obtain ⟨-, -, -, -, -, -, a, -⟩ := h.steps p hp
  exact a ▸ Nat.and_le_right.trans_lt h.preparers_lt
theorem slot_factor_spec (h : Framed x.plan) (R : Core r x) (p a : Usize) (hp : p.val < x.plan.steps.val.length)
    (ha : a.val < x.plan.terms.slots.val) : run.Run.slot_factor r p a ⦃ y => elK y = weightE x.plan.terms (step x.plan p.val).senders.val x.me a.val *
      Ring.inverse (weightE x.plan.terms (step x.plan p.val).senders.val x.me 0) ⦄ := by
  unfold run.Run.slot_factor
  rw [R.fixed.1]
  step with step_at p hp as ⟨s, hs⟩
  subst hs
  step with slot_weight_spec h R _ a (senders_lt h hp) ha as ⟨u, hu⟩
  step with slot_weight_spec h R _ 0#usize (senders_lt h hp) h.slots_bounds.1 as ⟨v, hv⟩
  step as ⟨w, hw⟩
  exact spec_mono (timesK_spec u w) fun y hy => by rw [hy, hu, hw, hv]

open Tells in
theorem Core.tells {r x} (h : Framed x.plan) (R : Core r x) (hs : r.stage = x.stage) (L : Option.Rel (IsLinked x.plan) r.link x.link) :
    TellsOn r x := by
  refine ⟨(spec_ok _).2 R.fixed.2.2.2.1, (spec_ok _).2 R.fixed.1, (spec_ok _).2 R.view.2.1, ?_, fun i => ⟨fun hi => ?_, fun hi => ?_,
    fun hi => ⟨private_k_spec R i hi, private_f_spec R i hi, fun a => slot_factor_spec h R i a hi⟩, weights_spec L i⟩⟩
  · simp [run.Run.waits_for_verdict, stageEq_eq, hs]
  · have p := point_is R.store i hi
    have v := value_is R.store i hi
    exact ⟨spec_bind p fun _ => asBits, spec_bind v fun _ => asBits, spec_bind p fun _ => asResidues, spec_bind v fun _ => asResidues,
      spec_bind p fun _ => asK, spec_bind v fun _ => asK, spec_bind p fun _ => asF, spec_bind v fun _ => asF, spec_bind p fun _ => asWide,
      spec_bind p fun _ => asP⟩
  · have p := public_any R.store i hi
    exact ⟨spec_bind p fun _ => shownBits, spec_bind p fun _ => shownResidues, spec_bind p fun _ => shownWide⟩
theorem tells_on {r x} (h : Framed x.plan) (R : Runs r x) : TellsOn r x := R.core.tells h R.view.2.1 R.link.1
theorem tells_holds : Tells := fun _ _ _ h R => tells_on h.plain R

end Refine.SeedEngine.Batch.Proof
