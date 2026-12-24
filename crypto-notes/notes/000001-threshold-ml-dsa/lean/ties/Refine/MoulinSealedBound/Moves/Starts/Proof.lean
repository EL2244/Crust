import Refine.MoulinSealedBound.Moves.Starts.Statement
import Refine.MoulinSealedBound.Moves.Fresh.Proof
import MoulinMajority.Sealed.OnBytes.Moves.Starts.Proof.Counted
/-! # Few starts give few identifiers, with resharing -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Starts
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (part)
open MoulinMajority.Sealed.OnBytes.Ids (Least)
open MoulinMajority.Sealed.OnBytes.Moves.Starts (few Suffices)
open Refine.MoulinSealedBound.Moves.Fresh (Sparing forgedFree)
open MoulinMajority.Sealed.OnBytes.Moves.Starts (begins names relay_begins reach_few)
open MoulinMajority.Sealed.OnBytes.Moves.Fresh (breaks breaks_le)
open Careful (guard checked guard_eq guard_paced guard_gains)
set_option exponentiation.threshold 2100
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

theorem calls_below {Q : Type} {R : Q → Type} {c c' : Q → Bool} (h : ∀ x, c x → c' x) {p : Prog Q R α} : ∀ {n}, Law.Calls c' p n → Law.Calls c p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun u b m => ih b (u b m)
  | ask x k ih =>
    intro n u
    have := Bool.toNat_le_toNat (Bool.le_iff_imp.2 (h x))
    exact ⟨this.trans u.1, fun r => Law.calls_mono (ih r (u.2 r)) (by omega)⟩
theorem scarce {A : Adversary G α} {S U V} (s : Sparing A S) (w : Few A U V) (win : Goal (layered (wire G)) α) : let B := (relay T K G α).run ((lift T K G α).run ((guard G α).run A))
    RealKem.reach K (wire G) win B ≤ RealKem.reach K (wire G) (few U V win) B := by
  have pass (P : Party G → MoulinMajority.Task G → Prop) {n} (u : ∀ i, Law.Calls (fun
      | .step i _ (.inr (.open _ task ..)) => decide (∃ ρ ρ' t y, shape (G := G) ((decodeParts task).getD []) ρ ρ' = some (t, y) ∧ P i t) | _ => false) (A i) n) (i) :
      Law.Calls (names P) ((lift T K G α).run ((guard G α).run A) i) n := by
    rw [lift_eq, guard_eq]
    refine passed_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ x => ?_) (fun _ => rfl) _ _ (Careful.kept_calls _ (fun i run x x' s c => ?_) _ _ _ (u _))
    · rcases x with _ | _ | _ | _ | _ <;> rfl
    · rcases x with _ | ⟨p, task, period, v, _ | key⟩ | _ | _ | _
      case inr.open.some =>
        rw [checked] at c; split_ifs at c
        · cases c; rfl
        · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 c; rfl
      all_goals cases c; rfl
  refine reach_few (Fresh.fair_of s) (relay_begins (fun _ _ _ _ => id) (pass _ fun i => calls_below (fun x => ?_) (w i).1)) (relay_begins (fun i t t' e v => ?_) (pass _ fun i => (w i).2)) win
  · rcases x with _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _⟩ <;> first | exact id | exact fun _ => rfl
  · rcases t with _ | ⟨_, _, ⟨_, _ | _, _⟩⟩ | _ <;> cases t' <;> first | (cases v.1; done) | (cases e; done) | (cases e; exact v)
theorem forged_le (r) (hT : Suits T G K) (co : T.Codes G) {A : Adversary G Claim} {M S U V} (q : Paced A M S) (s : Sparing A S) (w : Few A U V) {v : Gains}
    (hv : v.Bounds Threshold.Move.isOracle ((lift T K G _).run ((guard G _).run A))) : let B := (relay T K G _).run ((lift T K G _).run ((guard G _).run A))
    Careful.chance T K r forgedFree A ≤ RealKem.reach K (wire G) (few U V forgedHere) B + breaks K (wire G) B + byteTerm K G v M :=
  (Fresh.forged_le r hT co q s hv).trans (add_le_add (add_le_add (scarce s w _) le_rfl) le_rfl)
theorem found_le (r) (hT : Suits T G K) (co : T.Codes G) {A : Adversary G (Guess G)} {M S U V} (q : Paced A M S) (s : Sparing A S) (w : Few A U V) {v : Gains}
    (hv : v.Bounds Threshold.Move.isOracle ((lift T K G _).run ((guard G _).run A))) : let B := (relay T K G _).run ((lift T K G _).run ((guard G _).run A))
    Careful.chance T K r found A ≤ RealKem.reach K (wire G) (few U V (RealKem.exposed (wire G))) B + breaks K (wire G) B + byteTerm K G v M :=
  (Fresh.found_le r hT co q s hv).trans (add_le_add (add_le_add (scarce s w _) le_rfl) le_rfl)
theorem unforgeable : Unforgeable := fun G T K r n M S U V A hT co f a p s w => by
  intro m c B
  have a' := lift_calls (T := T) (K := K) (((Careful.guarded G T K r).2.2 _ A n M S).1 a)
  have k := (relays G T K _).2.2 n M S _ (lift_paced (guard_paced p))
  have h₁ := forged_le r hT co p s w ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ n a')
  have h₂ := RealKem.forgery_few hT.kem f (k.2.2 a') k.2.1
  have h₃ := breaks_le f.1.1 (Sealed.OnBytes.mono_counted _) ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ _ (k.2.2 a')) k.2.1.1
  linarith
theorem secret : Secret := fun G T K r n M S U V pre A hT co f a p s w => by
  intro m c B
  have a' := lift_calls (T := T) (K := K) (((Careful.guarded G T K r).2.2 _ A n M S).1 a)
  have k := (relays G T K _).2.2 n M S _ (lift_paced (guard_paced p))
  have h₁ := found_le r hT co p s w ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ n a')
  have h₂ := RealKem.secret_few pre hT.kem f (k.2.2 a') k.2.1
  have h₃ := breaks_le f.1.1 (Sealed.OnBytes.mono_counted _) ((Hop.meets _ _ _ _ Threshold.Move.isOracle).1 _ _ (k.2.2 a')) k.2.1.1
  linarith
theorem quantum : UnforgeableQuantum := fun G T K r n d h M S U V A hT co f a p s w => by
  intro m N v c B
  have p' := guard_paced p
  have g₁ := (lift_gains (T := T) (K := K) p'.1).1 ((guard_gains p.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a))
  have g := relay_gains relays g₁ ((lift_gains p'.1).2 ((guard_gains p.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a))) (lift_paced p')
  have k := ((relays G T K _).2.2 0 M S _ (lift_paced p')).2.1
  have h₂ := (Real.sqrt_le_iff.1 (RealKem.forgery_few_under (m := 4 * M + G.n) hT.kem (by rw [← Nat.add_assoc]; exact f) g.1 g.2 k)).2
  exact (forged_le r hT co p s w g₁).trans (add_le_add (add_le_add h₂ (breaks_le f.1.1 (mono_relayed n d h _) g.1 k.1)) le_rfl)
theorem secretQuantum : SecretQuantum := fun G T K r n d h M S U V pre A hT co f a p s w => by
  intro m N v c B
  have p' := guard_paced p
  have g₁ := (lift_gains (T := T) (K := K) p'.1).1 ((guard_gains p.1).1 ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a))
  have g := relay_gains relays g₁ ((lift_gains p'.1).2 ((guard_gains p.1).2 ((Hop.back.2.1 _ _ _ _ Call.isOra).2 A n d h a))) (lift_paced p')
  have k := ((relays G T K _).2.2 0 M S _ (lift_paced p')).2.1
  have h₂ := (Real.sqrt_le_iff.1 (RealKem.secret_few_under (m := 4 * M + G.n) pre hT.kem (by rw [← Nat.add_assoc]; exact f) g.1 g.2 k)).2
  exact (found_le r hT co p s w g₁).trans (add_le_add (add_le_add h₂ (breaks_le f.1.1 (mono_relayed n d h _) g.1 k.1)) le_rfl)
def twin : Setup := ⟨50, 2 ^ 70, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, univ.filter (fun j => j.val % 25 < 8), fun j => j.val / 25, fun j => j.val % 25 + 1, fun _ => 17, fun _ => .c32⟩
theorem twin_mem {ρ} {j : Party twin} (h : j ∈ twin.members ρ) : j.val / 25 = ρ := (mem_filter.1 h).2
theorem twin_card : ∀ ρ ≤ 1, #(twin.members ρ) = 25 ∧ twin.threshold ρ = 17 ∧ #(twin.members ρ ∩ twin.corrupt) = 8 := by decide +kernel
theorem twin_off {ρ} (h : ¬ ρ ≤ 1) : twin.members ρ = ∅ := eq_empty_of_forall_notMem fun j m => h (by have := twin_mem m; have : j.val < 50 := j.2; omega)
theorem twin_ok : twin.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., show j.val % 25 + 1 ≤ _ by omega⟩, fun ρ => ⟨fun a ha b hb h => ?_, ?_⟩⟩
  · have := twin_mem ha; have := twin_mem hb; have h : a.val < b.val := h
    show a.val % 25 + 1 < b.val % 25 + 1; omega
  by_cases h : ρ ≤ 1
  · exact ⟨(twin_card ρ h).2.2 ▸ (by decide : 8 ≤ (17 - 1) / 2), .inr ⟨(by decide : 3 ≤ 17), (twin_card ρ h).1 ▸ (by decide : 17 ≤ 25), rfl⟩⟩
  · exact ⟨by simp [twin_off h], .inl (twin_off h)⟩
theorem roomy : Roomy := fun wide => by
  have len (x : Dig) : (ByteMove.Wit.plainKem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  refine ⟨twin, ⟨fun _ => List.replicate 96 0, .ofNat 256⟩, ByteMove.Wit.plainKem, ⟨⟨twin_ok, fun ρ => ?_⟩, fun _ => List.length_replicate,
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩,
    ⟨fun _ => List.length_replicate, fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => ?_⟩, twin_card, rfl, rfl,
    ⟨twin_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, twin]⟩, by norm_num [own, twin]⟩
  · by_cases h : ρ ≤ 1
    · interval_cases ρ <;> decide +kernel
    · rw [twin_off h]; simp
  · have := twin_mem hi; have := twin_mem hj; have : i.val < 50 := i.2; have : j.val < 50 := j.2
    have := congrArg Fin.val e
    simp only [Fin.val_ofNat] at this; omega
end Refine.MoulinSealedBound.Moves.Starts
