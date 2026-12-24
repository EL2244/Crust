import MoulinMajority.Sealed.Keys.RealKem.Stored.Proof
/-! # The solvers for the test, as circuits -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.RealKem.Shape
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Shape (source Single single_source pay_serve circuit_of nma_tables sign_tables)
open MoulinMajority.Sealed.Keys.Shape (cost more_kind extra_kind flat_extra recover_tables)
variable {G : Setup} {α : Type} {K : MoulinMajority.Kem} {W : Wire G}

theorem pay_and {Q β : Type} {R : Q → Type} {w : Q → ℕ} {p : Prog Q R β} {n P P'} (h : Pay w p n P) (h' : Pay (fun _ => 0) p 0 P') : Pay w p n fun a => P a ∧ P' a := by
  induction p generalizing n with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b m => ih b (h b m) (h' b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem desk_adds (i) (q : Desk G) (x) : Pay (fun _ => 0) (q.step i W x) 0 fun y => y.2.records.length ≤ q.records.length + 1 := by
  have still {d : Desk G} (b : d.records = q.records) : d.records.length ≤ q.records.length + 1 := b ▸ Nat.le_succ _
  rcases x with x | ⟨p, t, z⟩ | ⟨p, p'⟩ | ⟨p, z⟩
  · cases x <;> exact .ret (still rfl)
  · rw [Desk.step]; split
    swap; · exact .ret (still rfl)
    exact pay_ite (fun _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret (still rfl))
      fun _ => .ret (still rfl)
  · exact .ret (still (by split_ifs <;> rfl))
  · rw [Desk.step]; split
    swap; · exact .ret (still rfl)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun y _ => ?_
    rcases y with _ | ⟨y, b', r⟩
    · exact .ret (still rfl)
    exact .ret (by cases r <;> simp)
variable {named : Bool}
/-- Each desk is fit, and all desks hold at most j records. -/
def Few (j : ℕ) (s : (solver K named W (split true)).σ) : Prop := Fit s ∧ ∑ i, (s.2.2.1 i).records.length ≤ j
theorem few_host (j x) (s : (solver K named W (split true)).σ) (h : ∑ i, (s.2.2.1 i).records.length ≤ j) :
    Pay (fun _ => 0) ((solver K named W (split true)).host x s) 0 fun y => ∑ i, (y.2.2.2.1 i).records.length ≤ j + 1 := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h.trans (Nat.le_succ _))
  | step i run x =>
    refine pay_ite (fun _ => Pay.map _ (((desk_adds i _ x).serve (fun _ _ => Pay.free _) _).mono le_rfl fun y hy => ?_)) fun _ => .ret (h.trans (Nat.le_succ _))
    have e := add_sum_erase univ (fun i => (s.2.2.1 i).records.length) (mem_univ i)
    exact (add_sum_erase _ _ (mem_univ i)).symm.trans_le ((add_le_add (b := (s.2.2.1 i).records.length + 1) (by simp only [update_self]; exact hy)
      (sum_le_sum (g := fun k => (s.2.2.1 k).records.length) fun k m => by simp only [update_of_ne (mem_erase.1 m).1, le_refl])).trans (by omega))
  | _ => exact .ret (h.trans (Nat.le_succ _))
theorem few_first {w : KemCall G ⊕ Oracle G ⊕ Own G → ℕ} (pk) : Pay w ((solver K named W (split true)).first pk) 0 fun y => Few 0 y.2 :=
  pay_and (solver_first pk) fun _ _ _ _ _ _ => (sum_eq_zero fun _ _ => rfl).le
theorem kept_few (g : Config (layered W)) : (kept g).length ≤ ∑ i, (g.state i).2.records.length := by
  rw [kept, List.length_flatMap, Fin.sum_univ_def]
  exact List.sum_le_sum fun i _ => by split_ifs <;> simp
theorem split_pays (a) (g : Config (layered W)) : Pay (fun _ => 1) (split true a g) (kept g).length fun _ => True := by
  have := (Pay.ofCalls (k := 1) (w := fun _ => 1) (test_calls (kept g)) fun _ => le_rfl).via
    (w' := fun _ => 1) (r := fun z => (.ask (.inl (.inl z)) .ret : Prog (Oracle G) (Oracle.Ans G) _)) fun z => .ask (Sum.inl (Sum.inl z)) id le_rfl fun _ => trivial
  rw [Nat.mul_one] at this
  unfold split
  exact Pay.bind (m := 0) this fun _ _ => .ret trivial
theorem own_paced (ok : G.Ok) (named) : Hop.Paced (solver K named W (split true)) Threshold.Move.isOracle (Sum.elim (fun _ => false) fun _ => true) Few 0 (14 * G.n + 4096) id :=
  ⟨fun i => (few_first i).spends le_rfl fun _ _ v _ => v, fun x s j u v => (pay_and (pay_solver ok (a := 1) (d := 0) (e := 0) (fun _ _ => le_rfl) (fun _ => le_rfl)
    (fun _ => le_rfl) (by unfold price rate; omega) x s u v.1) (few_host j x s v.2)).spends le_rfl fun _ _ v _ => v, fun a s j v => Pay.calls (P := fun _ => True) (.map _
      (((split_pays a _).up ((kept_few _).trans v.2)).via fun z => .ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => trivial)),
    fun _ _ v => ⟨v.1, v.2.trans (Nat.le_succ _)⟩⟩
theorem sent_paced (ok : G.Ok) (named) : Hop.Paced (solver K named W (split true)) Threshold.Move.isOracle (onBelow (!(fun _ => false) ·)) Few 0 (8 * G.n + 4096) fun _ => 0 :=
  ⟨fun i => (few_first i).spends le_rfl fun _ _ v _ => v, fun x s j u v => (pay_and (pay_solver ok (a := 0) (d := 1) (e := 1) (fun _ _ => le_rfl) (fun _ => le_rfl)
    (fun _ => le_rfl) (by unfold price rate; omega) x s u v.1) (few_host j x s v.2)).spends le_rfl fun _ _ v _ => v, fun a s _ _ => (solver_last _ a s).calls,
    fun _ _ v => ⟨v.1, v.2.trans (Nat.le_succ _)⟩⟩
theorem tested_grows (ok : G.Ok) (named) (m) :
    ∃ ans, Growing (attacking K named W (split true) m) Threshold.Move.isOracle (fun _ => false)
      (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named W (split true)).run A)) (fun _ => ((), ())) (fun _ _ => True) ans kinds 1 (testCalls G) 1 := by
  have r : (solver K named W (split true)).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have r' : (ManyKeys.toMany (kit K G m)).Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ x => Prod.fst <$> (ManyKeys.toMany (kit K G m)).host x (0, []))
    fun _ => 1 := ⟨fun _ _ u => (nomatch u), fun _ _ _ u => nomatch u⟩
  have own := own_paced (K := K) (W := W) ok named
  have sent := sent_paced (K := K) (W := W) ok named
  have st := ManyKeys.many_steps (kit K G m)
  have low : Hop.Paced (ManyKeys.toMany (kit K G m)) (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ _ => True) 0 0 fun _ => 0 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have all := Hop.Paced.comp (ManyKeys.many_profile _) own sent low
  rw [show (fun A => (ManyKeys.toMany (kit K G m)).run ((solver K named W (split true)).run A)) = (attacking K named W (split true) m).run from funext fun A => (Hop.composes ..).symm]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds _ _ 1 (Made.reads_comp r r')
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (testCalls G) fun N => ?_).1 _ _ _ all fun _ _ _ => trivial)
    ⟨fun z => ?_, fun z => ?_⟩ small ⟨0, fun _ h => nomatch h⟩ (.inr (.inr ⟨fun x s h => ?_, le_rfl⟩))⟩
  · simp only [testCalls, max_self, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.add_mul, id]; omega
  · rcases z with (((z | z) | z) | z) | z
    exacts [KeyOnly.flat_ora.1 z, Sealed.Shape.flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with (z | z) | z
    exacts [reply_kind (K := K) (W := W) (.oracle z) rfl, own_kind z, z.elim]
  · cases x with
    | oracle z => exact .inr ⟨.inr (.inl (.inl z)), rfl, rfl, rfl⟩
    | _ => cases h
theorem tested_single (ok : G.Ok) (named) (m c j) :
    ∃ ans, Growing ((solver K named W (split true)).comp (toKem (kit K G m) c j)) Threshold.Move.isOracle (fun _ => false)
      (fun A => (toKem (kit K G m) c j).run ((solver K named W (split true)).run A)) (fun _ => ((), ())) (fun _ _ => True) ans kinds 1 (testCalls G) 1 := by
  have r : (solver K named W (split true)).Reads Threshold.Move.isOracle (fun _ => false) (fun _ => ()) (fun _ => forward) fun _ => 1 :=
    ⟨fun s x u => (by cases x <;> first | rfl | cases u), fun _ x k u => by cases x <;> first | exact And.intro le_rfl fun _ => trivial | cases u⟩
  have r' : (toKem (kit K G m) c j).Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ x => Prod.fst <$> (toKem (kit K G m) c j).host x ((0, []), []))
    fun _ => 1 := ⟨fun _ _ u => (nomatch u), fun _ _ _ u => nomatch u⟩
  have own := own_paced (K := K) (W := W) ok named
  have sent := sent_paced (K := K) (W := W) ok named
  have st := ByteMove.kem_steps (kit K G m) c j
  have low : Hop.Paced (toKem (kit K G m) c j) (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ _ => True) 0 0 fun _ => 0 :=
    ⟨st.first, fun x s _ => st.host x s, fun a s _ => st.last a s, fun _ _ v => v⟩
  have all := Hop.Paced.comp (ByteMove.kem_profile _ c j) own sent low
  rw [show (fun A => (toKem (kit K G m) c j).run ((solver K named W (split true)).run A)) = ((solver K named W (split true)).comp (toKem (kit K G m) c j)).run from funext fun A => (Hop.composes ..).symm]
  refine ⟨_, grows_layer _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => True) _ kinds _ _ 1 (Made.reads_comp r r')
    ((paced_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (testCalls G) fun N => ?_).1 _ _ _ all fun _ _ _ => trivial)
    ⟨fun z => ?_, fun z => ?_⟩ small ⟨0, fun _ h => nomatch h⟩ (.inr (.inr ⟨fun x s h => ?_, le_rfl⟩))⟩
  · simp only [testCalls, max_self, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.add_mul, id]; omega
  · rcases z with (((z | z) | z) | z) | z
    exacts [KeyOnly.flat_ora.1 z, Sealed.Shape.flat_cell (.base z), flat_extra (.base z), flat_own z, z.elim]
  · rcases z with (z | z) | z
    exacts [reply_kind (K := K) (W := W) (.oracle z) rfl, own_kind z, z.elim]
  · cases x with
    | oracle z => exact .inr ⟨.inr (.inl (.inl z)), rfl, rfl, rfl⟩
    | _ => cases h
theorem testedIn : TestedInBound := fun G K W named m A q d h N ok s caps => by
  refine ⟨?_, fun c j b => ?_⟩
  · obtain ⟨ans, r⟩ := tested_grows (K := K) (W := W) ok named m
    obtain ⟨V, f, g, code, side, e⟩ := ((r.2.2.2.2.2.2 A q d h N s).1 caps).2
    refine ⟨V, f, g, code, side, fun b => ⟨e b, ?_⟩⟩
    have t := fun i σ hh t => (e b).2.2.choose_spec.2 i σ hh t fun _ _ u => nomatch u
    unfold advantage ManyKeys.advantage ManyKeys.cca
    exact congrArg abs (congrArg₂ _ (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t) (Shared.Gauss.Wide.Swap.chance_same Hop.tools _ t))
  obtain ⟨ans, g⟩ := tested_single (K := K) (W := W) ok named m c j
  obtain ⟨D, u, v⟩ := (Moulin.TwoPhase.below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g A q d h N caps s).2 _ _ _ _ StandardKem.toStandard rfl (inferInstanceAs (IsEmpty Empty)) b
  exact ⟨D, u, v, standard_same v⟩
end MoulinMajority.Sealed.Keys.RealKem.Shape
