import Sylvanite.Proof.Math.Passwords.ArgonDefs
import Sylvanite.Proof.Math.Passwords.RaidCost
/-! Costs of the changed simulators, and the fixed one as the coded one with its points answered. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model
open Sylvanite.Comp hiding pure
variable [Channel]
set_option linter.unusedSectionVars false

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard' : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {a c qH q : ℕ} {b : Bool}

theorem lift_bounded {G RG} {A : Adv M Leak (G ⊕ Arg) (SumR RG fun _ => Bytes) α} (hA : ABounded A qH q) :
    Bounded (lift A) qH q (wA M) :=
  ⟨Cost.subst (by rintro (x | (x | x) | x) <;> exact Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl) hA.1,
    Cost.subst (by rintro (x | (x | x) | x) <;> exact Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl) hA.2⟩

variable (ef ob blank) in
noncomputable abbrev wS : ((ef.world ob blank).M.E ⊕ (Bytes ⊕ Point)) ⊕ Triple → ℕ :=
  Sum.elim (Sum.elim (ef.world ob blank).M.cost fun _ => 1) fun _ => 1

omit [AddCommGroup O] in
theorem rd_cost (p) : (rd ef ob blank p).Cost (wS ef ob blank) 1 := Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl

theorem mk_cost (h : XCost X a c) {rdF rdA rdO} (hF : ∀ t, (rdF t).Cost (wS ef ob blank) 1)
    (hA : ∀ x l m, (rdA x l m).Cost (wS ef ob blank) 1) (hO : ∀ p, (rdO p).Cost (wS ef ob blank) 1) :
    XCost (mk ef ob blank X rdF rdA rdO) (2 * a + 2) (2 * c) (wA M) := by
  have i : ∀ cor q l, (inner ef ob blank rdF rdO cor q l).Cost (wS ef ob blank) (2 * wS ef ob blank q) := by
    rintro cor ((e | s | ⟨i | _, t⟩) | t) l
    · exact (Cost.query' (n := 0) (fun _ => .pure _ _) (by simp [wS]; omega)).map _
    · exact (Cost.query' (n := 0) (fun _ => .pure _ _) (by simp [wS])).map _
    · simp only [inner]; split_ifs
      exacts [((hF _).map _).mono (by simp [wS]), .pure _ _]
    · exact ((hO _).map _).mono (by simp [wS])
    · simp only [inner]; split_ifs
      · exact ((hF _).map _).mono (by simp [wS])
      · refine Cost.query' (n := 1) (fun r => ?_) le_rfl
        cases r
        exacts [.pure _ _, (hF _).map _]
  have p : ∀ q s, (pass ef ob blank X rdF rdO q s).Cost (wS ef ob blank)
      (2 * Sum.elim (fun q => a * Sum.elim M.cost (fun _ => 1) q) (fun _ => c) q) :=
    fun q s => (Cost.sim (i _) ((h q s.1).smul 2) _).map _
  rintro (((x | x) | x) | x) s
  · exact (p (.inl x) s).mono (show 2 * (a * Sum.elim M.cost (fun _ => 1) x) ≤ (2 * a + 2) * Sum.elim M.cost (fun _ => 1) x by
      nlinarith [Nat.zero_le (Sum.elim M.cost (fun _ => 1) x)])
  · refine Cost.map (Cost.mono (n := 2) ?_ (show 2 ≤ (2 * a + 2) * 1 by omega)) _
    unfold argCall
    split
    · exact (hA ..).mono one_le_two
    · dsimp only; split_ifs
      exacts [Cost.bind' (rd_cost _) (fun _ => hA ..) le_rfl, (hA ..).mono one_le_two]
  · exact (p (.inl (.inr x)) s).mono (show 2 * (a * 1) ≤ (2 * a + 2) * 1 by omega)
  · exact p (.inr x) s

theorem coded_cost (h : XCost X a c) : XCost (codedSim ef ob blank X) (2 * a + 2) (2 * c) (wA M) :=
  mk_cost h (fun _ => rd_cost _) (fun _ _ _ => (rd_cost _).map _) fun _ => rd_cost _

theorem fixed_cost (h : XCost X a c) (φA φF three) :
    XCost (fixedSim ef ob blank X φA φF three) (2 * a + 2) (2 * c) (wA M) :=
  mk_cost h (fun _ => .pure _ _) (fun _ _ _ => .pure _ _) rd_cost

theorem ite_elim' {β} {P : β → Prop} {c : Prop} [Decidable c] {x y} (h : c → P x) (h' : ¬ c → P y) : P (ite c x y) := by
  split_ifs with e; exacts [h e, h' e]

theorem fixed_counted (he : IsEmpty ef.E) (φA φF three) :
    CountedS ef ob blank (fixedSim ef ob blank X φA φF three) := by
  refine ⟨he, fun t l => t.2.1 = l, rfl, ?_⟩
  have p : ∀ q (s : X.σ × List ℕ × Seen O), (pass ef ob blank X (fun t => pure (φF t)) (rd ef ob blank) q s).Cost
      (fun | .inl (.inr (.inr (.own _, _))) => 1 | .inr p => if p.1 ∈ corAfter q s.2.1 then 1 else 0 | _ => 0) 0 := by
    refine fun q s => (Cost.sim (w := fun _ => 0) ?_ (Cost.zero _) _).map _
    rintro ((e | s | ⟨i | _, t⟩) | t) l
    · exact (Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl).map _
    · exact (Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl).map _
    · simp only [inner]; split_ifs <;> exact .pure _ _
    · exact (Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl).map _
    · simp only [inner]; split_ifs with e
      · exact .pure _ _
      · refine Cost.query' (n := 0) (fun r => ?_) (by simp [e])
        cases r <;> exact .pure _ _
  rintro (((x | x) | x) | x) s _ rfl
  · exact ⟨.map (.of_forall _ fun _ => rfl), p (.inl x) s⟩
  · refine ⟨.map (.of_forall _ fun _ => rfl), Cost.map ?_ _⟩
    unfold argCall
    split
    · exact .pure _ _
    · dsimp only
      refine ite_elim' (P := fun c => Cost _ c 1) (fun _ => Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl) fun _ => .pure _ _
  · exact ⟨.map (.of_forall _ fun _ => rfl), (p (.inl (.inr x)) s).mono (Nat.zero_le _)⟩
  · exact ⟨.map (.of_forall _ fun _ => by cases x <;> rfl), by have := p (.inr x) s; cases x <;> exact this⟩

theorem enc_inj : Function.Injective (enc (O := O)) := fun r r' e => by
  simp only [enc, Prod.mk.injEq, Index.other.injEq, and_true] at e
  exact (exists_injective_nat (Res O)).choose_spec (by simpa using congrArg List.length e)
theorem dec_enc (r : Res O) : dec (enc r) = some r := Function.partialInv_left enc_inj r
theorem dec_own (i t) : dec (O := O) (.own i, t) = none := by
  cases e : dec (O := O) (.own i, t) with
  | none => rfl
  | some r => cases (enc_inj.isPartialInv _ _).1 e
variable {φA : Arg → O} {φF : Triple → O} {three : Bool}

theorem rdP_res (p) : (rdP ef blank p).subst (res ef blank φA φF three) = res ef blank φA φF three (.inl (.inr (.inr p))) :=
  subst_ask (R := MR ef blank) ..
theorem own_res (i t) : (rdP ef blank (.own i, t)).subst (res ef blank φA φF three) = rdP ef blank (.own i, t) := by
  rw [rdP_res, res, dec_own]
theorem blk_res (s) : (blk _ s : MA ef blank _).subst (res ef blank φA φF three) = blk _ s :=
  subst_ask (R := MR ef blank) ..

/-- Points outside the honest keys' are read as they are. -/
theorem rd_acc (stop r l t s) : (rd ef ob blank (.other r l, t)).sim (acc ef ob blank π stop) s =
    (·, s) <$> rdP ef blank (.other r l, t) := by
  erw [sim_ask]
  simp only [acc]
  exact if_neg id

theorem readOwn_res (stop t f u) : (readOwn ef blank π stop t f u).subst (res ef blank φA φF three) =
    readOwn ef blank π stop t f u := by
  simp only [readOwn]; split_ifs
  · rfl
  · rw [subst_map, own_res]

theorem inner_acc (stop cor q l s) : ((inner ef ob blank (fun t => rd ef ob blank (enc (O := O) (.inl t)))
      (fun p => rd ef ob blank (enc (O := O) (.inr (.inr p)))) cor q l).sim (acc ef ob blank π stop) s).subst
      (res ef blank φA φF three) =
    (inner ef ob blank (fun t => pure (φF t)) (rd ef ob blank) cor q l).sim (acc ef ob blank π stop) s := by
  have F : ∀ t s, ((rd ef ob blank (enc (O := O) (.inl t))).sim (acc ef ob blank π stop) s).subst
      (res ef blank φA φF three) = pure (φF t, s) := fun t s => by
    rw [enc, rd_acc, subst_map, rdP_res, res]; erw [dec_enc]; rfl
  rcases q with (e | x | ⟨i | ⟨r, k⟩, t⟩) | t
  · rfl
  · rfl
  · simp only [inner]; split_ifs
    · rw [sim_map, subst_map, F]; rfl
    · rfl
  · simp only [inner, sim_map, subst_map]
    rw [rd_acc, enc, rd_acc, subst_map, rdP_res, res]; erw [dec_enc]
  · simp only [inner]; split_ifs
    · rw [sim_map, subst_map, F]; rfl
    · simp only [sim_bind, subst_bind, Model.call, sim_ask]
      congr 1
      · simp only [acc]; split
        · rw [subst_map, readOwn_res]
        · rfl
      · funext ⟨o, s⟩
        cases o
        · rfl
        · dsimp only; rw [sim_map, subst_map, F]; rfl

theorem simA_res (stop q t s) : (simA ef ob blank (codedSim ef ob blank X) π stop q t s).subst (res ef blank φA φF three) =
    simA ef ob blank (fixedSim ef ob blank X φA φF three) π stop q t s := by
  have p : ∀ q t, ((pass ef ob blank X (fun t => rd ef ob blank (enc (O := O) (.inl t)))
      (fun p => rd ef ob blank (enc (O := O) (.inr (.inr p)))) q t).sim (acc ef ob blank π stop) s).subst
      (res ef blank φA φF three) =
      (pass ef ob blank X (fun t => pure (φF t)) (rd ef ob blank) q t).sim (acc ef ob blank π stop) s := fun q t => by
    simp only [pass, sim_map, subst_map, sim_sim]
    rw [subst_sim]
    simp only [subst_map, inner_acc]
  have A : ∀ x l m s, ((ob <$> rd ef ob blank (enc (.inr (.inl (x, l, m))))).sim (acc ef ob blank π stop) s).subst
      (res ef blank φA φF three) = pure (ob (if three then m + φA x else φA x), s) := fun x l m s => by
    rw [sim_map, subst_map, enc, rd_acc, subst_map, rdP_res, res]; erw [dec_enc]; rfl
  have C : ∀ cor l x, ((argCall ef ob blank (fun a l m => ob <$> rd ef ob blank (enc (.inr (.inl (a, l, m))))) cor l x).sim
      (acc ef ob blank π stop) s).subst (res ef blank φA φF three) = (argCall ef ob blank
      (fun a _ m => pure (ob (if three then m + φA a else φA a))) cor l x).sim (acc ef ob blank π stop) s := fun cor l x => by
    unfold argCall
    split
    · exact A ..
    · rename_i e _
      by_cases h : e.1.1 ∈ cor
      · simp only [if_pos h, sim_bind, subst_bind, A]
        congr 1
        erw [sim_ask]
        simp only [acc]; split_ifs
        exacts [rfl, readOwn_res ..]
      · simp only [if_neg h]; exact A ..
  unfold simA
  rw [subst_map]
  congr 1
  rcases q with ((x | x) | x) | x
  · exact p (.inl x) t
  · exact ((congrArg _ (sim_map ..)).trans (subst_map ..)).trans ((congrArg _ (C ..)).trans
      (sim_map (acc ef ob blank π stop) (fun y : Bytes => (y, t)) _ s).symm)
  · exact p (.inl (.inr x)) t
  · exact p (.inr x) t

theorem tcall_res (q s) : (tcall ef ob blank hard' S (codedSim ef ob blank X) ver π true q s).subst (res ef blank φA φF three) =
    tcall ef ob blank hard' S (fixedSim ef ob blank X φA φF three) ver π true q s := by
  obtain ⟨l, t, f, u⟩ := s
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | ⟨j | ⟨nm, z⟩ | _ | _ | _, r⟩ <;> simp only [tcall]
  · rw [subst_map, blk_res]; rfl
  · split_ifs <;> rfl
  · rfl
  · rw [subst_bind, simA_res]; rfl
  · split_ifs
    · rfl
    · rw [subst_map, simA_res]; rfl
  · split_ifs
    · rfl
    · rw [subst_bind, simA_res]
      congr 1; funext ⟨⟨_, ok⟩, _, _, _⟩
      cases ok
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        rw [subst_bind, simA_res]; rfl
  · rw [subst_bind, simA_res]; rfl
  · split
    · rfl
    · rw [subst_bind, simA_res]; rfl
  · split
    · rfl
    · rw [subst_bind, simA_res]
      congr 1; funext ⟨⟨_, _⟩, _, _, _⟩
      dsimp only
      split <;> rfl
  · split
    · split_ifs <;> rfl
    · rfl
  · rfl
  · rfl
  · split
    · split_ifs <;> rfl
    · rfl

theorem top_res (φA φF three) (A : Adv (argM M) Leak Op Op.Ans α) :
    (top ef ob blank hard' S (codedSim ef ob blank X) ver shape rates π true b A).subst (res ef blank φA φF three) =
    top ef ob blank hard' S (fixedSim ef ob blank X φA φF three) ver shape rates π true b A := by
  rw [top, top, subst_sim]
  congr 1; funext q ⟨s, l, t, f, u⟩
  rcases q with q | q | q
  · exact (subst_map ..).trans (congrArg _ (simA_res true (.inl q) t (f, u)))
  · simp only [tstep]
    rw [subst_bind, subst_sim]
    refine congrArg₂ _ (congrArg (Comp.sim · _ _) (funext₂ tcall_res)) (funext fun o => ?_)
    rw [subst_map]
    refine congrArg _ ?_
    unfold drawn
    dsimp only
    rcases s.pw with _ | _ <;> rcases o.1.2.pw with _ | _ <;> rfl
  · rfl

end Sylvanite.Pw.Raid.Argon
