import Sylvanite.Spec.Sponge.Claims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Sponge.Transfer
/-! The claims in the permutation model follow from those in the random-oracle model. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure

theorem Near.gap_left {ε a a' b : ℝ≥0∞} (h : Near ε a a') : gap a b ≤ gap a' b + ε := by
  refine sup_le (tsub_le_iff_right.2 ?_) (tsub_le_iff_right.2 ?_)
  · calc a ≤ a' + ε := h.1
      _ ≤ (gap a' b + b) + ε := by gcongr; exact tsub_le_iff_right.1 le_sup_left
      _ = _ := by ring
  · calc b ≤ gap a' b + a' := tsub_le_iff_right.1 le_sup_right
      _ ≤ gap a' b + (a + ε) := by gcongr; exact h.2
      _ = _ := by ring

theorem Near.gap_both {ε a a' b b' : ℝ≥0∞} (h : Near ε a a') (h' : Near ε b b') :
    gap a b ≤ gap a' b' + 2 * ε := by
  have c : ∀ x y, gap x y = gap y x := fun _ _ => sup_comm ..
  calc gap a b ≤ gap b a' + ε := c a' b ▸ h.gap_left
    _ ≤ gap b' a' + ε + ε := by gcongr; exact h'.gap_left
    _ = _ := by rw [c]; ring

section
variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak : Type} {w : M.E ⊕ Q → ℕ}

theorem cost_call {G : Type} {RG : G → Type} {p : G → ℕ} (q : G) {n} (h : p q ≤ n) :
    (call (M := M) (RG := RG) q).Cost (Sum.elim w p) n :=
  (Cost.ask (w := Sum.elim w p) (.inr q)).mono h

/-- The tests at the end are paid for by the requests, but for one. -/
theorem cost_omu (S : Scheme Q R Leak) {p : Srv → ℕ} {c : ℕ} (hc : ∀ i t x y, p (.check i t x y) ≤ c)
    {A : M.Adv Srv (Srv.Ans Leak) Forgery} {n}
    (h : A.Cost (Sum.elim w fun q => p q + S.nOut * c * q.wEval) n) :
    (S.omu A).Cost (Sum.elim w p) (n + c) := by
  have main : ∀ {f : Forgery × Book → M.Adv Srv (Srv.Ans Leak) Bool}
      (hf : ∀ o k, (∀ i t, o.2.cnt i t ≤ k) → (f o).Cost (Sum.elim w p) (k * (S.nOut * c) + c))
      b k, (∀ i t, b.cnt i t ≤ k) →
      (wrap S.noted A b >>= f).Cost (Sum.elim w p) (n + (k * (S.nOut * c) + c)) := by
    intro f hf
    induction h with
    | pure a n => exact fun b k hb => (hf _ k hb).mono (Nat.le_add_left ..)
    | sample q g n _ ih => exact fun b k hb => .sample _ _ _ fun x => ih x b k hb
    | query q g n _ ih =>
      intro b k hb
      rcases q with q | q
      · exact Cost.query' (fun r => ih r b k hb) (by simp [add_assoc])
      · refine Cost.query' (fun r => ih r (S.note b q r) (k + q.wEval) fun i t => ?_)
          (by rw [add_mul, mul_comm q.wEval]; simp only [Sum.elim_inr]; omega)
        have := hb i t
        cases q <;> simp only [note, Srv.wEval, Book.answer] <;> (repeat' split) <;>
          (try dsimp only) <;> (repeat' split) <;> omega
  refine (main (fun o k ho => ?_) {} 0 fun _ _ => le_rfl).mono (by simp)
  dsimp only
  split_ifs with e
  · refine (cost_every (n := c) (by
      simp only [List.mem_map]; rintro _ ⟨io, -, rfl⟩; exact (cost_call _ (hc ..)).map _)).mono ?_
    rw [List.length_map, e.2.1, add_mul, one_mul, mul_assoc]
    gcongr; exact ho ..
  · exact .pure ..

end

variable {G : Type} {RG : G → Type} {α Leak : Type}

/-- The price of a server call under the weight `limited l`. -/
noncomputable def Srv.limited (l : ℕ) (q : Srv) : ℕ := q.keccaks + Sponge.wide Shake.Cap * q.long l

theorem WithinP.weight {l} {A : Rpm.Adv G RG α} {s c n N} (h : WithinP l A s c n N) :
    A.Cost (Sum.elim (Shake.sponge.limited l) fun q =>
      ((s q).map (Srv.limited l)).sum + 2 ^ 57 * (c q).length) N := by
  refine ((h.keccaks.add (h.short.smul (Sponge.wide Shake.Cap))).mono_weight ?_).mono (by simp)
  rintro (q | q)
  · exact le_rfl
  · simp only [Sum.elim_inr, funext_iff.2 (Srv.limited.eq_1 l), List.sum_map_add,
      List.sum_map_mul_left]
    omega

theorem Emul.unlink {Q R} {M M' : Model Q R} (X : Emul M M') (D n m q s) :
    X.Pass (unlink (Leak := Leak) D n m q s) (unlink D n m q s) := by
  cases q
  exacts [((Pass.call _).map _).map _, (Pass.coin _).bind fun _ => (Pass.call _).map _,
    (Pass.call _).map _, .pure _, .ite (.pure _) ((Pass.coin _).map _)]

theorem WithinP.viaSim {l} {A : Rpm.Adv G RG α} {s c n N} (h : WithinP l A s c n N) :
    Within (viaSim l A) s c n :=
  have k : ∀ {w m}, Calls A w m → Calls (Final.viaSim l A) w m := Emul.calls _
  ⟨one_mul n.hash ▸ (Shake.sponge.cheap l).hashes le_rfl h.hash, k h.key, k h.upkeep, k h.eval,
    k h.value, k h.check, k h.session, k h.close, k h.load, k h.start, k h.finish⟩

variable {Z : Suite} [Nonempty (Fin Z.P.m)] {Γ : Play Rpm Leak} {Γ' : Play Rom Leak}
  {S : Scheme Bytes (Bridge.RB Bytes Block) Leak} {X : S.ClientSim} {L : S.Last}
  {Y : Simulator Rom Rom Leak} {C : Z.Setup} {red : Reductions Z Leak} {k : Numbers} {ps : Srv → ℕ}
  {l : ℕ} (h : Carries Γ Γ' (Shake.sponge.emul l) (Shake.sponge.limited l) ps
    (Pw.price ps (2 ^ 57)) (2 ^ 57) slack)
include h

omit h in
theorem WithinP.clients {I} {RG' : Cli I → Type} {A : Rpm.Adv (Cli I) RG' α} {n N}
    (a : AtClientsP l A n N) : A.Cost (Sum.elim (Shake.sponge.limited l) fun _ => 2 ^ 57) N :=
  cost_weaker (M := Rpm) a.weight fun _ => by simp

omit h in
theorem Secure.perm {S' : Scheme Bytes (Bridge.RB Bytes Block) Leak} {good}
    (h : Carries Γ (S'.play good Rom) (Shake.sponge.emul l) (Shake.sponge.limited l) ps
      (Pw.price ps (2 ^ 57)) (2 ^ 57) slack) (hp : ∀ q, ps q + S.nOut * 2 ^ 22 * q.wEval ≤ q.limited l)
    (hc : ∀ i t x y, ps (.check i t x y) ≤ 2 ^ 22) (H : Secure (S'.play good Rom) S X L Y C red k)
    (hL : ∀ r, (L.name r).QBound 0 := by exact fun _ => .pure ..) :
    SecureP l Γ S X L Y C red k := by
  have hp' : ∀ q, ps q ≤ q.limited l := fun q => (Nat.le_add_right ..).trans (hp q)
  have omu : ∀ {A n N}, AtServersP l A n N →
      Γ.servers (S.omu A) ≤ (S'.play good Rom).servers (S.omu (viaSim l A)) + slack (N + 2 ^ 22) :=
    fun a =>
    Emul.omu _ S _ ▸ (h.servers _ _ (cost_omu S hc (cost_weaker a.weight (by simpa using hp)))).1
  refine ⟨H.laws, fun A n N T a b c d e f => ?_, fun A n N T a b c => ?_, fun A n N T a b c => ?_,
    fun g p A n N T a b c => ?_, fun A n N T a b => ?_, fun A n N T a b => ?_,
    fun lim A n N T a b => ?_, fun A n N T a b => ?_⟩
  · exact (H.omu _ n T a.viaSim b c d e f).imp_left fun x => (omu a).trans (by gcongr)
  · refine (H.poprf _ n T a.viaSim b c).imp_left fun x => ?_
    rw [Emul.ideal]
    exact (h.servers A N (cost_weaker a.weight (by simpa using hp'))).gap_left.trans (by gcongr)
  · exact (H.omuAll _ n T a.viaSim b c).imp_left fun x => (omu a).trans (by gcongr)
  · refine (H.password g p _ n T a.viaSim b c).imp_left fun x =>
      (h.pw g p A N (cost_weaker a.weight fun q => ?_)).1.trans (by gcongr)
    cases q <;> simp [Pw.price, Pw.srvCalls, Pw.cliCalls, Srv.limited, Srv.keccaks, Srv.long]
    exact hp' _
  · have near := fun b => h.servers _ N ((cost_wrap (M := Rpm)
      (k := Scheme.trans b) (p' := ps)
      (fun q u => by
        rcases q with q | ⟨i, t, x₀, x₁⟩ <;> simp only [Scheme.trans]
        · exact (cost_call _ (by simpa [Pop1.calls] using hp' q)).map _
        · split
          · exact .pure ..
          · exact ((cost_call _ (hp' _)).bind fun _ => (cost_call _ (hp' _)).bind (m := 0)
              fun _ => .pure ..).mono (by simp [Pop1.calls, Srv.limited, Srv.keccaks, Srv.long])) a.weight ()).map Prod.fst)
    simp only [Emul.adv_wrap_fst (Emul.trans _ _)] at near
    exact ((near false).gap_both (near true)).trans
      (by gcongr; exact H.popriv1 _ n T a.viaSim b)
  · have near := fun b => h.clients ⊤ _ N ((cost_wrap (M := Rpm)
      (k := leftRight b) (p' := fun _ => 2 ^ 57)
      (fun q u => by
        rcases q with l | ⟨_, _, _, _, _⟩ | _ <;> simp only [leftRight, loadRef]
        · exact (cost_call _ le_rfl).map _
        · split
          exacts [.pure .., (cost_call _ le_rfl).map _]
        · exact (cost_call _ le_rfl).map _) a.clients []).map Prod.fst)
    simp only [Emul.adv_wrap_fst (Emul.leftRight _ _)] at near
    exact ((near false).gap_both (near true)).trans (by gcongr; exact H.priv _ n T a.viaSim b)
  · exact (h.clients lim A N a.clients).gap_left.trans (by gcongr; exact H.sim lim _ n T a.viaSim b)
  · exact (h.key A N a.clients).1.trans (by gcongr; exact H.key _ n T a.viaSim b)

theorem Verifiable.perm (H : Verifiable Γ' S X k) : VerifiableP l Γ S X k := by
  refine ⟨fun R A n N T a b => ?_, fun R A n N T a b => ?_, fun R A n N T a b => ?_,
    fun R A n N T a b => ?_, fun R m i j A n N T hi hj a b => ?_, fun R m D len A n N T d a b => ?_⟩
  · exact (h.verif R A N a.clients).1.trans (by gcongr; exact H.verif R _ n T a.viaSim b)
  · exact (h.uniq R A N a.clients).1.trans (by gcongr; exact H.uniq R _ n T a.viaSim b)
  · exact (h.clients R A N a.clients).gap_left.trans (by gcongr; exact H.exact R _ n T a.viaSim b)
  · have near := fun b => h.clients R _ N ((cost_wrap (M := Rpm)
      (k := pairs b) (p' := fun _ => 2 ^ 57)
      (fun q u => by
        rcases q with l | ⟨_, _, _, _, _⟩ | _ <;> simp only [pairs, loadRef]
        · exact ((cost_call _ (by simp [Pop2.calls])).map _).map _
        · split
          · exact .pure ..
          · exact ((cost_call _ le_rfl).bind fun _ => (cost_call _ le_rfl).bind (m := 0)
              fun _ => .pure ..).mono (by simp [Pop2.calls])
        · exact ((cost_call _ le_rfl).bind (m := 0) fun _ => .pure ..).mono (by simp [Pop2.calls])) a.weight ([], fun _ => none)).map Prod.fst)
    simp only [Emul.adv_wrap_fst (Emul.pairs _ _)] at near
    exact ((near false).gap_both (near true)).trans
      (by gcongr; exact H.popriv2 R _ n T a.viaSim b)
  · have near := fun b => h.clients R _ N ((cost_wrap (M := Rpm)
      (k := Scheme.batch m b) (p' := fun _ => 2 ^ 57)
      (fun q u => by
        rcases q with l | _ | _ | _ <;> simp only [Scheme.batch, loadRef]
        · exact ((cost_call _ (by simp [Batch.calls])).map _).map _
        · split
          exacts [.pure .., (cost_call _ (by simp [Batch.calls])).map _]
        · exact (cost_call _ (by simp [Batch.calls])).map _
        · exact .pure ..) a.weight {}).map Prod.fst)
    simp only [Emul.adv_wrap_fst (Emul.batch _ _ _)] at near
    exact ((near i).gap_both (near j)).trans
      (by gcongr; exact H.batch R m i j _ n T hi hj a.viaSim b)
  · have near := h.clients R _ N ((cost_wrap (M := Rpm)
      (k := Scheme.unlink D S.nOut m) (p' := fun _ => 2 ^ 57)
      (fun q u => by
        rcases q with l | _ | _ | _ | _ <;> simp only [Scheme.unlink, loadRef]
        · exact ((cost_call _ (by simp [Unlink.calls])).map _).map _
        · exact .sample _ _ _ fun _ => (cost_call _ (by simp [Unlink.calls])).map _
        · exact (cost_call _ (by simp [Unlink.calls])).map _
        · exact .pure ..
        · split
          exacts [.pure .., (Cost.coin _ _).map _]) a.weight {}).map
        fun o => decide (o.2.hidden = some o.1))
    refine near.1.trans (add_le_add (le_of_eq_of_le (congrArg _ ?_)
      (H.unlink R m D len _ n T d a.viaSim b)) le_rfl)
    exact Emul.adv_wrap (Emul.unlink _ _ _ _) (fun _ => .pure _) A {}

end Sylvanite.Final
