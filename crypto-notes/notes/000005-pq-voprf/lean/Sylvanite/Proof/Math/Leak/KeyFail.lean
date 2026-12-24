import Sylvanite.Proof.Math.Leak.KeyDefs
import Sylvanite.Proof.Math.Live.End
import Sylvanite.Proof.Math.Quantum.Kdf
/-! The chance that many KeyGen attempts on fresh tapes all fail. -/
open ENNReal
namespace Sylvanite
open Suite Privacy Seeds
open _root_.Sylvanite.Comp hiding pure bind

namespace Seeding
variable {S : Suite} {Z : Seeding S} {Dcl : PMF Z.CCl} {Dpk : PMF Z.CPk} {ε a : ℝ≥0∞} {cp cv : ℕ}

/-- Queries other than seed expansions and those of the key proof. -/
def wElse : S.Q → ℕ
  | .inl (.expA _) => 0
  | .inr (.inr _) => 0
  | _ => 1

theorem leftover_run {α} {c : S.M α} (h : c.Cost wElse 0) {n T} (hn : c.QBound n) {L : S.Logs}
    (hL : S.Leftover T L) : ∀ o ∈ (c.run S.rom L).support, S.Leftover (T + n) o.2 := by
  induction c generalizing n T L with
  | pure a => intro o ho; obtain rfl : o = (a, L) := by simpa using ho
              exact hL.mono (by omega)
  | sample p k ih =>
    intro o ho
    obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 (run_sample S.rom p k L ▸ ho)
    exact ih b (h.of_sample b) (hn.of_sample b) hL o ho
  | query q k ih =>
    intro o ho
    obtain ⟨h1, h2⟩ := h.of_query
    obtain ⟨n1, n2⟩ := hn.of_query
    obtain ⟨x, hx, ho⟩ := (PMF.mem_support_bind_iff ..).1 (run_query S.rom q k L ▸ ho)
    have : S.Leftover (T + 1) x.2 := by
      rcases q with (_ | _ | _ | _ | _ | _) | _ | q <;> try (simp [wElse] at h1; done)
      · simp only [Suite.rom, sumH, PMF.mem_support_map_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        refine ⟨?_, ?_, hL.2.2.1, hL.2.2.2.trans (by omega)⟩ <;>
          rcases mem_support_ro _ hy with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp only [e]
        · exact hL.1
        · exact List.forall_mem_cons.2 ⟨⟨_, rfl⟩, hL.1⟩
        · exact hL.2.1.trans (by omega)
        · simpa using hL.2.1
      · simp only [Suite.rom, sumH, PMF.mem_support_map_iff] at hx
        obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
        refine ⟨hL.1, hL.2.1.trans (by omega), hL.2.2.1, ?_⟩
        have := hL.2.2.2
        rcases mem_support_ro _ hy with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp only [e, List.length_cons] <;> omega
    exact (ih x.1 (by simpa using h2 x.1) (n2 x.1) this o ho).mono (by omega)

abbrev Made (S : Suite) := PubKey S.H × S.pk.Proof × S.P.MatA × S.P.KeyCoins

variable (Z) in
open Classical in
/-- An attempt up to the key id. -/
noncomputable def made (t : Z.KT) : S.M (Option (Made S)) := do
  let some A := S.H.toA (← hash (.expA (Z.rho t))) | pure none
  let c := Z.keyCoins t
  if ¬ (S.cert c.wit ∧ c.K2) then pure none else
  let some r := Z.keyProver t | pure none
  Option.map (⟨Z.rho t, c.pub A⟩, ·, A, c) <$>
    liftPk (Z.provePk ⟨Z.rho t, c.pub A⟩ A c.wit (Z.keyMask t) r)

def named : Option (Made S) → S.M (Option S.ServerKey)
  | none => pure none
  | some x => hash (.kid x.1 x.2.1) >>= fun kid => pure (some ⟨x.1, x.2.1, kid, x.2.2.1, x.2.2.2⟩)

theorem keyAttempt_made (t) : Z.keyAttempt t = Z.made t >>= named := by
  simp only [keyAttempt, made, bind_assoc]
  congr 1; funext r
  cases S.H.toA r with
  | none => rfl
  | some A =>
    dsimp only
    split_ifs
    · cases Z.keyProver t with
      | none => rfl
      | some r =>
        simp only [bind_map_left]
        congr 1; funext o; cases o <;> rfl
    · rfl

theorem made_cost {w : S.Q → ℕ} {b n} (h1 : ∀ s, w (.inl (.expA s)) ≤ b)
    (h2 : ∀ pk A x m r, (liftPk (Z.provePk pk A x m r)).Cost w n) (t) : (Z.made t).Cost w (b + n) := by
  refine ((Cost.ask _).mono (h1 _)).bind fun r => ?_
  dsimp only
  split
  · split_ifs
    · split
      exacts [(h2 ..).map _, .pure ..]
    · exact .pure ..
  · exact .pure ..

theorem named_none {σ} (h : ∀ q, σ → PMF (S.R q × σ)) (x s) :
    ∀ o ∈ ((named x).run h s).support, o.1 = none → x = none ∧ o.2 = s := by
  intro o ho hn
  cases x with
  | none => obtain rfl : o = (none, s) := by simpa [named] using ho
            exact ⟨rfl, rfl⟩
  | some x =>
    simp only [named, run_bind, PMF.mem_support_bind_iff, pure_def, run_pure, PMF.support_pure,
      Set.mem_singleton_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho
    cases hn

theorem pr_named {σ} (h : ∀ q, σ → PMF (S.R q × σ)) (c : S.M (Option (Made S))) (s) :
    Pr ((c >>= named).run h s) (·.1 = none) = Pr (c.run h s) (·.1 = none) := by
  classical
  rw [run_bind, pr_bind_ex, ← ex_ite_eq_pr]
  congr 1; funext ⟨x, s⟩
  cases x with
  | none => simp [named]
  | some x =>
    exact (pr_eq_zero fun o ho e => Option.some_ne_none _ (named_none h _ s o ho e).1).trans (by simp)

theorem pr_allFail (hZ : Z.Faithful Dcl Dpk ε) (hk : S.pk.Costs cp cv) {T₀ m : ℕ}
    (ha : S.KeyRate T₀ a) (hm : m * (cp + 1) ≤ T₀) :
    Pr ((Z.lift (coin (piPMF fun _ : Fin m => PMF.uniformOfFintype Z.KT) >>= fun ts =>
      firstSome Z.keyAttempt (List.ofFn ts))).run Z.rom Z.noLogs) (·.1 = none) ≤ (1 - a + ε) ^ m := by
  set U := PMF.uniformOfFintype Z.KT
  have e : coin U >>= Z.keyAttempt = (coin U >>= Z.made) >>= named := by
    rw [bind_assoc]; exact congrArg _ (funext keyAttempt_made)
  have c0 {w : S.Q → ℕ} (h1 : ∀ s, w (.inl (.expA s)) = 0) (h2 : ∀ q, w (.inr (.inr q)) = 0) :
      (coin U >>= Z.made).Cost w 0 := .sample _ _ _ fun t => made_cost (b := 0) (n := 0)
    (fun s => (h1 s).le) (fun _ _ _ _ _ =>
      Cost.subst (fun q => (Cost.ask _).mono (h2 q).le) (Cost.zero _)) t
  have c1 : (coin U >>= Z.made).QBound (cp + 1) := .sample _ _ _ fun t =>
    (made_cost (b := 1) (n := cp) (fun _ => le_rfl) (fun pk A x m r =>
      Cost.subst (fun q => Cost.ask _) (Cost.of_sample (hZ.pk pk A x m ▸ hk.prove pk A x m) r)) t).mono
      (by omega)
  have q (s) := (run_subst Z.base Z.rom (coin U >>= Z.made) s).symm.trans
    (run_lift_quiet (c0 (fun _ => rfl) fun _ => rfl) s)
  rw [lift, run_subst]
  refine (RC.firstSome (RC.refl (ε := 0) (coin U >>= Z.keyAttempt)) m _ _ _ _).1.trans ?_
  rw [mul_zero, add_zero]
  refine pr_retry_none _ (fun i (s : Z.Logs) => ∃ t, t + i * (cp + 1) ≤ T₀ ∧ S.Leftover t s.1)
    ?_ ?_ m _ ⟨0, by omega, leftover_nil 0⟩
  · rintro i s ⟨t, ht, hL⟩ o ho hn
    rw [e, run_bind, q, PMF.mem_support_bind_iff] at ho
    obtain ⟨_, hy, ho⟩ := ho
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    rw [(named_none _ _ _ o ho hn).2]
    exact ⟨_, by rw [add_mul] at ht; omega,
      leftover_run (c0 (fun _ => rfl) fun _ => rfl) c1 hL x hx⟩
  · rintro i s ⟨t, ht, hL⟩
    rw [e, pr_named, q, Pr_map]
    refine ((pr_named S.rom _ s.1).symm.trans_le (e ▸ (keyAttempt_RC hZ _ S.rom s.1 _).1)).trans
      (add_le_add ?_ le_rfl)
    have h := Pr_add_not (S.keyAttempt.run S.rom s.1) fun o => o.1.isSome = true
    refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top one_ne_top
      ((ha _ (leftover_nil _)).trans (Pr_le_one _ _))) ?_
    rw [← h]
    exact add_le_add (ha _ (hL.mono (by omega))) (Pr_mono _ fun o _ e => by simp [e])

end Seeding

namespace Final.Setting
open Leak Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {T₀ m : ℕ} {a : ℝ≥0∞}

theorem allFail_le (ha : (C.suite N).KeyRate T₀ a) (hm : m * (T.cpk + 1) ≤ T₀) :
    T.model.run (allFail T.model m) true ≤ (1 - a + T.ε) ^ m := by
  rw [allFail, romT_typed, flat_hon, Seeding.liftR_raise, Functor.map_map, id_map', ← pr_true_eq,
    Pr_map, Seeding.lift, subst_map, run_map, Pr_map]
  simpa only [Option.isNone_iff_eq_none, Seeding.lift] using Seeding.pr_allFail T.faithful T.costPk ha hm

theorem allFail_le_qrom (M : Quantum.Reg Bytes) (ha : (C.suite N).KeyRate T₀ a)
    (hm : m * (T.cpk + 1) ≤ T₀) :
    ((qrom (RB Bytes Block) M).via T.β.lower).run (allFail _ m) true ≤ (1 - a + T.ε) ^ m := by
  rw [allFail, Scheme.run_hon_qrom]; exact T.allFail_le ha hm

end Final.Setting
end Sylvanite
