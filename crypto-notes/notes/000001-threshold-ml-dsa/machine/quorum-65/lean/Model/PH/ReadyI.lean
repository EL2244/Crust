import Model.PH.ReadyA
import Model.PH.ShutI
set_option exponentiation.threshold 400
namespace E2E
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

def UpI (U : Setup) (s : World) (n : Nat) (R : Par) (P : Proc) : Prop := (∃ t : Nat, s.procs[t]? = some P) ∧ (∃ ns, P.run = some (n, ns)) ∧
  U.par P.hd = R ∧ P.hd.kind = .batch ∧ ∃ cs, P.cs = some cs ∧ cs.length = R.k + 9
/-- RReady, on the processes of the ideal world and the vault. C: a claim on the commitments. -/
def FitReady (U : Setup) (C : Rho → Sec → List Fq → Prop) (s : World) (v : VSt) : Prop := ∀ n R, (∃ P, UpI U s n R P) →
  ∃ x d live a ka fam, RO.Truth R x d live a ka fam (fun i => (v.key n i).sec) ∧ ∀ P, UpI U s n R P → C (rhoAt P.key) a P.wh ∧
    P.i ∈ R.hon R.S ∧ (∀ m, m < pv → (v.out n P.i).p m = (fam P.i).p m) ∧ (v.out n P.i).q = (fam P.i).q ∧
    (∀ cs t, P.cs = some cs → (R.cand cs t).isSome = live t) ∧ P.st = tab 2816 (fun m => (x m : FP) - (d.sh m : FP)) ∧
    ∀ Q, UpI U s n R Q → Q.i ≠ P.i → ∀ p m, p < 32 → m < 60 → ownAt (v.out n P.i) p Q.i m = farAt (v.out n Q.i) p P.i m
end E2E

namespace E2E.PB
open MM Fields Classical Skel Skel.Dist Skel.Prog Tr
attribute [local irreducible] unifT Par.step Par.stepKB Par.stepR Par.fresh form stored verifyProg
variable {E : Env} {cap : Caps} {α : Type}

/-- As neverV, for keys in the support. -/
theorem neverS (j : Nat) (B : VH → VSt → Prop) (hB : ∀ k s s', Short k.s → Inv E cap k j s' → Ra.Link k s s' → ¬ B s.1 s.2.v) (T : Prog VQ VA α) :
    ((T.run (gR E cap) ([], (.init, ([], List.replicate cap.run none)))).E fun r => ind (decide (B r.2.1 r.2.2.1))) ≤ 0 := by
  refine Rat.le_trans (le_of_eq' (run_congr (guard_eqv E cap) T _ _)) ?_
  have e := E_run_via (guarded E cap (core1 E none j)) lz T ([], {}) [] fun r => ind (decide (B r.2.1.1 r.2.1.2.v))
  refine Rat.le_trans (run_sim FlatRel (flat_step E cap j) T _ (([], {}), []) ⟨rfl, rfl, rfl, ⟨cap.run, rfl⟩, rfl, rfl⟩ _
    (fun r => ind (decide (B r.2.1.1 r.2.1.2.v))) (fun x t t' h => by rw [← h.h, ← h.v]; exact Rat.le_refl) fun r => ind_nonneg _) ?_
  refine Rat.le_trans (le_of_eq' (e.symm.trans (val_early E cap j (fun s _ => ind (decide (B s.1 s.2.v))) T ([], {}) []))) ?_
  refine E_le_const _ Rat.le_refl fun k hk => Rat.le_trans ?_ (le_of_eq' (val_zero _ (fun s _ => ind (decide (¬ Inv E cap k j s))) _
    (inv_keeps E cap k j) (fun s _ I => by rw [decide_eq_false (not_not_intro I)]; rfl) T _ [] (inv_init E cap k j)))
  refine val_le_right _ _ _ _ (fun s => Base E cap k j s.1 s.2) (Ra.Link k) (base_keeps E cap k j) (fun _ _ => ind_le_one _)
    (fun _ _ => ind_nonneg _) (fun s s' τ c => ?_) ?_ T _ _ [] (base_init E cap k j)
    ⟨rfl, rfl, rfl, rfl, fun n _ _ _ _ c => (by simp at c), fun _ _ => ⟨rfl, rfl⟩, fun p => by simp [G2.disk]⟩
  · by_cases i : Inv E cap k j s'
    · rw [decide_eq_false (hB k s s' (fkey_short hk) i c)]; exact ind_nonneg _
    · rw [decide_eq_true i]; exact ind_le_one _
  rintro ⟨h, s⟩ ⟨h', g⟩ τ q f f' B ⟨e, L⟩ hf h0
  obtain rfl : h = h' := e
  rw [ex_guarded, ex_guarded]
  split
  · exact Ra.step_link B L ‹_› τ _ _ (fun a t t' τ c => hf a _ _ τ ⟨rfl, c⟩) fun _ _ => h0 _ _
  · exact Rat.le_refl
def OffR (E : Env) (j : Nat) (h : VH) (v : VSt) : Prop :=
  ∃ n, (∃ m, (h.firsts .keygen)[j]? = some m ∧ h.Root n m) ∧ ¬ HReady E h (v.out n) (fun i => (v.key n i).sec) n
theorem up_facts {U : Setup} {s : World} {h : VH} (I : PA.Inv U E s h cap) {n R P} (u : UpI U s n R P) :
    h.pars[n]? = some R ∧ R.kind = .batch ∧ Loaded h R n P.st ∧ (∃ m k d, h.Parent n m k d ∧ P.key = some k) ∧
      (∃ e, h.All R n (.load (rhoAt P.key) R.K) e ∧ LongQ R e (1536 * R.K) P.wh) ∧ ∃ c0 cs, P.cs = some cs ∧ h.Passed n P.i c0 ∧ c0 <+: cs := by
  obtain ⟨⟨t, hP⟩, ⟨ns, hr⟩, rfl, kb, cs, hc, ln⟩ := u
  have F := I.1.procs t P hP
  obtain ⟨a1, -, -, a4⟩ := F.run n ns hr
  obtain ⟨c0, p1, p2, -, p4⟩ := (a4 cs hc).pass
  obtain ⟨e, e1, e2, e3⟩ := (a4 cs hc).b18 kb ln
  have hS := PA.keeps_S (PA.par_ok F.st.head) (by rw [show (U.par P.hd).kind = .batch from kb]; decide) F.st.place.1 p4
  rw [F.st.key]
  exact ⟨I.1.par a1, kb, ⟨_, e, e1, e2⟩, I.1.parent_of hP hr (by rw [kb]; decide) hS, ⟨e, e1, e3⟩, c0, cs, hc, p1, p2⟩
theorem offR_of {U : Setup} {s : World} {h : VH} {w : VSt} (I : PA.Inv U E s h cap) (c : ¬ FitReady U (RO.Commits <| E.xa ·) s w) :
    ∃ j, j < cap.kg ∧ OffR E j h w := by
  refine Classical.byContradiction fun no => c fun n R ⟨P₀, u₀⟩ => ?_
  obtain ⟨pr, kb, ld, ⟨m, k, d, pa, -⟩, -⟩ := up_facts I u₀
  obtain ⟨_, p, u, -, st⟩ := id pa
  obtain ⟨_, _, _, -, -, -, -, -, -, -, n0, r, -, hr, rt, hk, i0, c0, ps⟩ := I.1.diskFact st
  obtain ⟨j, lt, e⟩ := I.index hr hk ps
  obtain ⟨x, d, live, a, ka, fam, t, s1, s3, s2⟩ :=
    Classical.byContradiction (fun z => no ⟨j, lt, n, ⟨n0, e, .step pa rt⟩, z⟩) R _ pr kb ld
  refine ⟨x, d, live, a, ka, fam, t, fun P u => ?_⟩
  obtain ⟨-, -, l, -, ⟨_, y1, y2⟩, c1, cs, hc, q, pf⟩ := up_facts I u
  obtain ⟨b1, b2, b3, b5, b6⟩ := s2 _ _ q
  refine ⟨s3 _ _ _ y1 y2, b1, b2, b3, fun cs' t e => b5 _ t (Option.some.inj (hc.symm.trans e) ▸ pf), s1 _ l, fun Q v ne => ?_⟩
  obtain ⟨-, -, -, -, -, c2, -, -, q', -⟩ := up_facts I v
  exact b6 _ _ q' ne
theorem offR_never (j : Nat) (k : FKey) (s : VH × SSt) (s' : VH × G2) (hs : Short k.s) (i : Inv E cap k j s') (l : Ra.Link k s s') :
    ¬ OffR E j s.1 s.2.v := by
  obtain ⟨h, s⟩ := s
  obtain ⟨h', g⟩ := s'
  obtain ⟨e, L⟩ := l
  obtain rfl : h = h' := e
  exact fun ⟨n, b, c⟩ => c (hready i hs ((i.1.lin n).2 b) fun _ _ _ pr ps kb => Ra.true_link i.1 L pr ps kb)
end E2E.PB

namespace E2E
open MM Fields Classical Skel Skel.Dist Skel.Prog PB PC

theorem off_zero {cap : Caps} {E : Env} {β : Type} (O : Nat → VH → VSt → Prop)
    (hO : ∀ j k s s', Short k.s → Inv E cap k j s' → Ra.Link k s s' → ¬ O j s.1 s.2.v) (T : Prog VQ VA β) {Q : β → VH → Prop} (H : PA.Safe E cap T [] Q)
    (G : β × VSt → Bool) (hG : ∀ r h, Q r.1 h → G r = true → ∃ j, j < cap.kg ∧ O j h r.2) : ((T.via (vault E) .init).out (low engI cap.run)).Pr G ≤ 0 := by
  obtain ⟨I, h0, hI⟩ := hopA1 E cap
  have i0 : ∀ G : LS → Rat, (low engI cap.run).init.E G = G ([], List.replicate cap.run none) := fun G =>
    ((E_bind _ _ _).trans (E_pure _ _)).trans ((E_map _ _ _).trans (E_iid_det (d := engI.init) (x := none) (fun G => E_pure _ G) _ _))
  have i1 : ∀ G : VSt × LS → Rat, (vaultSys E engI cap.run).init.E G = G (.init, [], List.replicate cap.run none) := fun G =>
    (E_map _ _ _).trans (i0 _)
  have z := Skel.lsum_le (u := List.range cap.kg) fun j _ => neverS j (O j) (hO j) T
  rw [Skel.lsum_zero, ← E_lsum] at z
  have a := E_run_via (vault E) (lowR cap.run) T .init ([], List.replicate cap.run none) fun r : β × VSt × LS => ind (G (r.1, r.2.1))
  refine Rat.le_trans (le_of_eq' (((E_map _ _ _).trans ((E_bind _ _ _).trans (i0 _))).trans a)) (Rat.le_trans ?_ z)
  have b := E_mono_supp (d := (vaultSys E engI cap.run).init) fun s hs => safe_state hI (gR E cap) (fun _ _ => rfl) T [] s (h0 s hs) H
    (fun r : β × VSt × LS => ind (G (r.1, r.2.1)))
    (fun r : β × VH × VSt × LS => Skel.lsum (List.range cap.kg) fun j => ind (decide (O j r.2.1 r.2.2.1))) fun x h t p => by
      by_cases y : G (x, t.1) = true
      · obtain ⟨j, hj, hw⟩ := hG (x, t.1) h p y
        have := le_lsum_of_mem (u := List.range cap.kg) (f := fun j => ind (decide (O j h t.1))) (fun _ _ => ind_nonneg _)
          (List.mem_range.2 hj)
        simp only [decide_eq_true hw] at this
        exact Rat.le_trans (ind_le_one _) this
      · exact Rat.le_trans (le_of_eq' (congrArg ind (Bool.eq_false_iff.2 y))) (lsum_nonneg fun _ _ => ind_nonneg _)
  have i2 : ∀ F F' : VSt × LS → Rat, (vaultSys E engI cap.run).init.E F ≤ (vaultSys E engI cap.run).init.E F' →
      F (.init, [], List.replicate cap.run none) ≤ F' (.init, [], List.replicate cap.run none) := fun F F' h =>
    Rat.le_trans (le_of_eq' (i1 F).symm) (Rat.le_trans h (le_of_eq' (i1 F')))
  have c := i2 _ _ b
  exact c
theorem low_close (n : Nat) : SysClose (n * (1 / 2 ^ 384)) (low eng n) (low engI n) := by
  have cl : SysClose (1 / 2 ^ 384) eng engI := PG.eng_close (PG.inv_pow_nonneg 384) (fun R ok hk => by
    cases h : R.kind with
    | batch => exact if p : R.pk then hopEP R ok p else hopEB R ok h p
    | keygen => exact hopEK R ok h
    | reshare => exact absurd h hk) hopER
  have lo := SysClose.par (PG.sysClose_refl (oracleH RunOut)) (PG.sysClose_ansR (cl.vec n))
  rwa [Rat.zero_add] at lo
theorem playV_off (U : Setup) (cap : Caps) {α : Type} (A : Adv α) (G : World → VSt → Prop) (O : Env → Nat → VH → VSt → Prop)
    (hO : ∀ E j k s s', Short k.s → Inv E cap k j s' → Ra.Link k s s' → ¬ O E j s.1 s.2.v)
    (hG : ∀ E s v h, PA.Inv U E s h cap → G s v → ∃ j, j < cap.kg ∧ O E j h v) : playV U cap A (fun _ => G) eng ≤ cap.run * (1 / 2 ^ 384) := by
  refine E_le_const _ (Rat.mul_nonneg Rat.natCast_nonneg (PG.inv_pow_nonneg 384)) fun E _ => ?_
  refine Rat.le_trans (low_close _ _ _ _ (test_ind _)) (Rat.le_trans (Rat.add_le_add_right.2 ?_) (le_of_eq' (Rat.zero_add _)))
  exact off_zero (O E) (hO E) _ (PA.Safe.via (I := fun s h => PA.Inv U E s h cap) (fun _ _ q I => PA.safe_ctrl false I q) (A E) {} [] PA.inv_init) _
    fun r h I y => hG E _ _ h I (of_decide_eq_true y)
end E2E
