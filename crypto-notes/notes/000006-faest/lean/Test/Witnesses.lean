import Faest.Proof.LevelsIdle
import Faest.Proof.Sanity
import Faest.Proof.IdealAll
import Faest.Spec.QPRP
import Faest.Proof.Tables.OK
import Potluck.All
import Test.Potluck.Witness
import Rep3.Test.Implemented
import Rep3.Test.BadListings
import Rep3.All
import Rep3.Test.Teeth
/-! Programs, histories and plans that meet the hypotheses of the statements and use the calls that these count. -/

namespace Faest.Witnesses.Ideal
open Prog hiding pure bind
open Ctx Levels

/-! ## Keys: exhaustive search over a list of keys -/

theorem dedup_le {α} [BEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ n
  | _, [], _ => Nat.zero_le _
  | 0, _ :: _, h => absurd h (by simp)
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.length_cons]
    exact Nat.succ_le_succ (dedup_le n _ (Nat.le_trans (List.length_filter_le ..) (Nat.le_of_succ_le_succ h)))

/-- Encrypt `x` under each key, and stop at one that gives `y`. -/
def search {κ n : Nat} {α} (x y : BitVec n) (hit : BitVec κ → α) (miss : α) : List (BitVec κ) → Prog (Sig.empty.cipher κ n) α
  | [] => .pure miss
  | k :: ks => .query (.inr ⟨true, k, x⟩) fun z => if z = y then .pure (hit k) else search x y hit miss ks

theorem search_keys {κ n : Nat} {α} (x y : BitVec n) (hit miss) (out : α → List (BitVec κ)) (c) (ho : ∀ a, (out a).length ≤ c) (ks) :
    (search x y hit miss ks).Keys out (ks.length + c) := by
  have (ks : List (BitVec κ)) (seen : List (BitVec κ)) : ((search x y hit miss ks).simulate (S := Sig.empty.cipher κ n)
      (fun q ks => (ask (S := Sig.empty.cipher κ n) q).bind fun r => .pure (r, q.elim (fun _ => ks) (·.key :: ks))) seen).Always
      fun r => (out r.1 ++ r.2).eraseDups.length ≤ seen.length + ks.length + c := by
    induction ks generalizing seen with
    | nil => exact dedup_le _ _ (by have := ho miss; simp; omega)
    | cons k ks ih =>
      intro (z : BitVec n)
      show Always _ (simulate _ (if z = y then .pure (hit k) else search x y hit miss ks) (k :: seen))
      split
      · exact dedup_le _ _ (by have := ho (hit k); simp; omega)
      · have := ih (k :: seen)
        rwa [show (k :: seen).length + ks.length = seen.length + (k :: ks).length by simp; omega] at this
  have := this ks []
  rwa [List.length_nil, Nat.zero_add] at this

/-- One call and another key as output are two keys. -/
theorem search_tight (x : BitVec 128) : ¬ (search x 0 id (0 : BitVec 128) [1]).Keys ([·]) 1 := fun h =>
  absurd (show [0#128, 1#128].eraseDups.length ≤ 1 from h 1#128) (by decide)

def firstKeys (κ p : Nat) : List (BitVec κ) := (List.range p).map (.ofNat κ)

/-- `IdealOW` for the six sets of FAEST and an inverter that tries `p` keys. -/
theorem ow_search (s T b) (hs : ¬ (faest s T b).P.em = true) (p : Nat) : let C := faest s T b
    icm (fun E => { C with owf := C.owfOf s.owf.beta E.enc }.advOW fun pk =>
      (search pk.x (pk.y.setWidth _) id 0 (firstKeys _ p)).given E) ≤ C.ideal.ow (p + 1) := by
  have h := idealOW s T b (fun pk => search pk.x (pk.y.setWidth _) id 0 (firstKeys _ p)) (p + 1)
  dsimp only at h
  rw [ite_eq_right hs] at h
  refine h fun pk => ?_
  simpa only [firstKeys, List.length_map, List.length_range] using
    search_keys pk.x (pk.y.setWidth _) id 0 ([·]) 1 (fun _ => Nat.le_refl _) (firstKeys _ p)

/-- `IdealPRG` for a distinguisher that tries `p` keys. -/
theorem prg_search (s T b) (hs : ¬ (faest s T b).P.em = true) (p : Nat) : let C := faest s T b
    let pr (E' E : Cipher C.P.lam C.P.nx) := ({ C with owf := C.owfOf s.owf.beta E'.enc }.keyGen.bind fun kp =>
      (search kp.2.x (kp.2.y.setWidth _) (fun _ => true) false (firstKeys _ p)).given E).prob
    icm (fun E => pr E E) - icm (fun E' => icm (pr E')) ≤ 4 * p / (3 * 2 ^ C.P.lam) := by
  have h := idealPRG s T b (fun pk => search pk.x (pk.y.setWidth _) (fun _ => true) false (firstKeys _ p)) p
  dsimp only at h
  rw [ite_eq_right hs] at h
  refine (h fun pk => ?_).1
  simpa only [firstKeys, List.length_map, List.length_range, Nat.add_zero] using
    search_keys pk.x (pk.y.setWidth _) (fun _ => true) false (fun _ => []) 0 (fun _ => Nat.le_refl _) (firstKeys _ p)

/-! ## BindingLe: a forger that signs, and returns the signature with a challenge that fails the grinding check -/

theorem all_sim {S S' : Sig} {α σ} {P : α → Prop} {I : σ → Prop} {h : Handler S S' σ} (hI : ∀ q s, I s → All (fun r => I r.2) (h q s))
    {p : Prog S α} (hp : All P p) {s} (hs : I s) : All (fun r => P r.1 ∧ I r.2) (p.simulate h s) := by
  induction p generalizing s with
  | pure a => exact ⟨hp, hs⟩
  | unif n k ih => exact fun i => ih i (hp i) hs
  | query q k ih => exact (hI q s hs).bind fun r hr => ih r.1 (hp r.1) hr

variable {C : Ctx}

def Ground (st : St C) : Prop := ∀ r ∈ st.recs, ∀ σ, r.sig = some σ → C.grindOk σ.ch3 = true

theorem logged_ground {S : Sig} (ro : Query → Prog S C.Ans) (q st) (h : Ground st) : All (fun r => Ground r.2) (C.logged ro q st) := by
  unfold logged; split
  · exact h
  · exact all_any _ fun _ => h

theorem run_ground {S : Sig} {α} (ro : Query → Prog S C.Ans) {P : α → Prop} {p : Prog C.O α} (hp : All P p) {st} (h : Ground st) :
    All (fun r => P r.1 ∧ Ground r.2) (C.run ro p st) := all_sim (logged_ground ro) hp h

theorem any {S : Sig} {α} (p : Prog S α) : All (fun _ => True) p := all_of_forall (fun _ => trivial) p

theorem suf_ground (pk q st) (h : Ground st) : All (fun r => Ground r.2) (C.sufOracles pk q st) := by
  cases q with
  | ro q => exact logged_ground _ q st h
  | sign msg rho =>
    refine (run_ground _ (any _) h).bind fun r hr => ?_
    dsimp only
    split
    · exact hr.2
    · refine all_any _ fun a3 => all_any _ fun o => (run_ground _ (any _) hr.2).bind fun r' hr' => ?_
      intro x hx σ e
      rcases List.mem_cons.1 hx with rfl | hx
      · dsimp only at e
        split at e
        · rename_i f
          cases e
          exact (Bool.and_eq_true _ _ ▸ f : _ ∧ _).1
        · cases e
      · exact hr'.2 x hx σ e

theorem verify_false (pk msg σ) (h : C.grindOk σ.ch3 = false) : All (· = false) (C.verify pk msg σ) :=
  all_any _ fun _ => all_any _ fun _ => by simp [h]

theorem spr_root (hτ : ∀ δ, C.hidden δ 0 = true) {D : Prog C.SprSig _} (h : All (·.2.1.1 = 0) D) : C.advSPR D ≤ 0 :=
  rom_zero ((h.simulate _ _).bind fun r hr => all_any _ fun _ => by simp [secondPreimage, hr, hτ])

theorem above (C : Ctx) : Above C.ideal := above_ideal

theorem binding_of_spoilt {V} (hV : Above V) (hτ : ∀ δ, C.hidden δ 0 = true) (h1 : C.grindOk (.allOnes _) = false)
    {A : C.Forger} (hA : ∀ pk, All (fun r => C.grindOk r.2.ch3 = false) (A pk)) (t qs) :
    C.BindingLe V false t qs (C.injAdv A) (C.sprAdv A) ∧ C.BindingLe V true t qs (C.sufInjAdv A) (C.sprAdv A) := by
  have run (pk) : All (fun r => C.grindOk r.1.2.1.ch3 = false ∧ r.1.2.2 = false ∧ Ground r.2.1) (C.sufRun A pk) := by
    have g : All (fun r => C.grindOk r.2.ch3 = false) (C.guard A pk) := by
      simp only [Ctx.guard, bind_eq, pure_eq]
      refine All.bind (All.simulate (S := C.AdvSig) (hA pk) C.recordSigs []) fun r hr => all_pure.2 ?_
      by_cases c : r.2.contains (r.1.1, some r.1.2) = true
      · simpa only [ite_eq_left c] using h1
      · simpa only [ite_eq_right c] using hr
    refine (all_sim (suf_ground pk) g (s := {}) fun _ h => absurd h List.not_mem_nil).bind fun r hr => ?_
    exact (run_ground _ (verify_false pk _ _ hr.1) hr.2).bind fun r' hr' => all_any _ fun _ => ⟨hr.1, hr'.1, hr'.2⟩
  refine ⟨⟨fun _ => Rat.le_trans (inj_idle ?_) (hV.inj _), nofun⟩, fun _ => Rat.le_trans (inj_idle ?_) (hV.inj _),
    fun _ _ _ _ => Rat.le_trans (spr_root hτ ?_) (hV.spr ..)⟩
  · refine all_any _ fun kp => All.bind (P := fun r => r.1.2.2 = false) ?_ fun r hr => all_any _ fun _ => by simp [hr]
    exact ((hA kp.2).simulate _ _).bind fun r hr => ((verify_false kp.2 _ _ hr).simulate _ _).bind fun _ h => h
  · exact all_any _ fun kp => (all_lift (run kp.2) _).bind fun r hr => by simp [hr.2.1]
  · refine all_any _ fun kp => (run kp.2).bind fun r hr => ?_
    simp only [pure_eq, all_pure]
    rw [List.findSome?_eq_none_iff.2]
    · rfl
    · intro x hx
      cases e : x.sig with
      | none => rfl
      | some σ =>
        have := hr.2.2 x hx σ e
        simp only [Option.bind_some]
        rw [ite_eq_right fun c => by have := congrArg (fun σ => C.grindOk σ.ch3) c.2; simp_all]

def signer (C : Ctx) : C.Forger := fun _ =>
  .query (.ro ⟨.H1, []⟩) fun _ => .query (.sign [] 0) fun σ => .pure ([true], { σ.getD (spoilt _) with ch3 := .allOnes _ })

theorem signer_binding (s T b t qs) : let C := faest s T b
    C.Bounded (signer C) (fun _ => 1) 1 ∧ ¬ C.Bounded (signer C) (fun _ => 1) 0 ∧
    C.BindingLe C.ideal false t qs (C.injAdv (signer C)) (C.sprAdv (signer C)) ∧
    C.BindingLe C.ideal true t qs (C.sufInjAdv (signer C)) (C.sprAdv (signer C)) := by
  intro C
  have h := (spoilt_of (C := C) s rfl).1
  refine ⟨fun _ => ⟨fun t => ?_, by simp [signer, AtMost, isSign]⟩, fun h => by simpa [signer, AtMost, isSign] using (h ⟨0, 0⟩).2,
    binding_of_spoilt (above C) (hidden_zero s.paramsOK) h (A := signer C) (fun _ _ _ => h) t qs⟩
  simp [signer, AtMost, isRO]

/-- Asks the hash queries `xs`, and fails the grinding check. -/
def hasher (C : Ctx) : List Query → C.Forger
  | [], pk => idle C pk
  | x :: xs, pk => .query (.ro x) fun _ => hasher C xs pk

theorem logged_quiet {S : Sig} (ro : Query → Prog S C.Ans) {x : Query} (hx : x.tag ≠ .H3 ∧ x.tag ≠ .H5) {st} (h : Quiet st) :
    All (fun r => Quiet r.2) (C.logged ro x st) := by
  simp only [logged, h.1, List.lookup]
  exact all_any _ fun a => ⟨rfl, h.2.1, h.2.2.1, fun q hq => (List.mem_cons.1 hq).elim (· ▸ hx) (h.2.2.2 q)⟩

theorem verify_quiet (h : Spoilt C) {S : Sig} (ro : Query → Prog S C.Ans) (pk msg) {st} (q0 : Quiet st) :
    All (fun r => r.1 = false ∧ Quiet r.2) (C.run ro (C.verify pk msg (spoilt C.P)) st) := by
  simp only [verify, h.1, bind_eq, pure_eq, Bool.not_false, ite_true, Levels.run_bind]
  refine (run_hash ro (t := .H20) (by decide) (by decide) _ _ q0).bind fun r hr => ?_
  exact (run_hash ro (t := .H4) (by decide) (by decide) _ _ hr).bind fun r hr => ⟨rfl, hr⟩

theorem guard_hasher (xs) : C.guard (hasher C xs) = hasher C xs := funext fun pk => by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (Prog.query (S := C.AdvSig) (.ro x)) (funext fun _ => ih)

theorem hasher_quiet {S : Sig} {ro : Query → Prog S C.Ans} {g : Handler C.AdvSig S (St C)} (hg : ∀ q, g (.ro q) = C.logged ro q)
    {xs : List Query} (hx : ∀ x ∈ xs, x.tag ≠ .H3 ∧ x.tag ≠ .H5) (pk) {st} (h : Quiet st) :
    All (fun r => r.1 = ([], spoilt C.P) ∧ Quiet r.2) ((hasher C xs pk).simulate g st) := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, h⟩
  | cons x xs ih =>
    simp only [hasher, simulate_query, hg]
    exact (logged_quiet ro (hx x (List.mem_cons_self ..)) h).bind fun r hr => ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hr

/-- All of `Generic` for a forger with any number of hash queries outside `H₃` and `H₅`. -/
theorem generic_hasher (s T b) {xs : List Query} (hx : ∀ x ∈ xs, x.tag ≠ .H3 ∧ x.tag ≠ .H5) (m strong t qs) : let C := faest s T b
    C.Generic C.ideal m strong (hasher C xs) t qs := by
  intro C
  have h : Spoilt C := spoilt_of s rfl
  have hV := above C
  have q0 : Quiet ({} : St C) := ⟨rfl, rfl, rfl, fun _ h => nomatch h⟩
  have out (pk) : All (fun r => C.grindOk r.2.ch3 = false) (hasher C xs pk) := by
    clear hx
    induction xs with
    | nil => exact h.1
    | cons x xs ih => exact fun _ => ih
  have bl := binding_of_spoilt hV (hidden_zero s.paramsOK) h.1 out t qs
  clear_value C
  have sim {S : Sig} (ro : Query → Prog S C.Ans) (pk body) :
      All (fun r => r.1 = ([], spoilt C.P, false) ∧ Quiet r.2) (C.simRun ro pk body (hasher C xs)) :=
    (hasher_quiet (ro := ro) (fun _ => rfl) hx pk q0).bind fun ⟨_, st⟩ ⟨e, hr⟩ => by
      cases e; exact (verify_quiet h ro pk [] hr).bind fun r hr => ⟨by rw [← hr.1], hr.2⟩
  have suf (pk) : All (fun r => r.1 = ([], spoilt C.P, false) ∧ Quiet r.2.1) (C.sufRun (hasher C xs) pk) := by
    unfold sufRun
    rw [guard_hasher]
    exact (hasher_quiet (ro := C.sprRO) (fun _ => rfl) hx pk q0).bind fun ⟨_, st⟩ ⟨e, hr⟩ => by
      cases e; exact (verify_quiet h _ pk [] hr).bind fun r hr => all_any _ fun _ => ⟨by rw [← hr.1], hr.2⟩
  cases strong
  · refine ⟨hiding_idle hV ?_, ow_idle (C.testedCapped (hasher C xs)) hV h.2.1 h.2.2 (fun pk => ?_) rfl, bl.1⟩
    · exact all_any _ fun kp => (sim ..).bind fun r hr => by simp [hr.1, hr.2.2.2.1, (no_candidates hr.2.2.2.2 _).1]
    · exact (sim ..).bind fun r hr => all_any _ fun _ => by simp [hr.1, (no_candidates hr.2.2.2.2 _).2]
  · refine ⟨hiding_idle hV ?_, ?_, bl.2⟩
    · unfold sufTreeAdv
      rw [guard_hasher]
      exact all_any _ fun kp => (sim ..).bind fun r hr => by simp [hr.1, hr.2.2.2.1, (no_candidates hr.2.2.2.2 _).1]
    · refine ow_idle (fun pk => (C.sufTestedCapped (hasher C xs) pk).lift C.sprAnswer) hV h.2.1 h.2.2 (fun pk => ?_)
        (by unfold sufInverterCapped; rfl)
      exact all_lift ((suf pk).bind fun r hr => by simp [hr.1, (no_candidates hr.2.2.2.2 _).2]) _

/-- With an injective PRG at the parameters of any set, every pair of adversaries obeys the values. -/
theorem binding_injective (s T b) : ∃ E, let C := { faest s T b with E := E }
    C.PrgInjective C.P.ncom ∧ C.PrgInjective (2 * C.P.lam) ∧ ∀ strong t n B D, C.BindingLe C.ideal strong t n B D := by
  obtain ⟨E, h1, h2⟩ := gamesSanity.injective.2 s T b
  have hV := above { faest s T b with E := E }
  exact ⟨E, h1, h2, fun _ _ _ B D => ⟨fun _ => (gamesSanity.injective.1 _).1 h1 B ▸ hV.inj _,
    fun _ _ _ _ => (gamesSanity.injective.1 _).2 h2 D ▸ hV.spr ..⟩⟩

/-! ## QMuBounded: one allowed call, then a query in superposition -/

def muCaller (C : Ctx) : QProg C.MuSig C.P.M 2 Bool :=
  .query (.new 0 [[(0, 0), (0, 1)], [(1, 0)]]) fun _ =>
    .qquery (fun _ => ⟨.H4, []⟩) (fun y w => if y.getLsbD 0 then 1 - w else w)
      (fun y w => ⟨rfl, by split <;> omega⟩) (.measure (· == 1) .pure)

theorem muCaller_bounded (s T b) : let C := faest s T b
    C.QMuBounded (muCaller C) 1 C.muBlocks ∧ ¬ C.QMuBounded (muCaller C) 0 C.muBlocks ∧ ¬ C.QMuBounded (muCaller C) 1 1 := by
  intro C
  have h (mu) : C.badNew C.muBlocks (.new mu [[(0, 0), (0, 1)], [(1, 0)]]) = false := by
    have : 2 ≤ C.P.tau ∧ 2 ≤ C.muBlocks := by
      show 2 ≤ s.params.tau ∧ 2 ≤ (faest s (T0 _) false).muBlocks
      clear mu C T; cases s <;> decide +kernel
    simp [badNew, this]; omega
  refine ⟨⟨by simp [muCaller, QProg.AtMost, isNew], by simp [muCaller, QProg.AtMost, h]⟩,
    fun h => by simpa [muCaller, QProg.AtMost, isNew] using h.1, fun h => by simpa [muCaller, QProg.AtMost, badNew] using h.2⟩

/-! ## Plan.Fresh: EM-128f, 2 of 3, after a corruption and another session -/

open Checks Witness in
theorem fresh_plan (r k pk msg D) :
    let G := G (ParamSet.regenTables _) r
    let p : Plan G := ⟨⟨[true], #v[(1 : Fin 3), (2 : Fin 3)], [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]⟩, #v[false, true, true],
      [(2 : Fin 3), (1 : Fin 3)]⟩
    let s : G.State := { corrupt := [(0 : Fin 3)], seen := [sid _ r], votes := [⟨⟨sid _ r, #v[true, true, false], 0⟩, (1 : Fin 3), []⟩] }
    p.Valid ∧ p.Fresh s ∧ ¬ p.Fresh { s with corrupt := [(1 : Fin 3)] } ∧
      Checks.Same (thresholdSign G s p k pk msg >>= D) (lateSign G.C k pk msg >>= D) := by
  intro G p s
  have ne : p.sid ≠ sid _ r := fun h => nomatch congrArg (·.name) h
  have m : G.members p.Q = [(1 : Fin 3), (2 : Fin 3)] := rfl
  have v : p.Valid := ⟨rfl, rfl, show [(2 : Fin 3), 1].Nodup by decide, Nat.le_refl 2,
    show ∀ i ∈ [(2 : Fin 3), 1], i ∈ [(0 : Fin 3), 1, 2] by decide⟩
  have f : p.Fresh s := ⟨fun h => ne (List.mem_singleton.1 h), fun v h => List.mem_singleton.1 h ▸ ne.symm,
    show ∀ i ∈ [(1 : Fin 3), 2, 1, 2, 2, 1], i ∉ [(0 : Fin 3)] by decide⟩
  exact ⟨v, f, fun h => h.2.2 (1 : Fin 3) (List.mem_cons_self ..) (List.mem_cons_self ..),
    sameDistribution .em128f _ false (regenTables_ok _ _) 3 2 1 r (by decide) (by decide) s p v f k pk msg D⟩

/-! ## Policy: one approved quorum, or all large ones -/

open Witness in
theorem one_quorum (T) (Q₀ : (G T true).Quorum) : (G T true).Policy fun _ Q => Q == Q₀ :=
  fun _ => .inl fun _ _ a b => (beq_iff_eq.1 a).trans (beq_iff_eq.1 b).symm

open Witness in
theorem large_quorums (T) : let G := G T true
    let ok (sid : G.Sid) (Q : G.Quorum) := decide (sid.signers.length + G.t ≤ 2 * (G.members Q).length)
    G.Policy ok ∧ ok (sid T true) #v[true, true, true] ∧ ¬ G.Policy fun _ _ => true :=
  ⟨fun _ => .inr fun _ => of_decide_eq_true, rfl, fun h => (h (sid T true)).elim
    (fun h => absurd (show (#v[true, true, false] : Vector Bool 3) = #v[false, true, true] from h _ _ rfl rfl) (by decide))
    fun h => absurd (h #v[true, true, false] rfl) (show ¬ 5 ≤ 4 by decide)⟩

open Witness in
/-- Names the approved quorum to party 1 and another quorum to party 2. -/
def twoQuorums (T) : (G T true).Forger := fun _ =>
  .query (.corrupt (0 : Fin 3)) fun _ => .query (.presign (sid T true) default (.replicate _ (zero _))) fun _ =>
  .query (.round1 (sid T true) (1 : Fin 3) #v[true, true, false] []) fun _ =>
  .query (.round1 (sid T true) (2 : Fin 3) #v[true, false, true] [true]) fun _ => .pure ([], [])

open Witness in
def twoQuorumsS (T) : Static.Forger (G T true) := fun _ _ =>
  .query (.presign 0 (sid T true) (.replicate _ (zero _))) fun _ =>
  .query (.round1 (sid T true) (1 : Fin 3) #v[true, true, false] [] default) fun _ =>
  .query (.round1 (sid T true) (2 : Fin 3) #v[true, false, true] [true] default) fun _ => .pure ([], [])

open Witness in
theorem callers_apply (T) :
    type_of% (callersSuffice (G T true) _ (twoQuorums T) (Nat.lt_succ_self 1) rfl (one_quorum T #v[true, true, false])) :=
  callersSuffice (G T true) _ (twoQuorums T) (Nat.lt_succ_self 1) rfl (one_quorum T #v[true, true, false])

open Witness in
theorem static_callers_apply (T) : type_of% (Static.callersSuffice (G T true) (E T true) _ (twoQuorumsS T) (Nat.lt_succ_self 1) rfl
    (one_quorum T #v[true, true, false])) :=
  Static.callersSuffice (G T true) (E T true) _ (twoQuorumsS T) (Nat.lt_succ_self 1) rfl (one_quorum T #v[true, true, false])

/-! ## Direct signing: a hash query, a run and a call of the owner -/

open Unmodified

abbrev direct : Group := ⟨faest .em128f (ParamSet.regenTables _) false, 3, 2, 0, false⟩

def runner : Forger direct := fun _ shares =>
  .query (.ro ⟨.H20, []⟩) fun _ =>
  .query (.run #v[(0 : Fin 3), (1 : Fin 3)] #v[[], []] (.replicate _ ((shares (0 : Fin 3)).getD default))) fun _ =>
  .query (.sign [true]) fun σ => .pure ([true], σ.toList)

theorem runner_bounded : Bounded runner 1 2 := fun _ _ =>
  ⟨fun t => by simp [runner, AtMost, Call.isRO], by simp [runner, AtMost, Call.isRunOrSign]⟩

theorem runner_tight : ¬ Bounded runner 0 2 ∧ ¬ Bounded runner 1 1 :=
  ⟨fun h => by simpa [runner, AtMost, Call.isRO] using (h ⟨0, 0⟩ fun _ => none).1 .H20,
    fun h => absurd (((h ⟨0, 0⟩ fun _ => none).2 0).2 .refused).1 (by decide)⟩

theorem direct_apply :
    type_of% (directClosed .em128f _ false 3 2 (by decide) (regenTables_ok _ _) [(0 : Fin 3)] (by decide) (fun _ => 0)
      runner 1 2 0 runner_bounded (by decide) Rat.le_refl) ∧
    probROM (getsStuck [(0 : Fin 3)] runner) ≤ (1 + 2 : Nat) * direct.C.epsNone :=
  ⟨directClosed .em128f _ false 3 2 (by decide) (regenTables_ok _ _) [(0 : Fin 3)] (by decide) (fun _ => 0)
      runner 1 2 0 runner_bounded (by decide) Rat.le_refl,
    (directStuck .em128f _ false 3 2 (by decide) (regenTables_ok _ _) [(0 : Fin 3)] (by decide) (fun _ => 0) runner).1
    1 2 runner_bounded⟩

end Faest.Witnesses.Ideal

/-! ## Ordinary signing against quantum forgers -/
namespace Faest.Witnesses.QuantumSign
open Prog hiding pure bind
open Ctx Quantum Quantum.Sign Quantum.Sanity
variable {C : Ctx}

abbrev Run (C : Ctx) := QProg C.PreSig C.P.M (2 + 2) (Bits × Bits)

/-- Ask for signatures on distinct messages, and give up. -/
def signs (C : Ctx) : Nat → Run C
  | 0 => .pure ([], { Signature.read C.P [] with ch3 := -1 }.toBits)
  | n + 1 => .query (.sign (List.replicate n false) 0) fun _ => signs C n

/-- Ask for presignatures and finish each. The first has number `i`. -/
def finishes (k : Run C) (i : Nat) : Nat → Run C
  | 0 => k
  | j + 1 => .query .pre fun _ => .query (.fin i [true]) fun _ => finishes k (i + 1) j

/-- Query `H₂³` on two short inputs in superposition, and write one bit of the answer to the register. -/
def hashes {S : Sig} {m : Nat} {α : Type} (k : QProg S m (2 + 2) α) : Nat → QProg S m (2 + 2) α
  | 0 => k
  | q + 1 => .gate reflect reflect_short <| .qquery (fun w => ⟨.H23, qubit w :: toBits (BitVec.ofNat 128 q)⟩)
      (fun y w => join (qubit w) (if y.getLsbD 0 then (rest w).rev else rest w))
      (fun y w => by cases y.getLsbD 0 <;> simp) (hashes k q)

def eager (C : Ctx) (q qs qp : Nat) : C.QPreForger := ⟨2 + 2, fun _ => hashes (finishes (signs C qs) 0 qp) q⟩

variable {P : C.PreQ → Bool} {P' : Query → Bool} {k : Run C}

theorem signs_none (h : ∀ m ρ, P (.sign m ρ) = false) (n j) : (signs C n).AtMost P P' j := by
  induction n with
  | zero => trivial
  | succ n ih => exact QProg.atMost_query.2 ⟨by simp [h], fun _ => by simpa [h] using ih⟩

theorem signs_count (n j) : (signs C n).AtMost PreQ.isSign P' j ↔ n ≤ j := by
  induction n generalizing j with
  | zero => simp [signs, QProg.AtMost]
  | succ n ih =>
    rw [signs, QProg.atMost_query]
    simp only [PreQ.isSign, ite_true, ih, true_implies]
    exact ⟨fun h => by have := h.2 none; omega, fun h => ⟨by omega, fun _ => by omega⟩⟩

theorem signs_once (msg : Bits) (n) : (signs C n).AtMost (isSignOf C msg) P' (if msg.length < n then 1 else 0) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine QProg.atMost_query.2 ⟨fun e => ?_, fun _ => ?_⟩
    · have : msg.length = n := by simp only [isSignOf, beq_iff_eq] at e; simp [← e]
      simp [this]
    · split
      · next e =>
        have : msg.length = n := by simp only [isSignOf, beq_iff_eq] at e; simp [← e]
        simpa [this] using ih
      · exact ih.mono (by split <;> split <;> omega)

theorem finishes_free (h : P .pre = false) (h' : ∀ j m, P (.fin j m) = false) {n} (hk : k.AtMost P P' n) (i j) :
    (finishes k i j).AtMost P P' n := by
  induction j generalizing i with
  | zero => exact hk
  | succ j ih => simpa [finishes, QProg.AtMost, h, h'] using fun _ => ih _

theorem finishes_count (hk : k.AtMost PreQ.isPre P' 0) (i j) : (finishes k i j).AtMost PreQ.isPre P' j := by
  induction j generalizing i with
  | zero => exact hk
  | succ j ih => simpa [finishes, QProg.AtMost, PreQ.isPre] using fun _ => ih _

theorem hashes_free (h : ∀ x, P' ⟨.H23, x⟩ = false) {n} (hk : k.AtMost P P' n) (q) : (hashes k q).AtMost P P' n := by
  induction q with
  | zero => exact hk
  | succ q ih => simp_all [hashes, QProg.AtMost]

theorem hashes_count (hk : k.AtMost P P' 0) (q) : (hashes k q).AtMost P P' q := by
  induction q with
  | zero => exact hk
  | succ q ih =>
    simp only [hashes, QProg.AtMost]
    split
    · exact ⟨by omega, ih⟩
    · exact ih.mono (by omega)

theorem hashes_exact (q j) (h : (hashes k q).AtMost P (·.tag = .H23) j) : q ≤ j := by
  induction q generalizing j with
  | zero => omega
  | succ q ih =>
    have t : (List.finRange (2 + 2)).any (fun _ => true) = true := by decide
    simp only [hashes, ite_true, QProg.AtMost, decide_true, t] at h
    have := ih _ h.2; omega

theorem eager_idle (g : C.grindOk (-1) = false) (q qs qp) :
    Idle (eager C q qs qp) ∧ ∀ pk, ((eager C q qs qp).run pk).Unitary := by
  let I (p : Run C) := p.Always (fun r => C.grindOk (Signature.read C.P r.2).ch3 = false) ∧ p.Unitary
  have s : I (signs C qs) := by
    induction qs with
    | zero => exact ⟨by simp only [signs, QProg.Always, Signature.read_toBits, g], trivial⟩
    | succ n ih => exact ⟨fun _ => ih.1, fun _ => ih.2⟩
  have f i : I (finishes (signs C qs) i qp) := by
    induction qp generalizing i with
    | zero => exact s
    | succ n ih => exact ⟨fun _ _ => (ih _).1, fun _ _ => (ih _).2⟩
  have h : I (hashes (finishes (signs C qs) 0 qp) q) := by
    induction q with
    | zero => exact f 0
    | succ n ih => exact ⟨ih.1, Tight.Total.reflect_eq, ih.2⟩
  exact ⟨fun _ => h.1, fun _ => h.2⟩

/-- The forger is within its budgets, and needs the whole budget for hash queries. -/
theorem eager_bounded (q qs qp) : C.QPreBounded (eager C q qs qp) q qs qp ∧ Repeats C (eager C q qs qp) 1 ∧
    Seeks C (eager C q qs qp) 0 ∧ ∀ j, C.QPreBounded (eager C q qs qp) j qs qp → q ≤ j :=
  ⟨fun _ => ⟨fun _ => hashes_count (finishes_free rfl (fun _ _ => rfl) (signs_none (fun _ _ => rfl) _ _) _ _) _,
    hashes_free (fun _ => rfl) (finishes_free rfl (fun _ _ => rfl) ((signs_count _ _).2 (Nat.le_refl _)) _ _) _,
    hashes_free (fun _ => rfl) (finishes_count (signs_none (fun _ _ => rfl) _ _) _ _) _⟩,
   fun _ msg => hashes_free (fun _ => rfl) (finishes_free rfl (fun _ _ => rfl) ((signs_once msg qs).mono (by split <;> omega)) _ _) _,
   fun _ => hashes_free (fun _ => rfl) (finishes_free rfl (fun _ _ => rfl) (signs_none (fun _ _ => rfl) _ _) _ _) _,
   fun j h => hashes_exact q j ((h ⟨0, 0⟩).1 .H23)⟩

/-! `watch` measures before each query, so outcomes that no basis state gives have to be left out. -/
section
variable {S S' : Sig} {m d : Nat} {α β σ : Type}

def Mostly (P : α → Prop) : QProg S m d α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, Mostly P (k i)
  | .query _ k => ∀ r, Mostly P (k r)
  | .measure b k => ∀ w, Mostly P (k (b w))
  | .gate _ _ k | .qquery _ _ _ k => Mostly P k

theorem of_always {P} {p : QProg S m d α} (h : p.Always P) : Mostly P p := by
  induction p with
  | pure a => exact h
  | unif _ _ ih | query _ _ ih => exact fun i => ih i (h i)
  | measure _ _ ih => exact fun _ => ih _ (h _)
  | gate _ _ _ ih | qquery _ _ _ _ ih => exact ih h

theorem andThen {P Q} {p : QProg S m d α} {f : α → QProg S m d β} (h : Mostly P p) (e : ∀ a, P a → Mostly Q (f a)) :
    Mostly Q (p.bind f) := by
  induction p with
  | pure a => exact e a h
  | unif _ _ ih | query _ _ ih => exact fun i => ih i (h i)
  | measure _ _ ih => exact fun w => ih _ (h w)
  | gate _ _ _ ih | qquery _ _ _ _ ih => exact ih h

theorem after {Q} {p : Prog S α} {f : α → QProg S m d β} (h : ∀ a, Mostly Q (f a)) : Mostly Q ((QProg.ofProg p).bind f) :=
  andThen (P := fun _ => True) (of_always (Lift.always_ofProg (all_of_forall (fun _ => trivial) _))) fun a _ => h a

theorem inv {P} {I : σ → Prop} {p : QProg S m d α} (h : Mostly P p) {g : Prog.Handler S S' σ} (ov)
    (hI : ∀ q s, I s → All (I ·.2) (g q s)) {s} (hs : I s) : Mostly (fun r => P r.1 ∧ I r.2) (p.simulate g ov s) := by
  induction p generalizing s with
  | pure a => exact ⟨h, hs⟩
  | unif n k ih => exact fun i => ih i (h i) hs
  | query q k ih => exact andThen (of_always (Lift.always_ofProg (hI q s hs))) fun r e => ih _ (h _) e
  | gate U _ k ih => exact ih h hs
  | measure b k ih => exact fun i => ih _ (h i) hs
  | qquery x put _ k ih => exact ih h hs

theorem under {P} {p : QProg S m d α} (h : Mostly P p) (g : Prog.Handler S S' σ) (ov s) : Mostly (P ·.1) (p.simulate g ov s) := by
  induction p generalizing s with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) _
  | query q k ih => exact after fun r => ih _ (h _) _
  | gate U _ k ih => exact ih h _
  | measure b k ih => exact fun i => ih _ (h i) _
  | qquery x put _ k ih => exact ih h _

theorem fst {P} {p : QProg S m d α} (h : Mostly P p) (g : Prog.Handler S S' σ) (ov s) :
    Mostly P ((p.simulate g ov s).bind (.pure ·.1)) := andThen (under h g ov s) fun _ e => e

theorem lifted {P} {p : QProg S m d α} (h : Mostly P p) (g : (q : S.Q) → Prog S' (S.R q)) : Mostly P (p.lift g) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact after fun r => ih r (h r)
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih _ (h i)
  | qquery x put _ k ih => exact ih h

theorem never {p : QProg (RO m) m d Bool} (h : Mostly (· = false) p) : probQROM p = 0 := by
  have : ∀ H ψ, p.runK H ψ (fun a χ => b2r a * qnorm χ) = 0 := fun H ψ => by
    induction p generalizing ψ with
    | pure a => cases h; simp [b2r]
    | unif n k ih => simp only [QProg.runK_unif, fun i => ih i (h i), avg_const]
    | query q k ih => exact ih _ (h _) _
    | gate U _ k ih => exact ih h _
    | measure b k ih =>
      have e (v) : (k v).runK H (cut b v ψ) (fun a χ => b2r a * qnorm χ) = 0 := by
        by_cases c : ∃ w, b w = v
        · obtain ⟨w, rfl⟩ := c; exact ih _ (h w) _
        · rw [show cut b v ψ = fun _ => 0 from funext fun w => ite_eq_right fun e => c ⟨w, e⟩]
          exact runK_null H _ fun _ => by rw [qnorm_zero, Rat.mul_zero]
      simp only [QProg.runK_measure, e, Rat.add_zero]
    | qquery x put _ k ih => exact ih h _
  exact (prob_eq_classical (q := .pure false) fun H => this H _).trans rfl

theorem watch_mostly {P pk} {p : QProg C.PreSig C.P.M d (Bits × Bits)} (h : p.Always P)
    (c : p.AtMost (PreQ.isRO .H3) (·.tag = .H3) 0) (len) : Mostly P (watch C pk p len) := by
  induction p generalizing len with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) (c i) _
  | gate U _ k ih => exact ih h c _
  | measure b k ih => exact fun i => ih _ (h _) (c _) _
  | qquery x put _ k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 c
    intro w
    have e : hasKey C pk (x w) = false := Bool.eq_false_iff.2 fun e =>
      absurd (a (List.any_eq_true.2 ⟨w, List.mem_finRange w, (Bool.and_eq_true_iff.1 e).1⟩)) (by decide)
    simp only [e]
    exact ih h (b.mono (by split <;> omega)) _
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 c
    have n : ¬ PreQ.isRO .H3 q = true := fun e => absurd (a e) (by decide)
    have z : keyOfCall C pk q = none := by
      cases q with
      | ro x => simp only [PreQ.isRO, decide_eq_true_eq] at n; simp [keyOfCall, hasKey, n]
      | _ => rfl
    rw [watch, z]
    exact fun r => ih r (h r) (by simpa only [ite_eq_right n] using b r) _

end

def GivesUp (B : C.QPreForger) : Prop := ∀ pk, Mostly (fun r => C.grindOk (Signature.read C.P r.2).ch3 = false) (B.run pk)

theorem play_fails {B : C.QPreForger} (h : GivesUp B) (strong pk ss) : Mostly (· = false) (Quantum.play C strong B pk ss) :=
  andThen (under (h pk) _ _ _) fun _ e => of_always (Lift.always_ofProg (wins_idle strong pk e))

theorem spr_zero (hP : ParamsOK C.P) {B : C.QPreForger} (h : GivesUp B) (n) : C.advQSPR (Quantum.sprAdv C B n) = 0 := by
  have : Mostly (·.2.1 = (0, 0)) (Quantum.sprAdv C B n) := after fun _ => after fun _ =>
    after fun ts => lifted (S := C.O) (andThen (inv (h _) _ (oracles_ground _ ts.toList) (s := {}) nofun)
      fun r e => by
        simp only [bind_eq, pure_eq, QProg.ofProg_bind]
        refine after fun x => ?_
        rw [List.findSome?_eq_none_iff.2 fun y hy => ?_]
        · rfl
        · cases hσ : y.2 with
          | none => rfl
          | some σ =>
            refine ite_eq_right fun q => ?_
            have := e.2 y hy σ hσ
            rw [show σ.ch3 = (Signature.read C.P r.1.2).ch3 from (congrArg Signature.ch3 q :), e.1] at this
            cases this) _
  refine never (andThen (under this _ _ _) fun ⟨⟨t, j, k⟩, _⟩ e => ?_)
  cases e
  simp only [bind_eq, pure_eq, QProg.ofProg_bind]
  exact after fun _ => by simp [Mostly, Ctx.secondPreimage, hidden_zero hP]

theorem no_advantage (hP : ParamsOK C.P) {strong} {B : C.QPreForger} (h : GivesUp B) (n) : Harmless C strong B n := by
  have t : Mostly (· = false) (treeAdv C strong B n) :=
    after fun kp => after fun ts => lifted (S := C.O) (play_fails h _ _ _) _
  have p : ∀ l J, C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (treeAdv C strong B n) l) J) = 0 := fun l J =>
    zero_of (never (after fun k => lifted (fst (lifted t _) _ _ _) _)) Rat.le_refl (probQROM_nonneg _)
  have k : C.advQPrg (1 / 2 ^ 10) (pkAdv C strong B n) = 0 :=
    zero_of (never (after fun kp => fun _ => after fun _ => after fun _ =>
      after fun _ => fst (play_fails h _ _ _) _ _ _)) (by decide +kernel) (probQROM_nonneg _)
  have i : C.advQInj (injAdv C strong B n) = 0 := by
    have : Mostly (·.2.2 = []) (injAdv C strong B n) := lifted (after fun _ => after fun _ =>
      after fun _ => lifted (S := C.O) (andThen (under (h _) _ _ _) fun r e => by
        simp only [bind_eq, pure_eq, QProg.ofProg_bind]
        exact andThen (of_always (Lift.always_ofProg (wins_idle _ _ e))) fun w hw => after fun _ => by cases hw; rfl) _) _
    refine never (andThen this fun ⟨a, b, l⟩ e => ?_)
    cases e
    simp only [bind_eq, pure_eq, QProg.ofProg_bind]
    exact after fun _ => by simp [Mostly]
  refine ⟨by simp [keyTerms, k, i, spr_zero hP h, Rat.add_zero], fun E hE => ?_, p⟩
  simp only [treeTerms, p, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl
  · exact zero_of (never (lifted t _)) (by decide +kernel) (probQROM_nonneg _)
  · simp [Final.sumTo_eq, lsum_zero]

/-- The heuristic for a forger that hashes in superposition, finishes presignatures and asks for signatures. -/
def Met (C : Ctx) : Prop := ∀ strong q qs qp N p,
  let B := withoutSign C qp (remembered C (randomised C (eager C q qs qp)))
  let B' := withoutSign C qp (watched C (remembered C (eager C q qs qp)))
  GenericTree C strong B (qp + qs) false N p ∧ GenericPRP C strong B (qp + qs) false N p ∧
    GenericTree C strong B' (qp + qs) true N p ∧ GenericPRP C strong B' (qp + qs) true N p

theorem met (hP : ParamsOK C.P) (g : C.grindOk (-1) = false) (hl : leafClash C ≤ 2 ^ 5 / 2 ^ C.P.lam) : Met C :=
  fun strong q qs qp N p => by
  have h1 := harmless hP (strong := strong) (idle_without (idle_remembered (idle_randomised (eager_idle g q qs qp).1)) qp) (qp + qs)
  have h2 := no_advantage hP (strong := strong) (B := withoutSign C qp (watched C (remembered C (eager C q qs qp))))
    (fun pk => after fun _ => fst (watch_mostly (idle_remembered (eager_idle g q qs qp).1 pk)
      (remembered_count pk ((eager_bounded q qs qp).2.2.1 pk)) _) _ _ _) (qp + qs)
  have z : ∀ {x : Rat} {p}, x = 0 → x ≤ generic C N p := fun e => e ▸ generic_nonneg ..
  exact ⟨⟨⟨z h1.1, hl⟩, z (h1.2.1 _ (.head _))⟩, ⟨⟨z h1.1, hl⟩, fun _ _ => z (h1.2.2 _ _)⟩,
    ⟨⟨z h2.1, hl⟩, z (h2.2.1 _ (.head _))⟩, ⟨z h2.1, hl⟩, fun _ _ => z (h2.2.2 _ _)⟩

theorem grind_fails (s : ParamSet) : ((-1 : BitVec s.params.lam).extractLsb' s.params.nD s.params.w == 0) = false := by
  cases s <;> decide

theorem sumFin_gt {c : Rat} : ∀ {n} {f : Fin (n + 1) → Rat}, (∀ i, c < f i) → c * ((n + 1 : Nat) : Rat) < sumFin (n + 1) f
  | 0, f, h => by have := h (Fin.last 0); simp only [sumFin]; grind
  | n + 1, f, h => by
    have := sumFin_gt (f := fun i => f i.castSucc) fun _ => h _
    have := h (Fin.last _)
    rw [sumFin]; simp only [Rat.natCast_add] at *; grind

theorem expect_gt {α} {Q : α → Prop} {p : Prog Sig.empty α} (hp : All Q p) {f : α → Rat} {c} (h : ∀ a, Q a → c < f a) :
    c < p.expect f := by
  induction p with
  | pure a => exact h a hp
  | unif n k ih =>
    exact (Rat.lt_div_iff (Rat.natCast_pos.2 (Nat.succ_pos n))).2 (sumFin_gt fun i => ih i (hp i))
  | query q => exact nomatch q

/-- `Met` holds without any hypothesis when some block cipher stands in the place of AES in the tree. -/
theorem generic_for_some_cipher (s T x) : ∃ E : (faest s T x).Ciph, Ideal.Valid E ∧ Met ((faest s T x).withE E) :=
  Classical.byContradiction fun n =>
    Rat.not_lt.2 (idealLeaf s T x) (expect_gt Ideal.all_valid fun E v =>
      Rat.not_le.1 fun hl => n ⟨E, v, met s.paramsOK (grind_fails s) hl⟩)

/-- `QSignNumbers`, `QSignNumbersPRP` and `Tight.SignNumbers` at 128 bits, given the value of `ε_leaf` for AES. -/
theorem numbers_apply (strong) :
    let C := faest .em128f (ParamSet.regenTables _) false
    leafClash C ≤ 2 ^ 5 / 2 ^ C.P.lam →
    (∀ A ∈ [randomised C (eager C (2 ^ 50) (2 ^ 64) 0), eager C (2 ^ 26) (2 ^ 64) 0],
      probQROM (C.qPreGame strong A) ≤ 1 / 2) ∧
    (∀ A ∈ [randomised C (eager C (2 ^ 39) (2 ^ 32) 0), eager C (2 ^ 24) (2 ^ 32) 0],
      probQROM (C.qPreGame strong A) ≤ 1 / 2) ∧
    ∀ A ∈ [randomised C (eager C (2 ^ 50) (2 ^ 28) 0), eager C (2 ^ 25) (2 ^ 28) 0],
      probQROM (C.qPreGame strong A) ≤ 1 / 2 := fun hl => by
  have hT := regenTables_ok .em128f false
  have hW := regenTablesInjectiveIrreducible .em128f false
  have g : (faest .em128f (ParamSet.regenTables _) false).grindOk (-1) = false := grind_fails .em128f
  have m := met (C := faest .em128f (ParamSet.regenTables _) false) (ParamSet.paramsOK _) g hl strong
  have t q qs h := qSignNumbers .em128f _ false strong hT hW.1 _ q qs 0 (eager_bounded q qs 0).1 h rfl qs (Nat.le_refl _)
  have p q := qSignNumbersPRP .em128f _ false strong hT hW.1 _ q (2 ^ 32) 0 (eager_bounded q _ 0).1 (by decide) 32 (by decide)
  have u q := Tight.signNumbers .em128f _ false strong hT hW.1 _ q (2 ^ 28) 0 (eager_bounded q _ 0).1 (by decide) hW.2
    (eager_idle g _ _ _).2 (2 ^ 64) 28 (by decide) (Nat.le_refl _) (.head _)
  have c := (hides_zero .em128f _ false strong hT hW.1 (A := guess _) (q := 0) (fun _ => ⟨fun _ => trivial, trivial, trivial⟩) 0).2.1
  have hides q R hR (α : Rat) (h : 0 ≤ α) : Tight.TreeHidesSigning _ strong R 0 64 α := ⟨Rat.le_trans c h, fun f l _ B hB => by
    rw [tree_zero (Tight.signResources .em128f _ false strong hT hW.1 _ q (2 ^ 28) 0 (eager_bounded q _ 0).1 (by decide)
      R hR f l B hB).1 Rat.le_refl]
    exact h⟩
  have pos {x : Rat} (h : 0 ≤ x) : 0 ≤ x + 1 / 2 ^ 45 := Rat.add_nonneg h (by decide +kernel)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨(t _ _ (by decide)).1 (.head _) (eager_bounded _ _ _).2.1 (Nat.zero_add (2 ^ 64) ▸ (m _ _ 0 _ _).1),
      (t _ _ (by decide)).2 (.tail _ (.head _)) (Nat.zero_add (2 ^ 64) ▸ (m _ _ 0 _ _).2.2.1)⟩,
    ⟨(p _).1 rfl (.tail _ (.head _)) nofun (Nat.zero_add (2 ^ 32) ▸ (m _ _ 0 _ _).2.1),
      (p _).2 (.tail _ (.head _)) (m _ _ 0 _ _).2.2.2 nofun⟩,
    (u _).1 (.head _) (eager_bounded _ _ _).2.1 (m _ _ 0 _ _).1 (hides _ _ (.head _) _ (pos (generic_nonneg ..))),
    (u _).2 (.tail _ (.head _)) (m _ _ 0 _ _).2.2.1 (hides _ _ (.tail _ (.head _)) _ (pos (generic_nonneg ..)))⟩

end Faest.Witnesses.QuantumSign

/-! ## The three-party MPC -/
namespace Faest.Witnesses.Mpc
open Rep3 Rep3.Three Rep3.Implemented

/-- All three join, and then every channel delivers `n` times. -/
def history (ident : Bits) (input : Party → Bits) (n : Nat) : List Action :=
  [0, 1, 2].map (fun i => .join i ident (input i)) ++
    (List.replicate n [.deliver 0 1, .deliver 0 2, .deliver 1 0, .deliver 1 2, .deliver 2 0, .deliver 2 1]).flatten

theorem fair (ident input n) : Fair ident input n (history ident input n) := by
  refine ⟨_, _, rfl, fun i => ?_, by simp, fun g hg i j ne => ?_⟩
  · match i with | 0 | 1 | 2 => rfl
  · rw [List.eq_of_mem_replicate hg]
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl ne
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp

/-- The conclusions of `Finishes` and `RarelyStops` on that history. -/
def Runs (L : Listing) (P : Program) (p : Rat) : Prop := ∃ B, let π := protocol P.inputs fun _ => ⟨L, settings⟩
  π.Reads B ∧ ∀ ident, ∃ n, ∀ input,
    (∀ expand (fresh : Party → Seed × Seed), let v := (netAfter none (fun i => π.start expand (fresh i) i) (history ident input n)).view none
      (∀ i, v.status i = .stopped) ∨ ∃ coins, ∀ i, v.status i = .output ((P.run (fun i => ofBits _ (input i)) coins).to i)) ∧
    ∀ (E : Setting) i, E.corrupt = none →
      Prog.prob ((Prog.bits B).bind fun σ => .pure ((E.real π σ.getLsbD (history ident input n)).status i matches .stopped)) ≤ p

theorem fair_mono {ident input m n h} (l : m ≤ n) : Fair ident input n h → Fair ident input m h :=
  fun ⟨s, p, a, b, c, d⟩ => ⟨s, p, a, b, Nat.le_trans l c, d⟩

theorem runs {L P p} (v : Listing.Valid L P) (w : Works L P p) : Runs L P p := by
  obtain ⟨B, r, s⟩ := w
  obtain ⟨B', hB⟩ := readsBounded ⟨L, settings⟩ P.inputs
  refine ⟨B, r.reads, fun ident => ?_⟩
  obtain ⟨m, hm⟩ := finishes P (fun _ => ⟨L, settings⟩) B' ident
    ⟨v, fun _ _ _ => single_valid _, fun _ _ _ _ => keeps_plain _ _, hB⟩
  obtain ⟨n, hn⟩ := s ident
  exact ⟨max m n, fun input => ⟨hm input _ (fair_mono (Nat.le_max_left ..) (fair ..)), hn input _ (fair_mono (Nat.le_max_right ..) (fair ..))⟩⟩

variable (T : Tables ParamSet.em128f.params) (sk : Bool)

abbrev keys := keyGenListing .em128f T sk byRound (.replicate 10 .direct) 127
theorem keys_valid : (keys T sk).Valid (keyGenProgram (faest .em128f T sk) 127) :=
  keyGenListingValid .em128f T sk byRound _ 127 rfl (fun _ h => h) rfl

theorem keyGen_runs : Runs (keys T sk) (keyGenProgram (faest .em128f T sk) 127) (131 / 2 ^ 64) :=
  runs (keys_valid T sk) (works (keys_valid T sk) (keyGenRarelyStops .em128f T sk _ _ 127 rfl rfl (fun _ _ => Checks.early_byRound _)
    fun _ _ _ => Checks.early_byRound _) (by decide +kernel))

/-- A batch of 1024 with the three options, all masks and 31 pairs of layers. -/
theorem presign_runs (pk) : let P : Presigner (faest .em128f T sk) :=
      ⟨shakeHash _, pk, ⟨none, 1024, true, true, true⟩, fun _ => plan .em128f 31 68, true, E2E.paced (2 ^ 30 < packedSize ·)⟩
    Runs P.listing (presignProgram _ P.H pk P.batch) (1.002 * early .em128f / 2 ^ 54) :=
  runs (presignListingValid .em128f T sk rfl _ (by dsimp only; exact isShake_shakeHash _) (fun _ => by dsimp only; decide +kernel) E2E.Paced.sound)
    (presign rfl T sk paces cuts pk _ true (fun _ => 31) (fun _ => 68) rfl (fun _ => by decide) fun _ => by decide +kernel).1

/-- A protocol that outputs bit `B` of its stream reads `B + 1` bits and not `B`. -/
theorem reads_sharp (B) : let π : Protocol := fun _ _ _ own _ => .done ([own B], []); π.Reads (B + 1) ∧ ¬ π.Reads B := by
  refine ⟨fun _ _ _ _ _ _ _ h => by simp only [(h B (Nat.lt_succ_self B)).1], fun h => ?_⟩
  have := h 0 [] [] (fun _ => false) (fun _ => false) (· == B) (fun _ => false) fun n l => ⟨by simp; omega, rfl⟩
  simp at this

theorem branch_exists : ∀ L : Listing, ∃ b, L.Branch b
  | .done => ⟨_, .done⟩
  | .step i next => have ⟨_, h⟩ := branch_exists (next (.replicate i.opens.length false)); ⟨_, .step _ (by simp) h⟩

theorem branch_seq {L : Listing} : ∀ {l b}, (Listing.seq l L).Branch b → ∃ r, b = l ++ r ∧ L.Branch r
  | [], b, h => ⟨b, rfl, h⟩
  | _ :: _, _, .step _ _ h => have ⟨r, e, k⟩ := branch_seq h; ⟨r, congrArg _ e, k⟩

/-- Key generation has a well-formed branch with coins, a layer of products, a check and an opening, each allowed in its place. -/
theorem keyGen_branch : ∃ b, (keys T sk).Branch b ∧ WellFormed (fun _ => 0) (keyGenProgram (faest .em128f T sk) 127).coins b ∧
    .coin 640 ∈ b ∧ (∃ p, .layer [p] ∈ b) ∧ .check ∈ b ∧ ∃ x, .opening [x] ∈ b := by
  obtain ⟨b, h⟩ := branch_exists (keys T sk)
  refine ⟨_, h, (keys_valid T sk).wellFormed _ h, ?_⟩
  obtain ⟨_, rfl, h₁⟩ := branch_seq (l := List.map _ _) h
  obtain ⟨_, rfl, h₂⟩ := branch_seq (l := byRound _ ++ _) h₁
  cases h₂
  exact ⟨List.mem_append_left _ (.head _), ⟨_, List.mem_append_right _ (.head _)⟩, List.mem_append_right _ (.tail _ (.head _)),
    _, List.mem_append_right _ (.tail _ (.tail _ (.head _)))⟩

open BadListings in
/-- Two masked products in one layer, the second with the mask of the first as an operand. -/
theorem masked : WellFormed (fun _ => 2) 0 (wrap [.layer [pubd 0 (key 0) one nil, pubd 1 (ρ 0) (key 1) nil]]) where
  allowed before i after e := by
    have wire (w b) (d : Defined (fun _ => 2) b w) : Lin.Available (·.val w) (fun _ => 2) b :=
      ⟨fun _ _ _ => by simp, fun _ _ h _ => h w d⟩
    have const (c : K) (b) : Lin.Available (fun _ => c) (fun _ => 2) b := ⟨fun _ _ _ => by simp, fun _ _ _ _ => rfl⟩
    match before, e with
    | [], e => cases e; simp [Instr.Allowed, Defined]
    | [_], e => cases e; simp [Instr.Allowed, Defined]
    | [_, _], e =>
      cases e
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> refine ⟨fun l hl => ?_, fun _ => by simp [pubd]⟩ <;>
        simp only [Product.operands, pubd, List.mem_cons, List.not_mem_nil, or_false] at hl <;> rcases hl with rfl | rfl | rfl
      · exact wire _ _ (by decide : 0 < 2)
      · exact const _ _
      · exact const _ _
      · exact wire _ _ ⟨_, .head _⟩
      · exact wire _ _ (by decide : 1 < 2)
      · exact const _ _
    | [_, _, _], e => cases e; trivial
    | [_, _, _, _], e => cases e; exact ⟨rfl, nofun⟩
    | _ :: _ :: _ :: _ :: _ :: _, e => simp [wrap] at e
  names := by decide +kernel
  ends := ⟨_, rfl, rfl⟩
  masks before p after e _ := rightOrder before p after e

open BadListings in
theorem masked_layer : (Instr.layer [pubd 0 (key 0) one nil, pubd 1 (ρ 0) (key 1) nil]).Allowed (fun _ => 2) 0 [.mask [0] .F2, .mask [1] .F2] :=
  masked.allowed _ _ _ rfl

open BadListings in
/-- The premises of (L1): a mask reaches the result of an ordinary product. -/
theorem path : (ρ 0).Uses (.mask [0]) ∧ Path [prod 2 (ρ 0) (key 0)] [0] (.result [2]) :=
  ⟨⟨zero, 1, by decide +kernel⟩, .through (p := prod 2 (ρ 0) (key 0)) .start (.head _) rfl (usesX zero (by decide +kernel))⟩

/-- Any errors, projected to the fields of their products, and among them the error 1 in every product. -/
theorem inFields (ps : List Product) (v : Nat → K) : InFields ps fun t => ps[t]?.elim 0 (·.field.proj (v t)) := fun t => by
  dsimp only; cases ps[t]? <;> simp

theorem inFields_one (ps : List Product) : InFields ps fun t => if t < ps.length then 1 else 0 := fun t => by
  by_cases h : t < ps.length <;> simp [h]

/-- So a relation whose constants are dependent is not valid. -/
theorem dependent (p q : Product) (pairs) : ¬ Relation.Valid ⟨[(1, 0), (1, 1)], pairs⟩ [p, q] := fun v =>
  absurd (v.independent _ (inFields_one _) (by simp [total]) _ (.head _)) (show (1 : K) ≠ 0 by decide +kernel)

theorem multiplies {ps : List Product} {t} (h : t < ps.length) : Multiplies ps t ps[t].field (cell (.x t)) (cell (.y t)) :=
  ⟨by simp [h], Plans.of_x _, Plans.of_y _, fun _ => rfl⟩

/-- One gate of kind `k` records all products of `N`, and the implemented plan for it is valid. -/
theorem oneGate {N : Netlist} {k} (h : FitsGate N k) : let ps := N.map fun g => g.2.product g.1
    ∃ T : Transcript, T.kinds = [k] ∧ T.large = [] ∧ T.Records ps ∧ (T.gate k 0 0 0).Of ps k ∧ T.plan.Valid ps := by
  intro ps
  obtain ⟨e, of, all⟩ := h ps id fun _ _ => List.getElem?_map
  have r : Transcript.Records ⟨[k], fun _ => 1, fun k' _ _ _ => if k' = k then e else {}, []⟩ ps :=
    ⟨by simp, fun k' _ _ _ => by dsimp only; split; next h => exact h ▸ of
                                 next => exact .unused,
     fun t l => .inr ⟨k, .head _, 0, Nat.one_pos, 0, by decide, 0, by decide, by simpa using all t (by simpa [ps] using l)⟩⟩
  exact ⟨_, rfl, rfl, r, r.gates .., implementedPlanValid _ _ r⟩

theorem sbox_gate (t x stage i) : let ps := ((Sbox.direct t x).run stage i).2.map fun g => g.2.product g.1
    ps.length = 6 ∧ ∃ T : Transcript, T.kinds = [.inversion] ∧ T.large = [] ∧ T.Records ps ∧ (T.gate .inversion 0 0 0).Of ps .inversion ∧ T.plan.Valid ps :=
  ⟨rfl, oneGate (gatesFit.1 t x stage i)⟩

theorem chi_gate (t y z A stage i) :
    let ps := ((Keccak.chiCircuit t (tab 5 (Keccak.index · y z)) A).run stage i).2.map fun g => g.2.product g.1
    ps.length = 5 ∧ ∃ T : Transcript, T.kinds = [.chi] ∧ T.large = [] ∧ T.Records ps ∧ (T.gate .chi 0 0 0).Of ps .chi ∧ T.plan.Valid ps :=
  ⟨rfl, oneGate (gatesFit.2 t y z A stage i)⟩

end Faest.Witnesses.Mpc

namespace Faest.Witnesses.EndToEnd
open Prog hiding pure bind
open Rep3 Rep3.E2E Rep3.E2E.Adaptive Rep3.Teeth

/-! ## The three-party deployments: EM-128f with SHAKE128, `2^32` sessions, and the menu of `Teeth.lean` -/

variable (dealt : Bool) (helper corrupt : Option Party)

theorem standard : (base dealt helper corrupt).Standard := ⟨.em128f, _, true, rfl, rfl⟩
theorem valid : (base dealt helper corrupt).ValidMenu (menu dealt helper corrupt) := (choice_valid dealt helper corrupt).choose_spec

/-- The second session of a batch of two, with three signers. -/
def session : Session := ⟨⟨none, 2, true, true, false⟩, [], 1⟩

theorem proper : Job.Proper .keyGen ∧ session.job.Proper ∧ ¬ Job.Proper (.presign ⟨none, 0, false, false, false⟩ []) :=
  ⟨trivial, Nat.le_succ 1, Nat.not_succ_le_zero 0⟩

theorem simulated (C : Ctx) : Nonempty (Scenario.Simulated C) := ⟨{}⟩

def view : View Bits := ⟨fun _ _ => [], fun _ => .waiting⟩

/-- One call of each kind. -/
def everyCall {C : Ctx} {α : Type} (k : Prog (Api C) α) : Prog (Api C) α :=
  .query (.join .keyGen 1 []) fun _ => .query (.join session.job 1 []) fun _ => .query (.send session.job 1 [true]) fun _ =>
  .query (.deliver session.job 1 2) fun _ => .query (.round1 session 1 #v[true, true, false] [] 0) fun _ =>
  .query (.round2 session 1 [] default 0) fun _ => .query (.sign [] 0) fun _ => k

def busy (C : Ctx) : Adversary C := fun _ => everyCall (.pure ([true], [[]]))

theorem busy_bounded (C) : (busy C).Bounded 2 1 ∧ ¬ (busy C).Bounded 1 1 ∧ ¬ (busy C).Bounded 2 0 := by
  simp [Adversary.Bounded, busy, everyCall, AtMost, Call.isRequest, Call.isSign]
  exact ⟨⟨view, view, trivial⟩, view, view, .refused, trivial⟩

/-- It corrupts party 0 after that party has joined, and asks for one of its keys. -/
def attacker (C : Ctx) : Attacker C := fun _ =>
  .query (.call (.join session.job 0 [])) fun _ => .query (.corrupt 0) fun _ => .query (.key ([], [0, 1])) fun _ =>
  (busy C none).lift (S := Api C) fun q => ask (S := Requests C) (.call q)

theorem attacker_bounded (C) : (attacker C).Bounded 2 1 ∧ ¬ (attacker C).Bounded 1 1 ∧ ¬ (attacker C).Bounded 2 0 := by
  simp [Attacker.Bounded, attacker, busy, everyCall, Prog.lift, ask, Prog.bind, AtMost, Request.is, Call.isRequest, Call.isSign]
  exact ⟨⟨view, view, trivial⟩, view, view, .refused, trivial⟩

theorem adaptive_applies (strong) : let D := base dealt helper corrupt; let L := menu dealt helper corrupt
    advantage (D.running L) strong (attacker em) ≤ overGuesses fun c =>
      ((D.running L).corrupting c).bound (D.simulation L) strong (guessing (D.running L) c (attacker em)) 2 (1 / 2 ^ 11) :=
  adaptiveUnforgeable _ _ (standard dealt helper corrupt) (valid dealt helper corrupt) _ 2 1 (attacker_bounded _).1 strong _ (by decide +kernel)

/-- One query in superposition over two hashes, a measurement, and then the classical attacker. -/
def quantumAttacker (C : Ctx) : QuantumAttacker C := ⟨2, fun pk =>
  .qquery (fun w => ⟨if w = 0 then .H20 else .H23, []⟩) (fun _ w => w) (fun _ _ => ⟨rfl, rfl⟩) <|
  .measure (· = 0) fun _ => .ofProg (attacker C pk)⟩

theorem quantumAttacker_bounded (C) : (quantumAttacker C).Bounded 1 2 1 ∧ ¬ (quantumAttacker C).Bounded 0 2 1 := by
  refine ⟨fun _ => ⟨fun t => ?_, ?_, ?_⟩, fun h => by simpa [quantumAttacker, QProg.AtMost, List.finRange] using (h none).1 .H20⟩ <;>
  simp [quantumAttacker, attacker, busy, everyCall, ask, QProg.ofProg, QProg.AtMost, Request.is, Call.isRequest,
    Call.isSign]

theorem quantumAdaptive_applies (strong) : let D := base dealt helper corrupt; let L := menu dealt helper corrupt
    quantumAdvantage (D.running L) strong (quantumAttacker em) ≤ overGuesses fun c =>
      ((D.running L).corrupting c).quantumBound (D.simulation L) strong (quantumGuessing (D.running L) c (quantumAttacker em)) 2 (1 / 2 ^ 11) :=
  quantumAdaptiveUnforgeable _ _ (standard dealt helper corrupt) (valid dealt helper corrupt) _ 1 2 1 (quantumAttacker_bounded _).1 strong _ (by decide +kernel)

/-- A query to each of the four random oracles. -/
def everyHash {S : Sig} {m : Nat} {α : Type} (k : Prog (AndHash S m) α) : Prog (AndHash S m) α :=
  .query (.inr ⟨.H20, []⟩) fun _ => .query (.inr ⟨.H23, []⟩) fun _ => .query (.inr ⟨.H3, []⟩) fun _ => .query (.inr ⟨.H7, []⟩) fun _ => k

def oracleBusy (C : Ctx) : OracleAdversary C := fun start => everyHash (calling (busy C start))

theorem oracleBusy_bounded (C) {qh qr qs} (h : 1 ≤ qh) (r : 2 ≤ qr) (s : 1 ≤ qs) : (oracleBusy C).Bounded (fun _ => qh) qr qs := by
  refine fun _ => ⟨fun t _ => ?_, ?_, ?_⟩ <;> try cases t
  all_goals simp [oracleBusy, everyHash, calling, busy, everyCall, Prog.lift, ask, Prog.bind, AtMost, Call.isRequest, Call.isSign, *]
  omega

theorem oracleBusy_counted (C qr qs) : ¬ (oracleBusy C).Bounded (fun _ => 0) qr qs := fun h => by
  simpa [oracleBusy, everyHash, AtMost] using (h none).1 .H20 rfl

/-- All hypotheses of `FromOrdinary` and `FromOrdinaryResources`. -/
theorem fromOrdinary_hypotheses : let D := (base dealt helper corrupt).running (menu dealt helper corrupt)
    D.Standard ∧ D.C.TablesOK ∧ D.C.WtreeInjective ∧ (oracleBusy em).Bounded (fun _ => 1) 2 1 ∧ D.owed 1 + D.qp ≤ 2 ^ 32 + 1 :=
  ⟨standard dealt helper corrupt, regenTables_ok .em128f true, regenTables_wtree .em128f true, oracleBusy_bounded _ (by decide) (by decide) (by decide),
    by cases dealt <;> simp [Scenario.owed]⟩

/-- The conclusion of `FromOrdinary` for it, with `N = 2^32 + 1`. -/
theorem fromOrdinary_applies (strong det : Bool) :
    let D := (base dealt helper corrupt).running (menu dealt helper corrupt)
    let M := (base dealt helper corrupt).simulation (menu dealt helper corrupt)
    let q t := 1 + if t = Tag.H20 then 3 * 2 else 0
    let P := D.prfDistinguisher M strong (oracleBusy em)
    D.oracleAdvantage strong (oracleBusy em) ≤ advCtr D.counter 0 (D.oracleDistinguisher M strong (oracleBusy em)) + (1 + 0) *
      (BlackBox.bound D.C D.H (2 ^ 32 + 1) strong det (D.singleForger M (oracleBusy em)) q 0 + BlackBox.epsDigest D.C (q .H20 + D.owed 1 + 3)
        + (BlackBox.probMixed D.H (Static.withPrf D.prf P) - BlackBox.probMixed D.H (Static.withRandom P))
        + ((173 * (D.qp + 1) + 2 : Nat) : Rat) / 2 ^ 128) :=
  have h := fromOrdinary_hypotheses dealt helper corrupt
  fromOrdinary _ _ (standard dealt helper corrupt) (valid dealt helper corrupt) h.2.1 h.2.2.1 _ _ 2 1 h.2.2.2.1 strong det (2 ^ 32 + 1) 0 0
    h.2.2.2.2 Rat.le_refl Rat.le_refl

/-! ## The rules for single use -/

def vote {C : Ctx} (Q : (trio C).Quorum) (mu : C.Mu) (i : Party) : Group.Vote (trio C) := ⟨⟨session.sid C, Q, mu⟩, i, []⟩

/-- (a) two quorums and one digest; (b) one quorum and two digests; two quorums and two digests break the rules. -/
theorem coordinated {C : Ctx} (mu nu : C.Mu) :
    (∀ sid, Coordinated [vote #v[true, true, false] mu 1, vote #v[true, false, true] mu 2] sid) ∧
    (∀ sid, Coordinated [vote #v[false, true, true] mu 1, vote #v[false, true, true] nu 2] sid) ∧
    (mu ≠ nu → ¬ Coordinated [vote #v[true, true, false] mu 1, vote #v[true, false, true] nu 2] (session.sid C)) := by
  refine ⟨fun _ => .inl ?_, fun _ => .inr ⟨?_, .inl ?_⟩, fun ne h => ?_⟩
  iterate 3
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ ⟨rfl | rfl, -⟩ _ ⟨rfl | rfl, -⟩ <;> simp [vote]
  have a : vote #v[true, true, false] mu 1 ∈ [vote #v[true, true, false] mu 1, vote #v[true, false, true] nu 2].filter
      (·.req.sid = session.sid C) := by simp [vote]
  have b : vote #v[true, false, true] nu 2 ∈ [vote #v[true, true, false] mu 1, vote #v[true, false, true] nu 2].filter
      (·.req.sid = session.sid C) := by simp [vote]
  rcases h with h | ⟨-, h | h⟩
  · exact ne (h _ a _ b)
  · exact absurd (show (#v[true, true, false] : Vector Bool 3) = #v[true, false, true] from h _ a _ b) (by decide)
  · exact absurd (h _ a) (show ¬ 5 ≤ 4 by decide)

/-! ## An honest run -/

def plan (schedule : Job → PK em.P → Sanity.Schedule) : Sanity.Plan em := ⟨[true], schedule, session, #v[true, true, false], [1, 2], [true]⟩

theorem plan_valid (schedule) : Sanity.Plan.Valid (D := (base dealt none none).running (menu dealt none none)) (plan schedule) :=
  ⟨Nat.lt_succ_self 1, rfl, (by decide : 2 ≤ 2 ^ 32), rfl, rfl, by simp only [plan, session]; decide⟩

theorem signedOnce (D : Scenario) (p : Sanity.Plan D.C) (hD : D.Standard) (hT : D.C.TablesOK) (hc : D.corrupt = none) (hp : p.Valid)
    (h : ∀ job pk, job.Proper → Sanity.Completes (D.protocol job pk) (D.program job pk) p.ident (p.schedule job pk)) :
    (Sanity.play D (Sanity.honestRun D p)).Always fun r => ∀ pk σ, r.2.1 = some (pk, σ) → D.timesSigned r.2.2 p.msg = 1 := by
  have mono {α} {P Q : α → Prop} (x : Prog Sig.empty α) (i : ∀ a, P a → Q a) : x.Always P → x.Always Q := by
    induction x <;> simp_all [Prog.Always]
  exact mono _ (fun _ g pk σ e => (g pk σ e).2.2.1) (Sanity.honestRunSigns D p hD hT hc hp h)

/-- The hypotheses of `HonestRunSigns` hold together. -/
theorem honestRun_applies : ∃ schedule, let D := (base dealt none none).running (menu dealt none none)
    (Sanity.play D (Sanity.honestRun D (plan schedule))).Always fun r => ∀ pk σ, r.2.1 = some (pk, σ) → D.timesSigned r.2.2 [true] = 1 :=
  have ⟨schedule, h⟩ := deploymentsComplete _ _ (standard dealt none none) (valid dealt none none) [true]
  ⟨schedule, signedOnce ((base dealt none none).running (menu dealt none none)) (plan schedule) (standard dealt none none)
    (regenTables_ok .em128f true) rfl (plan_valid dealt schedule) h⟩

/-! ## The hypothesis of `FromOrdinaryNumbers` on the PRP -/
section
open BlackBox Levels
variable {C : Ctx} {N : Nat}

def isReveal : PredQ C N → Bool | .reveal _ => true | _ => false

/-- No guess comes before the first call of `reveal`. -/
def Late {α} : Prog (PredSig C N) α → Prop
  | .pure _ => True
  | .unif _ k => ∀ i, Late (k i)
  | .query (.ro _) k => ∀ r, Late (k r)
  | .query (.guess _) _ => False
  | .query (.reveal _) _ => True

theorem no_guesses (j root) (P : Prog (PredSig C N) Unit) (h : AtMost (S := PredSig C N) isReveal P 0) (l) :
    All (· = []) (Pred.guessesBefore C j root P l) := by
  induction P generalizing l with
  | pure => rfl
  | unif n k ih => exact fun i => ih i (h i) l
  | query q k ih =>
    cases q with
    | ro q => exact fun r => ih r (h r) l
    | guess a => exact ih () (h ()) _
    | reveal i => exact absurd h.1 (by decide)

theorem late_guesses (j root) (P : Prog (PredSig C N) Unit) (h : AtMost (S := PredSig C N) isReveal P 1) (hl : Late P) :
    All (· = []) (Pred.guessesBefore C j root P []) := by
  induction P with
  | pure => rfl
  | unif n k ih => exact fun i => ih i (h i) (hl i)
  | query q k ih =>
    cases q with
    | ro q => exact fun r => ih r (h r) (hl r)
    | guess a => exact hl.elim
    | reveal i =>
      simp only [Pred.guessesBefore]; split
      · rfl
      · exact no_guesses _ _ _ (h.2 _) _

theorem reveals [NeZero N] {α pub k pk pubs n} (X : Prog (Single.SignerSig C (Fin N)) α) (h : X.AtMost Single.SignerQ.isFin n) (s) :
    AtMost (S := PredSig C N) isReveal (X.simulate (pool C pub (fun _ => guessingRO C) (revealingFin C k pk pubs)) s) n := by
  have z {α : Type} (p : Prog C.O α) : AtMost (S := PredSig C N) isReveal (p.lift (S := C.O) (askRO C)) 0 :=
    atMost_lift_zero (S := C.O) (fun x => atMost_ask (S := PredSig C N) (.ro x)) p
  refine Thr.Count.sim1 (fun q s => ?_) h s
  cases q with
  | ro q =>
    refine AtMost.map ?_ _
    simp only [guessingRO]; split
    · exact fun _ _ => trivial
    · exact fun _ => trivial
  | pre => trivial
  | fin j mu =>
    refine AtMost.map ?_ _
    simp only [revealingFin, bind_eq, pure_eq]
    exact AtMost.bind (m := 0) (atMost_ask (S := PredSig C N) (.reveal j)) fun _ => Thr.Count.bind0 (z _) fun _ =>
      Thr.Count.bind0 (atMost_ask (S := PredSig C N) (.guess _)) fun _ => (z _).map _

/-- If the single signer signs once, before any query to `H₂³`, then no distinguisher has an advantage. -/
theorem no_advantage [NeZero N] {B q strong} (h : C.PreBounded B q 1 0) (hl : ∀ k pk pubs, Late (predictor C N strong B k pk pubs)) (H j J) :
    C.advPRP 0 (Pred.distinguisher C H (predictor C N strong B) j J) ≤ 0 := by
  have g (k pk pub) : All (· = []) (Pred.guessesFor C H (predictor C N strong B) k pk j pub) :=
    all_any _ fun _ => ((all_lift (late_guesses _ _ _ ((reveals _ (Single.play_fin h strong pk) _).map _) (hl ..)) _).simulate _ _).bind
      fun _ e => e
  have : All (· = false) (Pred.distinguisher C H (predictor C N strong B) j J) :=
    all_any _ fun _ => all_any _ fun _ => (all_lift (g ..) _).bind fun _ e => by simp [e]
  exact gap (prob_zero (all_any _ fun _ => all_lift this _)) (prob_nn _) Rat.le_refl Rat.le_refl

end

theorem silent {S : Sig} {α β} (Φ : Prog S β → Prop) (hΦ : ∀ n k, (∀ i, Φ (k i)) → Φ (.unif n k)) {p : Prog S α}
    (hp : p.AtMost (fun _ => true) 0) {f : α → Prog S β} (hf : ∀ a, Φ (f a)) : Φ (p.bind f) := by
  induction p with
  | pure => exact hf _
  | unif n k ih => exact hΦ _ _ fun i => ih i (hp i)
  | query => exact absurd hp.1 (by decide)

/-- It gets a signature from the owner, calls the four random oracles, and makes a request in each round, which the party refuses. -/
def signing (C : Ctx) : OracleAdversary C := fun _ => .query (.inl (.sign [] 0)) fun _ => everyHash <| calling <|
  .query (.round1 session 1 #v[true, true, false] [] 0) fun _ => .query (.round2 session 1 [] default 0) fun _ => .pure ([true], [[]])

theorem signing_bounded (C) : (signing C).Bounded (fun _ => 2 ^ 80) (2 ^ 64) 1 := by
  refine fun _ => ⟨fun t _ => ?_, ?_, ?_⟩ <;> try cases t
  all_goals simp [signing, everyHash, calling, Prog.lift, ask, Prog.bind, AtMost, Call.isRequest, Call.isSign]

section
variable (D : Scenario) (M : Simulation D.C) (hd : D.dealt = true)
include hd

theorem signing_once (hD : D.Standard) : ∃ q, D.C.PreBounded (D.singleForger M (signing D.C)) q 1 0 := by
  have b : Static.Bounded (D.oracleForger M (signing D.C)) { Oracle.budget D (fun _ => 2 ^ 80) (2 ^ 64) 1 with sign := 1, presign := 0 } :=
    fun pk sh => by
    obtain ⟨h1, h2, h3, -, h5⟩ := Oracle.forger_bounded M (signing_bounded D.C) pk sh
    refine ⟨h1, by simpa [Oracle.budget, Scenario.budget, hd] using h2, h3, ?_, h5⟩
    refine Thr.Count.bind0 (Count.generated0 D ..) fun _ => AtMost.map ?_ _
    simp [signing, everyHash, calling, Prog.lift, ask, Prog.bind, Prog.simulate, AtMost, Scenario.oracleSimulated, Scenario.simulatedParties,
      Scenario.ready, hd, BlackBox.isRandom, Static.Call.isPresign]
  exact ⟨_, (forAllSetups Static.resources D hD b).1⟩

theorem signing_late (strong) (N : Nat) [NeZero N] (k pk pubs) :
    Late (BlackBox.predictor D.C N strong (D.singleForger M (signing D.C)) k pk pubs) := by
  let Φ (X : Prog D.C.PreSig (Bits × Bits)) := Late (BlackBox.predictor D.C N strong (fun _ => X) k pk pubs)
  have e (B : D.C.PreForger) : Φ (B pk) → Late (BlackBox.predictor D.C N strong B k pk pubs) := by
    simp only [Φ, BlackBox.predictor, Single.play]; exact id
  refine e _ ?_
  simp only [Scenario.singleForger, Static.reduction, Scenario.oracleForger, bind_eq]
  refine silent Φ (fun _ _ h => h) (Thr.Count.deal0 (trio D.C) 0) fun share => ?_
  let Ψ (X : Prog D.Ideal (Bits × List Bits)) := Φ ((((X.simulate (Static.outer D.setup pk share) {}).simulate
    (Static.inner D.setup pk) {}).simulate (trio D.C).recordIssued []).bind fun (r, l) =>
      pure (r.1.1.1, (r.1.1.2.find? (D.C.isFresh true l r.1.1.1)).getD []))
  refine silent Ψ (fun _ _ h => h) (Count.generated0 D ..) fun o => ?_
  simp only [Ψ, Φ, signing, Prog.simulate, Scenario.oracleSimulated, Scenario.simulatedParties, hd, ite_true]
  exact fun _ => trivial

theorem signing_prp (hD : D.Standard) (strong) (N : Nat) [NeZero N] (j J) :
    D.C.advPRP 0 (BlackBox.Pred.distinguisher D.C D.H (BlackBox.predictor D.C N strong (D.singleForger M (signing D.C))) j J) ≤ 0 :=
  have ⟨_, h⟩ := signing_once D M hd hD
  no_advantage h (signing_late D M hd strong N) ..

end

/-- One session fewer, which leaves room for the owner's signature. -/
abbrev owned : Scenario := { base true helper corrupt with qp := 2 ^ 32 - 1 }

/-- All hypotheses of `FromOrdinaryNumbers` hold together, with `N = 2^32` and `ε = 0`. -/
theorem fromOrdinaryNumbers_hypotheses (strong) (N : Nat) [NeZero N] (hN : N = 2 ^ 32) :
    ∃ L, (owned helper corrupt).Standard ∧ (owned helper corrupt).ValidMenu L ∧
    let D := (owned helper corrupt).running L
    let B := D.singleForger ((owned helper corrupt).simulation L) (signing D.C)
    D.C.TablesOK ∧ D.C.WtreeInjective ∧ (signing D.C).Bounded (fun _ => 2 ^ 80) (2 ^ 64) 1 ∧ D.owed 1 + D.qp ≤ N ∧ N ≤ 2 ^ 32 ∧
    ∀ j J, D.C.advPRP 0 (BlackBox.Pred.distinguisher D.C D.H (BlackBox.predictor D.C N strong B) j J) ≤ 0 :=
  have ⟨_, v⟩ := choice_ok (owned helper corrupt) (base_ctx true helper corrupt) rfl (base_shake true helper corrupt)
  ⟨_, standard true helper corrupt, v, regenTables_ok .em128f true, regenTables_wtree .em128f true, signing_bounded _,
    by simp [Scenario.owed, hN], Nat.le_of_eq hN, signing_prp ((owned helper corrupt).running _) _ rfl (standard true helper corrupt) strong N⟩

theorem fromOrdinaryNumbers_applies (strong det) (N : Nat) [NeZero N] (hN : N = 2 ^ 32) : ∃ L,
    let D := (owned helper corrupt).running L
    let M := (owned helper corrupt).simulation L
    let P := D.prfDistinguisher M strong (signing D.C)
    D.oracleAdvantage strong (signing D.C) ≤ advCtr D.counter 0 (D.oracleDistinguisher M strong (signing D.C)) + (1 + 0) *
      (BlackBox.probMixed D.H (Checks.cmaGame D.C strong det (BlackBox.asCma D.C (BlackBox.forger D.C N strong (D.singleForger M (signing D.C)))))
        + 112 * N * 0 + (BlackBox.probMixed D.H (Static.withPrf D.prf P) - BlackBox.probMixed D.H (Static.withRandom P)) + 1 / 2 ^ 63) :=
  have ⟨L, hD, v, hT, hW, hA, h1, h2, h3⟩ := fromOrdinaryNumbers_hypotheses helper corrupt strong N hN
  ⟨L, fromOrdinaryNumbers _ L hD v hT hW _ 1 hA strong det N 0 0 h1 h2 Rat.le_refl h3⟩

end Faest.Witnesses.EndToEnd
