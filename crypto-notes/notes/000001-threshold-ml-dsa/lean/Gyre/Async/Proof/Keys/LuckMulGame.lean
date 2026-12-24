import Gyre.Async.Proof.Fallback.LuckMulActs
import Gyre.Async.Proof.Keys.LuckGame
import Gyre.Async.Proof.Keys.LuckMulChain
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Luck Gyre.Async.Luck
open Gyre.Async.Game (Lies field degree thetaIn zetaIn roundsIn sidOf inField Low sixQ share_theta_in share_first_in share_zeta_in div_le_six)
open Common (mean ind mean_le)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

def EnvU.at (E : EnvU L) (υ : Ub L) : EnvU L := { E with υ := υ }
def topAct (p : Base.Setup L) (c : Ctx Fq (V L) ℕ) (x : Proc ℕ (V L)) : Local ℕ (V L) → Option (MulCall (V L))
  | .arith (.mulSend s st salts) => if (c.actMulSend .none x s st salts).isSome then (c.live x s).bind fun y =>
      (c.gate .none x s st 2).map fun pub => topM p s pub.deals st y.1 (c.proofOn .none s pub st y.1 (c.myPt x s) salts)
    else none
  | .arith (.proofEcho s st run j) => (c.mulOn .none x s st run).bind fun pub =>
      (x.firstProof s st run j).map (topM p s pub.deals st j)
  | _ => none
def listM (p : Base.Setup L) (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) : Act ℕ (V L) → List (MulCall (V L))
  | .loc pid b => ((σ.running pid).bind fun x => topAct p c x b).elim [] uptoM
  | _ => []
variable (E : EnvU L) (H : Bytes → Common.Out) (τ : Tb L) (e : ℕ)
def readsM (υ : Ub L) : Call₂ (V L) → State ℕ (V L) → List (MulCall (V L))
  | .old (.act a), σ => (E.p.resolve τ E.ς σ a).elim [] (listM E.p.toSetup (cx (E.at υ) H τ) σ)
  | .mul y, _ => if isM y then uptoM y else []
  | _, _ => []
def evM (υ : Ub L) (σ : State ℕ (V L)) : Prop := ∃ s st j i ds pf xs, σ.Had (.took s st j i ds pf xs) ∧ i ∈ s.members ∧
  Ranges E.p s ∧ Lies (·.s) υ ∧ (28 * s.m * q ^ (16 - degree s.committee) ≤ e ∧ Low e s) ∧ ¬ E.p.pair s j j ∧ (cx (E.at υ) H τ).LuckyVec s st j i ds pf xs
def readerM : Reader (MulCall (V L)) (V L) (Call₂ (V L)) Call₂.Reply (State ℕ (V L)) :=
  ⟨fun υ => reshare (E.at υ) H τ, readsM E H τ, isM, preM, fun υ => badM E.p (noMul E.p (bare E H τ) τ) υ e,
    fun U => Mul.Met fun s ds st j pf => ∀ y ∈ uptoM (topM E.p.toSetup s ds st j pf), U y, evM E H τ e⟩

variable {E H τ e} {υ υ' : Ub L}
theorem cx_at : cx (E.at υ) H τ = proved₃ E.p τ υ (bare E H τ) := (rfl)
theorem set_set {d c c' : Ctx Fq (V L) ℕ} {W l W' l'} (h : c = Vec.setMul d W l) (h' : c' = Vec.setMul d W' l') :
    c' = Vec.setMul c c'.weight (c'.mulMasked, c'.mulForms) := by
  subst h h'
  rfl
theorem cx_set : cx (E.at υ') H τ = Vec.setMul (cx (E.at υ) H τ) (cx (E.at υ') H τ).weight
    ((cx (E.at υ') H τ).mulMasked, (cx (E.at υ') H τ).mulForms) := by
  rw [cx_at, cx_at]
  exact set_set (proved_set ..) (proved_set ..)
section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P} {x : Proc P A}
theorem mulSend_isSome {W l s st salts} :
    ((Vec.setMul c W l).actMulSend .none x s st salts).isSome = (c.actMulSend .none x s st salts).isSome := by
  unfold Ctx.actMulSend
  rw [Mul.live_set, Mul.gate_set]
  simp only [Opening.flag_off, Bool.false_eq_true, if_false]
  cases c.live x s with
  | none => rfl
  | some y =>
    cases c.gate .none x s st 2 with
    | none => rfl
    | some pub =>
      simp only [Option.bind_some]
      split <;> rfl
theorem mulSend_facts {s st salts r y pub} (h : c.actMulSend .none x s st salts = some r) (hy : c.live x s = some y)
    (hp : c.gate .none x s st 2 = some pub) : .used s st 2 pub ∈ r.facts ∧
      .proved s st 2 y.1 (c.proofOn .none s pub st y.1 (c.myPt x s) salts) ∈ r.facts ∧
      ∀ s' st' run pub', (∀ k, st' ≠ .pre k) → .used s' st' run pub' ∉ r.facts := by
  have hm : c.modeOn .none s pub st = .mul := ((Opening.gate_spec hp).2.2.2.1.resolve_left (by decide)).2
  obtain ⟨k, rfl⟩ := Hiding.pre_of_mul _ hm
  simp only [Ctx.actMulSend, Opening.flag_off, Bool.false_eq_true, if_false, hy, hp, Option.bind_some,
    Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun s' i run pub' hi hm => ?_⟩
  simp only [List.mem_cons, Fact.used.injEq, reduceCtorEq, hi k, false_and, and_false, false_or] at hm
  split at hm
  · split at hm <;> simp at hm
  · rcases List.mem_append.1 hm with hm | hm <;> rcases Opening.mem_toAll hm with e | ⟨_, e⟩ <;> cases e
theorem auth_set {W l} : (Vec.setMul c W l).auth = c.auth := (rfl)
end General
theorem topAct_send {p : Base.Setup L} {c : Ctx Fq (V L) ℕ} {W l x s st salts} :
    topAct p (Vec.setMul c W l) x (.arith (.mulSend s st salts)) = if (c.actMulSend .none x s st salts).isSome then
      (c.live x s).bind fun y => (c.gate .none x s st 2).map fun pub =>
        topM p s pub.deals st y.1 ((Vec.setMul c W l).proofOn .none s pub st y.1 (c.myPt x s) salts) else none := by
  simp only [topAct, mulSend_isSome, Mul.live_set, Mul.gate_set, Mul.myPt_set]
theorem topAct_other {p : Base.Setup L} {c : Ctx Fq (V L) ℕ} {W l x b} (h : ∀ s st salts, b ≠ .arith (.mulSend s st salts)) :
    topAct p (Vec.setMul c W l) x b = topAct p c x b := by
  unfold topAct
  split
  · exact absurd rfl (h _ _ _)
  · rw [Mul.mulOn_set]
  · rfl
attribute [local irreducible] cx

theorem topAct_call {p : Base.Setup L} {c x b y} (h : topAct p c x b = some y) : isM y := by
  unfold topAct at h
  split at h
  · split_ifs at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact isM_topM ..
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact isM_topM ..
  · cases h
theorem readsM_form (υ x σ) : readsM E H τ υ x σ = [] ∨ ∃ y, isM y ∧ readsM E H τ υ x σ = uptoM y := by
  rcases x with (_ | _ | _ | a) | y | _
  case mul =>
    by_cases h : isM y
    · exact .inr ⟨y, h, if_pos h⟩
    · exact .inl (if_neg h)
  case old.act =>
    simp only [readsM]
    rcases E.p.resolve τ E.ς σ a with _ | a
    · exact .inl rfl
    cases a with
    | loc pid b =>
      simp only [Option.elim, listM]
      cases e : (σ.running pid).bind fun x => topAct E.p.toSetup (cx (E.at υ) H τ) x b with
      | none => exact .inl rfl
      | some y =>
        obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
        exact .inr ⟨y, topAct_call e, rfl⟩
    | _ => exact .inl rfl
  all_goals exact .inl rfl
theorem step_at {U : MulCall (V L) → Prop} {σ a}
    (hM : Mul.Met (fun s ds st j pf => ∀ y ∈ uptoM (topM E.p.toSetup s ds st j pf), U y) σ)
    (ho : ∀ y, ¬ isM y → υ' y = υ y) (hU : ∀ y, U y → υ' y = υ y)
    (hr : ∀ y ∈ listM E.p.toSetup (cx (E.at υ) H τ) σ a, υ' y = υ y) :
    (cx (E.at υ') H τ).step .none a σ = (cx (E.at υ) H τ).step .none a σ := by
  by_cases ha : ∃ pid b, a = .loc pid b
  swap
  · rw [cx_set (υ := υ)]
    exact Mul.step_set σ a fun pid b e => ha ⟨pid, b, e⟩
  obtain ⟨pid, b, rfl⟩ := ha
  simp only [Ctx.step]
  cases hx : σ.running pid with
  | none => exact Eq.refl none
  | some x =>
    have hx' := hM x (List.mem_of_getElem? (Basic.running_some.1 hx).1)
    have ea : (cx (E.at υ') H τ).auth σ = (cx (E.at υ) H τ).auth σ := by rw [cx_set (υ := υ), auth_set]
    simp only [Option.bind_some, ea]
    refine congrArg (Option.map (σ.add pid x)) ?_
    by_cases hb : ∃ s st salts, b = .arith (.mulSend s st salts) ∧ ((cx (E.at υ) H τ).actMulSend .none x s st salts).isSome = false
    · obtain ⟨s, st, salts, rfl, h⟩ := hb
      have h' := mulSend_isSome (W := (cx (E.at υ') H τ).weight) (l := ((cx (E.at υ') H τ).mulMasked, (cx (E.at υ') H τ).mulForms))
        (c := cx (E.at υ) H τ) (x := x) (s := s) (st := st) (salts := salts)
      rw [← cx_set, h] at h'
      exact (Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 h')).trans
        (Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 h)).symm
    rw [cx_set (υ := υ)]
    refine Mul.act_set (fun s st salts y pub e hy hp => ?_) fun s st run j pub pf h1 hp hf => ?_
    · subst e
      have h : ((cx (E.at υ) H τ).actMulSend .none x s st salts).isSome = true := by
        by_contra h
        exact hb ⟨s, st, salts, rfl, by simpa using h⟩
      simp only [listM, hx, Option.bind_some, topAct, h, if_true, hy, hp, Option.map_some, Option.elim] at hr
      rw [← cx_set]
      generalize (cx (E.at υ) H τ).myPt x s = pt at hr ⊢
      rw [cx_at] at hr
      rw [cx_at, cx_at]
      exact own_congr _ ho hr
    · dsimp only
      generalize (cx (E.at υ) H τ).shapes .none s pub.deals = ys
      rw [cx_at, cx_at]
      exact forms_congrM _ ho fun y hy => hU y (Mul.held_met hx' h1 hp hf y hy)
theorem listM_order {σ a j} (ho : ∀ y, ¬ isM y → υ' y = υ y)
    (hr : ∀ y ∈ (listM E.p.toSetup (cx (E.at υ) H τ) σ a).take j, υ' y = υ y) :
    (listM E.p.toSetup (cx (E.at υ') H τ) σ a).take (j + 1) = (listM E.p.toSetup (cx (E.at υ) H τ) σ a).take (j + 1) := by
  cases a with
  | loc pid b =>
    simp only [listM] at hr ⊢
    cases hx : σ.running pid with
    | none => exact Eq.refl (List.take (j + 1) [])
    | some x =>
      simp only [hx, Option.bind_some] at hr ⊢
      rw [cx_set (υ := υ)]
      by_cases hb : ∃ s st salts, b = .arith (.mulSend s st salts)
      swap
      · rw [topAct_other fun s st salts e => hb ⟨s, st, salts, e⟩]
      obtain ⟨s, st, salts, rfl⟩ := hb
      rw [topAct_send, ← cx_set]
      simp only [topAct] at hr ⊢
      split_ifs at hr ⊢
      swap
      · exact Eq.refl (List.take (j + 1) [])
      cases hy : (cx (E.at υ) H τ).live x s with
      | none => exact Eq.refl (List.take (j + 1) [])
      | some y =>
        cases hp : (cx (E.at υ) H τ).gate .none x s st 2 with
        | none => exact Eq.refl (List.take (j + 1) [])
        | some pub =>
          simp only [hy, hp, Option.bind_some, Option.map_some, Option.elim] at hr ⊢
          generalize (cx (E.at υ) H τ).myPt x s = pt at hr ⊢
          rw [cx_at] at hr
          rw [cx_at, cx_at]
          exact own_order _ ho j hr
  | _ => exact Eq.refl (List.take (j + 1) [])

theorem goodM : (readerM E H τ e).Good₂ 31 ((6 * e : ℕ) / sixQ) where
  loc U υ υ' x σ hM ho hU hr := by
    refine replyK_congr (fun _ _ => rfl) x σ (fun _ _ => rfl) (fun y e => ?_) fun a a' e e' => ?_
    · subst e
      by_cases hy : isM y
      · exact hr y (by simp [readerM, readsM, hy, uptoM])
      · exact ho y hy
    · subst e
      have e' : E.p.resolve τ E.ς σ a = some a' := e'
      simp only [readerM, readsM, e', Option.elim] at hr
      exact step_at hM ho hU hr
  ord _ υ υ' x σ j _ ho hr := by
    rcases x with (y | _ | _ | a) | _ | _
    case old.act =>
      simp only [readerM, readsM] at hr ⊢
      cases e : E.p.resolve τ E.ς σ a with
      | none => exact Eq.refl (List.take (j + 1) [])
      | some a' =>
        rw [e] at hr
        exact listM_order ho hr
    all_goals rfl
  len _ υ x σ _ := by
    rcases readsM_form (E := E) (H := H) (τ := τ) υ x σ with e | ⟨y, hy, e⟩ <;> simp only [readerM, e]
    · simp
    · exact preM_length hy
  isCall υ x σ := by
    rcases readsM_form (E := E) (H := H) (τ := τ) υ x σ with e | ⟨y, hy, e⟩ <;> simp only [readerM, e]
    · simp
    · exact uptoM_calls hy
  before _ υ x σ j z _ := by
    rcases readsM_form (E := E) (H := H) (τ := τ) υ x σ with e | ⟨y, hy, e⟩ <;> simp only [readerM, e]
    · simp
    · exact uptoM_before
  badLoc _ _ y _ hp := badM_loc y hp
  share _ y := noMul_share (u := E.u) (H := H) rfl rfl E.dims y
  mono _ _ _ h hU := Mul.Met.mono h fun _ _ _ _ _ k y hy => hU y (k y hy)
  keep U υ x σ h hr := by
    rcases reply_state (τ := τ) (H := H) (p := E.p) (υ := υ) (ς := E.ς)
      (step := (cx (E.at υ) H τ).step .none) x σ with e | ⟨a, a', rfl, e1, e2, -⟩
    · exact (congrArg (Mul.Met _) e).mpr h
    · simp only [readerM, readsM, e1, Option.elim] at hr
      refine Mul.Met.step h e2 fun pid x s st run j pub pf ea hx _ hp hf => ?_
      subst ea
      simpa only [listM, hx, Option.bind_some, topAct, hp, hf, Option.map_some, Option.elim] using hr
  last U υ σ h hb := fun ⟨s, st, j, i, ds, pf, xs, ⟨x, hx, h1⟩, hi, hR, hυ, hm, hj, hl⟩ => by
    rw [cx_at] at hl
    obtain ⟨h58, z, hz, hbad⟩ := last_M (u := E.u) (H := H) rfl hi hR hυ hm hj hl
    refine hb z (h x hx _ h1 z ?_) hbad
    rwa [topM, if_pos (show pf.masked.length ≤ 58 from h58), veiled_of_corrupt hj]

def startIn : Fact ℕ (V L) → Option (Sid ℕ (V L) × Step × List (Stmts ℕ (V L)))
  | .used s st _ pub => some (s, st, pub.deals)
  | _ => none
def proofIn : Fact ℕ (V L) → Option (ℕ × Proof ℕ (V L))
  | .proved _ _ _ j pf | .got _ j (.proof _ pf) | .got _ j (.check _ pf) => some (j, pf)
  | _ => none
def namedM (p : Base.Setup L) (σ : State ℕ (V L)) : List (MulCall (V L)) := σ.procs.flatMap fun x =>
  (x.mem.filterMap startIn).flatMap fun u => (x.mem.filterMap proofIn).map fun z => topM p u.1 u.2.2 u.2.1 z.1 z.2
theorem mem_namedM {p : Base.Setup L} {σ : State ℕ (V L)} {x} (hx : x ∈ σ.procs) {s st run pub y j pf} (h1 : .used s st run pub ∈ x.mem)
    (h2 : y ∈ x.mem) (e : proofIn y = some (j, pf)) : topM p s pub.deals st j pf ∈ namedM p σ :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨(s, st, pub.deals), List.mem_filterMap.2 ⟨_, h1, rfl⟩,
    List.mem_map.2 ⟨(j, pf), List.mem_filterMap.2 ⟨y, h2, e⟩, rfl⟩⟩⟩
def candM (p : Base.Setup L) (x : Call₂ (V L)) (σ σ' : State ℕ (V L)) : List (MulCall (V L)) :=
  (match x with | .mul y => uptoM y | _ => []) ++ (namedM p σ ++ namedM p σ').flatMap uptoM
theorem readsM_cand (x) {σ} (hσ : E.p.Capped σ) :
    readsM E H τ υ x σ ⊆ candM E.p.toSetup x σ (reshare (E.at υ) H τ x σ).2 := by
  rcases x with (_ | _ | _ | a) | y | _
  case mul =>
    simp only [readsM, candM]
    split_ifs
    · exact List.subset_append_left ..
    · simp
  case old.act =>
    simp only [readsM, candM, List.nil_append]
    rcases e1 : E.p.resolve τ E.ς σ a with _ | a'
    · simp
    cases a' with
    | loc pid b =>
      simp only [Option.elim, listM]
      cases e : (σ.running pid).bind fun x => topAct E.p.toSetup (cx (E.at υ) H τ) x b with
      | none => simp
      | some y =>
        obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
        have hx0 := (Basic.running_some.1 hx).1
        refine fun z hz => List.mem_flatMap.2 ⟨y, List.mem_append.2 ?_, hz⟩
        unfold topAct at e
        split at e
        · next s st salts _ =>
          split_ifs at e with hs
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
          obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
          obtain ⟨pub, hp, rfl⟩ := Option.map_eq_some_iff.1 e
          obtain ⟨k1, k2, k3⟩ := mulSend_facts hr hu hp
          have es : (cx (E.at υ) H τ).step .none (.loc pid (.arith (.mulSend s st salts))) σ = some (σ.add pid x r) := by
            simp only [Ctx.step, hx, Option.bind_some, Ctx.act, Ctx.actCalc, hr, Option.map_some]
          have hm : ({ x with mem := r.facts ++ x.mem } : Proc ℕ (V L)) ∈ (σ.add pid x r).procs :=
            List.mem_set (List.getElem?_eq_some_iff.1 hx0).1 _
          refine .inr ((congrArg (fun σ => _ ∈ namedM E.p.toSetup σ) (reply_step hσ e1 es ?_)).mpr
            (mem_namedM hm (List.mem_append_left _ k1) (List.mem_append_left _ k2) rfl))
          rintro s' i run pub' hi ⟨x', hx', h⟩
          rcases List.mem_or_eq_of_mem_set hx' with hx' | rfl
          · exact ⟨x', hx', h⟩
          · exact ⟨x, List.mem_of_getElem? hx0, (List.mem_append.1 h).resolve_left (k3 _ _ _ _ hi)⟩
        · next s st run j _ =>
          obtain ⟨pub, hp, e⟩ := Option.bind_eq_some_iff.1 e
          obtain ⟨pf, hf, rfl⟩ := Option.map_eq_some_iff.1 e
          refine .inl (mem_namedM (List.mem_of_getElem? hx0) (Opening.startedOn_mem (Basic.filter_some hp))
            (Opening.firstProof_mem hf) ?_)
          unfold Opening.proofPay
          split_ifs <;> rfl
        · cases e
    | _ => simp [listM]
  all_goals simp [readsM]

theorem classM_le {a : Foe L} (hp : Plain a) {N : ℕ} (hN : a.Calls (fun _ => true) N) (S : Finset (MulCall (V L)))
    (hS : ∀ υ, ∀ y ∈ seen (candM E.p.toSetup) (reshare (E.at (inField (·.s) υ)) H τ) a State.init N, y ∈ S) (n : ℕ) :
    mean (unif (S → V L)) (fun f => (readerM E H τ e).val (inField (·.s) (table S f)) a State.init n) ≤
      N * ((31 : ℕ) * ((6 * e : ℕ) / sixQ)) := by
  let D := via (readerM E H τ e) fun y => drop (degree y.s.committee)
  have hh : ∀ υ, D.h υ = reshare (E.at (inField (·.s) υ)) H τ := fun _ => rfl
  have hr : ∀ υ, D.reads υ = readsM E H τ (inField (·.s) υ) := fun _ => rfl
  rw [mean_anew S S.toList (fun _ => Finset.mem_toList.1) fun υ => (readerM E H τ e).val (inField (·.s) υ) a State.init n]
  refine mean_le _ fun f _ => Reader.core_le₂ (D := D) (via_good₂ goodM fun _ y a => badM_drop y a) a hp _ N n hN
    (fun _ hx => (List.not_mem_nil hx).elim) _ fun υ _ =>
    along (cd := candM E.p.toSetup) (ok := E.p.Capped) (fun x σ hσ => ?_) a _ N hN capped_init fun y hy => ?_
  · rw [hh, hr]
    exact ⟨readsM_cand x hσ, cap_reply (p := (E.at (inField (·.s) υ)).p) x hσ⟩
  · rw [hh] at hy
    exact Finset.mem_toList.2 (hS υ y hy)
end Gyre.Async.Coupling.Luck
