import Gyre.Async.Proof.Keys.LuckDef
import Gyre.Async.Proof.Signing.LuckActsRead
import Gyre.Async.Proof.Signing.LuckGame
open Gyre.Async.Base.Luck Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Base.Luck
open Gyre.Async.Game (Lies field degree thetaIn zetaIn roundsIn sidOf inField Low sixQ share_theta_in share_first_in share_zeta_in div_le_six)
open Common (mean ind mean_le)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

variable (C : Cls L) (E : EnvU L) (H : Bytes → Common.Out)
def creads (τ : Tb L) : Call₂ (V L) → State ℕ (V L) → List (Place (V L))
  | .old (.act a), σ => (E.p.resolve τ E.ς σ a).elim [] (C.list (cx E H τ) σ)
  | .old (.hash y), _ => if C.call y then upto C.pre y else []
  | _, _ => []
abbrev reshare (τ : Tb L) := E.p.reply H τ E.υ E.ς ((cx E H τ).step .none)
def creader : Reader (Place (V L)) (V L) (Call₂ (V L)) Call₂.Reply (State ℕ (V L)) :=
  ⟨reshare E H, creads C E H, C.call, C.pre, C.bad, C.Rd, fun τ σ => Ins E H τ σ ∧ C.ev (cx E H τ) σ⟩
structure CFit (w : ℕ) (ε : ℝ≥0∞) : Prop where
  order : Ordered C.call C.pre w
  chain : ∀ y, C.call y → Luck.IsChain y
  topCall : ∀ c r, ∀ y ∈ C.top c r, C.call y
  none : ∀ c, C.top c ⟨none, none, none⟩ = none
  agree : ∀ τ τ' σ a, OffBy C.call τ τ' → (∀ y ∈ C.list (cx E H τ) σ a, τ' y = τ y) →
    (readsOf (cx E H τ) σ a).Agree (cx E H τ) (cx E H τ')
  ord : ∀ τ τ' σ a j, OffBy C.call τ τ' → (∀ y ∈ (C.list (cx E H τ) σ a).take j, τ' y = τ y) →
    (C.list (cx E H τ') σ a).take (j + 1) = (C.list (cx E H τ) σ a).take (j + 1)
  badLoc : ∀ τ τ' y, OffBy C.call τ τ' → (∀ z ∈ C.pre y, τ' z = τ z) → C.bad τ' y = C.bad τ y
  share : ∀ τ y, (uY (V L)).toOuterMeasure (C.bad τ y) ≤ ε
  mono : ∀ (U U' : Place (V L) → Prop) σ, C.Rd U σ → (∀ y, U y → U' y) → C.Rd U' σ
  init : C.Rd (fun _ => False) State.init
  keep : ∀ U c σ a σ', C.Rd U σ → c.step .none a σ = some σ' → (∀ y ∈ C.list c σ a, U y) → C.Rd U σ'
  last : ∀ U τ σ, C.Rd U σ → (∀ y, U y → τ y ∉ C.bad τ y) → Ins E H τ σ → ¬ C.ev (cx E H τ) σ
  named : ∀ c σ a, ∀ y ∈ C.top c (readsOf c σ a), y ∈ C.named σ ∨ y ∈ C.named ((c.step .none a σ).getD σ)

variable {C E H} {τ τ' : Tb L} {w : ℕ} {ε : ℝ≥0∞}
attribute [local irreducible] cx
theorem cx_dig (h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y) :
    cx E H τ' = pr E τ' { inner E H τ with
      digestW := (inner E H τ').digestW, colW := (inner E H τ').colW, coefW := (inner E H τ').coefW } := by
  rw [cx_eq, ← inner_dig (fun y => by cases y <;> first | exact .inr (h _ id) | exact .inl (by simp)) fun _ _ _ _ => h _ id]
theorem reproof_cx (h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y) : Reproof (cx E H τ) (cx E H τ') := by
  rw [cx_dig h, cx_eq]
  exact reproof_proved _ _ _ _
theorem resolveK_congr (h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y) (p : Game.Setup L) (ς σ a) :
    p.resolve τ' ς σ a = p.resolve τ ς σ a := by
  have e : ∀ o a, p.resolve₂ τ' ς o σ a = p.resolve₂ τ ς o σ a := fun o a => by
    unfold Setup.resolve₂
    simp only [keys_congr h, resolve_congr h]
  unfold Setup.resolve
  simp only [e]
theorem replyK_congr (h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y) {p : Game.Setup L} {υ υ' ς step step'} (x σ)
    (h1 : ∀ y, x = .old (.hash y) → τ' y = τ y) (h2 : ∀ y, x = .mul y → υ' y = υ y)
    (h3 : ∀ a a', x = .old (.act a) → p.resolve τ ς σ a = some a' → step' a' σ = step a' σ) :
    p.reply H τ' υ' ς step' x σ = p.reply H τ υ ς step x σ := by
  rcases x with (y | ⟨s, b, i, l, j, x⟩ | _ | a) | y | _
  · cases y <;> simp only [Setup.reply, h1 _ rfl]
  · have e : p.Right τ' s b i l j x = p.Right τ s b i l j x := by
      unfold Setup.Right
      rw [keys_congr h, h (.offset ..) id]
    simp only [Setup.reply, e]
  · rfl
  · have e : p.move τ' ς step' a σ = p.move τ ς step a σ := by
      unfold Setup.move
      rw [resolveK_congr h]
      cases e : p.resolve τ ς σ a with
      | none => rfl
      | some a' => rw [Option.bind_some, Option.bind_some, h3 a a' rfl e]
    have e2 : p.bared τ' = p.bared τ := by
      funext σ
      simp only [Setup.bared, h (.offset ..) id]
    simp only [Setup.reply, e, e2]
  · simp only [Setup.reply, h2 y rfl]
  · rfl
theorem reply_state {p : Game.Setup L} {υ ς step} (x σ) : (p.reply H τ υ ς step x σ).2 = σ ∨ ∃ a a', x = .old (.act a) ∧
    p.resolve τ ς σ a = some a' ∧ step a' σ = some (p.reply H τ υ ς step x σ).2 ∧ p.Capped (p.reply H τ υ ς step x σ).2 := by
  rcases x with (y | _ | _ | a) | _ | _
  · cases y <;> exact .inl rfl
  case old.act =>
    simp only [Setup.reply]
    cases e : p.move τ ς step a σ with
    | none => exact .inl rfl
    | some σ' =>
      obtain ⟨a', e1, e2⟩ := Option.bind_eq_some_iff.1 (Option.eq_some_of_filter_eq_some e)
      exact .inr ⟨a, a', rfl, e1, e2, of_decide_eq_true (Option.filter_eq_some_iff.1 e).2⟩
  all_goals exact .inl rfl
theorem mem_used {σ : State ℕ (V L)} {y} : y ∈ Game.used σ ↔ ∃ run, σ.Had (.used y.1 y.2.1 run y.2.2) := by
  simp only [Game.used, List.mem_flatMap, List.mem_filterMap]
  refine ⟨fun ⟨x, hx, z, hz, e⟩ => ?_, fun ⟨run, x, hx, hz⟩ => ⟨x, hx, _, hz, rfl⟩⟩
  split at e
  · cases e
    exact ⟨_, x, hx, hz⟩
  · cases e
theorem dedup_le {α : Type} [DecidableEq α] {l l' : List α} (h : l ⊆ l') : l.dedup.length ≤ l'.dedup.length :=
  (List.subperm_of_subset (List.nodup_dedup _) fun _ hu => List.mem_dedup.2 (h (List.mem_dedup.1 hu))).length_le
theorem capped_of {p : Game.Setup L} {σ σ' : State ℕ (V L)} (hσ : p.Capped σ)
    (hn : ∀ s st run pub, (∀ k, st ≠ .pre k) → σ'.Had (.used s st run pub) → σ.Had (.used s st run pub)) : p.Capped σ' := by
  have key : ∀ y ∈ Game.used σ', (∀ k, y.2.1 ≠ .pre k) → y ∈ Game.used σ := fun y hy hk =>
    (mem_used.1 hy).elim fun run h => mem_used.2 ⟨run, hn _ _ _ _ hk h⟩
  refine ⟨(dedup_le fun z hz => ?_).trans hσ.1, (dedup_le fun z hz => ?_).trans hσ.2.1, (dedup_le fun z hz => ?_).trans hσ.2.2⟩
  · obtain ⟨⟨s, st, pub⟩, hy, e⟩ := List.mem_filterMap.1 hz
    exact List.mem_filterMap.2 ⟨_, key _ hy (by rintro k rfl; cases e), e⟩
  · obtain ⟨⟨s, st, pub⟩, hy, e⟩ := List.mem_filterMap.1 hz
    exact List.mem_filterMap.2 ⟨_, key _ hy (by rintro k rfl; cases e), e⟩
  · obtain ⟨⟨s, st, pub⟩, hy, e⟩ := List.mem_flatMap.1 hz
    exact List.mem_flatMap.2 ⟨_, key _ hy (by rintro k rfl; cases e), e⟩
theorem reply_step {p : Game.Setup L} {υ ς step a a' σ σ'} (hσ : p.Capped σ) (e : p.resolve τ ς σ a = some a')
    (es : step a' σ = some σ')
    (hn : ∀ s st run pub, (∀ k, st ≠ .pre k) → σ'.Had (.used s st run pub) → σ.Had (.used s st run pub)) :
    (p.reply H τ υ ς step (.old (.act a)) σ).2 = σ' := by
  simp only [Setup.reply, Setup.move, e, Option.bind_some, es, Option.filter_some]
  exact congrArg (fun o : Option _ => o.getD σ) (if_pos (decide_eq_true (capped_of hσ hn)))
theorem cap_reply {p : Game.Setup L} {υ ς step} (x) {σ} (hσ : p.Capped σ) : p.Capped (p.reply H τ υ ς step x σ).2 :=
  (reply_state x σ).elim (fun e => e.symm ▸ hσ) fun ⟨_, _, _, _, _, h⟩ => h
theorem capped_init {p : Game.Setup L} : p.Capped State.init := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem reads_form (hC : CFit C E H w ε) (τ x σ) : creads C E H τ x σ = [] ∨ ∃ y, C.call y ∧ creads C E H τ x σ = upto C.pre y := by
  rcases x with (y | _ | _ | a) | _ | _
  · by_cases h : C.call y
    · exact .inr ⟨y, h, if_pos h⟩
    · exact .inl (if_neg h)
  case old.act =>
    simp only [creads]
    cases E.p.resolve τ E.ς σ a with
    | none => exact .inl rfl
    | some a =>
      simp only [Option.elim, Cls.list]
      cases e : C.top (cx E H τ) (readsOf (cx E H τ) σ a) with
      | none => exact .inl rfl
      | some y => exact .inr ⟨y, hC.topCall _ _ y e, rfl⟩
  all_goals exact .inl rfl
theorem CFit.good (hC : CFit C E H w ε) : (creader C E H).Good w ε where
  loc _ τ τ' x σ _ ho hr := by
    have h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y := fun y => off_chain hC.chain ho
    refine replyK_congr h x σ (fun y e => ?_) (fun _ _ => rfl) fun a a' e e' => ?_
    · subst e
      by_cases hy : C.call y
      · exact hr y (by simp [creader, creads, hy, upto])
      · exact ho y hy
    · subst e
      simp only [creader, creads, e', Option.elim] at hr
      exact step_reproof (reproof_cx h) (hC.agree τ τ' σ a' ho hr)
  ord _ τ τ' x σ j _ ho hr := by
    rcases x with (y | _ | _ | a) | _ | _
    case old.act =>
      simp only [creader, creads, resolveK_congr fun y => off_chain hC.chain ho] at hr ⊢
      cases e : E.p.resolve τ E.ς σ a with
      | none => rfl
      | some a' =>
        rw [e] at hr
        exact hC.ord τ τ' σ a' j ho hr
    all_goals rfl
  len _ τ x σ _ := by
    rcases reads_form hC τ x σ with e | ⟨y, hy, e⟩ <;> simp only [creader, e]
    · simp
    · exact hC.order.len y hy
  isCall τ x σ := by
    rcases reads_form hC τ x σ with e | ⟨y, hy, e⟩ <;> simp only [creader, e]
    · simp
    · exact hC.order.calls y hy
  before _ τ x σ j z _ := by
    rcases reads_form hC τ x σ with e | ⟨y, hy, e⟩ <;> simp only [creader, e]
    · simp
    · exact hC.order.before y hy j z
  badLoc := hC.badLoc
  share := hC.share
  mono := hC.mono
  keep U τ x σ h hr := by
    rcases reply_state (τ := τ) (H := H) (p := E.p) (υ := E.υ) (ς := E.ς)
      (step := (cx E H τ).step .none) x σ with e | ⟨a, a', rfl, e1, e2, -⟩
    · exact (congrArg (C.Rd U) e).mpr h
    · simp only [creader, creads, e1, Option.elim] at hr
      exact hC.keep U _ σ a' _ h e2 hr
  last U τ σ h hb he := hC.last U τ σ h hb he.1 he.2

def cand (C : Cls L) (x : Call₂ (V L)) (σ σ' : State ℕ (V L)) : List (Place (V L)) :=
  (match x with | .old (.hash y) => upto C.pre y | _ => []) ++ (C.named σ ++ C.named σ').flatMap (upto C.pre)
theorem reads_cand (hC : CFit C E H w ε) (x) {σ} (hσ : E.p.Capped σ) :
    creads C E H τ x σ ⊆ cand C x σ (reshare E H τ x σ).2 := by
  rcases x with (y | _ | _ | a) | _ | _
  · simp only [creads, cand]
    split_ifs
    · exact List.subset_append_left ..
    · simp
  case old.act =>
    simp only [creads, cand, List.nil_append]
    cases e1 : E.p.resolve τ E.ς σ a with
    | none => simp
    | some a' =>
      simp only [Option.elim, Cls.list]
      cases e : C.top (cx E H τ) (readsOf (cx E H τ) σ a') with
      | none => simp
      | some y =>
        refine fun z hz => List.mem_flatMap.2 ⟨y, List.mem_append.2 ?_, hz⟩
        rcases hC.named _ σ a' y e with hn | hn
        · exact .inl hn
        cases es : (cx E H τ).step .none a' σ with
        | none => exact .inl (by rwa [es] at hn)
        | some σ' =>
          rw [es] at hn
          refine .inr ((congrArg (fun σ => y ∈ C.named σ) (reply_step hσ e1 es fun s st run pub _ h => ?_)).mpr hn)
          by_contra h2
          rw [reads_used es h h2, hC.none] at e
          cases e
  all_goals simp [creads]
def seen {X : Type} (cd : Call₂ (V L) → State ℕ (V L) → State ℕ (V L) → List X)
    (h : (x : Call₂ (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L)) (a : Foe L) (σ : State ℕ (V L)) (N : ℕ) : List X :=
  (List.range N).flatMap fun j => (stage h a σ j).head.toList.flatMap fun x => cd x (stage h a σ j).st (stage h a σ (j + 1)).st
theorem along {X : Type} {D : Reader X (V L) (Call₂ (V L)) Call₂.Reply (State ℕ (V L))} {cd} {ρ : X → V L} {ok : State ℕ (V L) → Prop}
    (h1 : ∀ x σ, ok σ → D.reads ρ x σ ⊆ cd x σ (D.h ρ x σ).2 ∧ ok (D.h ρ x σ).2)
    {S : List X} (a : Foe L) : ∀ σ N, a.Calls (fun _ => true) N →
    ok σ → seen cd (D.h ρ) a σ N ⊆ S → D.Along S ρ a σ := by
  induction a with
  | ask x k ih =>
    intro σ N hN hσ hS
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hN.1; simp at this; omega⟩
    simp only [seen, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Reader.stage_ask,
      List.append_subset] at hS
    exact ⟨List.Subset.trans (h1 x σ hσ).1 (by simpa [stage, Cfg.head] using hS.1),
      ih _ _ N (by simpa using hN.2 _) (h1 x σ hσ).2 hS.2⟩
  | _ => exact fun _ _ _ _ _ => trivial

theorem class_le (hC : CFit C E H w ε) (hb : ∀ τ y a, drop (degree (sidOf y).committee) a ∈ C.bad τ y → a ∈ C.bad τ y)
    {a : Foe L} (hp : Plain a) {N : ℕ} (hN : a.Calls (fun _ => true) N)
    (S : Finset (Place (V L))) (hS : ∀ τ, ∀ y ∈ seen (cand C) (reshare E H (inField sidOf τ)) a State.init N, y ∈ S) (n : ℕ) :
    mean (unif (S → V L)) (fun f => (creader C E H).val (inField sidOf (table S f)) a State.init n) ≤ N * (w * ε) := by
  let D := via (creader C E H) fun y => drop (degree (sidOf y).committee)
  have hh : ∀ τ, D.h τ = reshare E H (inField sidOf τ) := fun _ => rfl
  have hr : ∀ τ, D.reads τ = creads C E H (inField sidOf τ) := fun _ => rfl
  rw [mean_anew S S.toList (fun _ => Finset.mem_toList.1) fun τ => (creader C E H).val (inField sidOf τ) a State.init n]
  refine mean_le _ fun f _ => Reader.core_le (D := D) (via_good hC.good hb) a hp _ N n hN hC.init _ fun τ _ =>
    along (cd := cand C) (ok := E.p.Capped) (fun x σ hσ => ?_) a _ N hN capped_init fun y hy => ?_
  · rw [hh, hr]
    exact ⟨reads_cand hC x hσ, cap_reply x hσ⟩
  · rw [hh] at hy
    exact Finset.mem_toList.2 (hS τ y hy)
end Gyre.Async.Coupling.Luck
