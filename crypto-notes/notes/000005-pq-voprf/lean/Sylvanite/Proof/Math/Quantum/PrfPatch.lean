import Sylvanite.Proof.Math.Quantum.PrfWit
import Sylvanite.Proof.Math.Quantum.PrfMean
import Sylvanite.Proof.Math.Quantum.SearchInst
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainReal
import Sylvanite.Proof.Math.Nizk.RomSound
import Sylvanite.Proof.Math.Sample.Small
/-! From the real servers (R1) to outputs read from an independent table (R1'). -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params Privacy
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {K : Keys S u} {G : Syms S u}
  {M : Reg (Q S QR)} {α : Type}

variable (K G) in
/-- Direct evaluation at `p` fails although the tag is valid. -/
noncomputable def zeroAt (p : Tri S u) : Comp (Q S QR) (R S RR) Bool :=
  askH (.ht (K.kid p.1) p.2.1) >>= fun rt => (fun r => decide (∃ h, S.H.toH rt = some h ∧
    (S.H.toX r = 0 ∨ G p.1 (h, S.H.toX r) = 0))) <$> askH (.h1 (K.kid p.1) p.2.1 p.2.2)

theorem wit_bad (q : Q S QR ⊕ PQ S u) (s : WSt S u) (H : ∀ q, R S RR q) :
    ∀ o ∈ ((witSrv K G q s).eval H).support, o.2.2 = s.2 ∨
      ∃ p, o.2.2 = some p ∧ (zeroAt K G p).eval H = PMF.pure true := by
  rcases q with q | ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | i <;>
    simp only [witSrv, eval_bind, eval_map, askH, ask, Comp.eval, PMF.pure_bind, PMF.pure_map]
  · simp
  · split
    · split
      · simp
      split
      · simp
      split <;> simp [Comp.eval, PMF.pure_map]
    · simp
  · split
    · simp only [eval_bind, Comp.eval, PMF.pure_bind]
      split
      · simp [zeroAt, askH, ask, Comp.eval, PMF.pure_map, *]
      · simp [Comp.eval, PMF.pure_map]
    · simp
  · simp

theorem wit_keeps (q : Q S QR ⊕ PQ S u) (s : WSt S u) (H : ∀ q, R S RR q) (h : s.2.isSome) :
    ∀ o ∈ ((witSrv K G q s).eval H).support, o.2.2.isSome := fun o ho => by
  obtain e | ⟨p, e, -⟩ := wit_bad q s H o ho <;> simp [e, h]

/-- On a patched function the two games agree until direct evaluation fails. -/
theorem wit_le_at (hK : K.kid.Injective) (Z : Outs S u) (H : ∀ q, R S RR q) (B : Adv S u RR M α)
    (E : α → Prop) :
    Pr (evalAt (witProg K G B) (patched K Z (fun g => Correct G g.1) H))
      (fun o => E o.1 ∧ o.2.2 = none) ≤ Pr (gameAt K G Z false B H) E := by
  rw [witProg, evalAt_onCalls, gameAt, Pr_map, Pr_map]
  refine (Lift.pr_le (run_until_bad (fun s t => s.1 = t.1 ∧ t.2.2 = (H, []) ∧ s.2.1 = t.2.1.seen ∧
    RevAt K G H t.2.1) (fun s => s.2.2.isSome) (fun _ => False) ?_ (by simp) ?_ B
    ⟨rfl, rfl, rfl, fun _ _ _ h => by simp at h⟩) ?_).trans (add_zero _).le
  · rintro (o | y) s h p hp
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp; exact h
    · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp; exact wit_keeps y _ _ h a ha
  · rintro (o | q | q) ⟨ψ, c, b⟩ ⟨ψ', s, T⟩ ⟨h1, h2, h3, hs⟩ hb - <;>
      dsimp only at h1 h2 h3 hs <;> subst h1 h2 h3
    · exact .of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, rfl, rfl, rfl, hs⟩)
    · simp only [stepAt, calls, witSrv, eval_map, eval_ask, PMF.pure_map]
      exact .pure (.inr (.inr ⟨rfl, rfl, rfl, rfl, hs⟩))
    simp only [stepAt, calls, run_world, PMF.map_comp]
    rcases q with ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | i
    · obtain ⟨r, s', e, h', e'⟩ := eval_step Z hs b i t ct w
      simp only [e, e', PMF.pure_map]
      exact .pure (.inr (.inr ⟨rfl, rfl, rfl, rfl, h'⟩))
    · simp only [server, witSrv, eval_bind, call, askH, ask, Comp.eval, PMF.pure_bind, plainAt,
        patched]
      cases hh : S.H.toH (H (.inl (.ht (K.kid i) t))) with
      | none =>
        simp only [pure_def, eval_pure, PMF.pure_map]
        exact .pure (.inr (.inr ⟨rfl, rfl, rfl, rfl, hs⟩))
      | some h =>
        simp only [eval_bind, eval_map, Comp.eval, PMF.pure_bind, PMF.pure_map, patched]
        split
        · simp only [pure_def, eval_pure, PMF.pure_map]
          exact .pure (.inl rfl)
        · rename_i hz
          push Not at hz
          simp only [eval_map, Comp.eval, PMF.pure_map, patched, K.idx_kid hK]
          rw [if_pos ⟨hz.1, hz.2, h, hh, rfl⟩]
          exact .pure (.inr (.inr ⟨rfl, rfl, rfl, rfl, hs⟩))
    · obtain ⟨l, e⟩ := eval_settle (K := K) (G := G) (H := H) Z { s with cor := i :: s.cor }
      simp only [server, witSrv, eval_map, e, PMF.pure_map, pure_def, eval_pure]
      exact .pure (.inr (.inr ⟨trivial, rfl, rfl, rfl, hs⟩))
  · rintro a b (h | h | h) ⟨hE, hn⟩
    · dsimp only at hn; simp [hn] at h
    · exact h.elim
    · exact h.1 ▸ hE

/-! ### The patched function is random -/

variable (K) in
def in2 (p : Tri S u × S.P.F) : Q S QR := .inl (.h2 (K.kid p.1.1) p.1.2.1 p.1.2.2 p.2)

variable (K) in
def join2 (Y : Tri S u × S.P.F → S.H.Out) (H : ∀ q, R S RR q) : ∀ q, R S RR q
  | .inl (.h2 kid t x v) => (K.idx kid).elim (H (.inl (.h2 kid t x v))) fun i => Y ((i, t, x), v)
  | q => H q

theorem patch2 (hK : K.kid.Injective) : Patch (R := R S RR) (in2 K) (join2 K) where
  on η H g := by simp only [in2, join2, K.idx_kid hK]; rfl
  off η H q h := by
    rcases q with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try rfl
    cases e : K.idx kid with
    | none => simp only [join2, e]; rfl
    | some i => exact absurd (by rw [in2, K.kid_idx e]) (h ((i, t, x), v))

open Classical in
theorem ex_patched (F : (∀ q, R S RR q) → ℝ≥0∞) (H : ∀ q, R S RR q) :
    (Ex (PMF.uniformOfFintype (Tri S u × S.P.F → S.H.Out)) fun Y =>
      Ex (PMF.uniformOfFintype (Outs S u)) fun Z =>
        F (patched K Z (fun g => Correct G g.1) (join2 K Y H))) =
    Ex (PMF.uniformOfFintype (Tri S u × S.P.F → S.H.Out)) fun Y => F (join2 K Y H) := by
  let c : Tri S u → S.P.F → Prop := fun p v => Correct G p.1
    (H (.inl (.ht (K.kid p.1) p.2.1))) (H (.inl (.h1 (K.kid p.1) p.2.1 p.2.2))) v
  have un : ∀ p v v', c p v → c p v' → v = v' := fun p v v' ⟨_, _, h, a, b⟩ ⟨_, _, h', a', b'⟩ => by
    cases a.symm.trans a'; rw [b, b']
  have inv : Function.Involutive fun a : (Tri S u × S.P.F → S.H.Out) × Outs S u =>
      ((fun p => if c p.1 p.2 then a.2 p.1 else a.1 p,
        fun p => if h : ∃ v, c p v then a.1 (p, h.choose) else a.2 p) :
        (Tri S u × S.P.F → S.H.Out) × Outs S u) := by
    rintro ⟨Y, Z⟩
    refine Prod.ext (funext fun ⟨p, v⟩ => ?_) (funext fun p => ?_)
    · by_cases h : c p v
      · have e : ∃ v, c p v := ⟨v, h⟩
        simp only [h, if_true, dif_pos e, un _ _ _ e.choose_spec h]
      · simp [h]
    · by_cases e : ∃ v, c p v
      · simp only [dif_pos e, e.choose_spec, if_true]
      · simp only [dif_neg e]
  rw [← Hidden.ex_unif_pair inv.toPerm fun Y => F (join2 K Y H)]
  refine ex_congr _ fun Y _ => ex_congr _ fun Z _ => congrArg F (funext fun q => ?_)
  rcases q with (_ | _ | _ | _ | _ | ⟨kid, t, x, v⟩) | _ <;> try rfl
  cases e : K.idx kid with
  | none => simp only [patched, join2, e]; rfl
  | some i => cases K.kid_idx e; simp only [patched, join2, e]; rfl

variable [DecidableEq QR] [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]

theorem Clear.get_h2 {L : Log (Q S QR) (R S RR)} (hL : Clear K L) (p) : L.get (in2 K p) = none := by
  rw [Log.get, List.dlookup_eq_none]
  intro h
  obtain ⟨e, he, h'⟩ := List.mem_map.1 h
  have := hL e he p.1.1
  rw [h', in2] at this
  exact this rfl

theorem mean_patched (hK : K.kid.Injective) {L : Log (Q S QR) (R S RR)} (hL : Clear K L)
    {F : (∀ q, R S RR q) → ℝ≥0∞} {v} (h : Mean (fun H => F (L.overlay H)) v) :
    Mean (fun H => Ex (PMF.uniformOfFintype (Outs S u)) fun Z =>
      F (patched K Z (fun g => Correct G g.1) (L.overlay H))) v := by
  rw [← (patch2 hK).mean_iff] at h ⊢
  refine h.congr fun H => ?_
  simp only [← (patch2 hK).overlay hL.get_h2]
  exact (ex_patched F _).symm

/-! ### Direct evaluation rarely fails -/

variable (G) in
/-- Under each tag hash a symbol function has at most one zero, and apart from one point a zero needs a rare
tag hash. -/
structure FewZeros (εT : ℝ≥0∞) : Prop where
  one : ∀ i h, ∃ b, ∀ a, G i (h, a) = 0 → a = b
  tag : ∀ i, ∃ a₀, ∀ a ≠ a₀, Pr (PMF.uniformOfFintype S.H.RT)
    (fun r => ∃ h, S.H.toH r = some h ∧ G i (h, a) = 0) ≤ εT

variable (K) in
def relZ : Q S QR → Prop
  | .inl (.h1 kid ..) | .inl (.ht kid _) => ∃ i, K.kid i = kid
  | _ => False

variable (K G) in
def BadZ (a₀ : Fin u → S.P.F) (p : Part (R S RR)) : Prop :=
  ∃ i t x r, p (.inl (.h1 (K.kid i) t x)) = some r ∧ (S.H.toX r = 0 ∨ S.H.toX r = a₀ i ∨
    ∃ rt h, p (.inl (.ht (K.kid i) t)) = some rt ∧ S.H.toH rt = some h ∧ G i (h, S.H.toX r) = 0)

theorem dep_zero (a₀) : Dep (fun p => ¬ BadZ (RR := RR) K G a₀ p) (relZ K) := fun c hc p o => by
  have a : ∀ i t x, Sum.inl (.h1 (K.kid i) t x) ≠ c := by rintro i t x rfl; exact hc ⟨i, rfl⟩
  have b : ∀ i t, Sum.inl (.ht (K.kid i) t) ≠ c := by rintro i t rfl; exact hc ⟨i, rfl⟩
  simp only [BadZ, Function.update_of_ne (a _ _ _), Function.update_of_ne (b _ _)]

theorem cap_zero (hK : K.kid.Injective) {ε₁ εT} (hS : S.H.Spread ε₁ εT)
    (one : ∀ i h, ∃ b, ∀ a, G i (h, a) = 0 → a = b) {a₀ : Fin u → S.P.F}
    (tag : ∀ i, ∀ a ≠ a₀ i, Pr (PMF.uniformOfFintype S.H.RT)
      (fun r => ∃ h, S.H.toH r = some h ∧ G i (h, a) = 0) ≤ εT) (s : ℕ) (c) (hc : relZ K c) :
    Cap (fun p => ¬ BadZ (RR := RR) K G a₀ p) (relZ K) s c (3 * ε₁ + s * εT) := by
  refine cap_of_mono (fun p v hp ⟨i, t, x, r, a, b⟩ => ⟨i, t, x, r, update_some hp a,
    b.imp_right (.imp_right fun ⟨rt, h, e, e'⟩ => ⟨rt, h, update_some hp e, e'⟩)⟩)
    fun p ⟨F, hF, hp⟩ hn hb => ?_
  rcases c with (_ | _ | ⟨kid, t, x⟩ | ⟨kid, t⟩ | _ | _) | _ <;> try exact hc.elim
  · obtain ⟨i, rfl⟩ := hc
    obtain ⟨b, hb'⟩ : ∃ b, ∀ rt h a, p (.inl (.ht (K.kid i) t)) = some rt → S.H.toH rt = some h →
        G i (h, a) = 0 → a = b := by
      by_cases e : ∃ rt h, p (.inl (.ht (K.kid i) t)) = some rt ∧ S.H.toH rt = some h
      · obtain ⟨rt, h, e, e'⟩ := e
        obtain ⟨b, hb⟩ := one i h
        refine ⟨b, fun rt' h' a f f' => ?_⟩
        cases e.symm.trans f; cases e'.symm.trans f'; exact hb a
      · exact ⟨0, fun rt h a f f' => absurd ⟨rt, h, f, f'⟩ e⟩
    refine le_add_right (b := 3 * ε₁) ((Pr_mono (F := fun r : S.H.R1 => S.H.toX r = 0 ∨ S.H.toX r = a₀ i ∨
      S.H.toX r = b) _ ?_).trans ?_)
    · rintro v - ⟨i', t', x', r, a, b⟩
      simp only [Function.update_of_ne (show Sum.inl (HQ.ht (K.kid i') t') ≠
        Sum.inl (HQ.h1 (K.kid i) t x) by simp)] at b
      by_cases e : (Sum.inl (.h1 (K.kid i') t' x') : Q S QR) = .inl (.h1 (K.kid i) t x)
      · simp only [Sum.inl.injEq, HQ.h1.injEq, hK.eq_iff] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        rw [Function.update_self] at a
        cases a
        exact b.imp_right (.imp_right fun ⟨rt, h, f, f', g⟩ => hb' _ _ _ f f' g)
      · rw [Function.update_of_ne e] at a; exact absurd ⟨_, _, _, _, a, b⟩ hb
    · refine (Pr_or ..).trans ((add_le_add (hS.x _) ((Pr_or ..).trans
        (add_le_add (hS.x _) (hS.x _)))).trans (le_of_eq ?_))
      ring
  · obtain ⟨i, rfl⟩ := hc
    refine le_add_left ((Pr_mono (F := fun rt : S.H.RT => ∃ q ∈ F, ∃ x r, q = .inl (.h1 (K.kid i) t x)
      ∧ p (.inl (.h1 (K.kid i) t x)) = some r ∧ S.H.toX r ≠ a₀ i ∧ ∃ h, S.H.toH rt = some h ∧
        G i (h, S.H.toX r) = 0) _ ?_).trans
      ((pr_exists_finset _ F _ (ε := εT) fun q _ => ?_).trans (by gcongr)))
    · rintro v - ⟨i', t', x', r, a, b⟩
      rw [Function.update_of_ne (by simp)] at a
      have n : S.H.toX r ≠ a₀ i' := fun e => hb ⟨_, _, _, _, a, .inr (.inl e)⟩
      obtain b | b | ⟨rt, h, f, f', g⟩ := b
      · exact absurd ⟨_, _, _, _, a, .inl b⟩ hb
      · exact absurd b n
      by_cases e : (Sum.inl (.ht (K.kid i') t') : Q S QR) = .inl (.ht (K.kid i) t)
      · simp only [Sum.inl.injEq, HQ.ht.injEq, hK.eq_iff] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [Function.update_self] at f
        cases f
        exact ⟨_, hp (.inl (.h1 _ _ x')) ⟨_, rfl⟩ (by simp [a]), x', r, rfl, a, n, h, f', g⟩
      · rw [Function.update_of_ne e] at f
        exact absurd ⟨_, _, _, _, a, .inr (.inr ⟨_, _, f, f', g⟩)⟩ hb
    · by_cases e : ∃ x r, q = Sum.inl (HQ.h1 (K.kid i) t x) ∧ p (.inl (.h1 (K.kid i) t x)) = some r ∧
          S.H.toX r ≠ a₀ i
      · obtain ⟨x, r, rfl, e, n⟩ := e
        refine (Pr_mono _ ?_).trans (tag i _ n)
        rintro rt - ⟨x', r', f, f', -, g⟩
        cases f; cases e.symm.trans f'; exact g
      · refine (Pr_mono (F := fun _ => False) _ ?_).trans (by simp)
        rintro rt - ⟨x, r, f, f', g, -⟩
        exact e ⟨x, r, f, f', g⟩

/-- Hash queries, and the servers' reads of tag and input hashes. -/
def wZ : Q S QR ⊕ PQ S u → ℕ
  | .inl _ => 1
  | .inr (.eval ..) => 1
  | .inr (.value ..) => 2
  | .inr (.corrupt _) => 0

open Classical in
theorem cost_witSrv (q : Q S QR ⊕ PQ S u) (s : WSt S u) :
    (witSrv (RR := RR) K G q s).Cost (fun q => if relZ K q then 1 else 0) (wZ q) := by
  have a : ∀ q, (askH (RR := RR) q).Cost (fun q : Q S QR => if relZ K q then 1 else 0) 1 := fun q =>
    (Cost.ask _).mono (by split_ifs <;> simp)
  rcases q with q | ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | i
  · exact ((Cost.ask _).map _).mono (by simp only [wZ]; split_ifs <;> simp)
  · refine (a _).bind (m := 0) fun r => ?_
    split
    · split
      · exact .pure _ _
      split
      · exact .pure _ _
      dsimp only
      split
      · exact .pure _ _
      · exact (((Cost.ask _).mono (by simp [relZ])).map _).bind (n := 0) (m := 0) fun _ => .pure _ _
    · exact .pure _ _
  · refine (a _).bind (m := 1) fun r => ?_
    split
    · refine (a _).bind (m := 0) fun r => ?_
      dsimp only
      split
      · exact .pure _ _
      · exact ((Cost.ask _).mono (by simp [relZ])).map _
    · exact .pure _ _
  · exact .pure _ _

variable (K G) in
/-- The game against the witness servers from the table `L`. -/
noncomputable def witLaw (B : Adv S u RR M α) (L : Log (Q S QR) (R S RR)) : PMF (α × WSt S u) :=
  Sylvanite.out (unif (R S RR)) (den ask (witProg K G B)) L

/-- The error of this step. -/
noncomputable def zeroErr (T : ℕ) (ε₁ εT : ℝ≥0∞) : ℝ≥0∞ :=
  8 * ((T + 2 : ℕ) : ℝ≥0∞) ^ 2 * (3 * ε₁ + (T + 2 : ℕ) * εT)

theorem mean_pr {β} (c : Prog (R S RR) M (Q S QR) (R S RR) β) (L) (E : β → Prop) :
    Mean (fun H => Pr (evalAt c (L.overlay H)) E) (Pr (Sylvanite.out (unif _) (den ask c) L) E) := by
  classical
  simpa only [eval_den, pr_eq_ex] using mean_out (den ask c) (g := fun a => if E a then 1 else 0)
    (fun _ => by split_ifs <;> simp) L

theorem zero_rare (hK : K.kid.Injective) {ε₁ εT} (hS : S.H.Spread ε₁ εT) (hG : FewZeros G εT)
    {B : Adv S u RR M α} {T : ℕ} (hT : B.Cost (weight 1 wZ) T) {L} (hL : Clear K L) :
    Pr (witLaw K G B L) (·.2.2 ≠ none) ≤ zeroErr T ε₁ εT := by
  classical
  choose a₀ tag using hG.tag
  let j : α × WSt S u → Comp (Q S QR) (R S RR) Bool := fun o => o.2.2.elim (pure false) (zeroAt K G)
  have nr : ∀ e ∈ L, ¬ relZ K e.1 := fun e he h => by
    have := hL e he
    rcases e with ⟨(_ | _ | _ | _ | _ | _) | _, r⟩ <;> try exact h
    all_goals obtain ⟨i, h⟩ := h; exact this i h.symm
  have ng : ∀ q, relZ K q → L.get q = none := fun q hq => by
    rw [Log.get, List.dlookup_eq_none]
    intro h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact nr e he hq
  refine le_trans ?_ (search_prog (dep_zero a₀) (c := witProg K G B) (j := j) (E := (· = true))
    (T := T) (n := 2) (t := 0) (fun q => by
      rw [zero_add]; exact cap_zero (RR := RR) hK hS hG.one tag _ q) ?_ ?_
    (L₀ := L) (by simpa [List.filter_eq_nil_iff] using nr) ?_ ?_)
  · rw [← add_zero (Pr _ (· = true))]
    refine (mean_pr _ L _).le_add (mean_pr _ L _) fun H => ?_
    have e : evalAt (witProg K G B >>= fun a => liftR (j a)) (L.overlay H) =
        (evalAt (witProg K G B) (L.overlay H)).bind fun a => (j a).eval (L.overlay H) := by
      simp only [evalAt, run_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun ⟨a, ψ, t⟩ => ?_)
      simp only [run_stepAt_liftR, eval_eq_run, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _
    rw [e, add_zero, pr_bind_ex, pr_eq_ex]
    refine ex_mono _ fun o ho => ?_
    rw [witProg, evalAt_onCalls] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    have := run_inv _ (fun s : Ket M.W × WSt S u => ∀ p, s.2.2 = some p →
      (zeroAt K G p).eval (L.overlay H) = PMF.pure true) ?_ B _ (by simp) o ho'
    · split_ifs with h
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h
        have e : j (o.1, o.2.2) = zeroAt K G p := by simp only [j]; erw [hp]; rfl
        rw [e, this p hp]; simp
      · exact zero_le
    · rintro (x | y) s h p hp
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp; exact h
      · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
        obtain e | ⟨p, e, e'⟩ := wit_bad y _ _ a ha
        · exact fun p hp => h p (e ▸ hp)
        · intro p' hp'; cases e.symm.trans hp'; exact e'
  · refine Cost.sim ?_ hT _
    rintro ((I | q) | y) s
    · exact (Cost.ask _).map _
    · exact (Cost.ask _).map _
    · exact (cost_witSrv y s).liftR
  · rintro ⟨a, c, _ | p⟩
    · exact .pure _ _
    · exact (((Cost.ask _).mono (by split_ifs <;> simp)).bind (n := 1) (m := 1) fun _ =>
        ((Cost.ask _).mono (by split_ifs <;> simp)).map _)
  · rintro ⟨i, t, x, r, a, -⟩
    rw [ng (.inl (.h1 _ _ _)) ⟨i, rfl⟩] at a; cases a
  · rintro ⟨a, c, _ | ⟨i, t, x⟩⟩ L' - o ho e p hp
    · simp only [j, Option.elim, pure_def, run_pure, PMF.mem_support_pure_iff] at ho
      subst ho; cases e
    have := evalLog_of_run (unif _) (c := zeroAt K G (i, t, x))
      (.query _ _ fun _ => .query _ _ fun _ => .pure _) L' o ho
    simp only [zeroAt, askH, Log.evalLog_bind, Log.evalLog_map, Log.evalLog_ask, e,
      Option.bind_eq_some_iff, Option.map_eq_some_iff, decide_eq_true_eq] at this
    obtain ⟨rt, a, r, b, h, c, d⟩ := this
    exact not_not.2 ⟨i, t, x, r, hp _ _ b, d.imp_right fun d => .inr ⟨rt, h, hp _ _ a, c, d⟩⟩

open Classical in
/-- **From the witness servers to R1'.** -/
theorem wit_le_val (hK : K.kid.Injective) {ε₁ εT} (hS : S.H.Spread ε₁ εT) (hG : FewZeros G εT)
    {B : Adv S u RR M α} {T : ℕ} (hT : B.Cost (weight 1 wZ) T) {L} (hL : Clear K L) (E : α → Prop) :
    Pr (witLaw K G B L) (E ·.1) ≤ (Ex (PMF.uniformOfFintype (Outs S u)) fun Z =>
      val K G Z false B (fun a => if E a then 1 else 0) L) + zeroErr T ε₁ εT := by
  refine (Pr_mono (F := fun o => (E o.1 ∧ o.2.2 = none) ∨ o.2.2 ≠ none) _ fun _ _ h => by
    tauto).trans ((Pr_or ..).trans (add_le_add ?_ (zero_rare hK hS hG hT hL)))
  have g1 : ∀ a, (if E a then 1 else 0 : ℝ≥0∞) ≤ 1 := fun _ => by split_ifs <;> simp
  have h2 : Mean (fun H => Ex (PMF.uniformOfFintype (Outs S u)) fun Z =>
      Ex (gameAt K G Z false B (L.overlay H)) fun a => if E a then 1 else 0)
      (Ex (PMF.uniformOfFintype (Outs S u)) fun Z =>
        val K G Z false B (fun a => if E a then 1 else 0) L) := by
    simpa only [Mean, Hidden.ex_comm (window _ _)] using tendsto_ex
      (PMF.uniformOfFintype (Outs S u)) (fun D Z => ex_le_of_le _ fun _ _ => ex_le_of_le _
        fun _ _ => g1 _) fun Z => mean_val K G Z false B g1 L
  rw [← add_zero (Ex _ _)]
  refine (mean_patched (G := G) hK hL (F := fun H => Pr (evalAt (witProg K G B) H) _)
    (mean_pr _ L _)).le_add h2 fun H => ?_
  rw [add_zero]
  exact ex_mono _ fun Z _ => (wit_le_at hK Z _ B E).trans (pr_eq_ex ..).le

/-! ### The real keys -/

variable (sk : Fin u → S.ServerKey)

theorem fewZeros {ε₁ εT} (hS : S.H.Spread ε₁ εT) : FewZeros (symsOf sk) εT where
  one i h := ⟨-S.P.tagKey (sk i).coins.k h, fun a e => by
    rw [symsOf, chi_eq_zero_iff] at e; linear_combination e⟩
  tag i := by
    have t : ∀ h, S.P.tagKey (sk i).coins.k h =
        (sk i).coins.k 0 + h ⬝ᵥ Fin.tail (sk i).coins.k := fun h => by
      simp [tagKey, mult, dotProduct, Fin.sum_univ_succ, Fin.tail]
    refine ⟨-(sk i).coins.k 0, fun a ha => ?_⟩
    simp only [symsOf, chi_eq_zero_iff, t]
    by_cases h0 : Fin.tail (sk i).coins.k = 0
    · refine (Pr_mono (F := fun _ => False) _ ?_).trans (by simp)
      rintro r - ⟨h, -, e⟩
      rw [h0, dotProduct_zero] at e
      exact ha (by linear_combination e)
    · refine (Pr_mono _ ?_).trans (hS.h _ (-(sk i).coins.k 0 - a) h0)
      rintro r - ⟨h, e, e'⟩
      exact ⟨h, e, by linear_combination e'⟩

open Classical in
/-- Requests to a key that may decrypt wrongly. -/
noncomputable def wUndec : Q S QR ⊕ PQ S u → ℕ
  | .inr (.eval i ..) => if Decrypts (sk i) then 0 else 1
  | _ => 0

theorem eval_onHQ {β} (c : S.M β) (H : ∀ q, R S RR q) : (onHQ c).eval H = c.eval fun
    | .inl q => H (.inl q)
    | .inr q => Classical.choice (by rcases q with q | q <;> infer_instance) :=
  eval_subst_of _ _ _ (by rintro (q | q) <;> rfl) c

/-- The stored responses are those of decryption. -/
def Cached (H : ∀ q, R S RR q) (s : WSt S u) : Prop :=
  ∀ i t ct r, s.1.lookup ((i, t), ct) = some r →
    (onHQ (S.respond (sk i).kid t ct (decrypt (sk i).coins.S ct))).eval H = PMF.pure r

theorem real_step (H : ∀ q, R S RR q) (q : Q S QR ⊕ PQ S u) (hq : wUndec sk q = 0) {s : WSt S u}
    (hs : Cached sk H s) : ∃ r s', (realSrv sk q).eval H = PMF.pure r ∧
      (witSrv (keysOf sk) (symsOf sk) q s).eval H = PMF.pure (r, s') ∧ Cached sk H s' := by
  rcases q with q | ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | i
  · exact ⟨_, s, rfl, rfl, hs⟩
  · have hd : Decrypts (sk i) := by by_contra h; simp [wUndec, h] at hq
    simp only [realSrv, witSrv, eval_onHQ, eval_bind, hash, askH, ask, Comp.eval, PMF.pure_bind,
      keysOf]
    cases hh : S.H.toH (H (.inl (.ht (sk i).kid t))) with
    | none => exact ⟨_, _, rfl, rfl, hs⟩
    | some h =>
      dsimp only
      by_cases hw : w.Short (sk i).full h ct
      swap; · simp only [hw, not_false_iff, if_true]; exact ⟨_, _, rfl, rfl, hs⟩
      simp only [hw, not_true, if_false, eval_map, ← eval_onHQ]
      rcases e : s.1.lookup ((i, t), ct) with _ | r
      swap; · rw [hs _ _ _ _ e, PMF.pure_map]; exact ⟨_, _, rfl, rfl, hs⟩
      have hc : ∀ j, symOf (fun a => symsOf sk i (h, a)) (w.mu j) (w.gamma (sk i).full ct j) =
          S.P.chi (decrypt (sk i).coins.S ct j) := fun j => by
        rw [hd h w ct (S.H.toH_short _ _ hh) hw j, symOf]
        split
        · simp [*]
        · simp only [symsOf, ← chi_mul]; congr 1; field_simp
      have hm := funext fun j => hc (S.P.main j)
      have hk := funext fun j => hc (S.P.chk j)
      dsimp only
      rw [hm, hk]
      have key : ∀ r, (onHQ (S.respond (sk i).kid t ct (decrypt (sk i).coins.S ct))).eval H =
          PMF.pure r → Cached sk H ((((i, t), ct), r) :: s.1, s.2) := fun r e i' t' ct' r' e' => by
        by_cases c : ((i', t'), ct') = ((i, t), ct)
        · cases c; simp only [List.lookup_cons_self] at e'; cases e'; exact e
        · rw [List.lookup_cons, beq_false_of_ne c] at e'; exact hs _ _ _ _ e'
      simp only [← respondSym_chi, respondSym, eval_onHQ] at key ⊢
      split
      · simp only [*, if_true] at key
        exact ⟨_, _, PMF.pure_map .., by simp, key _ rfl⟩
      · simp only [*, if_false, eval_bind, eval_map, hash, ask, Comp.eval, PMF.pure_bind,
          PMF.pure_map] at key ⊢
        exact ⟨_, _, PMF.pure_map .., rfl, key _ rfl⟩
  · simp only [realSrv, witSrv, eval_onHQ, direct, prf, eval_bind, hash, askH, ask, Comp.eval,
      PMF.pure_bind, keysOf]
    cases hh : S.H.toH (H (.inl (.ht (sk i).kid t))) with
    | none => exact ⟨_, _, rfl, rfl, hs⟩
    | some h =>
      simp only [eval_bind, Comp.eval, PMF.pure_bind, symsOf, chi_eq_zero_iff]
      split
      · exact ⟨_, _, rfl, rfl, hs⟩
      · exact ⟨_, _, rfl, rfl, hs⟩
  · exact ⟨_, s, rfl, rfl, hs⟩

theorem real_le_wit {B : Adv S u RR M α} (hB : B.Cost (weight 0 (wUndec sk)) 0) (L) (E : α → Prop) :
    Pr (realLaw sk B L) E ≤ Pr (witLaw (keysOf sk) (symsOf sk) B L) (E ·.1) := by
  classical
  have h1 := mean_out ((den (fun q => ask (R := SumR (R S RR) (PR S u)) (.inl q)) B).subst
    (realSrv sk)) (g := fun a => if E a then 1 else 0) (fun _ => by split_ifs <;> simp) L
  simp only [← pr_eq_ex] at h1
  rw [← add_zero (Pr (witLaw ..) _)]
  refine h1.le_add (mean_pr _ L _) fun H => ?_
  rw [eval_subst_eq_run, run_den (H := fun _ => L.overlay H) fun q s => by
    simp [realSrv, PMF.pure_map], PMF.map_comp, witProg, evalAt_onCalls, Pr_map, Pr_map]
  refine le_trans (Lift.pr_le (run_lift (w := weight 0 (wUndec sk)) (ε := 1)
    (fun (s : Ket M.W × Unit) (t : Ket M.W × WSt S u) => s.1 = t.1 ∧ Cached sk (L.overlay H) t.2)
    ?_ hB (t := (M.init, [], none)) ⟨rfl, fun _ _ _ _ h => by simp at h⟩)
    (E' := fun o => E o.1) fun a b h e => ?_) (add_le_add le_rfl (by simp))
  swap; · rw [← h.1]; exact e
  rintro (o | q) ⟨ψ, t⟩ ⟨ψ', s⟩ ⟨h1, hs⟩ <;> dsimp only at h1 hs <;> subst h1
  · exact .of_map _ _ _ (fun _ _ => ⟨rfl, rfl, hs⟩) _
  · by_cases hq : wUndec sk q = 0
    · obtain ⟨r, s', e, e', h⟩ := real_step sk _ q hq hs
      simp only [stepAt, e, e', PMF.pure_map]
      exact .pure ⟨rfl, rfl, h⟩ _
    · exact (Lift.one _ _ _).mono (fun _ _ => id) (by
        simpa [weight] using Nat.one_le_iff_ne_zero.2 hq)

open Classical in
/-- **From R1 to R1'.** -/
theorem real_le_val (hK : (keysOf sk).kid.Injective) {ε₁ εT} (hS : S.H.Spread ε₁ εT)
    {B : Adv S u RR M α} (hB : B.Cost (weight 0 (wUndec sk)) 0) {T : ℕ}
    (hT : B.Cost (weight 1 wZ) T) {L} (hL : Clear (keysOf sk) L) (E : α → Prop) :
    Pr (realLaw sk B L) E ≤ (Ex (PMF.uniformOfFintype (Outs S u)) fun Z =>
      val (keysOf sk) (symsOf sk) Z false B (fun a => if E a then 1 else 0) L) + zeroErr T ε₁ εT :=
  (real_le_wit sk hB L E).trans (wit_le_val hK hS (fewZeros sk hS) hT hL E)

open Classical in
theorem rt_real_le_val (hK : (keysOf sk).kid.Injective) {ε₁ εT} (hS : S.H.Spread ε₁ εT)
    {B : Adv S u RR M α} (hB : B.Cost (weight 0 (wUndec sk)) 0) {T : ℕ}
    (hT : B.Cost (weight 1 wZ) T) {L} (hL : Clear (keysOf sk) L) (E : α → Prop) :
    rt (Pr (realLaw sk B L) E) ≤ rt (Ex (PMF.uniformOfFintype (Outs S u)) fun Z =>
      val (keysOf sk) (symsOf sk) Z false B (fun a => if E a then 1 else 0) L) +
      rt (zeroErr T ε₁ εT) :=
  (rt_mono (real_le_val sk hK hS hB hT hL E)).trans (rt_add_le ..)

end Sylvanite.Suite.QPrf
