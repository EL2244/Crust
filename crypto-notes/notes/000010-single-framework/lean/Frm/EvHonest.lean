import Frm.EvGames
import Frm.EvKey
import Frm.CmaAbs
import Frm.StdGuardPreTop
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In X Out HX HY A C A' C' α β : Type}

/-- As long as the parties report the public key p or none, T has honest parties approve inputs in U only, whatever H and the
interface of the adversary answer. -/
def Within (P : Pol Pt) (U : In → Prop) (p : Pb) : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α → Prop
  | .ret _ => True
  | .ask q k => (∀ a, q = .inl (.approve a) → P.cor a.1 = false → U a.2.1) ∧
      ∀ b, (∀ p', b = .inl (.key (some p')) → p' = p) → Within P U p (k b)
  | .coin d k => ∀ b, d.Supp b → Within P U p (k b)

variable {P : Pol Pt} {U : In → Prop} {p : Pb}
theorem within_inR {γ : Type} (W : Prog A C α) {g : α → γ} {f : γ → Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) β}
    (h : ∀ x, Within P U p (f (g x))) : Within P U p (((inR W).map g).bind f) := by
  unfold Prog.map
  induction W with
  | ret x => simp only [inR]; exact h x
  | ask q c ih =>
    simp only [inR, Prog.bind]
    exact ⟨nofun, fun b _ => by cases b with | inl _ => exact nofun | inr y => exact ih y⟩
  | coin d c ih => simp only [inR, Prog.bind]; exact fun b _ => ih b
theorem Within.map {T : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α} (f : α → β) (h : Within P U p T) : Within P U p (T.map f) := by
  induction T with
  | ret x => trivial
  | ask q c ih => exact ⟨h.1, fun b e => ih b (h.2 b e)⟩
  | coin d c ih => exact fun b e => ih b (h b e)
theorem Within.absorb (S : Simu A' C' A C) {T : Prog (SH Pt In HX ⊕ A') (SB Pb HY ⊕ C') α} (h : Within P U p T) :
    Within P U p (S.absorb T) := by
  rw [Ev.absorb_eq]
  refine Within.map _ ?_
  generalize S.t0 = t
  induction T generalizing t with
  | ret x => trivial
  | ask q c ih =>
    cases q with
    | inl q =>
      simp only [via, Ev.absStep, call, inL, Prog.map, Prog.bind]
      refine ⟨fun a e => h.1 a (by cases e; rfl), fun b e => ?_⟩
      cases b with
      | inl y => exact ih _ (h.2 _ fun p' z => e p' (by cases z; rfl)) _
      | inr _ => exact nofun
    | inr q => exact within_inR _ fun r => ih _ (h.2 _ fun _ e => by cases e) _
  | coin d c ih => exact fun b e => ih b (h b e) t

variable (F : Alg X Pb In Out HX HY) (P) (once : Bool) (uY : List HY) (V : X → In → Prop)
/-- **Approvals of inputs made from the public key**: if the inputs in U (pub k) lie in V k, and T has honest parties approve
only inputs in U p for the key p that it reads at the parties, the term is 0. -/
theorem offside_within {U : Pb → In → Prop} (h : ∀ k m, F.gen.Supp k → U (F.pub k) m → V k m) {T : Prog _ _ α}
    (hT : ∀ k, F.gen.Supp k → Within P (U (F.pub k)) (F.pub k) T) : offside F P once uY V T = 0 := by
  refine Rat.le_antisymm (E_le_const _ Rat.le_refl fun s hs => ?_) (E_nonneg _ fun _ => hit_nonneg _ _)
  obtain ⟨k, hk, rfl⟩ := supp_map hs
  replace hT := hT k hk
  generalize (([], [], []) : Table HX HY × List (Appr Pt In) × List Pt) = s
  induction T generalizing s with
  | ret x => exact Rat.le_refl
  | coin d c ih => exact E_le_const _ Rat.le_refl fun b hb => ih b (hT b hb) s
  | ask q c ih =>
    refine E_le_const _ Rat.le_refl fun r hr => ?_
    rw [if_neg fun ⟨a, e, x, y⟩ => y (h _ _ hk (hT.1 a e x))]
    have z : r.2.1 = k ∧ ∀ p', r.1 = .inl (.key (some p')) → p' = F.pub k := by
      rcases q with q | q <;> obtain ⟨r', hq, rfl⟩ := supp_map hr <;> have hr := hq
      · cases q
        · obtain ⟨_, _, rfl⟩ := supp_map hr; exact ⟨rfl, nofun⟩
        · cases supp_pure hr; exact ⟨rfl, nofun⟩
        · cases supp_pure hr
          refine ⟨rfl, fun p' e => ?_⟩
          simp only [Sum.inl.injEq, SB.key.injEq] at e
          split at e <;> cases e; rfl
      · cases q with
        | hash x => obtain ⟨_, _, rfl⟩ := supp_map hr; exact ⟨rfl, nofun⟩
        | eval m =>
          simp only [Alg.res] at hr
          split at hr
          · obtain ⟨_, _, rfl⟩ := supp_map hr; exact ⟨rfl, nofun⟩
          · obtain ⟨_, hr, _⟩ := hr; cases hr
        | _ => cases supp_pure hr; exact ⟨rfl, nofun⟩
    obtain ⟨b, k', s'⟩ := r
    obtain ⟨rfl, z⟩ := z
    exact ih b (hT.2 b z) s'
/-- After the calls pre of the adversary, read the public key at i, draw an input from enc, have the parties L approve it, and go
on with post. -/
def send (pre : Prog A C β) (i : Pt) (enc : Pb → Dist In) (L : List Pt) (post : In → Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α) :
    Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α :=
  ((inR pre).map id).bind fun _ => .ask (.inl (.key i)) fun
    | .inl (.key (some p)) => .coin (enc p) fun m =>
      L.foldr (fun j T => .ask (.inl (.approve (j, m, none))) fun _ => T) (post m)
    | _ => Prog.fail
/-- **A sender that encrypts under the reported key meets the premise**, if what follows does; calls of the adversary do. -/
theorem within_send {U : Pb → In → Prop} {enc : Pb → Dist In} (h : ∀ p m, (enc p).Supp m → U p m) (pre : Prog A C β) (i L)
    (p : Pb) : (∀ post : In → Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α, (∀ m, Within P (U p) p (post m)) →
      Within P (U p) p (send pre i enc L post)) ∧
    ∀ W : Prog A C α, Within P (U p) p (inR W : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α) := by
  refine ⟨fun post hp => within_inR _ fun _ => ⟨nofun, fun b e => ?_⟩, fun W => ?_⟩
  case refine_2 =>
    induction W with
    | ret x => simp only [inR]; trivial
    | ask q c ih => simp only [inR]; exact ⟨nofun, fun b _ => by cases b with | inl _ => exact nofun | inr y => exact ih y⟩
    | coin d c ih => simp only [inR]; exact fun b _ => ih b
  rcases b with (_ | _ | _ | p') | _
  case inl.key.some =>
    obtain rfl := e p' rfl
    intro m hm
    induction L with
    | nil => exact hp m
    | cons j L ih => exact ⟨fun a z _ => by cases z; exact h _ _ hm, fun _ _ => ih⟩
  all_goals exact nofun
/-- **Its approvals count**: once the honest party i has the key, the term is the probability that the input lies outside V k. -/
theorem offside_send {i : Pt} (hi : P.cor i = false) (enc : Pb → Dist In) :
    offside F P once uY V (send (call (.give i)) i enc [i] fun _ => .ret ()) =
      F.gen.E fun k => (enc (F.pub k)).Pr fun m => decide (¬ V k m) := by
  refine Eq.trans (E_map _ F.gen _) (E_congr _ fun k => ?_)
  simp only [send, call, inR, Prog.map, Prog.bind, hit, Res.sys, Alg.res, E_map, E_pure, List.foldr, List.mem_singleton, if_true,
    reduceCtorEq, false_and, exists_false, if_false, Sum.inl.injEq, Pr]
  refine E_congr _ fun m => ?_
  by_cases c : V k m
  · rw [if_neg fun ⟨a, e, _, z⟩ => z (by cases e; exact c)]; simp [c]
  · rw [if_pos ⟨_, rfl, hi, c⟩]; simp [c]

end Frm.Std
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X Out HX HY α : Type}
/-- **The same with presignatures.** -/
theorem offside_within (F : Two X Pb Pp In Out HX HY) (P : Pol Pt) (uY : List HY) (V : X → In → Prop) {U : Pb → In → Prop}
    (h : ∀ k m, F.gen.Supp k → U (F.pub k) m → V k m) {T : Prog _ _ α}
    (hT : ∀ k, F.gen.Supp k → Within P (U (F.pub k)) (F.pub k) T) : offside F P uY V T = 0 := by
  refine Rat.le_antisymm (E_le_const _ Rat.le_refl fun s hs => ?_) (E_nonneg _ fun _ => hit_nonneg _ _)
  obtain ⟨k, hk, e⟩ := supp_map hs
  replace hT := hT k hk
  replace e : s.k = k := by rw [e]
  clear hs
  induction T generalizing s with
  | ret x => exact Rat.le_refl
  | coin d c ih => exact E_le_const _ Rat.le_refl fun b hb => ih b s (hT b hb) e
  | ask q c ih =>
    refine E_le_const _ Rat.le_refl fun r hr => ?_
    subst e
    rw [if_neg fun ⟨a, e, x, y⟩ => y (h _ _ hk (hT.1 a e x))]
    have z : r.2.k = s.k ∧ ∀ p', r.1 = .inl (.key (some p')) → p' = F.pub s.k := by
      rcases q with q | q <;> obtain ⟨r', hq, rfl⟩ := supp_map hr <;> have hr := hq
      · cases q
        · obtain ⟨_, _, rfl⟩ := supp_map hr; exact ⟨rfl, nofun⟩
        · cases supp_pure hr; exact ⟨rfl, nofun⟩
        · cases supp_pure hr
          refine ⟨rfl, fun p' e => ?_⟩
          simp only [Sum.inl.injEq, SB.key.injEq] at e
          split at e <;> cases e; rfl
      · refine ⟨?_, nofun⟩
        cases q with
        | hash x => obtain ⟨_, _, rfl⟩ := supp_map hr; rfl
        | pre j =>
          simp only [preRes] at hr
          split at hr
          · obtain ⟨_, _, rfl⟩ := supp_map hr; rfl
          · obtain ⟨_, hr, _⟩ := hr; cases hr
        | fin j m =>
          simp only [preRes] at hr
          split at hr
          · split at hr
            · obtain ⟨_, _, rfl⟩ := supp_map hr; rfl
            · obtain ⟨_, hr, _⟩ := hr; cases hr
          · obtain ⟨_, hr, _⟩ := hr; cases hr
        | _ => cases supp_pure hr; rfl
    exact ih r.1 r.2 (hT.2 _ z.2) z.1
end Frm.Pre
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb In X O Out HX HY α : Type} (N : Gev X Pb In O Out HX HY)
  (who : Pb → Option (List Pt)) (o0 : O) (P : Pol Pt) (mk : List Pt → Pb) (n : Nat) {uY : List HY} {ε δ : Rat}
/-- **Honestly generated inputs, under any guard**: if the inputs in U (pub k) are good for k and T has honest parties approve
only inputs in U p for the key p that it reads at the parties, no term is added. -/
theorem Gev.within (hε : 0 ≤ ε) (h : N.Flood ε) (hY : uY ≠ []) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : B.Reads) {A C : Type}
    {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A C} {σ} (hR : Realizes δ R σ ((box B).on (N.src mk n)))
    (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) {U : Pb → In → Prop} (hU : ∀ k m, N.gen.Supp k → U (N.pub k) m → N.good k m)
    (T : Prog _ _ α) (hT : ∀ k, N.gen.Supp k → Within P (U (N.pub k)) (N.pub k) T) :
    Close (δ + n * ε) (T.out (scheme (N.prg who o0) P uY R).sys)
      ((inside (N.prg who o0) P B mk some n N.sim σ T).out (N.alg.res P true uY).sys) :=
  (N.approved who o0 P mk n hε h hY B hc hB hR hP T).mono (by
    unfold inside
    rw [offside_within P N.alg true uY N.good hU fun k hk => ((hT k hk).absorb _).absorb _, Rat.add_zero]; exact Rat.le_refl)
/-- The same for the ideal execution. -/
theorem Gev.within_ideal (hε : 0 ≤ ε) (h : N.Flood ε) (hY : uY ≠ []) (x0 : X) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false)
    {U : Pb → In → Prop} (hU : ∀ k m, N.gen.Supp k → U (N.pub k) m → N.good k m)
    (T : Prog _ _ α) (hT : ∀ k, N.gen.Supp k → Within P (U (N.pub k)) (N.pub k) T) :
    Close (n * ε) (T.out (ideal (N.prg who o0) P x0 uY (N.src mk n)).sys)
      (((simStd (N.prg who o0) P mk some n N.sim).absorb T).out (N.alg.res P true uY).sys) :=
  (sim_but (Γ := N.prg who o0) (F := N.alg) P x0 n hY hε (N.shape who o0) (N.outSimBut hε h (fun _ _ z => z) who o0 mk uY) T).mono (by
    have := strays_le_offside N.alg P true uY hP N.good ((simStd (N.prg who o0) P mk some n N.sim).absorb T)
    rw [offside_within P N.alg true uY N.good hU fun k hk => (hT k hk).absorb _] at this
    exact Rat.le_trans (Rat.add_le_add_left.2 this) (le_of_eq' (Rat.add_zero _)))
/-- Make a noise record for the one party, bind the slot to m and open it. -/
def openOne (m : In) : Prog (EA Unit In Nat ⊕ (SA Unit ⊕ HX)) (EC Unit Pb In O ⊕ ((Pb ⊕ Bool) ⊕ HY)) (Option O) :=
  .ask (.inr (.inl (.new 0 [()]))) fun _ => .ask (.inr (.inl (.hand 0 ()))) fun _ =>
  .ask (.inl (.hold () 0)) fun _ => .ask (.inl (.hold () 1)) fun _ => .ask (.inl (.bind 0 m)) fun _ =>
  .ask (.inl (.opn 0 m)) fun a => match a with | .inl (.val o) => .ret o | _ => .ret none
/-- **A sender gets its input opened** in the ideal execution with one honest party and a guard that accepts. -/
theorem Gev.send_opens (hg : ∀ p m, N.guard p m = .ret true) {who} {mk : List Unit → Pb} (hw : who (mk [()]) = some [()]) (x0)
    (enc : Pb → Dist In) (G : Option O → Rat) :
    ((send (call (.inr (.inl (.give ())))) () enc [()] fun m => inR (openOne m)).out
      (ideal (N.prg who o0) ⟨fun _ => false, (· = [()])⟩ x0 uY (N.src mk 1)).sys).E G =
      N.gen.E fun k => (enc (N.pub k)).E fun m => N.noise.E fun x => G (some (N.opn m k x)) := by
  have sg (m : In) : (⟨fun _ => false, (· = [()])⟩ : Pol Unit).Signed true [((), m, none)] m :=
    ⟨[()], rfl, fun _ _ _ => .inl List.mem_cons_self⟩
  simp only [E_out, send, openOne, call, inR, Prog.map, Prog.bind, List.foldr]
  simp [E_ask, E_coin, E_ret, E_run_map, E_run_bind, call, inR, inL, ideal, exec, Gev.src, stdSrc, E_map, E_bind, E_pure,
    read1, wrap, oracle, put, pubs, Gev.prg, Prg.name, ESt.Ready, hw, hg, sg, hbind, HP.prog, Cache.val, Cache.keep]

end Frm.Ev
namespace Frm.Ev
open Skel Skel.Dist Comp Classical Frm.Std Lean.Grind
open Frm.Key (sub)
attribute [local instance] Ring.intCast
variable {Pt Pb Pr M HX HY : Type}

section regev
variable {q t : Nat} [NeZero q] [NeZero t] (Δ : Nat) {l k m : Nat} (A : Fin m → Fin l → Fin q)
/-- The public key of Regev's encryption. -/
def regevPub (Pt : Type) (s : Fin (l + m) → Fin q) : (Fin m → Fin q) ⊕ List Pt := .inl fun i => inner (A i) s + s (i.natAdd l)
/-- Encryptions under a public key, k at a time: sums of at most m samples, plus the scaled plaintext. -/
def RegevCt (t : Nat) (p : (Fin m → Fin q) ⊕ List Pt) (c : (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr) : Prop :=
  ∃ (y : Fin m → Fin q) (I : Fin k → List (Fin m)) (μ : Fin k → Fin t), p = .inl y ∧ (∀ r, (I r).length ≤ m) ∧
    c.1 = (fun r j => Lss.ksum (I r) (A · j)) ∧ c.2.1 = fun r => Lss.ksum (I r) y + scale q Δ (μ r)
theorem regevCt_good {B η : Nat} {lo gen} {guard : _ → _ × _ × Pr → HP HX HY Bool} (hq : t * Δ ≤ q) (hr : 2 * (m * η) < Δ)
    (hg : ∀ s, gen.Supp s → ∀ i : Fin m, ∃ z : Int, z.natAbs ≤ η ∧ s (i.natAdd l) = (z : Fin q)) :
    let N := (rows q t Δ l m k B (m * η) lo gen (regevPub A Pt) guard).gev (Fin q)
    ∀ s c, N.gen.Supp s → RegevCt Δ A t (N.pub s) c → N.good s c := by
  rintro N s ⟨c1, c2, π⟩ hs ⟨y, I, μ, e, hI, rfl, rfl⟩
  obtain ⟨s', hs', rfl⟩ := supp_map hs
  cases e
  exact (regev_good hq hr A (hg s' hs') I hI μ π _).1
/-- Encryption with sample lists and plaintexts drawn from d. -/
def regevEnc (d : Dist (Fin k → List (Fin m) × Fin t)) (π : Pr) :
    (Fin m → Fin q) ⊕ List Pt → Dist ((Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr)
  | .inl y => d.map fun z => (fun r j => Lss.ksum (z r).1 (A · j), fun r => Lss.ksum (z r).1 y + scale q Δ (z r).2, π)
  | .inr _ => .zero
/-- **A sender of such encryptions meets the premise**, whatever the adversary calls before and after. -/
theorem regev_send {A' C' α β : Type} {d : Dist (Fin k → List (Fin m) × Fin t)} (hd : ∀ z, d.Supp z → ∀ r, (z r).1.length ≤ m) (π : Pr)
    (P : Pol Pt) (pre : Prog A' C' β) (i L) (post : _ → Prog A' C' α) (p : (Fin m → Fin q) ⊕ List Pt) :
    Within (HX := HX) (HY := HY) P (RegevCt Δ A t p) p (send pre i (regevEnc Δ A d π) L fun c => inR (post c)) := by
  have h := within_send (α := α) (HX := HX) (HY := HY) P (U := RegevCt Δ A t) (enc := regevEnc (Pt := Pt) Δ A d π) (fun p c h => by
    cases p with
    | inl y => obtain ⟨z, hz, rfl⟩ := supp_map h; exact ⟨y, fun r => (z r).1, fun r => (z r).2, rfl, hd z hz, rfl, rfl⟩
    | inr _ => obtain ⟨_, h, _⟩ := h; cases h) pre i L p
  exact h.1 _ fun c => h.2 _
end regev

/-- **Regev's encryption at the parameters of rows_numbers**, with m samples of error at most η, m η = 2^30 and each scale
with 2^31 < Δ ≤ q / t. With the guard that checks coins and plaintext the error is 2^(−50). With any guard it is 2^(−50) against
each distinguisher that has honest parties approve only encryptions under the key that it reads at the parties. -/
theorem regev_numbers {Δ l m η : Nat} (hm : m * η = 2 ^ 30) (hq : 2 ^ 15 * Δ ≤ 2 ^ 127 - 1) (hΔ : 2 ^ 31 < Δ)
    (A : Fin m → Fin l → Fin (2 ^ 127 - 1)) {gen : Dist (Fin (l + m) → Fin (2 ^ 127 - 1))}
    (hg : ∀ s, gen.Supp s → ∀ i : Fin m, ∃ z : Int, z.natAbs ≤ η ∧ s (i.natAdd l) = (z : Fin (2 ^ 127 - 1)))
    (who : (Fin m → Fin (2 ^ 127 - 1)) ⊕ List Pt → Option (List Pt)) (P : Pol Pt) {uY : List HY} (hY : uY ≠ []) (o0 x0) :
    (let N := (regev (t := 2 ^ 15) Δ l (2 ^ 10) m (2 ^ 110) η (-2 ^ 109) A gen Pt HX HY).gev (Fin (2 ^ 127 - 1));
      Realizes (1 / 2 ^ 50) (ideal (N.prg who o0) P x0 uY (N.src .inr (2 ^ 20))) (simStd (N.prg who o0) P .inr some (2 ^ 20) N.sim)
        (N.alg.res P true uY)) ∧
    ∀ guard : _ → _ × _ × Pr → HP HX HY Bool,
      let N := (rows (2 ^ 127 - 1) (2 ^ 15) Δ l m (2 ^ 10) (2 ^ 110) (m * η) (-2 ^ 109) gen (regevPub A Pt) guard).gev (Fin (2 ^ 127 - 1))
      (∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) → ∀ (α : Type) (T : Prog _ _ α), (∀ p, Within P (RegevCt Δ A (2 ^ 15) p) p T) →
      Close (1 / 2 ^ 50) (T.out (ideal (N.prg who o0) P x0 uY (N.src .inr (2 ^ 20))).sys)
        (((simStd (N.prg who o0) P .inr some (2 ^ 20) N.sim).absorb T).out (N.alg.res P true uY).sys) := by
  have hr : 2 * (m * η) < Δ := by rw [hm]; exact hΔ
  have num : ((2 ^ 20 : Nat) : Rat) * (((2 ^ 10 : Nat) : Rat) * (((2 ^ 30 : Nat) : Rat) / ((2 ^ 110 : Nat) : Rat))) ≤ 1 / 2 ^ 50 := by
    decide +kernel
  refine ⟨(rows_realizes who P .inr (2 ^ 20) hY o0 x0 (regev_sound _ _ _ _ _ _ _ A gen hq hr hg)).mono ?_, fun guard => ?_⟩
  · rw [hm]; exact num
  intro N hP α T hT
  refine (N.within_ideal who o0 P .inr (2 ^ 20) (Lat.err_nn _) (Lat.flood _ _) hY x0 hP
    (regevCt_good _ A hq hr hg) T fun _ _ => hT _).mono ?_
  simp only [Lat.err, rows, List.length_map, List.length_finRange, hm]
  exact num

section ring
variable {K : Type} [CommRing K] {x : K} {d l m B η : Nat} {lo : Int} {gen : Dist (Fin (l + m) → K)} {enc : M → K} {dec : K → M}
theorem small_mono {a b : Nat} (h : a ≤ b) {bs : List K} {e : K} (he : Small K a bs e) : Small K b bs e := by
  induction bs generalizing e with
  | nil => exact he
  | cons β bs ih => obtain ⟨z, e', hz, h', rfl⟩ := he; exact ⟨z, e', Nat.le_trans hz h, ih h', rfl⟩
theorem small_ksum {ι : Type} {bs : List K} (I : List ι) {e : ι → K} (h : ∀ i, Small K η bs (e i)) :
    Small K (I.length * η) bs (Lss.ksum I e) := by
  induction I with
  | nil =>
    show Small K _ bs 0
    clear h
    induction bs with
    | nil => rfl
    | cons β bs ih => exact ⟨0, 0, Nat.zero_le _, ih, by show (0 : K) = ((0 : Int) : K) * β + 0; rw [Ring.intCast_zero]; grind⟩
  | cons i I ih => rw [List.length_cons, Nat.succ_mul, Nat.add_comm]; exact small_add (h i) ih
/-- **Sums of module samples are good**: a sum of at most m samples with errors of size at most η, plus the encoded plaintext,
if dec removes errors up to m η. -/
theorem ring_good {pub : _ → Pb} {guard : Pb → _ × _ × Pr → HP HX HY Bool} (A : Fin m → Fin l → K) {s : Fin (l + m) → K} :
    let L := ring x d l m B (m * η) lo gen pub enc dec guard
    L.Decodes K (m * η) → (∀ i : Fin m, Small K η L.bs (s (i.natAdd l))) → ∀ I : List (Fin m), I.length ≤ m → ∀ μ π o,
      let c := (fun j => Lss.ksum I (A · j), Lss.ksum I (fun i => inner (A i) s + s (i.natAdd l)) + enc μ, π)
      (L.gev K).good (s, o) c ∧ (L.gev K).val c (s, o) = μ := by
  intro L hd hs I hI μ π o c
  have he := small_mono (Nat.mul_le_mul_right η hI) (small_ksum I hs)
  have e : sub K c.2.1 (L.app c.1 s) = enc μ + Lss.ksum I fun i => s (i.natAdd l) := by
    show _ + _ + -1 * inner _ s = _
    rw [inner_ksum, ksum_add']; grind
  have v : L.dec (sub K c.2.1 (L.app c.1 s)) = μ := by rw [e]; exact hd μ _ he
  exact ⟨⟨_, he, by rw [v]; exact e⟩, v⟩
end ring

end Frm.Ev
