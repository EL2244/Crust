import Frm.SumCost
import Frm.SigFit
import Frm.GatFin
import Frm.DlGate
import Frm.DlInst
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)

section recode
variable {Pt Pb In Sl X O O' HX HY A C : Type}
def decode (π : O' → O) : IC Pt Pb In O' HY C → IC Pt Pb In O HY C
  | .inl (.appr l) => .inl (.appr l) | .inl (.pub o) => .inl (.pub o) | .inl (.bit b) => .inl (.bit b)
  | .inl (.val o) => .inl (.val (o.map π)) | .inr y => .inr y
/-- Pass every call, and apply π to each opened value. -/
def simCode (π : O' → O) : Simu (IA Pt In Sl HX A) (IC Pt Pb In O HY C) (IA Pt In Sl HX A) (IC Pt Pb In O' HY C) :=
  ⟨Unit, (), fun _ q => (call q).map fun a => (decode π a, ())⟩
noncomputable def codeSt (e : O → O') (s : ESt Pt Pb In Sl X O) : ESt Pt Pb In Sl X O' :=
  ⟨s.c, s.appr, s.held, fun n => (s.ph n).map fun z => (z.1, z.2.map e)⟩
/-- The ideal execution of a program realizes that of the program that writes its values in another form. -/
theorem recode {Γ : Prg Pt Pb In Sl X O HX HY} {Γ' : Prg Pt Pb In Sl X O' HX HY} (e : O → O') (π : O' → O) (hπ : ∀ v, π (e v) = v)
    (h1 : Γ'.once = Γ.once) (hG : Γ'.G = Γ.G) (hW : Γ'.W = Γ.W)
    (hn : ∀ a p m vs, (Γ'.next a p m (vs.map e)).prog = (Γ.next a p m vs).prog.map (Option.map fun φ v => e (φ v)))
    (P : Pol Pt) (x0 : X) (uY : List HY) (S : Src Pt Pb X A C) :
    Realizes 0 (ideal Γ P x0 uY S) (simCode π) (ideal Γ' P x0 uY S) := by
  have nm : ∀ a m, Γ'.name a m = Γ.name a m := fun a m => by simp only [Prg.name, h1]
  have pt : ∀ (s : ESt Pt Pb In Sl X O) n z, put (codeSt e s).ph n (some (z.1, z.2.map e)) = (codeSt e { s with ph := put s.ph n (some z) }).ph :=
    fun s n z => funext fun k => by simp only [codeSt, put]; split <;> rfl
  have hon : ∀ (s : ESt Pt Pb In Sl X O) (σ : S.σ) τ q G, (idH S uY Γ' P x0 (codeSt e s, (σ, τ)) q).E G =
      (idH S uY Γ P x0 (s, (σ, τ)) q).E fun r => G (r.1, (codeSt e r.2.1, r.2.2)) := fun s σ τ q G => by
    cases q with
    | hash x => rw [idH_hash, idH_hash]
    | approve x => rw [idH_appr, idH_appr]; rfl
    | key i => rw [idH_key, idH_key]; rfl
  have adv : ∀ (s : ESt Pt Pb In Sl X O) (σ : S.σ) τ q (G : IC Pt Pb In O HY C × _ → Rat),
      (idl S uY Γ' P x0 (codeSt e s, (σ, τ)) q).E (fun r => G (decode π r.1, r.2)) =
      (idl S uY Γ P x0 (s, (σ, τ)) q).E fun r => G (r.1, (codeSt e r.2.1, r.2.2)) := fun s σ τ q G => by
    rcases q with q | q
    · cases q with
      | appr => simp only [idl_net, exN, exec, E_ret]; rfl
      | hold i g => rw [idl_hold, idl_hold]; rfl
      | bind a m =>
        have : ((codeSt e s).ph (Γ.name a m) = none ∧ (codeSt e s).Ready Γ' P a m) ↔ (s.ph (Γ.name a m) = none ∧ s.Ready Γ P a m) := by
          unfold ESt.Ready; simp only [codeSt, h1, hG, hW, Option.map_eq_none_iff]
        simp only [idl_net, exN, exec, nm, this]; split
        · simp only [E_ret]; rw [show some (m, ([] : List O')) = some ((m, ([] : List O)).1, (m, ([] : List O)).2.map e) from rfl, pt]; rfl
        · simp only [E_ret]; rfl
      | opn a m =>
        simp only [idl_net, exN, exec, nm, hG, show (codeSt e s).c = s.c from rfl,
          show (codeSt e s).ph (Γ.name a m) = (s.ph (Γ.name a m)).map fun z => (z.1, z.2.map e) from rfl]
        rcases s.ph (Γ.name a m) with _ | ⟨m', vs⟩
        · simp only [Option.map_none, E_ret]; rfl
        · cases pubs s.c (Γ.G a) with
          | none => simp only [Option.map_some, E_ret]; rfl
          | some p =>
            simp only [Option.map_some, E_run_map, E_lowR, hn]
            refine E_congr _ fun ⟨o, τ'⟩ => ?_
            cases o with
            | none => rfl
            | some φ =>
              have := pt s (Γ.name a m) (m', vs ++ [φ (s.c.val x0)])
              simp only [List.map_append, List.map_cons, List.map_nil] at this
              simp only [Option.map_some, decode, hπ, this]; rfl
    · rw [idl_low, idl_low]; rfl
  refine Le.of_map (R := ideal Γ P x0 uY S) (R' := (simCode π).on (ideal Γ' P x0 uY S)) (fun s => ((), (codeSt e s.1, s.2)))
    (fun G => ?_) (fun ⟨s, σ, τ⟩ q G => ?_) fun ⟨s, σ, τ⟩ q G => ?_
  · refine (E_map _ _ _).trans ((E_map _ _ _).trans (Eq.trans ?_ (E_map _ (S.par (oracle uY)).init _).symm)); rfl
  · exact (E_map _ _ _).trans (hon s σ τ q _)
  · exact (E_wrap (simCode π).step (idl S uY Γ' P x0) _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
      (adv s σ τ q fun r => G (r.1, ((), r.2)))))
end recode

theorem budget_add {Q Y α : Type} {c c' : Q → Nat} {T : Prog Q Y α} {n n' : Nat} (h : Budget c T n) (h' : Budget c' T n') :
    Budget (fun q => c q + c' q) T (n + n') := by
  induction T generalizing n n' with
  | ret x => trivial
  | ask q k ih =>
    have := h.1; have := h'.1
    exact ⟨by dsimp only; omega, fun a => (ih a (h.2 a) (h'.2 a)).mono (by dsimp only; omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) (h' b hb)

open Frm.Sig
section seed
variable {K X Y In HX HY Pt A C : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- The program seeded with its opened values in the module X of keys and nonces: the seed, then k + seed + c x. -/
noncomputable def seedPrg : Prg Pt (Pub Pt Y) In Nat X X HX HY where
  once := true
  G := (seeded (Pt := Pt) S).G
  W := (seeded S).W
  next a p m vs := match p, vs with
    | [.key _, _, _], [] => .ret (some fun v => v (2 * a + 2))
    | [.key y, .slot _ (some r), _], [d] => .ask (S.enc y (r + S.φ d) m) fun h =>
        .ret (some fun v => v (2 * a + 1) + v (2 * a + 2) + smul (S.chal h) (v 0))
    | _, _ => .ret none
  o0 := 0
theorem seed_code (P : Pol Pt) (uY : List HY) (n : Nat) :
    Realizes 0 (ideal (seedPrg S) P 0 uY (src S even n)) (simCode Prod.snd) (Sig.idl S (seeded S) P uY even n) :=
  recode (Γ := seedPrg S) (Γ' := seeded S) (fun v => (0, v)) Prod.snd (fun _ => rfl) rfl rfl rfl (fun a p m vs => by
    rcases p with _ | ⟨_ | _, _ | ⟨_ | ⟨_, _ | _⟩, _ | ⟨_, _ | _⟩⟩⟩ <;> rcases vs with _ | ⟨_, _ | _⟩ <;> rfl) P 0 uY _
theorem seed_calls : (seedPrg (Pt := Pt) S).Calls 1 := fun a p m vs => by
  simp only [seedPrg]; split
  · trivial
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · trivial
theorem seed_lin {a p m vs φ} (h : Yields ((seedPrg (Pt := Pt) S).next a p m vs) (some φ)) :
    Lin K [0, 2 * a + 1, 2 * a + 2] φ ∧ vs.length ≤ 1 := by
  simp only [seedPrg] at h; split at h
  · cases h; exact ⟨⟨fun _ _ _ => rfl, fun _ _ e => e _ (by simp)⟩, Nat.zero_le _⟩
  · cases h with | ask y h =>
    cases h
    exact ⟨⟨fun u v r => congrArg Prod.snd ((lin_resp' (Y := Y) a (S.chal y)).lin u v r),
      fun u v e => congrArg Prod.snd ((lin_resp' (Y := Y) a (S.chal y)).reads u v e)⟩, Nat.le_refl _⟩
  · cases h

/-- Calls of H and activations of parties; activations alone. -/
def sH {N : Type} : SH Pt In HX ⊕ (N ⊕ (A ⊕ HX)) → Nat
  | .inl (.hash _) => 1 | .inr (.inr (.inr _)) => 1 | .inr (.inl _) => 1 | _ => 0
def sA {N : Type} : SH Pt In HX ⊕ (N ⊕ (A ⊕ HX)) → Nat | .inr (.inl _) => 1 | _ => 0
/-- The key-only forger: T with the simulators of the layer and of conditional release, inside the forger of seeded_ko. -/
noncomputable def seedKo (P : Pol Pt) (B : BoxPar Pt X X) (Q' : GReq Pt (Lab Nat In) X X → Prop) (uY : List HY) (n : Nat)
    (σ : Simu A C _ _) (T : Prog (SH Pt In HX ⊕ ((Pt × Act Nat In X) ⊕ (A ⊕ HX))) (SB (Pub Pt Y) HY ⊕ (Unit ⊕ (C ⊕ HY))) (Pt × In × Y × X)) :=
  toKo S P uY n ((simCode Prod.snd).absorb ((simAll (seedPrg S) first P B Q' (.pure 0) σ).absorb T))
/-- **Public presignatures, the seed as a sum, the response under the claim on the seed**, with no echo, on any MPC layer for
F_sum. q counts calls of H and activations, a counts activations. -/
theorem seed_gated (P : Pol Pt) (B : BoxPar Pt X X) (hc : B.cor = P.cor) (hB : Reads B) (h0 : B.x0 = 0)
    (Q' : GReq Pt (Lab Nat In) X X → Prop) (n : Nat) {uY : List HY} (hY : uY ≠ []) {δ pr : Rat} (F : S.Fit pr)
    {R : Res (GH Pt (Lab Nat In) X X) (BB (Pub Pt Y) X) A C} {σ} (h : Realizes δ R σ ((gbox B Q').on (src S even n))) (T) {q a : Nat}
    (bH : Budget sH T q) (bA : Budget sA T a) :
    forge P true S.vf (schemeS (seedPrg S) first P uY R) T ≤
      ko S uY (seedKo S P B Q' uY n σ T) + (a * (q + a + 1 + a) : Nat) * pr + δ := by
  have e := gated_plain (seedPrg S) first P rfl (fun _ _ _ _ _ y => (seed_lin S y).1.reads) B hc hB Q' uY (.pure 0)
    (fun n hn => by unfold first; rw [if_neg (by omega)]; exact fun z => nomatch z) h
  rw [h0] at e
  have m := Ev.forge_mono P true S.vf e T
  rw [Ev.forge_absorb] at m
  have m' := Ev.forge_mono P true S.vf (seed_code S P uY n) ((simAll (seedPrg S) first P B Q' (.pure 0) σ).absorb T)
  rw [Ev.forge_absorb] at m'
  have pass : ∀ (c : Qy Pt In HX → Nat) {U : Prog (Qy Pt In HX) (SB (Pub Pt Y) HY ⊕ _) (Pt × In × Y × X)} {k}, Budget c U k →
      Budget c ((simCode (Pb := Pub Pt Y) (HY := HY) (C := Option Y) (Prod.snd : Y × X → X)).absorb U) k := fun c _ _ b =>
    Simu.Cost.absorb (fun _ x => budget_map (budget_call _ x) _) (fun _ => Nat.le_refl _) b
  have b1 := simAll_budget (C := Option Y) first 1 0 0 P B Q' (seed_calls S) (.pure 0) σ (fun x => cH (Pt := Pt) (.inl x)) (T := T) (n := q + a) (by
    have := budget_add bH bA
    refine (congrArg (Budget · T _) (funext fun x => ?_)).mp this
    rcases x with (_ | _ | _) | _ | _ | _ <;> rfl)
  have b2 := simAll_budget (C := Option Y) first 0 0 1 P B Q' (seed_calls S) (.pure 0) σ (fun _ => 0) (T := T) (n := a) (by
    refine (congrArg (Budget · T _) (funext fun x => ?_)).mp bA
    rcases x with _ | _ | _ | _ <;> rfl)
  have k := seeded_ko (P := P) (n := n) F hY _
    (pass cH ((congrArg (Budget · _ _) (funext fun x => by rcases x with _ | (_ | _ | _ | _) | _ | _ <;> rfl)).mp b1))
    (pass cS ((congrArg (Budget · _ _) (funext fun x => by rcases x with _ | (_ | _ | _ | _) | _ | _ <;> rfl)).mp b2))
  unfold seedKo
  grind
end seed

section layer
open Frm.Lss
variable {K Y In HX HY Pt : Type} [Field K] [Mod K Y] (S : Sigma K K Y In HX HY) (P : Pol Pt) (n deg : Nat) (pt inv : Pt → K)
  (bad : List Pt) (set : Nat → List Pt) {D : Dist (Covers K (n + 1) 1)} (hD : Flat K D) (d : Dist K) (u : List (K × (Fin 1 → K)))
/-- Linear maps, and no openings. -/
def seedBox : BoxPar Pt K K := ⟨P.cor, fun _ => False, Lin K, 0⟩
/-- The mask of slot a is in the record of its seed. -/
def seedRec (x : GReq Pt (Lab Nat In) K K) : Nat := 2 * x.r.lab.1 + 2
def seedSets : GReq Pt (Lab Nat In) K K → Prop := GateSets (finCover hD d) seedRec (fun _ => 0) (fun _ => deg) set
abbrev seedSh : Par Pt Pt K := shamir (fun _ => 0) (fun _ => deg) pt inv fun _ => bad
noncomputable def seedBorn := Dl.maskBorn (src (Pt := Pt) S even n) (Dl.sigBorn S even n) D fun w g x => (x, (finCover hD d).cov w g)
/-- The layer: a dealer of uniform Shamir sharings of key, nonces, seeds and masks, pads, and one message for each request. -/
noncomputable def seedLayer := gateEngineAll (finCover hD d) seedRec (seedSh deg pt inv bad) (coM (seedSh deg pt inv bad)) (seedBox P)
  (seedSets (In := In) n deg set hD d) (Dl.dealerG (seedSh deg pt inv bad) P.cor (coins K (unif u) deg) (seedBorn S n hD d))
noncomputable def seedSim := ((quadShift K P.cor _ _).right _ _).comp
  (((((Dl.simG Pt P.cor (coins K (unif u) deg) (Dl.sigBorn (Pt := Pt) S even n).born).left _ _).right _ _).right _ _).comp
    (((quadSim (seedSh deg pt inv bad) (locP (seedSh deg pt inv bad) (coM (seedSh deg pt inv bad))) P.cor d _ _).right _ _).comp
      (covSim (L := Lab Nat In) (finCover hD d) seedRec P.cor _ _)))
variable {pt inv bad d u}
theorem seed_layer (hi : ∀ i, inv i * pt i = 1) (hu : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (few : bad.length ≤ deg)
    (hc : ∀ j, P.cor j = true → j ∈ bad) (hd : Flat K d) (hn : u.Nodup) (hm : ∀ x, x ∈ u) :
    Realizes 0 (seedLayer S P n deg pt inv bad set hD d u) (seedSim S P n deg pt inv bad hD d u)
      ((gbox (seedBox P) (seedSets n deg set hD d)).on (src S even n)) :=
  (((quadAll_realizes_quad _ _ _ d _).under _).trans (Dl.gate_dealt (finCover hD d) seedRec (seedSh deg pt inv bad) _ (seedBox P) _
    hD.mass hd (fun _ h => h) (fun _ _ h => h) (shamir_hides hi (fun _ => few) hc) (finCover_bilinear hD d)
    (fun _ q g => ⟨(q.2.2 g).1, (q.2.2 g).2.1, fun _ q' g' e => by rw [(q'.2.2 g').2.2, e, (q.2.2 g).2.2]⟩)
    (shamir_mult (fun i j x _ => hu i j x) fun _ q => ⟨q.1, q.2.1⟩) (fun _ => rfl) hn hm _ (Dl.sigBorn S even n))).mono
    (le_of_eq' (Rat.add_zero 0))
/-- **Schnorr signatures with a seed in two rounds**, on dealt Shamir shares of degree deg with at most deg corrupt parties,
fixed sets of 2 deg + 1, pads and one mask for each presignature: a forgery is a key-only forgery, up to a (q + 2 a + 1) p. -/
theorem seed_shamir (hi : ∀ i, inv i * pt i = 1) (hu : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (few : bad.length ≤ deg)
    (hc : ∀ j, P.cor j = true → j ∈ bad) (hd : Flat K d) (hn : u.Nodup) (hm : ∀ x, x ∈ u) {uY : List HY} (hY : uY ≠ []) {pr : Rat}
    (F : S.Fit pr) (T) {q a : Nat} (bH : Budget sH T q) (bA : Budget sA T a) :
    forge P true S.vf (schemeS (seedPrg S) first P uY (seedLayer S P n deg pt inv bad set hD d u)) T ≤
      ko S uY (seedKo S P (seedBox P) (seedSets n deg set hD d) uY n (seedSim S P n deg pt inv bad hD d u) T) +
        (a * (q + a + 1 + a) : Nat) * pr :=
  Rat.le_trans (seed_gated S P (seedBox P) rfl (fun _ _ h => h.reads) rfl _ n hY F (seed_layer S P n deg set hD hi hu few hc hd hn hm)
    T bH bA) (le_of_eq' (Rat.add_zero _))
end layer

section schnorr
open Arith
def consF {α : Type} {n : Nat} (z : α × (Fin n → α)) : Fin (n + 1) → α := fun i => Fin.cases z.1 z.2 i
/-- All functions on Fin n with values in a finite type. -/
@[reducible] def finFun (α : Type) [FinT α] : ∀ n, FinT (Fin n → α)
  | 0 => ⟨[Fin.elim0], by simp, fun _ => List.mem_singleton.2 (funext fun i => i.elim0)⟩
  | n + 1 => letI := finFun α n
    ⟨(univ (α × (Fin n → α))).map consF, nodup_map_of_injOn _ nodup_univ fun a _ b _ e =>
        Prod.ext (congrFun e 0) (funext fun i => congrFun e i.succ),
      fun f => List.mem_map.2 ⟨(f 0, fun i => f i.succ), mem_univ _, funext fun i => by cases i using Fin.cases <;> rfl⟩⟩
attribute [local instance] finFun
variable {K Y In HX HY Pt : Type} [Field K] [FinT K] [Mod K Y]
theorem flat_masks (n : Nat) : Flat K (unif (univ (Covers K (n + 1) 1))) := flat_unif _ nodup_univ mem_univ
/-- **The same over any finite field**, with all coins uniform: distinct non-zero points, a generator g, and p = 1 / |K|. -/
theorem schnorr_gated (gen : Dist K) (chal : HY → K) (g : Y) (enc : Y → Y → In → HX) (hg : ∀ a b : K, smul a g = smul b g → a = b)
    (he : ∀ y r r' m m', enc y r m = enc y r' m' → r = r' ∧ m = m') (P : Pol Pt) (n deg : Nat) {pt : Pt → K} (h0 : ∀ i, pt i ≠ 0)
    (h1 : ∀ i j, i ≠ j → pt i ≠ pt j) {bad : List Pt} (few : bad.length ≤ deg) (hc : ∀ j, P.cor j = true → j ∈ bad)
    (set : Nat → List Pt) {uY : List HY} (hY : uY ≠ []) (T) {q a : Nat} (bH : Budget sH T q) (bA : Budget sA T a) :
    let S := schnorr gen (univ K) chal g enc
    forge P true S.vf (schemeS (seedPrg S) first P uY
        (seedLayer S P n deg pt (fun i => (pt i)⁻¹) bad set (flat_masks n) (unif (univ K)) (univ _))) T ≤
      ko S uY (seedKo S P (seedBox P) (seedSets n deg set (flat_masks n) (unif (univ K))) uY n
        (seedSim S P n deg pt (fun i => (pt i)⁻¹) bad (flat_masks n) (unif (univ K)) (univ _)) T) +
        (a * (q + a + 1 + a) : Nat) * (card K : Rat)⁻¹ :=
  seed_shamir _ P n deg set _ (fun i => by have := h0 i; grind) (fun i j h => ⟨(pt i - pt j)⁻¹, by have := h1 i j h; grind⟩) few hc
    (flat_unif _ nodup_univ mem_univ) nodup_univ mem_univ hY (fit_all (schnorr gen (univ K) chal g enc) nodup_univ mem_univ hg he) T bH bA
end schnorr

end Frm.Sum
