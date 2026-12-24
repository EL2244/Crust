import Frm.ConNetMain
import Frm.ConRunsNet
import Frm.PreDef
import Frm.ConHide
import Frm.ConInstRuns
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (early : Bool) (P : Pol Pt) (Z : Shr Pt K) (uY : List HY) {D : Dist (Y × (Pt → X))} {DA' : Dist (Pt → X)}

/-- **Key by key.** The simulator of rounds_cr does not depend on the key and serves each key x. -/
theorem rounds_cr_key (hX : S.uX ≠ []) (hW : ∀ W, P.ok W → W.Nodup) (x : X)
    (hs : Splits P.cor D (linSplit (.pure x) S.φ Z.μ) DA' fun a j => a j) :
    Realizes 0 (rounds S early Z.lam P id uY (dealer (withImages S D) P.cor)) (simNetD S early P Z DA' id 0)
      (cr { S with gen := .pure x } P Z uY) :=
  rounds_cr { S with gen := .pure x } early P Z uY hX (E_pure _ _) hW hs
/-- **With proofs of knowledge, key by key.** The simulator of rounds_alg does not depend on the key and serves each key x. -/
theorem rounds_alg_key {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hZ : Z.Ok X P) (x : X)
    (hs : Splits P.cor D (linSplit (.pure x) S.φ Z.μ) DA' fun a j => a j) :
    Realizes 0 (rounds S early Z.lam P S.φ uY (dealer (withImages S D) P.cor))
      ((simNetD S early P Z DA' S.φ 0).comp ((simK S P Z).comp (simP S))) (((S.alg (Pt := Pt)).at x).res P true uY) :=
  rounds_alg { S with gen := .pure x } early P Z uY ⟨hS.ne, hS.shift, hS.spread, hS.inj⟩ hY (E_pure _ _) hZ hs

theorem simNetD_cost (f : V → Y) (v0 : V) (c : RA Pt In X V ⊕ (Empty ⊕ HX) → Nat) (n : SH Pt In HX ⊕ NetA Pt In V Y HX → Nat)
    (h0 : c (.inl .appr) = 0 ∧ c (.inl .pub) = 0 ∧ (∀ a, c (.inl (.name a)) = 0) ∧ ∀ i, c (.inl (.give i)) = 0)
    (h1 : ∀ j s, c (.inl (.begin j s)) = 0) (h2 : ∀ j s e, c (.inl (.list j s e)) = 0)
    (h3 : ∀ i s s', c (.inl (.reveal i s')) ≤ n (.inr (.inl (i, .opn s))))
    (h4 : ∀ i s s' B, c (.inl (.resp i s')) ≤ n (.inr (.inl (i, .resp s B))))
    (h5 : ∀ x, c (.inr (.inr x)) ≤ n (.inr (.inr (.inr (.inr (.inr x)))))) :
    (simNetD S early P Z DA' f v0).Cost (fun a => n (.inr a)) c :=
  (deal_cost P n).comp (rounds_cost S early P _ _ _ _ _ h0 h1 h2 h3 h4 h5)

theorem toKoO_budget {T : Prog (OQ Pt In Y HX) (OB Pt In X Y HY) (Pt × In × Y × X)} {q : Nat} (h : Budget oHash T q) (y : Y) :
    Budget (fun _ => 1) (toKoO S uY T y) q := by
  have a : ∀ (τ : Table HX HY) x, Budget (fun _ => 1) (hashO τ x) 1 := fun τ x => by
    unfold hashO; split
    · trivial
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  refine budget_map (Prog.Budget.via (fun t q => ?_) h _) _
  rcases q with (x | _ | _) | (x | _ | _ | _ | ⟨m, d⟩) <;> first | exact budget_map (a _ _) _ | exact True.intro | skip
  intro _ _ _ _; dsimp only; split
  · trivial
  · exact budget_fail _ _
/-- **The key-only forger of rounds_ko calls H at most qH times.** -/
theorem rounds_ko_budget {qH qS : Nat}
    {T : Prog (SH Pt In HX ⊕ NetA Pt In Y Y HX) (SB (Pub Pt Y) HY ⊕ NetC Pt In X Y HY) (Pt × In × Y × X)}
    (h1 : Budget nHash T qH) (h2 : Budget nOpen T qS) (y : Y) :
    Budget (fun _ => 1) (toKoO S uY ((simCr S P Z).absorb ((simNetD S early P Z DA' id 0).absorb T)) y) qH :=
  toKoO_budget S uY (simCr_budget (qS := qS)
    (Simu.Cost.absorb (c' := nHash) (simNetD_cost S early P Z _ _ _ _ ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ => Nat.le_refl _) fun _ => Nat.le_refl _)
      (fun x => by cases x <;> exact Nat.le_refl _) h1)
    (Simu.Cost.absorb (c' := nOpen) (simNetD_cost S early P Z _ _ _ _ ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩ (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.zero_le _) fun _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _) h2)).1 y

theorem simK_cost (c : OA Pt In X HX → Nat) (n : KA Pt In X X HX → Nat) (d : OA Pt In Y HX → Nat) (n' : RA Pt In X Y → Nat)
    (h0 : d .appr = 0 ∧ d .pub = 0 ∧ ∀ i, d (.give i) = 0)
    (h1 : ∀ i s m y, d (.sign m y) ≤ n' (.reveal i s)) (h2 : ∀ i s z, d (.hash z) ≤ n' (.resp i s))
    (hn : ∀ q, n' (img S q) ≤ n (.inl q)) (hz : ∀ z, d (.hash z) ≤ n (.inr (.inr z)))
    (hc : ∀ e q, Budget c (conv (Y := Y) (HY := HY) e () q) (d q)) : (simK S P Z).Cost n c := fun t q => by
  refine budget_map (Prog.Budget.via (fun _ => hc _) ?_ _) _
  rcases q with q | z | z
  · exact budget_map ((net_budget d n' h0 h1 h2 _ _).mono (hn q)) _
  · exact z.elim
  · exact ⟨hz z, fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
/-- **The EUF-CMA forger of rounds_shamir_cma calls H at most qH times and the signer at most qS times.** -/
theorem rounds_cma_budget {qH qS : Nat}
    {T : Prog (SH Pt In HX ⊕ NetA Pt In X Y HX) (SB (Pub Pt Y) HY ⊕ NetC Pt In X Y HY) (Pt × In × Y × X)}
    (h1 : Budget nHash T qH) (h2 : Budget nOpen T qS) (p : Pub Pt Y) :
    let B := Ev.toCma (((simNetD S early P Z DA' S.φ 0).comp ((simK S P Z).comp (simP S))).absorb T) p
    Budget (Sum.elim (fun _ => 1) fun _ => 0) B qH ∧ Budget (Sum.elim (fun _ => 0) fun _ => 1) B qS := by
  refine Ev.toCma_budget
    (Simu.Cost.absorb (c' := nHash) ((simNetD_cost S early P Z _ _
      (fun q => match q with | .inl (.resp _ _) => 1 | .inr (.inr _) => 1 | _ => 0) _ ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) (fun _ _ _ _ => Nat.le_refl _) fun _ => Nat.le_refl _).comp
      ((simK_cost S P Z (fun q => match q with | .hash _ => 1 | _ => 0) _ (fun q => oHash (.inr q)) (fun q => rHash (HX := HX) (.inr (.inl q)))
        ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ _ _ => Nat.zero_le _) (fun _ _ _ => Nat.le_refl _) (fun q => ?_) (fun _ => Nat.le_refl _)
        fun e q => ?_).comp fun _ q => ?_)) (fun x => by cases x <;> exact Nat.le_refl _) h1)
    (Simu.Cost.absorb (c' := nOpen) ((simNetD_cost S early P Z _ _
      (fun q => match q with | .inl (.reveal _ _) => 1 | _ => 0) _ ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.zero_le _) fun _ => Nat.zero_le _).comp
      ((simK_cost S P Z (fun q => match q with | .sign _ _ => 1 | _ => 0) _ (fun q => oSign (.inr q)) (fun q => rReveal (HX := HX) (.inr (.inl q)))
        ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.zero_le _) (fun q => ?_) (fun _ => Nat.zero_le _)
        fun e q => ?_).comp fun _ q => ?_)) (fun _ => Nat.zero_le _) h2) p
  all_goals cases q <;> first | exact Nat.le_refl _ | exact ⟨Nat.le_refl _, fun _ => trivial⟩

/-- A call on commitments to f v as a call on commitments to named values. -/
def asValue (f : V → Y) : SH Pt In HX ⊕ NetA Pt In V Y HX → SH Pt In HX ⊕ NetA Pt In Y Y HX
  | .inr (.inr (.inr (.inl c))) => .inr (.inr (.inr (.inl (c.1, f c.2))))
  | .inl q => .inl q | .inr (.inl q) => .inr (.inl q) | .inr (.inr (.inl q)) => .inr (.inr (.inl q))
  | .inr (.inr (.inr (.inr q))) => .inr (.inr (.inr (.inr q)))
def relabel {Q Q' A α : Type} (g : Q → Q') : Prog Q A α → Prog Q' A α
  | .ret x => .ret x
  | .ask q k => .ask (g q) fun a => relabel g (k a)
  | .coin d k => .coin d fun b => relabel g (k b)
theorem run_relabel {Q Q' A α σ : Type} (g : Q → Q') (st : Step σ Q' A) (T : Prog Q A α) (s : σ) :
    (relabel g T).run st s = T.run (fun s q => st s (g q)) s := by
  induction T generalizing s with
  | ret x => rfl
  | ask q k ih => simp only [relabel, Prog.run, ih]
  | coin d k ih => simp only [relabel, Prog.run, ih]
theorem relabel_bind {Q Q' A α β : Type} (g : Q → Q') (T : Prog Q A α) (f : α → Prog Q A β) :
    relabel g (T.bind f) = (relabel g T).bind fun x => relabel g (f x) := by
  induction T with
  | ret x => rfl
  | ask q k ih => simp only [relabel, Prog.bind, ih]
  | coin d k ih => simp only [relabel, Prog.bind, ih]
theorem relabel_gather {Q Q' A β : Type} (g : Q → Q') (f : Pt → Prog Q A β) (b : β) :
    ∀ l, relabel g (gather f b l) = gather (fun j => relabel g (f j)) b l
  | [] => rfl
  | j :: l => by simp only [gather, Prog.map, relabel_bind, relabel_gather g f b l, relabel]
theorem relabel_hash {α : Type} (f : V → Y) (T : Prog HX HY α) :
    relabel (asValue f) (viaHash T : Prog (SH Pt In HX ⊕ NetA Pt In V Y HX) (SB (Pub Pt Y) HY ⊕ NetC Pt In X Y HY) α) = viaHash T := by
  induction T with
  | ret x => rfl
  | ask q k ih => simp only [viaHash, relabel, asValue]; congr; funext a; split; exact ih _; exact congrArg _ (funext fun e => e.elim)
  | coin d k ih => simp only [viaHash, relabel, ih]
theorem out_asValue {α : Type} (lam) (f : V → Y) (D : Dist (PK Pt Y × (Pt → X))) (T : Prog _ _ α) :
    T.out (rounds S early lam P f uY (dealer D P.cor)).sys =
      (relabel (asValue f) T).out (rounds S early lam P id uY (dealer D P.cor)).sys := by
  have : (rounds S early lam P f uY (dealer D P.cor)).sys.step =
      fun s q => (rounds S early lam P id uY (dealer D P.cor)).sys.step s (asValue f q) := by
    funext s q; rcases q with q | q | q | q | q <;> rfl
  simp only [Prog.out, run_relabel]; exact this ▸ rfl

abbrev KP (Pt In X Y HX HY α : Type) :=
  Prog (SH Pt In HX ⊕ NetA Pt In X Y HX) (SB (Pub Pt Y) HY ⊕ NetC Pt In X Y HY) α
variable (lam : List Pt → Pt → K) (s : Sess Pt In)
/-- The steps of run1, but a corrupt member commits by naming its nonce. -/
noncomputable def commitK (j : Pt) : KP Pt In X Y HX HY (Nat × X × X) := .ask (.inr (.inr (.inl (.give j)))) fun _ =>
  if P.cor j then .ask (.inr (.inr (.inl (.show j)))) fun a => .coin (Dist.unif S.uX) fun k =>
    .ask (.inr (.inr (.inr (.inl ((j, s), k))))) fun b => .ret (match b with | .inr (.inr (.inr (.inl h))) => h | _ => 0, k,
      match a with | .inr (.inr (.inl (some (.inr x)))) => x | _ => 0)
  else .ask (.inl (.approve (j, s.2.2, some s.2.1))) fun _ => .ask (.inr (.inl (j, .begin s))) fun a =>
    .ret (match a with | .inr (.inl (.handle h)) => h | _ => 0, 0, 0)
def listK (L : Pt → Nat) (j : Pt) : KP Pt In X Y HX HY Unit :=
  if P.cor j then .ret () else .ask (.inr (.inl (j, .list s L))) fun _ => .ret ()
def openK (g : Pt → Nat × X × X) (j : Pt) : KP Pt In X Y HX HY Y := if P.cor j then .ret (S.φ (g j).2.1) else
  .ask (.inr (.inl (j, .opn s))) fun a => .ret (match a with | .inr (.inl (.img r)) => r | _ => 0)
def respK (y : Y) (g : Pt → Nat × X × X) (B : Pt → Y) (j : Pt) : KP Pt In X Y HX HY X :=
  if P.cor j then viaHash (.ask (S.enc y (msum K s.2.1 B) s.2.2) fun h => .ret ((g j).2.1 + smul (S.chal h * lam s.2.1 j) (g j).2.2))
  else .ask (.inr (.inl (j, .resp s B))) fun a => .ret (match a with | .inr (.inl (.val z)) => z | _ => 0)
noncomputable def runK : KP Pt In X Y HX HY Bool := .ask (.inr (.inr (.inl .start))) fun _ => .ask (.inr (.inr (.inl .pub))) fun a =>
  match a with
  | .inr (.inr (.inl (some (.inl y)))) => (gather (commitK S P s) (0, 0, 0) s.2.1).bind fun g =>
      (gather (listK P s fun j => (g j).1) () s.2.1).bind fun _ => (gather (openK S P s g) 0 s.2.1).bind fun B =>
        (gather (respK S P lam s y.1 g B) 0 s.2.1).bind fun z =>
          viaHash (S.vf (Pt := Pt) (.key y.1) s.2.2 (msum K s.2.1 B, msum K s.2.1 z))
  | _ => .ret false
theorem runK_eq : relabel (asValue S.φ) (runK S P lam s) = run1 S lam P s := by
  have a : (fun j => relabel (asValue S.φ) (commitK S P s j)) = commit1 S P s := funext fun j => by
    simp only [commitK, commit1, relabel, asValue]; congr; funext _; split <;> rfl
  have b : ∀ L, (fun j => relabel (asValue S.φ) (listK (HX := HX) (HY := HY) P s L j)) = list1 P s L := fun L => funext fun j => by
    unfold listK list1; split <;> rfl
  have c : ∀ g, (fun j => relabel (asValue S.φ) (openK S P s g j)) = open1 S P s g := fun g => funext fun j => by
    unfold openK open1; split <;> rfl
  have d : ∀ y g B, (fun j => relabel (asValue S.φ) (respK S P lam s y g B j)) = resp1 S lam P s y g B := fun y g B => funext fun j => by
    unfold respK resp1; split; exact relabel_hash _ _; rfl
  simp only [runK, run1, relabel, asValue]; congr; funext _; congr; funext x
  split
  · simp only [relabel_bind, relabel_gather, relabel_hash, a, b, c, d]
  · next h => split; exact (h _ rfl).elim; rfl
/-- **With proofs of knowledge a session ends in a valid signature too.** -/
theorem rounds_runs_pok (D : Dist (PK Pt Y × (Pt → X))) (hX : S.uX ≠ []) (hY : uY ≠ []) (ho : P.ok s.2.1) (hn : s.2.1.Nodup)
    (hm : D.mass = 1) (hD : ∀ k, D.Supp k → S.φ (msum K s.2.1 fun i => smul (lam s.2.1 i) (k.2 i)) = k.1.1) :
    ((runK S P lam s).out (rounds S early lam P S.φ uY (dealer D P.cor)).sys).Pr id = 1 := by
  rw [out_asValue, runK_eq]; exact rounds_runs S early lam P s D uY hX hY ho hn hm hD

/-- **On Shamir's dealer of degree d each set of more than d parties signs**, with Lagrange weights, on both kinds of commitments. -/
theorem rounds_runs_shamir {K X Y : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) {pt : Pt → K} (hp : Points pt)
    {cor : Pt → Bool} {d : Nat} (hX : S.uX ≠ []) (hY : uY ≠ []) (hg : S.gen.mass = 1) (ho : (tOf cor (d + 1)).ok s.2.1) :
    let P := tOf cor (d + 1)
    let R := dealer (withImages S (shamirDeal S pt d)) cor
    ((run1 S (lagrange pt) P s).out (rounds S early (lagrange pt) P id uY R).sys).Pr id = 1 ∧
      ((runK S P (lagrange pt) s).out (rounds S early (lagrange pt) P S.φ uY R).sys).Pr id = 1 :=
  have m : (withImages S (shamirDeal S pt d)).mass = 1 := (Unif.map_mass _ _).trans (shamir_mass hg hX)
  have k : ∀ k, (withImages S (shamirDeal S pt d)).Supp k →
      S.φ (msum K s.2.1 fun i => smul (lagrange pt s.2.1 i) (k.2 i)) = k.1.1 := fun k hk => by
    obtain ⟨z, hz, rfl⟩ := supp_map hk; exact shamir_key hp ho hz
  ⟨rounds_runs S early _ (tOf cor (d + 1)) s _ uY hX hY ho ho.1 m k,
    rounds_runs_pok S early (tOf cor (d + 1)) uY _ s _ hX hY ho ho.1 m k⟩

/-- **The system of rounds_schnorr on commitments that do not hide, or do not bind**: two of three parties modulo a prime p, one
corrupt, uniform challenges. n sessions on m with p ≤ 2^n give a forgery on m' with probability at least 1 − 1/p. -/
theorem weak_schnorr {p n : Nat} [Arith.FermatPrime p] (hn : p ≤ 2 ^ n) {Y In : Type} [Mod (Arith.Zp p) Y] (g : Y) (hg : g ≠ 0)
    {m m' : In} (hm : m' ≠ m) {pt : Fin 3 → Arith.Zp p} (hp : Points pt) (w : Flaw) (early : Bool) :
    let u := Arith.univ (Arith.Zp p)
    let S : Sigma _ _ Y In (Y × Y × In) _ := schnorr (unif u) u id g fun y r m => (y, r, m)
    let P : Pol (Fin 3) := tOf (· = 2) 2
    1 - 1 / (Arith.card (Arith.Zp p) : Nat) ≤ forge P true S.vf (weakRounds S w early (lagrange pt) P (shamirDeal S pt 1) u)
      (Weak.adv S (Ros.binary p n 0 2 m m' fun b => if b then g else 0) w (lagrange pt)) := by
  intro u S P
  have hu : u ≠ [] := fun e => by have : (0 : Arith.Zp p) ∈ u := Arith.mem_univ _; rw [e] at this; cases this
  have ok : P.ok [0, 2] := (by decide : [(0 : Fin 3), 2].Nodup ∧ 2 ≤ [(0 : Fin 3), 2].length)
  refine weak_forges_field S w early _ P _ u _ hu hu ⟨rfl, rfl, ok, hm, hg.symm, List.nodup_range, binary_digits hn⟩
    rfl (fun W o => ?_) (fun _ _ _ _ h => by cases h; rfl) (fun c => le_of_eq' ?_)
    (mass_bind_supp (mass_unif hu) fun _ _ => (Unif.map_mass _ _).trans
      (@prodF_mass _ _ (fun _ _ => propDecidable _) _ _ (fun _ => mass_unif hu) _)) fun k hk => ?_
  · match W, o with
    | a :: b :: _, o =>
      have : a ≠ b := fun e => (List.nodup_cons.1 o.1).1 (e ▸ List.mem_cons_self)
      by_cases e : a = 2
      · exact ⟨b, by simp, decide_eq_false fun e' => this (e.trans e'.symm)⟩
      · exact ⟨a, by simp, decide_eq_false e⟩
    | [], o => exact absurd o.2 (by decide)
    | [_], o => exact absurd o.2 (by simp)
  · exact (E_congr _ fun y => congrArg ind (decide_eq_decide.2 Iff.rfl)).trans (Comp.Mac.unif_point c)
  · obtain ⟨x, -, hk⟩ := supp_bind hk
    obtain ⟨c, -, rfl⟩ := supp_map hk
    have hW := (hp.weights (· = 2) 1 _ ok).2
    have h1 := hW.1
    have h2 := hW.2 0 (by decide)
    simp only [ksum, List.foldr_cons, List.foldr_nil] at h1 h2
    refine congrArg S.φ ?_
    show x = lagrange pt [0, 2] 0 * (pt 0 ^ 1 * c 0 + 0 + 1 * x) + lagrange pt [0, 2] 2 * (pt 2 ^ 1 * c 0 + 0 + 1 * x)
    grind

end Frm.Con
