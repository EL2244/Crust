import Ml87.Nilas.Proof.Plan
import Ml87.Nilas.Proof.SplitTools
-- A copy of `Nilas.Proof.SplitGames` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The forger's game and the MSIS game, as programs on the points of Nilas's game -/
noncomputable section
namespace Nilas.Split
open Common ShortLived Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out) {α : Type}

/-- `H` goes to the oracle below, and the other points are private. -/
def place : Point I.PK P.b → Bytes ⊕ Point I.PK P.b | .h y => .inl y | x => .inr x
def back : (x : Point I.PK P.b) → Two (fun _ => Out) Point.Ans (place P I x) → x.Ans
  | .h _ => id | .list _ => id | .share .. => id | .key .. => id | .turn _ => id | .nonce .. => id | .spin .. => id
def apart (x : Point I.PK P.b) : Prog (Bytes ⊕ Point I.PK P.b) (Two (fun _ => Out) Point.Ans) x.Ans :=
  back P I x <$> call (place P I x)
theorem apart_list (L) : apart P I (.list L) = call (R := Two (fun _ => Out) Point.Ans) (.inr (.list L)) := rfl
theorem pr_apart (p : Code I.PK P.b Prop) : (Env.random fun _ => unif Out).Pr (aside Point.law (p.via (apart P I))) =
    (lazy Point.law p (fun _ => none) True).toReal := by
  rw [Env.Pr, Env.law_random]
  refine congrArg (fun x : PMF Prop => (x True).toReal) (lazy_aside_via Point.law _ Point.law (place P I) (back P I) ?_ ?_ p)
  · intro x y e
    cases x <;> cases y <;> simp_all [place]
  · intro x
    cases x <;> exact PMF.map_id _
theorem left_eq (p : Prog Bytes (fun _ => Out) α) : left p = (onH P I p).via (apart P I) := by
  rw [onH, via_via]; rfl
theorem plainly_eq (keys) (x) : plainly P I keys x = (signing P I keys x).via (apart P I) := by
  rcases x with x | ⟨p, m⟩
  · cases x <;> rfl
  · simp only [plainly, signing]
    cases keys[p]? with
    | none => rfl
    | some k => exact left_eq P I _

/-! ## MSIS -/
/-- The vector that `toMsis` returns for the points of the signatures. -/
def difference (a : Rho × Mat) (pts : List (Vec 8 (ZMod 16) × Sig)) : Vec 7 Fq × Vec 8 Fq :=
  ((pts.product pts).find? fun x => x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2).elim 0 fun x =>
    (x.1.2.z - x.2.2.z, -(a.2.app (x.1.2.z - x.2.2.z)))
def Solves (a : Rho × Mat) (x : Vec 7 Fq × Vec 8 Fq) : Prop :=
  (x.1, x.2) ≠ 0 ∧ a.2.app x.1 + x.2 = 0 ∧ size (centred x.1) ≤ 1048334 ∧ size (centred x.2) ≤ 1047554
/-- The end of the MSIS game. -/
def msisEnd (x : (Rho × Mat) × Output I × State P I) : Code I.PK P.b Prop := do
  let pts ← x.2.1.sigs.mapM fun s => (fun y => (y.2.1, s)) <$> recompute hashH (x.2.1.c.pk x.1) (formatted x.2.1.ctx x.2.1.M) s
  pure (Solves x.1 (difference x.1 pts))
theorem via_mapM {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (f : α → Prog Q R β)
    (l : List α) : (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, ih, via_pure]
theorem msis_eq (n : ℕ) (𝒜 : Adversary P I) : World.rom.msis87 (toMsis P I n 𝒜) =
    (lazy Point.law (Plan.run P I n 𝒜 >>= msisEnd P I) (fun _ => none) True).toReal := by
  rw [← pr_apart]
  refine congrArg (Env.random fun _ => unif Out).Pr ?_
  have := aside_around (Point.law (IK := I.PK) (b := P.b)) (Z := Bytes) (V := fun _ => Out)
    (do let a ← sample (unif (Rho × Mat)); let keys ← each n fun _ => I.keygen; pure (a, List.ofFn keys))
    (fun y => ((𝒜 (y.1, y.2.map (·.1))).serve (host P I y.1) ⟨y.2, [], fun _ => none, 0, []⟩).via (plainly P I y.2))
    fun y r => do
      let pts ← r.1.sigs.mapM fun s => (fun x => (x.2.1, s)) <$> recompute call (r.1.c.pk y.1) (formatted r.1.ctx r.1.M) s
      pure (Solves y.1 (difference y.1 pts))
  simp only [LawfulMonad.bind_assoc, pure_bind] at this
  refine Eq.trans ?_ (this.trans (congrArg _ ?_))
  · refine congrArg (Prog.draw _) (funext fun a => ?_)
    refine (LawfulMonad.bind_assoc (m := Prog Bytes fun _ => Out) ..).trans (congrArg _ (funext fun keys => ?_))
    refine (LawfulMonad.bind_assoc (m := Prog Bytes fun _ => Out) ..).trans (congrArg _ (funext fun r => ?_))
    exact LawfulMonad.bind_assoc (m := Prog Bytes fun _ => Out) ..
  · simp only [left_eq, Plan.run, msisEnd, onH, via_bind, via_pure, via_sample, via_each, via_via, via_mapM, via_map,
      via_recompute', via_call, LawfulMonad.bind_assoc, pure_bind, funext (plainly_eq P I _)]

/-! ## The forger -/
variable [Inhabited I.Sig]
/-- The host of `toEuf`: a corruption of `p` is refused. -/
def refusing (p : ℕ) (a : Rho × Mat) : (x : Move P I) → State P I → Full P I (x.Reply × State P I) := fun x g => match x with
  | .corrupt q => if q = p then pure (none, g) else host P I a (.corrupt q) g
  | x => host P I a x g
/-- The game's calls, where party `p` signs with the key `sk` and its messages are logged. -/
def logging (p : ℕ) (sk : I.SK) (keys : List (I.PK × I.SK)) : (x : Point I.PK P.b ⊕ ℕ × Bytes) →
    List (Bytes × Option I.Sig) → Code I.PK P.b (Two Point.Ans (fun _ => Option I.Sig) x × List (Bytes × Option I.Sig))
  | .inl x, log => (·, log) <$> call x
  | .inr (q, m), log => if q = p then (fun s => (s, (m, s) :: log)) <$> onH P I (I.sign sk m)
    else (·, log) <$> signing P I keys (.inr (q, m))
/-- The keys of the forger's game. -/
def forgerKeys {n : ℕ} (p : ℕ) (pk : I.PK) (made : Fin n → I.PK × I.SK) : List (I.PK × I.SK) :=
  List.ofFn fun i => if i.val = p then (pk, (made i).2) else made i
/-- The vouch at the first place that holds the key. -/
def firstVouch (pk : I.PK) (out : Output I) : I.Sig :=
  ((out.c.S.zip out.c.vouches).find? fun x => out.L.key x.1 = some pk).elim default (·.2)
/-- The end of the forger's game. -/
def eufEnd (pk : I.PK) (a : Rho × Mat) (out : Output I) (log : List (Bytes × Option I.Sig)) : Code I.PK P.b Prop := do
  let v ← Plan.certVouch P I a out
  let ok ← onH P I (I.verify pk (formatted vouchContext v.bytes) (firstVouch I pk out))
  pure (ok ∧ formatted vouchContext v.bytes ∉ log.map Prod.fst)
def eufGame (n p : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b Prop := do
  let k ← onH P I I.keygen
  let a ← sample (unif (Rho × Mat))
  let made ← each n fun _ => onH P I I.keygen
  let keys := forgerKeys I p k.1 made
  let r ← ((𝒜 (a, keys.map (·.1))).serve (refusing P I p a) ⟨keys, [], fun _ => none, 0, []⟩).serve (logging P I p k.2 keys) []
  eufEnd P I k.1 a r.1.1 r.2
omit [Inhabited I.Sig] in
theorem serve_hash (sk : I.SK) (q : Prog Bytes (fun _ => Out) α) (log) :
    (q.via fun y => call (R := Two (Two (fun _ => Out) fun _ => Option I.Sig) (Point.Ans (IK := I.PK) (b := P.b)))
      (Sum.inl (Sum.inl y))).serve (beside (I.oracle sk)) log = (·, log) <$> (onH P I q).via (apart P I) := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask (Sum.inl y)) (funext ih)
omit [Inhabited I.Sig] in
theorem byOracle_eq (p : ℕ) (sk : I.SK) (keys) (x log) :
    (byOracle P I p keys x).serve (beside (I.oracle sk)) log = (logging P I p sk keys x log).via (apart P I) := by
  rcases x with x | ⟨q, m⟩
  · cases x <;> rfl
  · simp only [byOracle, logging]
    split_ifs
    · simp only [serve_call, beside, SigScheme.oracle, left_eq P I, onH, via_map]
    · simp only [signing]
      cases keys[q]? with
      | none => rfl
      | some k => simpa only [via_map] using serve_hash P I sk _ log
theorem euf_eq (n p : ℕ) (𝒜 : Adversary P I) : I.euf (Env.random fun _ => unif Out) (toEuf P I n p 𝒜) =
    (lazy Point.law (eufGame P I n p 𝒜) (fun _ => none) True).toReal := by
  rw [← pr_apart]
  refine congrArg (Env.random fun _ => unif Out).Pr ?_
  simp only [toEuf, serve_aside]
  refine (aside_around Point.law I.keygen _ _).trans (congrArg _ ?_)
  simp only [eufGame, via_bind, ← left_eq]
  refine congrArg _ (funext fun k => ?_)
  simp only [serve_seq, serve_sample, bind_map_left, via_sample, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun a => ?_)
  rw [← via_each, serve_hash, bind_map_left, onH, via_each]
  refine congrArg _ (funext fun made => ?_)
  rw [serve_via, via_serve]
  simp only [byOracle_eq]
  refine congrArg₂ _ rfl (funext fun r => ?_)
  simp only [eufEnd, Plan.certVouch, G, via_bind, via_call, via_pure, LawfulMonad.bind_assoc, pure_bind, apart_list, serve_call, beside,
    bind_map_left, serve_pure, left_eq P I, onH]
  rfl
end Nilas.Split
