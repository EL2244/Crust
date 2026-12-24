import Rime.Mldsa87.Proof.Stamped.BoxSignLeft
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) (g j : Table ρ W) (J : Job ρ W) (t : BS ρ W) (s : Above ρ W)
abbrev Answer (ρ : Row) := Option (Option (Fin ρ.K → Bool × Option (Vec 7 Fq)))
def Job.reply (n : Fin W.qC) (sum : Coins ρ → Fin ρ.K → Option (Vec 7 Fq)) (next : Coins ρ → BS ρ W) : PMF (Answer ρ × BS ρ W) :=
  (Box.abortLaw ρ).bind fun stop => if stop then .pure (some none, { t with book := t.book.stop n }) else
    (unif (Coins ρ)).map fun u => (some (some fun k => (J.flag u k, sum u k)), next u)
def Job.nextOn (n : Fin W.qC) (sl : Box.Slot ρ W) (c : Box.Content ρ W) (x : Fin ρ.K → Bytes) (u : Coins ρ) : BS ρ W :=
  { t with book := t.book.give n sl c (J.flag u) x, bares := update t.bares n J.plain }
def Job.sumOn (n : Fin W.qC) (sl : Box.Slot ρ W) (c : Box.Content ρ W) (u : Coins ρ) (k : Fin ρ.K) : Option (Vec 7 Fq) :=
  if (t.book.note n c (J.flag u)).Released sl c k then some (sl.sum (update t.bares n J.plain · k)) else none
def Job.nextOff (n : Fin W.qC) (u : Coins ρ) : BS ρ W := { t with book := t.book.note n (.inr J.ct) (J.flag u) }
theorem fixed_cell {α : Type} (z : Box.Cell ρ W) (f : z.Ans → Box.X ρ W α) :
    fixed (boxed g) (Box.cell z >>= f) = fixed (boxed g) (f (boxed g z)) := rfl
theorem noDraw_cell (z : Box.Cell ρ W) : NoDraw (Box.cell z) := noDraw_call z
theorem fixed_draw {Z α β : Type} {V : Z → Type} (T : (z : Z) → V z) (p : PMF α) (f : α → Prog Z V β) :
    fixed T (sample p >>= f) = p.bind fun a => fixed T (f a) := rfl
attribute [local irreducible] low narrow B.take take accept pointAt aim bare admissible
variable {t}
theorem box_ask {n : Fin W.qC} {P : Plan ρ W} {mu : Dig} {sl} (may : t.book.may n P.n mu = some (J.i, sl))
    (named : Box.Named P.n mu (g (.gm (Box.head mu)))) (pass : low ρ.wb (g (.ct P.n mu) : Dig) ∧ narrow J.d)
    (hE : t.shares J.i = some J.E) (hS : sl.S = J.S) (hb : t.body n = J.body) (total : sl.total = partsOf P.batch.total)
    (hd : J.d = fun k => g (.digits P.n mu k)) (hp : J.p = fun k => pickAt g.f ρ.filt (spot g t.A P mu k)) :
    run C' g j (box (.ask n P.n mu)) t =
      J.reply t n (J.sumOn t n sl (.inl (P.n, mu))) (J.nextOn t n sl (.inl (P.n, mu)) (spot g t.A P mu)) := by
  have e₁ : fixed (boxed g) (each ρ.K fun k => Box.cell (.digits P.n mu k)) = .pure J.d := by
    rw [fixed_eval _ (noDraw_each fun k => noDraw_cell (.digits P.n mu k)), eval_each, hd]; rfl
  have e₂ : fixed (boxed g) (each ρ.K fun k => (fun y => pointAt t.A ρ.hidden mu (aim t.A sl.total k y (J.d k))) <$>
      Box.cell (.offset P.n mu k)) = .pure (spot g t.A P mu) := by
    refine (fixed_eval _ (noDraw_each fun k => noDraw_map _ (noDraw_cell (.offset P.n mu k)))).trans ?_
    rw [eval_each, hd, total]; rfl
  have e₃ : fixed (boxed g) (each ρ.K fun k => pick (fun y => Box.cell (.f y)) ρ.filt (spot g t.A P mu k)) = .pure J.p := by
    refine (fixed_eval _ (noDraw_each fun k => noDraw_pick (hash := fun y => Box.cell (.f y))
      (fun y => noDraw_cell (.f y)) ρ.filt (spot g t.A P mu k))).trans ?_
    rw [eval_each, hp]
    exact congrArg PMF.pure (funext fun k => eval_pick ..)
  rw [run_box]
  simp only [Box.answer, may]
  rw [fixed_cell, fixed_cell, fixed_bind, e₁, PMF.pure_bind]
  erw [if_pos (And.intro named pass)]
  rw [fixed_draw]
  refine congrArg _ (funext fun stop => ?_)
  cases stop
  swap
  · rfl
  simp only [Bool.false_eq_true, if_false]
  rw [fixed_bind, e₂, PMF.pure_bind, fixed_bind, e₃, PMF.pure_bind, fixed_draw]
  simp only [hE, hS, hb, Option.getD_some]
  rfl
theorem box_askOff {n : Fin W.qC} (may : t.book.mayOff n J.ct = some (J.i, J.S)) (hE : t.shares J.i = some J.E)
    (hb : t.body n = J.body) (fine : ∀ k, ∀ y ∈ J.p k, admissible ρ.filt y.c) :
    run C' g j ((·.map (·.map fun f k => (f k, none))) <$> box (.askOff n J.ct fun k => (J.p k).map (·.c))) t =
      J.reply t n (fun _ _ => none) (J.nextOff t n) := by
  have f (u : Coins ρ) : (fun k => (((J.p k).map (·.c)).filter (admissible ρ.filt)).any fun c =>
      accept ρ.Z ρ.L ρ.lnMZ c (shareOf J.E J.i J.S) (J.body.x k) (u k)) = J.flag u := funext fun k => by
    unfold Job.flag
    cases r : J.p k with
    | none => rfl
    | some y => simp [Option.filter, fine k y r]
  rw [run_map, run_box]
  simp only [Box.answer, may]
  rw [fixed_draw, PMF.map_bind]
  refine congrArg _ (funext fun stop => ?_)
  cases stop
  swap
  · exact PMF.pure_map ..
  simp only [Bool.false_eq_true, if_false]
  rw [fixed_draw, PMF.map_bind]
  simp only [hE, hb, Option.getD_some, f]
  exact congrArg _ (funext fun u => PMF.pure_map ..)
def Job.other (sum : Fin ρ.K → Option (Vec 7 Fq)) (u : Coins ρ) (k : Fin ρ.K) : PMF (Option (Vec 7 Fq)) :=
  if J.flag u k then ((sum k).elim (unif _) fun y =>
    .pure (y + J.out g k + ∑ h ∈ J.rest, ((s.sent (J.ct, k) h).2 - (s.sent (J.ct, k) h).1))).map some else .pure none
def Job.noted (z : Fin ρ.K → Option (Vec 7 Fq)) : Dig × Fin ρ.K → Fin ρ.n → Vec 7 Fq × Vec 7 Fq := fun y =>
  if y.1 = J.ct then update (s.sent y) J.i (((z y.2).map (·, J.out g y.2)).getD 0) else s.sent y
theorem run_shares (sum) (u : Coins ρ) (t' : BS ρ W) :
    run C' g j (shares J.i J.key s J.S J.ct (J.X g) fun k => (J.flag u k, sum k)) t' =
      (each ρ.K (J.other g s sum u)).map fun z => (fun k => (z k).map (·, J.out g k), t') := by
  refine run_each (φ := fun k (z : Option (Vec 7 Fq)) => z.map (·, J.out g k)) fun k => ?_
  unfold Job.other
  dsimp only
  split_ifs
  · rw [run_then (run_s _), run_map, PMF.map_comp]
    cases sum k with
    | none => simp only [Option.elim, run_sample, PMF.map_comp]; rfl
    | some s => simp only [Option.elim, run_pure, PMF.pure_map]; rfl
  · rw [PMF.pure_map]; rfl
abbrev Outcome (ρ : Row) (W : World ρ.n) :=
  (Option (Fin ρ.K → Option (Vec 7 Fq)) × Link ρ W × List (Note (Gs ρ W))) × Above ρ W
def Job.closes (off : Option Dig) (msg : Bytes) (r : Answer ρ) : U ρ W (Outcome ρ W) :=
  r.elim (pure ((none, ⟨off, none⟩, []), s)) fun r => r.elim (pure ((some fun _ => none, ⟨off, none⟩, []), s)) fun r => do
    let z ← shares J.i J.key s J.S J.ct (← below (.s (.challenges J.ct (cts J.p)))) r
    pure ((some fun k => (z k).map (·.1), ⟨off, none⟩, [.bind J.S J.ct msg, .answer J.ct (given J.p fun k => (z k).map (·.1))]),
      { s with sent := fun y => if y.1 = J.ct then update (s.sent y) J.i ((z y.2).getD 0) else s.sent y })
theorem run_closes (off msg n sum next) : ((J.reply t n sum next).bind fun y => run C' g j (J.closes s off msg y.1) y.2) =
    (Box.abortLaw ρ).bind fun stop => if stop then .pure (((some fun _ => none, ⟨off, none⟩, []), s), { t with book := t.book.stop n })
      else (unif (Coins ρ)).bind fun u => (each ρ.K (J.other g s (sum u) u)).map fun z =>
        (((some z, ⟨off, none⟩, [.bind J.S J.ct msg, .answer J.ct (given J.p z)]), { s with sent := J.noted g s z }), next u) := by
  rw [Job.reply, PMF.bind_bind]
  refine congrArg _ (funext fun stop => ?_)
  cases stop
  swap
  · exact PMF.pure_bind ..
  simp only [Bool.false_eq_true, if_false, PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  simp only [comp_apply, Job.closes, Option.elim_some]
  rw [run_then (run_s _), run_bind]
  erw [run_shares C' g j J s (sum u) u]
  rw [PMF.bind_map]
  refine congrArg _ (funext fun z => ?_)
  have m : (fun k => ((z k).map (·, J.out g k)).map (·.1)) = z := funext fun k => by cases z k <;> rfl
  simp only [comp_apply, run_pure, m]
  rfl
variable (G : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (key : Fin ρ.n → Key) (a : Tok ρ W)
  (c : Batch ρ) (sd : Fin ρ.n → Seed) (ctr : B 2) (ctx M : Bytes)
def Job.asks (b : Book ρ W) (n : Fin W.qC) (e : Content ρ) : U ρ W (Answer ρ) := (b.under e.D).elim
  ((·.map (·.map fun f k => (f k, none))) <$> box (.askOff n J.ct fun k => (J.p k).map (·.c))) fun P => box (.ask n P.n e.mu)
attribute [local irreducible] readAt hashAt picks picksAt
theorem right_sign (ready : Ready t s.book) (room : Room) (off : Option Dig) (h : ctx.length ≤ 189 ∧ M.length ≤ ρ.most) :
    let e := contentAt g G s.book a c sd ctr ctx M; let J := jobOf g G i E key s.book a c e
    run C' g j (request G i key s room (.sign a.u sd ctr ctx M) ⟨off, some (bodiless a, some c)⟩) t =
    if Passes g G s.book a c sd ∧ low ρ.wb e.ct ∧ narrow J.d ∧ room.bind e.ct then
      (run C' g j (J.asks s.book a.n e) t).bind fun y => run C' g j (J.closes s off e.msg y.1) y.2
    else .pure (((none, ⟨off, none⟩, []), s), t) := by
  intro e J
  have pads : run C' g j (each ρ.n fun h => if h ∈ a.S.1 then reads below true true s.book (.commit G.gid h (sd h))
      else pure (c.cms h, 0)) t = .pure (padsAt g G s.book a c sd, t) := run_eachs fun h => by
    unfold padsAt; split_ifs; exacts [run_reads ready _, rfl]
  simp only [request, bodiless, h, and_self, if_true]
  refine (run_then pads _).trans ?_
  by_cases p : Passes g G s.book a c sd
  swap
  · rw [if_neg fun x : _ ∧ _ => p x.1]; erw [if_neg p]; rfl
  erw [if_pos p]
  refine (run_then (run_reads ready _) _).trans ((run_then (run_muOf ..) _).trans ((run_then (run_reads ready _) _).trans ?_))
  by_cases q : low ρ.wb e.ct
  swap
  · rw [if_neg fun x : _ ∧ _ ∧ _ => q x.2.1]; erw [if_neg q]; rfl
  erw [if_pos q]
  refine (run_then (run_eachs fun k => run_reads ready (.digits e.D e.mu k)) _).trans ?_
  by_cases r : narrow J.d ∧ room.bind e.ct
  swap
  · rw [if_neg fun x : _ ∧ _ ∧ _ => r x.2.2]; erw [if_neg r]; rfl
  rw [if_pos (And.intro p (And.intro q r))]
  erw [if_pos r]
  refine (run_then (run_eachs fun k => run_reads ready (.offset e.D e.mu k)) _).trans ?_
  exact (run_then (run_picks ..) _).trans (run_bind ..)
end Rime.Mldsa87.Share.Over
