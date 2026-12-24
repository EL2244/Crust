import Common.Hops.Proof.Eval
import Rime.Mldsa87.Proof.BoxBook
import Rime.Mldsa87.Proof.BoxLateLaw
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Common
open Rime.Core (each_pmf_map each_bind each_pmf_pure)
open Common (scale_add)
open Rime.Core.Late (mean_each_put mean_each_two mean_each_swap mean_each_fibre)
open Rime.Lemmas.GadgetBinding (piPMF)
open Rime.Lemmas.OneRound.Tok (scheme)
open Rime.Mldsa87.Tokens (Head)
open Rime.Mldsa87.Constants (flagLaw)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn κ κ' : Type} (O : Opener ρ Cn) (A : Mat)
abbrev Outs (ρ : Row) := Fin ρ.K → Bool × Vec 7 Fq
def worth (N : Pair) (R : Fin ρ.m → Pair) (u : Digits ρ) (p : Option Pick) (z : Pair × Pair) : Vec 7 Fq := p.elim 0 fun y =>
  modq (z.1 + (((mix u fun a => (R a).1, mix u fun a => (R a).2) : Pair) + z.2)).1 + scale y.c ((ρ.L : Fq)⁻¹ • modq N.1)
def toss (ρ : Row) (N : Pair) (p : Option Pick) (x : Pair) : PMF Bool :=
  (p.map (·.c)).elim (pure false) fun c => flagLaw ρ.Z ρ.L ρ.lnMZ c N x
def out (N : Pair) (x : Img ρ) (k : Fin ρ.K) (u : Digits ρ) (p : Option Pick) : PMF (Bool × Vec 7 Fq) :=
  (member ρ .real A (x.cell O A k u) 0).bind fun z => (toss ρ N p z.1).map (·, worth N x.cols u p z)
def draws (N : Fin ρ.n → Pair) (a : Slot ρ W) (x : Fin W.qC → Img ρ) (u : Mixes ρ) (p : Fin ρ.K → Option Pick) (j : Fin ρ.n) :
    PMF (Outs ρ) := each ρ.K fun k =>
  if j ∈ honest a.S then out O A (N j) ((a.mates j).elim .mute x) k (u k) (p k) else pure (false, 0)
def planOf (H : Finset (Fin ρ.n)) (o : Fin ρ.n → Outs ρ) : Plan ρ :=
  fun k => (fun j => (o j k).1, if ∀ j ∈ H, (o j k).1 then some (∑ j ∈ H, (o j k).2) else none)
theorem modq_add {n : ℕ} (u v : Vec n ℤ) : modq (u + v) = modq u + modq v := by funext i; simp [modq]
theorem modq_zero {n : ℕ} : modq (0 : Vec n ℤ) = 0 := by funext i; simp [modq]
theorem scale_zero {n : ℕ} {S : Type} [CommRing S] (c : Challenge) : scale c (0 : Vec n S) = 0 := by funext i; simp [scale, ringMul]
theorem worth_sum (H : Finset (Fin ρ.n)) (N : Fin ρ.n → Pair) (R : Fin ρ.n → Fin ρ.m → Pair) (u : Digits ρ) (y : Pick)
    (z : Fin ρ.n → Pair × Pair) : ∑ j ∈ H, worth (N j) (R j) u (some y) (z j) = modq (∑ j ∈ H, ((z j).1 + (z j).2)).1 +
      ∑ j ∈ H, modq (mix u fun c => (R j c).1) + scale y.c ((ρ.L : Fq)⁻¹ • modq (∑ j ∈ H, N j).1) := by
  induction H using Finset.induction_on with
  | empty => simp [modq_zero, scale_zero]
  | insert a s h ih =>
    simp only [sum_insert h, ih]
    simp only [worth, Option.elim, Prod.fst_add, modq_add, smul_add, scale_add]; abel
theorem mixed_eq (a : Slot ρ W) (x : Fin W.qC → Img ρ) (u : Digits ρ) :
    a.mixed x u = ∑ j ∈ honest a.S, modq (mix u fun c => (((a.mates j).elim .mute x).cols c).1) := by
  refine sum_congr rfl fun j _ => ?_
  cases a.mates j
  · simp [Img.cols, mix, show (fun _ : Fin ρ.m => (0 : Vec 7 ℤ)) = 0 from rfl, scale_zero, modq_zero]
  · rfl
theorem planned_eq (s : Front ρ W (Staged ρ W)) {a : Slot ρ W} (h : (honest a.S).Nonempty) (u : Mixes ρ) (p : Fin ρ.K → Option Pick) :
    planned O .real s a u p = (each ρ.n (draws O s.k.A (s.share · a.S) a s.x.img u p)).map (planOf (honest a.S)) := by
  refine pmf_ext fun G => ?_
  let one (o : Fin ρ.n → Bool × Vec 7 Fq) : (Fin ρ.n → Bool) × Option (Vec 7 Fq) :=
    (fun j => (o j).1, if ∀ j ∈ honest a.S, (o j).1 then some (∑ j ∈ honest a.S, (o j).2) else none)
  rw [mean_map, show draws O s.k.A (s.share · a.S) a s.x.img u p = fun j => each ρ.K _ from rfl, mean_each_swap]
  refine Eq.trans ?_ ((congrArg (mean · G) (each_pmf_map _ fun _ => one)).trans (mean_map ..))
  refine congrArg (fun P => mean (each ρ.K P) G) (funext fun k => ?_)
  rcases p k with _ | y
  · have e (j) : (if j ∈ honest a.S then out O s.k.A (s.share j a.S) ((a.mates j).elim .mute s.x.img) k (u k) none
        else pure (false, 0)) = PMF.pure (false, 0) := by
      split_ifs
      · unfold out toss worth; simp only [Option.map_none, Option.elim, PMF.pure_map, PMF.bind_const]; exact PMF.pure_map _ _
      · rfl
    simp only [e, each_pmf_pure, PMF.pure_map, one]
    obtain ⟨j, hj⟩ := h
    rw [if_neg fun c => by simpa using c j hj]; rfl
  · have e (j) : (if j ∈ honest a.S then out O s.k.A (s.share j a.S) ((a.mates j).elim .mute s.x.img) k (u k) (some y)
        else pure (false, 0)) = (if j ∈ honest a.S then member ρ .real s.k.A (((a.mates j).elim .mute s.x.img).cell O s.k.A k (u k)) 0
          else pure 0).bind fun z => (if j ∈ honest a.S then flagLaw ρ.Z ρ.L ρ.lnMZ y.c (s.share j a.S) z.1 else pure false).map
          (·, if j ∈ honest a.S then worth (s.share j a.S) ((a.mates j).elim .mute s.x.img).cols (u k) (some y) z else 0) := by
      split_ifs
      · rfl
      · show PMF.pure (false, 0) = (PMF.pure 0).bind fun z => PMF.map (fun x => (x, 0)) (PMF.pure false)
        rw [PMF.pure_bind, PMF.pure_map]
    refine pmf_ext fun F => ?_
    simp only [e]
    simp only [Option.elim, planLaw, true_or, if_true, mean_map, mean_bind, mean_each_two]
    refine mean_congr _ fun z _ => mean_congr _ fun f _ => congrArg F (Prod.ext rfl ?_)
    dsimp only [one]
    split_ifs
    · rw [Option.map_some, worth_sum, mixed_eq]; rfl
    · rfl

abbrev Mid (ρ : Row) (W : World ρ.n) := Front ρ W (Kept ρ W × (Fin W.qC → Img ρ))
def put (s : Front ρ W κ) (x : κ') : Front ρ W κ' := ⟨s.k, s.asked, s.img, s.shares, s.lost, s.book, x⟩
def fillL (m : Mid ρ W) (v : Fin W.qC → Body ρ) : Front ρ W (Kept ρ W) := put m ⟨v, m.x.1.head, m.x.1.bares⟩
def fillR (m : Mid ρ W) (v : Fin W.qC × Dig → Option (Plan ρ)) : Front ρ W (Staged ρ W) := put m ⟨m.x.2, v⟩
def nonces (x : Img ρ) (u : Mixes ρ) : PMF (Fin ρ.K → Pair × Pair) := each ρ.K fun k => member ρ .real A (x.cell O A k (u k)) 0
def bodyOf (R : Fin ρ.m → Pair) (z : Fin ρ.K → Pair × Pair) : Body ρ := ⟨fun k => (z k).1, fun k => (z k).2, R⟩
def bodyOn (x : Fin W.qC → Img ρ) (asked : Finset (Fin W.qC)) (body : Fin W.qC → Body ρ) (n : Fin W.qC) : PMF (Body ρ) :=
  match x n with
  | .plain R w => if n ∈ asked then pure (body n) else (nonces O A (.plain R w) 0).map (bodyOf R)
  | _ => pure (body n)
def bodyAt (m : Mid ρ W) : Fin W.qC → PMF (Body ρ) := bodyOn O m.k.A m.x.2 m.book.asked m.x.1.body
def known (said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool))) (z : Fin W.qC → Fin ρ.K → Vec 7 Fq) (a : Slot ρ W)
    (c : Content ρ W) (j : Fin ρ.n) : Option (Outs ρ) :=
  (a.mates j).bind fun n => ((said n).filter (·.1 = c)).map fun x k => (x.2 k, z n k)
def Begun (said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool))) (c : Content ρ W) : Prop := ∃ n f, said n = some (c, f)
variable (G : (z : Deep ρ W) → z.Ans)
def digitsAt (c : Fin W.qC × Dig) : Mixes ρ := (G (.entry c.1 c.2)).1
def pickedAt (a : Slot ρ W) (c : Fin W.qC × Dig) := Hop.eval G (picked A a.total c.1 c.2 (digitsAt G c))
def fresh (sh : Fin ρ.n → Option (Pieces ρ W)) (x : Fin W.qC → Img ρ) (a : Slot ρ W) (c : Fin W.qC × Dig) : Fin ρ.n → PMF (Outs ρ) :=
  draws O A (fun j => shareOf ((sh j).getD 0) j a.S) a x (digitsAt G c) (pickedAt A G a c).2
def rest (sh : Fin ρ.n → Option (Pieces ρ W)) (x : Fin W.qC → Img ρ) (said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool)))
    (z : Fin W.qC → Fin ρ.K → Vec 7 Fq) (a : Slot ρ W) (c : Fin W.qC × Dig) : PMF (Plan ρ) :=
  (each ρ.n (fresh O A G sh x a c)).map fun o => planOf (honest a.S) fun j => (known said z a (.inl c) j).getD (o j)
def planOn (slots : Fin W.qC → Option (Slot ρ W)) (said : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool)))
    (x : Fin W.qC → Img ρ) (z : Fin W.qC → Fin ρ.K → Vec 7 Fq) (sh : Fin ρ.n → Option (Pieces ρ W)) (c : Fin W.qC × Dig) :
    PMF (Option (Plan ρ)) := (slots c.1).elim (pure none) fun a =>
  if (a.full x c.1).isSome ∧ Begun said (.inl c) then (rest O A G sh x said z a c).map some else pure none
def planAt (m : Mid ρ W) : Fin W.qC × Dig → PMF (Option (Plan ρ)) :=
  planOn O m.k.A G m.book.slots m.book.said m.x.2 m.x.1.bares m.shares
def left (m : Mid ρ W) : PMF (Front ρ W (Kept ρ W)) := (piPMF (bodyAt O m)).map (fillL m)
def right (m : Mid ρ W) : PMF (Front ρ W (Staged ρ W)) := (piPMF (planAt O G m)).map (fillR m)
def Lead (h : Head ρ) (x : Img ρ) : Prop := (x = .mute ∧ h.late = fun _ => pure none) ∨ ∃ R d, x = .lead R d ∧ h.late = fun u =>
  Lemmas.OneRound.Tok.mix O.fails (pure none) ((Lemmas.Hybrids.cond (scheme ρ O.gad A).P fun w => (scheme ρ O.gad A).rd1 w u = d).map
    fun w => some (w.1, blend R u w.2))
structure Inv (m : Mid ρ W) : Prop where
  ok : m.book.Ok
  lead : ∀ n i S, m.book.toks n = some (i, S) → Leads i S → Lead O m.k.A (m.x.1.head n) (m.x.2 n)
  plain : ∀ n i S, m.book.toks n = some (i, S) → ¬ Leads i S → ∃ R w, m.x.2 n = .plain R w
  loaded : ∀ n, (m.book.toks n).isSome → ∀ j ∉ W.C, (m.shares j).isSome
  quiet : ∀ n, m.x.2 n = .mute → m.book.said n = none
  blank : ∀ n, m.book.toks n = none → m.x.2 n = .mute
def Next {β : Type} (F : β × Front ρ W (Kept ρ W) → ℝ≥0∞) (F' : β × Front ρ W (Staged ρ W) → ℝ≥0∞) : Prop := ∀ y m, Inv O m →
  mean (piPMF (bodyAt O m)) (fun v => F (y, fillL m v)) ≤ mean (piPMF (planAt O G m)) fun v => F' (y, fillR m v)
end Rime.Mldsa87.Box.Late
