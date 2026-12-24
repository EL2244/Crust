import Gyre.Band.Engine.Statement
import Gyre.Band.Circuit.Main
import Gyre.Engine.Proof.Core
import Gyre.Engine.Proof.GyreGood
/-! # The circuit with wide masks meets what the engine needs -/
noncomputable section
namespace Gyre.Band.Engine
open Common Classical Finset Gyre.Engine
open Gyre.Circuit (Circ KeyDraw)
variable {S S' α β : Type}

theorem atLeast_image (φ : S → S') (ψ : α → β) (n : ℕ) (c : Circ S α) :
    atLeast n (c.image φ ψ) = (atLeast n c).image φ ψ := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    cases c with
    | ret a => exact congrArg (Circ.ask _) (funext fun _ => ih (.ret a))
    | ask r k => exact congrArg (Circ.ask _) (funext fun o => ih (k o))
theorem atLeast_plain {c : Circ S α} {n lo hi : ℕ} (h : PlainRounds c lo hi) (hn : n ≤ hi) : PlainRounds (atLeast n c) n hi := by
  induction n generalizing c lo hi with
  | zero =>
    induction c generalizing lo hi with
    | ret a => rfl
    | ask r k ih => exact ⟨h.1, h.2.1, fun o => ih o (h.2.2 o) (Nat.zero_le _)⟩
  | succ n ih =>
    cases c with
    | ret a => exact ⟨rfl, by omega, fun _ => ih (lo := 0) rfl (by omega)⟩
    | ask r k => exact ⟨h.1, h.2.1, fun o => ih (h.2.2 o) (by omega)⟩
theorem atLeast_run (n : ℕ) (c : Circ Fq α) :
    (atLeast n c).run = (c.run.1 ++ List.replicate (n - c.run.1.length) [], c.run.2) := by
  induction n generalizing c with
  | zero => simp [atLeast]
  | succ n ih =>
    cases c with
    | ret a => simp [atLeast, Circ.run, ih, Gyre.Circuit.Round.value, List.replicate_succ]
    | ask r k => simp [atLeast, Circ.run, ih]
theorem finish_plain [AddCommGroup S] [Module Fq S] [One S] (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 S)
    (r : Circuit.Ready S) (mu : Bytes) : PlainRounds (Circuit.finish H A t s1 r mu) 2 4 := by
  refine ⟨rfl, by omega, fun o => ⟨rfl, by omega, fun o' => ?_⟩⟩
  show PlainRounds (ite _ _ _) 0 2
  split_ifs
  · refine ⟨rfl, by omega, fun _ => ?_⟩
    show PlainRounds (ite _ _ _) 0 1
    split_ifs
    · exact ⟨rfl, by omega, fun _ => rfl⟩
    · rfl
  · rfl
theorem band_pub (r : Circuit.Ready S) : band.pub r = List.ofFn r.d := by simp only [band]
theorem band_back (r : Circuit.Ready Fq) : (fun k : Fin (6 * 256) => (band.pub r).getD k 0) = r.d := by
  rw [band_pub, getD_ofFn]
theorem band_redraw (A : Mat) (τ : Circuit.Tape Fq) (δ : Circuit.Draw) :
    (Circuit.prepare A (choose (Circuit.Main.prepares A) (τ, δ)).1).run =
      ((Circuit.prepare A τ).run.1, (Circuit.prepare A τ).run.2.map fun r => δ.ready A fun k => (band.pub r).getD k 0) :=
  (choose_spec (Circuit.Main.prepares A) τ δ).trans (congrArg
    (fun g : Circuit.Ready Fq → Circuit.Ready Fq => ((Circuit.prepare A τ).run.1, (Circuit.prepare A τ).run.2.map g))
    (funext fun r => congrArg (fun d => Circuit.Draw.ready A d δ) (band_back r).symm))
theorem band_pub_ready (A : Mat) (δ : Circuit.Draw) (r : Circuit.Ready Fq) :
    band.pub (δ.ready A fun k => (band.pub r).getD k 0) = band.pub r := by
  rw [band_back, band_pub, band_pub]; exact congrArg List.ofFn rfl
def good : band.Good where
  map := Circuit.Ready.map
  pub_map _ _ := rfl
  prepare_map S S' _ _ _ _ _ _ φ h := (Circuit.Main.natural S S' φ h).1
  finish_map S S' _ _ _ _ _ _ φ h H A t s1 r mu :=
    (congrArg (atLeast 3) ((Circuit.Main.natural S S' φ h).2 H A t s1 r mu)).trans (atLeast_image _ _ _ _)
  joint_pos := by decide
  plain _ _ _ _ H A t s1 r mu := atLeast_plain (finish_plain H A t s1 r mu) (by decide)
  Draw := Circuit.Draw
  ready A d δ := δ.ready A fun k => d.getD k 0
  redraw A := choose (Circuit.Main.prepares A)
  redraw_run A τ δ := band_redraw A τ δ
  pub_ready A _ δ r _ := band_pub_ready A δ r

attribute [local irreducible] Circuit.prepare Circuit.finish Circ.run Circuit.openings Circuit.outcome atLeast
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ)
theorem opens_eq (k : KeyDraw) (x : List Fq × Bytes) (δ : Circuit.Draw) : opensOf good H E k x δ =
    openings (fun i => x.1.getD i 0) (Circuit.outcome H (E k.2.2) k.key (fun i => x.1.getD i 0)
      (take 64 (H (take 64 (H (PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)).encode) ++ x.2))) δ).1 := by
  have h := congrArg Prod.fst (Circuit.finish_run H (E k.2.2) k.key (fun i => x.1.getD i 0)
    (take 64 (H (take 64 (H (PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)).encode) ++ x.2))) δ)
  exact (congrArg Prod.fst (atLeast_run 3 _)).trans (congrArg (fun o : List (List Fq) => o ++ List.replicate (3 - o.length) []) h)
/-- The draws of `G` open what the draws of the circuit open. -/
def Opens (G : band.Good) : Prop := letI := G.fin; letI := G.inh; ∀ H E (k : KeyDraw) (x : List Fq × Bytes),
  (unif G.Draw).map (opensOf G H E k x) = (unif Circuit.Draw).map fun δ => openings (fun i => x.1.getD i 0)
    (Circuit.outcome H (E k.2.2) k.key (fun i => x.1.getD i 0)
      (take 64 (H (take 64 (H (PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)).encode) ++ x.2))) δ).1
theorem opens : Opens good := fun H E k x => congrArg (PMF.map · (unif Circuit.Draw)) (funext (opens_eq H E k x))
/-- How the reduction asks for an attempt. -/
def ask (x : List Fq × Bytes) : Prog (Empty ⊕ Online.Ask) (Two (fun _ : Empty => Unit) fun _ => Shown) (List (List Fq)) :=
  let d : Vec 6 Fq := fun k => x.1.getD k 0
  openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))
theorem toBand_eq (𝒜 : Adversary p) (pk : Online.Key) : toBand H E g N 𝒜 pk =
    sample (unif (Coins p)) >>= fun ω => (·.1.2) <$> (core band H E g N 𝒜 pk.1.1 pk.2 ω).via ask := by
  simp only [core_via]
  rfl
theorem starts (𝒜 : Adversary p) : Starts (.plain H E) (toBand H E g N 𝒜) N := fun pk => by
  rw [toBand_eq]
  intro ω
  refine Prog.Calls.map ?_
  rw [← one_mul N]
  exact Prog.Calls.via (k := 1) (fun x => (Prog.Calls.call _).map) (by rw [one_mul]; exact core_calls ..)
theorem ask_law (G : band.Good) (hG : Opens G) (k : KeyDraw) (x : List Fq × Bytes) (log : Online.Log) :
    letI := G.fin; letI := G.inh
    (run ((ask x).serve (Circuit.Reduce.host H (k.2.2, E k.2.2) k.key) log)).map (fun r => (r.1, r.2.map Prod.fst)) =
      run (atCall (fun x d => opensOf G H E k x d) Prod.snd (unif G.Draw) x (log.map Prod.fst)) := by
  let _ := G.fin; let _ := G.inh
  have e : (ask x).serve (Circuit.Reduce.host H (k.2.2, E k.2.2) k.key) log =
      (attempt (LowerBounds.Exact.fixedHash H) (E k.2.2) k.key (fun i => x.1.getD i 0)
        (take 64 (H (take 64 (H (PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)).encode) ++ x.2))) >>= fun y =>
        pure (y.1, (x.2, y.2) :: log)) >>= fun y => pure (openings (fun i => x.1.getD i 0) y.1, y.2) := rfl
  have h := congrArg (PMF.map fun o => (o, x.2 :: log.map Prod.fst)) (hG H E k x)
  rw [e, run_bind, run_bind, atCall, run_map, run_sample, show run (attempt _ _ _ _ _) = _ from Circuit.attempt_law ..]
  rw [PMF.map_comp, PMF.map_comp] at h
  refine Eq.trans ?_ h.symm
  simp only [run_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def,
    List.map_cons]
  rfl
/-- With one key and one set of coins. -/
theorem keyed (G : band.Good) (hG : Opens G) (𝒜 : Adversary p) (k : KeyDraw) (ω : Coins p) :
    letI := G.fin; letI := G.inh
    ((unif (Fin N → G.Draw)).bind fun δ => run (middle G H E g N 𝒜 ω k δ >>= fun y =>
      pure (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.2.1 y.1.2.2 ∧ y.1.2.1 ∉ y.2.2.2.2))) =
    run (((·.1.2) <$> (core band H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω).via ask).serve
      (Circuit.Reduce.host H (k.2.2, E k.2.2) k.key) [] >>= fun r =>
        Gyre.Circuit.Reduce.last H false (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) r.1 r.2) := by
  let _ := G.fin; let _ := G.inh
  have h1 := ahead_law (fun x d => opensOf G H E k x d) Prod.snd G.inh.some
    (core band H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω) [] (core_calls band H E g N ..) (j := 0) (N := N) (by omega)
  have h2 := run_serve_abs (List.map Prod.fst) (ask_law H E G hG k) (core band H E g N 𝒜 k.2.2 (image (E k.2.2) k.key) ω) []
  have h3 := congrArg (PMF.bind · fun y => PMF.pure
    (Valid H (k.2.2, E k.2.2) (image (E k.2.2) k.key) y.1.1.2.1 y.1.1.2.2 ∧ y.1.1.2.1 ∉ y.2)) (h1.trans h2.symm)
  simp only [run_map, PMF.bind_bind, PMF.bind_map, Function.comp_def] at h3
  simp only [middle_eq, serve_map, serve_via, run_bind, run_map, run_pure, PMF.bind_map, Function.comp_def,
    Gyre.Circuit.Reduce.last, accepts_eq, PMF.pure_bind, Bool.false_eq_true, if_false]
  exact h3
theorem middle_band (G : band.Good) (hG : Opens G) (𝒜 : Adversary p) :
    middleWins G H E g N 𝒜 = (World.plain H E).Pr (Band.game _ false (toBand H E g N 𝒜)) := by
  let _ := G.fin; let _ := G.inh
  refine congrArg (fun l : PMF Prop => (l True).toReal) (?_ : run _ = run _)
  have hk {α : Type} (rho) (f : Pair → PMF α) : Stock.key.bind f = (unif (Vec 5 (Fin 9))).bind fun a =>
      (unif (Vec 6 (Fin 9))).bind fun b => f (KeyDraw.key (a, b, rho)) := by
    simp only [Stock.key, boxInt, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.pmf_map, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def]
    rfl
  rw [Circuit.Reduce.band_eq, run_bind, run_sample, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm, unif_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [Gyre.Circuit.Reduce.unif_key, run_bind, run_sample]
  refine congrArg _ (funext fun rho => ?_)
  rw [run_bind, run_sample, hk rho]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  rw [toBand_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, run_bind, run_sample, PMF.bind_comm]
  exact congrArg _ (funext fun ω => keyed H E g N G hG 𝒜 (a, b, rho) ω)

theorem realizes_of (h : ToMiddle) : Realizes := fun p H E 𝒜 NG N qG a ok hb =>
  ⟨(h p band good H E 𝒜 NG N qG a ok hb).trans_eq (by simp only [middle_band H E _ N good opens]), fun g => starts H E g N 𝒜⟩
theorem unforgeable_of (h : Realizes) : Unforgeable := fun p H E 𝒜 NG N qG a L ok hb hL => by
  obtain ⟨h1, h2⟩ := h p H E 𝒜 NG N qG a ok hb
  refine h1.trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => (Band.unforgeable H E N L _ (h2 g) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
end Gyre.Band.Engine
