import Common.Hops.Proof.On
import Common.OracleGames.Proof.ReprogramWhole
import Rime.Estimates.Repair.Proof.KeyGeneration.TossRoute
open Common.Hop Common.SmallRange
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
section
variable {X S Zb Q α β σ : Type} {RX : X → Type} {VS : S → Type} {Vb : Zb → Type} {R : Q → Type}
def join (r : (x : X) → Prog Zb Vb (RX x)) : (c : X ⊕ S) → Prog (S ⊕ Zb) (Two VS Vb) (Two RX VS c)
  | .inl x => second (r x) | .inr z => call (Sum.inl z)
theorem serve_join (r : (x : X) → Prog Zb Vb (RX x)) (p : Prog (X ⊕ S) (Two RX VS) β) :
    p.serve (Hop.under VS fun x (u : Unit) => (·, u) <$> r x) () = (·, ()) <$> p.via (join r) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask c k ih =>
    rcases c with x | z
    · show second ((·, ()) <$> r x) >>= _ = _ <$> (second (r x) >>= _)
      simp only [second, Common.via_map, bind_map_left, _root_.map_bind, ih]
    · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem chance_join (L : Layer Unit R α Unit RX Bool) (ν : (z : Zb) → PMF (Vb z)) (r : (x : X) → Prog Zb Vb (RX x)) (s : L.σ)
    (hs : L.first () = pure ((), s)) (B : Unit → Prog Q R α) :
    (Hop.box ν () (fun x u => (·, u) <$> r x) fun _ => True).chance (L.run B) =
      (pr (laws L.ν ν) (((B ()).serve L.host s >>= fun y => L.last y.1 y.2).via (join r))).toReal := by
  rw [Hop.box, comp_on, chance_on, pr]
  congr 3
  have e (p : Prog Q R α) : ∀ s, p.serve (Law.nest L.host (Hop.under L.V fun x (u : Unit) => (·, u) <$> r x)) (s, ()) =
      (fun y => (y.1, y.2, ())) <$> (p.serve L.host s).via (join r) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
    | ask x k ih =>
      intro s
      show Law.nest _ _ x (s, ()) >>= _ = _ <$> (L.host x s >>= _).via _
      simp only [Law.nest, serve_join, Functor.map_map, bind_map_left, Common.via_bind, _root_.map_bind, ih]
  simp only [play, hs, second, Common.via_pure, LawfulMonad.pure_bind, Common.via_bind, serve_join, map_pure, e, bind_map_left,
    decide_true, Bool.and_true, bind_pure]
end
variable {G : Setting} {T : Signer G} (hc : ∀ x, Countable (T.A x))
include hc in
theorem countable_low (z : Low₀ T) : Countable (Below T z) := by
  rcases z with (x | _ | x | _) | x
  · cases x <;> try infer_instance
    all_goals (rename_i x; cases x <;> infer_instance)
  · infer_instance
  · exact hc x
  · infer_instance
  · cases x <;> try infer_instance
    all_goals first | (rename_i x; cases x <;> infer_instance) | (rename_i st _; cases st <;> infer_instance)
include hc in
theorem countable_on {A : Type} (z : Low₀ T ⊕ A) : Countable (Two (Below T) (fun _ => Key × Dig) z) := by
  rcases z with z | z
  exacts [countable_low hc z, inferInstance]
abbrev Whole (T : Signer G) := Prog (Low₀ T ⊕ Data G × Row G) (On T (Row G)) Bool
def worth (P : Whole T) (L : List (Party G)) : ℝ≥0∞ := pr (law T _) (P.via (through L))
variable (tl : Tools) (P : Whole T) {j : Party G} {L : List (Party G)} (hj : j ∉ L)
theorem eval_through (L : List (Party G)) (g : (z : Side T) → On T (Spot G) z) (p : Data G) (c) : Hop.eval g (through L (.inr (p, p.2.1, c))) =
    g (.inr (p, .inr (mask L c, dval (fun j => g (.inl (coin p.1 j (c j)))) L))) := by
  simp only [through, if_true, eval_bind, eval_call]; rw [eval_digs]; rfl
theorem dval_congr {v v' : Digs G} (h : ∀ i ∈ L, v i = v' i) : dval v L = dval v' L := by
  funext i; rw [dval_eq, dval_eq]; split <;> simp_all
include hc tl hj
theorem world_false : pr (laws (law T _) fun _ => unif (Coin × Fun G)) ((P.via (toward j L)).via (join (Vb := fun _ => Coin × Fun G) call)) =
    worth P L := by
  let key (a : Arg G) : Pnt × Arg G := ((a.1.1, a.2.1 j), a.1, update a.2.1 j 0, a.2.2)
  have inj : Injective key := by
    rintro ⟨p, c, d⟩ ⟨p', c', d'⟩ e
    simp only [key, Prod.mk.injEq] at e
    obtain ⟨⟨-, a⟩, rfl, b, rfl⟩ := e
    rw [← update_eq_self j c, ← update_idem 0, b, a, update_idem, update_eq_self]
  have u : unif (Coin × Fun G) = (unif Coin).bind fun y => (unif (Fun G)).map (y, ·) :=
    (PMF.bind_pure _).symm.trans (Reprogram.unif_prod _)
  have h := tl.tables.2.2.1 (Side T) Pnt Bool _ (law T _) (fun _ => Coin) (fun _ => Fun G) (fun _ => unif _) (fun _ => unif _)
    ((P.via (toward j L)).via (join (Vb := fun _ => Coin × Fun G) call))
  rw [pr, u, ← h, worth, ← keeps_spread tl j inj, via_via, via_via, via_via]
  have (z : Side T ⊕ Pnt ⊕ Pnt) : Countable (Three T Pnt z) := by
    rcases z with z | z | z
    exacts [countable_on hc z, inferInstance, inferInstance]
  refine pr_eval _ (uses_true P) (fun z => noDraw_via (noDraw_toward j L z) fun c => noDraw_via ?_ ?_)
    (fun z => noDraw_via (noDraw_through L z) (noDraw_spread j key)) fun g z _ => ?_
  · rcases c with c | c <;> exact fun _ => trivial
  · rintro (c | c)
    exacts [fun _ => trivial, fun _ _ => trivial]
  rw [eval_via, eval_via]
  rcases z with z | ⟨p, U, c⟩
  · rcases cases_low z with ⟨pid, i, c, rfl⟩ | h
    · by_cases e : i = j
      · subst e; simp only [toward, if_true, through, eval_call]; exact .symm ((spread_coin _ _ key pid c).trans rfl)
      · simp only [toward, if_neg e, through, eval_call, spread_ne _ _ _ e]; rfl
    · rw [toward_other j L h]; simp only [through, eval_call, spread_other _ _ _ h]; rfl
  · by_cases e : U = p.2.1
    · subst e
      rw [eval_through, dval_congr fun i hi => spread_ne g j key (fun e => hj (e ▸ hi)) p.1 (c i)]
      simp only [toward, if_true, eval_bind, eval_digs, eval_map, eval_call]
      show g (.inr (.inr (p.1, c j))) _ = g (.inr (.inr (p.1, mask L c j))) _
      rw [mask_eq, if_neg hj]; rfl
    · simp only [toward, through, if_neg e]; rfl
theorem world_true : pr (laws (law T _) (V := SmallRange.Cell Pnt Coin fun _ : Unit => Fun G) fun | .inl _ => unif Coin | .inr _ => unif (Fun G))
    ((P.via (toward j L)).via (join (factored fun _ => ()))) = worth P (j :: L) := by
  let key (a : Arg G) : (Unit × Coin) × Arg G := (((), a.2.2 j), a.1, a.2.1, update a.2.2 j 0)
  have inj : Injective key := by
    rintro ⟨p, c, d⟩ ⟨p', c', d'⟩ e
    simp only [key, Prod.mk.injEq] at e
    obtain ⟨⟨-, a⟩, rfl, rfl, b⟩ := e
    rw [← update_eq_self j d, ← update_idem 0, b, a, update_idem, update_eq_self]
  let t : (z : Side T ⊕ Pnt ⊕ Unit × Coin) → (z' : Side T ⊕ Pnt ⊕ Unit × Coin) ×
      (Two (On T (Spot G)) (SmallRange.Cell Pnt Coin fun _ : Unit => Fun G) z' → Three T _ z) :=
    fun | .inl z => ⟨.inl z, id⟩ | .inr (.inl z) => ⟨.inr (.inl z), id⟩ | .inr (.inr z) => ⟨.inr (.inr z), id⟩
  have k := keeps_of tl (ν := laws (law T _) (laws (fun _ => unif Coin) fun _ => unif (Fun G)))
    (ν' := laws (law T _) (V := SmallRange.Cell Pnt Coin fun _ : Unit => Fun G) fun | .inl _ => unif Coin | .inr _ => unif (Fun G)) t
    (by rintro (a | a | a) (b | b | b) e <;> simp_all [t]) (by rintro (a | a | a) <;> exact PMF.map_id _)
  rw [worth, ← (keeps_spread tl j inj).comp k, via_via, via_via]
  have (z : Side T ⊕ Pnt ⊕ Unit × Coin) : Countable (Two (On T (Spot G)) (SmallRange.Cell Pnt Coin fun _ : Unit => Fun G) z) := by
    rcases z with z | z | z
    exacts [countable_on hc z, inferInstance, inferInstance]
  refine pr_eval _ (uses_true P) (fun z => noDraw_via (noDraw_toward j L z) fun c => ?_)
    (fun z => noDraw_via (noDraw_through _ z) fun c => noDraw_via (noDraw_spread j key c) fun _ => noDraw_map _ (noDraw_call _)) fun g z _ => ?_
  · rcases c with c | c
    exacts [fun _ _ => trivial, fun _ => trivial]
  simp only [eval_via]
  rcases z with z | ⟨p, U, c⟩
  · rcases cases_low z with ⟨pid, i, c, rfl⟩ | h
    · by_cases e : i = j
      · subst e; simp only [toward, if_true, through, eval_call]; exact .symm ((spread_coin _ _ key pid c).trans rfl)
      · simp only [toward, if_neg e, through, eval_call, spread_ne _ _ _ e]; rfl
    · rw [toward_other j L h]; simp only [through, eval_call, spread_other _ _ _ h]; rfl
  · by_cases e : U = p.2.1
    · subst e
      rw [eval_through, dval, dval_congr fun i hi => spread_ne _ j key (fun e => hj (e ▸ hi)) p.1 (c i), spread_coin]
      simp only [toward, if_true, eval_bind, eval_digs, eval_map, eval_call]
      have z (v : Digs G) (y) : update (update (dval v L) j y) j 0 = dval v L := by
        rw [update_idem, update_eq_self_iff, dval_eq, if_neg hj]
      show g (.inr (.inr ((), g (.inr (.inl _))))) _ = g (.inr (.inr ((), update (β := fun _ => Coin) _ j _ j))) (_, _, update (update _ j _) j 0)
      rw [update_self, z]; rfl
    · simp only [toward, through, if_neg e]; rfl
end Rime.Estimates.Repair.Still.Keygen.Toss
