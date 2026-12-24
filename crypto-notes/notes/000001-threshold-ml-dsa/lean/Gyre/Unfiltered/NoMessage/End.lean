import Gyre.Unfiltered.NoMessage.Last
import Gyre.Unfiltered.Proof.End
open Gyre.Unfiltered.Ending Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.NoMessage
open Classical Finset Gyre.Unfiltered.Ending
open scoped ENNReal

variable {α β : Type} {A : Mat} {rho : Fin 32 → Fin 256} {t : Vec 6 Fq}

theorem serve_map {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ))
    (f : α → β) (p : Coin.Prog Q R α) (s : σ) : (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih =>
    show (h x s >>= fun r => (f <$> k r.1).serve h r.2) = _
    rw [serve_ask, map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem play_map (g : Forgery → Forgery) (p : Coin.Prog Call Call.Reply Forgery) (fin : Finisher) (last : Forgery → St → Coin.P α) :
    play (g <$> p) A rho t fin last = play p A rho t fin fun f s => last (g f) s := by
  simp only [play, serve_map, bind_map_left]

theorem serve_le (henc : Encodings) {tr : Bytes} {D : ℕ} {w g : Forgery × St → Coin.P Bool}
    (hlast : ∀ r T L, Ending.Inv tr r.2 T L → L.length + 2 ≤ D → prob (w r) T ≤ prob (g r) T + cost D 2)
    (p : Coin.Prog Call Call.Reply Forgery) : ∀ (a b : ℕ) (s : St) (T : Table) (L : Log),
    Ending.Inv tr s T L → p.Calls isHash a → p.Calls isMessage b → L.length + (a + 3 * b + 2) ≤ D →
    prob (p.serve (respond tr (draw A 0 0 t (fun _ => none) fun _ => True)) s >>= w) T ≤
    prob (p.serve (respond tr (draw A 0 0 t (fun _ => none) fun _ => True)) s >>= g) T + cost D (a + 3 * b + 2) := by
  induction p with
  | ret f =>
    intro a b s T L hI _ _ hD
    rw [serve_ret, ret_bind, ret_bind]
    exact (hlast (f, s) T L hI (by omega)).trans (add_le_add le_rfl (cost_mono (by omega)))
  | coin n k ih =>
    intro a b s T L hI ha hb hD
    rw [serve_coin, coin_bind, coin_bind]
    exact prob_coin_le fun i => ih i a b s T L hI (ha i) (hb i) hD
  | ask x k ih =>
    intro a b s T L hI ha hb hD
    rw [serve_ask, bind_assoc, bind_assoc]
    cases x with
    | hash y =>
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have : 1 ≤ a := ha.1; omega⟩
      simp only [respond, map_def, bind_assoc, pure_bind]
      refine (hash_le (ε := cost D (a + 3 * b + 2)) hI.apart hI.table hI.set y fun o T' hA hT => ?_).trans
        (add_le_add le_rfl ((cost_succ (by omega)).trans (cost_mono (by omega))))
      exact ih o a b s T' _ ⟨hA, hT, hI.set.cons _, hI.points.cons _, hI.tries⟩ (ha.2 o) (hb.2 o) (by simp; omega)
    | step i =>
      refine noAsk_le (noAsk_step hI.tries i) fun r hr => ?_
      obtain ⟨h1, h2, h3⟩ := leaf_step hI.tries i hr
      exact ih r.1 a b r.2 T L ⟨hI.apart, hI.table, h2 ▸ hI.set, h1 ▸ h2 ▸ hI.points, h3⟩ (ha.2 _) (hb.2 _) hD
    | message i m =>
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have : 1 ≤ b := hb.1; omega⟩
      refine (message_le (d := a + 3 * b + 2) henc hI i m (by omega) fun r T' L' hI' hL => ?_).trans
        (add_le_add le_rfl (cost_mono (by omega)))
      exact ih r.1 a b r.2 T' L' hI' (ha.2 _) (hb.2 _) (by omega)

theorem exists_answer {x : Bytes} (hx : 64 ≤ x.length) : ∃ o : Out, take 64 o = x.take 64 := by
  refine ⟨fun i => x.getD i 0, List.ext_getElem (by rw [length_take (by norm_num), List.length_take]; omega) ?_⟩
  intro i h1 h2
  rw [List.length_take] at h2
  simp only [take, List.getElem_take, List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ (by omega)

theorem play_le (henc : Encodings) {qH N : ℕ} {p : Coin.Prog Call Call.Reply Forgery} (hp : Caps p qH N) :
    prob (play (limit <$> p) A rho t (draw A 0 0 t (fun _ => none) fun _ => True) (wins A rho t)) (fun _ => none) ≤
    prob (play p A rho t (draw A 0 0 t (fun _ => none) fun _ => True) fun f _ => Stock.verify rho A t f)
      (fun _ => none) + cost (qH + 3 * N + 4) (qH + 3 * N + 4) := by
  rw [play_map]
  simp only [play]
  have hS : ∀ L, Held (St.init A).set L := fun L x o hx => by cases hx
  have hpk := henc.2.2 rho t
  obtain ⟨o₀, ho₀⟩ := exists_answer (x := pkEncode rho t) (by omega)
  have hA₀ : Apart [(take 64 o₀, o₀)] := fun a ha b hb _ _ _ => by
    rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
  have h64 (o : Out) : (take 64 o).length = 64 := length_take (by norm_num) o
  refine (call_le (ε := cost (qH + 3 * N + 4) (qH + 3 * N + 2)) hA₀ (hS _) _ fun o T hA hT => ?_).trans
    (add_le_add le_rfl ((cost_succ (by simp)).trans (cost_mono (by omega))))
  have hne : take 64 o ≠ (pkEncode rho t).take 64 := fun e => by
    have := hA _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) (by simp [hpk]) (by simp [h64])
      (e.trans ho₀.symm)
    have := congrArg List.length this
    simp only [hpk, h64] at this
    omega
  refine serve_le henc (fun r T L hI hD => ?_) p qH N (St.init A) T _
    ⟨hA, hT, hS _, fun x o hx => (by cases hx), fun _ => by
      simp only [St.init]; exact Ending.NoHash.prepare A⟩ hp.1 hp.2 (by simp; omega)
  refine (last_le henc (h64 o) hne hI.apart hI.table hI.points).trans (add_le_add le_rfl ?_)
  refine le_trans (add_le_add ?_ le_rfl) (cost_succ (d := 0 + 1) (by omega))
  exact le_trans (add_le_add zero_le le_rfl) (cost_succ (by omega))

attribute [local irreducible] setup Coin.unif

theorem toForger_eq (𝒜 : Attacker) : toForger 𝒜 rho A t = setup A >>= fun r => r.2.elim
    (pure ⟨[], [], 0, fun _ => false⟩) fun _ =>
      play (𝒜 rho A t r.1) A rho t (draw A 0 0 t (fun _ => none) fun _ => True) fun f _ => pure f := by
  have e : Stock.setup A = setup A := by unfold Stock.setup setup; rfl
  rw [toForger, e]
  refine congrArg _ (funext fun ⟨v, key⟩ => ?_)
  cases key <;> rfl

theorem play_bind (p : Coin.Prog Call Call.Reply Forgery) (fin : Finisher) (g : Forgery → Coin.P α) :
    (play p A rho t fin (fun f _ => pure f) >>= g) = play p A rho t fin fun f _ => g f := by
  simp only [play, bind_assoc, pure_bind]

theorem games_le (henc : Encodings) {𝒜 : Attacker} {qH N : ℕ} (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N)
    (A : Mat) (t : Vec 6 Fq) : prob (toKey (limited 𝒜) A t) (fun _ => none) ≤
      prob (Coin.unif Stock.Seed >>= fun rho => toForger 𝒜 rho A t >>= Stock.verify rho A t) (fun _ => none) +
        cost (qH + 3 * N + 4) (qH + 3 * N + 4) := by
  rw [toKey, game_eq]
  refine noAsk_le (NoAsk.unif _) fun rho _ => ?_
  rw [toForger_eq, bind_assoc]
  refine noAsk_le (NoAsk.setup A) fun ⟨v, key⟩ _ => ?_
  cases key with
  | none => simp only [Option.elim]; rw [pure_def, prob_false]; exact zero_le
  | some key =>
    rw [Option.elim_some, Option.elim_some, play_bind]
    exact play_le henc (hc rho A t v)

end Gyre.Unfiltered.NoMessage
