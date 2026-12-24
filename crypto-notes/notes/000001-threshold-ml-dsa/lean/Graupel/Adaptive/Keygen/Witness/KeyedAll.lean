import Graupel.Adaptive.Keygen.Witness.KeyedFair
/-! # Under keys with falls: from the runs of Wire to the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Keyed.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map)
open Graupel.Keygen.Whole (Names View Held)
open Graupel.Keygen.Whole.Control (rate)
open Graupel.Keygen.Links (Tools Seat Coins Lines)
open Graupel.Keygen.Links.Relay (Spots Walk)
open Wire.Control (walk At Plays)
open _root_.Graupel.Adaptive.Keygen.One (fallen_first signing_corrupt fallen_corrupt)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E} {when : Party → ℕ} {α β : Type} {K : Keys} {g : (z : Cell) → z.Ans}

/-! ## Runs under keys, for fixed answers -/
variable (K g) in
/-- The answers that the code of Wire reads. -/
def pulled : (z : Wire.Cell (tools Λ)) → z.Ans
  | .inl z => g (.inl z) | .inr (.inl x) => g (.inr (.inl x))
  | .inr (.inr (.inl z)) => g (.inr (.inr (.inl (pairSpot K z)))) | .inr (.inr (.inr d)) => g (.inr (.inr (.inr (ownSpot K d))))
theorem sure_up {q : Wire.Code (tools Λ) α} {P} (h : Sure (pulled K g) q P) : Sure g ((up Λ q).via (under Λ K)) P := by
  induction q with
  | ret a => exact h
  | draw p k ih => exact fun b m => ih b (h b m)
  | ask z k ih => rcases z with z | x | z | d <;> exact ih _ h
variable (K) in
def pass (x : Call Λ T N F) (C : Finset Party) : Prog ((Wire.Call (tools Λ) T N F ⊕ Names) ⊕ Spot)
    (Two (Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names) Spot.Ans) (x.Ans × Finset Party) :=
  passing Λ T N F K C (fun x => call (Sum.inl x)) (fun k x => call (Sum.inr (Sum.inl (k, Λ.hashed x))))
    (fun k d => call (Sum.inr (Sum.inr (k, (label d).2)))) x
variable (K g) in
/-- Each result of the program under keys meets P. -/
def Runs (p : Player Λ T N F α) (C : Finset Party) (u : Wire.Stage (tools Λ) T N F)
    (P : α → Finset Party → Wire.Stage (tools Λ) T N F → Prop) : Prop :=
  Sure g (((p.serve (pass K) C).serve (beside Λ T N (fun _ => True) F) u).via (under Λ K)) fun r => P r.1.1 r.1.2 r.2
theorem Runs.mono {p : Player Λ T N F α} {C u} {P P' : α → _ → _ → Prop} (h : Runs K g p C u P) (l : ∀ a C u, P a C u → P' a C u) :
    Runs K g p C u P' := Sure.mono h fun _ => l _ _ _
theorem Runs.bind {p : Player Λ T N F α} {f : α → Player Λ T N F β} {C u P P'} (h : Runs K g p C u P)
    (l : ∀ a C u, P a C u → Runs K g (f a) C u P') : Runs K g (p >>= f) C u P' := by
  unfold Runs
  rw [serve_seq, serve_seq, via_bind]
  exact sure_bind.2 (Sure.mono h fun _ => l _ _ _)
theorem runs_wire (x : Wire.Call (tools Λ) T N F ⊕ Names) {u P} (h : Sure (pulled K g) (Wire.answer (tools Λ) T N (fun _ => True) F x u) P) :
    Sure g (((call (Sum.inl x) : Prog _ (Two (Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names) Spot.Ans) _).serve
      (beside Λ T N (fun _ => True) F) u).via (under Λ K)) P := by
  rw [serve_call]; exact sure_up h
theorem runs_ask {x : Call Λ T N F} {y : Wire.Call (tools Λ) T N F ⊕ Names} {f : Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names y → x.Ans × Finset Party}
    {C u} (e : pass K x C = f <$> call (Sum.inl y)) {P : x.Ans → _ → _ → Prop}
    (h : Sure (pulled K g) (Wire.answer (tools Λ) T N (fun _ => True) F y u) fun r => P (f r.1).1 (f r.1).2 r.2) :
    Runs K g (ask Λ T N F x) C u P := by
  unfold Runs ask
  rw [serve_call, e, serve_map, via_map]
  exact sure_map.2 (runs_wire y h)
theorem runs_pair {k} {x : Keygen.Links.Input Λ.Name Λ.Hist} (n : x.1 ≠ x.2.1) (C) (u : Wire.Stage (tools Λ) T N F) :
    Runs K g (ask Λ T N F (.pair k x)) C u fun y C' u' => y = g (.inr (.inr (.inl (k, Λ.hashed x)))) ∧ C' = C ∧ u' = u := by
  unfold Runs ask
  rw [serve_call, pass, passing, if_neg n]
  exact ⟨rfl, rfl, rfl⟩
variable (K) in
/-- The coordinator knows the keys of the fallen parties. -/
def Knows (s : Known) (u : Wire.Stage (tools Λ) T N F) : Prop := ∀ j, s j = if j ∈ fallen T N F u.2.2.2.1 then some (held K j) else none
theorem step {x : Wire.Call (tools Λ) T N F ⊕ Names} (plain : Plain x) {s C u P} (knows : Knows K s u)
    (h : Sure (pulled K g) (Wire.answer (tools Λ) T N (fun _ => True) F x u) P) :
    Runs K g (keyed Λ T N F x s) C u fun r _ u' => P (r.1, u') ∧ Knows K r.2 u' := by
  obtain ⟨b, a, w, c, l⟩ := u
  have keep {y : Call Λ T N F} {x} {f : Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names x → y.Ans}
      (e : pass K y C = (fun r => (f r, C)) <$> call (Sum.inl x)) {P : _ → Prop} {k : y.Ans → Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names x}
      (back : ∀ r, k (f r) = r) (h : Sure (pulled K g) (Wire.answer (tools Λ) T N (fun _ => True) F x (b, a, w, c, l)) P)
      (same : Sure (pulled K g) (Wire.answer (tools Λ) T N (fun _ => True) F x (b, a, w, c, l)) fun r => fallen T N F r.2.2.2.2.1 = fallen T N F c) :
      Runs K g ((fun r => (k r, s)) <$> ask Λ T N F y) C (b, a, w, c, l) fun r _ u' => P (r.1, u') ∧ Knows K r.2 u' :=
    (runs_ask e (P := fun r _ u' => P (k r, u') ∧ Knows K s u') ((h.and same).mono fun r e =>
      ⟨(back r.1).symm ▸ e.1, fun j => e.2.symm ▸ knows j⟩)).bind fun _ _ _ => id
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | _) | σ
  · obtain ⟨z, rfl⟩ := plain
    exact keep (y := .move (.oracle z)) (f := id) (k := id) rfl (fun _ => rfl) h (Keygen.Whole.Relay.sure_pos trivial rfl)
  · exact keep (y := .stream z) (f := id) (k := id) rfl (fun _ => rfl) h rfl
  · exact keep (y := .hash x) (f := id) (k := id) rfl (fun _ => rfl) h rfl
  · have e : proper K C i o = o := by
      cases o
      · obtain ⟨rfl, rfl⟩ := plain; rfl
      · rfl
    refine keep (y := .order i o) (f := id) (k := id) (by rw [pass, passing, e]; rfl) (fun _ => rfl) h ?_
    by_cases m : i ∉ Keygen.Whole.honest N (fallen T N F c)
    · exact Keygen.Whole.Relay.sure_pos m rfl
    · exact Keygen.Whole.Relay.sure_neg m (sure_map.2 (Graupel.Control.sure_all _ fun y => by cases y.1.2.1 <;> rfl))
  · have same : Sure (pulled K g) (Wire.answer (tools Λ) T N (fun _ => True) F (.inl (.fall j)) (b, a, w, c, l)) fun r =>
        fallen T N F r.2.2.2.2.1 = if r.1.isSome then insert j (fallen T N F c) else fallen T N F c := by
      by_cases m : N ≤ j.val
      · exact Keygen.Whole.Relay.sure_pos m rfl
      refine Keygen.Whole.Relay.sure_neg m ?_
      rw [signing_corrupt]
      split_ifs
      exacts [fallen_corrupt c j, rfl]
    refine (runs_ask (x := .fall j) (y := .inl (.fall j)) rfl (P := fun r _ u' => P (r.map (·.1), u') ∧
      Knows K (r.elim s fun y => update s j y.2) u') ((h.and same).mono ?_)).bind fun _ _ _ => id
    rintro ⟨_ | y, u'⟩ ⟨p, e⟩
    · exact ⟨p, fun i => (show _ = fallen T N F c from e).symm ▸ knows i⟩
    refine ⟨p, fun i => ?_⟩
    rw [show fallen T N F u'.2.2.2.1 = insert j (fallen T N F c) from e]
    by_cases m : i = j
    · rw [m, if_pos (mem_insert_self ..)]; exact update_self ..
    · exact (update_of_ne m ..).trans ((knows i).trans (if_congr (by simp [m]) rfl rfl))
  · rw [Wire.answer] at h
    rcases z with ⟨⟨n, p, q⟩, x⟩ | d
    · obtain ⟨e, ne⟩ := plain
      have lo : p = min x.1 x.2.1 := congrArg Prod.fst e
      have hi : q = max x.1 x.2.1 := congrArg Prod.snd e
      have le : p ≤ q := by rw [lo, hi]; exact min_le_max
      have pair : pairOf x = (p, q) := e.symm
      have shown (m : p ∈ fallen T N F c ∨ q ∈ fallen T N F c) : Runs K g ((some ·, s) <$> ask Λ T N F (.pair (n.elim (K.1 (p, q)) id) x)) C
          (b, a, w, c, l) fun r _ u' => P (r.1, u') ∧ Knows K r.2 u' := by
        refine (runs_pair (Λ := Λ) (x := x) ne ..).bind ?_
        rintro _ _ _ ⟨rfl, rfl, rfl⟩
        rw [if_pos (show Wire.Shown _ (.inl ((n, p, q), x) : Wire.Secret (tools Λ)) from .inr m)] at h
        exact ⟨pair ▸ h, knows⟩
      rw [keyed, knows p, knows q]
      dsimp only
      split_ifs with m m' m'
      iterate 2 simpa only [Option.map_some, Option.some_or, Option.elim_some, held, min_eq_right le, max_eq_left le] using shown (.inl m)
      · simpa only [Option.map_some, Option.map_none, Option.none_or, Option.elim_some, held, min_eq_left le, max_eq_right le] using shown (.inr m')
      · rw [if_neg (show ¬ Wire.Shown _ (.inl ((n, p, q), x) : Wire.Secret (tools Λ)) from not_or.2 ⟨le.not_gt, not_or.2 ⟨m, m'⟩⟩)] at h
        exact ⟨h, knows⟩
    · have e : Wire.Shown (fallen T N F c) (.inr d : Wire.Secret (tools Λ)) ↔ (label d).2.1 ∈ fallen T N F c := by cases d <;> rfl
      rw [keyed, knows]
      dsimp only
      split_ifs with m
      · rw [if_pos (e.2 m)] at h; exact ⟨h, knows⟩
      · rw [if_neg (mt e.1 m)] at h; exact ⟨h, knows⟩
  · exact ⟨h, knows⟩
  · refine keep (y := .names σ) (f := id) (k := id) rfl (fun _ => rfl) h ?_
    cases b
    exacts [fun _ _ _ _ => rfl, rfl]
/-- **A sure run of Wire is a sure run under keys.** -/
theorem transfer {p : Wire.Control.Player (tools Λ) T N F α} {Q} (plain : Fair Plain Q p) {s C u P} (knows : Knows K s u)
    (h : Sure (pulled K g) (p.serve (Wire.answer (tools Λ) T N (fun _ => True) F) u) P) :
    Runs K g (p.serve (keyed Λ T N F) s) C u fun r _ u' => P (r.1, u') ∧ Knows K r.2 u' := by
  induction p generalizing s C u with
  | ret a => exact ⟨h, knows⟩
  | draw q k ih => exact fun b m => ih b (plain b m) knows (h b m)
  | ask x k ih => exact Runs.bind (step plain.1 knows (sure_bind.1 h)) fun r _ _ e => ih r.1 (plain.2 _) e.2 e.1

/-! ## From fixed answers to chances -/
section
open Keygen.Links.Relay Keygen.Links.Tapes Keygen.Whole.Planting
variable (Λ K) in
def maskCell (i : Party) : Cell := .inr (.inr (.inr (ownSpot (Λ := Λ) K (.masks default i))))
variable (K) in
def errorCell (h : Λ.Hist) (i : Party) : Cell := .inr (.inr (.inr (ownSpot (Λ := Λ) K (.errors default i h))))
theorem mask_inj : Injective (maskCell Λ K) := fun _ _ e => congrArg (·.2.1) (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
theorem error_inj (h : Λ.Hist) : Injective (errorCell K h) := fun _ _ e => congrArg (·.2.1) (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
theorem mask_ne (h : Λ.Hist) (i j) : maskCell Λ K i ≠ errorCell K h j := fun e =>
  nomatch congrArg (·.2.2.2) (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
variable (Λ K T N) in
def taped (d : Keygen.Whole.Drawn) (a b : Party → Coins) : Tab Cell.Ans :=
  plant (errorCell K (dealtOn (Λ := tools Λ) T N default [] d (fun i => Keygen.Links.masks (a i).1) (d.coin 0))) b
    (plant (maskCell Λ K) a fun _ => none)
theorem taped_free (d a b z) : taped Λ T N K d a b (.inl z) = none :=
  (plant_other fun _ e => by cases e).trans (plant_other fun _ e => by cases e)
abbrev put {Z : Type} {V : Z → Type} (t : Tab V) (z : Z) (v : V z) : Tab V := update t z (some v)
def shown (t : Tab Cell.Ans) (P : Keygen.Whole.Public) : Tab Cell.Ans :=
  put (put (put (put (put (put t (.inl (.inl (.inl (.expandA P.table.ρ)))) P.A) (.inl (.inl (.inl (.halvesSk P.table.seed)))) P.halves.1)
    (.inl (.inl (.inl (.halvesOk P.table.seed)))) P.halves.2) (.inl (.inr (.projection (P.coin 1)))) P.bits)
    (.inl (.inr (.claims (P.coin 2)))) P.weights) (.inl (.inr (.forms (P.coin 3)))) P.factors
theorem worth_shown (p : Prog Cell Cell.Ans Prop) {t} (free : ∀ z, t (.inl z) = none) (ω : Fin 4 → Keygen.Whole.Coin) :
    Keygen.Links.Relay.worth Cell.law p t =
      mean Keygen.Whole.Planting.answers fun y => Keygen.Links.Relay.worth Cell.law p (shown t (withCoins ω y)) := by
  simp only [Keygen.Whole.Planting.answers, mean_bind', mean_pure']
  refine (worth_early _ p (.inl (.inl (.inl (.expandA ((ω 0).bytes 10))))) (free _)).trans (congrArg _ (funext fun A => ?_))
  refine Eq.trans ?_ (mean_unif_prod _).symm
  refine (worth_early _ p (.inl (.inl (.inl (.halvesSk ((ω 0).bytes 12))))) (by simp [free])).trans (congrArg _ (funext fun a => ?_))
  refine (worth_early _ p (.inl (.inl (.inl (.halvesOk ((ω 0).bytes 12))))) (by simp [free])).trans (congrArg _ (funext fun a' => ?_))
  refine (worth_early _ p (.inl (.inr (.projection (ω 1)))) (by simp [free])).trans (congrArg _ (funext fun b => ?_))
  refine (worth_early _ p (.inl (.inr (.claims (ω 2)))) (by simp [free])).trans (congrArg _ (funext fun w => ?_))
  exact worth_early _ p (.inl (.inr (.forms (ω 3)))) (by simp [free])
theorem own_law (z G) : mean (Cell.law (.inr (.inr (.inr z)))) G = mean (even Coins) G := congrArg (mean · G) (unif_eq _)
variable (Λ K T N) in
theorem worth_taped (p : Prog Cell Cell.Ans Prop) (d) : Keygen.Links.Relay.worth Cell.law p (fun _ => none) =
    mean (even (Party → Coins)) fun a => mean (even (Party → Coins)) fun b => mean Keygen.Whole.Planting.answers fun y =>
      Keygen.Links.Relay.worth Cell.law p (shown (taped Λ T N K d a b) (withCoins d.coin y)) := by
  rw [even_each]
  refine (worth_each _ _ (even Coins) (mask_inj (Λ := Λ) (K := K)) (fun _ => id) (fun _ => own_law _) fun _ => rfl).trans
    (congrArg _ (funext fun a => ?_))
  refine (worth_each _ _ (even Coins) (error_inj (K := K) (dealtOn (Λ := tools Λ) T N default [] d (fun i => Keygen.Links.masks (a i).1) (d.coin 0)))
    (fun _ => id) (fun _ => own_law _) fun _ => plant_other fun _ => mask_ne _ _ _).trans (congrArg _ (funext fun b => ?_))
  exact worth_shown _ (taped_free d a b) d.coin
section
variable {Z : Type} {V : Z → Type} {f : (z : Z) → V z} {t : Tab V}
theorem agrees_put {_ : DecidableEq Z} {z v} (e : f z = v) (h : Keygen.Links.Relay.Agrees f t) :
    Keygen.Links.Relay.Agrees f (update t z (some v)) := fun y u m => by
  by_cases c : y = z
  · subst c; rw [update_self] at m; exact e.trans (Option.some.inj m)
  · rw [update_of_ne c] at m; exact h y u m
theorem agrees_plant {n} {z : Fin n → Z} {y} (e : ∀ i, f (z i) = y i) (h : Keygen.Links.Relay.Agrees f t) :
    Keygen.Links.Relay.Agrees f (plant z y t) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => exact ih (fun i => e i.succ) (agrees_put (e 0) h)
end
/-- Answers that fit the table under keys fit the table of Wire. -/
theorem agrees_pulled (x : Keygen.Links.Relay.Seed) (h : Keygen.Links.Relay.Agrees g (shown (taped Λ T N K x.d x.a x.b) x.pub)) :
    Keygen.Links.Relay.Agrees (pulled (Λ := Λ) K g) (Wire.Control.lifted (x.table T N)) := by
  have tape : Keygen.Links.Relay.Agrees g (taped Λ T N K x.d x.a x.b) := fun z v m => h z v <| by
    rcases z with z | z
    · rw [taped_free] at m; cases m
    · simpa [shown] using m
  have e := tape.plant (error_inj _) fun _ => plant_other fun _ => mask_ne _ _ _
  have m := (e.2.plant mask_inj fun _ => rfl).1
  have all : Keygen.Links.Relay.Agrees (Wire.Control.pull (pulled (Λ := Λ) K g)) (x.table T N) := by
    refine agrees_put ?_ (agrees_put ?_ (agrees_put ?_ (agrees_put ?_ (agrees_put ?_ (agrees_put ?_
      (agrees_plant e.1 (agrees_plant m fun _ _ => nofun)))))))
    all_goals apply h; simp [shown, update_of_ne]
  rintro (((z | z) | z) | z | z)
  exacts [all (.inl (.inl (.inl z))), nofun, all (.inl (.inl (.inr z))), all (.inl (.inr z)), all (.inr z)]
end
/-- A program that names the shares first and then surely wins on good seeds wins at the static rate. -/
theorem rate_le (k : Unit → Player Λ T N F α) (last : α × Wire.Stage (tools Λ) T N F → Wire.Code (tools Λ) Prop)
    (h : ∀ K (x : Keygen.Links.Relay.Seed), x.d ∈ Keygen.Whole.Drawn.law.support → ∀ u g,
      Keygen.Links.Relay.Agrees (pulled (Λ := Λ) K g) (Wire.Control.lifted (x.table T N)) → x.Good T N (·.bit = 1) →
      ∀ s, At (walk T N x u (pulled K g)) ∅ (walk T N x u (pulled K g)).start s → fallen T N F s.2.2.2.1 = ∅ →
        Runs K g (k ()) ∅ s fun a _ s => Sure (pulled K g) (last (a, s)) id) :
    rate T N ∅ (·.bit = 1) ≤ (Env.random Cell.law).Pr (sample (unif Keys) >>= fun K =>
      ((Prod.fst <$> (ask Λ T N F (.names 0) >>= k).serve (pass K) ∅).serve (beside Λ T N (fun _ => True) F)
        (false, Seat.blank, (⟨fun _ _ => Sum.inl false, 0, fun _ => none⟩, fun _ => ∅), ⟨⟨View.start.table, []⟩, blank T N, ()⟩, []) >>=
          fun r => up Λ (last r)).via (under Λ K)) := by
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1 ?_
  rw [Env.ofReal_pr, Env.law_true, Keygen.Links.Relay.rate_eq]
  refine le_trans ?_ (Eq.ge (mean_pure ..))
  refine le_trans ?_ (mean_bind ..).ge
  refine le_mean _ fun K _ => le_trans ?_ (mean_bind ..).ge
  refine mean_mono _ fun d hd => le_trans ?_ (mean_bind ..).ge
  refine le_mean _ fun u _ => le_trans ?_ (worth_taped Λ T N K _ d).ge
  refine mean_mono _ fun a _ => mean_mono _ fun b _ => mean_mono _ fun y _ => Keygen.Links.Relay.le_worth _ _ fun g e c => ?_
  have run := h K ⟨d, a, b, y⟩ hd u g (agrees_pulled ⟨d, a, b, y⟩ e) c (true, fun i => { Seat.blank i with
      held := Keygen.Whole.handed N (fallen T N F (first T N F)) (mixed (fallen T N F (first T N F)) 0 u) d.whole i, round := 22 },
      (⟨fun _ _ => Sum.inl false, 0, fun _ => none⟩, fun _ => ∅), first T N F, [])
    ⟨fallen_first, nofun, rfl, fun i _ _ => ⟨⟨congrArg (fun C => ({ Seat.blank i with
      held := Keygen.Whole.handed N C (mixed C 0 u) d.whole i, round := 22 } : Seat (tools Λ))) fallen_first, fun n => absurd rfl n, rfl⟩, nofun⟩⟩
    fallen_first
  show Sure g (((Prod.fst <$> (k ()).serve (pass K) ∅).serve (beside Λ T N (fun _ => True) F) _ >>= fun r => up Λ (last r)).via (under Λ K)) id
  rw [via_bind, serve_map, via_map]
  exact sure_bind.2 (sure_map.2 (Sure.mono run fun _ => sure_up))

/-! ## The claims -/
theorem knows_none {s : Wire.Stage (tools Λ) T N F} (e : fallen T N F s.2.2.2.1 = ∅) : Knows K (fun _ => none) s :=
  fun j => (if_neg (e.symm ▸ notMem_empty j)).symm
theorem won : Won := fun Λ T N E F when two room most skip few c msg => by
  let after (y : List Keygen.Links.Part × Wire.Control.Board (tools Λ)) : Wire.Control.Player (tools Λ) T N F (Forgery types) := do
    let v ← y.1.zipIdx.foldlM (fun v y => Wire.Control.asks (tools Λ) T N F ((v.take (23 + y.2) (y.1.reply 0 0 0 0 0)).getD (pure v))) View.start
    (⟨⟨v.table.pk, committee T N⟩, msg, ·⟩) <$> Wire.Control.asks (tools Λ) T N F
      (Keygen.Whole.onOracle (Reuse.signZero v.table.pk msg (epsilon (Graupel.Control.Opens v.table.pk))))
  refine rate_le (fun _ => Prod.fst <$> (rest (tools Λ) T N F when >>= after).serve (keyed Λ T N F) fun _ => none) _
    fun K x hd u g e good s hs none => ?_
  have h := Wire.Control.walk_tied (by omega) room most x u e
  have plain : Fair Plain (fun _ => True) (rest (tools Λ) T N F when >>= after) := plain_rest.bind fun _ _ =>
    (fair_fold (fun _ _ _ => plain_asks _) _ trivial).bind fun _ _ => (plain_asks _).map fun _ => id
  have run := (Wire.Control.plays_rest (Wire.Control.fits x u) h (fun _ a b => Walk.fine h good.1 good.2 a b) skip few hs rfl rfl).bind
    (f := after) fun y s ⟨l, hs, _⟩ => by
      have := Wire.Control.plays_signs room most few c msg hd h good hs
      rwa [← l] at this
  exact (transfer plain (knows_none none) run).bind fun _ _ _ e => e.1
theorem shows : Shows := fun Λ T N E F when two room most skip few => by
  refine rate_le (fun _ => (rest (tools Λ) T N F when).serve (keyed Λ T N F) (fun _ => none) >>= _) (fun r => pure r.1)
    fun K x hd u g e good s hs none => ?_
  have h := Wire.Control.walk_tied (by omega) room most x u e
  refine (transfer plain_rest (knows_none none) (Wire.Control.plays_rest (Wire.Control.fits x u) h
    (fun _ a b => Walk.fine h good.1 good.2 a b) skip few hs rfl rfl)).bind ?_
  rintro ⟨y, known⟩ C s ⟨⟨-, hs, keys⟩, knows⟩
  let Seen (j i : Party) (r : Lines) := j ∈ Wire.Control.falling N when → i ≠ j →
    r = g (.inr (.inr (.inl (K.1 (min i j, max i j) false, Λ.hashed (min j i, max j i, .stored default)))))
  have fell : fallen T N F s.2.2.2.1 = Wire.Control.falling N when := hs.fallen
  have look (j i : Party) : Runs K g ((known j).elim (pure 0) fun k => ask Λ T N F (.pair (k.1 i false) (min j i, max j i, .stored default))) C s
      fun r C' s' => Seen j i r ∧ C' = C ∧ s' = s := by
    rw [show known j = _ from knows j, fell]
    split_ifs with m
    swap; · exact ⟨fun n => absurd n m, rfl, rfl⟩
    by_cases n : i = j
    · unfold Runs ask
      rw [Option.elim_some, serve_call, pass, passing, if_pos (by rw [n, min_self, max_self])]
      exact ⟨fun _ => absurd n, rfl, rfl⟩
    · exact (runs_pair (min_lt_max.2 (Ne.symm n)).ne C s).mono fun _ _ _ e => ⟨fun _ _ => e.1, e.2⟩
  have all {γ : Type} {n} {f : Fin n → Player Λ T N F γ} {P : Fin n → γ → Prop}
      (h : ∀ i, Runs K g (f i) C s fun r C' s' => P i r ∧ C' = C ∧ s' = s) :
      Runs K g (each n f) C s fun r C' s' => (∀ i, P i (r i)) ∧ C' = C ∧ s' = s := by
    induction n with
    | zero => exact ⟨fun i => i.elim0, rfl, rfl⟩
    | succ n ih => 
      refine (h 0).bind ?_
      rintro a _ _ ⟨e, rfl, rfl⟩
      exact (ih fun i => h i.succ).bind fun v _ _ w => And.intro (fun i => Fin.cases e w.1 i) w.2
  refine (all fun j => all fun i => look j i).bind fun r _ _ seen j l a => ?_
  have m : j ∈ Wire.Control.falling N when := mem_filter.2 ⟨mem_univ _, l, by omega⟩
  obtain ⟨z, n, e⟩ := keys j l a
  refine ⟨by rw [knows j, fell, if_pos m]; rfl, z, n, fun i p => ?_⟩
  rw [e, seen.1 j i m p.2]
  refine ((update_of_ne p.2 ..).trans (Keygen.Links.Relay.pick_pos p)).trans ?_
  show (g (.inr (.inr (.inl (K.1 (min (min j i) (max j i), max (min j i) (max j i)) false, _))))).2.2 = _
  rw [min_eq_left min_le_max, max_eq_right min_le_max, min_comm i, max_comm i]
  rfl
theorem claims : Claims := ⟨won, shows⟩
end Graupel.Adaptive.Keygen.Keyed.Control
