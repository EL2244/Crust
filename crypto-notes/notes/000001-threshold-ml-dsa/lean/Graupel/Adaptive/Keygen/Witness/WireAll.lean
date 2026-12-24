import Graupel.Adaptive.Keygen.Witness.WireRun
import Graupel.Adaptive.Keygen.Proof.Plays.Sum
/-! # Real messages with falls: the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_random)
open Graupel.Keygen.Whole (View Held handed honest)
open Graupel.Keygen.Whole.Control (rate)
open Graupel.Keygen.Links (Tools Seat Coins)
open Graupel.Keygen.Links.Relay (Walk Spots)
open _root_.Graupel.Adaptive.Keygen.One (mem_fallen fallen_first signing_corrupt fallen_corrupt)
open scoped ENNReal
variable {Λ : Tools} {E : Evaluator} {F : Primitives E} {g : (z : Cell Λ) → z.Ans} {W : Walk Λ} {α β : Type} {when : Party → ℕ}

/-! ## The run -/
section
variable (f : Fits g W) (h : W.Tied) (fine : ∀ ι, 23 ≤ ι → ι ≤ 31 → W.Fine ι) (skip : ∀ j, when j ≠ 30) (few : #(falling W.N when) < W.T)
  {u : Stage Λ W.T W.N F}
include f h fine skip few
theorem plays_turns {k} (hk : k ≤ 9) (hu : At W ∅ (W.spot 23) u) :
    Plays F g W ((List.range' 23 k).foldlM (turn Λ W.T W.N F when) ([], W.said 23, fun _ => none)) u fun y u' =>
      y.1 = W.parts k ∧ y.2.1 = W.said (23 + k) ∧ (∀ i, Kept W (down when W.N (23 + k) 0) i (W.spot (23 + k) i) (y.2.2 i)) ∧
        At W (down when W.N (23 + k) 0) (W.spot (23 + k)) u' := by
  induction k with
  | zero =>
    have e : down when W.N 23 0 = ∅ := eq_empty_of_forall_notMem fun j m => by rw [mem_down] at m; omega
    exact ⟨rfl, rfl, fun i => e ▸ (if_neg fun m => notMem_empty i m.2).mpr rfl, e ▸ hu⟩
  | succ k ih =>
    rw [List.range'_1_concat, List.foldlM_append]
    refine (ih (by omega)).bind ?_
    rintro ⟨_, _, b⟩ u ⟨rfl, rfl, kept, hu⟩
    rw [List.foldlM_cons]
    refine Plays.bind (P := _) ((plays_falls f (by omega) (by omega) skip few hu kept).bind fun b u e => Plays.map ?_) fun _ _ => id
    rw [Walk.sums_eq h (by omega) (by omega)]
    refine (plays_round f e.1 (A' := W.spot (23 + k + 1)) (m := W.said (23 + k + 1)) (fun i => (e.2 i).1) (fun _ => rfl)
      (.inr fun _ => ⟨_, _, _, rfl⟩) fun i => ?_).mono fun r u e => ⟨(Walk.parts_succ k).symm, e.1, down_next when _ _ ▸ e.2⟩
    split_ifs with l
    exacts [by rw [Walk.said, if_pos l]; exact Walk.does_round h (by omega) (by omega) l (fine _ (by omega) (by omega)), if_neg l]
/-- **The run of the relay**, once the shares are named. -/
theorem plays_rest (hu : At W ∅ W.start u) (name : W.name = default) (past : W.past = []) :
    Plays F g W ((each 128 fun i => order Λ W.T W.N F (fun _ => none) i (.begin default [] default 0)) >>= fun m =>
      (List.range' 23 9).foldlM (turn Λ W.T W.N F when) ([], fun i => (m i).1, fun _ => none) >>= fun y =>
        (y.1, ·) <$> falls Λ W.T W.N F when 32 y.2.2) u fun y u' => y.1 = W.parts 9 ∧ At W (falling W.N when) (W.spot 32) u' ∧
      ∀ i, i.val < W.N → when i = 32 → ∃ x ∈ y.2 i, x.2.2 = W.secrets W.T (W.seat 32 i) := by
  refine (plays_round f hu (A' := W.spot 23) (m := W.said 23) (fun i => (if_neg fun m => notMem_empty i m.2).mpr rfl) (fun _ => rfl)
    (.inl rfl) fun i => ?_).bind fun r u e => ?_
  · split_ifs with l
    · have := Walk.does_first h (j := i) (t := (W.view 32).table) (keys := 0)
      rw [name, past, f.names] at this
      rw [Walk.said, if_pos l]; exact this
    · exact if_neg l
  rw [e.1]
  refine (plays_turns f h fine skip few le_rfl e.2.2).bind fun y u e => Plays.map
    ((plays_falls f (by omega) le_rfl skip few e.2.2.2 e.2.2.1).mono fun b u x => ⟨e.1, ?_, fun i l a => (x.2 i).2 l a _ rfl⟩)
  have : down when W.N 32 128 = falling W.N when := Finset.ext fun j => by
    have := j.isLt; simp only [mem_down, falling, mem_filter, mem_univ, true_and]; omega
  exact this ▸ x.1
end
theorem plays_asks {p : Keygen.Whole.Code α} {P} (e : W.g = pull g) (h : Sure W.shown p P) (u : Stage Λ W.T W.N F) :
    Plays F g W (asks Λ W.T W.N F p) u fun a u' => P a ∧ u' = u := by
  rw [show W.shown = fun z => pull g (.inl (.inl z)) from funext fun z => congrFun e _] at h
  obtain ⟨b, s, w, c, l⟩ := u
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih =>
    rcases z with z | z
    exacts [sure_bind.2 (Keygen.Whole.Relay.sure_pos trivial (ih _ h)), ih _ h]
theorem plays_view (e : W.g = pull g) (h : W.Tied) {k} (hk : k ≤ 9) (u : Stage Λ W.T W.N F) :
    Plays F g W ((W.parts k).zipIdx.foldlM (fun v y => asks Λ W.T W.N F ((v.take (23 + y.2) (y.1.reply 0 0 0 0 0)).getD (pure v))) View.start) u
      fun a u' => a = W.view (23 + k) ∧ u' = u := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨q, x, hq⟩ := Walk.moves h (ι := 23 + k) (by omega) (by omega)
    rw [Walk.parts_succ, List.zipIdx_append, List.foldlM_append]
    refine (ih (by omega)).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, zero_add, Walk.parts_length, x, Option.getD_some, bind_pure]
    exact plays_asks e hq _

/-! ## From fixed answers to chances -/
/-- A table of the static game, as a table of this game. -/
def lifted (t : Tab (Spots.Ans (Λ := Λ))) : Tab (Cell.Ans Λ)
  | .inl (.inl (.inl z)) => t (.inl (.inl (.inl z))) | .inl (.inl (.inr _)) => none | .inl (.inr z) => t (.inl (.inl (.inr z)))
  | .inr (.inl z) => t (.inl (.inr z)) | .inr (.inr z) => t (.inr z)
theorem put_ne {ι : Type} {V : ι → Type} {_ : DecidableEq ι} {a b : ι} (h : a ≠ b) (v : V b) (f : (i : ι) → V i) : update f b v a = f a :=
  update_of_ne h v f
theorem put_self {ι : Type} {V : ι → Type} {_ : DecidableEq ι} (a : ι) (v : V a) (f : (i : ι) → V i) : update f a v a = v := update_self a v f
open Keygen.Links.Relay in
theorem lifted_early (p : Code Λ Prop) (t : Tab (Spots.Ans (Λ := Λ))) (z) (e : t z = none) :
    Keygen.Links.Relay.worth (Cell.law Λ) p (lifted t) = mean (law z) fun v => Keygen.Links.Relay.worth (Cell.law Λ) p (lifted (update t z (some v))) := by
  rcases z with ((z | z) | z) | z
  on_goal 1 => refine (worth_early _ p (.inl (.inl (.inl z))) e).trans (congrArg _ (funext fun v => congrArg _ (funext fun y => ?_)))
  on_goal 2 => refine (worth_early _ p (.inl (.inr z)) e).trans (congrArg _ (funext fun v => congrArg _ (funext fun y => ?_)))
  on_goal 3 => refine (worth_early _ p (.inr (.inl z)) e).trans (congrArg _ (funext fun v => congrArg _ (funext fun y => ?_)))
  on_goal 4 => refine (worth_early _ p (.inr (.inr z)) e).trans (congrArg _ (funext fun v => congrArg _ (funext fun y => ?_)))
  all_goals
    rcases y with ((y | y) | y) | y | y <;> simp only [lifted] <;> first
      | (refine (put_ne ?_ ..).trans (Eq.symm (put_ne ?_ _ t)) <;> simp <;> done)
      | (refine put_ne ?_ ..; simp)
      | (by_cases a : y = z
         · subst a; exact (put_self ..).trans (Eq.symm (put_self _ _ t))
         · exact (put_ne (by simpa using a) ..).trans (Eq.symm (put_ne (by simpa using a) _ t)))
section
open Keygen.Links.Relay Keygen.Links.Tapes Keygen.Whole.Planting
variable {V : Tab (Spots.Ans (Λ := Λ)) → ℝ≥0∞} (early : ∀ t z, t z = none → V t = mean (law z) fun v => V (update t z (some v)))
include early
theorem early_each {n} {t} (μ : PMF β) {z : Fin n → Spots Λ} (hz : Injective z) (c : (i : Fin n) → β → (z i).Ans)
    (hc : ∀ i G, mean (law (z i)) G = mean μ fun b => G (c i b)) (free : ∀ i, t (z i) = none) :
    V t = mean (each n fun _ => μ) fun a => V (plant z (fun i => c i (a i)) t) := by
  induction n generalizing t with
  | zero => exact Eq.symm (mean_pure Fin.elim0 fun _ => V t)
  | succ n ih =>
    rw [early t (z 0) (free 0), hc, each_succ, mean_bind']
    refine congrArg _ (funext fun b => ?_)
    rw [ih (hz.comp (Fin.succ_injective n)) (fun i => c i.succ) (fun i => hc i.succ)
      fun i => (update_of_ne (hz.ne (Fin.succ_ne_zero i)) ..).trans (free _), mean_bind']
    exact congrArg _ (funext fun a => by rw [mean_pure']; rfl)
theorem early_showing {t} (free : ∀ z, t (.inl z) = none) (ω : Fin 4 → Keygen.Whole.Coin) :
    V t = mean Keygen.Whole.Planting.answers fun y => V (showing t (withCoins ω y)) := by
  simp only [Keygen.Whole.Planting.answers, mean_bind', mean_pure']
  refine (early _ (.inl (.inl (.inl (.expandA ((ω 0).bytes 10))))) (free _)).trans (congrArg _ (funext fun A => ?_))
  refine Eq.trans ?_ (mean_unif_prod _).symm
  refine (early _ (.inl (.inl (.inl (.halvesSk ((ω 0).bytes 12))))) (by simp [free])).trans (congrArg _ (funext fun a => ?_))
  refine (early _ (.inl (.inl (.inl (.halvesOk ((ω 0).bytes 12))))) (by simp [free])).trans (congrArg _ (funext fun a' => ?_))
  refine (early _ (.inl (.inl (.inr (.projection (ω 1))))) (by simp [free])).trans (congrArg _ (funext fun b => ?_))
  refine (early _ (.inl (.inl (.inr (.claims (ω 2))))) (by simp [free])).trans (congrArg _ (funext fun w => ?_))
  exact early _ (.inl (.inl (.inr (.forms (ω 3))))) (by simp [free])
theorem early_seeds (T N d) : V (fun _ => none) = mean (even (Party → Coins)) fun a => mean (even (Party → Coins)) fun b =>
    mean Keygen.Whole.Planting.answers fun y => V (Keygen.Links.Relay.Seed.table T N ⟨d, a, b, y⟩) := by
  rw [even_each]
  refine (early_each early (even Coins) maskAt_inj (fun _ => id) (fun _ _ => congrArg (mean · _) (unif_eq _)) fun _ => rfl).trans
    (congrArg _ (funext fun a => ?_))
  refine (early_each early (even Coins) (errorAt_inj (dealtOn T N default [] d (fun i => Keygen.Links.masks (a i).1) (d.coin 0))) (fun _ => id)
    (fun _ _ => congrArg (mean · _) (unif_eq _)) fun _ => plant_other fun _ => maskAt_ne _ _ _).trans (congrArg _ (funext fun b => ?_))
  exact early_showing early (fun _ => tapes_free T N d a b fun _ => nofun) d.coin
end
theorem agrees_pull {t : Tab (Spots.Ans (Λ := Λ))} (h : Keygen.Links.Relay.Agrees g (lifted t)) : Keygen.Links.Relay.Agrees (pull g) t := fun z => by
  rcases z with ((z | z) | z) | z
  exacts [h (.inl (.inl (.inl z))), h (.inl (.inr z)), h (.inr (.inl z)), h (.inr (.inr z))]
variable {T N : ℕ}
/-- The walk on the seed x, with the shares that u gives. -/
def walk (T N : ℕ) (x : Keygen.Links.Relay.Seed) (u : Party → Held) (g : (z : Cell Λ) → z.Ans) : Walk Λ :=
  { x.walk T N (pull g) (fun _ => False) True with held := handed N ∅ (mixed ∅ 0 u) x.d.whole }
theorem walk_tied (pos : 0 < T) (room : T ≤ N) (most : N ≤ 128) (x : Keygen.Links.Relay.Seed) (u) (e : Keygen.Links.Relay.Agrees g (lifted (x.table T N))) : (walk T N x u g).Tied := by
  have h := x.tied pos room most (agrees_pull e) (fun _ => False) True
  refine ⟨pos, room, most, h.fair, ?_, h.masks, h.errors, h.gives, h.coins⟩
  have m : Keygen.Whole.lead N ∅ ∈ ({j | j.val < N} : Finset Party) :=
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 (Plays.lead_mem (C := ∅) room most pos).1).2.1⟩
  show ∑ j with j.val < N, handed N ∅ (mixed ∅ 0 u) x.d.whole j = x.d.whole
  rw [← add_sum_erase _ _ m, handed, if_pos rfl, sum_congr (g := fun j => mixed ∅ 0 u (some j)) rfl fun j hj =>
    (show handed N ∅ (mixed ∅ 0 u) x.d.whole j = _ from if_neg (ne_of_mem_erase hj)),
    show mixed ∅ 0 u none = 0 from rfl, sub_zero, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  refine congrArg (_ + Finset.sum · _) ?_
  ext j; simp only [mem_erase, mem_filter, mem_univ, true_and, and_comm]
/-- A program that names the shares first and then surely wins on good seeds wins at the static rate. -/
theorem rate_le (k : Unit → Player Λ T N F α) (last : α × Stage Λ T N F → Code Λ Prop)
    (h : ∀ x : Keygen.Links.Relay.Seed, x.d ∈ Keygen.Whole.Drawn.law.support → ∀ u g, Keygen.Links.Relay.Agrees g (lifted (x.table T N)) → x.Good T N (·.bit = 1) →
      ∀ s : Stage Λ T N F, At (walk T N x u g) ∅ (walk T N x u g).start s → Plays F g (walk T N x u g) (k ()) s fun a s => Sure g (last (a, s)) id) :
    rate T N ∅ (·.bit = 1) ≤ (Env.random (Cell.law Λ)).Pr (((call (Sum.inr 0) >>= k : Player Λ T N F α).serve (answer Λ T N (fun _ => True) F)
      (false, Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅), ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])) >>= last) := by
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1 ?_
  rw [Env.ofReal_pr, Env.law_true, Keygen.Links.Relay.rate_eq]
  refine le_trans ?_ (Eq.ge (mean_pure ..))
  refine le_trans ?_ (mean_bind ..).ge
  refine mean_mono _ fun d hd => le_trans ?_ (mean_bind ..).ge
  have free : lifted (Λ := Λ) (fun _ => none) = fun _ => none := funext fun y => by rcases y with ((y | y) | y) | y | y <;> rfl
  have seeds (p : Code Λ Prop) := (early_seeds (lifted_early p) T N d).ge
  rw [free] at seeds
  refine le_mean _ fun u _ => le_trans ?_ (seeds _)
  refine mean_mono _ fun a _ => mean_mono _ fun b _ => mean_mono _ fun y _ => Keygen.Links.Relay.le_worth _ _ fun g e c => ?_
  refine sure_bind.2 (h ⟨d, a, b, y⟩ hd u g e c _ ⟨fallen_first, nofun, rfl, fun i _ _ => ⟨⟨?_, fun n => absurd rfl n, rfl⟩, nofun⟩⟩)
  exact congrArg (fun C => ({ Seat.blank i with held := handed N C (mixed C 0 u) d.whole i, round := 22 } : Seat Λ)) fallen_first
theorem fits (x : Keygen.Links.Relay.Seed) (u) : Fits g (walk T N x u g) := ⟨rfl, rfl, rfl, rfl⟩

/-! ## The claims -/
theorem ends : Ends := fun Λ T N E F when two room most skip few => by
  beta_reduce
  rw [reach, relay, LawfulMonad.bind_assoc]
  refine rate_le _ (fun r => pure _) fun x _ u g e good s hs => ?_
  have h := walk_tied (by omega) room most x u e
  refine (plays_rest (fits x u) h (fun _ a b => Walk.fine h good.1 good.2 a b) skip few hs rfl rfl).bind fun y s ⟨_, hs, keys⟩ => Plays.map ?_
  have look (j i : Party) : Sure g ((ask Λ T N F (.look (.inl ((default, min j i, max j i), min j i, max j i, .stored default)))).serve
      (answer Λ T N (fun _ => True) F) s) fun r => r.2 = s ∧ (j ∈ falling N when →
        r.1 = some (g (.inr (.inr (.inl ((default, min j i, max j i), min j i, max j i, .stored default)))))) := by
    obtain ⟨b, s, w, c, l⟩ := s
    refine sure_bind.2 ?_
    by_cases m : Shown (fallen T N F c) (.inl ((default, min j i, max j i), min j i, max j i, .stored default) : Secret Λ)
    · exact Keygen.Whole.Relay.sure_pos m ⟨rfl, fun _ => rfl⟩
    · refine Keygen.Whole.Relay.sure_neg m ⟨rfl, fun n => (m ?_).elim⟩
      exact pair_mem ((show fallen T N F c = falling N when from hs.fallen).symm ▸ n) i
  let Seen (j i : Party) (r : Option Keygen.Links.Lines) := j ∈ falling N when →
    r = some (g (.inr (.inr (.inl ((default, min j i, max j i), min j i, max j i, .stored default)))))
  refine Sure.mono (Keygen.Whole.Relay.sure_each (I := fun _ u => u = s) (P := fun j r _ => ∀ i, Seen j i (r i)) (fun j u e => ?_) rfl) ?_
  · subst e
    exact Sure.mono (Keygen.Whole.Relay.sure_each (I := fun _ v => v = u) (P := fun i r _ => Seen j i r) (fun i v e => by
      subst e; exact (look j i).mono fun r x => ⟨x.1, x.2, fun _ _ _ => id⟩) rfl) fun r x => ⟨x.1, x.2, fun _ _ _ => id⟩
  rintro ⟨r, _⟩ ⟨rfl, seen⟩
  refine ⟨hs.fallen, fun i l n => congrArg Seat.round (hs.honest i l n).1.1, fun j l a => ?_⟩
  obtain ⟨z, m, e⟩ := keys j l a
  refine ⟨z, m, fun i p => ⟨_, seen j i (mem_filter.2 ⟨mem_univ _, l, by omega⟩), ?_⟩⟩
  rw [e]
  exact (update_of_ne p.2 ..).trans (Keygen.Links.Relay.pick_pos p)
/-- After the run, the forger signs, and the signature counts. -/
theorem plays_signs (room : T ≤ N) (most : N ≤ 128) (few : #(falling N when) < T) (c msg) {x : Keygen.Links.Relay.Seed}
    (hd : x.d ∈ Keygen.Whole.Drawn.law.support) {u} (h : (walk T N x u g).Tied) (good : x.Good T N (·.bit = 1)) {s : Stage Λ T N F}
    (hs : At (walk T N x u g) (falling N when) ((walk T N x u g).spot 32) s) : Plays F g (walk T N x u g) (do
      let v ← ((walk T N x u g).parts 9).zipIdx.foldlM (fun v y => asks Λ T N F ((v.take (23 + y.2) (y.1.reply 0 0 0 0 0)).getD (pure v))) View.start
      (⟨⟨v.table.pk, committee T N⟩, msg, ·⟩) <$> asks Λ T N F
        (Keygen.Whole.onOracle (Reuse.signZero v.table.pk msg (epsilon (Graupel.Control.Opens v.table.pk))))) s fun f s =>
      Sure g (((∃ i, (s.2.1 i).round = 32) ∧ ·) <$> onAsk Λ (onQuery ((model F T N).forged 4 (Count.new T N F c s.2.2.2.2) f s.2.2.2.1))) id := by
  refine (plays_view rfl h le_rfl s).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨i, hi⟩ : (honest N (falling N when)).Nonempty := ⟨_, (Plays.lead_mem room most few).1⟩
  have at' := hs.honest i (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2
  have o := epsilon_spec (p := Graupel.Control.Opens ((walk T N x u g).view 32).table.pk)
    ⟨_, Keygen.Whole.Relay.opens_at (x := (walk T N x u g).streams) (K := 0) hd good.2⟩
  let g' (z : Ask) : z.Ans := g (.inl z)
  refine Plays.map ((plays_asks (W := walk T N x u g) rfl (P := fun σ => Sure (Adaptive.Control.oraOf (Keygen.Control.onSigning g')) (accepts (fun x => call (Oracle.H x)) 55 _ msg σ) id)
    (Sure.via (g := Adaptive.Control.oraOf (Keygen.Control.onSigning g')) (g' := (walk T N x u g).shown)
      (r := fun z => call (Sum.inl z)) (fun _ => rfl)
      ((Reuse.sure_signZero _).mono fun _ e => e ▸ Reuse.signedZero_accepted o)) _).mono ?_)
  rintro σ ⟨b, s, w, k, l⟩ ⟨valid, rfl⟩
  exact sure_map.2 (Sure.via (g := g') (fun _ => rfl) ((Keygen.Control.sure_counts hs.quiet (congrArg Table.pk (at'.2 _ rfl).2)
    (hs.fallen ▸ few) c _ valid).mono fun _ v => ⟨⟨i, congrArg Seat.round at'.1.1⟩, v⟩))
theorem won : Won := fun Λ T N E F when two room most skip few c msg => by
  rw [forge, forging, relay, LawfulMonad.bind_assoc]
  refine rate_le _ _ fun x hd u g e good s hs => ?_
  have h := walk_tied (by omega) room most x u e
  refine (plays_rest (fits x u) h (fun _ a b => Walk.fine h good.1 good.2 a b) skip few hs rfl rfl).bind fun y s ⟨l, hs, _⟩ => ?_
  rw [l]
  exact plays_signs room most few c msg hd h good hs
theorem opens : Opens := fun Λ T N E F a z two lt hid shown => by
  have none : ¬ Shown (fallen T N F (first T N F)) z := fallen_first ▸ hid
  refine (ENNReal.ofReal_eq_one ..).1 ?_
  rw [reach, Env.ofReal_pr, Env.law_true]
  refine (mean_pure ..).trans (le_antisymm (mean_le_one _ fun _ => ind_le_one _) ((ind_pos trivial).ge.trans
    (Keygen.Links.Relay.le_worth _ _ fun g _ _ => sure_map.2 ?_)))
  refine sure_bind.2 (Keygen.Whole.Relay.sure_neg none (sure_bind.2 (Keygen.Whole.Relay.sure_neg (by omega) ?_)))
  have e := signing_corrupt (T := T) (N := N) (F := F) a (first T N F) []
  rw [fallen_first, if_pos ⟨by rw [card_empty]; omega, notMem_empty _⟩] at e
  erw [e]
  refine sure_bind.2 ?_
  refine sure_bind.2 ?_
  refine Keygen.Whole.Relay.sure_pos ?_ ?_
  swap; · exact ⟨rfl, rfl, rfl⟩
  erw [fallen_corrupt, fallen_first]
  exact shown
theorem claims : Claims := ⟨ends, won, opens⟩
end Graupel.Adaptive.Keygen.Wire.Control
