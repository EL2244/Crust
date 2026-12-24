import MoulinUnaided.Proof.Join.Top
import MoulinUnaided.Proof.Names.Law
import MoulinUnaided.Proof.Whole.Channels.PadTop
open Common.Hop Moulin Moulin.Engine MoulinUnaided.Box MoulinUnaided.Proof.Names
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Join
open scoped ENNReal
open Moulin.Engine (Task Tossed Top prior)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (avg_bind' avg_map avg_const avg_comm)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α β : Type} (text : Bool) (last : α → Box.State G → X Bool)

def law (p : X (β × State G)) (T : Tb) : PMF (β × State G × Tb) := (lazyT Ora.law p T).map fun r => (r.1.1, r.1.2, r.2)
theorem law_step' (p : X (β × State G)) (T) : distM 0 ((padded text last).step p T) = law p T :=
  Bridge.lawM_ofLaw _ _
theorem law_call' (x : Join.Ask G) (z : State G) (T : Tb) :
    distM 0 ((Coin.Prog.ask x .ret).serve (padded text last).upper.answer (z, T)) = law (answer x z) T :=
  (congrArg _ (bind_pure ((padded text last).upper.answer x (z, T)))).trans (law_step' text last _ _)
def setCoins (z : State G) (c : Tossed (eng G)) : State G := { z with w := (z.w.1, c) }
theorem gated_coins (z : State G) (c t) (r : Firsts G × Box.State G) : (setCoins z c).final text t (r.1, r.2, c) =
    (fun o => (o.1, setCoins o.2 c)) <$> z.final text t (r.1, r.2, z.w.2) := by
  unfold State.final
  rcases r.1 with _ | f
  · rfl
  · cases text <;> rfl
theorem answer_coins (x : {x : Call G // Outer x}) (z : State G) (c) :
    answer (.up x) (setCoins z c) = (fun o => (o.1, setCoins o.2 c)) <$> answer (.up x) z := by
  have st (x : Call G) (r : Option Msg × Box.State G) : (setCoins z c).stepped x (r.1, r.2, c) =
      (fun o => (o.1, setCoins o.2 c)) <$> z.stepped x (r.1, r.2, z.w.2) := by
    unfold State.stepped
    dsimp only
    cases trip x r.1 r.2 <;> rfl
  obtain ⟨x, h⟩ := x
  cases x
  case net | turn => simp only [answer, Join.answer, bind_map_left, _root_.map_bind]; exact bind_congr fun r => st _ r
  case unpad => rfl
  all_goals simp only [answer, Join.answer, Functor.map_map]; rfl
theorem enter_eq (v e) (z : State G) : enter false v e z = entered z.w v e >>= z.final false e.t := by
  rw [enter, entered, bind_map_left]; rfl
theorem law_coins {p p' : X (β × State G)} {c} (h : p' = (fun o => (o.1, setCoins o.2 c)) <$> p) (T) :
    law p' T = (law p T).map fun r => (r.1, setCoins r.2.1 c, r.2.2) := by
  rw [h, law, law, lazyT_map, PMF.map_comp, PMF.map_comp]; rfl
section
attribute [local irreducible] Join.enter
variable (v : Dig) (z : State G) (T : Tb)
theorem law_no (e : Entered G) (h : ¬ Takes e.t z.w.1) : law (enter false v e z) T = .pure (none, z, T) := by
  rw [enter_eq, entered_none v e z.w h]; exact PMF.pure_map _ _
theorem law_refused (a u out) (h : ¬ Takes a.t z.w.1) : law (answer (.gate v a u out) z) T = .pure (none, z, T) := by
  rw [answer, refused v a u out z.w h]; exact PMF.pure_map _ _
theorem law_some (e : Entered G) (h : Takes e.t z.w.1) : ∀ r ∈ (law (enter false v e z) T).support, r.1.isSome := fun r hr => by
  rw [law, enter_eq, lazyT_bind] at hr
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨y, hy, hq⟩ := (PMF.mem_support_bind_iff ..).1 hq
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (entered_some v e z.w T h y hy)
  refine mem_of_leaves (P := fun r : Option (Box.Party G → Option Long) × State G => r.1.isSome) ?_ _ _ hq
  rw [State.final, hf]; exact fun _ => rfl
theorem law_coin (ρ x) : law (answer (.coin ρ x) z) T = if z.w.2.length < (eng G).R then
    (unif CoinE).map fun g => (some g, setCoins z ((ρ, x, g) :: z.w.2), T) else .pure (none, z, T) := by
  have := congrArg (PMF.map fun r : Option CoinE × W G × Tb => (r.1, ({ z with w := r.2.1 } : State G), r.2.2)) (run_coin ρ x z.w T)
  rw [PMF.map_comp, apply_ite (PMF.map _), PMF.map_comp, PMF.pure_map] at this
  rw [answer, law, lazyT_map, PMF.map_comp]
  exact this
theorem law_gate {a u out} {μ : PMF _} (k : run (Join.answer (.gate v a u out) z.w) T = μ.bind fun u' => run (entered z.w v (a.entry u' out)) T) :
    law (answer (.gate v a u out) z) T = μ.bind fun u' => law (enter false v (a.entry u' out) z) T := by
  rw [answer, law, lazyT_bind, show lazyT Ora.law (Join.answer (.gate v a u out) z.w) T = _ from k, PMF.bind_bind, PMF.map_bind]
  exact congrArg _ (funext fun u' => by rw [law, enter_eq, lazyT_bind]; rfl)
theorem enter_coins (e : Entered G) (c) : enter false v e (setCoins z c) = (fun o => (o.1, setCoins o.2 c)) <$> enter false v e z := by
  simp only [enter, _root_.map_bind]; exact bind_congr fun r => gated_coins false z c e.t r
theorem lawful : Lawful := fun G α last hG hP => by
  have st {β : Type} := law_step' (β := β) false last
  refine ⟨(·.w.2), setCoins, fun t z => Takes t z.w.1, ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩,
    fun r hr => ?_, ?_, fun v e w c => ?_, fun v e w => ⟨fun h => (st _ _).trans (law_no v w.1 w.2 e h),
      fun h r hr => law_some v w.1 w.2 e h r (st _ _ ▸ hr)⟩, fun ρ v w => (law_call' false last (.coin ρ v) w.1 w.2).trans (law_coin ..),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (law_call' false last (.gate v a u out) w.1 w.2).trans ?_,
    fun v a u out w h => (law_call' false last (.gate v a u out) w.1 w.2).trans (law_refused v _ _ a u out h),
    fun v w e e' h1 h2 h3 h4 => ?_⟩, fun _ _ _ => rfl⟩
  · rw [show distM 0 (padded false last).upper.init = .pure ((), ⟨(.init, []), fun _ => none, 0⟩, fun _ => none) from
      (st _ _).trans (PMF.pure_map _ _)] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
  · rintro _ w c ⟨y, rfl⟩
    exact (st _ _).trans ((law_coins (answer_coins y w.1 c) _).trans (congrArg _ (st _ _)).symm)
  · exact (st _ _).trans ((law_coins (enter_coins v w.1 e c) _).trans (congrArg _ (st _ _)).symm)
  · refine Eq.trans ?_ (congrArg _ (funext fun u' => (st (enter false v (a.entry u' out) w.1) w.2).symm))
    by_cases ht : Takes a.t w.1.w.1
    · have hp : Passed G placing a u out := ⟨hG, hP _ h2.2.1, h1, h2, h4, h5⟩
      refine law_gate v w.1 w.2 ?_
      cases hk : a.t.kind with
      | make ρ => exact gate_make _ _ _ hp h3 ht keygenOnEngine hk h6
      | batch P home no K => exact gate_batch _ _ _ hp h3 ht batchOnEngine hk
      | hand P home no ρ => exact gate_hand _ _ _ hp h3 ht reshareOnEngine hk h6
    · exact (law_refused v _ _ a u out ht).trans
        ((congrArg _ (funext fun u' => law_no v w.1 w.2 (a.entry u' out) ht)).trans (PMF.bind_const _ _)).symm
  · have (z : State G) : enter false v e z = enter false v e' z := by
      rw [enter, enter, enter_honest v z.w.1 e e' h1 h2 h3 h4, h1]; rfl
    exact congrArg ((padded false last).step · w.2) (this w.1)
end

def spread : Auth Fp →+ Long := .mk' (fun k i => if h : i.val < 5895 then k (spotAt ⟨i, h⟩) else 0) fun a b => funext fun i => by
  dsimp only [Pi.add_apply]; split_ifs; exacts [rfl, (add_zero _).symm]
theorem getD_add {n : ℕ} (a b : Fin n → Fp) (l : List Fp) (i : ℕ) : (List.ofFn (a + b) ++ l).getD i 0 =
    (List.ofFn a ++ l).getD i 0 + if h : i < n then b ⟨i, h⟩ else 0 := by
  by_cases h : i < n
  · simp [h, List.getElem?_append_left]
  · simp [h, List.getElem?_append_right, not_lt.1 h]
theorem vec_key (a b : Auth Fp) (l : List Fp) : vec (List.ofFn (fun i => (a + b) (spotAt i)) ++ l) =
    vec (List.ofFn (fun i => a (spotAt i)) ++ l) + spread b := funext fun i => getD_add (a ∘ spotAt) (b ∘ spotAt) l i
theorem pad_map {V V' : Type} [AddCommGroup V] [AddCommGroup V'] (f : V →+ V') (π : Streams G V) (P j) :
    pad (fun a b => f (π a b)) P j = f (pad π P j) := by
  simp only [pad, map_sum, apply_ite f, map_neg, map_zero]
theorem entry_eq (s : Box.State G) (P key π j k) : s.entry P key π j k = s.entry P key 0 j k + pad π P j := by
  have : pad (0 : Streams G (Auth Fp)) P j = 0 := by simp [pad]
  rw [State.entry, State.entry, this]; abel
theorem shared_batch (s : Box.State G) (P key A π π' π'' own three) :
    shared (s.addBatch P key A π π' own three).2 π'' = (s.addBatch P key A π π'' own three).2 := by
  have e : (s.addBatch P key A π π' own three).2.runs = s.runs ++ [.batch P key] := rfl
  simp only [shared, e, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.length_append, List.length_singleton,
    Nat.add_sub_cancel]
  simp only [State.addBatch, State.start, update_idem, update_self]
  refine congrArg (fun f => ({ s with batches := _, runs := _, place := update s.place s.runs.length f } : Box.State G))
    (funext fun j => ?_)
  split_ifs <;> rfl
abbrev Pair' (G : Box.Setup) := Streams G (Long × Vec 5 Fq)
theorem avg_shift (π : Streams G (Auth Fp)) (g : Streams G Long → Streams G (Vec 5 Fq) → ℝ≥0∞) :
    avg (unif (Pair' G)) (fun p => g ((fun a b => (p a b).1) + fun a b => spread (π a b)) fun a b => (p a b).2) =
      avg (unif (Pair' G)) fun p => g (fun a b => (p a b).1) fun a b => (p a b).2 :=
  Eq.trans (congrArg _ (funext fun p => by congr; funext a b; exact (add_zero _).symm))
    (avg_equiv (Equiv.addRight fun a b => (spread (π a b), 0)) fun p : Pair' G => g (fun a b => (p a b).1) fun a b => (p a b).2)
theorem avg_swap (g : Streams G Long → Streams G (Vec 5 Fq) → ℝ≥0∞) :
    avg (unif (Pair' G)) (fun p => g (fun a b => (p a b).1) fun a b => (p a b).2) =
      avg (unif _) fun π' => avg (unif (Pair' G)) fun p => g (fun a b => (p a b).1) π' := by
  let e : Streams G (Vec 5 Fq) × Pair' G ≃ Streams G (Vec 5 Fq) × Pair' G :=
    Involutive.toPerm (fun x => (fun a b => (x.2 a b).2, fun a b => ((x.2 a b).1, x.1 a b))) fun _ => rfl
  have := avg_equiv e fun x => g (fun a b => (x.2 a b).1) x.1
  simp only [avg_prod] at this
  rw [← this]; exact (Shared.Gauss.Tool.Hyb.avg_const _ _).symm
def shownAt (t : Engine.Task (eng G)) (f : Box.Party G → Option First) (π : Streams G Long) (j : Box.Party G) : Option Long :=
  if j ∈ t.old \ G.C then some ((f j).elim 0 (fun x => vec (opening t x)) + pad π t.old j) else none
theorem enter_same (rid e) (z z' : State G) (h : z.w = z'.w) (T) (F : Option (Box.Party G → Option Long) → W G → _ → Tb → ℝ≥0∞) :
    upon (enter true rid e z) T (fun r T => F r.1 r.2.w r.2.pads T) =
      upon (enter false rid e { z' with pads := z.pads }) T fun r T => F r.1 r.2.w r.2.pads T := by
  obtain ⟨⟨k⟩, told, sh, gv, wd⟩ := e
  simp only [enter, ← h, upon_bind, if_true, Bool.false_eq_true, if_false]
  unfold Join.enter
  by_cases ht : Takes ⟨k⟩ z.w.1
  swap; · simp only [if_neg ht, State.final, Option.map_none, Option.elim_none, upon_pure]
  simp only [if_pos ht]
  cases k with
  | make ρ =>
    simp only [upon_pure, State.final, State.addKeygen, State.start, Option.map_some, Option.elim_some, upon_map, upon_sample]
    refine congrArg _ (funext fun π => ?_)
    simp only [State.finalOn, shared, List.getLast?_append, List.getLast?_singleton, Option.some_or, if_true, Bool.false_eq_true, if_false]
    congr; funext j; split_ifs <;> rfl
  | batch P home no K =>
    simp only [upon_bind, upon_pure, upon_sample, avg_prod]
    refine congrArg _ (funext₂ fun A T => congrArg _ (funext fun π => ?_))
    rw [avg_comm, avg_comm (unif (Streams G (Vec 5 Fq)))]
    refine congrArg _ (funext fun dth => ?_)
    let g (p : Streams G Long) (π' : Streams G (Vec 5 Fq)) := F (some (shownAt ⟨.batch P home no K⟩
      (fun j => ((z.w.1.addBatch P (recOf no) A 0 0 (batchOf (K / 4) ⟨⟨.batch P home no K⟩, told, sh, gv, wd⟩) fun j i y =>
        y.third (G.cls home).row A (dth j i)).1.getD fun _ => none) j) p))
      ((z.w.1.addBatch P (recOf no) A π π' (batchOf (K / 4) ⟨⟨.batch P home no K⟩, told, sh, gv, wd⟩) fun j i y =>
        y.third (G.cls home).row A (dth j i)).2, z.w.2) z.pads T
    refine Eq.trans (b := avg (unif (Pair' G)) fun p => g (fun a b => (p a b).1) fun a b => (p a b).2) ?_ ?_
    · refine (congrArg _ (funext fun π' => ?_)).trans (Shared.Gauss.Tool.Hyb.avg_const _ _)
      refine (upon_map ..).trans ((upon_sample ..).trans (congrArg _ (funext fun p => ?_)))
      simp only [State.finalOn, if_true, shared_batch, g]
      congr; funext j
      simp only [State.addBatch, State.start, Option.getD_some, shownAt]
      split_ifs <;> rfl
    · rw [avg_swap]
      refine congrArg _ (funext fun π' => (avg_shift π fun p _ => g p π').symm.trans (Eq.symm ?_))
      refine (upon_map ..).trans ((upon_sample ..).trans (congrArg _ (funext fun p => ?_)))
      simp only [State.finalOn, Bool.false_eq_true, if_false, g]
      congr; funext j
      simp only [State.addBatch, State.start, Option.getD_some, shownAt]
      split_ifs with h1 h2
      · rw [pad_add, pad_map, entry_eq _ _ _ π]
        simp only [Option.elim_some, opening, vec_key]
        exact congrArg some (add_assoc _ _ _ |>.trans (congrArg _ (add_comm _ _)))
      · exact absurd h1 h2
      · rfl
  | hand P home no ρ =>
    simp only [upon_bind, upon_pure, upon_sample]
    refine congrArg _ (funext fun π => ?_)
    let r (π) := z.w.1.addReshare P (recOf no) ρ rid True π (fun j => ((reshareOf ⟨⟨.hand P home no ρ⟩, told, sh, gv, wd⟩).1 j, upMv (gv j).2))
      (reshareOf ⟨⟨.hand P home no ρ⟩, told, sh, gv, wd⟩).2 fun j =>
        ((reshareOf ⟨⟨.hand P home no ρ⟩, told, sh, gv, wd⟩).2 j).2.sent (Least P j) (upMv (wd j))
    let g (p : Streams G Long) (_ : Streams G (Vec 5 Fq)) := F (some (shownAt ⟨.hand P home no ρ⟩ ((r 0).1.getD fun _ => none) p))
      ((r π).2, z.w.2) z.pads T
    refine Eq.trans (b := avg (unif (Pair' G)) fun p => g (fun a b => (p a b).1) fun a b => (p a b).2) ?_
      ((avg_shift π g).symm.trans (Eq.symm ?_))
    all_goals refine (upon_map ..).trans ((upon_sample ..).trans (congrArg _ (funext fun p => ?_)))
    · simp only [State.finalOn, if_true, g, r, shared, State.addReshare, State.start, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.getD_some]
      congr; funext j
      simp only [shownAt]
      split_ifs <;> rfl
    · simp only [State.finalOn, Bool.false_eq_true, if_false, g]
      congr; funext j
      simp only [r, State.addReshare, State.start, Option.getD_some, shownAt]
      split_ifs with h1 h2
      · rw [pad_add, pad_map, entry_eq _ _ _ π]
        simp only [Option.elim_some, opening, vec_key]
        exact congrArg some (add_assoc _ _ _ |>.trans (congrArg _ (add_comm _ _)))
      · exact absurd h1 h2
      · rfl
theorem answer_bare (x : Join.Ask G) (z : State G) (v T) (F : Reply x → W G → _ → Tb → ℝ≥0∞) :
    upon (answer x z) T (fun r T => F r.1 r.2.w r.2.pads T) = upon (answer x { z with bare := v }) T fun r T => F r.1 r.2.w r.2.pads T :=
  have e (z : State G) := (avg_kern' answer x (z, T) _).symm.trans (answer_eq T x z fun r => F r.1 r.2.1.1 r.2.2 r.2.1.2)
  (e z).trans (e { z with bare := v }).symm
theorem same : Same := fun G α last B => by
  rw [tops, tops, chance_on, chance_on]
  refine congrArg ENNReal.toReal ((lazy_run Ora.law (padded true last).around (padded true last).last ..).trans (Eq.trans ?_
    (lazy_run Ora.law (padded false last).around (padded false last).last ..).symm))
  refine val_eq_rel (fun z t : State G × Tb => z.1.w = t.1.w ∧ z.1.pads = t.1.pads ∧ z.2 = t.2) (fun a z t h => ?_)
    (fun x z t F F' h hF => ?_) _ _ _ ⟨rfl, rfl, rfl⟩
  · show lazy _ (last a z.1.w.1) z.2 true = lazy _ (last a t.1.w.1) t.2 true
    rw [h.1, h.2.2]
  obtain ⟨⟨w, f, v⟩, T⟩ := z
  obtain ⟨⟨_, _, v'⟩, _⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ : w = _ ∧ f = _ ∧ T = _ := h
  have l (r z T) : F (r, z, T) = F' (r, ⟨z.w, z.pads, 0⟩, T) := hF _ _ _ ⟨rfl, rfl, rfl⟩
  have l' (r z T) : F' (r, z, T) = F' (r, ⟨z.w, z.pads, 0⟩, T) := (hF r (z, T) _ ⟨rfl, rfl, rfl⟩).symm.trans (l ..)
  refine (avg_kern' (padded true last).around ..).trans (Eq.trans ?_ (avg_kern' (padded false last).around ..).symm)
  refine (congrArg _ (funext₂ fun (r : x.Reply (face G) × State G) T => l r.1 r.2 T)).trans
    (Eq.trans ?_ (congrArg _ (funext₂ fun (r : x.Reply (face G) × State G) T => l' r.1 r.2 T)).symm)
  cases x with
  | base y => exact answer_bare y ⟨w, f, v⟩ v' T fun r w f T => F' (r, ⟨w, f, 0⟩, T)
  | enter rid e => exact enter_same rid e ⟨w, f, v⟩ ⟨w, f, v'⟩ rfl T fun r w f T => F' (r, ⟨w, f, 0⟩, T)
  | draw e q => exact (upon_map ..).trans (Eq.symm ((upon_map T (·, (⟨w, f, v'⟩ : State G)) (sample (q.pmf e)) _).trans rfl))
end MoulinUnaided.Whole.PadLayer
