import Moulin.Proof.Majority.String.AfterNat
import MoulinUnaided.Proof.Whole.Channels.AfterCarry
open MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open Moulin.Proof.Box (Ora X)
open MoulinUnaided.Whole.CheckLayer (Reading up Reply Low Log net look ran waived Notes padded takes sets sets_of sets_ran map_congr Only)
variable {G : Setup} {α γ δ σ σ' Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {r : ℕ} {j : Party G}

theorem yields_of_map {p : Prog Q R γ} {f f' : γ → δ} (e : f <$> p = f' <$> p) : Yields (fun a => f a = f' a) p := by
  induction p with
  | ret a => exact Prog.ret.inj e
  | draw q k ih => exact fun b => ih b (congrFun (eq_of_heq (Prog.draw.inj e).2.2) b)
  | ask x k ih => exact fun b => ih b (congrFun (eq_of_heq (Prog.ask.inj e).2) b)
theorem yields_all {I : Sort*} {p : Prog Q R γ} {P : I → γ → Prop} (h : ∀ i, Yields (P i) p) : Yields (fun a => ∀ i, P i a) p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b fun i => h i b
  | ask x k ih => exact fun b => ih b fun i => h i b
theorem yields_true (p : Prog Q R γ) : Yields (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem yields_and {p : Prog Q R γ} {P P' : γ → Prop} (h : Yields P p) (h' : Yields P' p) : Yields (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem bind_same {P : γ → Prop} {p : Prog Q R γ} (hp : Yields P p) {f f' : γ → Prog Q R δ} (h : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
theorem serve_map {a : (x : Q') → σ' → Prog Q R (R' x × σ')} {b : (x : Q') → σ → Prog Q R (R' x × σ)} (ψ : σ → σ') {I : σ → Prop}
    (e : ∀ x s, I s → a x (ψ s) = (fun o => (o.1, ψ o.2)) <$> b x s) (hI : ∀ x s, I s → Yields (fun o => I o.2) (b x s))
    (p : Prog Q' R' γ) (s : σ) (hs : I s) : p.serve a (ψ s) = (fun o => (o.1, ψ o.2)) <$> p.serve b s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s hs)
  | ask x k ih =>
    show a x _ >>= _ = _ <$> (b x s >>= _)
    rw [e x s hs, bind_map_left, _root_.map_bind]
    exact bind_same (hI x s hs) fun o h => ih _ _ h

variable {β β' : ℕ → Reading G} {K : ℕ → ComKeys (eng G)} {log : Log G} {n : Notes G} {z : PadLayer.State G}
theorem net_idle (h : z.w.1.runs[r]? = none) (y : Item G) : PadLayer.answer (net r j y) z = pure ((none, none), z) := by
  refine (bind_map_left (fun o : Option Msg × Box.State G => (o.1, o.2, z.w.2)) _ (z.stepped (.net r j y))).trans ?_
  have e : Box.answer (.net r j y) z.w.1 = pure (none, z.w.1) := by
    show z.w.1.inRun r _ = _
    rw [State.inRun, h]; rfl
  have t : trip (.net r j y) none z.w.1 = none := by
    simp only [trip, Option.bind_eq_bind, Option.bind_none, Option.bind_fun_none]
  rw [e, pure_bind, State.stepped, t]; rfl
theorem relay_idle (h : z.w.1.runs[r]? = none) (L : Seen G) :
    PadLayer.answer (.up ⟨.relay r j L, trivial⟩) z = pure ((none, none), z) := by
  show _ <$> _ <$> z.w.1.inRun r _ = _
  rw [State.inRun, h]; rfl
theorem takes_idle (h : z.w.1.runs[r]? = none) (b : Reading G) (k : ComKeys (eng G)) (y : Item G) (L P) :
    (takes b k r j y L P log).serve (commits K false CheckLayer.padded) (n, z) = pure ((((none, none), []), log), n, z) := by
  have go {γ : Type} (y : Item G) (f : Option Msg × Option Long → Prog (Low G) Low.Reply γ) :
      (Prog.ask (Low.pass (net r j y)) f).serve (commits K false CheckLayer.padded) (n, z) =
        (f (none, none)).serve (commits K false CheckLayer.padded) (n, z) := by
    show (_ <$> PadLayer.answer (net r j y) z) >>= _ = _
    rw [net_idle h]; rfl
  cases y with
  | sums | opened =>
    refine (go _ _).trans ?_
    simp only [Prog.bind, reduceCtorEq, if_false]; rfl
  | coms l =>
    rw [takes]; split_ifs
    exacts [go _ _, rfl]
  | opens l yq =>
    rw [takes]; split_ifs
    exacts [go _ _, rfl]
  | _ => exact go _ _
theorem host_agree (e : ∀ r < z.w.1.runs.length, β' r = β r) (x : Ask G) :
    Prod.snd <$> host β' K false CheckLayer.padded x (log, n, z) = Prod.snd <$> host β K false CheckLayer.padded x (log, n, z) := by
  rcases x with ⟨x, h⟩ | _ | _
  · cases x with
    | net r j y =>
      by_cases c : r < z.w.1.runs.length
      · simp only [host, layer, e r c]
      · have c := List.getElem?_eq_none (Nat.le_of_not_lt c)
        have (β : ℕ → Reading G) : host β K false CheckLayer.padded (net r j y) (log, n, z) = pure (((none, none), []), log, n, z) := by
          simp only [host, layer]
          split_ifs
          · rfl
          exact congrArg (_ <$> ·) (takes_idle c ..)
        exact congrArg _ ((this _).trans (this _).symm)
    | relay r j L =>
      by_cases c : r < z.w.1.runs.length
      · simp only [host, layer]; rw [e r c]
      · have c := List.getElem?_eq_none (Nat.le_of_not_lt c)
        have (β : ℕ → Reading G) : host β K false CheckLayer.padded (.up ⟨.relay r j L, h⟩) (log, n, z) =
            pure (((none, none), []), log, n, z) := by
          show _ <$> ((_ <$> PadLayer.answer (.up ⟨.relay r j _, trivial⟩) z) >>= _) = _
          rw [relay_idle c]; rfl
        exact congrArg _ ((this _).trans (this _).symm)
    | toss | keygen | batch | reshare => exact h.elim
    | _ => rfl
  all_goals rfl

theorem host_sets (x : Ask G) (w : Log G × Notes G × PadLayer.State G) :
    Yields (fun o => sets o.2.2.2 = ran x o.1.1 (sets w.2.2)) (host β K true CheckLayer.padded x w) := by
  have up (p : Prog (Low G) Low.Reply (CheckLayer.Reply x × Log G)) (hp : Only (fun | .pass x => ∃ y, x = .up y | _ => True) p) :
      Yields (fun o => sets o.2.2 = sets w.2.2) (p.serve (commits K true CheckLayer.padded) w.2) :=
    Only.serve (Rel := fun a b : Notes G × PadLayer.State G => sets b.2 = sets a.2) (fun _ => rfl) (fun _ _ _ a b => b.trans a)
      (fun y ⟨n, z⟩ hy => by
        cases y with
        | pass y => obtain ⟨y, rfl⟩ := hy; exact .map (sets_ran _ z)
        | commit => exact fun _ _ => rfl
        | waive r j l => refine sets_of ?_; show (waived ..).runs = _; unfold waived; split <;> rfl
        | _ => exact rfl) hp _
  rcases x with ⟨x, h⟩ | ⟨ρ, v⟩ | ⟨rid, a, u, out⟩
  · refine .map (up _ ?_)
    cases x with
    | net r j y => exact CheckLayer.only_layer (K := K r) (β r) ⟨.net r j y, h⟩ w.1
    | toss | keygen | batch | reshare => exact h.elim
    | _ => exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
  · exact .map (Yields.bind (Yields.map (sets_ran (.coin ρ v) w.2.2)) fun _ e => e)
  · exact .map (Yields.bind (Yields.map (sets_ran (.gate rid a u out) w.2.2)) fun _ e => e)
def Settled (β : ℕ → Reading G) (N : ℕ) (w : Log G × Notes G × PadLayer.State G) : Prop :=
  ∀ β' : ℕ → Reading G, (∀ r < N, β' r = β r) → lifted β' w = lifted β w
theorem host_settled (hK : Binds β K z) (hs : Settled β z.w.1.runs.length (log, n, z)) (x : Ask G) :
    Yields (fun o => Settled β z.w.1.runs.length o.2) (host 0 K true CheckLayer.padded x (log, n, z)) := by
  refine yields_all fun β' => yields_all fun e => yields_of_map
    (f := fun o : CheckLayer.Reply x × _ => lifted β' o.2) (f' := fun o => lifted β o.2) ?_
  have hK' : Binds β' K z := fun r u hu => e r (List.getElem?_eq_some_iff.1 hu).1 ▸ hK r u hu
  have a := congrArg (Prod.snd <$> ·) (host_lift hK' (log := log) (n := n) x)
  have b := congrArg (Prod.snd <$> ·) (host_lift hK (log := log) (n := n) x)
  simp only [Functor.map_map] at a b
  rw [← a, ← b, hs β' e]
  exact host_agree (z := liftP β z) e x
end MoulinUnaided.Whole.CheckKeys
