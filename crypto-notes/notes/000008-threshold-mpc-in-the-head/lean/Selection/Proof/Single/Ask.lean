import Selection.Spec.Owner
import Selection.Proof.Single.Glue
/-! The distinguisher that asks for its sessions. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} {α β σ : Type}

theorem simulate_sampling {h : Handler (S.AskSig Bool) S.O σ} (hf : ∀ q s, h (.fn q) s = .query q fun a => .pure (a, s))
    (p : Prog S.All α) (c s) :
    (S.sampling p c).simulate h s = (p.simulate S.lazy c).bind fun a => .pure (a, s) := by
  rw [sampling]
  generalize p.simulate S.lazy c = x
  induction x with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih =>
    show (h (.fn q) s).bind _ = _
    rw [hf]; exact congrArg (Prog.query q) (funext ih)

variable (f : S.Others) (sim : S.Simulator)

theorem run_asking (pk) (triple : Bool → Option S.Ch → Prog S.O S.Triple) (A : Prog S.PreSig α) (n : Nat)
    (hA : A.AtMost PreQ.isPre n) (s : Programming S) (c : Cache S) (F : α → Rest S → Rat) :
    (ev f ((A.simulate (S.asking sim pk) (s, c)).simulate (S.askOracles triple) n)).expect
        (fun r => F r.1.1 (r.1.2.1.book, r.1.2.2)) =
      (A.simulate (whole f fun k => session f (triple k)).serve ([], s.sessions, s.book, c)).expect
        fun x => F x.1 x.2.2.2 := by
  have samp {α} (p : Prog S.All α) (c n) := simulate_sampling (h := S.askOracles triple) (fun _ _ => rfl) p c n
  induction A generalizing n s c with
  | pure a => rfl
  | unif m k ih =>
    simp only [simulate_unif, ev, lift_unif, expect_unif]
    exact avg_congr fun i => ih i n (hA i) s c
  | query q k ih =>
    cases q with
    | fn q =>
      simp only [simulate_query, asking, bind_eq, pure_eq, pure_bind', simulate_bind, samp, simulate_pure, ev_bind,
        expect_bind, bind_assoc', programming, Signer.serve, whole, booked, inRom, ev_simulate]
      exact congrArg _ (funext fun r => ih _ n (hA _) _ _)
    | pre o =>
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := hA.1; omega⟩
      have e : (ask (S := S.AskSig Bool) (.session o)).simulate (S.askOracles triple) (n + 1) = _ := simulate_ask ..
      simp only [simulate_query, asking, bind_eq, pure_eq, pure_bind', simulate_bind, samp, e, askOracles,
        ev_bind, expect_bind, bind_assoc', Signer.serve, whole, booked, session, List.head?_nil, Option.elim,
        ev_vec]
      exact congrArg _ (funext fun R => congrArg _ (funext fun ch => congrArg _ (funext fun t => ih _ n (hA.2 _) _ _)))
    | fin j μ =>
      simp only [simulate_query, asking, bind_eq, pure_eq, pure_bind', simulate_bind, samp, ev_bind,
        expect_bind, bind_assoc', programming, Signer.serve]
      cases s.sessions.getD j none with
      | none => exact ih _ n (hA _) _ _
      | some t =>
        simp only [Option.elim, whole, booked, inRom, simulate_bind, simulate_pure, ev_bind, expect_bind, expect_pure,
          ev_simulate, pure_bind']
        exact congrArg _ (funext fun r => ih _ n (hA _) _ _)

theorem prob_ask (A : S.PreForger) (triple n) (hA : ∀ pk, (A pk).AtMost PreQ.isPre n) :
    S.probOthers f (S.askGame triple n (S.asker sim A)) = (ev f S.gen).expect fun k =>
      (whole f fun o => session f (triple o k.1 k.2)).value (A k.1) [] ({}, {}) (winOrBad f k.1) := by
  simp only [probOthers_eq, askGame, asker, bind_eq, pure_eq]
  rw [ev_bind, expect_bind]
  refine congrArg _ (funext fun k => ?_)
  refine Eq.trans ?_ (run_asking f sim k.1 _ (A k.1) n (hA _) { waiting := [] } {} (winOrBad f k.1))
  simp only [simulate_bind, simulate_sampling (h := S.askOracles _) fun _ _ => rfl, simulate_pure, ev_bind, expect_bind,
    ev_simulate, winOrBad, bind_assoc', pure_bind']
  simp [ev]

def fromList : Handler (S.AskSig Bool) S.O (List S.Session)
  | .fn q, l => .query q fun a => .pure (a, l)
  | .session _, l => .pure (l.head?, l.tail)

theorem list_asking (pk) (A : Prog S.PreSig α) (s : Programming S) (l c) (g : α → Book S → Cache S → Prog S.O β) :
    (((A.simulate (S.asking sim pk) (s, c)).simulate fromList l).bind fun r => g r.1.1 r.1.2.1.book r.1.2.2) =
      ((A.simulate (S.programming sim pk) { s with waiting := l }).simulate S.lazy c).bind
        fun r => g r.1.1 r.1.2.book r.2 := by
  have samp {α} (p : Prog S.All α) (c l) := simulate_sampling (h := fromList) (fun _ _ => rfl) p c l
  induction A generalizing s l c with
  | pure a => rfl
  | unif m k ih => exact congrArg (Prog.unif m) (funext fun i => ih i s l c)
  | query q k ih =>
    cases q with
    | fn q =>
      simp only [simulate_query, asking, bind_eq, pure_eq, pure_bind', simulate_bind, samp, simulate_pure, bind_assoc',
        programming, ih]
    | pre o =>
      have e (l) : (ask (S := S.AskSig Bool) (.session o)).simulate fromList l = _ := simulate_ask ..
      cases l <;> simp only [simulate_query, asking, bind_eq, pure_eq, pure_bind', simulate_bind, samp, simulate_pure,
        bind_assoc', programming, ih, e, fromList, List.head?_nil, List.head?_cons, Option.toList, List.tail_nil,
        List.tail_cons]
    | fin j μ =>
      simp only [simulate_query, asking, bind_eq, pure_eq, pure_bind', simulate_bind, samp, bind_assoc',
        programming]
      cases s.sessions.getD j none <;> simp only [simulate_bind, simulate_pure, pure_bind', bind_assoc', ih]

theorem inAdvance_asker (A : S.PreForger) : S.inAdvance (S.asker sim A) = S.distinguisher sim A := by
  funext pk l
  refine Eq.trans (b := ((S.asker sim A pk).simulate fromList l).bind fun r => .pure r.1) ?_ ?_
  · exact congrArg (fun h => (Prog.simulate h _ l).bind _) (funext fun q => funext fun _ => by cases q <;> rfl)
  simp only [asker, distinguisher, Scheme.winOrBad, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind',
    simulate_sampling (h := fromList) fun _ _ => rfl]
  exact list_asking sim pk (A pk) { waiting := [] } l {} fun o b c =>
    ((S.check pk o.1 o.2).simulate S.lazy c).bind fun r => .pure (r.1 && !b.signed.contains o.1 || b.bad)

theorem advAsk_owner {K : Type} (pre' pre qp) (D : S.Asker K) :
    advAsk { S with preOwner := pre' } f pre sim qp D = S.advAsk f pre sim qp D := by
  have e (t) : askOracles (Kind := K) { S with preOwner := pre' } t = S.askOracles t :=
    funext fun q => funext fun n => by cases q <;> cases n <;> rfl
  simp only [advAsk, askGame, e]; rfl

theorem inAdvance_owner {K : Type} (pre') (D : S.Asker K) : inAdvance { S with preOwner := pre' } D = S.inAdvance D :=
  funext fun pk => funext fun l =>
    congrArg (fun h => (Prog.simulate h (D pk) l).bind _) (funext fun q => funext fun _ => by cases q <;> rfl)

end Selection.Single
