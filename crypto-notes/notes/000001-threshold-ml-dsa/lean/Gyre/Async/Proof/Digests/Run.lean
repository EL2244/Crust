import Gyre.Async.Proof.Digests.Named
open Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {t : Tabs L} {σ : State ℕ (V L)}

theorem back_behind (hB : Blind p) (hr : (first p t).Reachable .none σ) :
    back p t.τ ∘ behind p (held p t σ) = behind p σ.procs := funext fun lf => by
  rw [Function.comp, behind_held hB hr]
  exact back_leaf _ first_cor _ _
theorem reach_move {c : Ctx Fq (V L) ℕ} (hr : c.Reachable .none σ) {τ ς a σ'} (h : p.move τ ς (c.step .none) a σ = some σ') :
    c.Reachable .none σ' := by
  obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.1 (Option.mem_filter_iff.1 h).1
  exact hr.tail ⟨b, hb⟩

theorem one_call (h : Fits p t) (hr : (first p t).Reachable .none σ) (x : Call₂ (V L)) :
    (first p t).Reachable .none (serveS p t x σ).2 ∧
      ((relay p x (held p t σ)).serve (fun x σ => pure (serveO p t x σ)) ((mv p t).state σ) : Coin.P _) =
        .ret (((serveS p t x σ).1, held p t (serveS p t x σ).2), (mv p t).state (serveS p t x σ).2) := by
  have bb := back_behind h.blind hr
  rcases x with (x | ⟨s, b, i, l, z, x⟩ | x | a) | x | ⟨x, v⟩
  · cases x <;> refine ⟨hr, ?_⟩ <;> try rfl
    all_goals
      refine congrArg (fun v => Coin.Prog.ret ((v, _), _)) ?_
      simp only [serveO, serveS, reply, Setup.reply, onPlace, retable, plain, hd_hd, dg_dg, pf_pf, bb]
  · refine ⟨hr, ?_⟩
    simp only [relay]
    split_ifs with hf
    · exact congrArg (fun v => Coin.Prog.ret ((v, _), _)) (decide_eq_decide.2 ((right_retable hf ..).trans (and_iff_right hf).symm))
    · exact congrArg (fun v => Coin.Prog.ret ((v, _), _)) (decide_eq_false fun e => hf e.1).symm
  · exact ⟨hr, rfl⟩
  · have e := move_key h.blind hr a
    simp only [serveS, reply, relay]
    cases e1 : (named p (p.hide σ).procs a).bind (p.move (plain t.τ) t.ς ((first p t).step .none) · σ) with
    | none =>
      rw [e1] at e
      refine ⟨hr, ?_⟩
      cases e0 : named p (held p t σ) a with
      | none => rfl
      | some a' =>
        rw [e0, Option.bind_some] at e
        simp only [Option.elim_some, Coin.Prog.serve, serveO, Setup.reply, e]
        rfl
    | some σ' =>
      rw [e1] at e
      obtain ⟨a1, -, h1⟩ := Option.bind_eq_some_iff.1 e1
      have r1 := reach_move hr h1
      refine ⟨r1, ?_⟩
      obtain ⟨a', e0, e⟩ := Option.bind_eq_some_iff.1 e
      simp only [e0, Option.elim_some, Coin.Prog.serve, serveO, Setup.reply, e]
      exact congrArg (fun v => Coin.Prog.ret ((some v, _), _)) (cover_view h r1)
  · refine ⟨hr, congrArg (fun v => Coin.Prog.ret ((v, _), _)) ?_⟩
    show t.υ (onMul _ (onMul _ x)) = t.υ (onMul _ x)
    simp only [onMul, List.map_map, pf_pf, bb, Function.comp_def, sts_sts]
  · refine ⟨hr, congrArg (fun v => Coin.Prog.ret ((v, _), _)) ?_⟩
    simp only [serveO, serveS, reply, Setup.reply, vectorAt_state]

section
variable {Q Q' β γ δ s : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind_then (a : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) (g : γ → Coin.Prog Q R δ) :
    (a.bind f).bind g = a.bind fun b => (f b).bind g := by
  induction a with
  | ret a => rfl
  | coin n k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem serve_then (h : (x : Q) → s → Coin.Prog Q' R' (R x × s)) (a : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) (g : s) :
    (a.bind f).serve h g = (a.serve h g).bind fun r => (f r.1).serve h r.2 := by
  induction a generalizing g with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun b => ih b g)
  | ask x k ih => exact (congrArg (Coin.Prog.bind (h x g)) (funext fun r => ih r.1 r.2)).trans (bind_then _ _ _).symm
end

theorem run_from (h : Fits p t) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery) (test : Test) :
    ∀ σ, (first p t).Reachable .none σ →
    (a.serve (fun x σ => pure (serveS p t x σ)) σ).bind
        (fun r => test (fun x => pure (t.H x)) (p.keysIn t.u (first p t) r.2) r.1) =
      (((a.serve (relay p) (held p t σ)).bind fun r => .ret r.1).serve (fun x σ => pure (serveO p t x σ))
        ((mv p t).state σ)).bind fun r => test (fun x => pure (t.H x)) (p.keysIn t.u (second p t) r.2) r.1 := by
  induction a with
  | ret f => exact fun σ hr => congrArg (test _ · f) (keysIn_key h.blind hr).symm
  | coin n k ih => exact fun σ hr => congrArg (Prog.coin n) (funext fun i => ih i σ hr)
  | ask x k ih =>
    intro σ hr
    obtain ⟨h1, h2⟩ := one_call h hr x
    rw [Coin.Prog.serve, Coin.Prog.serve, bind_then (relay p x _), serve_then _ (relay p x _), h2]
    exact ih _ _ h1

theorem run_key (h : Fits p t) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery) (test : Test) :
    (do let (f, σ) ← a.serve (fun x σ => pure (serveS p t x σ)) .init
        test (fun x => pure (t.H x)) (p.keysIn t.u (first p t) σ) f : Coin.P Bool) =
      (do let (f, σ) ← (Prod.fst <$> a.serve (relay p) []).serve (fun x σ => pure (serveO p t x σ)) .init
          test (fun x => pure (t.H x)) (p.keysIn t.u (second p t) σ) f) := run_from h a test .init .refl

theorem relay_calls [Fintype L] (f : Bool → Bool) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery) : ∀ xs n,
    a.Calls (fun x => f (x matches .old (.act _))) n →
      (Prod.fst <$> a.serve (relay p) xs).Calls (fun x => f (x matches .old (.act _))) n := by
  induction a with
  | ret a => exact fun _ _ _ => trivial
  | coin q k ih => exact fun xs n h b => ih b xs n (h b)
  | ask x k ih =>
    intro xs n h
    rcases x with (x | _ | x | a) | x | ⟨x, v⟩
    · exact ⟨h.1, fun r => ih _ _ _ (h.2 _)⟩
    · simp only [Coin.Prog.serve, relay]
      split_ifs
      · exact ⟨h.1, fun r => ih _ _ _ (h.2 _)⟩
      · exact Calls.mono (ih _ _ _ (h.2 _)) (Nat.sub_le _ _)
    · exact ⟨h.1, fun r => ih _ _ _ (h.2 _)⟩
    · simp only [Coin.Prog.serve, relay]
      cases named p xs a with
      | none => exact Calls.mono (ih _ _ _ (h.2 _)) (Nat.sub_le _ _)
      | some a => exact ⟨h.1, fun r => ih _ _ _ (h.2 _)⟩
    · exact ⟨h.1, fun r => ih _ _ _ (h.2 _)⟩
    · exact ⟨h.1, fun r => ih _ _ _ (h.2 _)⟩
theorem wrap_bounded [Fintype L] {𝒜 : Adv L} {q a} (h : Bounded 𝒜 q a) : Bounded (wrap p 𝒜) q a :=
  fun u => ⟨relay_calls not _ _ _ (h u).1, relay_calls id _ _ _ (h u).2⟩
end Gyre.Async.Digests
