import Nilas.Proof.SharedSteps
import Nilas.Proof.Steps.Chance
import Common.Ladder.Proof.Law
/-! # The common game against Nilas's game, move by move, and at the end -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n : ℕ}
variable {γ : (x : Point I.PK P.b) → x.Ans} {a : Rho × Mat} {keys : Fin n → I.PK × I.SK} {s : Relay P I n} {g : State P I}

theorem Sim.left_leaves {Z α α' : Type} {V : Z → Type} {γ : (z : Z) → V z} {R : α → α' → Prop} {X : α → Prop}
    {p : Prog Z V α} {p' : Prog Z V α'} (h : Sim γ R p p') (l : Leaves X p) : Sim γ (fun a a' => R a a' ∧ X a) p p' := by
  intro F F' H
  refine le_trans (mean_mono _ fun b hb => ?_) (h (fun b => if X b then F b else 0) F' fun b b' r => ?_)
  · rw [if_pos (fixed_leaves γ l b hb)]
  · split_ifs with c
    · exact H b b' ⟨r, c⟩
    · exact zero_le
/-- No step notes an erasure. -/
theorem act_quiet (i : Fin n) (run) (x : Threshold.Command (types I n) ⊕ Input P I) (m : Machine P I n) :
    Leaves (fun y => ∀ h, .erased h ∉ y.1.2) (act i run x m) := by
  have nil {α : Type} (p : Code I.PK P.b α) (f : α → Said P I) (k : α → Machine P I n) :
      Leaves (fun y : Spoken P I n × Machine P I n => ∀ h, .erased h ∉ y.1.2) ((fun x => ((f x, []), k x)) <$> p) :=
    leaves_seq _ fun _ _ => List.not_mem_nil
  have z (y : Said P I) (m : Machine P I n) : Leaves (fun y : Spoken P I n × Machine P I n => ∀ h, .erased h ∉ y.1.2)
      (pure ((y, []), m) : Code I.PK P.b _) := fun _ => List.not_mem_nil
  rcases x with (⟨c, _ | _ | _⟩ | _ | q | _ | (_ | _ | _)) | (_ | _ | _ | _ | _ | _) <;> simp only [act]
  · exact leaves_ite (fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => z _ _) fun _ => z _ _
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · exact z _ _
  · exact leaves_ite (fun _ => nil _ _ _) fun _ => z _ _
  · exact z _ _
  · exact nil _ _ _
  · exact leaves_seq _ fun _ => leaves_seq _ fun _ => nil _ _ _
  · refine leaves_seq _ fun x => ?_
    split
    · exact nil _ _ _
    · exact z _ _
  · split
    · exact leaves_ite (fun _ => nil _ _ _) fun _ => z _ _
    · exact z _ _
  · split
    · refine leaves_seq _ fun x h => ?_
      show _ ∉ released x.1
      cases x.1 <;> simp [released]
    · exact z _ _
  · intro h; simp
def Quiet (w : Threshold.Log (scheme P I n)) : Prop := ∀ i run h, ¬ w.Noted i run (.erased h)
variable (a keys) in
def config (s : Relay P I n) (g : State P I) : Threshold.Config (scheme P I n) := ⟨s.log, mach a keys s.books g, ()⟩
variable (γ a keys) in
def Matched {α : Type} (y : α × Threshold.Config (scheme P I n)) (z : (α × Relay P I n) × State P I) : Prop :=
  y.1 = z.1.1 ∧ y.2 = config a keys z.1.2 z.2 ∧ Inv γ a keys z.1.2 z.2 ∧ Quiet z.1.2.log
theorem serve_link {α : Type} (p : Code I.PK P.b α) (bad i) :
    (Threshold.onOracles p).serve ((scheme P I n).link bad i) () = (·, ()) <$> p := by
  induction p with
  | ret x => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
variable (M : Threshold.Model (scheme P I n))

theorem sim_move (h : Inv γ a keys s g) (hq : Quiet s.log) (x : Threshold.Move (scheme P I n)) :
    Sim γ (Matched γ a keys) (M.answer x (config a keys s g)) ((relay M x s).serve (below a keys) g) := by
  cases x with
  | oracle x => exact Sim.any (call x) fun _ => Sim.pure ⟨rfl, rfl, h, hq⟩
  | step i run x =>
    simp only [Threshold.Model.answer, relay]
    by_cases c : ¬ s.log.Corrupt i ∧ M.allows s.log i run x ∧ (x.isLeft → ∀ t, ¬ s.log.Started i run t)
    swap
    · erw [if_neg c, if_neg c]; exact Sim.pure ⟨rfl, rfl, h, hq⟩
    erw [if_pos c, if_pos c, serve_map]
    have main := (sim_act h (fun e => c.1 ((h.corrupt i).2 e)) run x c.2.2).left_leaves (act_quiet i run x _)
    intro F F' H
    have := main (fun y => F (some y.1, ⟨s.log.add (.step i run x y.1.1 y.1.2), update (mach a keys s.books g) i y.2, ()⟩))
      (fun z => F' ((some z.1.1, { z.1.2 with log := s.log.add (.step i run x z.1.1.1 z.1.1.2) }), z.2))
      fun y z ⟨⟨e, e', inv⟩, q⟩ => H _ _ ⟨congrArg some e, by rw [e', e]; rfl, e ▸ inv, fun j r t ⟨x', o, l, m, m'⟩ => by
        rcases List.mem_cons.1 m with m | m
        · cases m; exact q t (e ▸ m')
        · exact hq j r t ⟨x', o, l, m, m'⟩⟩
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rw [fixed_seq, fixed_sample]
      erw [PMF.pure_bind, serve_link, bind_map_left, fixed_seq, mean_bind]
      simp only [fixed_pure, mean_pure]
      exact congrArg _ (funext fun y => by congr; exact Subsingleton.elim _ _)
    · rw [fixed_map, mean_map]
  | corrupt i =>
    simp only [Threshold.Model.answer, relay]
    by_cases c : M.corruptible s.log i ∧ ¬ s.log.Corrupt i
    swap
    · erw [if_neg c, if_neg c]; exact Sim.pure ⟨rfl, rfl, h, hq⟩
    have hk : g.keys[i.val]? = some (keys i) := by simp [h.keys]
    have e : below a keys (.corrupt i) g = pure (some ((keys i).2, runsOf g i), { g with corrupt := i :: g.corrupt }) := by
      simp only [below, host, hk]; rfl
    erw [if_pos c, if_pos c, serve_map, serve_move, e]
    obtain ⟨u, nd, f, hu⟩ := h.used
    refine Sim.pure ⟨?_, rfl, ⟨h.pub, h.keys, h.next, h.shown, h.runs, fun j => ?_, fun j r q e => started_add (h.asked j r q e) _,
      u, nd, f.imp fun _ _ => Entry.mono _ fun _ _ l => l, fun x hx => ⟨(hu x hx).1, (hu x hx).2.imp fun _ t => started_add t _⟩⟩,
      fun j r t ⟨x', o, l, m, m'⟩ => ?_⟩
    · simp [config, mach, h.pub]
    · have := h.corrupt j
      simp only [Threshold.Log.Corrupt, Threshold.Log.add, List.mem_cons, Threshold.Event.corrupt.injEq, Fin.ext_iff] at this ⊢
      rw [this]
    · rcases List.mem_cons.1 m with m | m
      · cases m
      · exact hq j r t ⟨x', o, l, m, m'⟩
  | ideal _ x => exact x.elim
theorem sim_serve {α : Type} (p : Prog (Threshold.Move (scheme P I n)) Threshold.Move.Reply α) (h : Inv γ a keys s g)
    (hq : Quiet s.log) :
    Sim γ (Matched γ a keys) (p.serve M.answer (config a keys s g)) ((p.serve (relay M) s).serve (below a keys) g) := by
  induction p generalizing s g with
  | ret x => exact Sim.pure ⟨rfl, rfl, h, hq⟩
  | draw q k ih => exact Sim.any (sample q) fun b => ih b h hq
  | ask x k ih =>
    refine (serve_seq (below a keys) (relay M x s) _ g).symm ▸ (sim_move M h hq x).bind fun y z ⟨e, e', inv, q⟩ => ?_
    rw [e, e']; exact ih _ inv q

/-! ## The end -/
theorem finite_started (w : Threshold.Log (scheme P I n)) (x q) :
    {u : Fin n × ℕ | (scheme P I n).card w.pub u.1 = x ∧ w.Started u.1 u.2 (.sign q) ∧ Revealed w u.1 u.2}.Finite := by
  refine (w.events.filterMap fun | .step i r .. => some (i, r) | _ => none).finite_toSet.subset ?_
  rintro u ⟨-, ⟨o, l, m⟩, -⟩
  exact List.mem_filterMap.2 ⟨_, m, rfl⟩
theorem twin_of {out : Output I} (h : Inv γ a keys s g) {L} (ne : L ≠ out.L) (l : Listed g L (γ (.list out.L))) :
    fixed γ (twin P I (a, out, g)) True = 1 := by
  obtain ⟨h1, ℓ, r, e, hL, hh⟩ := epsilon_spec (p := fun L' => L' ≠ out.L ∧ ∃ ℓ r, g.runs ℓ = some r ∧ r.L = L' ∧ r.h = γ (.list out.L))
    ⟨L, ne, l⟩
  have t : rival P I out.L g (γ (.list out.L)) ≠ out.L ∧ γ (.list (rival P I out.L g (γ (.list out.L)))) = γ (.list out.L) :=
    ⟨h1, (congrArg (fun L => γ (.list L)) hL).symm.trans ((h.runs ℓ r e).2.symm.trans hh)⟩
  show fixed γ (pure (_ ∧ _)) True = 1
  rw [fixed_pure, PMF.pure_apply, if_pos (eq_true t).symm]
theorem ends (h : Inv γ a keys s g) (hq : Quiet s.log) (c : Claim I n) :
    let out := output c.origin.key c.msg c.vouches c.sigs
    fixed γ (short M c (config a keys s g)) True ≤
      fixed γ (Verified.wins P I a out g) True + fixed γ (twin P I (a, out, g)) True := by
  intro out
  by_cases tw : ∃ L, L ≠ out.L ∧ Listed g L (γ (.list out.L))
  · obtain ⟨L, ne, l⟩ := tw
    rw [twin_of h ne l]
    exact (PMF.coe_le_one _ _).trans le_add_self
  refine le_trans ?_ le_self_add
  have ea : (config a keys s g).log.pub.1 = a := by show s.log.pub.1 = a; rw [h.pub]
  rw [fixed_wins, ← mean_passes, ← mean_ind_true]
  simp only [short, check, ea, bind_map_left, fixed_seq, fixed_pure, mean_bind, mean_pure]
  refine mean_mono _ fun ok hok => ind_mono fun ⟨⟨hk, hA⟩, nd, _, x, hx, hon, few⟩ => ⟨hk, nd, ?_⟩
  have T := tests_of γ (a := a) (out := out) (by obtain rfl := eq_true hk; exact hok)
  obtain ⟨⟨i, hi, -⟩, clean⟩ := hon
  obtain ⟨j, hj, hL⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hx)
  have card : (keys i).1 = x := by
    have : s.log.pub.2.getD i default = x := hi
    simpa [h.pub] using this
  have pk : out.c.pk a = c.msg.pk := by
    show (⟨c.msg.pk.rho, if c.msg.pk.rho = a.1 then a.2 else c.msg.pk.A, c.msg.pk.t1⟩ : PK) = c.msg.pk
    split_ifs with e
    · rw [← hA e]
    · rfl
  refine ⟨i, j, hj, keys i, by simp [h.keys], fun e => clean ⟨i, hi, (h.corrupt i).2 e, fun m => ?_⟩, card ▸ hL, ?_⟩
  · obtain ⟨r, m⟩ := m.2; exact hq i r _ m
  obtain ⟨u, und, f, -⟩ := h.used
  refine lt_of_le_of_lt (count_le_ncard f und _ (finite_started s.log x _) fun y ⟨e1, L, m, l, st, e2, e3, len⟩ _ => ?_) few
  obtain rfl : L = out.L := by_contra fun ne => tw ⟨L, ne, l⟩
  obtain ⟨e4, e5⟩ := formatted_inj T.2.2.1 len e3
  have e6 := Vouch.mk.inj e2
  have em : m = c.msg := by
    obtain ⟨S, k, τ, ctx, N⟩ := m
    obtain rfl : c.msg.S = S := e6.2.1
    obtain rfl : c.msg.pk = k := pk.symm.trans e6.2.2.1
    obtain rfl : c.msg.terms = τ := e6.2.2.2
    obtain rfl : c.msg.ctx = ctx := e4
    obtain rfl : c.msg.M = N := e5
    rfl
  obtain rfl : i = y.1 := Fin.ext e1
  exact ⟨hi, em ▸ st.1, st.2⟩

theorem simulates : Simulates := by
  intro P I _ n M A
  have key := le_sum_of_fixed Point.law (Finset.univ : Finset Bool) (M.game ∅ (short M) A)
    (fun b => cond b (Verified.game P I n (toGame M A)) (run P I n (toGame M A) >>= twin P I)) fun γ => ?_
  · rw [adv, Threshold.Model.adv, Env.Pr, Ladder.law_random, Verified.chance, twins,
      ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    simpa using key
  have e₁ : Verified.game P I n (toGame M A) = run P I n (toGame M A) >>= fun x => Verified.wins P I x.1 x.2.1 x.2.2 := by
    simp only [Verified.game, run, LawfulMonad.bind_assoc, pure_bind]
  have S : Sim γ (fun (y : Claim I n × Threshold.Config (scheme P I n)) (x : (Rho × Mat) × Output I × State P I) =>
      fixed γ (short M y.1 y.2) True ≤ fixed γ (Verified.wins P I x.1 x.2.1 x.2.2) True + fixed γ (twin P I x) True)
      (M.play ∅ A) (run P I n (toGame M A)) := by
    simp only [Threshold.Model.play, run, LawfulMonad.bind_assoc, pure_bind]
    refine Sim.any _ fun a => Sim.any _ fun keys => ?_
    have inv : Inv γ a keys ⟨⟨(a, (List.ofFn keys).map (·.1)), []⟩, fun _ => ⟨fun _ => none, fun _ => none⟩, 0, fun _ => none⟩
        ⟨List.ofFn keys, [], fun _ => none, 0, []⟩ :=
      ⟨rfl, rfl, rfl, fun _ => rfl, nofun, fun _ => by simp [Threshold.Log.Corrupt], nofun, [], List.nodup_nil, .nil, nofun⟩
    have := (sim_serve M (A ((a, (List.ofFn keys).map (·.1)), fun _ => none)) inv fun _ _ _ ⟨_, _, _, m, _⟩ => nomatch m).bind
      (k := pure) (k' := fun z => pure (a, output z.1.1.origin.key z.1.1.msg z.1.1.vouches z.1.1.sigs, z.2))
      (S := fun y x => fixed γ (short M y.1 y.2) True ≤
        fixed γ (Verified.wins P I x.1 x.2.1 x.2.2) True + fixed γ (twin P I x) True)
      fun y z ⟨e, e', inv, q⟩ => Sim.pure (by rw [e, e']; exact ends M inv q _)
    rw [bind_pure] at this
    rw [via_serve, toGame, serve_map, bind_map_left]
    simp only [Finset.notMem_empty, if_false, Finset.toList_empty, List.map_nil]
    exact this
  have := S (fun y => fixed γ (short M y.1 y.2) True) _ fun _ _ r => r
  rw [mean_add] at this
  simp only [Fintype.sum_bool, cond_true, cond_false, e₁]
  rw [← mean_ind_true, ← mean_ind_true, ← mean_ind_true, Threshold.Model.game, fixed_seq, fixed_seq, fixed_seq, mean_bind,
    mean_bind, mean_bind]
  simpa only [mean_ind_true] using this
end Nilas.Shared
