import Sylvanite.Witness.Live
import Sylvanite.Witness.Pop1
/-!
A client that wins when all requests under a tag count once. It sends its two requests only if
they have different identifiers.
-/
open ENNReal
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness.Twice
open Final Final.Model Final.Scheme Privacy Omu Witness.Live
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (M : Model Q R)
  (ident : Bytes → Bytes) (t : Bytes) (xs xs' : List Bytes)

/-- Sends a request and finishes its session. -/
def send (o : Bytes × S.St) (xs : List Bytes) : M.Adv Srv (Srv.Ans Leak) (Option Pairs) := do
  let some resp := (← call (RG := Srv.Ans Leak) (.eval 0 t o.1)).2 | pure none
  let some ys := (← alone (hon (S.finalize o.2 resp))).1.2 | pure none
  pure (if ys.length = xs.length then some (xs.zip ys) else none)

/-- Two sessions under `t`; it claims the first `k` pairs. -/
def careful (k : ℕ) : M.Adv Srv (Srv.Ans Leak) Forgery := do
  let some (pk, ref) := (← call (RG := Srv.Ans Leak) (.key none)).2 | pure (0, t, [])
  let some ck := (← alone (hon (S.validate pk (some ref)))).2 | pure (0, t, [])
  let some o := (← alone (hon (S.blind ck t xs))).2 | pure (0, t, [])
  let some o' := (← alone (hon (S.blind ck t xs'))).2 | pure (0, t, [])
  if ident o.1 = ident o'.1 then pure (0, t, []) else
  let some p ← send S M t o xs | pure (0, t, [])
  let some p' ← send S M t o' xs' | pure (0, t, [])
  pure (0, t, (p ++ p').take k)

/-- The exchange of `send`, computed with the server's key. -/
def rest (sk : S.SK) (o : Bytes × S.St) (xs : List Bytes) : Comp Q R (Option Pairs) := do
  let some resp := (← S.blindEval sk t o.1).2 | pure none
  let some ys := (← S.finalize o.2 resp).1.2 | pure none
  pure (if ys.length = xs.length then some (xs.zip ys) else none)

noncomputable def both (k : ℕ) : Comp Q R Bool := keyed S fun sk pk => do
  let some ck := (← S.validate pk (some (S.ref sk))).2 | pure false
  let some o := (← S.blind ck t xs).2 | pure false
  let some o' := (← S.blind ck t xs').2 | pure false
  if ident o.1 = ident o'.1 then pure false else
  let some p ← rest S t sk o xs | pure false
  let some p' ← rest S t sk o' xs' | pure false
  every (agree S sk t ((p ++ p').take k))

/-- KeyGen succeeds and the requests for the two lists have different identifiers. -/
noncomputable def idsDiffer : Comp Q R Bool := keyed S fun sk pk => do
  let a ← Pop1.reqOf S pk (S.ref sk) t xs
  (fun b => decide (a.map ident ≠ b.map ident)) <$> Pop1.reqOf S pk (S.ref sk) t xs'

variable {S M ident t xs xs'}

theorem serve_eval {s : S.Servers} {sk pk} (hs : s.keys[0]? = some (some (sk, pk))) (r) :
    serve (M := M) S.servers (call (RG := Srv.Ans Leak) (.eval 0 t r)) s =
      (fun a => (([a.1], a.2), s)) <$> hon (S.blindEval sk t r) := by
  simp only [serve_call, servers, Scheme.onKey, hs, Omu.hon_map, Functor.map_map]

theorem careful_eq (hn : (xs ++ xs').Nodup) (hl : xs.length = S.nOut) (hl' : 0 < xs'.length) :
    (countOnce S).omuAdv (careful S M ident t xs xs' (S.nOut + 1)) =
      M.run (hon (both S ident t xs xs' (S.nOut + 1))) true := by
  classical
  suffices e : Prod.fst <$> serve (countOnce S).servers ((countOnce S).omu
      (careful S M ident t xs xs' (S.nOut + 1))) {} = hon (both S ident t xs xs' (S.nOut + 1)) by
    rw [omuAdv, real, e]
  simp only [both, keyed, omu, careful, wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call,
    servers, newSeed, Omu.hon_bind, Omu.hon_map, map_bind, bind_map_left, bind_assoc, pure_def, Omu.hon_pure,
    pure_bind']
  congr 1; funext seed; congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨sk, pk⟩
  · simp [OneMore]; rfl
  simp only [note, Option.map_some, wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone,
    Omu.hon_bind, map_bind, bind_map_left, bind_assoc, Functor.map_map]
  congr 1; funext ⟨_, o⟩; rcases o with _ | ck
  · simp [OneMore]; rfl
  simp only [wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone,
    Omu.hon_bind, map_bind, bind_map_left, bind_assoc, Functor.map_map]
  congr 1; funext ⟨_, o⟩; rcases o with _ | o
  · simp [OneMore]; rfl
  simp only [wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone,
    Omu.hon_bind, map_bind, bind_map_left, bind_assoc, Functor.map_map]
  congr 1; funext ⟨_, o'⟩; rcases o' with _ | o'
  · simp [OneMore]; rfl
  dsimp only
  split_ifs
  · simp [OneMore]; rfl
  simp only [send, rest, wrap_bind, wrap_call, noted, serve_bind, serve_map,
    Omu.hon_bind, map_bind, bind_map_left, bind_assoc, Functor.map_map]
  rw [serve_eval (S := countOnce S) (sk := sk) (pk := pk) rfl, bind_map_left]
  congr 1; funext ⟨_, a⟩; rcases a with _ | resp
  · simp [OneMore]; rfl
  simp only [note, wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone, Omu.hon_bind,
    map_bind, bind_map_left, bind_assoc, Functor.map_map, Option.isSome_some, if_true]
  congr 1; funext ⟨⟨_, a⟩, _⟩; rcases a with _ | ys
  · simp [OneMore]; rfl
  by_cases e : ys.length = xs.length
  swap; · simp [OneMore, e]; rfl
  simp only [e, if_true, pure_def, wrap_pure, serve_pure, pure_bind', Omu.hon_pure,
    wrap_bind, wrap_call, noted, serve_bind, serve_map,
    Omu.hon_bind, map_bind, bind_map_left, bind_assoc, Functor.map_map]
  rw [serve_eval (S := countOnce S) (sk := sk) (pk := pk) rfl, bind_map_left]
  congr 1; funext ⟨_, a⟩; rcases a with _ | resp'
  · simp [OneMore]; rfl
  simp only [note, wrap_bind, wrap_alone, serve_bind, serve_map, serve_alone, Omu.hon_bind,
    map_bind, bind_map_left, bind_assoc, Functor.map_map, Option.isSome_some, if_true]
  congr 1; funext ⟨⟨_, a⟩, _⟩; rcases a with _ | ys'
  · simp [OneMore]; rfl
  by_cases e' : ys'.length = xs'.length
  swap; · simp [OneMore, e']; rfl
  simp only [e', if_true, pure_def, wrap_pure, serve_pure, pure_bind', Omu.hon_pure]
  rw [if_pos, serve_every (S := countOnce S) (sk := sk) (pk := pk) rfl]
  · simp; rfl
  refine ⟨by simp [Book.answer, countOnce], by simp [Book.answer, countOnce, e, e']; omega, ?_,
    by simp [Book.answer, countOnce]⟩
  rw [List.map_take, List.map_append, List.map_fst_zip e.ge, List.map_fst_zip e'.ge]
  exact hn.sublist (List.take_sublist ..)

variable {H : ∀ q, R q}

theorem rest_eq (sk ck) (xs : List Bytes) : Omu.sessions S sk ck t [xs] = S.blind ck t xs >>= fun a =>
    a.2.elim (pure none) fun o => rest S t sk o xs := by
  simp only [Omu.sessions, rest]
  congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨req, st⟩; · rfl
  simp only [Option.elim]
  congr 1; funext ⟨_, o⟩; rcases o with _ | resp; · rfl
  dsimp only
  congr 1; funext ⟨⟨_, o⟩, _⟩; rcases o with _ | ys; · rfl
  dsimp only
  split_ifs <;> simp [map_def]

theorem both_le (h : Laws S H) (k) : Pr ((both S ident t xs xs' k).eval H) (· = false) ≤
    Pr ((once S t xs).eval H) (· = false) + (Pr ((once S t xs').eval H) (· = false) +
      Pr ((idsDiffer S ident t xs xs').eval H) (· = false)) := by
  let g : Fin 3 → S.SK → Bytes → Comp Q R Bool :=
    ![fun sk pk => S.checked sk pk t xs, fun sk pk => S.checked sk pk t xs', fun sk pk => do
      let a ← Pop1.reqOf S pk (S.ref sk) t xs
      (fun b => decide (a.map ident ≠ b.map ident)) <$> Pop1.reqOf S pk (S.ref sk) t xs']
  refine (keyed_le (l := [0, 1, 2]) (g := g) (by simp) fun sk pk _ => ?_).trans_eq
    (by simp [g, once_keyed, idsDiffer])
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, g,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  obtain ⟨⟨l, _ | ck⟩, hv⟩ := h.validate pk (some (S.ref sk))
  · refine le_add_right ((Pr_le_one ..).trans ?_)
    simp [h.checked, session, request, hv, PMF.pure_map]
  have s₀ := sessions_le h hv t [xs]
  have s₁ := sessions_le h hv t [xs']
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, rest_eq, eval_bind,
    pr_bind_ex] at s₀ s₁
  refine le_trans ?_ (add_le_add s₀ (add_le_add s₁ le_rfl))
  simp only [Pop1.reqOf, eval_bind, hv, PMF.pure_bind, eval_map, pr_bind_ex, ex_map, Pr_map]
  rw [← add_assoc, add_right_comm, ← ex_add]
  refine ex_le_add _ ?_
  rintro ⟨_, _ | o⟩ -
  · exact le_add_right (le_add_right (by simp))
  simp only [eval_bind, pr_bind_ex, Option.elim_some]
  rw [add_assoc, pr_eq_ex ((S.blind ck t xs').eval H), ← ex_add, add_comm]
  refine ex_le_add _ ?_
  rintro ⟨_, _ | o'⟩ -
  · exact le_add_right (le_add_left (by simp))
  dsimp only
  by_cases e : ident o.1 = ident o'.1
  · exact le_add_right (le_add_right (by simp [e]))
  rw [if_neg e, add_comm]
  refine le_trans ?_ (add_le_add le_rfl le_add_self)
  simp only [Option.elim_some]
  rw [eval_bind]
  refine Pr_bind_le_add _ _ _ _ le_rfl ?_
  rintro (_ | p) hp
  · simp at hp
  simp only [eval_bind]
  refine (Pr_bind_le_add _ _ _ _ le_rfl (ε := 0) ?_).trans_eq (add_zero _)
  rintro (_ | p') hp'
  · simp at hp'
  refine (pr_eq_zero ?_).le
  simp only [h.agree, PMF.mem_support_pure_iff, forall_eq, Bool.not_eq_false, List.all_eq_true] 
  simp only [Option.elim_some, Bool.not_eq_false, List.all_eq_true] at hp hp'
  exact fun io m => (List.mem_append.1 (List.mem_of_mem_take m)).elim (hp io) (hp' io)

theorem careful_ge [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (h : ∀ H, Laws S H)
    (hn : (xs ++ xs').Nodup) (hl : xs.length = S.nOut) (hl' : 0 < xs'.length) {ε δ : ℝ≥0∞}
    (h₀ : Pr (out (unif R) (once S t xs) []) (· = false) ≤ ε)
    (h₁ : Pr (out (unif R) (once S t xs') []) (· = false) ≤ ε)
    (h₂ : Pr (out (unif R) (idsDiffer S ident t xs xs') []) (· = false) ≤ δ) :
    1 - (ε + (ε + δ)) ≤ (countOnce S).omuAdv (careful S (rom Q R) ident t xs xs' (S.nOut + 1)) := by
  rw [careful_eq hn hl hl']
  refine true_ge ((Pointwise.rom.pr_le_sum (Finset.univ : Finset (Fin 3)) (a := fun _ => 1) (ε := 0)
    (d := fun i => hon (![once S t xs, once S t xs', idsDiffer S ident t xs xs'] i))
    (F := fun _ => (· = false)) fun H _ τ e u => ?_).trans ?_)
  · simp only [at_run_hon, one_mul, add_zero, Fin.sum_univ_three, add_assoc]
    exact both_le (h H) _
  · simp only [Final.rom_hon, one_mul, add_zero, Fin.sum_univ_three, add_assoc]
    exact add_le_add h₀ (add_le_add h₁ h₂)

end Sylvanite.Witness.Twice
