import Sylvanite.Proof.Defs.Tokens.IndTop
import Sylvanite.Proof.Defs.Tokens.IndClaims
import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Impl.Tokens.Hosted
import Sylvanite.Spec.Tokens.Ideal
import Sylvanite.Proof.Math.Ind.Tie
import Sylvanite.Spec.Code.SchemeDefs
/-! The ideal tokens behind `top`, host and `shim`, over `core`, as honest parties. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind
variable {Q : Type} {R : Q → Type} {Leak G G' G'' α σ σ' σ'' : Type} {RG : G → Type} {RG' : G' → Type}
  {M : Model Q R} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem flat_wrap (h : ∀ q, σ → Comp Q R (RG q × σ)) (k : ∀ q, σ' → (rom Q R).Adv G RG (RG' q × σ'))
    (c : (rom Q R).Adv G' RG' α) (s t) :
    flat h (wrap k c s) t = (fun o => ((o.1, o.2.1), o.2.2)) <$> flat (stack h k) c (s, t) := by
  induction c generalizing s t with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b s t)
  | query q f ih =>
    rcases q with (e | q) | q
    · exact e.elim
    · exact congrArg (Comp.query q) (funext fun b => ih b s t)
    · rw [show Comp.query (.inr q) f = call (RG := RG') q >>= f from rfl]
      simp only [wrap_bind, wrap_call, flat_bind, flat_call, ih, stack, map_bind, bind_map_left]

theorem classical_wrap {k : ∀ q, σ' → (rom Q R).Adv G RG (RG' q × σ')} {k'} (e : ∀ q s, k' q s = classical M (k q s))
    (c : (rom Q R).Adv G' RG' α) (s) : classical M (wrap k c s) = wrap k' (classical M c) s := by
  induction c generalizing s with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)
  | query q f ih =>
    rcases q with (x | q) | q
    · exact x.elim
    · exact congrArg (Comp.query (R := SumR (SumR M.RE R) RG) (.inl (.inr q))) (funext fun b => ih b s)
    · rw [show Comp.query (.inr q) f = call (RG := RG') q >>= f from rfl]
      simp only [wrap_bind, wrap_call, classical_bind, classical_call, ih, e]

variable (S : Scheme Q R Leak) (k : Kind) (r : ℕ∞) (l : Limits) (slack : ℕ) (code : U8)
  (secret : accept.Config → ℕ → Array U8 32#usize) (mac : Bytes → Bytes → Comp Q R Bytes)
  (short : Bytes → Comp Q R (Option Bytes)) (ok : accept.Config → Prop)

theorem blank_cl (q s) : blank (M := M) (Leak := Leak) q s = classical M (blank q s) := by
  cases q <;> simp only [blank] <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem perform_cl (w o ev f a) : Tok.perform (M := M) (Leak := Leak) r w o ev f a = classical M (Tok.perform r w o ev f a) := by
  cases a <;> simp only [Tok.perform] <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem clients_cl (q w) : tokenClients (M := M) (Leak := Leak) k r false q w = classical M (tokenClients k r false q w) := by
  cases q <;> simp only [tokenClients, perform_cl (M := M)] <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem ideal_cl (q w) : idealClients (M := M) S k r q w = classical M (idealClients S k r q w) := by
  simp only [idealClients, classical_bind, classical_wrap blank_cl, ← clients_cl]; (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem shim_cl (q s) : shim (M := M) (Leak := Leak) code secret mac short k q s =
    classical M (shim code secret mac short k q s) := by
  obtain ⟨_ | _ | _ | _ | _, _⟩ := q <;> simp only [shim]
  · cases admitted code k _ <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)
  all_goals (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem host_cl (q s) : host (M := M) (Leak := Leak) l slack q s = classical M (host l slack q s) := by
  obtain ⟨_ | _ | _ | _ | _, _⟩ := q <;> simp only [host] <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem show_cl (h now a) : show' (M := M) (Leak := Leak) h now a = classical M (show' h now a) := by
  cases a <;> simp only [show'] <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem relay_cl (i s h) : relay1 (M := M) (Leak := Leak) l slack ok code k i s h =
    classical M (relay1 l slack ok code k i s h) := by
  cases i <;> simp only [relay1, show_cl (M := M)]
  case begin lane i _ _ _ _ => cases s.obj lane i <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)
  all_goals (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem top_cl (q s) : top (M := M) (Leak := Leak) l slack ok code k q s =
    classical M (top l slack ok code k q s) := by
  obtain ⟨s, h⟩ := s
  rcases q with ⟨n, m, i⟩ | ⟨_, ⟨⟩⟩ | _ | _ <;> simp only [top, relay_cl (M := M)] <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

variable {D : Type} (one : D)

theorem mint_cl (ref x) : mint (M := M) (Leak := Leak) one ref x = classical M (mint one ref x) := by
  simp only [mint]; (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem text_cl (σ x) : text (M := M) (Leak := Leak) one σ x = classical M (text one σ x) := mint_cl ..

theorem seated_cl (a lane i b now σ y) : seated (M := M) (Leak := Leak) one a lane i b now σ y =
    classical M (seated one a lane i b now σ y) := by
  simp only [seated, text_cl (M := M)]; (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem simPerform_cl (j a b ev fl σ x) : perform (M := M) (Leak := Leak) (D := D) k short mac j a b ev fl σ x =
    classical M (perform k short mac j a b ev fl σ x) := by
  cases x <;> simp only [perform] <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem simulate_cl (i a σ) : simulate (M := M) (Leak := Leak) l slack ok code k one short mac i a σ =
    classical M (simulate l slack ok code k one short mac i a σ) := by
  cases i <;> simp only [simulate, seated_cl (M := M), simPerform_cl (M := M)] <;> (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

theorem simulator_cl (q s) : (simulator l slack ok code k one short mac M Leak).ideal q s =
    classical M ((simulator l slack ok code k one short mac (rom Q R) Leak).ideal q s) := by
  obtain ⟨s, h⟩ := s
  rcases q with ⟨n, m, i⟩ | ⟨_, ⟨⟩⟩ | _ | _ <;> simp only [Simulator.ideal, simulator, simulate_cl (M := M)]
  · (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split); erw [simulate_cl (M := M)]
  all_goals (repeat' first | rfl | simp only [classical_map, classical_bind, classical_call, classical_pure', classical_pure, classical_hon, classical_coin, Option.elim_none, Option.elim_some] | (congr 1; funext _) | split)

variable {S} (X : S.ClientSim)

abbrev Bk := Tok.Notes × Back X
abbrev Cl₀ := (World × Tok.Notes) × Back X
abbrev Lo := Host × List Note × Cl₀ X

noncomputable abbrev bl : ∀ q : Cli (List Bytes), Bk X → Comp Q R (q.Ans Leak × Bk X) := stack (back X false r) blank
noncomputable abbrev cl : ∀ q : UQ, Cl₀ X → Comp Q R (q.Ans Leak × Cl₀ X) := stack (back X false r) (idealClients S k r)
noncomputable abbrev sh := stack (cl k r X) (shim (Leak := Leak) code secret mac short k)
noncomputable abbrev ho : ∀ q : Timed, Lo X → Comp Q R (q.Ans Leak × Lo X) :=
  stack (sh k r code secret mac short X) (host l slack)
noncomputable abbrev left := stack (ho k r l slack code secret mac short X) (top l slack ok code k)
noncomputable abbrev right :=
  stack (core X false r) (simulator l slack ok code k X.one short mac (rom Q R) Leak).ideal

theorem left_eq (A : M.Adv (Obs (leakage)) (Obs.Ans _) Bool) :
    withCore X false r (overCore (idealTokens S k r (Prod.fst <$> wrap (shim code secret mac short k)
      (Prod.fst <$> wrap (host l slack) (topped l slack ok code k A) {}) []))) =
    M.run (Prod.fst <$> serve (left k r l slack code secret mac short ok X) A
      ((fun _ => {}, {}), {}, [], ({}, {}), ([], []), {})) := by
  rw [withCore_over, idealTokens, serve_stack _ _ (ideal_cl S k r), serve_stack _ _ (shim_cl k code secret mac short),
    serve_stack _ _ (host_cl l slack), topped, serve_stack _ _ (top_cl k l slack code ok)]

theorem right_eq (A : M.Adv (Obs (leakage)) (Obs.Ans _) α) :
    serve (core X false r) (wrap (simulator l slack ok code k X.one short mac M Leak).ideal A
      (fun _ => {}, {})) {} = (fun o => ((o.1, o.2.1), o.2.2)) <$>
    serve (right k r l slack code mac short ok X) A ((fun _ => {}, {}), {}) :=
  serve_wrap_of _ _ _ (fun q s => by rw [simulator_cl]; erw [serve_classical, ← hon_map]; rfl) ..

end Sylvanite.Tok.Ind
