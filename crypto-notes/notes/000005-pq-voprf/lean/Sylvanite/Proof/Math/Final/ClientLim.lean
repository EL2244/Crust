import Sylvanite.Spec.Lemmas.Math.Final.ClientLim
import Sylvanite.Proof.Math.Final.ClientBounds
/-! The limit on errors of Finalize, kept by a wrapper or never reached. -/
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α β : Type}

namespace Cl
variable {G σ σ' : Type} {RG : G → Type}

theorem drive_map_state {g : ∀ q, σ → M.Prog (RG q × σ)} {g' : ∀ q, σ' → M.Prog (RG q × σ')}
    (f : σ → σ') (e : ∀ q s, g' q (f s) = (fun o => (o.1, f o.2)) <$> g q s) (A : M.Adv G RG α) (s : σ) :
    drive g' A (f s) = (fun o => (o.1, f o.2)) <$> drive g A s := by
  induction A generalizing s with
  | pure a => rfl
  | query q k ih =>
    rcases q with q | q
    · exact congrArg (Comp.query q) (funext fun r => ih r s)
    · show g' q (f s) >>= (fun o => drive g' (k o.1) o.2) = _ <$> (g q s >>= fun o => drive g (k o.1) o.2)
      rw [e, bind_map_left, map_bind]; simp only [ih]
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)

/-- Every result of the program, on any path, satisfies `P`. -/
def Leaves (P : α → Prop) : Comp Q R α → Prop
  | .pure a => P a
  | .query _ k => ∀ r, Leaves P (k r)
  | .sample _ k => ∀ b, Leaves P (k b)

theorem Leaves.bind_all {P : β → Prop} (c : Comp Q R α) {f : α → Comp Q R β}
    (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | pure a => exact h a
  | query q k ih => exact ih
  | sample p k ih => exact ih

theorem Leaves.may {P : α → Prop} {c : Comp Q R α} (h : Leaves P c) {H a} (m : May H c a) : P a := by
  induction c with
  | pure b => exact (PMF.mem_support_pure_iff ..).1 m ▸ h
  | query q k ih => exact ih _ (h _) m
  | sample p k ih =>
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b (h b) hb

theorem Leaves.hon_congr {P : α → Prop} {c : Comp Q R α} (h : Leaves P c) {f g : α → M.Prog β}
    (e : ∀ a, P a → f a = g a) : hon c >>= f = hon c >>= g := by
  induction c with
  | pure a => exact e a h
  | query q k ih => exact congrArg (Comp.query _) (funext fun r => ih r (h r))
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h b))

end Cl

namespace Scheme
open Cl
variable (T : Scheme Q R Leak)

theorem withClients_limit (lim : ℕ∞) (A : Env M Leak α) :
    T.withClients lim A = T.withClients ⊤ (Prod.fst <$> wrap (limit lim) A 0) := by
  have := drive_map_state (M := M) (g := fun q s => hon (T.clients lim q s))
    (g' := through (limit lim) fun q s => hon (T.clients ⊤ q s)) (fun s => (s.rejected, s)) ?_ A {}
  · unfold withClients
    rw [serve_map, serve_wrap, this, serve_eq_drive]
    simp only [Functor.map_map]
  intro q s
  rw [through_serve]
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [limit]
  · simp [clients]
  · simp only [serve_map, serve_call, clients]; split_ifs <;> simp
  · simp only [serve_map, serve_call, clients]; split <;> simp
  · by_cases c : lim ≤ s.rejected
    · simp only [if_pos c, clients]; split <;> simp
    · simp only [if_neg c, serve_map, serve_call, clients]; split <;> simp

theorem leaves_rejected (lim : ℕ∞) (q) (s : T.Clients) :
    Leaves (fun o => o.2.rejected ≤ s.rejected + Cli.wFinish q) (T.clients lim q s) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [clients]
  · exact .bind_all _ fun _ => le_rfl
  · split_ifs
    · exact .bind_all _ fun _ => le_rfl
    · exact le_rfl
  · split
    · exact .bind_all _ fun _ => le_rfl
    · exact le_rfl
  · split
    · split_ifs
      · exact Nat.le_succ _
      · exact .bind_all _ fun _ => by
          show _ + _ ≤ _ + 1
          split_ifs <;> omega
    · exact Nat.le_succ _

theorem serve_top' {lim : ℕ∞} {qF : ℕ} (hl : (qF : ℕ∞) ≤ lim) {A : Env M Leak α} {m : ℕ}
    (h : Calls A Cli.wFinish m) (s : T.Clients) (hs : s.rejected + m ≤ qF) :
    serve (T.clients lim) A s = serve (T.clients qF) A s := by
  unfold Calls at h
  induction h generalizing s with
  | pure a n => rfl
  | query q k n _ ih =>
    rcases q with q | q
    · exact congrArg (Comp.query q) (funext fun r => ih r s (by simpa using hs))
    · have e : T.clients lim q s = T.clients qF q s := by
        rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩
        any_goals rfl
        have a : s.rejected < qF := by simp [Cli.wFinish] at hs; omega
        have b : ¬ (qF : ℕ∞) ≤ s.rejected := by simpa using a
        simp only [clients, if_neg b, if_neg fun c : lim ≤ s.rejected => b (hl.trans c)]
      show hon (T.clients lim q s) >>= (fun o => serve (T.clients lim) (k o.1) o.2) =
        hon (T.clients qF q s) >>= fun o => serve (T.clients qF) (k o.1) o.2
      rw [e]
      exact (T.leaves_rejected qF q s).hon_congr fun o ho => ih o.1 o.2 (by simp at hs; omega)
  | sample p k n _ ih => exact congrArg (Comp.sample p) (funext fun b => ih b s hs)

/-- A limit of at least the number of calls of Finalize is never reached. -/
theorem serve_top_eq {lim : ℕ∞} {qF : ℕ} {A : Env M Leak α} (h : Calls A Cli.wFinish qF)
    (hl : (qF : ℕ∞) ≤ lim) : serve (T.clients lim) A {} = serve (T.clients qF) A {} :=
  T.serve_top' hl h {} (by simp)

section
variable {lim : ℕ∞} {qF : ℕ} {A : Env M Leak α} (h : Calls A Cli.wFinish qF) (hl : (qF : ℕ∞) ≤ lim)
include h hl
theorem withClients_top : T.withClients lim A = T.withClients qF A := by
  unfold withClients; rw [T.serve_top_eq h hl]
theorem verifAdv_top : T.verifAdv lim A = T.verifAdv qF A := by
  unfold verifAdv; rw [T.serve_top_eq h hl]
theorem uniqAdv_top : T.uniqAdv lim A = T.uniqAdv qF A := by
  unfold uniqAdv; rw [T.serve_top_eq h hl]
end

theorem simAdv_top (X : T.ClientSim) (e) {lim : ℕ∞} {qF : ℕ} {A : Env M Leak Bool}
    (h : Calls A Cli.wFinish qF) (hl : (qF : ℕ∞) ≤ lim) : T.simAdv X e lim A = T.simAdv X e qF A := by
  unfold simAdv; rw [T.withClients_top h hl, (T.simulated X e).withClients_top h hl]

end Scheme
end Sylvanite.Final
