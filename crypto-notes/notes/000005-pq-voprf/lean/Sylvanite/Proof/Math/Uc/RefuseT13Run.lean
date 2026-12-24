import Sylvanite.Proof.Math.Uc.Ghost
import Sylvanite.Proof.Math.Uc.Fixed
/-! The world in which the forger runs, and runs under a fixed hash function. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}

namespace T13

section run
variable {G σ τ α β X : Type} {RG : G → Type} {RX : X → Type}

noncomputable def pl (c : (Rom Q A).Prog α) : Comp Q (fun _ => A) α := Model.plain c
theorem pl_bind (c : (Rom Q A).Prog α) (k : α → (Rom Q A).Prog β) :
    pl (c >>= k) = pl c >>= fun a => pl (k a) := subst_bind ..
theorem pl_map (f : α → β) (c : (Rom Q A).Prog α) : pl (f <$> c) = f <$> pl c := subst_map ..
theorem pl_hon (c : Comp Q (fun _ => A) α) : pl (hon c) = c := plain_hon c

/-- `May`, with its own rules. -/
def Mem (H : Q → A) (c : Comp Q (fun _ => A) α) (a : α) : Prop := May H c a

section
variable {H : Q → A}
@[simp] theorem mem_pure {a b : α} : Mem H (pure a) b ↔ b = a := PMF.mem_support_pure_iff ..
@[simp] theorem mem_pure' {a b : α} : Mem H (.pure a) b ↔ b = a := mem_pure
@[simp] theorem mem_bind {c : Comp Q (fun _ => A) α} {k : α → Comp Q (fun _ => A) β} {b} :
    Mem H (c >>= k) b ↔ ∃ a, Mem H c a ∧ Mem H (k a) b := by
  simp only [Mem, May, eval_bind, PMF.mem_support_bind_iff]
@[simp] theorem mem_map {c : Comp Q (fun _ => A) α} {f : α → β} {b} :
    Mem H (f <$> c) b ↔ ∃ a, Mem H c a ∧ f a = b := by
  simp only [Mem, May, eval_map, PMF.mem_support_map_iff]
@[simp] theorem mem_ask {q : Q} {a} : Mem H (ask q) a ↔ a = H q := PMF.mem_support_pure_iff ..
@[simp] theorem mem_coin {p : PMF α} {a} : Mem H (coin p) a ↔ a ∈ p.support := by
  simp only [Mem, May, eval_coin]
theorem Mem.of_gives {c : Comp Q (fun _ => A) α} {a b} (g : Gives H c a) (m : Mem H c b) : b = a := by
  rw [Mem, May, g] at m; exact (PMF.mem_support_pure_iff ..).1 m
theorem mem_of_gives {c : Comp Q (fun _ => A) α} {a} (g : Gives H c a) : Mem H c a := by
  rw [Mem, May, g]; exact (PMF.mem_support_pure_iff ..).2 rfl
end

/-- Under `H`, the program may end in `o` when `h` answers it from `s`. -/
def Run (H : Q → A) (h : ∀ q, σ → Comp Q (fun _ => A) (RG q × σ)) (c : (Rom Q A).Adv G RG α) (s : σ)
    (o : α × σ) : Prop := Mem H (pl (serve h c s)) o

variable {H : Q → A} {h : ∀ q, σ → Comp Q (fun _ => A) (RG q × σ)}

@[simp] theorem run_pure' {a : α} {s o} : Run H h (.pure a) s o ↔ o = (a, s) := mem_pure
@[simp] theorem run_pure {a : α} {s o} : Run H h (pure a) s o ↔ o = (a, s) := mem_pure
@[simp] theorem run_bind {c : (Rom Q A).Adv G RG α} {k : α → (Rom Q A).Adv G RG β} {s o} :
    Run H h (c >>= k) s o ↔ ∃ a s', Run H h c s (a, s') ∧ Run H h (k a) s' o := by
  simp only [Run, serve_bind, pl_bind, mem_bind, Prod.exists]
@[simp] theorem run_map {c : (Rom Q A).Adv G RG α} {f : α → β} {s o} :
    Run H h (f <$> c) s o ↔ ∃ a, Run H h c s (a, o.2) ∧ f a = o.1 := by
  obtain ⟨b, t⟩ := o
  simp only [Run, serve_map, pl_map, mem_map, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨a, _, e, e', rfl⟩ => ⟨a, e, e'⟩, fun ⟨a, e, e'⟩ => ⟨a, t, e, e', rfl⟩⟩
@[simp] theorem run_call {q : G} {s o} : Run H h (call q) s o ↔ Mem H (h q s) o := by
  simp only [Run, serve_call, pl_hon]
@[simp] theorem run_pub {c : Comp Q (fun _ => A) α} {s o} :
    Run H h (pub c) s o ↔ Mem H c o.1 ∧ o.2 = s := by
  obtain ⟨b, t⟩ := o
  simp only [Run, pub, serve_alone, pl_map, pl_hon, mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨a, e, e₁, e₂⟩ => ⟨e₁ ▸ e, e₂.symm⟩, fun ⟨e, e'⟩ => ⟨b, e, rfl, e'.symm⟩⟩
@[simp] theorem run_coin {p : PMF α} {s o} :
    Run H h (coin p) s o ↔ o.1 ∈ p.support ∧ o.2 = s := (run_pub (c := coin p)).trans (by simp)

theorem run_sim {k : ∀ x, τ → (Rom Q A).Adv G RG (RX x × τ)} (I : τ → σ → Prop)
    (hI : ∀ x t s o, I t s → Run H h (k x t) s o → I o.1.2 o.2) (c : Comp X RX α) {t s o}
    (h₀ : I t s) (e : Run H h (c.sim k t) s o) : I o.1.2 o.2 := by
  induction c generalizing t s with
  | pure a => cases run_pure'.1 e; exact h₀
  | query q k' ih =>
    obtain ⟨a, s', e₁, e₂⟩ := run_bind.1 e
    exact ih _ (hI _ _ _ _ h₀ e₁) e₂
  | sample p k' ih =>
    obtain ⟨a, s', e₁, e₂⟩ := (run_bind (c := coin p)).1 e
    cases (run_coin.1 e₁).2
    exact ih _ h₀ e₂
end run

/-- Servers, clients, the sessions as they started, and the book. -/
structure Wd (S : Scheme Q (fun _ => A) Leak) where
  sv : S.Servers := {}
  cl : S.Clients := {}
  sts : List (Option S.St) := []
  book : Book := {}

variable (S) in
noncomputable def world : ∀ q : Srv ⊕ Cli (List Bytes), Wd S →
    Comp Q (fun _ => A) (SumR (Srv.Ans Leak) (Cli.Ans Leak) q × Wd S)
  | .inl q, w => (fun o => (o.1, { w with sv := o.2, book := S.note w.book q o.1 })) <$> S.servers q w.sv
  | .inr q, w => (fun o => (o.1, { w with
      cl := o.2, sts := w.sts ++ (o.2.sessions.drop w.sts.length).map (·.map Prod.snd) })) <$>
      S.clients ⊤ q w.cl

theorem adv_ind {G : Type} {RG : G → Type} {α : Type} {p : (Rom Q A).Adv G RG α → Prop}
    (h₀ : ∀ a, p (.pure a)) (h₁ : ∀ {β : Type} (c : (Rom Q A).Prog β) k, (∀ b, p (k b)) → p (alone c >>= k))
    (h₂ : ∀ q k, (∀ b, p (k b)) → p (call q >>= k)) (c) : p c := by
  induction c with
  | pure a => exact h₀ a
  | query q k ih =>
    cases q with
    | inl q => exact h₁ (ask q) k ih
    | inr q => exact h₂ q k ih
  | sample μ k ih => exact h₁ (coin μ) k ih

theorem serve_both {α} (c : DProg Q A Leak α) (sv : S.Servers) (cl : S.Clients) (sts bk) :
    serve (both S.servers (S.clients ⊤)) c (sv, cl) =
      (fun o => (o.1, o.2.sv, o.2.cl)) <$> serve (world S) c ⟨sv, cl, sts, bk⟩ := by
  induction c using adv_ind generalizing sv cl sts bk with
  | h₀ a => rfl
  | h₁ c k ih => simp [fun b => ih b sv cl sts bk]
  | h₂ q k ih =>
    cases q <;> simp only [serve_bind, serve_call, both, world, hon_map, bind_map_left, map_bind] <;>
      exact congrArg _ (funext fun o => ih o.1 _ _ _ _)

theorem serve_keeping {α} (c : DProg Q A Leak α) (sv : S.Servers) (cl : S.Clients) (sts bk) :
    serve S.servers (wrap S.noted (wrap S.noted (wrap (keeping S) c (cl, sts)) bk) bk) sv =
      (fun o => ((((o.1, o.2.cl, o.2.sts), o.2.book), o.2.book), o.2.sv)) <$>
        serve (world S) c ⟨sv, cl, sts, bk⟩ := by
  induction c using adv_ind generalizing sv cl sts bk with
  | h₀ a => rfl
  | h₁ c k ih => simp [ih]
  | h₂ q k ih =>
    cases q <;> simp only [serve_bind, serve_call, wrap_bind, wrap_call, keeping, noted, pub,
      wrap_alone, serve_alone, world, hon_map, bind_map_left, map_bind] <;>
      exact congrArg _ (funext fun o => ih o.1 _ _ _ _)

variable (P bytes) (T : Tools Q A F Leak)

/-- The desk and the world answer the bookkeeper. -/
noncomputable def opH (q : Op Q F) (s : Desk Q O F × Wd S) :
    Comp Q (fun _ => A) (q.Ans A O Leak × (Desk Q O F × Wd S)) :=
  pl ((fun o => (o.1.1, o.1.2, o.2)) <$> serve (world S) (desk P bytes T q s.1) s.2)

theorem hon_plain {α} (c : (Rom Q A).Prog α) : hon (pl c) = c := by
  induction c with
  | pure a => rfl
  | query q k ih => rcases q with e | q; exacts [e.elim, congrArg (Comp.query _) (funext ih)]
  | sample μ k ih => exact congrArg (Comp.sample μ) (funext ih)

theorem serve_desk {α} (c : BProg Q A O F Leak α) (d : Desk Q O F) (w : Wd S) :
    serve (world S) (wrap (desk P bytes T) c d) w =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (opH P bytes T) c (d, w) :=
  serve_wrap_of _ _ _ (fun _ _ => (hon_plain _).symm) c d w

variable {P bytes T} in
theorem mem_opH {H q s o} : Mem H (opH P bytes T q s) o ↔
    Run H (world S) (desk P bytes T q s.1) s.2 ((o.1, o.2.1), o.2.2) := by
  obtain ⟨a, d, w⟩ := o
  simp only [opH, pl_map, mem_map, Run, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, _, e, rfl, rfl, rfl⟩ => e, fun e => ⟨_, _, _, e, rfl, rfl, rfl⟩⟩

end T13
end Sylvanite.Final.Uc
