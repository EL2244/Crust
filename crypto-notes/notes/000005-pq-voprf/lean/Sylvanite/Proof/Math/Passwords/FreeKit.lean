import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Proof.Math.Passwords.ToolsLazy
import Sylvanite.Proof.Math.Passwords.ToolsRename
import Sylvanite.Proof.Math.Passwords.ToolsFlat
import Sylvanite.Proof.Math.Passwords.Hide
import Sylvanite.Proof.Math.Passwords.BridgeDefs
/-! Programs that make the same calls, and the functionality without its inputs. -/
open ENNReal
namespace Sylvanite

/-- Two programs that make the same left calls and no right call. -/
inductive BisL {Q G : Type} {R : Q → Type} {RG : G → Type} {α β : Type} (Φ : α → β → Prop) :
    Comp (Q ⊕ G) (SumR R RG) α → Comp (Q ⊕ G) (SumR R RG) β → Prop
  | pure {a b} : Φ a b → BisL Φ (.pure a) (.pure b)
  | query (q : Q) {k k'} : (∀ r, BisL Φ (k r) (k' r)) → BisL Φ (.query (.inl q) k) (.query (.inl q) k')
  | sample {γ : Type} (p : PMF γ) {k k'} : (∀ r ∈ p.support, BisL Φ (k r) (k' r)) → BisL Φ (.sample p k) (.sample p k')

namespace BisL
variable {Q G Q' : Type} {R : Q → Type} {RG : G → Type} {R' : Q' → Type} {α β γ δ σ τ : Type} {Φ : α → β → Prop}
  {c : Comp (Q ⊕ G) (SumR R RG) α} {c' : Comp (Q ⊕ G) (SumR R RG) β}

theorem bind {Ψ : γ → δ → Prop} {f f'} (h : BisL Φ c c') (hf : ∀ a b, Φ a b → BisL Ψ (f a) (f' b)) :
    BisL Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih
theorem map {Ψ : γ → δ → Prop} {f f'} (h : BisL Φ c c') (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) :
    BisL Ψ (f <$> c) (f' <$> c') := h.bind fun a b e => .pure (hf a b e)
theorem mono {Ψ : α → β → Prop} (h : BisL Φ c c') (hΦ : ∀ a b, Φ a b → Ψ a b) : BisL Ψ c c' := by
  simpa using h.bind (Ψ := Ψ) (f := Comp.pure) (f' := Comp.pure) fun a b e => .pure (hΦ a b e)
theorem left (c : Comp Q R α) :
    BisL (G := G) (RG := RG) Eq (c.subst fun q => Comp.ask (Q := Q ⊕ G) (R := SumR R RG) (.inl q))
      (c.subst fun q => Comp.ask (Q := Q ⊕ G) (R := SumR R RG) (.inl q)) := by
  induction c with
  | pure a => exact .pure rfl
  | query q k ih => exact .query q ih
  | sample p k ih => exact .sample p fun r _ => ih r
theorem sim {h : ∀ q, σ → Comp (Q ⊕ G) (SumR R RG) (R' q × σ)} {h' : ∀ q, τ → Comp (Q ⊕ G) (SumR R RG) (R' q × τ)}
    (I : σ → τ → Prop) (step : ∀ q s t, I s t → BisL (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    (c : Comp Q' R' α) {s t} (hs : I s t) : BisL (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (c.sim h s) (c.sim h' t) := by
  induction c generalizing s t with
  | pure a => exact .pure ⟨rfl, hs⟩
  | query q k ih => exact (step q s t hs).bind fun a b e => by rw [e.1]; exact ih _ e.2
  | sample p k ih => exact .sample p fun r _ => ih r hs
theorem lift {ρ l : Type} (g : ∀ q, ρ → PMF (R q × ρ)) (k : ∀ q, l → PMF (RG q × l)) (h : BisL Φ c c') (t : ρ) (L L' : l) :
    Lift (fun o o' => Φ o.1 o'.1 ∧ o.2.1 = o'.2.1 ∧ o.2.2 = L ∧ o'.2.2 = L') 0
      (c.run (prodH g k) (t, L)) (c'.run (prodH g k) (t, L')) := by
  induction h generalizing t with
  | pure h => exact .pure ⟨h, rfl, rfl, rfl⟩
  | query q _ ih =>
    simp only [Comp.run_query, prodH, PMF.bind_map]
    exact .bind_same _ fun o _ => ih o.1 o.2
  | sample p _ ih => exact .bind_same _ fun r hr => ih r hr t
end BisL

namespace Pw.Harden
open Final Final.Uc Final.Model

def Sess.blur (s : Session) : Session := { s with inputs := s.inputs.map fun _ => [] }
/-- The functionality without the inputs. -/
def blur (f : Uc.Fn) : Uc.Fn := { f with sessions := f.sessions.map (Option.map Sess.blur) }

section
variable {f f' : Uc.Fn} (h : blur f = blur f')
include h
theorem blur_cases : f' = { f with sessions := f'.sessions } ∧
    f.sessions.map (Option.map Sess.blur) = f'.sessions.map (Option.map Sess.blur) := by
  cases f; cases f'; simp only [blur, Uc.Fn.mk.injEq] at h ⊢; simp [h]
theorem blur_started (pre r t p) : f.started pre r t p = f'.started pre r t p := by
  have e : ∀ f : Uc.Fn, f.started pre r t p = (blur f).started pre r t p := fun f => by
    simp only [Uc.Fn.started, blur, List.any_map]
    congr 1; funext s; cases s <;> rfl
  rw [e f, e f', h]
theorem blur_len : f.sessions.length = f'.sessions.length := by simpa using congrArg List.length (blur_cases h).2
theorem blur_get (j : ℕ) : f.sessions[j]?.join.map Sess.blur = f'.sessions[j]?.join.map Sess.blur := by
  have := congrArg (·[j]?) (blur_cases h).2
  simp only [List.getElem?_map] at this
  rcases e : f.sessions[j]? with _ | _ | _ <;> rcases e' : f'.sessions[j]? with _ | _ | _ <;> simp_all
end

def paid (f : Uc.Fn) (pre : Bytes → Bytes) (ref tag req : Bytes) (n : ℕ) : Option Uc.Fn :=
  (f.owner ref).elim (some f) fun i => if f.served pre i tag (pre req) then some f else f.spend i tag n

theorem settle_snd (f : Uc.Fn) (pre v s r o) : (f.settle pre v s r o).map Prod.snd =
    (if (f.owner s.ref).any fun i => ((i, s.tag, s.req), r) ∈ f.answers then some (List.replicate s.inputs.length none)
      else o).bind fun ls => if ls.length = s.inputs.length ∧ (v → ls.all (· = none)) then
        paid f pre s.ref s.tag s.req (ls.count none) else none := by
  have : ∀ ls : List (Option Bytes), (((guard (ls.length = s.inputs.length ∧ (v → ls.all (· = none))) : Option Unit).bind fun _ =>
      (paid f pre s.ref s.tag s.req (ls.count none)).bind fun g => pure (ls.map (f.index s.ref), g)).map Prod.snd) =
      if ls.length = s.inputs.length ∧ (v → ls.all (· = none)) then paid f pre s.ref s.tag s.req (ls.count none) else none := by
    intro ls; simp only [guard]; split_ifs
    · cases paid f pre s.ref s.tag s.req (ls.count none) <;> rfl
    · rfl
  simp only [← this, ← List.map_const', ← Function.comp_def (Option.map Prod.snd), ← Option.map_bind]
  congr 1
  simp only [Uc.Fn.settle, paid, Option.bind_eq_bind]
  cases f.owner s.ref with
  | none => rfl
  | some i => simp only [Option.elim]; split_ifs <;> rfl

theorem paid_sessions (f : Uc.Fn) (ss pre ref tag req n) : paid { f with sessions := ss } pre ref tag req n =
    (paid f pre ref tag req n).map fun g => { g with sessions := ss } := by
  simp only [paid, Uc.Fn.owner, Uc.Fn.served, Uc.Fn.spend]
  cases List.idxOf? (some ref) f.keys
  · rfl
  · simp only [Option.elim]
    erw [apply_ite (Option.map _), apply_ite (Option.map _), apply_ite (Option.map _)]; rfl

theorem settle_blur (f : Uc.Fn) (ss) (s s' : Session) (e : Sess.blur s = Sess.blur s') (pre v r o) :
    (({ f with sessions := ss } : Uc.Fn).settle pre v s' r o).map Prod.snd =
      ((f.settle pre v s r o).map Prod.snd).map fun g => { g with sessions := ss } := by
  obtain ⟨_, _, _, xs, _⟩ := s
  obtain ⟨_, _, _, xs', _⟩ := s'
  simp only [Sess.blur, Session.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, e, rfl⟩ := e
  have hl : xs.length = xs'.length := by simpa using congrArg List.length e
  rw [settle_snd, settle_snd, Option.map_bind]
  simp only [paid_sessions, hl]
  refine congrArg₂ _ rfl (funext fun ls => ?_)
  simp only [Function.comp]; split_ifs <;> rfl

theorem settle_sessions {f g : Uc.Fn} {pre v s r o is} (e : f.settle pre v s r o = some (is, g)) :
    g.sessions = f.sessions := by
  have := settle_blur f f.sessions s s rfl pre v r o
  rw [e] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [this]

theorem settle_eq (f : Uc.Fn) (pre v s r o) : f.settle pre v s r o =
    (if (f.owner s.ref).any fun i => ((i, s.tag, s.req), r) ∈ f.answers then some (List.replicate s.inputs.length none)
      else o).bind fun ls => if ls.length = s.inputs.length ∧ (v → ls.all (· = none)) then
        (paid f pre s.ref s.tag s.req (ls.count none)).map (ls.map (f.index s.ref), ·) else none := by
  have : ∀ ls : List (Option Bytes), ((guard (ls.length = s.inputs.length ∧ (v → ls.all (· = none))) : Option Unit).bind fun _ =>
      (paid f pre s.ref s.tag s.req (ls.count none)).bind fun g => pure (ls.map (f.index s.ref), g)) =
      if ls.length = s.inputs.length ∧ (v → ls.all (· = none)) then
        (paid f pre s.ref s.tag s.req (ls.count none)).map (ls.map (f.index s.ref), ·) else none := by
    intro ls; simp only [guard]; split_ifs
    · cases paid f pre s.ref s.tag s.req (ls.count none) <;> rfl
    · rfl
  simp only [← this, ← List.map_const']
  simp only [Uc.Fn.settle, paid, Option.bind_eq_bind]
  cases f.owner s.ref with
  | none => rfl
  | some i => simp only [Option.elim]; split_ifs <;> rfl

theorem settle_blur' (f : Uc.Fn) (ss) (s s' : Session) (e : Sess.blur s = Sess.blur s') (pre v r o) :
    ({ f with sessions := ss } : Uc.Fn).settle pre v s' r o =
      (f.settle pre v s r o).map fun g => (g.1, { g.2 with sessions := ss }) := by
  obtain ⟨_, _, _, xs, _⟩ := s
  obtain ⟨_, _, _, xs', _⟩ := s'
  simp only [Sess.blur, Session.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, e, rfl⟩ := e
  have hl : xs.length = xs'.length := by simpa using congrArg List.length e
  rw [settle_eq, settle_eq, Option.map_bind]
  simp only [paid_sessions, hl]
  refine congrArg₂ _ rfl (funext fun ls => ?_)
  simp only [Function.comp]; split_ifs
  · simp only [Option.map_map]; rfl
  · rfl

end Pw.Harden
end Sylvanite
