import NistP.Cores.P384Ifma256.Flow
import NistP.Cores.Glue.Sound
/-! # Soundness of `Flow.realised` -/
namespace NistP.Flow
open NistP.Arith NistP.Arith.Net NistP.Arith.Glue Isa.Sym FPoly

variable {m : Nat}

theorem run_prefix {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R] (val : R → Nat) :
    ∀ (l : List Item) (env : List R), ∃ r, Flow.run val env l = env ++ r
  | [], env => ⟨[], by simp [Flow.run]⟩
  | i :: l, env => by
    obtain ⟨r, h⟩ := run_prefix val l (env ++ i.eval val env)
    exact ⟨i.eval val env ++ r, by rw [Flow.run, h, List.append_assoc]⟩

theorem slp_flow_eval {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R] (val : R → Nat) (s : Slp) (x : List R)
    (h : x.length = s.nIn) : s.flow.eval val x = s.eval x := by
  have e : ((List.range s.nIn).map Expr.var).map (·.eval x) = x := by
    apply List.ext_getElem (by simp [h])
    intro i h1 h2; simp [Expr.eval, List.getD_eq_getElem?_getD, h2]
  have l : (s.eval x).length = s.outs.length := by simp [Slp.eval]
  simp only [Flow.eval, Slp.flow, Flow.run, Item.eval, e]
  apply List.ext_getElem (by simp [l])
  intro i h1 h2
  simp [Expr.eval, List.getD_eq_getElem?_getD, ← h, h2]

/-- The relations that flows define. -/
def flowRel (m : Nat) (flows : List Flow) (id : Nat) (a b : List (ZMod m)) : Prop :=
  ∀ f, flows[id]? = some f → b = f.eval ZMod.val a

section
variable (ρ : Nat → ZMod m)

def pv (p : FPoly m) : ZMod m := FPoly.val ρ p.t

local notation "φ" => pv ρ

theorem pv_var (i : Nat) : φ (var i) = ρ i := val_var ρ i

def Known.Ok (k : Known m) : Prop := φ k.res = pickOf ZMod.val k.lo k.len (φ k.x) (k.alts.map φ)

variable {ρ} (h0 : 0 < m)
include h0

theorem H : SlpHom φ := FPoly.hom ρ (ZMod.natCast_self m) h0

theorem same_pv {p q : FPoly m} (h : same p q = true) : φ p = φ q := by
  have := (H (ρ := ρ) h0).sub p q
  simp only [same, List.isEmpty_iff] at h
  rw [pv, h] at this
  exact (sub_eq_zero.1 this.symm)

theorem sames_val : ∀ {a b : List (FPoly m)}, sames a b = true → a.map φ = b.map φ
  | [], [], _ => rfl
  | p :: a, q :: b, h => by
    simp only [sames, Bool.and_eq_true] at h
    simp only [List.map_cons, same_pv h0 h.1, sames_val h.2]

theorem findKnown_val {lo len x alts p} : ∀ {ks : List (Known m)}, (∀ k ∈ ks, k.Ok ρ) →
    findKnown lo len x alts ks = some p → φ p = pickOf ZMod.val lo len (φ x) (alts.map φ)
  | k :: r, hk, h => by
    unfold findKnown at h
    split at h
    · rename_i c; cases h
      rw [← c.1, ← c.2.1, ← same_pv h0 c.2.2.1, ← sames_val h0 c.2.2.2]
      exact hk k (List.mem_cons_self ..)
    · exact findKnown_val (fun k g => hk k (List.mem_cons_of_mem _ g)) h

theorem symRun_val {ks : List (Known m)} (hk : ∀ k ∈ ks, k.Ok ρ) : ∀ {l env r}, symRun ks env l = some r →
    r.map φ = Flow.run ZMod.val (env.map φ) l
  | [], env, r, h => by cases h; rfl
  | .app s a :: l, env, r, h => by
    rw [symRun] at h
    rw [symRun_val hk h, Flow.run, Item.eval, List.map_append, (H h0).slp, (H h0).exprs]
  | .pick lo len x alts :: l, env, r, h => by
    rw [symRun] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    rw [symRun_val hk h, Flow.run, Item.eval, List.map_append, List.map_singleton, findKnown_val h0 hk hp,
      (H h0).exprs, (H h0).expr]

variable {N : Nat} {v : Nat → ZMod m} (hv : ∀ i < N, ρ i = v i)
include hv

theorem linTerms_val : ∀ {l acc p}, linTerms N l acc = some p → φ p = φ acc + linSum v l
  | [], acc, p, h => by cases h; simp [linSum]
  | (i, c) :: r, acc, p, h => by
    unfold linTerms at h
    split at h
    · rename_i hi
      rw [linTerms_val h, (H h0).add, (H h0).mul, (H h0).int, linSum]
      simp only [pv_var, hv i hi]; ring
    · cases h

theorem linPolys_val : ∀ {l : List Lin} {a}, linPolys N l = some a → a.map φ = l.map (·.eval v)
  | [], a, h => by cases h; rfl
  | l :: r, a, h => by
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    have := linTerms_val h0 hv hp
    rw [(H h0).int] at this
    simp only [List.map_cons, linPolys_val hq, this, Lin.eval, add_comm]

omit h0 in
theorem vars_val {b n : Nat} (h : b + n ≤ N) : (vars m b n).map φ = (List.range' b n).map v := by
  refine (map_vars ρ b n).trans ?_
  exact List.map_congr_left fun i hi => hv i (by have := List.mem_range'_1.1 hi; omega)

variable {flows : List Flow} {steps : List FStep} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
  (hR : ∀ id a b, R id a b → flowRel m flows id a b) (hs : ∀ x ∈ steps, x.Holds (withPick R) v)
include hR hs

local notation "cx" => Ctx.mk N flows (Trie.ofList steps)

omit h0 hv in
theorem step_flow {s st f} (h : (Trie.ofList steps).get s = some st) (hf : flows[st.id]? = some f) (hi : st.id < 2 ^ 20) :
    (List.range' st.base st.n).map v = f.eval ZMod.val (st.args.map (·.eval v)) := by
  rw [Trie.get_ofList] at h
  have := hs st (List.mem_of_getElem? h)
  rw [FStep.Holds, withPick, ite_eq_left hi] at this
  exact hR _ _ _ this f hf

theorem fact_val {ks : List (Known m)} (hk : ∀ k ∈ ks, k.Ok ρ) {s k z} (h : fact cx ks s k = some z) : φ z = 0 := by
  obtain ⟨st, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a, h3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨env, h4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, h5, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i c; cases h
    have := congrArg (·[k]?) (step_flow hR hs h1 h2 c.1)
    simp only [Flow.eval, List.getElem?_map, h5, List.getElem?_range' c.2.1, Option.map_some, Option.some.injEq, one_mul] at this
    rw [(H h0).sub, (H h0).expr, symRun_val h0 hk h4, linPolys_val h0 hv h3, ← this]
    simp only [pv_var, hv _ c.2.2, sub_self]
  · cases h

theorem subFacts_val {ks : List (Known m)} (hk : ∀ k ∈ ks, k.Ok ρ) : ∀ {l p q}, subFacts cx ks l p = some q → φ q = φ p
  | [], p, q, h => by cases h; rfl
  | (s, k, a) :: r, p, q, h => by
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    rw [subFacts_val hk h, (H h0).sub, (H h0).mul, fact_val h0 hv hR hs hk hz]; simp

theorem rewrite_val {ks : List (Known m)} (hk : ∀ k ∈ ks, k.Ok ρ) {p q h} (e : rewrite cx ks p h = some q) : φ q = φ p := by
  match h with
  | none => cases e; rfl
  | some (t, z) =>
    obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · rename_i c; cases e; rw [← same_pv h0 c, subFacts_val h0 hv hR hs hk hd]
    · cases e

theorem rewrites_val {ks : List (Known m)} (hk : ∀ k ∈ ks, k.Ok ρ) : ∀ {a h b}, rewrites cx ks a h = some b → b.map φ = a.map φ
  | [], _, b, e => by cases e; rfl
  | p :: r, h, b, e => by
    obtain ⟨q, hq, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [List.map_cons, rewrite_val h0 hv hR hs hk hq, rewrites_val hk hl]

theorem lines_val {ks : List (Known m)} (hk : ∀ k ∈ ks, k.Ok ρ) : ∀ {l env h r}, lines cx ks env l h = some r →
    r.map φ = Slp.runLines (env.map φ) l
  | [], env, _, r, e => by cases e; rfl
  | x :: l, env, h, r, e => by
    obtain ⟨q, hq, e⟩ := Option.bind_eq_some_iff.1 e
    rw [lines_val hk e, Slp.runLines, List.map_append, List.map_singleton, rewrite_val h0 hv hR hs hk hq, (H h0).expr]

theorem item_val {ks : List (Known m)} (hk : ∀ k ∈ ks, k.Ok ρ) {env i h r} (e : item cx ks env i h = some r)
    (hn : i.eval ZMod.val (env.map φ) ≠ [] → ρ (N + env.length) = (i.eval ZMod.val (env.map φ)).headD 0) :
    (∀ k ∈ r.1, k.Ok ρ) ∧ r.2.map φ = i.eval ZMod.val (env.map φ) := by
  match i, h with
  | .app q a, .whole h s =>
    obtain ⟨st, h1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, h2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨a', h3, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · rename_i c; cases e
      refine ⟨hk, ?_⟩
      have hb := linPolys_val h0 hv h2
      rw [vars_val hv c.2.2.2.2.2, step_flow hR hs h1 c.2.1 c.1, slp_flow_eval _ _ _ (by rw [← hb]; simp [c.2.2.2.1]),
        ← hb, ← sames_val h0 c.2.2.1, rewrites_val h0 hv hR hs hk h3, (H h0).exprs, Item.eval]
    · cases e
  | .app q a, .lines h l =>
    obtain ⟨a', h1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, h2, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨hk, ?_⟩
    rw [Item.eval, ← (H h0).exprs, ← rewrites_val h0 hv hR hs hk h1, Slp.eval, ← lines_val h0 hv hR hs hk h2, List.map_map]
    exact List.map_congr_left fun i _ => (H h0).getD _ i
  | .pick lo len x alts, .picked h s =>
    obtain ⟨st, h1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨b, h2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨a', h3, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · rename_i c; cases e
      refine ⟨hk, ?_⟩
      rw [Trie.get_ofList] at h1
      have := hs st (List.mem_of_getElem? h1)
      rw [FStep.Holds, c.1, show 2 ^ 20 + 128 * lo + len = pickId lo len from rfl, withPick_pick c.2.1, Pick,
        ← linPolys_val h0 hv h2, ← sames_val h0 c.2.2.1, rewrites_val h0 hv hR hs hk h3, (H h0).exprs, c.2.2.2.1] at this
      simp only [List.range'_one, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.tail_cons, List.headD_cons] at this
      simp only [List.map_singleton, pv_var, hv _ c.2.2.2.2, this, Item.eval, pickOf, Int.cast_zero]
    · cases e
  | .pick lo len x alts, .named =>
    cases e
    replace hn := hn (by simp [Item.eval])
    simp only [Item.eval, List.headD_cons] at hn
    refine ⟨fun k h => ?_, by simp only [List.map_singleton, pv_var, hn, Item.eval]⟩
    rcases List.mem_cons.1 h with rfl | h
    · simp only [Known.Ok, pv_var, hn, (H (ρ := ρ) h0).exprs, (H (ρ := ρ) h0).expr]
    · exact hk k h
  | .app .., .picked .. | .app .., .named | .pick .., .whole .. | .pick .., .lines .. => cases e

theorem allItems_val : ∀ {l hs' env} {ks : List (Known m)} {r}, (∀ k ∈ ks, k.Ok ρ) → allItems cx ks env l hs' = some r →
    (∀ j, ρ (N + j) = (Flow.run ZMod.val (env.map φ) l).getD j 0) →
    (∀ k ∈ r.1, k.Ok ρ) ∧ r.2.map φ = Flow.run ZMod.val (env.map φ) l
  | [], _, env, ks, r, hk, e, _ => by cases e; exact ⟨hk, rfl⟩
  | i :: l, h :: t, env, ks, r, hk, e, hn => by
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    · obtain ⟨a, b⟩ := item_val h0 hv hR hs hk hx (fun z => by
        obtain ⟨w, hw⟩ := run_prefix ZMod.val l (env.map φ ++ i.eval ZMod.val (env.map φ))
        rw [hn, Flow.run, hw]
        obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil z
        rw [hy]; simp [List.getD_eq_getElem?_getD])
      have := allItems_val a e (by rw [List.map_append, b]; exact hn)
      rwa [List.map_append, b] at this
end

/-- STATUS: if `Flow.realised` accepts, the facts about the code's elements imply that its results are those of the flow. -/
theorem realised_sound {N flows steps t ins res hs ho} (h : realised m N flows steps t ins res hs ho = true)
    {R : Nat → List (ZMod m) → List (ZMod m) → Prop} (hR : ∀ id a b, R id a b → flowRel m flows id a b)
    {v : Nat → ZMod m} (hv : ∀ x ∈ steps, x.Holds (withPick R) v) :
    res.map (·.eval v) = t.eval ZMod.val (ins.map (·.eval v)) := by
  simp only [realised, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h0, h⟩ := h
  let ρ : Nat → ZMod m := fun i => if i < N then v i else (Flow.run ZMod.val (ins.map (·.eval v)) t.items).getD (i - N) 0
  have hρ : ∀ i < N, ρ i = v i := fun i hi => ite_eq_left hi
  split at h
  · rename_i a b ha hb
    split at h
    · rename_i ks env he
      split at h
      · rename_i o ho'
        have e1 := linPolys_val h0 hρ ha
        obtain ⟨k1, k2⟩ := allItems_val h0 hρ hR hv (by simp) he (fun j => by
          rw [e1]; simp only [ρ]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left])
        rw [← linPolys_val h0 hρ hb, ← sames_val h0 h, rewrites_val h0 hρ hR hv k1 ho', (H h0).exprs, k2, e1, Flow.eval]
      · cases h
    · cases h
  · cases h

end NistP.Flow
