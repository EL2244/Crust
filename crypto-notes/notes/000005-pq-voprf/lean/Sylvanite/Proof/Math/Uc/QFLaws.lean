import Sylvanite.Spec.Math.Uc.QFLaws
import Sylvanite.Proof.Math.Quantum.PrfTrans
import Sylvanite.Proof.Math.Uc.QFTrans
import Sylvanite.Proof.Math.Quantum.Online
import Sylvanite.Proof.Math.Live.End
/-! The laws, costs and domains that the foreign hop needs of `foreign`. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.QF
open Function
open Quantum Nizk Suite Privacy
open Sylvanite.Comp hiding pure

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β : Type}

theorem det_bind {c : Comp Q R α} {f : α → Comp Q R β} (h : c.Det) (hf : ∀ a, (f a).Det) :
    (c >>= f).Det := by
  induction h with
  | pure a => exact hf a
  | query q k _ ih => exact .query _ _ ih

theorem det_map {c : Comp Q R α} (f : α → β) (h : c.Det) : (f <$> c).Det :=
  det_bind h fun _ => .pure _

theorem det_ask (q : Q) : (ask (R := R) q).Det := .query _ _ fun _ => .pure _

theorem det_subst {c : Comp Q R α} {g : ∀ q, Comp Q' R' (R q)} (h : c.Det) (hg : ∀ q, (g q).Det) :
    (c.subst g).Det := by
  induction h with
  | pure a => exact .pure _
  | query q k _ ih => exact det_bind (hg q) ih

theorem evalD_bind (H : ∀ q, R q) {c : Comp Q R α} (h : c.Det) (f : α → Comp Q R β) (d d') :
    evalD H d' (c >>= f) = evalD H d' (f (evalD H d c)) := by
  induction h with
  | pure a => rfl
  | query q k _ ih => exact ih _

theorem evalD_map (H : ∀ q, R q) {c : Comp Q R α} (h : c.Det) (f : α → β) (d d') :
    evalD H d' (f <$> c) = f (evalD H d c) := evalD_bind H h _ d d'

theorem evalLog_bind [DecidableEq Q] (L : Log Q R) (c : Comp Q R α) (f : α → Comp Q R β) :
    L.evalLog (c >>= f) = (L.evalLog c).bind fun a => L.evalLog (f a) := by
  induction c with
  | pure a => rfl
  | sample p k _ => rfl
  | query q k ih =>
    show (L.get q).bind (fun r => L.evalLog (k r >>= f)) = ((L.get q).bind _).bind _
    simp only [ih, Option.bind_assoc]

theorem evalD_of_log [DecidableEq Q] [DecidableEq Q'] {L : Log (Q ⊕ Q') (SumR R R')} {H : ∀ q, R' q}
    (h : ∀ z r, L.get (.inr z) = some r → H z = r) {c : Comp Q' R' α} {a} (d)
    (e : L.evalLog (liftR c) = some a) : evalD H d c = a := by
  induction c with
  | pure b => exact Option.some.inj e
  | sample p k _ => cases e
  | query q k ih =>
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    cases h q r h1
    exact ih _ h2
end

variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type}
  (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop) (pc : Picks C c k)

theorem det_symbol (key kid t x) : (symbol (C := C) (c := c) (k := k) (RR := RR) key kid t x).Det :=
  det_bind (det_ask _) fun r => by
    split
    · exact det_bind (det_ask _) fun _ => .pure _
    · exact .pure _

theorem det_first (pk π) : (first (C := C) (c := c) (k := k) (RR := RR) pk π).Det :=
  det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => det_ask _

theorem qb_symbol (key kid t x) :
    (symbol (C := C) (c := c) (k := k) (RR := RR) key kid t x).QBound 2 :=
  Cost.bind (n := 1) (m := 1) (Cost.ask _) fun r => by
    split
    · exact Cost.bind (n := 1) (m := 0) (Cost.ask _) fun _ => .pure _ _
    · exact .pure _ _

theorem qb_first (pk π) : (first (C := C) (c := c) (k := k) (RR := RR) pk π).QBound 3 :=
  Cost.bind (n := 1) (m := 2) (Cost.ask _) fun _ =>
    Cost.bind (n := 1) (m := 1) (Cost.ask _) fun _ => Cost.ask _

theorem evalD_symbol (H key kid t x) :
    evalD H none (symbol (C := C) (c := c) (k := k) (RR := RR) key kid t x) =
      (C.hashes.toH (H (.inl (.inl (.ht kid t))))).bind fun h =>
        if (C.hashes.toX (H (.inl (.inl (.h1 kid t x)))) : P.F) = 0 ∨
          P.tagKey key h + C.hashes.toX (H (.inl (.inl (.h1 kid t x)))) = 0 then none
        else some (P.chi (P.tagKey key h + C.hashes.toX (H (.inl (.inl (.h1 kid t x)))))) := by
  show evalD H none (match C.hashes.toH (H (.inl (.inl (.ht kid t)))) with
    | some h => _ | _ => _) = _
  cases C.hashes.toH (H (.inl (.inl (.ht kid t)))) <;> rfl

theorem symbol_ne (H key kid t x s)
    (h : evalD H none (symbol (C := C) (c := c) (k := k) (RR := RR) key kid t x) = some s) : s ≠ 0 := by
  rw [evalD_symbol] at h
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with e
  cases h
  simpa using (not_or.1 e).2

theorem det_kz {α} {p : (C.seeding (Nz C c k)).M α} (h : p.Det) : (kz (RR := RR) p).Det :=
  det_subst (det_subst (det_subst h fun _ => det_ask _) (by
    rintro (b | (q | q | q) | q) <;> first | exact det_ask _ | exact .pure _)) fun q =>
    det_map _ (by
      generalize (part C c k QR RR (.inl q)).1 = x
      rcases x with x | x | x <;> first | exact det_ask _ | exact .pure _)

theorem qb_kz {α n} {p : (C.seeding (Nz C c k)).M α} (h : p.QBound n) : (kz (RR := RR) p).QBound n :=
  Cost.subst (fun q => Cost.map (by
      generalize (part C c k QR RR (.inl q)).1 = x
      rcases x with x | x | x <;> first | exact Cost.ask _ | exact .pure _ _) _)
    (Cost.subst (w := fun _ => 1) (by
      rintro (b | (q | q | q) | q) <;> first | exact Cost.ask _ | exact .pure _ _)
      (Cost.subst (w := fun _ => 1) (fun _ => Cost.ask (w := fun _ => 1) _) h))

variable {cp cv : ℕ} (hk : (C.suite (Nz C c k)).pk.Costs cp cv)
include hk

theorem det_check (pk π) :
    ((C.seeding (Nz C c k)).lift ((C.suite (Nz C c k)).checkKey pk π)).Det := by
  refine det_subst (det_bind (det_ask _) fun r => ?_) ?_
  · split
    · refine det_bind (det_subst (hk.det ..) fun _ => det_ask _) fun b => ?_
      split
      · exact det_bind (det_ask _) fun _ => .pure _
      · exact .pure _
    · exact .pure _
  · intro q
    unfold Seeding.base
    split
    · exact det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => det_ask _
    · exact det_ask _

theorem laws : (foreign (RR := RR) W Good pc).Laws 3 where
  det := by
    refine ⟨fun b => ?_, fun _ _ => det_map _ (det_symbol ..), fun _ _ => det_map _ (det_symbol ..),
      fun p r => ?_⟩
    · simp only [foreign]
      split
      · exact .pure _
      · refine det_bind (det_kz (det_check hk ..)) fun o => ?_
        split
        · exact det_bind (det_subst (det_first ..) fun _ => det_ask _) fun _ => .pure _
        · exact .pure _
    · simp only [foreign]
      split
      · exact .pure _
      · exact det_map _ (det_first ..)
  depth := by
    refine ⟨fun _ _ => ((qb_symbol ..).map _).mono (by decide), fun p r => ?_⟩
    simp only [foreign]
    split
    · exact .pure _ _
    · exact (qb_first ..).map _
  inv H key := by
    rintro ⟨kid, t, x, v⟩ ⟨kid', δ, t', x'⟩
    simp only [foreign, evalD_map H (det_symbol ..) _ none, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨s, h, rfl, rfl, rfl, rfl⟩
      exact ⟨s, h, rfl, rfl, rfl, div_mul_cancel₀ _ (symbol_ne _ _ _ _ _ _ h)⟩
    · rintro ⟨s, h, rfl, rfl, rfl, rfl⟩
      exact ⟨s, h, rfl, mul_div_cancel_right₀ _ (symbol_ne _ _ _ _ _ _ h), rfl, rfl⟩
  col H key t n h := by
    simp only [foreign, evalD_map H (det_symbol ..) _ none, Option.map_eq_some_iff] at h
    obtain ⟨s, -, rfl⟩ := h
    rfl
  agree b L ck e h H p key hH _ he := by
    simp only [foreign] at h ⊢
    split at h
    · cases h
    · rename_i pk π _
      rw [evalLog_bind] at h
      obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · rw [evalLog_bind] at h
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        simp only at he
        split_ifs at he with hc
        rw [hc]
        simp only
        exact (evalD_map H (det_first (C := C) pk π) _ x _).trans
          ((congrArg (fun y => some (keyAt pc p π y)) (evalD_of_log hH x hx)).trans he)
      · cases h

theorem qb_load (b) : ((foreign (RR := RR) W Good pc).load b).QBound (3 * (cv + 2) + 3) := by
  have h := Seeding.qb_wValidate (Z := C.seeding (Nz C c k)) (W := W) hk b
  unfold Seeding.wValidate at h
  simp only [foreign]
  split
  · exact .pure _ _
  · rename_i e
    rw [e] at h
    refine (qb_kz h).bind fun o => ?_
    split
    · exact Cost.bind (m := 0) (Cost.subst (w := fun _ => 1) (fun _ => Cost.ask (w := fun _ => 1) _) (qb_first ..))
        fun _ => .pure _ _
    · exact .pure _ _

omit hk

/-! ### Each entry matters only if it has the one digest expected of it -/

/-- The key and proof of a reference, with the leaves under the root. -/
noncomputable def found (p : Part (RK C c k)) (kid : Digest) :
    Option ((Pk C × Pf C c k) × (ℕ → Option (Lf k))) :=
  (chain pc p kid).map fun a =>
    (a, resolve pc.pair pc.leaf (tree (St := Unit) (Msg := Unit) p) k.logD a.2.rt)

def want (p : Part (RK C c k)) (kid : Digest) : KQ C c k → Option Digest
  | .kid0 .. => some kid
  | .kid1 _ => (digests pc p kid).map Prod.fst
  | .kid2 _ => (digests pc p kid).map Prod.snd
  | .leaf i _ => (chain pc p kid).bind fun a =>
      Nizk.expect pc.pair (tree (St := Unit) (Msg := Unit) p) a.2.rt i
  | .node i .. => (chain pc p kid).bind fun a =>
      Nizk.expect pc.pair (tree (St := Unit) (Msg := Unit) p) a.2.rt i

theorem upd_iff {p : Part (RK C c k)} {x : KQ C c k} {u d : Digest} (h : u ≠ d) (y) :
    update p x (some u) y = some d ↔ update p x none y = some d := by
  by_cases e : y = x
  · subst e; simp [h]
  · simp [update_of_ne e]

theorem found_same (p : Part (RK C c k)) (kid : Digest) (x : KQ C c k) (u : Digest) (h : want pc (update p x none) kid x ≠ some u) :
    found pc (update p x (some u)) kid = found pc (update p x none) kid := by
  have hd : digests pc (update p x (some u)) kid = digests pc (update p x none) kid := by
    unfold digests; congr 1; ext d
    cases x with
    | kid0 => exact upd_iff (fun e => h (by rw [e]; rfl)) _
    | _ => simp [update_of_ne]
  have hc : chain pc (update p x (some u)) kid = chain pc (update p x none) kid := by
    unfold chain; rw [hd]
    cases e : digests pc (update p x none) kid with
    | none => rfl
    | some d =>
      have h1 : {pk | update p x (some u) (.kid1 pk) = some d.1} =
          {pk | update p x none (.kid1 pk) = some d.1} := by
        ext pk
        cases x with
        | kid1 => exact upd_iff (fun e' => h (by simp [want, e, e'])) _
        | _ => simp [update_of_ne]
      have h2 : {π | update p x (some u) (.kid2 π) = some d.2} =
          {π | update p x none (.kid2 π) = some d.2} := by
        ext π
        cases x with
        | kid2 => exact upd_iff (fun e' => h (by simp [want, e, e'])) _
        | _ => simp [update_of_ne]
      simp only [Option.bind_eq_bind, Option.bind_some, h1, h2]
  unfold found; rw [hc]
  cases e : chain pc (update p x none) kid with
  | none => rfl
  | some a =>
    have off : (∀ i v, x ≠ .leaf i v) → (∀ i a b, x ≠ .node i a b) →
        tree (St := Unit) (Msg := Unit) (update p x (some u)) = tree (update p x none) :=
      fun h1 h2 => funext fun q => by
        cases q <;> simp only [tree]
        · rw [update_of_ne (h1 _ _).symm, update_of_ne (h1 _ _).symm]
        · rw [update_of_ne (h2 _ _ _).symm, update_of_ne (h2 _ _ _).symm]
    simp only [Option.map_some]
    cases x with
    | leaf i v =>
      rw [resolve_congr pc.pair pc.leaf (c := .leaf i v) (fun q hq => ?_) (fun d hd => ?_)]
      · cases q <;> simp only [tree] <;> rw [update_of_ne, update_of_ne] <;>
          first | simp; done | simpa using hq
      · simp only [tree, update_self]
        exact ⟨by simp, fun e' => h (by cases e'; simpa [want, e, HQ.index] using hd)⟩
    | node i a b =>
      rw [resolve_congr pc.pair pc.leaf (c := .node i a b) (fun q hq => ?_) (fun d hd => ?_)]
      · cases q <;> simp only [tree] <;> rw [update_of_ne, update_of_ne] <;>
          first | simp; done | simpa using hq
      · simp only [tree, update_self]
        exact ⟨by simp, fun e' => h (by cases e'; simpa [want, e, HQ.index] using hd)⟩
    | _ => rw [off (by simp) (by simp)]

theorem insens_found (kid) :
    Insens (fun _ => True) (Fintype.card Digest : ℝ≥0∞)⁻¹ (found pc · kid) :=
  ⟨fun p x _ => le_trans (Pr_mono _ fun u _ h => by
      by_contra hn; exact h (found_same pc p kid x u hn))
    (Hidden.pr_unif_unique (E := fun u : Digest => want pc (update p x none) kid x = some u)
      fun a b h h' => Option.some.inj (h.symm.trans h')), fun _ _ _ h => absurd trivial h⟩

theorem insens_find (H kid) : Insens (fun _ => True) (Fintype.card Digest : ℝ≥0∞)⁻¹
    fun p => evalD H none ((foreign (RR := RR) W Good pc).find p kid) := by
  convert (insens_found pc kid).comp (Option.map fun a => (k.wit ((k.tail C.hashes).extW a.2 a.1.2.msgs
    [evalD H default (first (RR := RR) a.1.1 a.1.2)])).key) using 2 with p
  simp only [foreign, found]
  cases chain pc p kid with
  | none => rfl
  | some a => exact evalD_map H (det_first a.1 a.2) _ default _

open Classical in
/-- The extractor of a load is insensitive to single entries, with error `1 / card Digest`. -/
theorem insens_load (kid pk π x) : Insens (fun _ => True) (Fintype.card Digest : ℝ≥0∞)⁻¹
    fun p => if chain pc p kid = some (pk, π) then some (keyAt pc p π x) else none := by
  convert (insens_found pc kid).comp (fun o => o.bind fun a => if a.1 = (pk, π) then
    some (k.wit ((k.tail C.hashes).extW a.2 π.msgs [x])).key else none) using 2 with p
  simp only [found]
  cases chain pc p kid with
  | none => simp
  | some a =>
    by_cases e : a = (pk, π)
    · subst e; simp [keyAt]
    · simp [e]

theorem cost_site (a) : (ask (R := RZ C c k QR RR) (site C c k QR a)).Cost
    (fun z => if z ∈ dom C c k QR then 0 else 1) 0 :=
  (Cost.ask _).mono (by simp [dom])

theorem in_first (pk π) : (first (C := C) (c := c) (k := k) (RR := RR) pk π).Cost
    (fun z => if z ∈ dom C c k QR then 0 else 1) 0 :=
  Cost.bind (n := 0) (m := 0) (cost_site (.inr (.inr (.inl pk)))) fun h₀ =>
    Cost.bind (n := 0) (m := 0) (cost_site (.inr (.inr (.inr (.inl (h₀, π.rt)))))) fun h₁ =>
      cost_site (RR := RR) (.inr (.inr (.inr (.inr h₁))))

theorem inside : (foreign (RR := RR) W Good pc).Inside (dom C c k QR) where
  name key t := Cost.map (Cost.bind (n := 0) (m := 0) (cost_site (.inl (_, _))) fun r => by
    split
    · exact Cost.bind (n := 0) (m := 0) (cost_site (.inr (.inl (_, _, _)))) fun _ => .pure _ _
    · exact .pure _ _) _
  find p r := by
    simp only [foreign]
    split
    · exact .pure _ _
    · exact (in_first ..).map _

end Sylvanite.Final.Uc.QF
