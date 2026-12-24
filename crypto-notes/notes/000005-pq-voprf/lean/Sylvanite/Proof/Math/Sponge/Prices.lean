import Sylvanite.Proof.Math.Final.ClientLim
/-! The weight of all hash queries of a game, honest parties included. -/
namespace Sylvanite.Final
open Model Cl
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {N : Model Q R} {G G' σ α β Leak : Type} {RG : G → Type}
  {RG' : G' → Type} {w : N.E ⊕ Q → ℕ} {v : Q → ℕ} {n m : ℕ}

private theorem bind_leaves {w : Q → ℕ} {P : α → Prop} {c : Comp Q R α} {f : α → Comp Q R β} {n m}
    (h : c.Cost w n) (l : Leaves P c) (hf : ∀ a, P a → (f a).Cost w m) : (c >>= f).Cost w (n + m) := by
  induction h with
  | pure a n => exact (hf a l).mono (Nat.le_add_left ..)
  | query q k n _ ih => exact Cost.query' (fun r => ih r (l r)) (by omega)
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b (l b)

theorem weight_hon (hv : ∀ q, w (.inr q) = v q) {c : Comp Q R α} (h : c.Cost v n) :
    (hon c : N.Prog α).Cost w n := Cost.subst (fun q => hv q ▸ Cost.ask ..) h

/-- A game whose judge costs at most `φ` of the final state, which each call raises by part of its
price. -/
theorem weight_judged (hv : ∀ q, w (.inr q) = v q) {g : ∀ q, σ → Comp Q R (RG q × σ)} {p u : G → ℕ}
    (φ : σ → ℕ) (hg : ∀ q s, (g q s).Cost v (p q))
    (hφ : ∀ q s, Leaves (fun o => φ o.2 ≤ φ s + u q) (g q s)) {j : α × σ → N.Prog β}
    (hj : ∀ o, (j o).Cost w (φ o.2)) {A : N.Adv G RG α}
    (hA : A.Cost (Sum.elim w fun q => p q + u q) n) (s : σ) :
    (serve g A s >>= j).Cost w (n + φ s) := by
  induction hA generalizing s with
  | pure a n => exact (hj (a, s)).mono (Nat.le_add_left ..)
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b s
  | query q k n _ ih =>
    have e : serve g (query q k) s = serve g (ask q) s >>= fun o => serve g (k o.1) o.2 :=
      serve_bind g (ask q) k s
    rw [e, bind_assoc]
    rcases q with q | q
    · exact Cost.query' (fun r => ih r s) (by simp [add_assoc])
    · have l : ∀ {c : Comp Q R (RG q × σ)} {P}, Leaves P c → Leaves P (hon c : N.Prog _) := by
        intro c P h; induction c with
        | pure a => exact h
        | query q k ih => exact fun r => ih r (h r)
        | sample p k ih => exact fun r => ih r (h r)
      refine (bind_leaves (m := n + (φ s + u q))
        ((serve_call (M := N) g q s).symm ▸ weight_hon hv (hg q s))
        ((serve_call (M := N) g q s).symm ▸ l (hφ q s))
        fun o ho => (ih o.1 o.2).mono (by omega)).mono (by simp; omega)

/-- Bounds on the weight `v` of the hash queries of each call. -/
structure Scheme.Prices (S : Scheme Q R Leak) (v : Q → ℕ) (lab : Bytes → ℕ)
    (cKey cLoad cBlind cEval cFin cVal : ℕ) : Prop where
  derive : ∀ m l, (S.derive m l).Cost v (lab l)
  keyGen : ∀ s, (S.keyGen s).Cost v cKey
  upkeep : ∀ k, (S.upkeep k).Cost v cKey
  validate : ∀ pk r, (S.validate pk r).Cost v cLoad
  shorten : ∀ pk, (S.shorten pk).Cost v cLoad
  stored : ∀ sh r, (S.stored sh r).Cost v cLoad
  blind : ∀ k t xs, (S.blind k t xs).Cost v cBlind
  blindEval : ∀ k t r, (S.blindEval k t r).Cost v cEval
  finalize : ∀ st r, (S.finalize st r).Cost v cFin
  evaluate : ∀ k t x, (S.evaluate k t x).Cost v cVal
  verify : ∀ k t x y, (S.verify k t x y).Cost v cVal
  fn : ∀ pk r t x, (S.fn pk r t x).Cost v (cLoad + cVal)
  few : ∀ st r, Leaves (fun o => ∀ y, o.1.2 = some y → y.length ≤ S.nOut) (S.finalize st r)

/-- The price of a call of the servers. -/
def Srv.price (lab : Bytes → ℕ) (cKey cLoad cBlind cEval cFin cVal : ℕ) : Srv → ℕ
  | .key src => src.elim 0 (fun s => lab s.2) + cKey
  | .corrupt _ => 0
  | .upkeep _ => cKey
  | .eval .. => cEval
  | .value .. => cVal
  | .check .. => cVal
  | .session .. => cLoad + cBlind + (cEval + cFin)
  | .start .. => cLoad + cBlind
  | .finish .. => cFin

def Cli.price {I} (cLoad cBlind cFin : ℕ) : Cli I → ℕ
  | .load _ => cLoad
  | .start .. => cBlind
  | .finish .. => cFin

namespace Scheme.Prices
variable {S : Scheme Q R Leak} {lab : Bytes → ℕ} {cKey cLoad cBlind cEval cFin cVal : ℕ}
  (h : S.Prices v lab cKey cLoad cBlind cEval cFin cVal)
include h

omit h in
theorem onKey {s : S.Servers} {i} {d : β} {c n} (h : ∀ k pk, (c k pk).Cost v n) :
    (S.onKey s i d c).Cost v n := by
  unfold Scheme.onKey; split
  exacts [(h _ _).map _, .pure ..]

theorem servers (q s) :
    (S.servers q s).Cost v (q.price lab cKey cLoad cBlind cEval cFin cVal) := by
  have rq : ∀ sk pk t xs, (S.request sk pk t xs).Cost v (cLoad + cBlind) := fun _ _ _ _ =>
    (h.validate ..).bind fun ⟨_, o⟩ => by cases o; exacts [.pure .., (h.blind ..).map _]
  cases q with
  | key src =>
    refine Cost.bind ?_ ?_
    · rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed]
      · exact (Cost.coin _ _).map _
      · split
        · exact .pure ..
        · exact (Cost.coin _ 0).bind' (m := lab l)
            (fun _ => (h.derive _ _).bind (m := 0) fun _ => .pure ..) (by simp)
    · rintro ⟨_ | seed, s⟩
      · exact .pure ..
      · exact (h.keyGen _).bind (m := 0) fun _ => .pure ..
  | corrupt => simp only [Scheme.servers]; exact onKey fun _ _ => .pure ..
  | upkeep => simp only [Scheme.servers]; exact onKey fun _ _ => (h.upkeep _).map _
  | eval => simp only [Scheme.servers]; exact onKey fun _ _ => (h.blindEval ..).map _
  | value => simp only [Scheme.servers]; exact onKey fun _ _ => (h.evaluate ..).map _
  | check => simp only [Scheme.servers]; exact onKey fun _ _ => (h.verify ..).map _
  | session i t xs b =>
    refine onKey fun sk pk => Cost.map (c := S.session sk pk t xs) ?_ _
    refine (rq sk pk t xs).bind ?_
    rintro ⟨_, _ | ⟨req, st⟩⟩
    · exact .pure ..
    refine (h.blindEval ..).bind ?_
    rintro ⟨_, _ | resp⟩
    exacts [.pure .., (h.finalize ..).bind (m := 0) fun _ => .pure ..]
  | start i t xs => exact (onKey fun _ _ => rq ..).bind (m := 0) fun _ => .pure ..
  | finish j r =>
    simp only [Scheme.servers]; split
    exacts [(h.finalize ..).map _, .pure ..]

theorem clients (lim q s) : (S.clients lim q s).Cost v (q.price cLoad cBlind cFin) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;> simp only [Scheme.clients, Cli.price]
  · exact (h.validate ..).bind (m := 0) fun _ => .pure ..
  · split
    exacts [.pure .., (h.stored ..).bind (m := 0) fun _ => .pure ..]
  · split
    exacts [(h.blind ..).bind (m := 0) fun _ => .pure .., .pure ..]
  · split
    · split
      exacts [.pure .., (h.finalize ..).bind (m := 0) fun _ => .pure ..]
    · exact .pure ..

omit h in
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {c : Comp Q R α} {f : α → Comp Q R β}
    (hc : Leaves P c) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | pure a => exact hf a hc
  | query q k ih => exact fun r => ih r (hc r)
  | sample p k ih => exact fun r => ih r (hc r)

variable (hv : ∀ q, w (.inr q) = v q) {A : Env N Leak α}
include hv

/-- The game of `verifAdv`. -/
theorem verif (lim) (hA : A.Cost (Sum.elim w fun q =>
      q.price cLoad cBlind cFin + S.nOut * (cLoad + cVal) * q.wFinish) n) :
    (serve (S.clients lim) A {} >>= fun o =>
      hon (every (o.2.accepted.map (S.agrees o.2.valid)))).Cost w n := by
  refine weight_judged hv (fun s => (s.accepted.map (·.outputs.length)).sum * (cLoad + cVal))
    (h.clients lim) (fun q s => ?_) (fun o => weight_hon hv ?_) hA {} |>.mono (by simp)
  · rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [Scheme.clients]
    · exact .bind_all _ fun _ => Nat.le_add_right ..
    · split_ifs
      exacts [.bind_all _ fun _ => Nat.le_add_right .., Nat.le_add_right ..]
    · split
      exacts [.bind_all _ fun _ => Nat.le_add_right .., Nat.le_add_right ..]
    · split
      · split_ifs
        · exact Nat.le_add_right ..
        · refine leaves_bind (h.few ..) ?_
          rintro ⟨⟨l, _ | y⟩, st⟩ hy
          · simp [Leaves, pure_def]
          · have := hy y rfl
            simp only [Leaves, pure_def, Cli.wFinish, Option.toList, List.map_append, List.map,
              List.sum_append, List.sum_cons, List.sum_nil, add_zero, add_mul, mul_one]
            gcongr
      · exact Nat.le_add_right ..
  · generalize o.2.accepted = l
    induction l with
    | nil => exact .pure ..
    | cons a l ih =>
      refine Cost.bind' (n := a.outputs.length * (cLoad + cVal)) ?_
        (fun _ => ih.bind (m := 0) fun _ => .pure ..) (by simp [add_mul])
      unfold Scheme.agrees; split
      · split
        · exact .pure ..
        · refine (cost_every (n := cLoad + cVal) ?_).mono (by simp; gcongr; omega)
          simp only [List.mem_map]; rintro _ ⟨io, -, rfl⟩; exact (h.fn ..).map _
      · exact .pure ..

/-- The game of `keyAdv`. -/
theorem key {good : Bytes → Bytes → Comp Q R Bool} (hg : ∀ pk r, (good pk r).Cost v cLoad)
    (hA : A.Cost (Sum.elim w fun q => q.price cLoad cBlind cFin + cLoad * q.wLoad) n) :
    (serve (S.clients ⊤) A {} >>= fun o => hon (every (o.2.pinned.map (fun v => pure (v.1 == v.2)) ++
      o.2.valid.map (fun v => (· && o.2.valid.lookup v.1 == some v.2) <$> good v.2 v.1) ++
      o.2.short.map fun v => (o.2.valid.lookup v.1).elim (pure false) fun pk =>
        (· == some v.2) <$> S.shorten pk))).Cost w n := by
  have app : ∀ {l l' : List (Comp Q R Bool)} {a b}, (every l).Cost v a → (every l').Cost v b →
      (every (l ++ l')).Cost v (a + b) := by
    intro l l' a b x y
    induction l generalizing a with
    | nil => exact y.mono (Nat.le_add_left ..)
    | cons c l ih =>
      rw [List.cons_append, every_cons]; rw [every_cons] at x
      induction c generalizing a with
      | pure d =>
        have : ∀ {c : Comp Q R Bool} {f : Bool → Bool} {a}, (c >>= fun r => .pure (f r)).Cost v a →
            c.Cost v a := by
          intro c f a h
          induction c generalizing a with
          | pure => exact .pure ..
          | query q k ih => exact Cost.query' (fun r => ih r (h.of_query.2 r)) (by have := h.of_query.1; omega)
          | sample p k ih => exact .sample _ _ _ fun r => ih r (h.of_sample r)
        exact (ih (this x)).bind (m := 0) fun _ => .pure ..
      | query q k ih' => exact Cost.query' (fun r => ih' r (x.of_query.2 r)) (by have := x.of_query.1; omega)
      | sample p k ih' => exact .sample _ _ _ fun r => ih' r (x.of_sample r)
  refine weight_judged hv (fun s => (s.valid.length + s.short.length) * cLoad)
    (h.clients ⊤) (fun q s => ?_) (fun o => weight_hon hv ?_) hA {} |>.mono (by simp)
  · rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [Scheme.clients]
    · exact .bind_all _ fun ⟨_, k⟩ => by cases k <;> simp [Leaves, Cli.wLoad, add_mul]; omega
    · split_ifs
      · exact .bind_all _ fun ⟨_, k⟩ => by cases k <;> simp [Leaves, Cli.wLoad, add_mul]; omega
      · exact Nat.le_add_right ..
    · split
      exacts [.bind_all _ fun _ => Nat.le_add_right .., Nat.le_add_right ..]
    · split
      · split_ifs
        exacts [Nat.le_add_right .., .bind_all _ fun _ => Nat.le_add_right ..]
      · exact Nat.le_add_right ..
  · refine (app (app (cost_every (n := 0) ?_) (cost_every (n := cLoad) ?_))
      (cost_every (n := cLoad) ?_)).mono (by simp [add_mul]) <;>
      simp only [List.mem_map] <;> rintro _ ⟨x, -, rfl⟩
    · exact .pure ..
    · exact (hg ..).map _
    · cases o.2.valid.lookup x.1
      exacts [.pure .., (h.shorten _).map _]

end Scheme.Prices
end Sylvanite.Final
