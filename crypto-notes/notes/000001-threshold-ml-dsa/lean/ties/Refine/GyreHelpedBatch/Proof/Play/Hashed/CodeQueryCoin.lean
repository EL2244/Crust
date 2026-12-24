import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQueryBase
/-! # Calls of the function at the input of a coin -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {B B' B'' : Back c} {t t' : Trace c} {τ : Bool} {w : Where c}
theorem query_toss {ρ V tag v} (h : Go D.u τ (serveT (serve ω w) (play (.coin (.inl (ρ, V), tag))) B) t (v, B') t') :
    QSame B B' ∧ (∀ y, B'.T (.g y) = B.T (.g y)) ∧ Go D.u τ (cached w (.inr (.coin (.inl (ρ, V), tag))) B.T) t (v, B'.T) t' := by
  obtain ⟨e1, e2, y, rfl, g⟩ := query_ask (x := .coin (.inl (ρ, V), tag)) (f := id) rfl rfl (fun _ _ => rfl) (go_play.1 h)
  exact ⟨query_same (.inl ⟨_, rfl⟩) ⟨e1, e2⟩ g, fun _ => query_off g _ nofun, g⟩
attribute [local irreducible] batch in
theorem query_blank (n : TaskNo c.p) : QOnto [] (signOn (p := c.p) (S := Fq) 0 n 0 0 0) := by
  unfold signOn; exact query_batch c.g _ _ _ _ _ _
/-- What the reading of a coin gives. -/
def QRead (D : Lot c) (k : Notes c) (x : Inp) (B : Back c) (τ : Bool) (r : Option (Ext Fq)) (k₁ : Notes c) (B₁ : Back c) : Prop :=
  QSame B B₁ ∧ (∃ l, k₁ = k.list l) ∧ (∀ y, B₁.T (.g y) = B.T (.g y)) ∧ (τ = true → (∀ y ∈ k.seen, y.2 = D.u (.dig y.1)) → ∀ k', Stable k₁ k' →
    (∀ ρ r r', RidIs D k' ρ r → RidIs D k' ρ r' → r = r') → CoinsOk D k' B.T →
      CoinsOk D k' B₁.T ∧ ∀ v ∈ r, lead v (D.u (.back x)) = D.g (.val x))
/-- The batch that the parts of a name stand for. -/
def qRid (k : Notes c) (r : Run c.p) (task b : Bytes) : Rid c.p :=
  ⟨r, c.size (fix 32 task), fun a => (k.list (listing c.M task b)).helperNo (fix 32 task) a (chunks c.M b a)⟩
theorem query_cases {P : Steps c (Option (Ext Fq) × Notes c) → Prop} (x : Inp) (h0 : P (pure (none, k)))
    (h1 : ∀ (α : Type) (K : Plan c.k Fq α) f (r : Run c.p) task b bs y y₁, QOnto [] K →
      unwind k.seen (k.seen.length + 1) (x.2.headD []) = some ([ofFn (dig r), task, b], bs) → task.length = 32 → b.length = 64 * c.M →
      trail (g := c.g) K false f [] bs = some y → trail (g := c.g) K true f [] bs = y₁ →
      (x = coinInput (g := c.g) ⟨.running, [], x.2.headD [], y.1, [], [], 0⟩ y.2 →
        P ((fun v => (some v, k.list (listing c.M task b))) <$> play (.coin (.inl (qRid k r task b, Input.hashed y.1), y.2)))) ∧
      ∀ y' ∈ y₁, x.1 = label "degree" → ∀ d : ∀ v : Ext Fq, Decidable (x.2 = [x.2.headD [], three (ofFn v)]),
        P (play (.coin (.inl (qRid k r task b, Input.hashed y.1), y.2)) >>= fun v => @ite _ _ (d v)
          ((fun v => (some v, k.list (listing c.M task b))) <$> play (.coin (.inl (qRid k r task b, Input.hashed y'.1), y'.2)))
          (pure (none, k.list (listing c.M task b))))) : P (coinAt k x) := by
  have ite' {C : Prop} [Decidable C] {p q} (h : C → P p) (h' : ¬ C → P q) : P (if C then p else q) := by
    by_cases t : C
    · rw [if_pos t]; exact h t
    · rw [if_neg t]; exact h' t
  unfold coinAt
  extract_lets d
  generalize un : unwind k.seen _ d = u
  rcases u with _ | ⟨_ | ⟨kid, _ | ⟨task, _ | ⟨b, _ | _⟩⟩⟩, bs⟩
  any_goals exact h0
  conv => arg 1; whnf
  generalize hr : some? _ = w
  rcases w with _ | r
  · exact h0
  obtain rfl : ofFn (dig r) = kid := (some?_spec hr :)
  refine ite' (fun _ => h0) fun len => ?_
  extract_lets k' rid K coin
  have sh : QOnto [] K := query_blank _
  generalize e1 : trail (g := c.g) K false _ _ _ = t₁
  generalize e2 : trail (g := c.g) K true _ _ _ = t₂
  rcases t₁ with _ | y
  · exact h0
  obtain ⟨a1, a2⟩ := h1 _ K _ r task b bs y t₂ sh un (not_not.1 (not_or.1 len).1) (not_not.1 (not_or.1 len).2) e1 e2
  refine ite' a1 fun _ => ?_
  rcases t₂ with _ | y'
  · exact h0
  exact ite' (fun _ => h0) fun lb => a2 y' rfl (not_not.1 lb) _
theorem query_coinAt {x r k₁} (h : Go D.u τ (serveT (serve ω (whereOf D.zero k (.inr (.val x)))) (coinAt k x) B) t ((r, k₁), B') t') :
    QRead D k x B τ r k₁ B' := by
  revert h
  refine query_cases (P := fun p => Go D.u τ (serveT (serve ω (whereOf D.zero k (.inr (.val x)))) p B) t ((r, k₁), B') t' → QRead D k x B τ r k₁ B')
    x (fun h => ?_) fun α K fu run task b bs y y₁ sh un l1 l2 e1 e2 => ?_
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 h
    cases e
    exact ⟨.refl _, ⟨[], by simp [Notes.list]⟩, fun _ => rfl, fun _ _ _ _ _ ok => ⟨ok, nofun⟩⟩
  have tk : ofFn (fix 32 task) = task := ofFn_fix 32 _ l1
  generalize hk : k.list (listing c.M task b) = k₀
  generalize hρ : qRid k run task b = ρ
  obtain ⟨⟨f, n⟩, br, tg, -⟩ := query_trail (W := y.1) (t := y.2) e1
  obtain ⟨ty, U, ps, vy⟩ := (query_shape sh n).resolve_right fun z => by simp [z.1] at tg
  -- the name of the batch and the digest of the view
  have named (sn : ∀ y ∈ k.seen, y.2 = D.u (.dig y.1)) : ∃ rid, RidIs D k₀ ρ rid ∧ ∀ W : List (Input c.k), W.filterMap broadcast = bs →
      dgOf D rid (Input.hashed W) = x.2.headD [] := by
    obtain ⟨u1, u2⟩ := query_unwind sn un
    subst hρ hk
    refine ⟨_, ⟨fix 32 task, b, l2, rfl, by rw [tk]; exact List.subset_append_right _ _, fun a => rfl, rfl, by rw [tk]; exact u1⟩, fun W e => ?_⟩
    rw [dgOf_hashed, dgOf, e, u2, tk]; rfl
  have first {rid T} (e : dgOf D rid (Input.hashed y.1) = x.2.headD []) : coinPoint D T ρ rid (Input.hashed y.1) y.2 =
      coinInput (g := c.g) ⟨.running, [], x.2.headD [], Input.hashed y.1, [], [], 0⟩ y.2 := by
    rw [ty]; simp only [coinPoint, coinInput, e]
  have at1 {rid T} (e : dgOf D rid (Input.hashed y.1) = x.2.headD []) :
      (whereOf D.zero k (.inr (.val x))).coinIn (Input.hashed y.1) y.2 = pure (coinPoint D T ρ rid (Input.hashed y.1) y.2) := by
    rw [first e]; show pure (ite _ _ _) = _; rw [if_neg (by rw [ty]; nofun)]
  have nd : (∀ i, y.2 ≠ .coin i) → False := fun z => z _ ty
  refine ⟨fun hx h => ?_, fun y' hy lb d h => ?_⟩
  · obtain ⟨v, g, e⟩ := serves_map.1 h
    cases e
    obtain ⟨s, gg, g⟩ := query_toss g
    refine ⟨s, ⟨_, hk.symm⟩, gg, fun tt sn k' st one ok => ?_⟩
    subst tt
    obtain ⟨rid, hn, dg⟩ := named sn
    obtain ⟨v1, -, v3⟩ := query_coin g (at1 (dg _ (by simpa using br))) (hn.mono st) (fun r h => one _ _ _ h (hn.mono st)) (fun z => (nd z).elim) ok
    refine ⟨v3, fun v' hv => ?_⟩
    cases hv
    have : coinPoint D B.T ρ rid (Input.hashed y.1) y.2 = x := by
      rw [first (dg _ (by simpa using br))]
      refine Eq.trans ?_ hx.symm
      rw [ty, vy, hashed_append]; simp [coinInput, Input.hashed]
    rw [v1, this]
    exact query_lead (this ▸ coinPoint_cut ..)
  obtain rfl : y₁ = some y' := hy
  obtain ⟨v₁, B₁, t₁, g1, g2⟩ := serves_bind.1 h
  obtain ⟨s, gg, g1⟩ := query_toss g1
  have one' (tt : τ = true) (sn : ∀ y ∈ k.seen, y.2 = D.u (.dig y.1)) (k') (st : Stable k₀ k') (one : ∀ ρ r r', RidIs D k' ρ r → RidIs D k' ρ r' → r = r')
      (ok : CoinsOk D k' B.T) : ∃ rid, RidIs D k' ρ rid ∧ (∀ W : List (Input c.k), W.filterMap broadcast = bs → dgOf D rid (Input.hashed W) = x.2.headD []) ∧
        B₁.T (.coin (.inl (ρ, Input.hashed y.1), y.2)) = some v₁ ∧ CoinsOk D k' B₁.T := by
    subst tt
    obtain ⟨rid, hn, dg⟩ := named sn
    exact ⟨rid, hn.mono st, dg, (query_coin g1 (at1 (dg _ (by simpa using br))) (hn.mono st) (fun r h => one _ _ _ h (hn.mono st))
      (fun z => (nd z).elim) ok).2⟩
  split_ifs at g2 with hd
  swap
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 g2
    cases e
    exact ⟨s, ⟨_, hk.symm⟩, gg, fun tt sn k' st one ok => let ⟨_, _, _, _, z⟩ := one' tt sn k' st one ok; ⟨z, nofun⟩⟩
  obtain ⟨v, g, e⟩ := serves_map.1 g2
  cases e
  obtain ⟨s', gg', g⟩ := query_toss g
  refine ⟨s.trans s', ⟨_, hk.symm⟩, fun z => (gg' z).trans (gg z), fun tt sn k' st one ok => ?_⟩
  obtain ⟨rid, hn, dg, p, ok₁⟩ := one' tt sn k' st one ok
  subst tt
  obtain ⟨d1, d2, d3⟩ := query_last sh e1 e2
  have pr : priorCoin B₁.T ρ (Input.hashed y'.1) = some v₁ := by rw [priorCoin, d2, ← d3]; exact p
  have : coinPoint D B₁.T ρ rid (Input.hashed y'.1) y'.2 = x := by
    rw [d1]
    simp only [coinPoint, pr, Option.getD_some, dg _ (by simpa using (query_trail (W := y'.1) (t := y'.2) e2).2.1)]
    exact Prod.ext lb.symm hd.symm
  obtain ⟨v1, -, v3⟩ := query_coin g (by rw [this]; show pure (ite _ _ _) = _; rw [if_pos d1]) hn (fun r h => one _ _ _ h hn)
    (fun _ => by rw [pr]; rfl) ok₁
  refine ⟨v3, fun v' hv => ?_⟩
  cases hv
  rw [v1, this]
  exact query_lead (this ▸ coinPoint_cut ..)
end Refine.GyreHelpedBatch.Play.Hashed
