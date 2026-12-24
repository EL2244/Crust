import Potluck.BlackBox.Pure
/-! Redirecting the last hash changes nothing until `a` is hashed early or a dummy message is touched. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single (SignerQ SignerSig)
variable {C : Ctx} {α β : Type} {N : Nat} {S : Sig}

abbrev Log (C : Ctx) (N : Nat) := List (Event C N)

/-- The values of `a` that have been hashed. -/
def seen (a : Fin N → Vector C.K 7) : Log C N → List (Vector C.K 7)
  | [] => []
  | .ro q _ :: l => if q.tag = .H23 then fieldA C q :: seen a l else seen a l
  | .fin j _ :: l => a j :: seen a l

def Early (a : Fin N → Vector C.K 7) : Log C N → Prop
  | [] => False
  | .ro _ _ :: l => Early a l
  | .fin j _ :: l => a j ∈ seen a l ∨ Early a l

def Touch (Hid : Query → Prop) (l : Log C N) : Prop := ∃ q a, Event.ro q a ∈ l ∧ Hid q

theorem seen_cons {a : Fin N → Vector C.K 7} {l x} (e) (h : x ∈ seen a l) : x ∈ seen a (e :: l) := by
  cases e <;> simp only [seen] <;> grind

theorem seen_fin {a : Fin N → Vector C.K 7} {l j mu} (h : Event.fin j mu ∈ l) : a j ∈ seen a l := by
  induction h with
  | head => exact List.mem_cons_self
  | tail e _ ih => exact seen_cons e ih

theorem Early.cons {a : Fin N → Vector C.K 7} {l} (e) (h : Early a l) : Early a (e :: l) := by
  cases e; exact h; exact .inr h

theorem fin_unique {a : Fin N → Vector C.K 7} {l j mu j' mu'} (hl : ¬ Early a l) (h : Event.fin j mu ∈ l)
    (h' : Event.fin j' mu' ∈ l) (e : a j = a j') : j = j' ∧ mu = mu' := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.mem_cons] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Event.fin.inj (h.trans h'.symm)
    · subst h; exact absurd (.inl (e ▸ seen_fin h')) hl
    · subst h'; exact absurd (.inl (e ▸ seen_fin h)) hl
    · exact ih (fun x => hl (x.cons _)) h h'

variable {T : Fin N → Parsed C} {Hid : Query → Prop}

theorem source_some {l q j} (h : source C T q l = some j) :
    ∃ mu, Event.fin j mu ∈ l ∧ q = point C (T j).pub.ch2 (T j).a mu (fieldCtr C q) := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    have t := fun h => (ih h).imp fun _ h => And.imp_left (List.mem_cons_of_mem e) h
    cases e with
    | ro => exact t h
    | fin i mu =>
      simp only [source] at h
      split at h
      · next e => cases h; exact ⟨mu, List.mem_cons_self, e⟩
      · exact t h

theorem redirect_same (l q) : (redirect C T l q).tag = q.tag ∧ fieldA C (redirect C T l q) = fieldA C q := by
  unfold redirect
  cases h : source C T q l with
  | none => exact ⟨rfl, rfl⟩
  | some j =>
    obtain ⟨mu, -, e⟩ := source_some h
    exact ⟨(congrArg Query.tag e).symm, by rw [Option.elim, congrArg (fieldA C) e, fieldA_point, fieldA_point]⟩

theorem redirect_other (l) {q : Query} (hq : q.tag ≠ .H23) : redirect C T l q = q := by
  unfold redirect
  cases h : source C T q l with
  | none => rfl
  | some j => obtain ⟨mu, -, e⟩ := source_some h; exact absurd (congrArg Query.tag e) hq

variable (T Hid) in
def Visible (l : Log C N) (q : Query) : Prop := source C T q l = none → ¬ Hid q

variable (T Hid) in
structure Rel (l : Log C N) (c d : Cache C.P.M) : Prop where
  ok : ¬ Early (T · |>.a) l
  agree : ∀ q, Visible T Hid l q → c.lookup q = d.lookup (redirect C T l q)
  fresh : ∀ q : Query, q.tag = .H23 → fieldA C q ∉ seen (T · |>.a) l → c.lookup q = none ∧ d.lookup q = none

theorem Rel.ro {l c d} (h : Rel T Hid l c d) (q a) : Rel T Hid (.ro q a :: l) c d :=
  ⟨h.ok, h.agree, fun x h1 h2 => h.fresh x h1 fun e => h2 (seen_cons _ e)⟩

theorem Rel.fin {l c d} (h : Rel T Hid l c d) {j} (hj : (T j).a ∉ seen (T · |>.a) l) (mu) :
    Rel T Hid (.fin j mu :: l) c d := by
  refine ⟨fun e => e.elim hj h.ok, fun q hq => ?_, fun x h1 h2 => h.fresh x h1 fun e => h2 (seen_cons _ e)⟩
  have f := fun mu ctr => h.fresh (point C (T j).pub.ch2 (T j).a mu ctr) rfl (by rwa [fieldA_point])
  by_cases e : q = point C (T j).pub.ch2 (T j).a mu (fieldCtr C q)
  · rw [redirect, source, ite_eq_left e, Option.elim, (f _ _).2, e, (f _ _).1]
  · rw [Visible, source, ite_eq_right e] at hq
    rw [redirect, source, ite_eq_right e]; exact h.agree q hq

variable (hid : ∀ j ctr, Hid (point C (T j).pub.ch2 (T j).a (T j).mu ctr))
include hid

theorem redirect_inj {l q q'} (hl : ¬ Early (T · |>.a) l) (h : Visible T Hid l q) (h' : Visible T Hid l q')
    (e : redirect C T l q = redirect C T l q') : q = q' := by
  unfold redirect at e
  cases s : source C T q l <;> cases s' : source C T q' l <;> simp only [s, s', Option.elim] at e
  · exact e
  · exact absurd (e ▸ hid _ _) (h s)
  · exact absurd (e ▸ hid _ _) (h' s')
  · obtain ⟨mu, m, x⟩ := source_some s
    obtain ⟨mu', m', x'⟩ := source_some s'
    obtain ⟨-, e1, -, e2⟩ := point_inj e
    obtain ⟨rfl, rfl⟩ := fin_unique hl m m' e1
    rw [x, e2, ← x']

theorem Rel.ask {l c d q} (h : Rel T Hid l c d) (hq : Visible T Hid l q)
    (hs : q.tag = .H23 → fieldA C q ∈ seen (T · |>.a) l) {f g : C.Ans × Cache C.P.M → Rat}
    (hfg : ∀ a c d, Rel T Hid l c d → f (a, c) ≤ g (a, d)) :
    wp (ask (S := C.O) q) c f ≤ wp (ask (S := C.O) (redirect C T l q)) d g := by
  cases e : c.lookup q with
  | some a => rw [wp_ask_hit e, wp_ask_hit ((h.agree q hq).symm.trans e)]; exact hfg _ _ _ h
  | none =>
    rw [wp_ask_miss e, wp_ask_miss ((h.agree q hq).symm.trans e)]
    refine avg_mono fun a => hfg _ _ _ ⟨h.ok, fun x hx => ?_, fun x h1 h2 => ?_⟩
    · by_cases e : x = q
      · rw [e, lookup_cons_self, lookup_cons_self]
      · rw [lookup_cons_ne e, lookup_cons_ne fun e' => e (redirect_inj hid h.ok hx hq e')]; exact h.agree x hx
    · rw [lookup_cons_ne (by rintro rfl; exact h2 (hs h1)), lookup_cons_ne (by
        rintro rfl; rw [(redirect_same l q).1] at h1; rw [(redirect_same l q).2] at h2; exact h2 (hs h1))]
      exact h.fresh x h1 h2

theorem Rel.grind {l j mu} {f g : Option (C.Key × BitVec 32) × Cache C.P.M → Rat}
    (hfg : ∀ a c d, Rel T Hid (.fin j mu :: l) c d → f (a, c) ≤ g (a, d)) (fuel : Nat) :
    ∀ ctr c d, Rel T Hid (.fin j mu :: l) c d → wp (C.grind' (T j).pub.ch2 (T j).a.toList mu fuel ctr) c f ≤
      wp (C.grind' (T j).pub.ch2 (T j).a.toList (T j).mu fuel ctr) d g := by
  induction fuel with
  | zero => exact fun _ c d h => hfg _ c d h
  | succ n ih =>
    intro ctr c d h
    simp only [Ctx.grind', Ctx.hash, wp_bind, wp_pure]
    have s : source C T (point C (T j).pub.ch2 (T j).a mu (.ofNat 32 ctr)) (.fin j mu :: l) = some j := by
      rw [source, fieldCtr_point, ite_eq_left rfl]
    have := @Rel.ask _ _ _ _ hid _ _ _ (point C (T j).pub.ch2 (T j).a mu (.ofNat 32 ctr)) h
    rw [redirect, Visible, s, fieldCtr_point, fieldA_point] at this
    refine this (fun e => nomatch e) (fun _ => List.mem_cons_self) fun a c d h => ?_
    dsimp only
    split
    · exact hfg _ c d h
    · exact ih _ c d h

omit hid

/-- The signer with presignatures `P`, whose queries are renamed by `ρ` and which grinds at the digest `ν`. -/
def hand [NeZero N] (H₀ : Hash C.P.M) (P : Fin N → C.Presig) (ρ : Log C N → Query → Query) (ν : Fin N → C.Mu → C.Mu) :
    Handler (SignerSig C (Fin N)) C.O (Nat × Log C N) :=
  pool C (P · |>.pub) (fun l q => if isRandom q.tag then ask (S := C.O) (ρ l q) else .pure (H₀ q))
    fun j mu => (C.challenge (P j).pub.ch2 (P j).a (ν j mu)).bind fun x => .pure ((P j).a, x.map fun x => mask C mu (bare (P j) x))

abbrev realHand [NeZero N] (H₀ : Hash C.P.M) (P : Fin N → C.Presig) := hand H₀ P (fun _ q => q) fun _ mu => mu

def parsed (P : Fin N → C.Presig) (μ : Fin N → C.Mu) (j : Fin N) : Parsed C := ⟨(P j).pub, (P j).a, μ j⟩

abbrev movedHand [NeZero N] (H₀ : Hash C.P.M) (P : Fin N → C.Presig) (μ : Fin N → C.Mu) :=
  hand H₀ P (redirect C (parsed P μ)) fun j _ => μ j

theorem pool_mono [NeZero N] {B : Log C N → Prop} (hB : ∀ e l, B l → B (e :: l)) (pub) (ro : _ → _ → Prog S _) (fin)
    (X : Prog (SignerSig C (Fin N)) α) {s} (h : B s.2) : All (fun r => B r.2.2) (X.simulate (pool C pub ro fin) s) :=
  all_simulate (I := fun s : Nat × Log C N => B s.2) (fun q s h => by
    cases q
    · exact all_bind.2 (all_of_forall (fun _ => hB _ _ h) _)
    · exact h
    · exact all_bind.2 (all_of_forall (fun _ => hB _ _ h) _)) X h

theorem wp_pool_fin [NeZero N] (pub) (ro : _ → _ → Prog C.O _) (fin j mu s)
    (g : (SignerSig C (Fin N)).R (.fin j mu) × Nat × Log C N → Prog C.O β) (c f) :
    wp ((pool C pub ro fin (.fin j mu) s).bind g) c f = wp (fin j mu) c fun r => wp (g (r.1, s.1, .fin j mu :: s.2)) r.2 f :=
  (wp_bind ..).trans (wp_bind (fin j mu) ..)

theorem swap [NeZero N] (H₀) {P : Fin N → C.Presig} {μ} (hid : ∀ j ctr, Hid (point C (P j).pub.ch2 (P j).a (μ j) ctr))
    {W : α × Nat × Log C N → Prop} (hW : ∀ r, W r → ¬ (Early (P · |>.a) r.2.2 ∨ Touch Hid r.2.2))
    (X : Prog (SignerSig C (Fin N)) α) : ∀ s c d, Rel (parsed P μ) Hid s.2 c d →
    wp (X.simulate (realHand H₀ P) s) c (fun r => ind (W r.1)) ≤ wp (X.simulate (movedHand H₀ P μ) s) d fun r => ind (W r.1) := by
  have lost (X : Prog (SignerSig C (Fin N)) α) (s : Nat × Log C N) (c) (h : Early (P · |>.a) s.2 ∨ Touch Hid s.2) :
      wp (X.simulate (realHand H₀ P) s) c (fun r => ind (W r.1)) ≤ 0 :=
    expect_le_on ((pool_mono (B := fun l => Early (P · |>.a) l ∨ Touch Hid l)
      (fun e _ => Or.imp (Early.cons e) fun ⟨q, a, h1, h2⟩ => ⟨q, a, List.mem_cons_of_mem _ h1, h2⟩) _ _ _ X h).simulate _ _)
      fun r hr => by rw [ind_false fun w => hW _ w hr]; exact Rat.le_refl
  generalize hr : realHand H₀ P = h₁ at lost
  generalize hm : movedHand H₀ P μ = h₂
  induction X with
  | pure a => exact fun _ _ _ _ => Rat.le_refl
  | unif n k ih => intro s c d h; simp only [simulate_unif, wp_unif]; exact avg_mono fun i => ih i s c d h
  | query q k ih =>
    intro s c d h
    have nn := wp_nonneg ((Prog.query q k).simulate h₂ s) d (f := fun r => ind (W r.1)) fun _ => ind_nonneg _
    rw [simulate_query, ← congrFun hm q] at nn
    rw [simulate_query, simulate_query, ← congrFun hr q, ← congrFun hm q]
    cases q with
    | pre => exact ih _ _ c d h
    | ro q =>
      by_cases hq : Hid q
      · refine Rat.le_trans ?_ nn
        simp only [hand, pool, wp_bind, wp_pure]
        exact wp_le _ _ fun r => lost _ _ _ (.inr ⟨q, _, List.mem_cons_self, hq⟩)
      simp only [hand, pool, wp_bind, wp_pure]
      split
      · exact (h.ro q 0).ask (T := parsed P μ) hid (fun _ => hq) (fun e => by simp [seen, e])
          fun a c d h => ih _ _ c d ⟨h.1, h.2, h.3⟩
      · exact ih _ _ c d (h.ro q _)
    | fin j mu =>
      by_cases hj : (P j).a ∈ seen (P · |>.a) s.2
      · refine Rat.le_trans ?_ nn
        rw [realHand, hand, wp_pool_fin]
        exact wp_le _ _ fun r => lost (k r.1) (s.1, .fin j mu :: s.2) r.2 (.inl (.inl hj))
      rw [realHand, movedHand, hand, hand, wp_pool_fin, wp_pool_fin]
      simp only [wp_bind, wp_pure, Ctx.challenge]
      generalize 2 ^ 32 = fuel
      have := fun f g hfg => @Rel.grind C N (parsed P μ) Hid hid s.2 j mu f g hfg fuel 0 c d (h.fin hj mu)
      dsimp only [parsed] at this
      refine this _ _ fun a c d h => ?_
      dsimp only
      generalize Option.map _ a = σ
      exact ih ((P j).a, σ) (s.1, .fin j mu :: s.2) c d h

end Faest.BlackBox
