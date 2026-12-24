import Gyre.Async.Proof.Arith.FastTape
import Gyre.Async.Proof.Keys.EagerDef
import Gyre.Async.Proof.Signing.Eager
open Gyre.Async.Arith Gyre.Async.Arith.Base Gyre.Async.Base Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Base.Eager (valOn valOn_bind valOn_congr valOn_unif nextAt nextAt_fresh Fresh fresh_of_follows step_eq prob_eq leaf_finite)
open Common (mean ind mean_congr mean_comm)
open scoped ENNReal

namespace Eager
variable {α γ : Type} {u : Public} {H : Bytes → Common.Out} {T : Finset (ℕ × ℕ)} {K C : Finset ℕ}
def lazy (g : ISt) (c : ℕ → Option Blank) : Many := ⟨c, g.order, g.count, fun κ => Base.Eager.lazy ⟨g.attempts κ, g.msgs κ⟩⟩
structure Fits (g : ISt) (c : ℕ → Option Blank) : Prop where
  known : ∀ κ ∈ g.order, (c κ).isSome
  idle : ∀ κ ∉ g.order, ∀ i, g.attempts κ i = (pure none, 0)
  room : ∀ κ i, (g.attempts κ i).2 ≤ 137077 ∧ Fresh (g.attempts κ i).1 (137077 - (g.attempts κ i).2)
def Inner (T : Finset (ℕ × ℕ)) (K C : Finset ℕ) : Ask → Many → Prop
  | .commit κ .., s => κ ∈ K ∧ s.count ∈ C
  | .omega κ, _ => κ ∈ K
  | .step κ i, _ | .message κ i _, _ => (κ, i) ∈ T
  | _, _ => True
def moved (g : ISt) (κ i : ℕ) (ms : ℕ → List Bytes) (r : Attempt × ℕ) : ISt :=
  ⟨g.order, g.count, Function.update g.attempts κ (Function.update (g.attempts κ) i r), ms⟩
theorem lazy_moved (g : ISt) (c : ℕ → Option Blank) (κ i : ℕ) (ms : List Bytes) (r : Attempt × ℕ) :
    ({ lazy g c with st := Function.update (lazy g c).st κ (Base.Eager.lazy (Base.Eager.moved ⟨g.attempts κ, g.msgs κ⟩ i ms r)) } : Many) =
      lazy (moved g κ i (Function.update g.msgs κ ms) r) c := by
  simp only [lazy, moved, Many.mk.injEq, true_and]
  funext κ'
  by_cases h : κ' = κ
  · subst h
    simp only [Function.update_self, Base.Eager.moved]
  · simp only [Function.update_of_ne h]

theorem valOn_get {κ : ℕ} (hκ : κ ∈ K) (s : Many) (G : γ → ℝ≥0∞) (F : Blank × Many → Coin.P γ) (f : Src → ℝ≥0∞)
    (h : ∀ b c', c' κ = some b → (∀ j, (s.blank j).isSome → (c' j).isSome) →
      Arith.Leaf (s.get κ) (b, { s with blank := c' }) → valOn H G (F (b, { s with blank := c' })) = avg H T K C c' f) :
    valOn H G (s.get κ >>= F) = avg H T K C s.blank f := by
  cases hb : s.blank κ with
  | some b =>
    have e : s.get κ = pure (b, s) := by simp only [Many.get, hb]
    rw [e]
    exact h b s.blank hb (fun _ h => h) (e ▸ .ret _)
  | none =>
    have e : s.get κ = Coin.unif (Vec 5 (Fin 9)) >>= fun x => Coin.unif (Vec 6 (Fin 9)) >>= fun y => Coin.unif Omega >>= fun w =>
        pure (Raw.blank (x, y, w), { s with blank := Function.update s.blank κ (Raw.blank (x, y, w)) }) := by
      simp only [Many.get, hb, Arith.box, map_def, bind_assoc, pure_bind, Raw.blank, add_comm (-4 : ℤ)]
    rw [avg_blank hκ hb, mean_unif_prod, e, bind_assoc, valOn_unif]
    refine mean_congr _ fun x _ => ?_
    rw [mean_unif_prod, bind_assoc, valOn_unif]
    refine mean_congr _ fun y _ => ?_
    rw [bind_assoc, valOn_unif]
    refine mean_congr _ fun w _ => h _ _ (Function.update_self ..) (fun j hj => ?_)
      (e ▸ Link.leaf_bind_of (Link.leaf_unif x) (Link.leaf_bind_of (Link.leaf_unif y) (Link.leaf_bind_of (Link.leaf_unif w) (.ret _))))
    by_cases hj' : j = κ
    · subst hj'
      simp
    · rwa [Function.update_of_ne hj']

theorem inner_commit (κ k : ℕ) (l : Fq) (x : Vec 5 Fq) (s : Many) : inner u (.commit κ k l x) s =
    Coin.unif (Vec 14 Bool) >>= fun r => ({ s with count := s.count + 1 } : Many).get κ >>= fun y => pure
      (fun i => u.1.app (bits r) i + if 256 ≤ i.1 then nth (x + l • y.1.chunk k) (i - 256) else 0, y.2) := by
  simp only [inner, many, Level.lift_out Level.outW_hash, opened, map_def, bind_assoc, pure_bind]
theorem inner_omega (κ : ℕ) (s : Many) : inner u (.omega κ) s =
    (if κ ∉ s.order then { s with order := s.order ++ [κ] } else s : Many).get κ >>= fun y => pure (y.1.ω,
      if κ ∉ s.order then { y.2 with st := Function.update y.2.st κ ⟨fun _ => prepare (y.1.key u).A, [], fun _ => none⟩ } else y.2) := by
  simp only [inner, many, Level.lift_out Level.outW_hash, Many.passed, Option.filter_none, Option.map_none]
theorem inner_step (κ i : ℕ) (s : Many) : inner u (.step κ i) s =
    (s.st κ).step i >>= fun y => pure (y.1, { s with st := Function.update s.st κ y.2 }) := by
  simp only [inner, many, Level.lift_out Level.outW_hash, Many.passed, Option.filter_none, Option.map_none,
    Option.isSome_none, Bool.false_eq_true, if_false]
theorem inner_message (κ i : ℕ) (m : Bytes) (s : Many) : inner u (.message κ i m) s =
    (s.known κ).elim (pure ([], s)) fun b => .ask (pkEncode (b.key u).rho (b.key u).t) fun o =>
      Arith.respond (take 64 o) (fun s r mu => pure (finish (b.key u).A (b.key u).t b.s1 r mu, s)) (.message i m) (s.st κ) >>=
        fun y => pure (y.1, { s with st := Function.update s.st κ y.2 }) := by
  simp only [inner, many, Level.lift_out Level.outW_hash, Many.passed, Option.filter_none, Option.map_none,
    Option.isSome_none, Bool.false_eq_true, if_false, call_bind]

theorem serve_src (G : (ℕ → Blank) → α → ISt → ℝ≥0∞) (G' : α × Many → ℝ≥0∞)
    (hG : ∀ a g c b, (∀ κ ∈ g.order, c κ = some (b κ)) → G' (a, lazy g c) = G b a g) (p : Game.Sim α) :
    ∀ g c, Fits g c → Names (inner u) (Inner T K C) p (lazy g c) →
      valOn H G' (p.serve (inner u) (lazy g c)) = avg H T K C c fun z => worth (plainS u z) (G z.β) p g := by
  induction p with
  | ret a =>
    intro g c hg _
    refine (avg_const _).symm.trans (avg_congr fun z _ hz => hG a g c _ fun κ hκ => ?_)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hg.known κ hκ)
    rw [hz κ b hb, hb]
  | coin n k ih =>
    intro g c hg hn
    simp only [serve_coin, valOn, worth]
    rw [avg_mean]
    exact congrArg _ (funext fun i => ih i g c hg (hn i))
  | ask x k ih =>
    intro g c hg hn
    have move (κ i : ℕ) (hκ : κ ∈ g.order) (hi : (κ, i) ∈ T) (d : Attempt) (hd : Fresh d (137077 - (g.attempts κ i).2))
        (ms : ℕ → List Bytes) (k' : List Fq → Game.Sim α)
        (ih' : ∀ v g c, Fits g c → Names (inner u) (Inner T K C) (k' v) (lazy g c) →
          valOn H G' ((k' v).serve (inner u) (lazy g c)) = avg H T K C c fun z => worth (plainS u z) (G z.β) (k' v) g)
        (hn' : ∀ r, Arith.Leaf (nextAt d (g.attempts κ i).2) r →
          Names (inner u) (Inner T K C) (k' r.1) (lazy (moved g κ i ms r.2) c)) :
        valOn H (fun r => valOn H G' ((k' r.1).serve (inner u) (lazy (moved g κ i ms r.2) c))) (nextAt d (g.attempts κ i).2) =
          avg H T K C c fun z => worth (plainS u z) (G z.β) (k' (nextOn z.H (z.t κ i) d (g.attempts κ i).2).1)
            (moved g κ i ms (nextOn z.H (z.t κ i) d (g.attempts κ i).2).2) := by
      rw [avg_next hi (fun r z => worth (plainS u z) (G z.β) (k' r.1) (moved g κ i ms r.2))
        (fun r z z' e1 e2 e3 e4 => ?_) d _ (hg.room κ i).1 hd]
      · refine valOn_congr fun r hr => ih' _ _ _ ⟨hg.known, fun κ' h' j => ?_, fun κ' j => ?_⟩ (hn' r hr)
        · have : κ' ≠ κ := fun e => h' (e ▸ hκ)
          simpa only [moved, Function.update_of_ne this] using hg.idle κ' h' j
        · by_cases h' : κ' = κ
          · subst h'
            by_cases hj : j = i
            · subst hj
              simpa only [moved, Function.update_self] using nextAt_fresh d _ (hg.room _ j).1 hd r hr
            · simpa only [moved, Function.update_self, Function.update_of_ne hj] using hg.room _ j
          · simpa only [moved, Function.update_of_ne h'] using hg.room κ' j
      · rw [e2]
        refine worth_congr _ _ _ ⟨e1, e2, fun _ _ => e3 ▸ rfl, fun κ' j w hw => e4 κ' j w ?_⟩
        by_cases h' : (κ', j) = (κ, i)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
          exact .inr (by simpa only [moved, Function.update_self, hκ, not_true, or_false] using hw)
        · exact .inl h'
    cases x with
    | hash y =>
      refine (ih (H y) g c hg (hn.2 (H y, lazy g c) (.ask (H y) (.ret _)))).trans (avg_congr fun z hz _ => ?_)
      simp only [worth, plainS, hz]
    | commit κ j l x =>
      have e := inner_commit (u := u) κ j l x (lazy g c)
      rw [serve_ask, e, avg_rho hn.1.2, bind_assoc, valOn_unif]
      refine mean_congr _ fun r _ => ?_
      rw [bind_assoc]
      refine valOn_get hn.1.1 _ _ _ _ fun b c' hb hc hl => ?_
      refine (ih _ { g with count := g.count + 1 } c' ⟨fun κ hκ => hc κ (hg.known κ hκ), hg.idle, hg.room⟩
        (hn.2 (_, _) (e ▸ Link.leaf_bind_of (Link.leaf_unif r) (Link.leaf_bind_of hl (.ret _))))).trans
        (avg_congr fun z _ hz => ?_)
      have ec : (lazy g c).count = g.count := rfl
      simp only [worth, plainS, ec, Function.update_self, hz κ b hb]
      exact worth_congr _ _ _ ⟨rfl, rfl, fun k hk => (Function.update_of_ne (Nat.ne_of_gt hk) _ _).symm, fun _ _ _ _ => rfl⟩
    | omega κ =>
      have e := inner_omega (u := u) κ (lazy g c)
      have eo : (lazy g c).order = g.order := rfl
      by_cases hκ : κ ∈ g.order
      · simp only [eo, hκ, not_true, if_false] at e
        rw [serve_ask, e, bind_assoc]
        refine valOn_get hn.1 _ _ _ _ fun b c' hb hc hl => ?_
        refine (ih _ g c' ⟨fun κ hκ => hc κ (hg.known κ hκ), hg.idle, hg.room⟩
          (hn.2 (_, _) (e ▸ Link.leaf_bind_of hl (.ret _)))).trans (avg_congr fun z _ hz => ?_)
        simp only [worth, plainS, hκ, if_true, hz κ b hb]
      · simp only [eo, hκ, not_false_eq_true, if_true] at e
        rw [serve_ask, e, bind_assoc]
        refine valOn_get hn.1 _ _ _ _ fun b c' hb hc hl => ?_
        let g' : ISt := { g with
          order := g.order ++ [κ], attempts := Function.update g.attempts κ fun _ => (prepare (b.key u).A, 0)
          msgs := Function.update g.msgs κ [] }
        have e' : (⟨c', g.order ++ [κ], g.count,
            Function.update (lazy g c).st κ ⟨fun _ => prepare (b.key u).A, [], fun _ => none⟩⟩ : Many) = lazy g' c' := by
          simp only [lazy, g', Many.mk.injEq, true_and]
          funext κ'
          by_cases h : κ' = κ
          · subst h
            simp only [Function.update_self, Base.Eager.lazy]
          · simp only [Function.update_of_ne h]
        have hf : Fits g' c' := by
          refine ⟨fun κ' h => ?_, fun κ' h i => ?_, fun κ' i => ?_⟩
          · rcases List.mem_append.1 h with h | h
            · exact hc _ (hg.known _ h)
            · rw [List.mem_singleton.1 h, hb]; rfl
          · have : κ' ≠ κ := fun e => h (List.mem_append_right _ (List.mem_singleton.2 e))
            simpa only [g', Function.update_of_ne this] using hg.idle κ' (fun h' => h (List.mem_append_left _ h')) i
          · by_cases h : κ' = κ
            · subst h
              simp only [g', Function.update_self]
              exact ⟨Nat.zero_le _, fresh_of_follows (follows_prepare _) _ freshTotal_prepare.le⟩
            · simpa only [g', Function.update_of_ne h] using hg.room κ' i
        have hn' := hn.2 (b.ω, lazy g' c') (by rw [e, ← e']; exact Link.leaf_bind_of hl (.ret _))
        refine (congrArg (fun s => valOn H G' ((k b.ω).serve (inner u) s)) e').trans
          ((ih _ g' c' hf hn').trans (avg_congr fun z _ hz => ?_))
        simp only [worth, plainS, hκ, if_false, hz κ b hb, g']
    | tee κ =>
      have e : inner u (.tee κ) (lazy g c) = pure (((if κ ∈ g.order then c κ else none).map fun b => (b.key u).t).getD 0, lazy g c) := rfl
      rw [serve_ask, e]
      refine (ih _ g c hg (hn.2 (_, _) (e ▸ .ret _))).trans (avg_congr fun z _ hz => ?_)
      simp only [worth, plainS]
      split
      · rename_i hκ
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hg.known κ hκ)
        simp only [hb, hz κ b hb, Option.map_some, Option.getD_some]
      · rfl
    | step κ i =>
      have e : inner u (.step κ i) (lazy g c) = nextAt (g.attempts κ i).1 (g.attempts κ i).2 >>= fun r =>
          pure (r.1, lazy (moved g κ i g.msgs r.2) c) := by
        rw [inner_step, step_eq ((lazy g c).st κ) ⟨g.attempts κ, g.msgs κ⟩ i _ (g.msgs κ) rfl rfl rfl fun _ _ => rfl, bind_assoc]
        simp only [pure_bind, lazy_moved, Function.update_eq_self]
        rfl
      rw [serve_ask, e, bind_assoc]
      by_cases hκ : κ ∈ g.order
      · rw [valOn_bind]
        exact move κ i hκ hn.1 _ (hg.room κ i).2 _ k ih fun r hr => hn.2 (r.1, _) (e ▸ leaf_bind.2 ⟨r, hr, .ret _⟩)
      · have e1 := hg.idle κ hκ i
        have e2 : moved g κ i g.msgs (.ret none, 0) = g := by
          simp only [moved, ← pure_def, ← e1, Function.update_eq_self]
        simp only [e1, pure_def, nextAt, ret_bind, e2] at e ⊢
        refine (ih _ g c hg (hn.2 (_, _) (e ▸ .ret _))).trans (avg_congr fun z _ _ => ?_)
        simp only [worth, plainS, e1, pure_def, nextOn]
        exact congrArg _ e2.symm
    | message κ i m =>
      have e0 := inner_message (u := u) κ i m (lazy g c)
      by_cases hκ : κ ∈ g.order
      · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hg.known κ hκ)
        have ek : (lazy g c).known κ = some b := (if_pos hκ).trans hb
        rw [ek, Option.elim_some] at e0
        by_cases hr : ∃ rd, (g.attempts κ i).1 = .ret (some rd)
        · obtain ⟨rd, hrd⟩ := hr
          have e : inner u (.message κ i m) (lazy g c) = .ask (pkEncode (b.key u).rho (b.key u).t) fun o =>
              .ask (take 64 o ++ m) fun o' => nextAt (finish (b.key u).A (b.key u).t b.s1 rd (take 64 o')) (g.attempts κ i).2 >>=
                fun r => pure (r.1, lazy (moved g κ i (Function.update g.msgs κ (m :: g.msgs κ)) r.2) c) := by
            have e1 : ((lazy g c).st κ).attempts i = .ret (some rd) := hrd
            rw [e0]
            refine congrArg (Coin.Prog.ask _) (funext fun o => ?_)
            simp only [Arith.respond, e1]
            refine congrArg (Coin.Prog.ask _) (funext fun o' => ?_)
            refine (congrArg (· >>= _) (step_eq _ ⟨g.attempts κ, g.msgs κ⟩ i _ (m :: g.msgs κ) rfl rfl (Function.update_self ..)
              fun j hj => Function.update_of_ne hj _ _)).trans ?_
            simp only [bind_assoc, pure_bind, lazy_moved]
          rw [serve_ask, e]
          simp only [ask_bind, valOn]
          rw [bind_assoc, valOn_bind]
          refine (move κ i hκ hn.1 _ (fresh_of_follows (follows_finish ..) _ (by simp [freshTotal_finish])) _ k ih
            fun r hr => hn.2 (r.1, _) (e ▸ .ask (H (pkEncode (b.key u).rho (b.key u).t)) (.ask _ (leaf_bind.2 ⟨r, hr, .ret _⟩)))).trans (avg_congr fun z h1 h2 => ?_)
          simp only [worth, plainS, hκ, if_true, hrd, h2 κ b hb, Base.muOf, h1]
          rfl
        · have e : inner u (.message κ i m) (lazy g c) = .ask (pkEncode (b.key u).rho (b.key u).t) fun _ => pure ([], lazy g c) := by
            rw [e0]
            refine congrArg (Coin.Prog.ask _) (funext fun o => ?_)
            simp only [Arith.respond]
            split
            · rename_i rd h; exact (hr ⟨rd, h⟩).elim
            · simp only [pure_bind, Function.update_eq_self]
          rw [serve_ask, e]
          refine (ih [] g c hg (hn.2 (_, _) (e ▸ .ask 0 (.ret _)))).trans (avg_congr fun z _ _ => ?_)
          simp only [worth, plainS, hκ, if_true]
          split
          · rename_i rd h; exact (hr ⟨rd, h⟩).elim
          · rfl
      · have ek : (lazy g c).known κ = none := if_neg hκ
        rw [ek, Option.elim_none] at e0
        rw [serve_ask, e0]
        refine (ih [] g c hg (hn.2 (_, _) (e0 ▸ .ret _))).trans (avg_congr fun z _ _ => ?_)
        simp only [worth, plainS, hκ, if_false]

theorem valOn_forged (f : Forgery) (G : Bool → ℝ≥0∞) : ∀ ks : List (Key × List Bytes), ∃ b,
    forged (fun x => pure (H x)) ks f = pure b ∧ valOn H G (forged Coin.call ks f) = G b := by
  intro ks
  induction ks generalizing G with
  | nil => exact ⟨false, rfl, rfl⟩
  | cons y ks ih =>
    obtain ⟨b, e, -⟩ := ih G
    obtain ⟨v, e1, e2⟩ : ∃ v, Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f = (pure v : Coin.P Bool) ∧
      ∀ G, valOn H G (Arith.verify Coin.call y.1.rho y.1.A y.1.t f) = G v := ⟨_, rfl, fun _ => rfl⟩
    refine ⟨v && decide (hints f.h ≤ 55) && decide (f.msg ∉ y.2) || b, ?_, ?_⟩
    · show (Arith.verify _ _ _ _ _ >>= fun v => forged _ ks f >>= fun r => pure (v && decide (hints f.h ≤ 55) && decide (f.msg ∉ y.2) || r)) = _
      rw [e1, e]
      rfl
    · show valOn H G (Arith.verify _ _ _ _ _ >>= fun v => forged _ ks f >>= fun r => pure (v && decide (hints f.h ≤ 55) && decide (f.msg ∉ y.2) || r)) = _
      rw [valOn_bind, e2, valOn_bind]
      obtain ⟨b', e', h⟩ := ih fun r => valOn H G (pure (v && decide (hints f.h ≤ 55) && decide (f.msg ∉ y.2) || r))
      obtain rfl : b' = b := Coin.Prog.ret.inj (e'.symm.trans e)
      exact h
theorem true_eq (b : Bool) : (b = true) = ((pure b : Coin.P Bool) = pure true) := propext ⟨fun h => h ▸ rfl, fun h => Coin.Prog.ret.inj h⟩
theorem valOn_test {test : Test} (ht : Allowed test) (f : Forgery) (ks : List (Key × List Bytes)) :
    (∃ b, test (fun x => pure (H x)) ks f = pure b) ∧
      valOn H (fun b => ind (b = true)) (test Coin.call ks f) = ind (test (fun x => pure (H x)) ks f = pure true) := by
  rcases ht with rfl | ⟨D, rfl⟩
  · obtain ⟨b, e, h⟩ := valOn_forged (H := H) f (fun b => ind (b = true)) ks
    exact ⟨⟨b, e⟩, by rw [h, e, true_eq]⟩
  · exact ⟨⟨_, rfl⟩, congrArg ind (true_eq _)⟩
def reads (y : Ask × Many) : (ℕ × ℕ) × ℕ := match y.1 with
  | .commit κ .. | .omega κ => ((κ, 0), y.2.count)
  | .step κ i | .message κ i _ => ((κ, i), 0)
  | _ => 0
end Eager
open Gyre.Async.Coupling.Eager

abbrev ist0 : ISt := ⟨[], 0, fun _ _ => (pure none, 0), fun _ => []⟩
theorem dist_total {α : Type} (H : Bytes → Common.Out) (g : α → ℝ≥0∞) (p : Coin.P α) :
    mean (Coin.law p fun x => some (H x)) g = valOn H g p := by
  induction p with
  | ret a => simp only [dist_ret, mean_pure, valOn]
  | coin n k ih =>
    simp only [dist_coin, mean_bind, valOn]
    exact congrArg _ (funext ih)
  | ask x k ih => rw [dist_ask_some (o := H x) rfl, ih, valOn]
theorem eager {ι : Type} (u : Public) (H : Bytes → Common.Out) (ps : ι → Game.Sim Forgery) {test : Test} (ht : Allowed test)
    (hfin : ∀ {σ : Type} (h : (x : Ask) → σ → Coin.P (x.Reply × σ)) (s : σ), (Set.range fun i => (ps i).serve h s).Finite) :
    ∃ (T₀ : Finset (ℕ × ℕ)) (K₀ C₀ : Finset ℕ), ∀ T K C, T₀ ⊆ T → K₀ ⊆ K → C₀ ⊆ C → ∀ i,
      prob (worldRest u (ps i) test) (fun x => some (H x)) =
        avg H T K C (fun _ => none) fun z => worth (plainS u z) (fun f g =>
          ind (test (fun x => pure (H x)) (g.order.map fun κ => ((z.β κ).key u, g.msgs κ)) f = pure true)) (ps i) ist0 := by
  let rest (q : Coin.P (Forgery × Many)) : Coin.P Bool := q >>= fun y =>
    test Coin.call (y.2.order.filterMap fun κ => (y.2.blank κ).map fun b => (b.key u, (y.2.st κ).msgs)) y.1
  have e (i : ι) : worldRest u (ps i) test = rest ((ps i).serve (inner u) (Coupling.Eager.lazy ist0 fun _ => none)) := rfl
  have f2 : (⋃ q ∈ Set.range fun i => (ps i).serve (logged (inner u)) (Coupling.Eager.lazy ist0 fun _ => none, []),
      ⋃ y ∈ {y | Arith.Leaf q y}, {j | j ∈ y.2.2.map reads}).Finite :=
    (hfin _ _).biUnion fun q _ => (leaf_finite q).biUnion fun y _ => List.finite_toSet _
  refine ⟨f2.toFinset.image (·.1), f2.toFinset.image (·.1.1), f2.toFinset.image (·.2), fun T K C hT hK hC i => ?_⟩
  rw [prob_eq, dist_total]
  rw [e]
  change valOn _ _ (_ >>= _) = _
  rw [valOn_bind]
  refine serve_src (H := H) (fun b f g =>
    ind (test (fun x => pure (H x)) (g.order.map fun κ => ((b κ).key u, g.msgs κ)) f = pure true)) _
    (fun f g c b hc => ?_) (ps i) ist0 _ ⟨by simp, fun _ _ _ => rfl, fun _ _ => ⟨Nat.zero_le _, trivial⟩⟩
    (names_of_log _ _ [] fun y hy x hx => ?_)
  · rw [(valOn_test ht _ _).2, ← List.filterMap_eq_map]
    refine congrArg (fun ks => ind (test _ ks f = _)) (List.filterMap_congr fun κ hκ => ?_)
    exact congrArg (Option.map _) (hc κ hκ)
  · have h : reads x ∈ f2.toFinset := f2.mem_toFinset.2
      (Set.mem_biUnion ⟨i, rfl⟩ (Set.mem_biUnion hy (List.mem_map.2 ⟨x, hx, rfl⟩)))
    have h1 := hT (Finset.mem_image_of_mem _ h)
    have h2 := hK (Finset.mem_image_of_mem _ h)
    have h3 := hC (Finset.mem_image_of_mem _ h)
    obtain ⟨x, s⟩ := x
    cases x
    exacts [trivial, h2, trivial, ⟨h2, h3⟩, h1, h1]
end Gyre.Async.Coupling
