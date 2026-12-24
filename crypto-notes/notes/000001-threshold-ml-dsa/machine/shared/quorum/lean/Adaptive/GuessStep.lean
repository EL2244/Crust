import Adaptive.GuessThin
/-! One command of the game with adaptive corruption against hold over the static game. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Skel.Dist Skel.Prog Classical Orc LazyTools
open E2E (Y upd)
variable {Q σ C τ α : Type} {G : Face Q σ C τ} {m : Machine Q σ} {O : Q → Y} {V W : Num → Com} {w v : World σ} {p : Id} {t t' : τ}
  {R : World σ → τ → τ → Prop} {I : (Num → Com) → World σ → Prop}

/-- The static game under O. -/
noncomputable abbrev low (G : Face Q σ C τ) (m : Machine Q σ) (O : Q → Y) (V : Num → Com) : Step (World σ × τ) C Ans := fun s c => under O (G.st m V s c)
theorem low_aux (L : Laws G m V R) {q : Cmd Q} (hq : Aux q) (g) :
    (low G m O V (w, t) (G.up q)).E g = (under O (step m V w q)).E fun r => g (r.1, r.2, t) := by
  simp only [low, Face.st, (L.aux q w t 0 hq).1, under_map, fun n => (L.aux q w t n hq).2]
theorem low_lift (L : Laws G m V R) (T : Prog Q Y α) (g) : ((lift G.up T).run (low G m O V) (w, t)).E g = (under O T).E fun a => g (a, w, t) := by
  induction T with
  | ret a => simp only [lift, run, E_pure, under_ret]
  | ask x k ih => simp only [lift, run, E_bind, low_aux L (q := .xof x) trivial, step, under_ask, under_ret, ih]
  | coin d k ih => simp only [lift, run, E_bind, under_coin, ih]
theorem more_nil (w : World σ) (e) : more w [] e = e := funext fun _ => if_neg nofun

structure Rel (m : Machine Q σ) (V : Num → Com) (R : World σ → τ → τ → Prop) (I : (Num → Com) → World σ → Prop) (s : State σ τ)
    (z : State σ τ × List Id) (s' : World σ × τ) : Prop where
  inv : I s.1 s.2.1
  ins : Inside V s.1
  eqs : z.1.1 = s.1 ∧ z.1.2.2 = s.2.2 ∧ ∃ e, s'.1 = out V (thin V e s.2.1) ∧ Kept V e z.2 s.2.1
  knows : Knows m V s.2.1 z.1.2.1
  time : R s.2.1 s.2.2 s'.2
/-- A party outside the sets of V has been corrupted. -/
def Dead (V : Num → Com) (s : State σ τ) : Prop := fixed s.1 = fixed V ∧ ¬ ∀ p, Honest V p → Honest s.1 p
theorem Inside.like (h : Inside V W) : fixed W = fixed V := funext fun β => funext fun d => by unfold fixed; rw [h.1 d]
theorem stands {x : Id} : Honest (corruption W p) x ↔ Honest W x ∧ x ≠ p := by
  unfold Honest corruption; dsimp only
  by_cases c : x.1 = p.1
  · rw [if_pos c, List.mem_cons]
    exact ⟨fun h => ⟨⟨h.1, fun z => h.2 (.inr z)⟩, fun z => h.2 (.inl (by rw [z]))⟩,
      fun h => ⟨h.1.1, fun z => z.elim (fun e => h.2 (Prod.ext c e)) h.1.2⟩⟩
  · rw [if_neg c]; exact ⟨fun h => ⟨h, fun z => c (by rw [z])⟩, fun h => h.1⟩
theorem claims_run (T : Tame m O I) (L : Laws G m V R) (i : I W w) (k : v.ek = w.ek) : ∀ (l : List Id) e, (∀ x ∈ l, ¬ Honest V x) →
    (∀ x, e x = none ∨ e x = w.ek x) → ∀ g, ((claims G v l).run (low G m O V) (out V (thin V e w), t)).E g = g ((), out V (thin V (more w l e) w), t)
  | [], e, _, _, g => by rw [more_nil]; exact E_pure ..
  | x :: l, e, hl, he, g => by
    have hx := hl x List.mem_cons_self
    have c : (out V (thin V e w)).ek x = e x := if_neg hx
    have z : step m V (out V (thin V e w)) (.claim x (oct ((v.ek x).getD []))) = .ret (.seen [], out V (thin V (more w [x] e) w)) := by
      rw [step, k, c]
      by_cases a : e x = w.ek x
      · have s : more w [x] e = e := funext fun y => by by_cases u : y = x <;> simp [more, u, a]
        rw [if_neg (fun u => by rw [← a, u.2.1] at u; exact (nomatch u.2.2)), s]
      · have n := (he x).resolve_right a
        obtain ⟨b, q⟩ := Option.ne_none_iff_exists'.1 fun u => a (n.trans u.symm)
        have := T.ek _ _ _ _ i q
        rw [q, if_pos ⟨hx, n, (List.length_map _).trans this.1⟩, Option.getD_some, oct_nat this.2]
        refine congrArg (fun y => Prog.ret (Ans.seen [], { out V (thin V e w) with ek := y })) (funext fun y => ?_)
        by_cases u : y = x <;> simp [upd, out, thin, more, u, hx, q]
    rw [claims, run, E_bind, low_aux L (q := .claim ..) trivial, z, under_ret, claims_run T L i k l _ (fun y a => hl y (List.mem_cons_of_mem _ a))
      fun y => by unfold more; split; exact .inr rfl; exact he y]
    exact congrArg (fun x => g (_, out V (thin V x w), t)) (funext fun y => by by_cases a : y ∈ l <;> simp [more, a])

theorem step_le (T : Tame m O I) (L : Laws G m V R) (hV : ∀ d, (V d).bad.length ≤ (V d).f) {s z s'} (h : Rel m V R I s z s') (c : Adaptive C) (g g' : _ → Rat)
    (go : ∀ a s z s', Rel m V R I s z s' → g (a, s) ≤ g' ((a, z), s')) (dead : ∀ a s, I s.1 s.2.1 → Dead V s → g (a, s) ≤ 0) (nn : ∀ r, 0 ≤ g' r) :
    (under O (adaptive G.cmd (vouch G.cmd (G.st m)) s c)).E g ≤ ((hold G m V z c).run (low G m O V) s').E g' := by
  obtain ⟨W₀, w, t₀⟩ := s; obtain ⟨⟨W, v, t⟩, u⟩ := z; obtain ⟨w', t'⟩ := s'
  obtain ⟨i, ins, ⟨e1, e2, κ, e3, kp⟩, K, r⟩ := id h
  dsimp only at i ins K r e1 e2 e3 kp
  subst W₀ t₀ w'
  have len : ∀ {w v : World σ}, Knows m V w v → v.procs.length = w.procs.length := fun K => by rw [K.procs, List.length_map]
  cases c with
  | corrupt p =>
    simp only [adaptive, hold, under_ret]
    split
    · by_cases hp : Honest V p
      · exact Rat.le_trans (dead _ _ (T.shed _ _ _ (T.corruption _ _ _ i)) ⟨ins.like, fun z => (stands.1 (z p hp)).2 rfl⟩) (E_nonneg _ nn)
      · rw [if_neg hp, run, E_pure, K.loot hp]
        obtain ⟨s1, s2, s3, s4⟩ := shed_all K kp hp
        exact go _ _ _ _ ⟨T.shed _ _ _ (T.corruption _ _ _ i), ⟨fun d => by simp only [corruption]; rw [ins.1 d], fun x a => stands.2 ⟨ins.2 x a, fun e => hp (e ▸ a)⟩⟩,
          ⟨rfl, rfl, κ, s4, s2⟩, s1, (L.only _ _ s3).1 ▸ r⟩
    · rw [run, E_pure]; exact go _ _ _ _ h
  | base c =>
    have kn := L.known w v t c K.procs
    simp only [adaptive, hold, vouch, K.actor, K.owner, K.shift, K.vouched, K.due, kn.1, kn.2]
    by_cases ok : ∀ p ∈ (G.cmd c).bind w.actor, Honest W p
    case neg => rw [if_neg ok, if_pos fun z => ok z.1, under_ret, run, E_pure]; exact go _ _ _ _ h
    by_cases vo : ∀ q ∈ G.cmd c, Vouched W w q
    case neg => rw [if_pos ok, if_neg vo, if_pos fun z => vo z.2, under_map, under_ret, run, E_pure]; exact go _ _ _ _ h
    rw [if_pos ok, if_pos vo, if_neg (not_not_intro ⟨ok, vo⟩), under_map]
    have inv : ∀ q, G.inner w t c = some q → ∀ x, (under O (step m W w q)).Supp x → I W x.2 ∧ Grew w x.2 q ∧ Stays W w q x.2 := fun q e x hx => by
      obtain ⟨q', e1, e2⟩ := L.who _ _ _ _ e
      rw [e1, Option.bind_some, (e2 w).1] at ok
      exact ⟨T.step W w q i ok x hx, (grew q).under_supp hx, (stays q ok).under_supp hx⟩
    split
    · next p e =>
      obtain ⟨e, hp⟩ := Option.filter_eq_some_iff.1 e
      replace hp := of_decide_eq_true hp
      have ow := L.own w t t' c p r e hp
      simp only [E_run_map, low_lift L, Face.st, kn.1, kn.2]
      cases z : G.inner w t c with
      | none =>
        simp only [z] at ow
        rw [under_ret, under_ret, len K]
        exact go _ _ _ _ ⟨i, ins, ⟨rfl, rfl, κ, rfl, kp.1, fun x a => (List.mem_cons.1 a).elim (· ▸ hp) (kp.2 x),
          fun x a => (kp.3 x a).imp id (List.mem_cons_of_mem _)⟩, K, ow w rfl⟩
      | some q =>
        simp only [z] at ow
        obtain ⟨q', e1, e2⟩ := L.who _ _ _ _ z
        rw [e1, Option.bind_some, (e2 w).2.1] at e
        simp only [under_map]
        refine Rat.le_trans (E_mono_supp (g := fun x => if I W x.2 ∧ Grew w x.2 q ∧ Stays W w q x.2 then _ else 0)
          fun x hx => le_of_eq' (if_pos (inv q z x hx)).symm)
          (own K q e hp _ _ fun x y H => ?_)
        split
        · next j =>
          rw [H.1, len H.2.1]
          exact go _ _ _ _ ⟨j.1, ins, ⟨rfl, rfl, κ, H.same' hp ((T.flag _ _ j.1).trans (T.flag _ _ i).symm), kp.mine j.2.2 e hp⟩, H.2.1, ow _ j.2.1⟩
        · exact nn _
    · next e =>
      have ho : ∀ p ∈ (G.cmd c).bind (owner w), Honest V p := fun p a => Classical.not_not.1 fun n =>
        Option.filter_eq_none_iff.1 e p a (decide_eq_true n)
      have ha : ∀ p ∈ (G.cmd c).bind w.actor, Honest V p := fun p a => ho p (by
        obtain ⟨q, a1, a2⟩ := Option.bind_eq_some_iff.1 a
        exact Option.bind_eq_some_iff.2 ⟨q, a1, by cases q <;> first | exact a2 | cases a2⟩)
      obtain ⟨f1, f2⟩ := L.far w t t' c r ha
      rw [E_run_bind, claims_run T L i K.ek _ _ (fun x a => kp.2 x (List.mem_filter.1 a).1) kp.sub, run, E_bind]
      unfold Face.fwd at f1 f2
      have on := fun e => L.only (out V w) (out V (thin V e w)) rfl
      simp only [Face.st, low, fun e => (on e).2.1, fun e => (on e).2.2, f1, run, E_pure]
      cases z : G.inner w t c with
      | none =>
        simp only [z] at f2
        simp only [Option.map_none, under_ret, Option.getD_none, Option.any_none, keep_none, more_nil, Bool.false_eq_true, not_false_eq_true,
          decide_true, keep_all, len K]
        exact go _ _ _ _ ⟨i, ins, ⟨rfl, rfl, κ, rfl, kp⟩, K, f2 w rfl⟩
      | some q =>
        simp only [z] at f2
        obtain ⟨q', e1, e2⟩ := L.who _ _ _ _ z
        rw [e1, Option.bind_some, (e2 w).2.1] at ho
        simp only [Option.map_some, under_map, Option.getD_some, Option.any_some]
        rw [show step m V (out V (thin V _ w)) (shift V w q) = _ from far ins hV q ho ((e2 w).2.2 W ▸ vo q' e1 :), under_map,
          thin_step ins kp q ho, under_map]
        refine E_mono_supp fun x hx => ?_
        obtain ⟨j1, j2, j3⟩ := inv q z x hx
        have K' := (far_knows T.told K ins q ho).under_supp hx (T.flag _ _ j1)
        rw [len K']
        exact go _ _ _ _ ⟨j1, ins, ⟨rfl, rfl, _, rfl, kp.other j3 ho⟩, K', f2 _ j2⟩
end Threshold.Moulin.Guess
