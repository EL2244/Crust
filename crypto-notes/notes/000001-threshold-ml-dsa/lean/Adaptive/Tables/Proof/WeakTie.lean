import Adaptive.Tables.Proof.WeakRel
import Quantum.Weak.Proof.Ends
/-! # The reduction for e plays the reporting run of the game, with the true key -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (ind pr)
open scoped ENNReal
variable {K G G' Z α β σ ε : Type} {RG : G → Type} {RG' : G' → Type} {M : Box K} {Q : Type} {R : Q → Type} {S : Regs} {cl : Bool}

theorem wreport_via (h : (x : Q) → σ → Prog G RG (R x × σ)) (g : (y : G) → Prog G' RG' (RG y)) (hit stop : σ → Q → Prop) (w : ℝ)
    (t : Tree S Q R α) (s ψ) :
    ((Weak.wreport h cl hit stop w t s).shadow ψ).via g =
      (Weak.wreport (fun x s => (h x s).via g) cl hit stop w t s).shadow ψ := by
  induction t generalizing s ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s ψ)
  | ask x k ih =>
    simp only [Weak.wreport]; split_ifs
    · rfl
    · rfl
    · rfl
    · simp only [shadow_after, Textbook.via_bind, ih]
  | act k op f ih => exact congrArg (Prog.draw _) (funext fun b => ih b s _)
  | layer l f k ih =>
    refine congrArg (Prog.draw _) (funext fun i => ?_)
    match i with
    | 0 => simp only [Tree.shadow, every, via_bind, via_map, via_each, via_serve, ih]
    | 1 => rfl

/-- The game's points depend on the public data, the keys and the exposed set alone. -/
def Regular (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) : Prop :=
  ∀ u s : M.State, u.pub = s.pub → u.key = s.key → u.seen = s.seen → pt u = pt s
theorem regular_entry : Regular (M := M) State.entry := fun u s p k se => by
  funext p' x; simp only [State.entry, State.symbol, p, k, se]
theorem regular_symbols : Regular (M := M) symbols := fun u s p k se => by
  have e1 : u.entry = s.entry := regular_entry u s p k se
  have e2 : ({ u with seen := Set.univ } : M.State).entry = ({ s with seen := Set.univ } : M.State).entry :=
    regular_entry _ _ p k rfl
  unfold symbols State.Tangled Distinct
  rw [e1, e2, p, k]

variable {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ}
theorem at_wreport (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Still a E.answer)
    {h : (c : M.Call G) → M.State → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (c.Reply M RG × M.State)}
    (hp : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 h) (hit stop : M.State → M.Call G → Prop) {w : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (i) (s : M.State) (φ g e) :
    Term.at E (V := fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y) ⟨(Weak.wreport h cl hit stop w (A.tree i) s).shadow A.start, φ⟩ g e =
      fm (tab E g) (sure E g) (Weak.wreport h cl hit stop w (A.tree i) s) φ A.start e :=
  at_shadow E hE (Weak.caps_wreport h h0 h1 (hA.2 i) (fun f s u => by simpa using plain_served hp u s) s) hA.1 φ g e

variable [Fintype K] [Nonempty K]
theorem wsolver_at (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (e : M.E) (sd cn) (z : M.Coins) (φ : Option (Set (M.Call G) × M.State) → ℝ≥0∞)
    (hφ : ∀ (X : Set (M.Call G)) (u s : M.State), u.key = s.key → u.pub = s.pub → u.seen = s.seen → φ (some (X, u)) = φ (some (X, s))) :
    let z' : M.Coins := (update z.1 (M.dest e) sd, update z.2 e cn); let c := M.enc (M.gen sd).1 cn
    let s := plant e ((M.gen sd).1, c.1, c.2) z
    Term.val E (fun _ => unif M.Y) ⟨((Weak.wreport (host pt (fun b c s => if b = M.dest e then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      cl hiddenCall (exposes e) w (A.tree s.pub) s).shadow A.start).via (beside' (oracle (M.gen sd).2 c.1)), φ⟩ =
    Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z').pub) (start z')).shadow A.start, φ⟩ := by
  intro z' c s
  have R := rel_start e c.2 sd cn z
  have kz : (start z').key e = c.2 := by simp [z', start, deal, c]
  have key : ∀ {u s : M.State}, Rel e c.2 sd c.1 u s → s.key e = c.2 → u.key = s.key := fun r hk => by rw [r.key, ← hk, update_eq_self]
  rw [wreport_via, host_via]
  refine (fun h : ∀ E : Env G RG, Still a E.answer → ∀ g x, _ = _ => le_antisymm (val_congr hE _ fun E s g x => (h E s g x).le)
    (val_congr hE _ fun E s g x => (h E s g x).ge)) fun E hE g x => ?_
  refine (at_wreport hA hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1 _ _ _ g x).trans
    (Eq.trans ?_ (at_wreport hA hE (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1 _ _ _ g x).symm)
  rw [R.pub]
  refine wreport_rel _ _ (fun u s => Rel e c.2 sd c.1 u s ∧ s.key e = c.2) (fun u s r y => ?_) (fun u s y r hy => ?_) rfl
    (fun X u s r => hφ X u s (key r.1 r.2) r.1.pub r.1.seen) (hA.2 _) _ _ _ _ ⟨R, kz⟩
  · have kk := key r.1 r.2
    refine ⟨?_, .rfl⟩
    cases y <;> simp [hiddenCall, State.Tangled, State.Holds, Distinct, r.1.pub, r.1.seen, kk]
  · obtain ⟨r, rk⟩ := r
    have kk := key r rk
    cases y with
    | hash p x =>
      have en : pt u p x = pt s p x := by rw [hpt u s r.pub kk r.seen]
      have al : u.Allows p x ↔ s.Allows p x := by simp only [State.Allows, r.pub]
      refine ⟨if s.Allows p x then .ask (.inr (pt s p x)) fun y => .ret (some y, u, s) else .ret (none, u, s), ?_, ?_, ?_⟩
      · split_ifs; exacts [fun _ => ⟨r, rk⟩, ⟨r, rk⟩]
      · simp only [host, al]; rw [en]; split_ifs <;> rfl
      · simp only [host]; split_ifs <;> rfl
    | «open» b c' =>
      simp only [host, r.pub]
      cases hp : pickOne fun e => M.dest e = b ∧ s.pub.2 e = c' with
      | some e' => exact ⟨.ret (.inl e', u, s), ⟨r, rk⟩, rfl, rfl⟩
      | none =>
        refine ⟨.ret (.inr (decaps b c' s), u, s), ⟨r, rk⟩, ?_, rfl⟩
        by_cases hb : b = M.dest e
        · have ne : c' ≠ c.1 := fun w => pick_none hp e ⟨hb.symm, r.ct.trans w.symm⟩
          simp only [Option.elim, hb, if_true, Prog.via, beside', oracle, if_neg ne, decaps, r.sd]; rfl
        · simp only [Option.elim, hb, if_false, decaps, r.sds b hb]; rfl
    | sender e' =>
      have ne : e' ≠ e := fun w => (hy.resolve_left (by simp [queried])).2 (.inl (w ▸ rfl))
      exact ⟨.ret (s.coins.2 e', { u with seen := insert e' u.seen }, { s with seen := insert e' s.seen }),
        ⟨{ r with seen := by rw [r.seen], out := fun w => w.elim (fun w => ne w.symm) r.out }, rk⟩, by simp only [host, r.cns e' ne]; rfl, rfl⟩
    | receiver b =>
      have ne : b ≠ M.dest e := fun w => (hy.resolve_left (by simp [queried])).2 (.inr (w ▸ rfl))
      exact ⟨.ret (s.coins.1 b, { u with seen := u.seen ∪ {e | M.dest e = b} }, { s with seen := s.seen ∪ {e | M.dest e = b} }),
        ⟨{ r with seen := by rw [r.seen], out := fun w => w.elim r.out fun w => ne (Eq.symm w) }, rk⟩, by simp only [host, r.sds b ne]; rfl, rfl⟩
    | other y => exact ⟨.ask (.inl y) fun v => .ret (v, u, s), fun _ => ⟨r, rk⟩, rfl, rfl⟩

omit [Fintype K] [Nonempty K] in
theorem wins_iff (e : M.E) (X : Set (M.Call G)) {u s : M.State} (k : u.key = s.key) (p : u.pub = s.pub) (se : u.seen = s.seen) :
    wins e (some (X, u)) ↔ wins e (some (X, s)) := by
  simp only [wins, State.Holds, k, p, se]
theorem waccepts_true (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (e : M.E) : ENNReal.ofReal (waccepts pt E A e cl w true) = ∑' z, unif M.Coins z *
      if ∃ e' ≠ e, (start z).key e' = (start z).key e then 1 else if Distinct (start z).pub then
        Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z).pub) (start z)).shadow A.start,
          ind (wins e)⟩ else 0 := by
  rw [waccepts, Env.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← sum_plant e]
  simp only [law_draw, PMF.bind_apply]
  refine tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ ?_)
  simp only [if_true]
  rw [psum_const]
  have conv {β : Type} (p : Prog G RG β) (P : β → Prop) : E.law (P <$> p) True = avg (E.law p) (Textbook.ind P) := by
    simp only [Env.law, lawWith_map, PMF.map_comp, avg_bind, PMF.bind_apply, Textbook.avg_map]
    refine tsum_congr fun s => congrArg _ ?_
    rw [PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases w : P r.1 <;> simp [Textbook.ind, w]
  change (E.law (Prog.via (oracle (M.gen sd).2 (M.enc (M.gen sd).1 cn).1) (wins e <$> aside (fun _ => unif M.Y)
    ((wsolver pt A e cl w).shadow ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, (M.enc (M.gen sd).1 cn).2))))) True = _
  rw [via_map, aside_via, conv]
  refine (val_draw E _ _ _ _).trans (tsum_congr fun z => congrArg _ ?_)
  have Rl := rel_start e (M.enc (M.gen sd).1 cn).2 sd cn z
  have ke : (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e = (M.enc (M.gen sd).1 cn).2 := by simp [start, deal]
  have kk : (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, (M.enc (M.gen sd).1 cn).2) z).key =
      (start (update z.1 (M.dest e) sd, update z.2 e cn)).key := by rw [Rl.key, ← ke, update_eq_self]
  have dpub : Distinct (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, (M.enc (M.gen sd).1 cn).2) z).pub ↔
      Distinct (start (update z.1 (M.dest e) sd, update z.2 e cn)).pub := by rw [Rl.pub]
  have clk : (∃ e' ≠ e, (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, (M.enc (M.gen sd).1 cn).2) z).key e' =
      (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, (M.enc (M.gen sd).1 cn).2) z).key e) ↔
      ∃ e' ≠ e, (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e' = (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e := by
    rw [kk]
  have lawret {β : Type} (x : β) (φ : β → ℝ≥0∞) : avg (E.law (.ret x)) φ = φ x := by
    simp only [Env.law, lawWith, PMF.pure_map, PMF.bind_const, avg_pure]
  simp only [wsolver]
  by_cases w₁ : ∃ e' ≠ e, (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e' = (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e
  · rw [if_pos w₁]
    simp only [if_pos (clk.2 w₁)]
    change avg (E.law (.ret _)) _ = _
    rw [lawret]
    exact if_pos (.inl (clk.2 w₁))
  rw [if_neg w₁]
  simp only [if_neg (mt clk.1 w₁)]
  by_cases w₂ : Distinct (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, (M.enc (M.gen sd).1 cn).2) z).pub
  · rw [if_pos (dpub.1 w₂)]
    simp only [w₂, not_true_eq_false, if_false]
    exact wsolver_at hA hE hpt h0 h1 e sd cn z _ fun X u s k p se => by rw [propext (wins_iff e X k p se)]
  · rw [if_neg (mt dpub.2 w₂)]
    simp only [w₂, not_false_eq_true, if_true]
    change avg (E.law (.ret _)) _ = _
    rw [lawret]
    exact if_neg fun h => h
end Adaptive.Tables
