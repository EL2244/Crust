import Adaptive.Tables.Statement
import Adaptive.Tables.Proof.Watch
/-! # The reduction plays the table game, punctured on its challenge key -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (ind pr)
open scoped ENNReal
variable {K G G' G'' Z α : Type} {RG : G → Type} {R' : G' → Type} {R'' : G'' → Type} {M : Box K}

theorem pick_some {E : Type} {P : E → Prop} {e} (h : pickOne P = some e) : P e := by
  unfold pickOne at h; split_ifs at h with u; cases h; exact u.choose_spec
theorem pick_none {E : Type} {P : E → Prop} (h : pickOne P = none) (e) : ¬ P e := fun a => by
  unfold pickOne at h; rw [dif_pos ⟨e, a⟩] at h; cases h
theorem pick_congr {E : Type} {P P' : E → Prop} (h : ∀ e, P e ↔ P' e) : pickOne P = pickOne P' := congrArg pickOne (funext fun e => propext (h e))
theorem all_leaves {Q β γ : Type} {R : Q → Type} {P : γ → Prop} (f : β → γ) (h : ∀ b, P (f b)) (p : Prog Q R β) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact ih
  | ask x k ih => exact ih
variable (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (dc : M.B → M.CT → M.State → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) K)
  (up : (y : G) → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) (RG y))
theorem host_keeps (c : M.Call G) (s : M.State) : Leaves (fun r => r.2.pub = s.pub ∧ r.2.key = s.key ∧ r.2.coins = s.coins ∧ s.seen ⊆ r.2.seen)
    (host pt dc up c s) := by
  cases c with
  | hash p x => simp only [host]; split_ifs; exacts [fun _ => ⟨rfl, rfl, rfl, le_rfl⟩, ⟨rfl, rfl, rfl, le_rfl⟩]
  | «open» b c =>
    simp only [host]
    cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
    | none => exact all_leaves _ (fun _ => ⟨rfl, rfl, rfl, le_rfl⟩) _
    | some e => exact ⟨rfl, rfl, rfl, le_rfl⟩
  | sender e => exact ⟨rfl, rfl, rfl, Set.subset_insert _ _⟩
  | receiver b => exact ⟨rfl, rfl, rfl, Set.subset_union_left⟩
  | other y => exact all_leaves _ (fun _ => ⟨rfl, rfl, rfl, le_rfl⟩) _
theorem host_pointwise {a : G → Bool} {a' : G' → Bool} (hu : ∀ y, a y → Law.Plain (Sum.elim a' fun _ => true) (up y) 1) :
    Law.Pointwise (queried a) (Sum.elim a' fun _ => true) 1 (host pt dc up) := fun c s hc => by
  cases c with
  | hash p x =>
    simp only [host]; split_ifs
    · exact ⟨.ask (.inr (pt s p x)) fun y => .ret (some y), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ret none, trivial, rfl⟩
  | other y => exact ⟨up y, hu y hc, rfl⟩
  | _ => cases hc
theorem host_via (g : (y : G') → Prog G'' R'' (R' y)) : (fun c s => (host pt dc up c s).via (beside' g)) =
    host pt (fun b c s => (dc b c s).via (beside' g)) fun y => (up y).via (beside' g) := by
  funext c s
  cases c with
  | hash p x => simp only [host]; split_ifs <;> rfl
  | «open» b c =>
    simp only [host]
    cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
    | none => exact via_map _ _ _
    | some e => rfl
  | other y => exact via_map _ _ _
  | _ => rfl

/-- The table game's host, its first state, and a watched run. -/
abbrev table (M : Box K) (RG : G → Type) : (c : M.Call G) → M.State → 
    Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (c.Reply M RG × M.State) :=
  host State.entry (fun b c s => .ret (decaps b c s)) fun y => call (Sum.inl y)
def start (z : M.Coins) : M.State := M.deal (fun b => (M.gen (z.1 b)).1) z
def run (A : M.Player RG α) (z : M.Coins) (m r : M.State → M.Call G → Prop) :=
  watch (table M RG) (fun (a : α) _ => .ret a) m r (A.tree (start z).pub) (start z)
def worth (E : Env G RG) (A : M.Player RG α) (z : M.Coins) (m r : M.State → M.Call G → Prop) (φ : Verdict α → ℝ≥0∞) : ℝ≥0∞ :=
  Term.val E (fun _ => unif M.Y) ⟨(run A z m r).shadow A.start, φ⟩
/-- Finds, on coins with distinct ciphertexts. -/
def found (E : Env G RG) (A : M.Player RG α) (z : M.Coins) (m r : M.State → M.Call G → Prop) : ℝ≥0∞ :=
  if Distinct (start z).pub then worth E A z m r anyFound else 0
/-- The call holds k where it would hold the secret of e. -/
def HoldsAs (k : K) (e : M.E) (s : M.State) (c : M.Call G) : Prop := State.Holds { s with key := update s.key e k } e c
theorem table_pointwise (a : G → Bool) : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 (table M RG) :=
  host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩
theorem val_congr {E : Env G RG} {a} (hE : Tabled E a) {V : Z → Type} (ν : (z : Z) → PMF (V z)) {t t' : Term RG V}
    (h : ∀ E' : Env G RG, Still a E'.answer → ∀ g e, t.at E' g e ≤ t'.at E' g e) : t.val E ν ≤ t'.val E ν := by
  simpa using mix₂ ν hE (fun _ : Unit => t) (fun _ => t') 1 0 fun E' hs g e => by simpa using h E' hs g e
variable {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ}
theorem at_watch (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Still a E.answer) {h}
    (hp : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 h) (m r i) (s : M.State) (φ g e) :
    Term.at E (V := fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y) ⟨(watch h (fun (a : α) _ => .ret a) m r (A.tree i) s).shadow A.start, φ⟩ g e =
      fm (tab E g) (sure E g) (watch h (fun a _ => .ret a) m r (A.tree i) s) φ A.start e :=
  at_shadow E hE (caps_watch _ _ m r (hA.2 i) (fun f s u => by simpa using plain_served hp u s) s) hA.1 φ g e

variable [Fintype K] [Nonempty K]
/-- The challenger's oracle. -/
def oracle (dk : M.DK) (ct : M.CT) : (y : G ⊕ M.CT) → Prog G RG (Two RG (fun _ => Option K) y)
  | .inl y => call y
  | .inr y => if y = ct then pure none else some <$> (M.kem G RG).decaps dk y
structure Rel (e : M.E) (k : K) (sd : M.Sd) (ct : M.CT) (u s : M.State) : Prop where
  (pub : u.pub = s.pub) (seen : u.seen = s.seen) (out : e ∉ s.seen) (key : u.key = update s.key e k)
  (sds : ∀ b ≠ M.dest e, u.coins.1 b = s.coins.1 b) (cns : ∀ e' ≠ e, u.coins.2 e' = s.coins.2 e')
  (sd : s.coins.1 (M.dest e) = sd) (ct : s.pub.2 e = ct)
omit [Fintype K] [Nonempty K] in
theorem rel_start (e : M.E) (k sd cn) (z : M.Coins) : Rel e k sd (M.enc (M.gen sd).1 cn).1
    (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z) (start (update z.1 (M.dest e) sd, update z.2 e cn)) := by
  have ek : update (fun b => (M.gen (z.1 b)).1) (M.dest e) (M.gen sd).1 = fun b => (M.gen (update z.1 (M.dest e) sd b)).1 :=
    funext fun b => by by_cases u : b = M.dest e <;> simp [u]
  refine ⟨Prod.ext ek (funext fun e' => ?_), rfl, id, funext fun e' => ?_, fun b u => by simp [plant, start, deal, u],
    fun b u => by simp [plant, start, deal, u], by simp [start, deal], by simp [start, deal]⟩
  all_goals by_cases u : e' = e <;> simp [plant, start, deal, u, ek]
theorem solver_at (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a) (e : M.E) (k sd cn) (z : M.Coins) :
    let z' : M.Coins := (update z.1 (M.dest e) sd, update z.2 e cn); let c := M.enc (M.gen sd).1 cn
    let s := plant e ((M.gen sd).1, c.1, k) z
    Term.val E (fun _ => unif M.Y) ⟨((watch (host State.entry (fun b c s => if b = M.dest e then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      (fun a _ => .ret a) (·.Holds e) (·.Ends e) (A.tree s.pub) s).shadow A.start).via (beside' (oracle (M.gen sd).2 c.1)), anyFound⟩ =
    worth E A z' (HoldsAs k e) (·.Ends e) anyFound := by
  intro z' c s
  have R := rel_start e k sd cn z
  rw [watch_via, host_via]
  refine (fun h : ∀ E : Env G RG, Still a E.answer → ∀ g x, _ = _ => le_antisymm (val_congr hE _ fun E s g x => (h E s g x).le)
    (val_congr hE _ fun E s g x => (h E s g x).ge)) fun E hE g x => ?_
  refine (at_watch hA hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ _ _ _ g x).trans
    (Eq.trans ?_ (at_watch hA hE (table_pointwise a) _ _ _ _ _ g x).symm)
  rw [R.pub]
  refine watch_rel _ _ (Rel e k sd c.1) (fun u s r y => ?_) (fun _ _ _ _ => by rfl) (fun u s y r hy => ?_) (hA.2 _) _ _ _ _ _ R
  · have o (e') (ne : e' ≠ e) : u.Holds e' y ↔ s.Holds e' y := by cases y <;> simp [State.Holds, r.pub, r.seen, r.key, ne]
    exact ⟨by cases y <;> simp [State.Holds, HoldsAs, r.pub, r.seen, r.key],
      or_congr (exists_congr fun e' => and_congr_right (o e')) .rfl⟩
  cases y with
  | hash p x =>
    have en : u.entry p x = s.entry p x := Prod.ext (funext fun j => by
      cases hj : p j <;> simp only [State.entry, State.symbol, hj]
      rw [pick_congr fun e' => ?_]
      by_cases ne : e' = e <;> simp [ne, r.pub, r.seen, r.key, r.out]) rfl
    have al : u.Allows p x ↔ s.Allows p x := by simp only [State.Allows, r.pub]
    refine ⟨if s.Allows p x then .ask (.inr (s.entry p x)) fun y => .ret (some y, u, s) else .ret (none, u, s), ?_, ?_, ?_⟩
    · split_ifs; exacts [fun _ => r, r]
    · simp only [host, al]; rw [en]; split_ifs <;> rfl
    · simp only [host]; split_ifs <;> rfl
  | «open» b c' =>
    simp only [host, r.pub]
    cases hp : pickOne fun e => M.dest e = b ∧ s.pub.2 e = c' with
    | some e' => exact ⟨.ret (.inl e', u, s), r, rfl, rfl⟩
    | none =>
      refine ⟨.ret (.inr (decaps b c' s), u, s), r, ?_, rfl⟩
      by_cases hb : b = M.dest e
      · have ne : c' ≠ c.1 := fun w => pick_none hp e ⟨hb.symm, r.ct.trans w.symm⟩
        simp only [Option.elim, hb, if_true, Prog.via, beside', oracle, if_neg ne, decaps, r.sd]; rfl
      · simp only [Option.elim, hb, if_false, decaps, r.sds b hb]; rfl
  | sender e' =>
    have ne : e' ≠ e := fun w => (hy.resolve_left (by simp [queried])).2 (.inr (.inl (w ▸ rfl)))
    exact ⟨.ret (s.coins.2 e', { u with seen := insert e' u.seen }, { s with seen := insert e' s.seen }),
      { r with seen := by rw [r.seen], out := fun w => w.elim (fun w => ne w.symm) r.out }, by simp only [host, r.cns e' ne]; rfl, rfl⟩
  | receiver b =>
    have ne : b ≠ M.dest e := fun w => (hy.resolve_left (by simp [queried])).2 (.inr (.inr (w ▸ rfl)))
    exact ⟨.ret (s.coins.1 b, { u with seen := u.seen ∪ {e | M.dest e = b} }, { s with seen := s.seen ∪ {e | M.dest e = b} }),
      { r with seen := by rw [r.seen], out := fun w => w.elim r.out fun w => ne (Eq.symm w) }, by simp only [host, r.sds b ne]; rfl, rfl⟩
  | other y => exact ⟨.ask (.inl y) fun v => .ret (v, u, s), fun _ => r, rfl, rfl⟩

theorem sum_update {I Y : Type} [Fintype I] [Fintype Y] [Nonempty Y] (i : I) (φ : (I → Y) → ℝ≥0∞) :
    ∑' v, unif Y v * ∑' g, unif (I → Y) g * φ (update g i v) = ∑' g, unif (I → Y) g * φ g := by
  have := congrArg (avg · φ) (unif_update_pi (V := fun _ : I => Y) (i := fun a b => propDecidable (a = b)) i PMF.pure)
  simpa only [avg_bind, avg_pure] using this
theorem sum_prod {B C : Type} [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] (φ : B × C → ℝ≥0∞) :
    ∑' z, unif (B × C) z * φ z = ∑' b, unif B b * ∑' c, unif C c * φ (b, c) := by
  have := congrArg (avg · φ) (Reprogram.unif_prod (A := B) (B := C) PMF.pure)
  simpa only [avg_bind, avg_pure] using this
omit [Fintype K] [Nonempty K] in
theorem sum_plant (e : M.E) (φ : M.Coins → ℝ≥0∞) : ∑' sd, unif M.Sd sd * ∑' cn, unif M.Cn cn * ∑' z, unif M.Coins z *
    φ (update z.1 (M.dest e) sd, update z.2 e cn) = ∑' z, unif M.Coins z * φ z := by
  simp only [sum_prod (B := M.B → M.Sd)]
  rw [← sum_update (M.dest e)]
  refine tsum_congr fun sd => congrArg _ ?_
  rw [wswap]
  exact tsum_congr fun f => congrArg _ (sum_update e fun g => φ (update f (M.dest e) sd, g))
def plays (E : Env G RG) (D : M.EK × M.CT × K → Prog (G ⊕ M.CT) (Two RG fun _ => Option K) Prop) (real : Bool) : ℝ :=
  E.Pr (.draw (unif M.Sd) fun sd => .draw (unif M.Cn) fun cn => .draw (unif K) fun u => let c := M.enc (M.gen sd).1 cn
    (D ((M.gen sd).1, c.1, if real then c.2 else u)).via (oracle (M.gen sd).2 c.1))
theorem cca_eq (D) : (M.kem G RG).cca E D = plays E D true - plays E D false := by
  refine congrArg₂ (· - ·) (congrArg E.Pr ?_) (congrArg E.Pr ?_) <;>
  exact congrArg (Prog.draw _) (funext fun sd => congrArg (Prog.draw _) (funext fun cn => congrArg (Prog.draw _) (funext fun u =>
    congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl))))
/-- The chance that the reduction accepts, on the true key or on a uniform one. -/
def accepts (E : Env G RG) (A : M.Player RG α) (e : M.E) (real : Bool) : ℝ :=
  plays E (fun i => (∃ b, · = Verdict.found b) <$> aside (fun _ => unif M.Y) ((solver A e).shadow i)) real
theorem advantage_eq (e : M.E) : advantage E A e = accepts E A e true - accepts E A e false := cca_eq _
theorem accepts_eq (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a) (e : M.E) (real : Bool) :
    ENNReal.ofReal (accepts E A e real) = ∑' z, unif M.Coins z * ∑' u, unif K u *
      let k := if real then (start z).key e else u
      if ∃ e' ≠ e, (start z).key e' = k then 1 else found E A z (HoldsAs k e) (·.Ends e) := by
  rw [accepts, plays, Env.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← sum_plant e]
  simp only [law_draw, PMF.bind_apply]
  refine tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ ?_)
  rw [wswap]
  refine tsum_congr fun u => congrArg _ ?_
  have conv {β : Type} (p : Prog G RG β) (P : β → Prop) : E.law (P <$> p) True = avg (E.law p) (ind P) := by
    simp only [Env.law, lawWith_map, PMF.map_comp, avg_bind, PMF.bind_apply, Textbook.avg_map]
    refine tsum_congr fun s => congrArg _ ?_
    rw [PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases w : P r.1 <;> simp [ind, w]
  rw [via_map, aside_via, conv]
  refine (val_draw E _ _ _ anyFound).trans (tsum_congr fun z => congrArg _ ?_)
  have R (k) := rel_start e k sd cn z
  have ke : (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e = (M.enc (M.gen sd).1 cn).2 := by simp [start, deal]
  rw [ke]
  generalize (if real = true then (M.enc (M.gen sd).1 cn).2 else u) = k
  have cl : (∃ e' ≠ e, (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z).key e' = (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z).key e) ↔
      ∃ e' ≠ e, (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e' = k :=
    exists_congr fun e' => and_congr_right fun ne => by rw [(R k).key]; simp [ne]
  by_cases w : ∃ e' ≠ e, (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e' = k
  · simp only [if_pos w, if_pos (cl.2 w)]
    change avg (E.law (.ret _)) _ = 1
    simp [Env.law, lawWith, PMF.pure_map, avg_pure, anyFound, ind]
  · simp only [if_neg w, if_neg (mt cl.1 w), found, ← (R k).pub]
    split_ifs
    · exact solver_at hA hE e k sd cn z
    · change avg (E.law (.ret _)) _ = 0
      simp [Env.law, lawWith, PMF.pure_map, avg_pure, anyFound, ind]
end Adaptive.Tables
