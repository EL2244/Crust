import Adaptive.Tables.Proof.WeakBlind
import Adaptive.Tables.Proof.NamedPick
import Adaptive.Tables.Statement.Named
/-! # The reduction that reads one query plays the game with its key in e's place -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ}
  {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {w : ℝ} {b : Bool}

/-- The run that reads a uniform query among N. -/
def picks {G' : Type} {R' : G' → Type} (h : (c : M.Call G) → M.State → Prog G' R' (c.Reply M RG × M.State)) (A : M.Player RG α)
    (e : M.E) (b : Bool) (N : ℕ) (w : ℝ) (s : M.State) : Tree A.S G' R' (Option (Set (M.Call G) × M.State)) :=
  .draw (unif (Fin (N - 1 + 1))) fun i => pick h b strings hiddenCall (stopV e) w (A.tree s.pub) s i
theorem at_picks (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Still a E.answer)
    {h : (c : M.Call G) → M.State → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (c.Reply M RG × M.State)}
    (hp : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 h) (h0 : 0 ≤ w) (h1 : w ≤ 1) (e N) (s : M.State) (φ g x) :
    Term.at E (V := fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y) ⟨(picks h A e b N w s).shadow A.start, φ⟩ g x =
      ∑' i : Fin (N - 1 + 1), unif _ i * fm (tab E g) (sure E g) (pick h b strings hiddenCall (stopV e) w (A.tree s.pub) s i) φ A.start x :=
  at_shadow E hE (T := picks h A e b N w s) (o := fun _ => false) (q := q) (d := d) (n := 0)
    (fun _ _ => caps_pick h h0 h1 (hA.2 _) (fun f s u => by simpa using plain_served hp u s) s _) hA.1 φ g x
theorem names_pub (e : M.E) (j) {u s : M.State} (p : u.pub = s.pub) (c : M.Call G) : State.Names e j u c ↔ State.Names e j s c := by
  cases c <;> simp only [State.Names, p]

variable [Fintype K] [Nonempty K]
/-- One step of the host with the challenger's oracle and of the host with all secret keys. -/
theorem rel_step (hpt : Regular pt) {e : M.E} {k : K} {sd : M.Sd} {ct : M.CT} {u s : M.State} (r : Rel e k sd ct u s) (rk : s.key e = k)
    (y : M.Call G) (hy : ¬ exposes e s y) :
    ∃ p : Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (y.Reply M RG × M.State × M.State),
      Leaves (fun y => Rel e k sd ct y.2.1 y.2.2 ∧ y.2.2.key e = k) p ∧
      host pt (fun b c s => (if b = M.dest e then .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K))
        else .ret (decaps b c s) : Prog ((G ⊕ M.CT) ⊕ _) (Two (Two RG fun _ => Option K) fun _ => M.Y) K).via
          (beside' (oracle (M.gen sd).2 ct))) (fun y => (call (Sum.inl (Sum.inl y))).via (beside' (oracle (M.gen sd).2 ct))) y u =
        (fun y => (y.1, y.2.1)) <$> p ∧ plain pt RG y s = (fun y => (y.1, y.2.2)) <$> p := by
  have kk : u.key = s.key := by rw [r.key, ← rk, update_eq_self]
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
      · have ne : c' ≠ ct := fun w => pick_none hp e ⟨hb.symm, r.ct.trans w.symm⟩
        simp only [Option.elim, hb, if_true, Prog.via, beside', oracle, if_neg ne, decaps, r.sd]; rfl
      · simp only [Option.elim, hb, if_false, decaps, r.sds b hb]; rfl
  | sender e' =>
    have ne : e' ≠ e := fun w => hy (.inl (w ▸ rfl))
    exact ⟨.ret (s.coins.2 e', { u with seen := insert e' u.seen }, { s with seen := insert e' s.seen }),
      ⟨{ r with seen := by rw [r.seen], out := fun w => w.elim (fun w => ne w.symm) r.out }, rk⟩, by simp only [host, r.cns e' ne]; rfl, rfl⟩
  | receiver b =>
    have ne : b ≠ M.dest e := fun w => hy (.inr (w ▸ rfl))
    exact ⟨.ret (s.coins.1 b, { u with seen := u.seen ∪ {e | M.dest e = b} }, { s with seen := s.seen ∪ {e | M.dest e = b} }),
      ⟨{ r with seen := by rw [r.seen], out := fun w => w.elim r.out fun w => ne (Eq.symm w) }, rk⟩, by simp only [host, r.sds b ne]; rfl, rfl⟩
  | other y => exact ⟨.ask (.inl y) fun v => .ret (v, u, s), fun _ => ⟨r, rk⟩, rfl, rfl⟩

theorem namer_at (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a) (hpt : Regular pt) (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (e : M.E) (k : K) (sd cn) (z : M.Coins) (N j : ℕ) :
    let z' : M.Coins := (update z.1 (M.dest e) sd, update z.2 e cn); let c := M.enc (M.gen sd).1 cn
    Term.val E (fun _ => unif M.Y) ⟨((picks (host pt (fun b c s => if b = M.dest e then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      A e b N w (plant e ((M.gen sd).1, c.1, k) z)).shadow A.start).via (beside' (oracle (M.gen sd).2 c.1)), met (State.Names e j)⟩ =
    Term.val E (fun _ => unif M.Y) ⟨(picks (plain pt RG) A e b N w (withKey (start z') e k)).shadow A.start, met (State.Names e j)⟩ := by
  intro z' c
  have R := rel_withKey e k sd cn z
  have via (h : (c : M.Call G) → M.State → Prog ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two (Two RG fun _ => Option K) fun _ => M.Y) _) (s) :
      ((picks h A e b N w s).shadow A.start).via (beside' (oracle (M.gen sd).2 c.1)) =
        (picks (fun x s => (h x s).via (beside' (oracle (M.gen sd).2 c.1))) A e b N w s).shadow A.start :=
    congrArg (Prog.draw _) (funext fun i => pick_via h _ _ s i _)
  rw [via, host_via]
  refine (fun h : ∀ E : Env G RG, Still a E.answer → ∀ g x, _ = _ => le_antisymm (val_congr hE _ fun E s g x => (h E s g x).le)
    (val_congr hE _ fun E s g x => (h E s g x).ge)) fun E hE g x => ?_
  rw [at_picks hA hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) h0 h1,
    at_picks hA hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) h0 h1, R.pub]
  refine tsum_congr fun i => congrArg _ (pick_rel _ _ _ (fun u s => Rel e k sd c.1 u s ∧ s.key e = k) (fun u s r y => ?_)
    (fun u s y r hy => rel_step hpt r.1 r.2 y fun w => ?_) met_none met_none (fun X u s r => ?_) (hA.2 _) _ _ _ _ _ ⟨R, by simp [withKey]⟩)
  · have kk : u.key = s.key := by rw [r.1.key, ← r.2, update_eq_self]
    have : hiddenCall u y ↔ hiddenCall s y := by
      cases y <;> simp [hiddenCall, State.Tangled, State.Holds, Distinct, r.1.pub, r.1.seen, kk]
    exact ⟨this, or_congr this .rfl⟩
  · rcases hy with hy | hy
    · rcases w with rfl | rfl <;> simp [queried] at hy
    · exact hy (.inr w)
  · simp only [met, Textbook.ind, Option.mem_def, Option.some.injEq, exists_eq_left', names_pub e j r.1.pub]

/-- The chance that the reduction accepts, with the true key or with a uniform one. -/
def naccepts (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (E : Env G RG) (A : M.Player RG α) (e : M.E)
    (b : Bool) (N : ℕ) (w : ℝ) (real : Bool) : ℝ := plays E (fun i => .draw (unif (Fin (M.ν - 1 + 1))) fun j =>
  Weak.Shows (State.Names e j) <$> aside (fun _ => unif M.Y) ((namer pt A e b N w).shadow i)) real
theorem nadvantage_eq (e : M.E) (N) : nadvantage pt E A e b N w = naccepts pt E A e b N w true - naccepts pt E A e b N w false := cca_eq _
/-- The places of the read query where e may stand. -/
def spots (e : M.E) (r : Option (Set (M.Call G) × M.State)) : ℝ≥0∞ := ∑ j : Fin M.ν, met (State.Names e j) r
theorem naccepts_eq (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a) (hpt : Regular pt) (h0 : 0 ≤ w)
    (h1 : w ≤ 1) (e : M.E) (N : ℕ) (real : Bool) :
    M.ν * ENNReal.ofReal (naccepts pt E A e b N w real) = ∑' z, unif M.Coins z * ∑' u, unif K u *
      let s := withKey (start z) e (if real then (start z).key e else u)
      if s.Tangled then 0 else Term.val E (fun _ => unif M.Y) ⟨(picks (plain pt RG) A e b N w s).shadow A.start, spots e⟩ := by
  rw [naccepts, plays, Env.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← sum_plant e]
  simp only [law_draw, PMF.bind_apply]
  rw [← wsum_mul]; refine tsum_congr fun sd => congrArg _ ?_
  rw [← wsum_mul]; refine tsum_congr fun cn => congrArg _ ?_
  rw [← wsum_mul, wswap]
  refine tsum_congr fun u => congrArg _ ?_
  have conv {β : Type} (p : Prog G RG β) (P : β → Prop) : E.law (P <$> p) True = avg (E.law p) (Textbook.ind P) := by
    simp only [Env.law, lawWith_map, PMF.map_comp, avg_bind, PMF.bind_apply, Textbook.avg_map]
    refine tsum_congr fun s => congrArg _ ?_
    rw [PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases w : P r.1 <;> simp [Textbook.ind, w]
  have ke : ∀ z : M.Coins, (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e = (M.enc (M.gen sd).1 cn).2 := by simp [start, deal]
  simp only [ke]
  generalize (if real = true then (M.enc (M.gen sd).1 cn).2 else u) = k
  have one (j : ℕ) : E.law (Prog.via (oracle (M.gen sd).2 (M.enc (M.gen sd).1 cn).1) (Weak.Shows (State.Names e j) <$>
      aside (fun _ => unif M.Y) ((namer pt A e b N w).shadow ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k)))) True =
      ∑' z, unif M.Coins z * let s := withKey (start (update z.1 (M.dest e) sd, update z.2 e cn)) e k
        if s.Tangled then 0 else
          Term.val E (fun _ => unif M.Y) ⟨(picks (plain pt RG) A e b N w s).shadow A.start, met (State.Names e j)⟩ := by
    rw [via_map, aside_via, conv]
    refine (val_draw E _ _ _ _).trans (tsum_congr fun z => congrArg _ ?_)
    have Rl := rel_withKey e k sd cn z
    have tg : (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z).Tangled ↔
        (withKey (start (update z.1 (M.dest e) sd, update z.2 e cn)) e k).Tangled := by
      simp only [State.Tangled, Rl.pub, Rl.key, withKey, update_idem]
    simp only [Box.namer, tg]
    split_ifs
    · change avg (E.law (.ret _)) _ = _
      simp only [Env.law, lawWith, PMF.pure_map, PMF.bind_const, avg_pure]; exact met_none
    · exact namer_at hA hE hpt h0 h1 e k sd cn z N j
  change (M.ν : ℝ≥0∞) * E.law (.draw (unif (Fin (M.ν - 1 + 1))) fun j => Prog.via _ _) True = _
  simp only [law_draw, PMF.bind_apply, one]
  rw [draw_sum M.ν fun j => ∑' z, unif M.Coins z * let s := withKey (start (update z.1 (M.dest e) sd, update z.2 e cn)) e k
        if s.Tangled then 0 else
          Term.val E (fun _ => unif M.Y) ⟨(picks (plain pt RG) A e b N w s).shadow A.start, met (State.Names e j)⟩,
    Finset.sum_range, ← wsum_fin]
  refine tsum_congr fun z => congrArg _ ?_
  dsimp only; split_ifs
  · simp
  · exact (val_sum _ _ _).symm
end Adaptive.Tables
