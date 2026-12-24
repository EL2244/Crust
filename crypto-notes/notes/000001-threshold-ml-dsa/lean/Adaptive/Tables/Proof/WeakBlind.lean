import Adaptive.Tables.Proof.WeakCounts
import Quantum.Weak.Proof.LuckTwo
/-! # A reduction with a uniform key: Lemma 2 against the run that reads e's secret as a string -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (pr pr_nonneg)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} {cl : Bool}

/-- The state with the key k in e's place. -/
def withKey (s : M.State) (e : M.E) (k : K) : M.State := { s with key := update s.key e k }
/-- Two secrets other than e's are equal, or two encapsulations have one ciphertext. -/
def tangledBut (e : M.E) (s : M.State) : Prop :=
  (∃ e₁ e₂, e₁ ≠ e ∧ e₂ ≠ e ∧ e₂ ≠ e₁ ∧ s.key e₂ = s.key e₁) ∨ ¬ Distinct s.pub
/-- Another secret equals e's. -/
def ClashE (e : M.E) (s : M.State) : Prop := ∃ e' ≠ e, s.key e' = s.key e
/-- The table game, with e's secret unread. -/
def entryBut (e : M.E) (s : M.State) : (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X :=
  ({ s with seen := s.seen \ {e} } : M.State).entry
/-- The symbol game, with e's secret unread. -/
def symbolsBut (e : M.E) (s : M.State) : (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X :=
  if tangledBut e s then entryBut e s else ({ s with seen := {e}ᶜ } : M.State).entry
/-- The calls that hold the string k where e's secret may stand. -/
def holdsK (e : M.E) (k : K) (s : M.State) (c : M.Call G) : Prop := ¬ tangledBut e s ∧ HoldsAs k e s c
/-- The calls that hold another hidden secret. -/
def holdsOther (e : M.E) (s : M.State) (c : M.Call G) : Prop := ¬ tangledBut e s ∧ ∃ e' ≠ e, s.Holds e' c
/-- The invariant of the runs: e's secret is k, no other secret equals it, and e is hidden. -/
def Inv (e : M.E) (k : K) (s : M.State) : Prop := s.key e = k ∧ ¬ ClashE e s ∧ e ∉ s.seen

theorem withKey_key (s : M.State) (e : M.E) (k : K) (e') (ne : e' ≠ e) : (withKey s e k).key e' = s.key e' := by
  simp [withKey, ne]
theorem tangledBut_withKey (s : M.State) (e : M.E) (k : K) : tangledBut e (withKey s e k) ↔ tangledBut e s := by
  unfold tangledBut
  refine or_congr ⟨fun ⟨a, b, ha, hb, hab, w⟩ => ⟨a, b, ha, hb, hab, ?_⟩, fun ⟨a, b, ha, hb, hab, w⟩ => ⟨a, b, ha, hb, hab, ?_⟩⟩ .rfl
  · rwa [withKey_key _ _ _ _ ha, withKey_key _ _ _ _ hb] at w
  · rwa [withKey_key _ _ _ _ ha, withKey_key _ _ _ _ hb]
theorem symbol_but (s : M.State) (e : M.E) (k : K) (S : Set M.E) (he : e ∉ S) (x j p) :
    ({ withKey s e k with seen := S } : M.State).symbol x j p = ({ s with seen := S } : M.State).symbol x j p := by
  cases p with
  | str k' =>
    simp only [State.symbol]
    rw [pick_congr fun e' => ?_]
    by_cases ne : e' = e
    · subst ne; simp [he]
    · simp [withKey, ne]
  | _ => rfl
theorem entryBut_withKey (s : M.State) (e : M.E) (k : K) : entryBut e (withKey s e k) = entryBut e s := by
  funext p x; simp only [entryBut, State.entry]
  exact Prod.ext (funext fun j => symbol_but s e k (s.seen \ {e}) (by simp) x j _) rfl
theorem symbolsBut_withKey (s : M.State) (e : M.E) (k : K) : symbolsBut e (withKey s e k) = symbolsBut e s := by
  unfold symbolsBut
  rw [propext (tangledBut_withKey s e k), entryBut_withKey]
  split_ifs
  · rfl
  · funext p x; simp only [State.entry]
    exact Prod.ext (funext fun j => symbol_but s e k ({e}ᶜ) (by simp) x j _) rfl
/-- The host of a game whose points ignore e's secret moves with the key in e's place. -/
theorem host_withKey {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (e : M.E) (k : K)
    (hpt : ∀ s, pt (withKey s e k) = pt s) (c : M.Call G) (s : M.State) :
    plain pt RG c (withKey s e k) = Prod.map id (withKey · e k) <$> plain pt RG c s := by
  cases c with
  | hash p x =>
    by_cases al : s.Allows p x
    · simp only [host]
      rw [if_pos (show (withKey s e k).Allows p x from al), if_pos al, hpt]
      simp only [Law.map_eq]; rfl
    · simp only [host]
      rw [if_neg (show ¬ (withKey s e k).Allows p x from al), if_neg al]
      rfl
  | «open» b c =>
    simp only [host]
    change (pickOne fun e' => M.dest e' = b ∧ s.pub.2 e' = c).elim _ _ = _
    cases pickOne fun e' => M.dest e' = b ∧ s.pub.2 e' = c with
    | none => rfl
    | some e' => rfl
  | sender e' => rfl
  | receiver b => rfl
  | other y => simp only [host, Law.map_eq, Law.bind_assoc]; rfl

theorem tangled_iff {e : M.E} {k : K} {s : M.State} (hs : Inv e k s) : s.Tangled ↔ tangledBut e s := by
  unfold State.Tangled tangledBut
  refine or_congr ⟨fun ⟨a, b, hab, w⟩ => ?_, fun ⟨a, b, ha, hb, hab, w⟩ => ⟨a, b, hab, w⟩⟩ .rfl
  by_cases ha : a = e
  · subst ha; exact (hs.2.1 ⟨b, hab, w⟩).elim
  by_cases hb : b = e
  · subst hb; exact (hs.2.1 ⟨a, fun h => hab h.symm, w.symm⟩).elim
  exact ⟨a, b, ha, hb, hab, w⟩
theorem holds_iff {e : M.E} {k : K} {s : M.State} (hs : Inv e k s) (c : M.Call G) : s.Holds e c ↔ HoldsAs k e s c := by
  simp only [HoldsAs, ← hs.1, update_eq_self]
theorem hidden_iff {e : M.E} {k : K} {s : M.State} (hs : Inv e k s) (c : M.Call G) :
    hiddenCall s c ↔ holdsK e k s c ∨ holdsOther e s c := by
  simp only [hiddenCall, holdsK, holdsOther, tangled_iff hs, ← holds_iff hs]
  constructor
  · rintro ⟨t, e', h⟩
    by_cases ne : e' = e
    · subst ne; exact .inl ⟨t, h⟩
    · exact .inr ⟨t, e', ne, h⟩
  · rintro (⟨t, h⟩ | ⟨t, e', -, h⟩); exacts [⟨t, e, h⟩, ⟨t, e', h⟩]
theorem entry_agrees {e : M.E} {s : M.State} (he : e ∉ s.seen) {G' : Type} {R' : G' → Type}
    (dc : M.B → M.CT → M.State → Prog (G' ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two R' fun _ => M.Y) K)
    (up : (y : G) → Prog (G' ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two R' fun _ => M.Y) (RG y)) (c : M.Call G) :
    host State.entry dc up c s = host (entryBut e) dc up c s := by
  have : ({ s with seen := s.seen \ {e} } : M.State) = s := by
    cases s; simp only [State.mk.injEq, true_and]; exact Set.sdiff_singleton_eq_self he
  cases c with
  | hash p x => simp only [host, entryBut]; rw [this]
  | _ => rfl
theorem symbols_agrees_but {e : M.E} {k : K} {s : M.State} (hs : Inv e k s) (c : M.Call G) (hc : ¬ holdsK e k s c)
    {G' : Type} {R' : G' → Type}
    (dc : M.B → M.CT → M.State → Prog (G' ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two R' fun _ => M.Y) K)
    (up : (y : G) → Prog (G' ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two R' fun _ => M.Y) (RG y)) :
    host symbols dc up c s = host (symbolsBut e) dc up c s := by
  have : ({ s with seen := s.seen \ {e} } : M.State) = s := by
    cases s; simp only [State.mk.injEq, true_and]; exact Set.sdiff_singleton_eq_self hs.2.2
  cases c with
  | hash p x =>
    simp only [host]
    split_ifs with al
    · have pe : symbols s p x = symbolsBut e s p x := by
        unfold symbols symbolsBut
        rw [propext (tangled_iff hs)]
        split_ifs with tg
        · simp only [entryBut]; rw [this]
        · refine Prod.ext (funext fun j => ?_) rfl
          simp only [State.entry]
          cases hj : p j with
          | str k' =>
            simp only [State.symbol]
            rw [pick_congr fun e' => ?_]
            by_cases ne : e' = e
            · subst ne
              simp only [Set.mem_univ, true_and, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, false_and, iff_false]
              rintro ⟨m, w⟩
              exact hc ⟨tg, by simp only [HoldsAs, State.Holds, update_self]; exact ⟨hs.2.2, j, by rw [hj, ← w, hs.1], m⟩⟩
            · simp [ne]
          | _ => rfl
      rw [pe]
    · rfl
  | _ => rfl

theorem inv_keeps {Z G' : Type} {R' : G' → Type} {pt : M.State → (Fin M.ν → M.Place) → M.X → Z}
    {dc : M.B → M.CT → M.State → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) K} {up : (y : G) → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) (RG y)}
    {e : M.E} {k : K} {s : M.State} (hs : Inv e k s) (c : M.Call G) (hc : ¬ exposes e s c) :
    Leaves (fun r => Inv e k r.2) (host pt dc up c s) := by
  cases c with
  | hash p x => simp only [host]; split_ifs; exacts [fun _ => hs, hs]
  | «open» b c =>
    simp only [host]
    cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
    | none => simp only [Option.elim]; exact all_leaves (fun k' => (Sum.inr k', s)) (fun _ => hs) _
    | some e => exact hs
  | sender e' =>
    have ne : e' ≠ e := fun w => hc (.inl (w ▸ rfl))
    exact ⟨hs.1, hs.2.1, fun w => (Set.mem_insert_iff.1 w).elim (fun w => ne w.symm) hs.2.2⟩
  | receiver b =>
    have ne : b ≠ M.dest e := fun w => hc (.inr (w ▸ rfl))
    exact ⟨hs.1, hs.2.1, fun w => w.elim hs.2.2 fun w => ne w.symm⟩
  | other y => simp only [host]; exact all_leaves (fun r => (r, s)) (fun _ => hs) _
theorem holdsK_withKey (e : M.E) (k k' : K) (s : M.State) (c : M.Call G) : holdsK e k (withKey s e k') c ↔ holdsK e k s c := by
  rw [holdsK, holdsK, tangledBut_withKey]
  simp only [HoldsAs, withKey, update_idem]
theorem holdsOther_withKey (e : M.E) (k' : K) (s : M.State) (c : M.Call G) : holdsOther e (withKey s e k') c ↔ holdsOther e s c := by
  simp only [holdsOther, tangledBut_withKey]
  refine and_congr_right fun _ => exists_congr fun e' => and_congr_right fun ne => ?_
  cases c <;> simp [State.Holds, withKey, ne]

theorem rel_withKey [Fintype K] [Nonempty K] (e : M.E) (k : K) (sd cn) (z : M.Coins) :
    Rel e k sd (M.enc (M.gen sd).1 cn).1 (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z)
      (withKey (start (update z.1 (M.dest e) sd, update z.2 e cn)) e k) :=
  let R := rel_start e k sd cn z
  ⟨R.pub, R.seen, R.out, by rw [R.key]; simp [withKey], R.sds, R.cns, R.sd, R.ct⟩

variable {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ} [Fintype K] [Nonempty K]
theorem wsolver_atk (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (e : M.E) (k : K) (sd cn) (z : M.Coins) (φ : Option (Set (M.Call G) × M.State) → ℝ≥0∞)
    (hφ : ∀ (X : Set (M.Call G)) (u s : M.State), u.key = s.key → u.pub = s.pub → u.seen = s.seen → φ (some (X, u)) = φ (some (X, s))) :
    let z' : M.Coins := (update z.1 (M.dest e) sd, update z.2 e cn); let c := M.enc (M.gen sd).1 cn
    let s := plant e ((M.gen sd).1, c.1, k) z
    Term.val E (fun _ => unif M.Y) ⟨((Weak.wreport (host pt (fun b c s => if b = M.dest e then
        .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      cl hiddenCall (exposes e) w (A.tree s.pub) s).shadow A.start).via (beside' (oracle (M.gen sd).2 c.1)), φ⟩ =
    Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z').pub)
      (withKey (start z') e k)).shadow A.start, φ⟩ := by
  intro z' c s
  have R := rel_withKey e k sd cn z
  have kz : (withKey (start z') e k).key e = k := by simp [withKey]
  have key : ∀ {u s : M.State}, Rel e k sd c.1 u s → s.key e = k → u.key = s.key := fun r hk => by rw [r.key, ← hk, update_eq_self]
  rw [wreport_via, host_via]
  refine (fun h : ∀ E : Env G RG, Still a E.answer → ∀ g x, _ = _ => le_antisymm (val_congr hE _ fun E s g x => (h E s g x).le)
    (val_congr hE _ fun E s g x => (h E s g x).ge)) fun E hE g x => ?_
  refine (at_wreport hA hE (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1 _ _ _ g x).trans
    (Eq.trans ?_ (at_wreport hA hE (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1 _ _ _ g x).symm)
  rw [show (start z').pub = (withKey (start z') e k).pub from rfl, R.pub]
  refine wreport_rel _ _ (fun u s => Rel e k sd c.1 u s ∧ s.key e = k) (fun u s r y => ?_) (fun u s y r hy => ?_) rfl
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

theorem waccepts_eq (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (e : M.E) (real : Bool) : ENNReal.ofReal (waccepts pt E A e cl w real) = ∑' z, unif M.Coins z * ∑' u, unif K u *
      (if ∃ e' ≠ e, (start z).key e' = (if real then (start z).key e else u) then 1 else if Distinct (start z).pub then
        Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z).pub)
          (withKey (start z) e (if real then (start z).key e else u))).shadow A.start, Textbook.ind (wins e)⟩ else 0) := by
  rw [waccepts, Env.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← sum_plant e]
  simp only [law_draw, PMF.bind_apply]
  refine tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ ?_)
  rw [wswap]
  refine tsum_congr fun u => congrArg _ ?_
  have conv {β : Type} (p : Prog G RG β) (P : β → Prop) : E.law (P <$> p) True = avg (E.law p) (Textbook.ind P) := by
    simp only [Env.law, lawWith_map, PMF.map_comp, avg_bind, PMF.bind_apply, Textbook.avg_map]
    refine tsum_congr fun s => congrArg _ ?_
    rw [PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases w : P r.1 <;> simp [Textbook.ind, w]
  change (E.law (Prog.via (oracle (M.gen sd).2 (M.enc (M.gen sd).1 cn).1) (wins e <$> aside (fun _ => unif M.Y)
    ((wsolver pt A e cl w).shadow ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1,
      if real = true then (M.enc (M.gen sd).1 cn).2 else u))))) True = _
  rw [via_map, aside_via, conv]
  refine (val_draw E _ _ _ _).trans (tsum_congr fun z => congrArg _ ?_)
  have ke : (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e = (M.enc (M.gen sd).1 cn).2 := by simp [start, deal]
  rw [ke]
  generalize (if real = true then (M.enc (M.gen sd).1 cn).2 else u) = k
  have Rl := rel_withKey e k sd cn z
  have Rs := rel_start e k sd cn z
  have dpub : Distinct (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z).pub ↔
      Distinct (start (update z.1 (M.dest e) sd, update z.2 e cn)).pub := by rw [Rs.pub]
  have clk : (∃ e' ≠ e, (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z).key e' =
      (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z).key e) ↔
      ∃ e' ≠ e, (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e' = k :=
    exists_congr fun e' => and_congr_right fun ne => by rw [Rs.key]; simp [ne]
  have lawret {β : Type} (x : β) (φ : β → ℝ≥0∞) : avg (E.law (.ret x)) φ = φ x := by
    simp only [Env.law, lawWith, PMF.pure_map, PMF.bind_const, avg_pure]
  simp only [wsolver]
  by_cases w₁ : ∃ e' ≠ e, (start (update z.1 (M.dest e) sd, update z.2 e cn)).key e' = k
  · rw [if_pos w₁]
    simp only [if_pos (clk.2 w₁)]
    change avg (E.law (.ret _)) _ = _
    rw [lawret]
    exact if_pos (.inl (clk.2 w₁))
  rw [if_neg w₁]
  simp only [if_neg (mt clk.1 w₁)]
  by_cases w₂ : Distinct (plant e ((M.gen sd).1, (M.enc (M.gen sd).1 cn).1, k) z).pub
  · rw [if_pos (dpub.1 w₂)]
    simp only [w₂, not_true_eq_false, if_false]
    exact wsolver_atk hA hE hpt h0 h1 e k sd cn z (Textbook.ind (wins e)) fun X u s k' p se => by
      unfold Textbook.ind; rw [propext (wins_iff e X k' p se)]
  · rw [if_neg (mt dpub.2 w₂)]
    simp only [w₂, not_false_eq_true, if_true]
    change avg (E.law (.ret _)) _ = _
    rw [lawret]
    exact if_neg fun h => h

/-! ## The bound on one coin, on fixed tables -/
/-- The part of the hidden calls that holds the string k where e may stand. -/
def hitK (e : M.E) (k : K) (s : M.State) (c : M.Call G) : Prop := hiddenCall s c ∧ holdsK e k s c
def stopV (e : M.E) (s : M.State) (c : M.Call G) : Prop := hiddenCall s c ∨ exposes e s c
def stop0 (e : M.E) (s : M.State) (c : M.Call G) : Prop := holdsOther e s c ∨ exposes e s c

section
variable {ε : Type} (Eg : (y : G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) → ε → PMF (Two RG (fun _ => M.Y) y × ε))
  (vl : ε → Prog (G ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two RG fun _ => M.Y) (Regs.V A.S) → Regs.V A.S)
omit [Fintype K] [Nonempty K] in
theorem hitK_iff {e : M.E} {k : K} {s : M.State} (hs : Inv e k s) (c : M.Call G) : hitK e k s c ↔ holdsK e k s c :=
  ⟨And.right, fun h => ⟨(hidden_iff hs c).2 (.inl h), h⟩⟩
omit [Fintype K] [Nonempty K] in
/-- The reporter's chance of winning is its chance of a find that holds e's string. -/
theorem wins_met {e : M.E} {k : K} {s : M.State} (hs : Inv e k s) {w : ℝ} (t : Tree A.S (M.Call G) (Call.Reply M RG) α)
    {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (ψ x) :
    fm Eg vl (Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w t s) (Textbook.ind (wins e)) ψ x =
      fm Eg vl (Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w t s) (met (hitK e k)) ψ x := by
  refine Weak.report_congr Eg vl (plain pt RG) (I := Inv e k) (fun s c hs a b => inv_keeps hs c b) (by simp [Textbook.ind, wins, met])
    (fun X s hs ⟨x, hx, hh⟩ => ?_) t ψ s x hs
  have ntg : ¬ tangledBut e s := fun u => hh.1 ((tangled_iff hs).2 u)
  simp only [Textbook.ind, met]
  congr 1
  apply propext
  simp only [wins, Option.mem_def, Option.some.injEq, exists_eq_left']
  constructor
  · rintro (⟨e', ne, w⟩ | ⟨c, hc, w⟩)
    · exact (hs.2.1 ⟨e', ne, w⟩).elim
    · exact ⟨c, hc, (hidden_iff hs c).2 (.inl ⟨ntg, (holds_iff hs c).1 w⟩), ntg, (holds_iff hs c).1 w⟩
  · rintro ⟨c, hc, -, -, w⟩; exact .inr ⟨c, hc, (holds_iff hs c).2 w⟩

omit [Fintype K] [Nonempty K] in
theorem stopV_iff {e : M.E} {u : K} {s : M.State} (h : Inv e u s) (c : M.Call G) : stopV e s c ↔ stop0 e s c ∨ holdsK e u s c := by
  simp only [stopV, stop0, hidden_iff h]; tauto
section
variable {pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {e : M.E} {u : K}
  (hpt0 : ∀ s k, pt₀ (withKey s e k) = pt₀ s)
  (ag : ∀ s c, Inv e u s → ¬ holdsK e u s c → plain pt RG c s = plain pt₀ RG c s)
  {o c : M.Call G → Bool} {q d n : ℕ} {t : Tree A.S (M.Call G) (Call.Reply M RG) α} (ht : t.Caps c (Law.Plain o · 1) q d n)
  (ψ : A.S.Basis → ℂ) (s₀ : M.State) (x₀ : ε) (hs : Inv e u (withKey s₀ e u))
include hpt0 ag ht hs
omit [Fintype K] [Nonempty K] in
/-- The run tested on the other secrets under the host that reads e's string as a string. -/
theorem wt_other {w : ℝ} :
    Weak.wt2 Eg vl (plain pt₀ RG) (hitK e u) (holdsOther e) (stopV e) w t ψ (withKey s₀ e u) x₀ ≤
      Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w t ψ s₀ x₀ := by
  rw [Weak.wt2_congr Eg vl _ (I := Inv e u) (C' := fun s c => stop0 e s c ∨ holdsK e u s c) (W' := holdsK e u) (L' := holdsOther e)
    (fun s c h a => inv_keeps h c fun b => a (.inr b)) (fun s c h => hitK_iff h c) (fun _ _ _ => .rfl)
    (fun s c h => stopV_iff h c) t ψ _ x₀ hs]
  rw [Weak.wt2_map Eg vl _ (withKey · e u) (fun x s => host_withKey e u (hpt0 · u) x s) (fun s c => holdsK_withKey e u u s c)
    (fun s c => holdsOther_withKey e u s c) (fun s c => by simp only [stop0, holdsOther_withKey, holdsK_withKey]; rfl)]
  exact Weak.wt2_anti Eg vl _ (fun s c h => .inl h) t ψ s₀ x₀
omit [Fintype K] [Nonempty K] in
theorem cl_other {w : ℝ} :
    Weak.cl2 Eg vl (plain pt₀ RG) (hitK e u) (holdsOther e) (stopV e) w t ψ (withKey s₀ e u) x₀ ≤
      Weak.cnt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w t ψ s₀ x₀ := by
  rw [Weak.cl2_congr Eg vl _ (I := Inv e u) (C' := fun s c => stop0 e s c ∨ holdsK e u s c) (W' := holdsK e u) (L' := holdsOther e)
    (fun s c h a => inv_keeps h c fun b => a (.inr b)) (fun s c h => hitK_iff h c) (fun _ _ _ => .rfl)
    (fun s c h => stopV_iff h c) t ψ _ x₀ hs]
  refine (Weak.cl2_le_cnt2 Eg vl _ t ψ _ x₀).trans (le_of_eq ?_)
  exact Weak.cnt2_map Eg vl _ (withKey · e u) (fun x s => host_withKey e u (hpt0 · u) x s) (fun s c => holdsK_withKey e u u s c)
    (fun s c => holdsOther_withKey e u s c) (fun s c => by simp only [stop0, holdsOther_withKey]; rfl) t ψ s₀ x₀
omit [Fintype K] [Nonempty K] in
theorem lay_blind {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    ENNReal.ofReal (1 - w ^ 2) * Weak.wt2 Eg vl (plain pt RG) (hitK e u) hiddenCall (stopV e) w t ψ (withKey s₀ e u) x₀ ≤
      .ofReal (4 * (1 + w) / (1 - w)) * Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w t ψ s₀ x₀ := by
  have core := Weak.luck_two_core Eg vl (h := plain pt RG) (h₀ := plain pt₀ RG) (W := hitK e u) (T := hiddenCall) (T₂ := holdsOther e)
    (C := stopV e) (I := Inv e u) (fun s c h a => inv_keeps h c fun b => a (.inr b))
    (fun s c h a => (ag s c h fun b => a ((hitK_iff h c).2 b)).symm)
    (fun s c h => (hidden_iff h c).trans (or_congr (hitK_iff h c).symm .rfl)) (fun s c h w => .inl w.1) h0 h1 ht ψ ψ _ x₀ hs
  rw [sub_self, mass_zero, ENNReal.ofReal_zero, zero_add] at core
  have c1 : 0 ≤ (1 - w ^ 2) / 2 := by nlinarith
  have c2 : 0 ≤ 2 * (1 + w) / (1 - w) := div_nonneg (by linarith) (by linarith)
  calc ENNReal.ofReal (1 - w ^ 2) * _ = 2 * (.ofReal ((1 - w ^ 2) / 2) * Weak.wt2 Eg vl (plain pt RG) (hitK e u) hiddenCall (stopV e) w t ψ
          (withKey s₀ e u) x₀) := by
        rw [← mul_assoc, show (2 : ℝ≥0∞) = .ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    _ ≤ 2 * (.ofReal (2 * (1 + w) / (1 - w)) * Weak.wt2 Eg vl (plain pt₀ RG) (hitK e u) (holdsOther e) (stopV e) w t ψ (withKey s₀ e u) x₀) :=
        by gcongr
    _ ≤ 2 * (.ofReal (2 * (1 + w) / (1 - w)) * Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w t ψ s₀ x₀) := by
        gcongr; exact wt_other Eg vl hpt0 ag ht ψ s₀ x₀ hs
    _ = _ := by
        rw [← mul_assoc, show (2 : ℝ≥0∞) = .ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
omit [Fintype K] [Nonempty K] in
theorem cl_blind {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : 0 < x) :
    Weak.cl2 Eg vl (plain pt RG) (hitK e u) hiddenCall (stopV e) w t ψ (withKey s₀ e u) x₀ ≤
      .ofReal (1 + τ) * Weak.cnt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w t ψ s₀ x₀ +
      .ofReal (1 + 1 / τ) * (.ofReal (4 * (x + d)) * Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w t ψ s₀ x₀) := by
  have core := Weak.calls_two_core Eg vl (h := plain pt RG) (h₀ := plain pt₀ RG) (W := hitK e u) (T := hiddenCall) (T₂ := holdsOther e)
    (C := stopV e) (I := Inv e u) (fun s c h a => inv_keeps h c fun b => a (.inr b))
    (fun s c h a => (ag s c h fun b => a ((hitK_iff h c).2 b)).symm)
    (fun s c h => (hidden_iff h c).trans (or_congr (hitK_iff h c).symm .rfl)) (fun s c h w => .inl w.1) h0 h1 hτ t ψ ψ _ x₀ x hx ht hs
  rw [sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add] at core
  refine core.trans (add_le_add (by gcongr; exact cl_other Eg vl hpt0 ag ht ψ s₀ x₀ hs) (by gcongr; exact wt_other Eg vl hpt0 ag ht ψ s₀ x₀ hs))
omit [Fintype K] [Nonempty K] in
/-- On fixed tables, with a uniform key that clashes with no other key: finds in layers. -/
theorem fm_lay {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    fm Eg vl (Weak.wreport (plain pt RG) false hiddenCall (exposes e) w t (withKey s₀ e u)) (Textbook.ind (wins e)) ψ x₀ ≤
      .ofReal (4 * (1 + w) / (1 - w)) * Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w t ψ s₀ x₀ +
      .ofReal 0 * Weak.cnt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w t ψ s₀ x₀ := by
  rw [wins_met Eg vl hs, Weak.report_two Eg vl _ (fun s c h => h.1) (by nlinarith), if_neg Bool.false_ne_true, zero_mul,
    ENNReal.ofReal_zero, zero_mul]
  exact add_le_add (lay_blind Eg vl hpt0 ag ht ψ s₀ x₀ hs h0 h1) le_rfl
omit [Fintype K] [Nonempty K] in
/-- Classical finds with no test. -/
theorem fm_cl {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : 0 < x) :
    fm Eg vl (Weak.wreport (plain pt RG) true hiddenCall (exposes e) 1 t (withKey s₀ e u)) (Textbook.ind (wins e)) ψ x₀ ≤
      .ofReal ((1 + 1 / τ) * (4 * (x + d))) * Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) 1 t ψ s₀ x₀ +
      .ofReal (1 + τ) * Weak.cnt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) 1 t ψ s₀ x₀ := by
  rw [wins_met Eg vl hs, Weak.report_two Eg vl _ (fun s c h => h.1) (by norm_num), if_pos rfl, one_mul, one_pow, sub_self,
    ENNReal.ofReal_zero, zero_mul, zero_add, add_comm, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact cl_blind Eg vl hpt0 ag ht ψ s₀ x₀ hs zero_le_one le_rfl hτ hx
omit [Fintype K] [Nonempty K] in
/-- Classical finds with no test, where the game does not read e's secret before its exposure. -/
theorem fm_guess (all : ∀ s c, Inv e u s → plain pt RG c s = plain pt₀ RG c s) :
    fm Eg vl (Weak.wreport (plain pt RG) true hiddenCall (exposes e) 1 t (withKey s₀ e u)) (Textbook.ind (wins e)) ψ x₀ ≤
      .ofReal 0 * Weak.wt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) 1 t ψ s₀ x₀ +
      .ofReal 1 * Weak.cnt2 Eg vl (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) 1 t ψ s₀ x₀ := by
  rw [wins_met Eg vl hs, Weak.report_two Eg vl _ (fun s c h => h.1) (by norm_num), if_pos rfl, one_mul, one_pow, sub_self,
    ENNReal.ofReal_zero, zero_mul, zero_add, zero_mul, zero_add, ENNReal.ofReal_one, one_mul]
  exact (Weak.cl2_one Eg vl _ (I := Inv e u) (L' := holdsOther e) (fun s c h a => inv_keeps h c fun b => a (.inr b))
    (fun s c h => (all s c h).symm) ht ψ _ x₀ hs).trans (cl_other Eg vl hpt0 ag ht ψ s₀ x₀ hs)
end
end

/-! ## The bound on one coin, in the mean over the key -/
omit [Fintype K] [Nonempty K] in
theorem at_smul {Z : Type} {V : Z → Type} {β : Type} (p : Prog (G ⊕ Z) (Two RG V) β) (c : ℝ≥0∞) (φ : β → ℝ≥0∞)
    (E' : Env G RG) (g e) : Term.at E' ⟨p, fun r => c * φ r⟩ g e = c * Term.at E' ⟨p, φ⟩ g e := by
  simp only [Term.at, Quantum.mean, ← ENNReal.tsum_mul_left]; exact tsum_congr fun r => mul_left_comm _ _ _
omit [Fintype K] [Nonempty K] in
theorem val_smul {Z : Type} {V : Z → Type} {β : Type} (p : Prog (G ⊕ Z) (Two RG V) β) (c : ℝ≥0∞) (φ : β → ℝ≥0∞)
    (ν : (z : Z) → PMF (V z)) (E : Env G RG) : Term.val E ν ⟨p, fun r => c * φ r⟩ = c * Term.val E ν ⟨p, φ⟩ := by
  simp only [Term.val, avg, ← ENNReal.tsum_mul_left]; exact tsum_congr fun r => mul_left_comm _ _ _
omit [Fintype K] [Nonempty K] in
theorem inv_start (e : M.E) (u : K) (z : M.Coins) (hu : ¬ ∃ e' ≠ e, (start z).key e' = u) : Inv e u (withKey (start z) e u) :=
  ⟨by simp [withKey], fun ⟨e', ne, w⟩ => hu ⟨e', ne, by simpa [withKey, ne] using w⟩, by simp [withKey, start, deal]⟩
theorem share_holdsK (e : M.E) (s : M.State) (c : M.Call G) :
    ∑' u, unif K u * Textbook.ind (fun u => holdsK e u s c) u ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * M.ν := by
  refine le_trans (wsum_le fun u _ => ?_) ((holds_share e s c).trans (by gcongr; exact_mod_cast places_le e s c))
  unfold Textbook.ind; split_ifs with a b
  · exact le_rfl
  · exact (b a.2).elim
  · exact zero_le
  · exact le_rfl

/-- On fixed tables the reduction's wins are at most ca times the weight and cb times the classical calls of the comparison
run on e's string. -/
def Under (A : M.Player RG α) (pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (e : M.E) (cl : Bool)
    (w ca cb : ℝ) : Prop := ∀ (E' : Env G RG) g x₀ (z : M.Coins) u, Inv e u (withKey (start z) e u) →
  fm (tab E' g) (sure E' g) (Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z).pub) (withKey (start z) e u))
      (Textbook.ind (wins e)) A.start x₀ ≤
    .ofReal ca * Weak.wt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w (A.tree (start z).pub)
      A.start (start z) x₀ +
    .ofReal cb * Weak.cnt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w (A.tree (start z).pub)
      A.start (start z) x₀
theorem coin_blind (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} {e : M.E}
    {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {ca cb : ℝ} (hb : Under A pt pt₀ e cl w ca cb) (z : M.Coins) :
    ∑ u, unif K u * (if ∃ e' ≠ e, (start z).key e' = u then 0 else
      Term.val E (fun _ => unif M.Y) ⟨(Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z).pub)
        (withKey (start z) e u)).shadow A.start, Textbook.ind (wins e)⟩) ≤
    .ofReal ca * ((Fintype.card K : ℝ≥0∞)⁻¹ * M.ν * q) + .ofReal cb * ((Fintype.card K : ℝ≥0∞)⁻¹ * M.ν * n) := by
  set μK : ℝ≥0∞ := (Fintype.card K : ℝ≥0∞)⁻¹ * M.ν
  have hp : Law.Pointwise (queried a) (Sum.elim a fun _ => true) 1 (plain pt RG) :=
    host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩
  let P (u : K) := (Weak.wreport (plain pt RG) cl hiddenCall (exposes e) w (A.tree (start z).pub) (withKey (start z) e u)).shadow A.start
  let co (u : K) : ℝ≥0∞ := if ∃ e' ≠ e, (start z).key e' = u then 0 else unif K u
  let T (u : K) : Term RG (fun _ : (Fin M.ν → M.E ⊕ K) × M.X => M.Y) := ⟨P u, fun r => co u * Textbook.ind (wins e) r⟩
  have eqv (u : K) : unif K u * (if ∃ e' ≠ e, (start z).key e' = u then 0 else
      Term.val E (fun _ => unif M.Y) ⟨P u, Textbook.ind (wins e)⟩) = (T u).val E (fun _ => unif M.Y) := by
    rw [val_smul (P u) (co u)]
    simp only [co]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun u _ => eqv u]
  refine (mix₂ (fun _ => unif M.Y) hE T T 0 _ fun E' hs g x₀ => ?_).trans (le_of_eq (by rw [zero_mul, zero_add]))
  rw [zero_mul, zero_add]
  have M1 : Textbook.M A.start = 1 := by rw [Textbook.M, hA.1, ENNReal.ofReal_one]
  set Aw := fun u => Weak.wt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w (A.tree (start z).pub)
    A.start (start z) x₀
  set Bw := fun u => Weak.cnt2 (tab E' g) (sure E' g) (plain pt₀ RG) (holdsK e u) (holdsOther e) (stop0 e) w (A.tree (start z).pub)
    A.start (start z) x₀
  have one (u : K) : (T u).at E' g x₀ ≤ unif K u * (.ofReal ca * Aw u + .ofReal cb * Bw u) := by
    rw [at_smul (P u) (co u)]
    simp only [co]
    split_ifs with ck
    · simp
    · refine mul_le_mul_right ?_ _
      exact (at_wreport hA hs hp _ _ h0 h1 _ _ _ g x₀).trans_le (hb E' g x₀ z u (inv_start e u z ck))
  refine (Finset.sum_le_sum fun u _ => one u).trans ?_
  have sA : ∑ u, unif K u * Aw u ≤ μK * q := by
    refine le_of_eq_of_le (tsum_fintype (L := .unconditional K) _).symm ?_
    refine (Weak.wt2_apart (tab E' g) (sure E' g) (plain pt₀ RG) (ω := unif K) (W := fun u => holdsK e u)
      (fun s c => share_holdsK e s c) h0 h1 (hA.2 _) A.start (start z) x₀).trans (le_of_eq ?_)
    rw [M1, mul_one]
  have sB : ∑ u, unif K u * Bw u ≤ μK * n := by
    refine le_of_eq_of_le (tsum_fintype (L := .unconditional K) _).symm ?_
    refine (Weak.cnt2_apart (tab E' g) (sure E' g) (plain pt₀ RG) (ω := unif K) (W := fun u => holdsK e u)
      (fun s c => share_holdsK e s c) (fun u s c w => holds_string w.2) h0 h1 (hA.2 _) A.start (start z) x₀).trans (le_of_eq ?_)
    rw [M1, mul_one]
  calc ∑ u, unif K u * (.ofReal ca * Aw u + .ofReal cb * Bw u)
      = .ofReal ca * ∑ u, unif K u * Aw u + .ofReal cb * ∑ u, unif K u * Bw u := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
        all_goals exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ _ := by gcongr

theorem clash_share (e : M.E) (z : M.Coins) : ∑' u, unif K u * Textbook.ind (fun u => ∃ e' ≠ e, (start z).key e' = u) u ≤
    .ofReal ((Fintype.card M.E - 1) / Fintype.card K) := by
  refine (share_le (Finset.univ.erase e) (fun e' u => (start z).key e' = u) (fun _ _ _ w w' => w.symm.trans w') _
    fun u ⟨e', ne, w⟩ => ⟨e', by simp [ne], w⟩).trans (le_of_eq ?_)
  have : 1 ≤ Fintype.card M.E := Fintype.card_pos_iff.2 ⟨e⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub this,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_comm, div_eq_mul_inv]
theorem blind_linear (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
    {pt pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : Regular pt) {e : M.E}
    {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {ca cb : ℝ} (ca0 : 0 ≤ ca) (cb0 : 0 ≤ cb) (hb : Under A pt pt₀ e cl w ca cb) :
    waccepts pt E A e cl w false ≤ (Fintype.card M.E - 1) / Fintype.card K +
      (ca * (q * (M.ν / Fintype.card K)) + cb * (n * (M.ν / Fintype.card K))) := by
  have n1 : (1 : ℝ) ≤ Fintype.card M.E := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨e⟩ : 0 < Fintype.card M.E)
  have k0 : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have p0 : (0 : ℝ) ≤ (Fintype.card M.E - 1) / Fintype.card K := div_nonneg (by linarith) k0.le
  have mu (m : ℕ) : (Fintype.card K : ℝ≥0∞)⁻¹ * M.ν * m = .ofReal (m * (M.ν / Fintype.card K)) := by
    rw [inv_card, ← ENNReal.ofReal_natCast M.ν, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), waccepts_eq hA hE hpt h0 h1, ENNReal.ofReal_add p0 (by positivity),
    ← psum_const (unif M.Coins) (_ + _)]
  refine wsum_le fun z _ => ?_
  have cb' := coin_blind hA hE h0 h1 hb z
  rw [mu, mu, ← ENNReal.ofReal_mul ca0, ← ENNReal.ofReal_mul cb0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← tsum_fintype (L := .unconditional K)] at cb'
  refine le_trans ?_ (add_le_add (clash_share e z) cb')
  rw [← wsum_add]
  refine wsum_le fun u _ => ?_
  simp only [Bool.false_eq_true, if_false, Textbook.ind]
  split_ifs <;> simp

omit [Fintype K] [Nonempty K] in
/-- Each of the two games has a comparison game that does not read e's secret. -/
theorem but_of {pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X} (hpt : pt ∈ [symbols, State.entry]) (e : M.E) :
    ∃ pt₀ : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X,
      (∀ s k, pt₀ (withKey s e k) = pt₀ s) ∧ ∀ u s c, Inv e u s → ¬ holdsK e u s c → plain pt RG c s = plain pt₀ RG c s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
  rcases hpt with rfl | rfl
  · exact ⟨symbolsBut e, fun s k => symbolsBut_withKey s e k, fun u s c hs hc => symbols_agrees_but hs c hc _ _⟩
  · exact ⟨entryBut e, fun s k => entryBut_withKey s e k, fun u s c hs _ => entry_agrees hs.2.2 _ _ c⟩

theorem wblind : WBlind := by
  intro K G α RG _ _ M E A a q d h hA hE e μ κ
  have μ0 : 0 ≤ μ := by positivity
  refine ⟨fun pt hpt y hy => ?_, ?_, ?_⟩
  · obtain ⟨pt₀, hpt0, ag⟩ := but_of (RG := RG) hpt e
    have w0 := Weak.tanh_nonneg' hy
    have w1 := Weak.tanh_lt_one' y
    have := blind_linear hA hE (regular_of hpt) w0 w1.le (div_nonneg (by linarith) (by linarith)) le_rfl
      fun E' g x₀ z u hs => fm_lay (tab E' g) (sure E' g) hpt0 (ag u) (hA.2 _) A.start (start z) x₀ hs w0 w1
    rw [mul_div_assoc, Weak.ratio_tanh] at this
    change _ ≤ κ + (4 * Real.exp (2 * y) * (q * μ) + 0 * (h * μ)) at this
    linarith
  · obtain ⟨pt₀, hpt0, ag⟩ := but_of (RG := RG) (pt := symbols) (by simp) e
    set Z := waccepts symbols E A e true 1 false - κ
    have lin (τ : ℝ) (hτ : 0 < τ) : Z ≤ (1 + τ) * (h * μ) + (1 + 1 / τ) * (4 * (d * q * μ)) := by
      have := Textbook.limit (x := Z) (y := (1 + τ) * (h * μ)) (z := (1 + 1 / τ) * (4 * (q * μ))) (d := d) (by positivity) fun x hx => by
        have := blind_linear hA hE regular_symbols zero_le_one le_rfl (by positivity) (by positivity)
          fun E' g x₀ z u hs => fm_cl (tab E' g) (sure E' g) hpt0 (ag u) (hA.2 _) A.start (start z) x₀ hs hτ hx
        change _ ≤ κ + ((1 + 1 / τ) * (4 * (x + d)) * (q * μ) + (1 + τ) * (h * μ)) at this
        simp only [Z]; linarith
      linarith
    have rt := sqrt_le_of_linear (x := Z) (by positivity) (by positivity) lin
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp] at rt
    have : Z ≤ (√(h * μ) + 2 * √(d * q * μ)) ^ 2 := by
      by_cases z0 : 0 ≤ Z
      · rw [← Real.sq_sqrt z0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) rt 2
      · exact (not_le.1 z0).le.trans (by positivity)
    simp only [Z] at this; linarith
  · have := blind_linear hA hE regular_entry (pt₀ := entryBut e) zero_le_one le_rfl le_rfl zero_le_one
      fun E' g x₀ z u hs => fm_guess (tab E' g) (sure E' g) (fun s k => entryBut_withKey s e k)
        (fun s c hs _ => entry_agrees hs.2.2 _ _ c) (hA.2 _) A.start (start z) x₀ hs fun s c hs => entry_agrees hs.2.2 _ _ c
    change _ ≤ κ + (0 * (q * μ) + 1 * (h * μ)) at this
    linarith
end Adaptive.Tables
