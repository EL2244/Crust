import Graupel.Proof.Resharing.KeyKem
import Graupel.Proof.Resharing.KeyMid
open Common Common.Hop Graupel.Proof
/-! # Graupel across resharing: the pair keys of runs are uniform, and equal only at the two ends of one pair -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg Ext)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} (F : Prims E L kem.CT) (C : Finset (Seat L)) (kk : Lasts L kem)
/-- The cell of the half that the sender of c makes in its link. -/
abbrev ownCell (me k : Number) (tid : Digest) (c got : CT) : PrfAsk L CT := (.capsule c, half me k tid c got me k)
theorem ownCell_ne {me k : Number} {tid} {c got : CT} (h : me ≠ k) : (ownCell k me tid got c : PrfAsk L CT) ≠ ownCell me k tid c got := by
  simp [ownCell, half, h]
variable {C} in
theorem Later.agree {v w : Vault L kem.CT} {T T'} (h : Later C v w) (a : Agree (Over C v) T T') : Agree (Over C w) T T' :=
  fun z u => a z fun i => u (h.over i)
theorem waiting {v : Vault L CT} {s r k y} (e : (v.ring s).sent r k = some y) (u : y.2.1.isRight) : ¬ Spent v y.1 :=
  fun i => i.2 _ _ _ _ e u rfl

/-! ## From two halves to one cell -/
structure RelHalves (v : Vault L kem.CT) (T : TL L kem.CT) (t : Vault L kem.CT × Shared L kem.CT) (T' : TR L kem.CT) : Prop where
  (tie : hopZero.Tie T' v t.1) (sane : Sane C v) (agree : Agree (Over C v) T T')
  read : ∀ c a b tid lo hi, a ≠ b → T (.capsule c, .pair a b tid lo hi) ≠ none → Spent v c ∨
    (t.2.lookup (.made (min a b) (max a b) tid lo hi none)).isSome ∨ Ends C v true tid a
  shared : ∀ me k tid c got y, me ≠ k → t.2.lookup (madeName me k tid c got none) = some y →
    ∃ u d : Key, T (ownCell me k tid c got) = some u ∧ T (ownCell k me tid got c) = some d ∧ y = xor (n := 32) u d
theorem step_halves (x v T t T') (r : RelHalves C v T t T') : Le lawL lawR (vault F C 4 false (means kk useL) x v) T
    (mid F C (means kk (useR F 0)) x t) T' fun a U b U' => a.1 = b.1 ∧ RelHalves C a.2 U b.2 U' ∨ Lost 4 a.2 := by
  obtain ⟨v', l⟩ := t
  have M := uses F hopZero (k := kk) rfl
  have quiet {P w U w' U'} (g : Later C v w) (t : hopZero.Tie U' w w') (d : Reads (Over C v) P T T' U U')
      (p : ∀ c a b tid lo hi, a ≠ b → P (.capsule c, .pair a b tid lo hi) → Spent w c ∨ Ends C w true tid a) : RelHalves C w U (w', l) U' :=
    ⟨t, g.sane, g.agree d.agree, fun c a b tid lo hi n u => by
      by_cases i : P (.capsule c, .pair a b tid lo hi)
      · exact (p _ _ _ _ _ _ n i).imp_right .inr
      · exact (r.read _ _ _ _ _ _ n (d.left _ (.inl i) ▸ u)).imp (g.spent _) (Or.imp_right (g.ends _ _ _)),
      fun me k tid c got y n e => let ⟨u, d', a, b, i⟩ := r.shared me k tid c got y n e; ⟨u, d', d.ext _ _ a, d.ext _ _ b, i⟩⟩
  obtain ⟨s, x⟩ := x
  by_cases no : ∀ r me k tid got, x ≠ .link r me k tid got
  · have e : mid F C (means kk (useR F 0)) (s, x) (v', l) = midPlain F C (means kk (useR F 0)) (s, x) (v', l) := by
      cases x <;> first | rfl | exact (no _ _ _ _ _ rfl).elim
    rw [e]
    refine .mapR ?_
    exact Le.mono (other_le (H := hopZero) (.inl rfl) (fun _ _ => trivial) id r.tie r.agree r.sane x no) fun _ _ _ _ u =>
      u.imp_left fun u => ⟨u.1, quiet u.2.2.2 u.2.1 u.2.2.1 fun _ _ _ _ _ _ _ i => (i trivial).elim⟩
  push Not at no
  obtain ⟨q, me, k, tid, got, rfl⟩ := no
  rw [vault_link, mid]
  refine slot_le r.tie (.inl ⟨rfl, r⟩) fun y y' e c w => ?_
  obtain rfl : y = y' := Prod.ext w.1 (Prod.ext (w.2.1.eq id) w.2.2)
  by_cases fit : (afterLink v s q me k tid y.2.2 (.inl 0)).Fits
  swap
  · exact .all (D := fun y => Lost 4 y.2) (Text.leaves_then (leaves_true _) fun _ _ => .inl fit) fun _ _ _ _ => .inr
  have later (key) := r.sane.link (me := me) (tid := tid) (key := key) e
  refine .map ?_
  rw [midKey, ← r.tie.caps]
  by_cases hid : y.2.1.isRight ∧ me ≠ k
  swap
  · rw [if_neg hid]
    refine .mapR ?_
    refine Le.mono (open_le M r.agree r.sane e c fit trivial (.inl ⟨rfl, fun _ _ => trivial⟩) hid le_rfl ⟨rfl, rfl⟩) ?_
    rintro _ U _ U' ⟨⟨z, rfl, rfl⟩, d⟩
    refine .inl ⟨rfl, quiet (later _).1 ((r.tie.mono d.ext').link (.value _)) d ?_⟩
    rintro _ _ _ _ _ _ n ⟨_, _, _, _, ⟨⟩, i | i⟩
    exacts [(n i).elim, .inr ⟨y.2.2, by simp [i.2], by simp [afterLink, i.1]⟩]
  obtain ⟨c₁, mine, dest⟩ := y
  obtain ⟨n, rfl⟩ := Sum.isRight_iff.1 hid.1
  obtain rfl : n = .capsule c₁ := (r.sane.named _ _ _ _ n e rfl).1
  dsimp only at e hid fit later ⊢
  have ne := hid.2
  have live : ¬ Over C v (ownCell me k tid c₁ got) := by
    rintro ⟨_, _, _, _, _, _, ⟨⟩, -, i, -⟩; exact waiting e rfl i
  rw [if_pos hid, linkKey, if_neg (by omega)]
  by_cases both : (s, got) ∈ v.caps
  swap
  · rw [if_neg both, if_neg fun u => both u.2]
    refine Le.bind (p := ev F useL (.inr (.capsule c₁)) none (half me k tid c₁ got me k))
      (f := fun a : Key => pure (Sum.inl (xor (n := 32) a (F.prf (kem.decaps (kk.2 s).dk got) (half me k tid c₁ got k me)))))
      (f' := fun a : Key => pure (Sum.inl (xor (n := 32) a _), l)) (M.ev (P := (· = ownCell me k tid c₁ got))
      (.name (b := False) trivial) r.agree (by rintro _ ⟨⟩; exact ⟨live, rfl⟩)) ?_
    rintro a U _ U' ⟨rfl, d⟩
    refine .pure (.inl ⟨rfl, quiet (later _).1 ((r.tie.mono d.ext').link (.value _)) d ?_⟩)
    rintro _ _ _ _ _ _ - ⟨⟩; exact .inl ((later _).2 rfl)
  rw [if_pos both, if_pos ⟨le_rfl, both⟩]
  have left {U : TL L kem.CT} {U' : TR L kem.CT} {u d : Key} {p'} {P} (a : U (ownCell me k tid c₁ got) = some u)
      (b : U (ownCell k me tid got c₁) = some d) (h : Le lawL lawR (pure (Sum.inl (xor (n := 32) u d))) U p' U' P) : Le lawL lawR (β := Hidden L kem.CT × Shared L kem.CT)
        (halves F (means kk useL) me k tid c₁ got (.inr (.capsule c₁)) (.inr (.capsule got))) U p' U' P := by
    refine Le.askL (V := PrfAsk.Ans) (z := ownCell me k tid c₁ got) a ?_
    have b' : U (.capsule got, half me k tid c₁ got k me) = some d := by
      obtain ⟨-, -, -, lo, hi⟩ := PrfIn.pair.inj (half_swap (tid := tid) (c := c₁) (got := got) ne k me)
      show U (.capsule got, .pair k me tid _ _) = some d
      rw [← lo, ← hi]; exact b
    exact Le.askL (V := PrfAsk.Ans) (z := (.capsule got, half me k tid c₁ got k me)) b' h
  cases f : l.lookup (madeName me k tid c₁ got none) with
  | some y =>
    obtain ⟨u, d, a, b, rfl⟩ := r.shared _ _ _ _ _ _ ne f
    exact left a b (.pure (.inl ⟨rfl, quiet (later _).1 (r.tie.link (.value _)) (.refl (P := fun _ => False) r.agree) nofun⟩))
  | none =>
    have blank : T (ownCell me k tid c₁ got) = none := not_not.1 fun u => (r.read _ _ _ _ _ _ ne u).elim (waiting e rfl) fun i =>
      i.elim (fun i => by have j : (l.lookup (madeName me k tid c₁ got none)).isSome = true := i; rw [f] at j; cases j) fun i => c (((ends_link fit).1 i).2 rfl)
    have main (U : TL L kem.CT) (U' : TR L kem.CT) (d : Key) (b : U (ownCell k me tid got c₁) = some d) (ext : _root_.Common.Ext T U) (ext' : _root_.Common.Ext T' U')
        (same : ∀ z, z ≠ ownCell k me tid got c₁ → U z = T z) (ag : Agree (Over C v) U U') : Le lawL lawR
        (halves F (means kk useL) me k tid c₁ got (.inr (.capsule c₁)) (.inr (.capsule got))) U
        ((fun y : Key => (Sum.inl y, (madeName me k tid c₁ got none, y) :: l)) <$>
          ev F (useR F 0) (.inr (.capsule c₁)) none (half me k tid c₁ got me k)) U' fun a W b W' =>
        ((), afterLink v s q me k tid dest a).1 = () ∧ RelHalves C (afterLink v s q me k tid dest a) W
          (afterLink v' s q me k tid dest b.1, b.2) W' ∨ Lost 4 (afterLink v s q me k tid dest a) := by
      have n₁ : U (ownCell me k tid c₁ got) = none := (same _ (ownCell_ne ne).symm).trans blank
      have n₂ : U' (.inr (ownCell me k tid c₁ got)) = none := (ag _ live).symm.trans n₁
      refine Le.fill (z' := Sum.inr (ownCell me k tid c₁ got)) n₁ n₂ (xor (n := 32) · d) (unif_xor d) fun u => ?_
      refine left (set_self ..) ((set_ne _ _ (ownCell_ne ne)).trans b) (.mapR ?_)
      refine Le.callR (V' := Both.Ans) (z := Sum.inr (ownCell me k tid c₁ got)) (set_self ..) (.inl ⟨rfl,
        (r.tie.mono (ext'.trans (ext_set n₂ _))).link (.value _), (later _).1.sane, fun z i => ?_, fun c' a b t lo hi n i => ?_,
        fun me' k' tid' c' got' y n i => ?_⟩)
      · have z₁ : z ≠ ownCell me k tid c₁ got := by
          rintro rfl; exact i ⟨_, _, _, _, _, _, rfl, ne, (later _).2 rfl, s, by simp [c], by simp [afterLink]⟩
        exact (set_ne _ _ z₁).trans ((ag z fun j => i ((later _).1.over j)).trans (set_ne _ _ fun j => z₁ (Sum.inr.inj j)).symm)
      · by_cases z₁ : ((Name.capsule c' : Name L kem.CT), PrfIn.pair a b t lo hi) = ownCell me k tid c₁ got
        · cases z₁; exact .inl ((later _).2 rfl)
        by_cases z₂ : ((Name.capsule c' : Name L kem.CT), PrfIn.pair a b t lo hi) = ownCell k me tid got c₁
        · cases z₂; exact .inr (.inl (by
            rw [show Name.made (min k me) (max k me) tid _ _ none = madeName me k tid c₁ got none from madeName_swap ne none]; simp))
        rw [set_ne _ _ z₁, same _ z₂] at i
        refine (r.read _ _ _ _ _ _ n i).imp ((later _).1.spent _) (Or.imp (fun j => ?_) ((later _).1.ends _ _ _))
        rw [List.lookup_cons]; split <;> simp [j]
      · rw [List.lookup_cons] at i
        split at i
        · rename_i j
          cases i
          obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := madeName_inj ne n (beq_iff_eq.1 j)
          · exact ⟨u, d, set_self .., (set_ne _ _ (ownCell_ne ne)).trans b, rfl⟩
          · exact ⟨d, u, (set_ne _ _ (ownCell_ne ne)).trans b, set_self .., xor_swap ..⟩
        · obtain ⟨a, b, x, z, j⟩ := r.shared _ _ _ _ _ _ n i
          exact ⟨a, b, ext_set n₁ _ _ _ (ext _ _ x), ext_set n₁ _ _ _ (ext _ _ z), j⟩
    cases o : T (ownCell k me tid got c₁) with
    | some d => exact main T T' d o (.refl _) (.refl _) (fun _ _ => rfl) r.agree
    | none =>
      by_cases sp : Over C v (ownCell k me tid got c₁)
      · exact .fillL o fun d => main _ T' d (set_self ..) (ext_set o _) (.refl _) (fun _ => set_ne _ _) fun z i =>
          (set_ne _ _ (by rintro rfl; exact i sp)).trans (r.agree z i)
      have o' := (r.agree _ sp).symm.trans o
      refine Le.fill (z' := Sum.inr (ownCell k me tid got c₁)) o o' id (PMF.map_id _) fun d =>
        main _ _ d (set_self ..) (ext_set o _) (ext_set o' _) (fun _ => set_ne _ _) fun z i => ?_
      by_cases j : z = ownCell k me tid got c₁
      · subst j; exact (set_self ..).trans (set_self T' (.inr (ownCell k me tid got c₁)) d).symm
      · exact (set_ne _ _ j).trans ((r.agree z i).trans (set_ne _ _ fun m => j (Sum.inr.inj m)).symm)

/-! ## From one cell to a hidden key -/
def hopFive : Hop L kem := ⟨5, (·.level ≤ 4), useL, fun _ h => ⟨by omega, fun _ _ => rfl⟩, False, False, False, True⟩
structure RelFive (t : Vault L kem.CT × Shared L kem.CT) (T : TL L kem.CT) (v' : Vault L kem.CT) (T' : TR L kem.CT) : Prop where
  (tie : hopFive.Tie T' t.1 v') (sane : Sane C t.1) (agree : Agree (Over C t.1) T T')
  read : ∀ c a b tid lo hi, a ≠ b → T (.capsule c, .pair a b tid lo hi) ≠ none → Spent t.1 c ∨ Ends C t.1 true tid a
  alone : ∀ a b tid lo hi o, T' (.inl (.made a b tid lo hi (some o))) ≠ none → Spent t.1 (if o then lo else hi)
  shared : ∀ a b tid lo hi, T' (.inl (.made a b tid lo hi none)) = t.2.lookup (.made a b tid lo hi none)
theorem step_five (x t T v' T') (r : RelFive C t T v' T') : Le lawL lawR (mid F C (means kk useL) x t) T
    (vault F C 5 false (means kk (useR F 5)) x v') T' fun a U b U' => a.1 = b.1 ∧ RelFive C a.2 U b.2 U' ∨ Lost 4 a.2.1 := by
  obtain ⟨v, l⟩ := t
  have M := uses F hopFive (k := kk) rfl
  have quiet {P w U w' U'} (g : Later C v w) (t : hopFive.Tie U' w w') (d : Reads (Over C v) P T T' U U')
      (p : ∀ c a b tid lo hi, a ≠ b → P (.capsule c, .pair a b tid lo hi) → Spent w c ∨ Ends C w true tid a) : RelFive C (w, l) U w' U' :=
    ⟨t, g.sane, g.agree d.agree, fun c a b tid lo hi n u => by
      by_cases i : P (.capsule c, .pair a b tid lo hi)
      · exact p _ _ _ _ _ _ n i
      · exact (r.read _ _ _ _ _ _ n (d.left _ (.inl i) ▸ u)).imp (g.spent _) (g.ends _ _ _),
      fun _ _ _ _ _ _ u => g.spent _ (r.alone _ _ _ _ _ _ (d.keys _ ▸ u)), fun _ _ _ _ _ => (d.keys _).trans (r.shared ..)⟩
  obtain ⟨s, x⟩ := x
  by_cases no : ∀ r me k tid got, x ≠ .link r me k tid got
  · have e : mid F C (means kk useL) (s, x) (v, l) = midPlain F C (means kk useL) (s, x) (v, l) := by
      cases x <;> first | rfl | exact (no _ _ _ _ _ rfl).elim
    rw [e]
    refine .mapL ?_
    exact Le.mono (other_le (H := hopFive) (.inr rfl) (fun _ => id) id r.tie r.agree r.sane x no) fun _ _ _ _ u =>
      u.imp_left fun u => ⟨u.1, quiet u.2.2.2 u.2.1 u.2.2.1 fun _ _ _ _ _ _ _ i => (i trivial).elim⟩
  push Not at no
  obtain ⟨q, me, k, tid, got, rfl⟩ := no
  rw [vault_link, mid]
  refine slot_le r.tie (.inl ⟨rfl, r⟩) fun y y' e c w => ?_
  obtain rfl : y = y' := Prod.ext w.1 (Prod.ext (w.2.1.eq id) w.2.2)
  by_cases fit : (afterLink v s q me k tid y.2.2 (.inl 0)).Fits
  swap
  · exact .all (D := fun y => Lost 4 y.2.1) (Text.leaves_then (leaves_true _) fun _ _ => .inl fit) fun _ _ _ _ => .inr
  have later (key) := r.sane.link (me := me) (tid := tid) (key := key) e
  refine .map ?_
  rw [midKey, ← r.tie.caps]
  by_cases hid : y.2.1.isRight ∧ me ≠ k
  swap
  · rw [if_neg hid]
    refine .mapL ?_
    refine Le.mono (open_le M r.agree r.sane e c fit le_rfl (.inl ⟨rfl, (w.2.1.resolve_right (·.1)).2⟩) hid (by omega) ⟨rfl, rfl⟩) ?_
    rintro _ U _ U' ⟨⟨z, rfl, rfl⟩, d⟩
    refine .inl ⟨rfl, quiet (later _).1 ((r.tie.mono d.ext').link (.value _)) d ?_⟩
    rintro _ _ _ _ _ _ n ⟨_, _, _, _, ⟨⟩, i | i⟩
    exacts [(n i).elim, .inr ⟨y.2.2, by simp [i.2], by simp [afterLink, i.1]⟩]
  obtain ⟨c₁, mine, dest⟩ := y
  obtain ⟨n, rfl⟩ := Sum.isRight_iff.1 hid.1
  obtain rfl : n = .capsule c₁ := (r.sane.named _ _ _ _ n e rfl).1
  dsimp only at e hid fit later ⊢
  have ne := hid.2
  have blank : T (ownCell me k tid c₁ got) = none := not_not.1 fun u => (r.read _ _ _ _ _ _ ne u).elim (waiting e rfl)
    fun i => c (((ends_link fit).1 i).2 rfl)
  have main (o : Option Bool) (g : Key → Key) (law : (unif Key).map g = unif Key) (new : T' (.inl (madeName me k tid c₁ got o)) = none)
      (side : ∀ b ∈ o, b = decide (me < k)) (l' : Key → Shared L kem.CT)
      (look : ∀ u a b t lo hi, set T' (.inl (madeName me k tid c₁ got o)) u (.inl (.made a b t lo hi none)) =
        (l' u).lookup (.made a b t lo hi none)) : Le lawL lawR
      ((fun y : Key => (Sum.inl (g y), l' (g y))) <$> ev F useL (.inr (.capsule c₁)) none (half me k tid c₁ got me k)) T
      (pure (Sum.inr (madeName me k tid c₁ got o))) T' fun a W b W' =>
      ((), afterLink v s q me k tid dest a.1, a.2).1 = () ∧ RelFive C (afterLink v s q me k tid dest a.1, a.2) W
        (afterLink v' s q me k tid dest b) W' ∨ Lost 4 (afterLink v s q me k tid dest a.1) := by
    refine Le.fill (z' := Sum.inl (madeName me k tid c₁ got o)) blank new g law fun u => .mapL ?_
    refine Le.callL (V := PrfAsk.Ans) (z := ownCell me k tid c₁ got) (set_self ..) (.inl ⟨rfl,
      (r.tie.mono (ext_set new _)).link (.inr ⟨trivial, _, _, rfl, rfl, set_self .., rfl⟩), (later _).1.sane, fun z i => ?_,
      fun c' a b t lo hi n i => ?_, fun a b t lo hi o' i => ?_, look _⟩)
    · have z₁ : z ≠ ownCell me k tid c₁ got := by
        rintro rfl; exact i ⟨_, _, _, _, _, _, rfl, ne, (later _).2 rfl, s, by simp [c], by simp [afterLink]⟩
      exact (set_ne _ _ z₁).trans ((r.agree z fun j => i ((later _).1.over j)).trans (set_ne _ _ Sum.inr_ne_inl).symm)
    · by_cases z₁ : ((Name.capsule c' : Name L kem.CT), PrfIn.pair a b t lo hi) = ownCell me k tid c₁ got
      · cases z₁; exact .inl ((later _).2 rfl)
      rw [set_ne _ _ z₁] at i
      exact (r.read _ _ _ _ _ _ n i).imp ((later _).1.spent _) ((later _).1.ends _ _ _)
    · by_cases z₁ : (Name.made a b t lo hi (some o') : Name L kem.CT) = madeName me k tid c₁ got o
      · cases z₁
        have := (later (.inl (g u))).2 rfl
        rw [side o' rfl]
        by_cases j : me < k <;> simpa [j] using this
      · rw [set_ne _ _ fun j => z₁ (Sum.inl.inj j)] at i
        exact (later _).1.spent _ (r.alone _ _ _ _ _ _ i)
  rw [if_pos hid, linkKey, if_pos (c := 5 ≤ 5 ∧ _) ⟨le_rfl, hid⟩]
  by_cases both : (s, got) ∈ v.caps
  swap
  · rw [if_neg both, if_neg both]
    refine main _ (xor (n := 32) · _) (unif_xor _) (not_not.1 fun u => waiting e rfl ?_) (fun _ i => (Option.some.inj i).symm) (fun _ => l)
      fun _ _ _ _ _ _ => (set_ne _ _ (by simp [madeName])).trans (r.shared ..)
    have := r.alone _ _ _ _ _ _ u
    by_cases j : me < k <;> simpa [j] using this
  rw [if_pos both, if_pos both]
  have sh : T' (.inl (madeName me k tid c₁ got none)) = l.lookup (madeName me k tid c₁ got none) := r.shared ..
  cases f : l.lookup (madeName me k tid c₁ got none) with
  | some y =>
    exact .pure (.inl ⟨rfl, quiet (later _).1 (r.tie.link (.inr ⟨trivial, _, _, rfl, rfl, sh.trans f, rfl⟩))
      (.refl (P := fun _ => False) r.agree) nofun⟩)
  | none =>
    refine main none id (PMF.map_id _) (sh.trans f) nofun (fun y => (madeName me k tid c₁ got none, y) :: l) fun u a b t lo hi => ?_
    rw [List.lookup_cons]
    split
    · rename_i j; rw [beq_iff_eq.1 j]; exact set_self ..
    · rename_i j; exact (set_ne _ _ fun i => by simp [Sum.inl.inj i] at j).trans (r.shared ..)
theorem derived : Derived := fun _ L kem F C B => by
  refine ⟨?_, stored_le F C B, renamed F C B⟩
  rw [prfs_false, prfs_true]
  refine toReal_le (le_trans (b := wins lawL (midRun F C useL B) fun _ => none) ?_ ?_)
  · rw [wins_right (midRun F C useL B), midRun_via, useR_zero, storeRun, midRun, wins_first, wins_first]
    exact avg_le_avg fun k _ => ran_le (RelHalves C) (Lost 4) (lost_stays F C _ _ _ 4) (lost_fin 4)
      (fun a _ _ _ _ r => (r.tie.fin a).2) (step_halves F C k) _ _ _ _ _
      ⟨tie_start C _ (fun _ _ => trivial) (by omega) (by omega) .., sane_start _, fun _ _ => rfl, fun _ _ _ _ _ _ _ u => (u rfl).elim, nofun⟩
  · rw [storeRun, midRun, wins_first, wins_first]
    exact avg_le_avg fun k _ => ran_le (RelFive C) (Lost 4 ·.1) (mid_lost F C _) (fun a t => lost_fin 4 a t.1)
      (fun a _ _ _ _ r => (r.tie.fin a).2) (step_five F C k) _ _ _ _ _
      ⟨tie_start C _ (fun _ h => h.trans_le (by omega)) (by omega) (by omega) .., sane_start _, fun _ _ => rfl,
        fun _ _ _ _ _ _ _ u => (u rfl).elim, fun _ _ _ _ _ _ u => (u rfl).elim, fun _ _ _ _ _ => rfl⟩
end Graupel.Reshare.Keys
