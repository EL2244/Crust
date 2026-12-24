import Moulin.IdealSigner.Proof.Strong.Link
/-! # The link at a commitment, for the strong form -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Chain (eCell swapped)
open Released (Slot Both drop laid Fine joint zero blank draws factor opening opened opening_some old_commit zero_opening zero_set
  blank_stage around_blank attempt_set balls picked after mean_after fixed_mu' fixed_pick points_inj points_rare write_at write_off
  point_ne draws_off draws_update mean_draws_cons one_le_swapped)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest

theorem mean_after_drawn (H A t ν) (Φ) : mean (after H A t ν) Φ = mean (unif Values) fun o => mean (drawn A t ν (balls H o)) fun u => Φ (o, u) := by
  simp only [after, drawn, mean_bind, mean_map]
theorem drawn_swap (H A t ν s) (x : Values × Values) : drawn A t ν (balls H (swap H s x).1) = drawn A t ν (balls H x.1) := by
  obtain ⟨a, b, -⟩ := swap_facts (H := H) s x
  simp only [drawn, first_eq, a]
  rcases h : first H x.1 with _ | l
  · simp only [Option.map_none, Option.elim]
  · simp only [Option.map_some, Option.elim, balls, b l h]
theorem picked_swap (H A w s) (x : Values × Values) : picked H A w (swap H s x).1 =
    (first H x.1).map fun l => ⟨ranked A w (rank s l (first H x.2)), take 48 (x.1 l), balls H x.1 l⟩ := by
  obtain ⟨a, b, -⟩ := swap_facts (H := H) s x
  simp only [picked, first_eq, a]
  rcases h : first H x.1 with _ | l
  · rfl
  · simp only [Option.map_some, balls, b l h]
theorem balls_congr {H H' : Bytes → Out} (h : ∀ s : Out, H (take 48 s) = H' (take 48 s)) : balls H = balls H' := by
  funext o l; rw [balls, balls, h]
theorem first_congr {H H' : Bytes → Out} (h : balls H = balls H') : first H = first H' := by
  funext o; rw [← first_eq, ← first_eq, h]
theorem free48 {log T} (h : Written log T) (s : Out) : T (take 48 s) = none := h.free (by rw [length_take (by norm_num)]; norm_num)

def owning (own : Bytes → Option (Slot × Fin 16)) (pts : Fin 16 → Bytes) (a : Slot) (y : Bytes) : Option (Slot × Fin 16) :=
  if h : ∃ k, pts k = y then some (a, h.choose) else own y
theorem owning_at {own pts a} (inj : Injective pts) (k) : owning own pts a (pts k) = some (a, k) := by
  have h : ∃ k', pts k' = pts k := ⟨k, rfl⟩
  rw [owning, dif_pos h, inj h.choose_spec]
theorem dead_off {g own pts a vals W o x y} (new : ∀ y k, own y ≠ some (a, k)) (h : ¬ ∃ k, pts k = y) :
    dead g (owning own pts a) (update vals a o) (update W a x) y = dead g own vals W y := by
  rw [dead, dead, owning, dif_neg h]
  rcases e : own y with _ | ⟨b, k⟩
  · rfl
  · have : b ≠ a := fun c => new y k (c ▸ e)
    simp only [Option.bind_some, update_of_ne this]

theorem mean_split {α β : Type} (p : PMF α) (q : α → PMF β) (a b : α → β → ℝ≥0∞) (c e : ℝ≥0∞) :
    mean p (fun x => mean (q x) fun y => a x y + (c * b x y + e)) =
      mean p (fun x => mean (q x) (a x)) + (c * mean p (fun x => mean (q x) (b x)) + e) := by
  simp only [mean_add, mean_const, mean_mul]
variable (C : Caps) (G : Both)
theorem steps_commit (no k m r p) : Steps C G (.commit no k m r p) := fun F F' one H j I => by
  rcases h : opening C j.σ no k with _ | ⟨pk, t, τ⟩
  · have := H none j I
    have z (W) : mid C true G (.commit no k m r p) (j.at (drop G) W) = .pure (none, j.at (drop G) W) :=
      mid_refused C true G (show opening C (zero _ j.σ) no k = none by rw [zero_opening, h]; rfl) ..
    rw [mean_right] at this
    rw [mean_book, old_commit, h, mean_right]
    simp only [z, Option.elim, fixed_pure, mean_pure, readEntry]
    exact this
  obtain ⟨hk, ha, hs, hn⟩ := opening_some h
  have fine : Fine pk.A := by cases I.sound.key _ hk; exact I.fine
  have out : (no, k) ∉ j.l := fun c => by
    obtain ⟨x, hx, f⟩ := I.inside _ c
    rw [Option.some.inj (hx.symm.trans ha), hs] at f; exact f
  have new (y i) : j.own y ≠ some ((no, k), i) := fun e => out (I.owned y _ _ e).1
  set g := drop G with hg
  set H₀ := plainH g with hH
  set mu := muAt (seenH g j.T) pk m with hmu
  have b₀ : balls (seenH g j.T) = balls H₀ := balls_congr fun s => seen_free g (free48 I.sound.written s)
  let pts (w) := hashPoint pk.A mu (rounded w r p)
  have inj (w) : Injective (pts w) := points_inj fine _ _
  let ν (o) := drawn pk.A t (τ.around no.2) (balls H₀ o)
  let j' (o : Values) (u : Pair × Vec 6 Fq) : Ghost :=
    ⟨j.i, opened j.σ no k { τ with y := (modq u.1.1, modq u.1.2) } m mu (picked H₀ pk.A (rounded u.2 r p) o), j.T.write (pts u.2) o,
      { j.B with opened := update j.B.opened (no, k) ((first H₀ o).map fun l => ⟨m, mu, take 48 (o l)⟩) }, (no, k) :: j.l,
      update j.law (no, k) (hidden (joint no.2)), owning j.own (pts u.2) (no, k), update j.vals (no, k) o⟩
  let H₁ (W) (w) (o' : Values) := seenH (laid g ((j.lower g W).write (pts w) o')) (j.upper g W)
  let put' (W : Slot → Hidden) (y) (w) (T₁) (z : Opened) := F' (some z.1, (j.i, (opened (zero (fun a => (W a).1) j.σ) no k
    { blank (fun a => (W a).1) (no, k) τ with y := z.2.1 } m mu z.2.2.1, z.2.2.2), update (fun a => (W a).1) (no, k) y),
    j.σ.log.length + 1, (j.lower g W).write (pts w) T₁)
  let yes (W) (y) (s : Bool) (x : Values × Values) (u : Pair × Vec 6 Fq) :=
    let l' := first (H₁ W u.2 x.2) fun l => H₁ W u.2 x.2 (pts u.2 l)
    put' W y u.2 x.2 (u.2, (modq u.1.1, modq u.1.2),
      (first H₀ x.1).map fun l => ⟨ranked pk.A (rounded u.2 r p) (rank s l l'), take 48 (x.1 l), balls H₀ x.1 l⟩,
      put (j.upper g W) (pts u.2) (writes s x.1 (first H₀ x.1) l'))
  let nay (W) (y) (w) (o : Values) := put' W y w o (w, (blank (fun a => (W a).1) (no, k) τ).y,
    picked (H₁ W w o) pk.A (rounded w r p) fun l => H₁ W w o (pts w l), j.upper g W)
  have left : mean (fixed g (bookHost C (.commit no k m r p) j.left)) F = mean (unif _) fun o => mean (ν o) fun u => F (some u.2, (j' o u).left) := by
    rw [mean_book]
    simp only [old_commit, h, Option.elim, fixed_bind, fixed_mu' (read_at _ _), PMF.pure_bind, mean_after, mean_after_drawn, b₀]
    refine congrArg _ (funext fun o => congrArg _ (funext fun u => ?_))
    have at' (l) : seenH g (j.T.write (pts u.2) o) (pts u.2 l) = o l := by rw [seenH, write_at (inj _)]; rfl
    have b₁ : balls (seenH g (j.T.write (pts u.2) o)) = balls H₀ := balls_congr fun s => by
      rw [seenH, write_off (x := pts u.2) fun i => point_ne pk.A mu _ i _, show j.T _ = none from free48 I.sound.written s]; rfl
    simp only [readEntry, opened, State.setAttempt, hk, Option.elim, List.head?_cons, Option.map_some, Option.getD_some, fixed_map,
      fixed_pick (read_at _ _), PMF.pure_map, mean_pure]
    simp only [← hmu]
    rw [show (fun l => seenH g (j.T.write (pts u.2) o) (hashPoint pk.A mu (rounded u.2 r p) l)) = o from funext at']
    simp only [picked, b₀, show balls (seenH g (j.T.write (hashPoint pk.A mu (rounded u.2 r p)) o)) = _ from b₁, first_eq, Option.map_map]
    simp only [j', Ghost.left, opened, State.setAttempt, hk, picked, first_eq]; rfl
  have right (W) : mean (mid C true G (.commit no k m r p) (j.at g W)) F' = mean (joint no.2) fun y =>
      if y.2 then mean (unif Bool) fun s => mean (unif (Values × Values)) fun x => mean (ν x.1) (yes W y s x)
      else mean (unif _) fun w => mean (unif _) (nay W y w) := by
    have z : opening C (zero (fun a => (W a).1) j.σ) no k = some (pk, t, blank (fun a => (W a).1) (no, k) τ) := by rw [zero_opening, h]; rfl
    simp only [Ghost.at, mean_mid_commit C true G z hn fine, ← hg, I.seen, around_blank, if_true, b₀, mean_finish, refuse, fixed_map,
      fixed_pick (read_at _ _), PMF.pure_map, mean_pure, first_eq, mean_unif_prod]
    refine congrArg _ (funext fun y => ?_)
    split_ifs
    · rw [mean_comm (unif Bool)]
      refine congrArg _ (funext fun o => ?_)
      simp only [mean_comm (unif Bool) (unif Values), mean_comm (unif Bool) (ν o), mean_comm (unif Values) (ν o)]; rfl
    · rfl
  let S : Set Bytes := {y | ∃ a ∈ j.l, ∃ i, y = take 48 (j.vals a i)}
  have each (o u) : F (some u.2, (j' o u).left) ≤ (ind (∃ l, j.T (pts u.2 l) ≠ none) + ind (∃ l, take 48 (o l) ∈ S)) +
      (factor C (j.σ.log.length + 1) * mean (draws blankHidden j.law j.l) (fun W => mean (joint no.2) fun y =>
        if y.2 then mean (unif Bool) fun s => mean (unif Values) fun v => yes W y s (swap H₀ s (o, v)) u else nay W y u.2 o) +
        slack C (j.σ.log.length + 1)) := by
    by_cases c : ∃ l, j.T (pts u.2 l) ≠ none
    · rw [ind_pos c]; exact (one _).trans (le_self_add.trans le_self_add)
    by_cases c' : ∃ l, take 48 (o l) ∈ S
    · rw [ind_pos c']; exact (one _).trans (le_add_self.trans le_self_add)
    have free : ∀ l, j.T (pts u.2 l) = none := by simpa using c
    have len : mu.length = 64 := by rw [hmu, mu_eq]; exact Shared.Gauss.Core.length_muOf ..
    have old {a} (ha : a ∈ j.l) : a ≠ (no, k) := fun e => out (e ▸ ha)
    have owns {y a i} (e : (j' o u).own y = some (a, i)) : (a = (no, k) ∧ y = pts u.2 i) ∨ (j.own y = some (a, i) ∧ ∀ l, pts u.2 l ≠ y) := by
      by_cases d : ∃ l, pts u.2 l = y
      · obtain ⟨l, rfl⟩ := d
        cases (owning_at (inj _) l).symm.trans e; exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨(dif_neg d).symm.trans e, not_exists.1 d⟩
    have I' : (j' o u).Inv g C := by
      refine ⟨I.fine, ⟨I.sound.key, fun y hy => ?_, ?_, hn⟩, List.nodup_cons.2 ⟨out, I.nodup⟩, congrArg (· + 1) I.len, fun a ha' => ?_,
        fun a ha' x hx => ?_, fun y a i e => ?_, fun a ha' i e => ?_, fun y y' ⟨a, i⟩ e e' => ?_, fun a ha' a' ha'' n i i' e => ?_⟩
      · rcases write_ne hy with e | ⟨l, rfl⟩
        · obtain ⟨n, hn, e⟩ := I.sound.written y e; exact ⟨n, List.mem_cons_of_mem _ hn, e⟩
        · exact ⟨mu, List.mem_cons_self, len, _, rfl⟩
      · refine (Set.encard_le_encard (t := {x | j.T x ≠ none} ∪ Set.range (pts u.2)) fun x hx => write_ne hx).trans
          ((Set.encard_union_le ..).trans ?_)
        have : (Set.range (pts u.2)).encard ≤ 16 := by rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
        refine (add_le_add I.sound.few this).trans (le_of_eq ?_)
        simp only [j', opened, List.length_cons]; push_cast; ring
      · rcases List.mem_cons.1 ha' with rfl | ha'
        · refine ⟨?_, (attempt_set ..).trans (by rw [ha, Option.map_some, if_pos rfl]), ?_⟩
          simp only [j', update_self]
          exact ⟨rfl, fun q => by simpa only [picked, first_eq, Option.isSome_map] using q⟩
        · obtain ⟨x, hx, f⟩ := I.inside a ha'
          refine ⟨x, (attempt_set ..).trans (by rw [hx, Option.map_some, if_neg (old ha')]), ?_⟩
          simp only [j', update_of_ne (old ha')]
          revert f; cases x.stage <;> try exact id
          exact fun ⟨z, b, f⟩ => ⟨z, b, by simpa only [update_of_ne (old ha')] using f⟩
      · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ((attempt_set ..).symm.trans hx)
        rw [if_neg fun e : a = (no, k) => ha' (e ▸ List.mem_cons_self)]
        exact I.outside a (fun e => ha' (List.mem_cons_of_mem _ e)) z hz
      · rcases owns e with ⟨rfl, rfl⟩ | ⟨e, off⟩
        · simp only [j', update_self]
          refine ⟨List.mem_cons_self, write_at (inj _) .., mu, _, len, rfl, fun d hd => ?_⟩
          obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd; rfl
        · obtain ⟨b, c, d⟩ := I.owned y a i e
          simp only [j', update_of_ne (old b)]
          exact ⟨List.mem_cons_of_mem _ b, (write_off off _).trans c, d⟩
      · rcases List.mem_cons.1 ha' with rfl | ha'
        · simp only [j', update_self] at e ⊢
          exact ⟨_, by rw [e]; rfl, rfl⟩
        · simp only [j', update_of_ne (old ha')] at e ⊢
          exact I.entry a ha' i e
      · rcases owns e with ⟨rfl, rfl⟩ | ⟨e, -⟩ <;> rcases owns e' with ⟨c, rfl⟩ | ⟨e', -⟩
        exacts [rfl, (new _ _ e').elim, (new _ _ (c ▸ e)).elim, I.once _ _ _ e e']
      · rcases List.mem_cons.1 ha' with rfl | ha' <;> rcases List.mem_cons.1 ha'' with rfl | ha''
        · exact n rfl
        · simp only [j', update_self, update_of_ne (old ha'')] at e; exact c' ⟨i, a', ha'', i', e⟩
        · simp only [j', update_self, update_of_ne (old ha')] at e; exact c' ⟨i', a, ha', i, e.symm⟩
        · simp only [j', update_of_ne (old ha'), update_of_ne (old ha'')] at e; exact I.apart a ha' a' ha'' n i i' e
    refine le_add_left ((H _ _ I').trans_eq (congrArg (fun z => factor C (j.σ.log.length + 1) * z + slack C (j.σ.log.length + 1)) ?_))
    rw [mean_right, mean_draws_cons, show (j' o u).law = update j.law (no, k) (hidden (joint no.2)) from rfl, update_self, draws_update _ out,
      mean_comm]
    refine mean_congr _ fun W hW => ?_
    have off : W (no, k) = blankHidden := draws_off out W hW
    have up (l) : j.upper g W (pts u.2 l) = none := by simp only [Ghost.upper, free, ite_self]
    have hit (o' l) : H₁ W u.2 o' (pts u.2 l) = o' l := by simp [H₁, seenH, laid, up, write_at (inj _)]
    have ball (o') : balls (H₁ W u.2 o') = balls H₀ := (balls_congr fun s => by
      rw [← I.seen W]
      simp only [H₁, seenH, laid]
      rw [write_off (x := pts u.2) fun i => point_ne pk.A mu _ i _]).trans b₀
    have st (x : Hidden) : zero (fun a => (update W (no, k) x a).1) (j' o u).σ = opened (zero (fun a => (W a).1) j.σ) no k
        (blank (update (fun a => (W a).1) (no, k) x.1) (no, k) { τ with y := (modq u.1.1, modq u.1.2) }) m mu (picked H₀ pk.A (rounded u.2 r p) o) := by
      rw [show (fun a => (update W (no, k) x a).1) = update (fun a => (W a).1) (no, k) x.1 from comp_update Prod.fst W (no, k) x]
      exact congrArg (fun σ : State => { σ with log := (m, mu) :: j.σ.log }) ((zero_set x.1).trans (congrArg _ (blank_stage ..)))
    have dd (x : Hidden) (l) : dead g (j' o u).own (j' o u).vals (update W (no, k) x) (pts u.2 l) =
        if x.1.2 ∧ (marks H₀ x.2.1 o x.2.2 l).isSome then some ((swap H₀ x.2.1 (o, x.2.2)).2 l) else none := by
      simp only [dead, j', owning_at (inj _), Option.bind_some, update_self, hH]
    have upper (x : Hidden) : (j' o u).upper g (update W (no, k) x) =
        if x.1.2 then put (j.upper g W) (pts u.2) (marks H₀ x.2.1 o x.2.2) else j.upper g W := by
      funext y
      by_cases d : ∃ l, pts u.2 l = y
      · obtain ⟨l, rfl⟩ := d
        have v := marks_value (H := H₀) x.2.1 o x.2.2 l
        rw [Ghost.upper, dd, show (j' o u).T (pts u.2 l) = some (o l) from write_at (inj u.2) o l]
        cases x.1.2
        · simp [up]
        · rw [if_pos rfl, put_at (inj _), up]
          revert v; cases marks H₀ x.2.1 o x.2.2 l <;> simp
      · rw [Ghost.upper, show dead g (j' o u).own (j' o u).vals _ y = _ from dead_off new d,
          show (j' o u).T y = _ from write_off (not_exists.1 d) o]
        cases x.1.2
        exacts [rfl, (put_off (T := j.upper g W) (not_exists.1 d) _).symm]
    have lower (x : Hidden) : (j' o u).lower g (update W (no, k) x) =
        (j.lower g W).write (pts u.2) (if x.1.2 then (swap H₀ x.2.1 (o, x.2.2)).2 else o) := by
      funext y
      by_cases d : ∃ l, pts u.2 l = y
      · obtain ⟨l, rfl⟩ := d
        have v := marks_value (H := H₀) x.2.1 o x.2.2 l
        rw [Ghost.lower, dd, show (j' o u).T (pts u.2 l) = some (o l) from write_at (inj u.2) o l, write_at (inj _)]
        cases x.1.2
        · simp
        · revert v; cases marks H₀ x.2.1 o x.2.2 l <;> simp
      · rw [Ghost.lower, show dead g (j' o u).own (j' o u).vals _ y = _ from dead_off new d,
          show (j' o u).T y = _ from write_off (not_exists.1 d) o, write_off (not_exists.1 d)]; rfl
    simp only [hidden, mean_bind, mean_map, mean_unif_prod, Ghost.at, ← hg, st, upper, lower]
    refine congrArg _ (funext fun ⟨v, b⟩ => ?_)
    have fst (x : Hidden) : (fun a => (update W (no, k) x a).1) = update (fun a => (W a).1) (no, k) x.1 := comp_update Prod.fst W (no, k) x
    cases b
    · simp only [Bool.false_eq_true, if_false, fst, nay, put', hit, picked, ball, blank, update_self, off, blankHidden, mean_const]; rfl
    · simp only [if_true, fst, yes, put', hit, first_congr (ball _), blank, update_self, off, blankHidden, Bool.false_eq_true, if_false]
      refine congrArg _ (funext fun s => congrArg _ (funext fun v => ?_))
      rw [← picked_swap, (swap_facts _ _).2.2.2]; rfl
  rw [left, mean_right, funext right]
  refine (mean_mono _ fun o _ => mean_mono _ fun u _ => each o u).trans ?_
  have a : mean (unif Values) (fun o => mean (ν o) fun u => ind (∃ l, j.T (pts u.2 l) ≠ none) + ind (∃ l, take 48 (o l) ∈ S)) ≤
      .ofReal swapped * ((16 * C.attempts : ℕ) * .ofReal eCell) + 16 * ((16 * C.attempts : ℕ) / 2 ^ (8 * 48)) := by
    simp only [mean_add, mean_const]
    refine add_le_add (mean_le _ fun o _ => (drawn_le fine _ _ _ _ fun w => ind (∃ l, j.T (pts w l) ≠ none)).trans (mul_le_mul_right
      (points_rare _ _ _ _ _ _ (I.sound.few.trans (by exact_mod_cast Nat.mul_le_mul_left 16 hn.le))) _)) (values_rare S _ ?_)
    have sub : S ⊆ (fun c : Slot × Fin 16 => take 48 (j.vals c.1 c.2)) '' ((j.l.toFinset ×ˢ Finset.univ : Finset (Slot × Fin 16)) : Set _) := by
      rintro y ⟨a, ha, i, e⟩; exact ⟨(a, i), by simpa using ha, e.symm⟩
    refine (Set.encard_le_encard sub).trans ((Set.encard_image_le ..).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact_mod_cast Nat.mul_le_mul_left 16 ((List.toFinset_card_le _).trans (I.len.le.trans hn.le))
  have b : mean (unif Values) (fun o => mean (ν o) fun u => mean (draws blankHidden j.law j.l) fun W => mean (joint no.2) fun y =>
      if y.2 then mean (unif Bool) fun s => mean (unif Values) fun v => yes W y s (swap H₀ s (o, v)) u else nay W y u.2 o) ≤
      .ofReal swapped * mean (draws blankHidden j.law j.l) fun W => mean (joint no.2) fun y =>
        if y.2 then mean (unif Bool) fun s => mean (unif (Values × Values)) fun x => mean (ν x.1) (yes W y s x)
        else mean (unif _) fun w => mean (unif _) (nay W y w) := by
    simp only [mean_comm (ν _) (draws ..), mean_comm (unif Values) (draws ..), mean_comm (ν _) (joint _), mean_comm (unif Values) (joint _),
      ← mean_mul]
    refine mean_mono _ fun W _ => mean_mono _ fun y _ => ?_
    split_ifs
    · refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left' one_le_swapped)
      simp only [mean_comm (ν _) (unif Bool), mean_comm (unif Values) (unif Bool), mean_comm (ν _) (unif Values)]
      refine congrArg _ (funext fun s => ?_)
      rw [← mean_swap (H := H₀) s, mean_unif_prod]
      simp only [ν, drawn_swap]
    · rw [mean_comm (unif (Vec 6 Fq)), ← mean_mul]
      exact mean_mono _ fun o _ => drawn_le fine _ _ _ _ (nay W y · o)
  rw [mean_split, add_left_comm]
  refine add_le_add ((mul_le_mul_right b _).trans_eq ?_) ((add_le_add a le_rfl).trans_eq ?_)
  · rw [← mul_assoc, factor, factor, mul_assoc _ _ (ENNReal.ofReal swapped), ← pow_succ,
      show C.attempts - (j.σ.log.length + 1) + 1 = C.attempts - j.σ.log.length by omega]
  · rw [slack, slack, show C.attempts - j.σ.log.length = C.attempts - (j.σ.log.length + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul,
      add_comm]
theorem steps (x : Call) : Steps C G x := by
  cases x
  case commit => exact steps_commit C G _ _ _ _ _
  case test => exact steps_test C G _ _ _
  case release => exact steps_release C G _ _
  all_goals exact steps_other C G ⟨nofun, nofun, nofun⟩
end Moulin.IdealSigner.Strong
