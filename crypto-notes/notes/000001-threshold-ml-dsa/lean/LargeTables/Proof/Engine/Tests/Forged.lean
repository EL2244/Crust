import LargeTables.Proof.Engine.Tests.Waits
import LargeTables.Proof.Engine.Tests.Bump

/-! A sum with a MAC that was not sent holds with chance one over the number of MACs. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting Peeks
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ}

theorem entry_past (F : Facts C X z τ) {e} (he : e ∈ τ) {l q S} (w : e.1.who = some (l, q, S)) : ∃ p, z.past q.L.rid l = some p ∧ q.Le p :=
  let ⟨own, B, _⟩ := F.peeks e he l q S w; let ⟨p, a, b, c, _⟩ := B l q own; ⟨p, a, b, c⟩
/-- Two runs at one late step under one digest. -/
theorem same_late (F : Facts C X z τ) {j l c} {p q q' : Past G} (hp : z.past p.L.rid j = some p) (hq : z.past q.L.rid l = some q') (le : q.Le q')
    (a : p.L.taken = p.L.levels + c) (b : q.L.taken = q.L.levels + c) (e : q.L.now = p.L.now) :
    q.L.rid = p.L.rid ∧ q.L.taken = p.L.taken ∧ q'.digest (pubs p.L.prog p.L.taken) = p.digest (pubs p.L.prog p.L.taken) := by
  obtain ⟨n, st, -, h, ok, -⟩ := past_ok F hp
  obtain ⟨n', st', -, h', ok', r⟩ := past_ok F hq
  have e₁ : p.L.now = p.digest (pubs p.L.prog p.L.taken) := congrArg (·.L.now) ok.shape.1
  have e₂ : q.L.now = q'.digest (pubs q'.L.prog q.L.taken) := congrArg (·.L.now) le.2
  have := pubs_mono q'.L.prog le.1
  obtain ⟨i, same, -⟩ := F.views l n' q' st' j n p st _ _ h' h (by rw [ok'.shape.2.2.1, ok'.shape.2.1]; exact this)
    (by rw [ok.shape.2.2.1, ok.shape.2.1]) (e₂.symm.trans (e.trans e₁))
  have one := F.one _ j l p q' hp (by rw [← same, r]; exact hq)
  refine ⟨r.symm.trans same, ?_, by rw [← i, ← e₂, e, e₁, i]⟩
  rw [a, b, le.levels]; simp only [Live.levels, one]
theorem same_mac (F : Facts C X z τ) {j l u} {p q q' : Past G} (hp : z.past p.L.rid j = some p) (hq : z.past q.L.rid l = some q') (le : q.Le q')
    (a : Reads p.L u) (b : Reads q.L u) (d : 2 ≤ p.L.prog.depth) (e : lab q.L u = lab p.L u) :
    q.L.rid = p.L.rid ∧ q.L.taken = p.L.taken ∧ q'.digest (pubs p.L.prog p.L.taken) = p.digest (pubs p.L.prog p.L.taken) := by
  have early (h : p.L.taken ≤ 1) (r : q.L.rid = p.L.rid) : q'.digest (pubs p.L.prog p.L.taken) = p.digest (pubs p.L.prog p.L.taken) := by
    rw [show pubs p.L.prog p.L.taken = 0 by unfold pubs; split_ifs <;> omega]
    exact le.rid.symm.trans r
  rcases a with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;> simp only [Reads, Fin.reduceEq, false_and, true_and, false_or, or_false] at b
  · exact ⟨e, b.trans a.symm, early (by omega) e⟩
  · exact ⟨e, b.trans a.symm, early (by omega) e⟩
  · exact same_late (c := 0) F hp hq le a b e
/-- The answer of a message is what the run has said. -/
theorem said_of_entry (F : Facts C X z τ) (W : Waits z τ) {l q S m} (he : ⟨.send l q S, m⟩ ∈ τ) :
    ∃ n, z.run q.L.rid l = some n ∧ (z.said l n)[q.L.taken]? = some m := by
  obtain ⟨p, hp, le⟩ := entry_past F he rfl
  obtain ⟨n, st, r, h, ok, -⟩ := past_ok F hp
  have := W.send _ _ _ _ he; have := le.1; have := le.levels; have := ok.shape.2.2.2.2.1
  have lt : q.L.taken < (z.said l n).length := by rw [ok.said]; omega
  obtain ⟨S', he'⟩ := F.sends l n p st _ _ h (List.getElem?_eq_getElem lt)
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem he
  obtain ⟨i', hi', ei'⟩ := List.getElem_of_mem he'
  have := F.once ⟨i, hi⟩ ⟨i', hi'⟩ l q S (p.upto q.L.taken) S' le.rid rfl (.inl ⟨congrArg Sigma.fst ei, congrArg Sigma.fst ei'⟩)
  cases this
  have e := ei.symm.trans ei'
  exact ⟨n, r, by rw [List.getElem?_eq_getElem lt]; exact congrArg some (eq_of_heq (Sigma.mk.inj e).2).symm⟩

theorem weight_rest {ω ω' : Omega G} (h : ∀ k, Rest (Table.mix C C' ω.1 k) (Table.mix C C' ω'.1 k)) (r : ω.2 = ω'.2)
    (hs : ∀ j p S m, ⟨.send j p S, m⟩ ∈ τ → p.L.message (S.table C C' ω.1) j = p.L.message (S.table C C' ω'.1) j ∨
      (m ≠ message C C' false true ω j p S ∧ m ≠ message C C' false true ω' j p S))
    (ht : ∀ j p S e b, ⟨.test j p S e, b⟩ ∈ τ → Tests p.L (S.table C C' ω.1) j e = Tests p.L (S.table C C' ω'.1) j e) :
    (world C C' false true).weight ω τ = (world C C' false true).weight ω' τ := by
  refine World.weight_congr _ _ _ _ fun ⟨q, a⟩ hx => ?_
  cases q with
  | send j p S =>
    rcases hs j p S a hx with e | ⟨e, e'⟩
    · exact congrArg (· a) (answer_rest h r (.send j p S) (fun _ _ _ x => by cases x; exact e) fun _ _ _ _ x => by cases x)
    · exact (PMF.pure_apply_of_ne _ _ e).trans (PMF.pure_apply_of_ne _ _ e').symm
  | test j p S e => exact congrArg (· a) (answer_rest h r (.test j p S e) (fun _ _ _ x => by cases x) fun _ _ _ _ x => by cases x; exact ht _ _ _ _ a hx)
  | first P S y => exact congrArg (· a) (answer_rest h r (.first P S y) (fun _ _ _ x => by cases x) fun _ _ _ _ x => by cases x)
  | result j p S m => exact congrArg (· a) (answer_rest h r (.result j p S m) (fun _ _ _ x => by cases x) fun _ _ _ _ x => by cases x)
theorem send_le (F : Facts C X z τ) (W : Waits z τ) {l q S m} (he : ⟨.send l q S, m⟩ ∈ τ) : q.L.taken ≤ q.L.levels + 3 := by
  obtain ⟨q', hq, le⟩ := entry_past F he rfl
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok F hq
  have := W.send _ _ _ _ he; have := le.1; have := le.levels; have := ok.shape.2.2.2.2.1
  omega

section
variable (F : Facts C X z τ) (W : Waits z τ) {j n p e} (run : z.runs j n = some (p, .live)) {l : G.H} (hl : l ∉ C) (ne : l ≠ j) {sum : G.Mac}
include F W run hl ne
theorem mac_case (d : 2 ≤ p.L.prog.depth) {u} (rd : Reads p.L u)
    (unsent : ¬ ∃ p' ∈ z.past p.L.rid l, p.L.taken ≤ p'.L.taken ∧ p'.digest (pubs p.L.prog p.L.taken) = p.digest (pubs p.L.prog p.L.taken))
    (dep : ∀ T, Tests p.L T j e → sum = ∑ l ∈ univ.erase j, T.mac u (lab p.L u) l j) :
    (world C C' false true).mass (fun ω => ind (Tests p.L ((z.snap p).table C C' ω.1) j e)) τ ≤ 1 / Fintype.card G.Mac * (world C C' false true).mass 1 τ := by
  have hp := past_of_run F run
  have hK : l ∉ C ∧ j ∉ C := ⟨hl, (F.runs _ _ _ _ run).honest⟩
  set K : Fin 3 × G.Dg × G.H × G.H := (u, lab p.L u, l, j) with eK
  have rest (a) (t k : G.Table) : Rest (Table.mix C C' (bumpMac K a t) k) (Table.mix C C' t k) := ⟨rfl, rfl, rfl, rfl⟩
  refine mass_le_of_maps _ τ (fun a ω => (bumpMac K a ω.1, ω.2)) (fun a ω ω' h => Prod.ext (bumpMac_inj K a (congrArg Prod.fst h)) (Prod.ext_iff.1 h).2)
    _ (fun a ω => ind (Tests p.L ((z.snap p).table C C' (bumpMac K a ω.1)) j e)) (fun a ω => le_of_eq ?_) fun ω => mean_one_le fun a b ha hb => ?_
  · congr 1
    refine weight_rest (rest a ω.1) rfl (fun l' q S m hx => .inl ?_) fun j' q S e' b hx => ?_
    · obtain ⟨q', hq, le⟩ := entry_past F hx rfl
      refine (rest a ω.1 _).message (send_le F W hx) (fun u' r => funext fun j' => ?_) fun _ _ _ => rfl
      rw [mix_bumpMac (K := K) hK]
      refine (congrArg (_ + ·) (if_neg fun x => ?_)).trans (add_zero _)
      simp only [eK, Prod.mk.injEq] at x
      obtain ⟨rfl, x, rfl, -⟩ := x
      obtain ⟨h1, h2, h3⟩ := same_mac F hp hq le rd r d x
      exact unsent ⟨q', h1 ▸ hq, h2 ▸ le.1, h3⟩
    · obtain ⟨q', hq, le⟩ := entry_past F hx rfl
      refine (rest a ω.1 _).tests (W.test _ _ _ _ _ hx).1 (fun u' r l' => ?_) fun _ _ _ _ => rfl
      rw [mix_bumpMac (K := K) hK]
      refine (congrArg (_ + ·) (if_neg fun x => ?_)).trans (add_zero _)
      simp only [eK, Prod.mk.injEq] at x
      obtain ⟨rfl, x, -, rfl⟩ := x
      obtain ⟨h1, h2, -⟩ := same_mac F hp hq le rd r d x
      exact ((W.test _ _ _ _ _ hx).2 n p run h1).ne h2
  · have h1 := dep _ ha; have h2 := dep _ hb
    simp only [Snap.table, mix_bumpMac (K := K) hK] at h1 h2
    simp only [bumpMac, sum_add_distrib, eK, Prod.mk.injEq, true_and, and_true, sum_ite_eq', mem_erase, ne,
      mem_univ, ne_eq, not_false_eq_true, if_true] at h1 h2
    exact add_left_cancel (h1.symm.trans h2)
theorem list_case {u} (rd : ReadsList p.L u) (y : G.H → G.Ver)
    (unsent : ¬ ((∃ p' ∈ z.past p.L.rid l, p.L.taken ≤ p'.L.taken ∧ p'.digest (pubs p.L.prog p.L.taken) = p.digest (pubs p.L.prog p.L.taken)) ∧
      z.listed p.L.rid l p.L.taken = some (y l)))
    (dep : ∀ T, Tests p.L T j e → sum = ∑ l ∈ univ.erase j, T.list u p.L.now l j (y l)) :
    (world C C' false true).mass (fun ω => ind (Tests p.L ((z.snap p).table C C' ω.1) j e)) τ ≤ 1 / Fintype.card G.Mac * (world C C' false true).mass 1 τ := by
  have hp := past_of_run F run
  have hK : l ∉ C ∧ j ∉ C := ⟨hl, (F.runs _ _ _ _ run).honest⟩
  set K : Bool × G.Dg × G.H × G.H × G.Ver := (u, p.L.now, l, j, y l) with eK
  have rest (a) (t k : G.Table) : Rest (Table.mix C C' (bumpList K a t) k) (Table.mix C C' t k) := ⟨rfl, rfl, rfl, rfl⟩
  refine mass_le_of_maps _ τ (fun a ω => (bumpList K a ω.1, ω.2)) (fun a ω ω' h => Prod.ext (bumpList_inj K a (congrArg Prod.fst h)) (Prod.ext_iff.1 h).2)
    _ (fun a ω => ind (Tests p.L ((z.snap p).table C C' (bumpList K a ω.1)) j e)) (fun a ω => le_of_eq ?_) fun ω => mean_one_le fun a b ha hb => ?_
  · congr 1
    refine weight_rest (rest a ω.1) rfl (fun l' q S m hx => ?_) fun j' q S e' b hx => ?_
    · obtain ⟨q', hq, le⟩ := entry_past F hx rfl
      by_cases touch : l' = l ∧ ReadsList q.L u ∧ q.L.now = p.L.now ∧ q.L.listed (S.table C C' ω.1) l' u = y l
      · obtain ⟨rfl, r, now, pt⟩ := touch
        obtain ⟨h1, h2, h3⟩ := same_late F hp hq le rd r now
        obtain ⟨n', run', said⟩ := said_of_entry F W hx
        have key (ω' : Omega G) (pt' : q.L.listed (S.table C C' ω'.1) l' u = y l') : m ≠ message C C' false true ω' l' q S := fun x => by
          refine unsent ⟨⟨q', h1 ▸ hq, h2 ▸ le.1, h3⟩, ?_⟩
          simp only [Pub.listed, ← h1, ← h2, run', Option.bind_some, said]
          rw [x, message_plain (by cases u <;> simp only [ReadsList] at r <;> simp [r]), ← pt']
          cases u
          · rw [message_form (L := q.as C' false l') r]; rfl
          · rw [message_last (L := q.as C' false l') r.ge]; rfl
        exact .inr ⟨key _ (((rest a ω.1 _).listed u).trans pt), key ω pt⟩
      refine .inl ((rest a ω.1 _).message (send_le F W hx) (fun _ _ => rfl) fun u' r j' => ?_)
      rw [mix_bumpList (K := K) hK]
      refine (congrArg (_ + ·) (if_neg fun x => ?_)).trans (add_zero _)
      simp only [eK, Prod.mk.injEq] at x
      obtain ⟨rfl, x, rfl, -, x'⟩ := x
      exact touch ⟨rfl, r, x, x'⟩
    · obtain ⟨q', hq, le⟩ := entry_past F hx rfl
      refine (rest a ω.1 _).tests (W.test _ _ _ _ _ hx).1 (fun _ _ _ => rfl) fun u' r l' pt => ?_
      rw [mix_bumpList (K := K) hK]
      refine (congrArg (_ + ·) (if_neg fun x => ?_)).trans (add_zero _)
      simp only [eK, Prod.mk.injEq] at x
      obtain ⟨rfl, x, -, rfl, -⟩ := x
      obtain ⟨h1, h2, -⟩ := same_late F hp hq le rd r x
      exact ((W.test _ _ _ _ _ hx).2 n p run h1).ne h2
  · have h1 := dep _ ha; have h2 := dep _ hb
    simp only [Snap.table, mix_bumpList (K := K) hK] at h1 h2
    have one (a : G.Mac) : ∑ x ∈ univ.erase j, (if (u, p.L.now, x, j, y x) = K then a else 0) = a := by
      refine (sum_eq_single l (fun x _ h => if_neg fun e => h ?_) (fun h => absurd (by simp [ne]) h)).trans (if_pos rfl)
      simp only [eK, Prod.mk.injEq] at e; exact e.2.2.1
    simp only [bumpList, sum_add_distrib, one] at h1 h2
    exact add_left_cancel (h1.symm.trans h2)
end

theorem forging_mass (hF : StepFacts) (g : Given G C C' X η) (q : Peek G) : (world C C' false true).mass
    (fun ω => mean (answer C C' false true ω q) fun r => ind (Forging C C' X τ q r)) τ ≤ isTest q * (1 / Fintype.card G.Mac) * (world C C' false true).mass 1 τ := by
  have none (h : ∀ r, ¬ Forging C C' X τ q r) : (world C C' false true).mass
      (fun ω => mean (answer C C' false true ω q) fun r => ind (Forging C C' X τ q r)) τ ≤ isTest q * (1 / Fintype.card G.Mac) * (world C C' false true).mass 1 τ := by
    simp only [ind_neg (h _), mean_const, World.mass_zero, zero_le]
  cases q with
  | test j p S e =>
    by_cases ex : ∃ z n, Reach C C' X z τ ∧ z.Good ∧ z.runs j n = some (p, .live) ∧ S = z.snap p ∧ Due p.L j e ∧ z.Forges C j p e
    swap
    · exact none fun _ h => ex h.2
    obtain ⟨z, n, reach, good, run, rfl, due, forges⟩ := ex
    have F := hF G C C' X η g z τ reach good.1
    have W := waits hF g reach good.1
    have d := (good_of g F (past_of_run F run)).depth
    have lv : p.L.levels = p.L.prog.depth + 1 + p.L.prog.height := rfl
    rw [show isTest (.test j p (z.snap p) e) = 1 from rfl, one_mul]
    refine le_trans (World.mass_mono _ (φ' := fun ω => ind (Tests p.L ((z.snap p).table C C' ω.1) j e)) fun ω _ => ?_) ?_
    · simp only [answer, mean_pure']; exact ind_mono fun h => h.1
    cases e with
    | slices sum y =>
      obtain ⟨le, h⟩ := forges
      simp only [Snap.Others, not_forall] at h
      obtain ⟨l, hl, ne, h⟩ := h
      have pb : pubs p.L.prog p.L.taken = 0 := by unfold pubs; split_ifs <;> omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with t | t
      · exact mac_case F W run hl ne d (u := 0) (.inl ⟨rfl, t⟩) (pb ▸ h) fun T x => x 0 (by simp [t]) (by omega)
      · exact mac_case F W run hl ne d (u := 1) (.inr (.inl ⟨rfl, t⟩)) (pb ▸ h) fun T x => x 1 (by simp [t]) (by omega)
    | echo sum =>
      simp only [Pub.Forges, Snap.Others, not_forall] at forges
      obtain ⟨l, hl, ne, h⟩ := forges
      have t : p.L.taken = p.L.levels := due
      exact mac_case F W run hl ne d (u := 2) (.inr (.inr ⟨rfl, t⟩)) (by rw [t, lv, pubs_levels]; exact h) fun T x => x
    | form sum y o =>
      have t : p.L.taken = p.L.levels + 1 := due
      have : ∃ l ∉ C, l ≠ j ∧ ¬ ((∃ p' ∈ z.past p.L.rid l, p.L.levels + 1 ≤ p'.L.taken ∧ p'.digest (p.L.prog.height + 1) = p.digest (p.L.prog.height + 1)) ∧
          z.listed p.L.rid l (p.L.levels + 1) = some (p.L.computed G.f' y l)) := by
        by_contra c; push Not at c
        exact forges ⟨fun l a b => (c l a b).1, fun l a b => (c l a b).2⟩
      obtain ⟨l, hl, ne, h⟩ := this
      exact list_case F W run hl ne (u := false) t _ (by rw [t, lv, pubs_one]; exact h) fun T x => x.2
    | last sum y =>
      have t : p.L.taken = p.L.levels + 3 := due.1
      have : ∃ l ∉ C, l ≠ j ∧ ¬ ((∃ p' ∈ z.past p.L.rid l, p.L.levels + 3 ≤ p'.L.taken ∧ p'.digest (p.L.prog.height + 3) = p.digest (p.L.prog.height + 3)) ∧
          z.listed p.L.rid l (p.L.levels + 3) = some (p.L.computed G.f y l)) := by
        by_contra c; push Not at c
        exact forges ⟨fun l a b => (c l a b).1, fun l a b => (c l a b).2⟩
      obtain ⟨l, hl, ne, h⟩ := this
      exact list_case F W run hl ne (u := true) t _ (by rw [t, lv, pubs_three]; exact h) fun T x => x.2
    | _ => exact forges.elim
  | _ => exact none fun _ h => h

theorem stepForged (hF : StepFacts) : StepForged := by
  intro G C C' X η g α A N hN
  refine (avg_mono A (φ' := fun _ _ _ τ => ind (Hit (Forging C C' X) τ)) fun _ _ _ _ r _ => ind_mono (forging r)).trans ?_
  refine (avg_hit_le A (fun _ => Forging C C' X) (fun _ q => isTest q * (1 / Fintype.card G.Mac)) fun τ q _ => forging_mass hF g q).trans ?_
  refine mean_le _ fun r hr => ?_
  have := ((world C C' false true).mem_run (tests_le (C := C) (C' := C') (X := X) A hN.2.1 {} []) r hr).1
  rw [total_nil, zero_add] at this
  refine (total_mul (fun _ => isTest) _ _).trans_le ?_
  beta_reduce
  rw [div_eq_mul_inv (N.steps : ℝ≥0∞), one_div]
  gcongr

end LargeTables.Engine.Tests
