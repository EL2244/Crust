import Ml87.Glaze.Joined.Proof.Early.Relay
import Ml87.Glaze.Joined.Proof.Early.Tie
-- A copy of `Glaze.Joined.Proof.Early.Sync` at the constants of ML-DSA-87.
/-! # The calls of the network, and the relay for the early session -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Function Classical
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

def lateNet : (x : Late.Net Γ) → (Sid → Option (Late Γ)) → PMF (x.Reply × (Sid → Option (Late Γ))) := (late Γ).net (· ∈ C)
theorem net_make (id S B last z) : lateNet C (.make id S B last) z = .pure ((), if z id = none ∧ Makes (· ∈ C) S B last then update z id (some { set := S, order := B, last }) else z) := rfl
theorem net_admit (id A z) : lateNet C (.admit id A) z = .pure ((), update z id ((z id).map fun p => { p with admitted := p.admitted ∪ A })) := rfl
theorem net_look (id z) : lateNet C (.look id) z = .pure ((z id).map fun p => { p with shares := none }, z) := rfl
theorem net_name (id due z) : lateNet C (.name id due) z = .pure ((), update z id ((z id).map fun p => if ∃ l ∈ p.set, l ∉ C ∧ l ∉ p.sealed then { p with due := some due } else p)) := by
  unfold lateNet; dsimp only; congr!
/-! ## A new pool -/
def makeAt (T : Finset (Party Γ.ρ)) (B : Order Γ) (last : Party Γ.ρ) (named : ℕ → Party Γ.ρ → Quartet) (y : Right Γ) : Right Γ := if y.1 = none ∧ Makes (· ∈ C) T B last then
  (some { set := T, order := B, last, named }, (((if y.2 = none then some { set := T, order := B, last } else y.2).map fun p : Late Γ => { p with admitted := p.admitted ∪ T }).map
    fun p : Late Γ => if ∃ l ∈ p.set, l ∉ C ∧ l ∉ p.sealed then { p with due := some fun g => named g last + ∑ l ∈ T ∩ C, named g l } else p)) else y
variable {C}
theorem make_right (id T B last named) (y : (Sid → Option (Drawn Γ)) × (Sid → Option (Late Γ))) :
    ((lawWith (lateNet C) ((delaying C).net (.inl (id, T, B, last, named)) y.1) y.2).map fun r => (r.1.1, r.1.2, r.2)) =
      .pure ((), unsplit C (update (split C y) id (makeAt C T B last named (split C y id)))) := by
  rw [unsplit_put, makeAt]
  by_cases c : y.1 id = none ∧ Makes (· ∈ C) T B last
  · rw [if_pos (show (split C y id).1 = none ∧ _ from c)]
    refine (congrArg (fun p => PMF.map _ (lawWith (lateNet C) p y.2)) (if_pos c)).trans ?_
    erw [lawWith_call_seq, net_make, PMF.pure_bind, lawWith_call_seq, net_admit, PMF.pure_bind, lawWith_call_seq, net_name, PMF.pure_bind, lawWith_pure, PMF.pure_map]
    by_cases e : y.2 id = none <;> simp only [e, c.2, and_true, if_true, if_false, update_self, update_idem, split] <;> congr!
  · rw [if_neg (show ¬ ((split C y id).1 = none ∧ _) from c)]
    refine (congrArg (fun p => PMF.map _ (lawWith (lateNet C) p y.2)) (if_neg c)).trans ?_
    simp only [split, update_eq_self]
    exact PMF.pure_map ..
theorem make_at {id T B last named y ν} (k : Tie C id y ν) : Mix (Tie C id) (ν.bind fun a => PMF.pure
    ((), if a.1 = none ∧ Makes (· ∈ C) T B last then some { set := T, order := B, last, named } else a.1, a.2)) (.pure ((), makeAt C T B last named y)) := by
  obtain ⟨rfl, rfl⟩ | ⟨d, l, wait, H, rfl, s, h, rfl⟩ := k
  · by_cases c : Makes (· ∈ C) T B last
    swap
    · simp only [makeAt, c, and_false, if_false]; exact empty rfl
    have ex : ∃ l ∈ T, l ∉ C ∧ l ∉ (∅ : Finset (Party Γ.ρ)) := ⟨last, c.2.2.1, c.2.2.2, notMem_empty _⟩
    simp only [makeAt, c, and_self, if_true, Option.map_some, if_pos ex, PMF.pure_bind, and_true]
    refine .of_eq ?_ rfl (.pure (.inr ⟨_, _, fun _ => [], _, rfl, ⟨rfl, rfl, rfl, c.2.2.1, c.2.2.2, empty_union _, rfl, nofun, nofun, nofun, fun _ h => (h rfl).elim, nofun, nofun,
      fun _ _ => rfl, fun _ _ => rfl, fun h => (h rfl).elim⟩, .inl ⟨rfl, rfl, rfl⟩, rfl⟩))
    rw [PMF.map_comp]
    refine (PMF.map_const ..).symm.trans (congrArg (PMF.map · _) (funext fun x => ?_))
    simp [build]
  · simp only [makeAt, reduceCtorEq, false_and, if_false]
    exact tied s h fun x _ => by simp [build]

/-! ## The calls that wait go through -/
variable (C) in
def finishAt (named : Party Γ.ρ → ℕ → Quartet) (o : Option (Late Γ)) : PMF (Option (Late Γ)) :=
  (do pure (← o, ← (← o).due, ← (← o).vouched (← o).last) : Option _).elim (pure o) fun (p, due, v) =>
    if p.shares = none ∧ ∀ l ∈ p.set, l ∉ C → p.vouched l = some v then (p.values v).map fun x => some { p with shares := some (p.dealt (· ∈ C) due named x) } else pure o
theorem finish_at (id named z) : lateNet C (.finish id named) z = (finishAt C named (z id)).map fun o => ((), update z id o) := by
  simp only [finishAt, lateNet]
  cases (do pure (← z id, ← (← z id).due, ← (← z id).vouched (← z id).last) : Option _) with
  | none => simp only [Option.elim_none, pure, PMF.pure_map, update_eq_self]
  | some y =>
    simp only [Option.elim_some]
    split
    · rw [PMF.map_comp]; rfl
    · simp only [pure, PMF.pure_map, update_eq_self]
variable (C) in
def syncAt (i : Party Γ.ρ) (y : Right Γ) : PMF (Option (List Four) × Right Γ) :=
  (do pure (← y.1, ← (← y.2).opened i, (← y.2).vouched i) : Option _).elim (pure (none, y)) fun (p, (_, lam), v) =>
    (if i = p.last ∧ p.links = none then (Common.unif (Fin p.order.quartets → Four)).map (some ∘ padWith 0) else pure p.links).bind fun links =>
      let p : Drawn Γ := { p with links, vouched := update p.vouched i v }
      (if Done C p then finishAt C (fun l g => p.named g l) y.2 else pure y.2).map fun o =>
        (some ((List.range p.order.quartets).map fun g => if i = p.last then links.getD 0 g else linkOf lam (p.named g i).1 (p.named g i).2), some p, o)
theorem sync_right (id i) (y : (Sid → Option (Drawn Γ)) × (Sid → Option (Late Γ))) :
    ((lawWith (lateNet C) ((delaying C).net (.inr (id, i)) y.1) y.2).map fun r => (r.1.1, r.1.2, r.2)) =
      (syncAt C i (split C y id)).map fun r => (r.1, unsplit C (update (split C y) id r.2)) := by
  simp only [unsplit_put, delaying, syncAt, split, lawWith_call_seq, net_look, PMF.pure_bind]
  have still : PMF.map (fun r : (Option (List Four) × _) × _ => (r.1.1, r.1.2, r.2)) (lawWith (lateNet C) (pure (none, y.1)) y.2) =
      PMF.map (fun r : Option (List Four) × Right Γ => (r.1, update y.1 id r.2.1, update y.2 id r.2.2)) (pure (none, y.1 id, y.2 id)) := by
    simp only [lawWith, pure, PMF.pure_map, update_eq_self]
  cases e₁ : y.1 id with
  | none => rw [e₁] at still; exact still
  | some p =>
  cases e₂ : y.2 id with
  | none => rw [e₁, e₂] at still; exact still
  | some l =>
  rw [e₁, e₂] at still
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases e₃ : l.opened i with
  | none => exact still
  | some o =>
  simp only [Option.bind_some, Option.elim_some]
  have tail (links : Option (ℕ → Four)) (d : Drawn Γ) (a : Option (List Four)) {k : Decidable (∃ v ∈ d.vouched d.last, d.Passes C v)} :
      PMF.map (fun r : (Option (List Four) × _) × _ => (r.1.1, r.1.2, r.2)) (lawWith (lateNet C) (@ite _ _ k (call (R := Late.Net.Reply) (.finish id fun l g => d.named g l) >>= fun _ =>
        pure (a, update y.1 id (some d))) (pure (a, update y.1 id (some d)))) y.2) = PMF.map (fun r : Option (List Four) × Right Γ => (r.1, update y.1 id r.2.1, update y.2 id r.2.2))
        ((if Done C d then finishAt C (fun l g => d.named g l) (some l) else pure (some l)).map fun o => (a, some d, o)) := by
    by_cases c : Done C d
    · rw [if_pos c, if_pos (show ∃ v ∈ _, _ from c), lawWith_call_seq, finish_at, e₂]
      simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def, lawWith_pure, PMF.pure_map]; rfl
    · rw [if_neg c, if_neg (show ¬ ∃ v ∈ _, _ from c)]
      simp only [lawWith, pure, PMF.pure_map, ← e₂, update_eq_self]
  by_cases c : i = p.last ∧ p.links = none
  · simp only [if_pos c, lawWith_seq, lawWith_map, lawWith_sample, PMF.bind_map, PMF.map_bind, comp_def]
    refine congrArg _ (funext fun u => ?_)
    convert tail (some (padWith 0 u)) { p with links := some (padWith 0 u), vouched := update p.vouched i (l.vouched i) } _ using 1
  · simp only [if_neg c, pure_bind]
    erw [PMF.pure_bind]
    convert tail p.links { p with vouched := update p.vouched i (l.vouched i) } _ using 1
/-- The late session finishes on the values that fit the links. -/
theorem finish_given {id d l wait u lam} (s : Sane C id d l wait) (hu : d.links = some u) (hl : (l.opened d.last).map (·.2) = some lam) (dn : Done C d) (e : l.shares = none) :
    finishAt C (fun j g => d.named g j) (some l) = (givenLinks d.order lam (u + namedLinks d lam)).map fun x => some { l with shares := some (d.share x) } := by
  obtain ⟨v, hv, all, u', hu', links⟩ := dn
  cases hu.symm.trans hu'
  have lv := s.prefix s.good hv
  obtain rfl : v.lam = lam := Option.some.inj ((s.vouched _ v lv).symm.trans hl)
  have q : (do pure (← some l, ← (← some l).due, ← (← some l).vouched (← some l).last) : Option _) = some (l, fun g => d.named g d.last + ∑ j ∈ d.set ∩ C, d.named g j, v) := by
    simp only [Option.bind_eq_bind, Option.bind_some, s.due, s.last, lv, Option.pure_def]
  rw [finishAt, q, Option.elim_some]
  dsimp only
  rw [if_pos ⟨e, fun j m c => s.prefix c (all j (s.set ▸ m) c)⟩]
  have vals : l.values v = givenLinks d.order v.lam (u + namedLinks d v.lam) := by
    rw [Late.values, givenLinks, s.order]
    refine congrArg _ (congrArg _ (funext fun g => ?_))
    rw [links, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range g.2]; rfl
  rw [vals]
  refine congrArg (PMF.map · _) (funext fun x => congrArg (fun z => some { l with shares := some z }) (funext₂ fun j g => ?_))
  simp only [Late.dealt, Coins.share, s.last, s.set]
  split
  · next c =>
    subst c
    rw [sub_sub, ← add_sum_erase _ _ s.mem, ← sum_filter_add_sum_filter_not (d.set.erase d.last) (· ∈ C), add_assoc]
    congr 4
    ext j; simp only [mem_inter, mem_filter, mem_erase]
    exact ⟨fun m => ⟨⟨fun q => s.good (q ▸ m.2), m.1⟩, m.2⟩, fun m => ⟨m.1.2, m.2⟩⟩
  · rfl
theorem finish_done {named} {l : Late Γ} (e : l.shares ≠ none) : finishAt C named (some l) = pure (some l) := by
  unfold finishAt
  cases q : (do pure (← some l, ← (← some l).due, ← (← some l).vouched (← some l).last) : Option _) with
  | none => rfl
  | some y =>
    obtain rfl : l = y.1 := by simp [Option.bind_eq_some_iff] at q; obtain ⟨_, _, _, _, rfl⟩ := q; rfl
    exact if_neg fun c => e c.1
theorem sync_at {id i y ν} (k : Tie C id y ν) : Mix (Tie C id) (ν.bind fun a => PMF.pure ((a.2 i).links,
    a.1.map fun p => { p with vouched := update p.vouched i (after (a.2 i).waiting (p.vouched i)) }, update a.2 i { a.2 i with waiting := [] })) (syncAt C i y) := by
  obtain ⟨rfl, rfl⟩ | ⟨d, l, wait, H, rfl, s, h, rfl⟩ := k
  · exact empty (by simp [Memo.links])
  have clear {d' : Drawn Γ} (e : d'.vouched = update d.vouched i (l.vouched i) ∨ i ∈ C ∧ d'.vouched = d.vouched) : (∀ j, ∀ x ∈ update wait i [] j, Plain id x) ∧
      (∀ j ∉ C, after (update wait i [] j) (d'.vouched j) = l.vouched j) ∧ ∀ j ∈ C, update wait i [] j = [] := by
    refine ⟨fun j => ?_, fun j m => ?_, fun j m => ?_⟩ <;> by_cases c : j = i
    · subst c; simp
    · rw [update_of_ne c]; exact s.plain j
    · subst c; rw [e.resolve_right fun q => m q.1, update_self, update_self]; rfl
    · rw [update_of_ne c, ← s.waits j m]; rcases e with e | e <;> simp only [e, update_of_ne c]
    · subst c; simp
    · rw [update_of_ne c]; exact s.idle j m
  have memo (d' : Drawn Γ) (l' : Late Γ) (x) (e₁ : (build d' l' wait x).2 = (build d l wait x).2) :
      update (build d l wait x).2 i { (build d l wait x).2 i with waiting := [] } = (build d' l' (update wait i []) x).2 := by
    rw [← e₁]; exact update_eq_iff.2 ⟨by simp [build], fun j e => by simp [build, e]⟩
  simp only [syncAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases e : l.opened i with
  | none =>
    have same : update d.vouched i (after (wait i) (d.vouched i)) = d.vouched := by
      by_cases c : i ∈ C
      · rw [s.idle i c]; exact update_eq_self ..
      · have z : l.vouched i = none := by
          cases q : l.vouched i with
          | none => rfl
          | some v => simpa [e] using s.vouched i v q
        have z' : d.vouched i = none := by
          cases q : d.vouched i with
          | none => rfl
          | some v => cases z.symm.trans (s.prefix c q)
        rw [s.waits i c, z, ← z', update_eq_self]
    obtain ⟨c₁, c₂, c₃⟩ := clear (d' := d) (if c : i ∈ C then .inr ⟨c, rfl⟩ else .inl (by rw [← s.waits i c, same]))
    refine tied { s with plain := c₁, waits := c₂, idle := c₃ } h fun x _ => congrArg PMF.pure (Prod.ext ?_ (Prod.ext ?_ (memo d l x rfl)))
    · simp only [Memo.links, build, e]; split <;> rfl
    · simp only [build, Option.map_some, same]
  | some o =>
  have t := s.sealed i (s.opened i (by rw [e]; nofun))
  have hi := (s.taken i t).2
  -- after the links of `last` are known, if `i` is `last`
  have main (links H') (ph : Phase C { d with links } l H') (lk : links = d.links ∨ d.links = none) (own : i = d.last → links ≠ none) :
      let d' : Drawn Γ := { d with links, vouched := update d.vouched i (l.vouched i) }
      Mix (Tie C id) (H'.bind fun x => PMF.pure (((build d l wait x).2 i).links, (build d l wait x).1.map fun p =>
        { p with vouched := update p.vouched i (after ((build d l wait x).2 i).waiting (p.vouched i)) }, update (build d l wait x).2 i { (build d l wait x).2 i with waiting := [] }))
      ((if Done C d' then finishAt C (fun l g => d'.named g l) (some l) else pure (some l)).map fun z =>
        (some ((List.range d'.order.quartets).map fun g => if i = d'.last then links.getD 0 g else linkOf o.2 (d'.named g i).1 (d'.named g i).2), some d', z)) := by
    intro d'
    obtain ⟨c₁, c₂, c₃⟩ := clear (d' := d') (.inl rfl)
    have linked : d'.vouched d.last ≠ none → links ≠ none := fun q => if c : i = d.last then own c else by
      have := s.linked (by simpa only [d', update_of_ne (Ne.symm c)] using q)
      exact lk.elim (· ▸ this) fun z => absurd z this
    have s' : Sane C id d' l (update wait i []) := { s with plain := c₁, waits := c₂, idle := c₃, linked := linked }
    have left (l' : Late Γ) (e₁ : ∀ x, build d' l' (update wait i []) x = build d' l (update wait i []) x) : ∀ x ∈ H'.support,
        (((build d l wait x).2 i).links, (build d l wait x).1.map fun p => { p with vouched := update p.vouched i (after ((build d l wait x).2 i).waiting (p.vouched i)) },
          update (build d l wait x).2 i { (build d l wait x).2 i with waiting := [] }) =
        (some ((List.range d'.order.quartets).map fun g => if i = d'.last then links.getD 0 g else linkOf o.2 (d'.named g i).1 (d'.named g i).2), build d' l' (update wait i []) x) := fun x hx => by
      rw [e₁]
      refine Prod.ext ?_ (Prod.ext ?_ (memo d' l x rfl))
      · simp only [Memo.links, build, e, if_pos t, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        refine congrArg some (List.map_congr_left fun g hg => ?_)
        by_cases c : i = d.last
        · obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 (own c)
          have f := ph.fits hx rfl (lam := o.2) (by rw [← c, e]; rfl) g (List.mem_range.1 hg)
          rw [if_pos c, ← linking_apply, Coins.share, if_pos c, map_sub, map_sum, f]
          exact add_sub_cancel_right ..
        · rw [if_neg c, Coins.share, if_neg c]
      · simp only [build, Option.map_some, s.waits i hi, d']
    have stay (ph' : Phase C d' l H') := Mix.of_eq (bind_congr_support _ fun x hx => congrArg PMF.pure (left l (fun _ => rfl) x hx)) rfl
      (Mix.of_eq (PMF.map_comp ..).symm rfl (Mix.pure (K := Tie C id) (μ := H'.map (build d' l (update wait i []))) (.inr ⟨_, _, _, _, rfl, s', ph', rfl⟩)))
    have up : Done C { d with links } → Done C d' := fun ⟨v, hv, all, q⟩ => by
      have : d'.vouched = d.vouched := by simp only [d', s.prefix hi (all i (s.taken i t).1 hi), ← all i (s.taken i t).1 hi, update_eq_self]
      exact ⟨v, this ▸ hv, this ▸ all, q⟩
    by_cases dn : Done C d'
    swap
    · rw [if_neg dn]; exact .of_eq rfl (PMF.pure_map ..) <| stay (ph.keep rfl rfl ⟨fun q => (dn q).elim, up⟩ rfl fun _ => _root_.id)
    rw [if_pos dn]
    obtain ph₁ | ⟨u, lam, hu, hl, ⟨sh, -, rfl⟩ | ⟨x, sh, dn', -⟩⟩ := _root_.id ph
    · obtain ⟨_, -, -, _, q, -⟩ := dn; cases ph₁.1.symm.trans q
    · rw [finish_given s' hu hl dn sh, PMF.map_comp]
      refine .draw _ fun x hx => .of_eq (congrArg PMF.pure (left { l with shares := some (d'.share x) } (fun _ => rfl) x hx)) rfl
        (.of_eq ?_ rfl (.pure (μ := (PMF.pure x).map (build d' _ (update wait i []))) (.inr ⟨_, _, _, _, rfl, { s' with },
          .inr ⟨u, lam, hu, hl, .inr ⟨x, rfl, dn, fits_given hx, rfl⟩⟩, rfl⟩)))
      simp only [PMF.pure_map]
    · rw [finish_done (by rw [sh]; nofun)]; exact .of_eq rfl (PMF.pure_map ..) <| stay (ph.keep rfl rfl ⟨fun _ => dn', up⟩ rfl fun _ => _root_.id)
  simp only [Option.bind_some, Option.elim_some, PMF.bind_map]
  by_cases c : i = d.last ∧ d.links = none
  · rw [if_pos c, PMF.bind_map]
    obtain ⟨-, sh, rfl⟩ | ⟨u, _, hu, -⟩ := h
    swap; · cases c.2.symm.trans hu
    rw [deal_split _ o.2 (namedLinks d o.2), PMF.bind_bind]
    refine .draw _ fun u _ => main (some (padWith 0 u)) _ (.inr ⟨_, o.2, rfl, by rw [← c.1, e]; rfl, .inl ⟨sh, fun ⟨v, hv, _⟩ => s.linked (by rw [hv]; nofun) c.2, rfl⟩⟩) (.inr c.2) fun _ => nofun
  · rw [if_neg c]
    exact .of_eq rfl (PMF.pure_bind ..) (main d.links H h (.inl rfl) fun q z => c ⟨q, z⟩)

/-! ## The relay keeps the tie -/
def Whole (C : Finset (Party Γ.ρ)) (y : (delaying C).State × (late Γ).State) (μ : PMF (deferred (early Γ)).State) : Prop := Each (Tie C) join (split C y) μ
theorem whole {α : Type} {y : (delaying C).State × (late Γ).State} {κ μ} (hk : ∀ id, Tie C id (split C y id) (κ id)) (h : Product κ μ) {id} {f : Left Γ → PMF (α × Left Γ)} {g : PMF (α × Right Γ)}
    (m : Mix (Tie C id) ((κ id).bind f) g) {F : (deferred (early Γ)).State → PMF (α × (deferred (early Γ)).State)}
    (e : ∀ x, x id ∈ (κ id).support → F (join x) = (f (x id)).map fun r => (r.1, join (update x id r.2))) :
    Mix (Whole C) ((μ.map join).bind F) (g.map fun r => (r.1, unsplit C (update (split C y) id r.2))) := fun G G' q => by
  rw [PMF.bind_map, bind_congr_support (f := F ∘ join) μ fun x hx => e x (h.mem id x hx), mean_map]
  refine (Mix.part (join := join) hk h m G (fun r => G' (r.1, unsplit C r.2)) fun a b ν s k => q a _ ν ?_ k).trans (mean_map ..)
  obtain ⟨r, hr, c⟩ := (PMF.mem_support_map_iff ..).1 s
  cases c; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
theorem delaying_keeps : Keeps (delaying C) C (Whole C) where
  flag := rfl
  start := .of_eq (by simp only [pure, PMF.pure_map]; rfl) (PMF.pure_map ..)
    (.pure (μ := (PMF.pure fun _ => (none, fun _ => {})).map join) ⟨_, _, fun _ => .inl ⟨rfl, rfl⟩, .start _, rfl⟩)
  net x y μ k := by
    obtain ⟨κ, μ, hk, h, rfl⟩ := k
    rcases x with ⟨id, T, B, last, named⟩ | ⟨id, i⟩
    · refine .of_eq rfl ((make_right ..).trans ?_) (whole hk h (make_at (T := T) (B := B) (last := last) (named := named) (hk id)) fun x _ => ?_)
      · rw [PMF.pure_map]
      simp only [pure, PMF.pure_map, join_keep]
      split
      · next c => rw [if_pos (show (x id).1 = none ∧ _ from c)]
      · next c => rw [if_neg (show ¬ ((x id).1 = none ∧ _) from c)]; exact congrArg (fun z => PMF.pure ((), z, _)) (update_eq_self id (join x).1).symm
    · refine .of_eq rfl (sync_right ..) (whole hk h (sync_at (i := i) (hk id)) fun x hx => ?_)
      have plain : ∀ y ∈ ((x id).2 i).waiting, Plain id y := by
        obtain ⟨-, e⟩ | ⟨d, l, wait, H, -, s, -, e⟩ := hk id <;> rw [e] at hx
        · rw [(PMF.mem_support_pure_iff ..).1 hx]; nofun
        · obtain ⟨z, -, e⟩ := (PMF.mem_support_map_iff ..).1 hx; rw [← e]; exact s.plain i
      refine (congrArg (PMF.map _) (flush plain _)).trans ?_
      simp only [PMF.pure_map, join_put]; rfl
  bad i hi x y μ k := by
    obtain ⟨κ, μ, hk, h, rfl⟩ := k
    refine .of_eq rfl ?_ (whole hk h (bad_step hi x (hk _)) fun a _ => bad_at hi x a)
    erw [PMF.pure_map, unsplit_put, relay_at]
    exact congrArg (fun z => PMF.pure (_, _, z)) (update_eq_self ..).symm
  good i hi x y μ k := by
    obtain ⟨κ, μ, hk, h, rfl⟩ := k
    refine .of_eq rfl ?_ (whole hk h (good_at hi x (hk _)) fun a _ => left_at hi x a)
    erw [PMF.pure_map, unsplit_put, late_at, PMF.pure_map]
    exact congrArg (fun z => PMF.pure (_, z, _)) (update_eq_self ..).symm
theorem delaying_calls (x s) : Law.Calls (fun _ => true) ((delaying C).net x s) 3 := by
  rcases x with ⟨id, T, B, last, named⟩ | ⟨id, i⟩
  · exact Hop.calls_ite ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩ trivial
  · refine ⟨(by decide : 1 ≤ 3), fun seen => ?_⟩
    show Law.Calls _ (Option.elim _ _ _) 2
    cases (do pure (← s id, ← (← seen).opened i, (← seen).vouched i) : Option _) with
    | none => trivial
    | some y =>
      have tail {c : Prop} {k : Decidable c} {named : Party Γ.ρ → ℕ → Quartet} {a : Option (List Four) × (delaying C).State} :
          Law.Calls (fun _ => true) (@ite _ c k (call (R := Late.Net.Reply) (.finish id named) >>= fun _ => pure a) (pure a)) 2 := Hop.calls_ite ⟨(by decide : 1 ≤ 2), fun _ => trivial⟩ trivial
      exact Hop.calls_ite (fun _ _ => tail) tail

end Glaze.Game.Joined.Delay
