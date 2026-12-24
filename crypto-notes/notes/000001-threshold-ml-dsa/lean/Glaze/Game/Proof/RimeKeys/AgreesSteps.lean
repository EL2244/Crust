import Glaze.Game.Proof.RimeKeys.AgreesRules
/-! # Calls in order: the rounds of key generation -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant.Order (upd_some upd_ne_none of_upd of_upd_some)
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ} {X : Fin R → Made Γ.ρ}
  {m m' : Mach Γ R} {w : Logs Γ test} {st : Views Γ} {i : Party Γ.ρ} {run : ℕ} {x : Command (types₇ Γ) ⊕ In₇ Γ} {r : Run Γ.ρ} {t : Trail Γ.ρ}

attribute [local irreducible] Does

variable (C j runs w st i run x) in
/-- The invariant after a step with the result `y`. -/
def Done (y : Said₇ Γ × Option (Run Γ.ρ)) (m : Mach Γ R) : Prop :=
  ∀ ns, Kept C j runs (w.add (.step i run x y.1 ns), update st i (update (st i) run y.2)) m
variable (w i run x) in
/-- The input is no message of a session. -/
def Apart : Prop := ∀ y ns x', (under x' (w.add (.step i run x y ns))).events = (under x' w).events
theorem Spares.refl (m : Mach Γ R) (l run v) : Spares (j := j) m m l run v := .of_frame (.refl m) ..
theorem Good.ended (h : Good C j runs w st m) (hx : Apart w i run x) (y ns) :
    Base C j runs (w.add (.step i run x y ns)) (update st i (update (st i) run none)) m := (h.toBase.note i run x y ns (hx _ _)).move none (by simp)
theorem ends (ok : Ok j m) (h : Good C j runs w st m) (hx : Apart w i run x) : Done C j runs w st i run x (.quiet, none) m :=
  fun ns => ⟨ok, h.next (h.ended hx _ ns) (fun _ _ _ _ _ => .refl ..) (by simp)⟩

/-- The reply of round 1. -/
theorem opening (eff : Effects test C j n Qr runs X) (hR : runs j ≤ R) (ok : Ok j m) (h : Good C j runs w st m) (hi : i ∉ C) (hx : Apart w i run x)
    (hr : st i run = some r) (nil : r.trail = []) {v : Entries Γ.ρ} (own : v i = r.own) : Does test C j n Qr runs X i run (do
      let c ← op₇ (.coin v); op₇ (.sign (.inl (v, { bytes := c }))); pure (Said₇.entry { bytes := c }, some ⟨[v], { bytes := c }⟩)) m
    (Done C j runs w st i run x) := by
  have sent : m.sent (i, run) = some (v i).digest := own ▸ (h.live i run r hr).first nil
  have no (v) : m.owner (v, i) ≠ some run := fun o => ((h.owner _ _ _ o).2 r hr).1 nil
  have free : m.owner (v, i) = none := by
    rcases e : m.owner (v, i) with _ | run'
    exacts [rfl, (no v (e.trans (congrArg _ (ok.2.runs i _ _ _ (h.owner _ _ _ e).1 sent)))).elim]
  have room (e : i = j) := h.room (run := run) (by rw [← e, sent]; nofun) (e ▸ no)
  refine Does.bind (Does.op eff ok ⟨⟨hi, sent, no, free, fun e => ?_⟩, fun _ _ _ _ _ e => by cases e⟩) ?_
  · obtain ⟨S, -, a, b, -⟩ := room e; omega
  rintro c _ ⟨ok₁, rfl⟩
  refine (Does.sign eff hi ok₁ _).bind ?_
  rintro _ _ ⟨ok', rfl⟩
  refine Does.pure fun ns => ⟨ok', ?_⟩
  have g := (h.toBase.note i run x (.entry { bytes := c }) ns (hx _ _)).own hr nil free sent { bytes := c }
  have live (m' : Mach Γ R) (e : m'.owner = update m.owner (v, i) (some run)) : ∀ r ∈ some (⟨[v], { bytes := c }⟩ : Run Γ.ρ), Live j m' i run r := by
    rintro _ ⟨⟩; exact ⟨nofun, fun _ => e ▸ update_self .., nofun, nofun⟩
  by_cases e : i = j
  · subst e
    obtain ⟨S, new, a, b, d⟩ := room rfl
    have lt : m.count < R := by omega
    have num : m.number v = none := by_contra fun c => h.number v c free
    simp only [if_true, numberAt, dif_pos lt]
    refine h.next ((g.numbered num (by simp) ⟨insert run S, by rw [card_insert_of_notMem new]; exact Nat.lt_succ_of_le a, fun run' hr => ?_⟩ _ _).sign _
      (fun _ v' b e => ?_) fun _ => nofun) (fun _ _ _ _ _ => ⟨fun _ => id, fun _ => upd_some free, fun _ => id, id, rfl, fun _ _ => rfl⟩) (live _ rfl)
    · obtain rfl | hr := mem_insert.1 hr
      exacts [⟨v, update_self ..⟩, (d run' hr).imp fun _ => upd_some free]
    · cases e; exact ⟨by simp, by simp [coinsOf]⟩
  · simp only [if_neg e]
    exact h.next (g.sign _ (fun c => (e c).elim) fun _ => nofun)
      (fun _ _ _ _ _ => ⟨fun _ => id, fun _ => upd_some free, fun _ => id, id, rfl, fun _ _ => rfl⟩) (live _ rfl)

variable (C j runs w st m i run x r t) in
/-- The run of an honest party has found its own entry in one more reply, after the first. -/
structure At : Prop where
  (ok : Ok j m) (good : Good C j runs w st m) (hi : i ∉ C) (hx : Apart w i run x) (hr : st i run = some r) (ne : r.trail ≠ [])
  (grown : ∃ es, t = r.trail ++ [es] ∧ es i = r.own)
namespace At
variable (a : At C j runs m w st i run x r t)
include a
theorem frame (ok : Ok j m') (f : Frame m m') : At C j runs m' w st i run x r t := { a with ok, good := a.good.frame f }
theorem view : t.step 1 = r.trail.step 1 := by
  obtain ⟨es, rfl, -⟩ := a.grown; exact step_append _ _ (List.length_pos_iff.2 a.ne)
theorem len : t.length = r.trail.length + 1 := by obtain ⟨es, rfl, -⟩ := a.grown; simp
theorem last : t.step t.length i = r.own := by obtain ⟨es, rfl, e⟩ := a.grown; rw [← e, List.length_append]; exact congrFun (step_last ..) i
theorem take : t.take r.trail.length = r.trail := by obtain ⟨es, rfl, -⟩ := a.grown; exact List.take_left' rfl
theorem live : Live j m i run r := a.good.live i run r a.hr
theorem owner : m.owner (t.step 1, i) = some run := a.view ▸ a.live.owned a.ne
theorem early {k : ℕ} {v} (le : t.length ≤ k) (o : m.owner (v, i) = some run) : ¬ Reached m.owner st v i k := fun ⟨run', o', p⟩ => by
  obtain rfl : run = run' := Option.some.inj (o.symm.trans o')
  have := p r a.hr
  have := a.len; omega
theorem stop : Done C j runs w st i run x (.quiet, none) m := ends a.ok a.good a.hx
theorem next (b : Entry) (y ns) : let st' := update st i (update (st i) run (some ⟨t, b⟩))
    Base C j runs (w.add (.step i run x y ns)) st' m ∧ Reached m.owner st' (t.step 1) i t.length := by
  have ne : t ≠ [] := by obtain ⟨es, rfl, -⟩ := a.grown; simp
  refine ⟨(a.good.toBase.note i run x y ns (a.hx _ _)).move _ fun v o r₁ e => ?_, run, a.owner, fun r₁ e => ?_⟩
  · obtain rfl := Option.some.inj e
    exact ⟨⟨ne, a.view.trans ((a.good.owner _ _ _ o).2 r a.hr).2⟩, r, a.hr, by have := a.len; dsimp only; omega⟩
  · simp only [update_self, Option.mem_def, Option.some.injEq] at e; subst e; rfl
theorem closed (k) : Reached m.owner (update st i (update (st i) run none)) (t.step 1) i k := ⟨run, a.owner, by simp⟩

variable (eff : Effects test C j n Qr runs X)
include eff
theorem second (len : t.length = 2) : Does test C j n Qr runs X i run (do
      let ok ← each _ fun l => op₇ (.check l (.inl (t.step 1, t.step 2 l))); let d ← each _ fun l => op₇ (.ora (.coin l (t.step 2 l).bytes))
      if (∀ l, ok l) ∧ ∀ l, d l = (t.step 1 l).digest then
        let (salt, _, A) ← expand t
        (← op₇ (.hide t salt A)).elim (pure (.quiet, none)) fun h =>
          pure (Said₇.entry { digest := h.1, hidden := h.2 }, some ⟨t, { digest := h.1, hidden := h.2 }⟩)
      else pure (.quiet, none)) m (Done C j runs w st i run x) := by
  refine (Does.checks eff a.hi a.ok id _).bind ?_
  rintro c _ ⟨rfl, hc⟩
  refine (Does.each (F := fun l d m => m.table (.coin l (t.step 2 l).bytes) = some d) (fun _ _ _ _ h f => f.1 _ _ h)
    (fun l m ok => Does.read eff a.hi ok _) a.ok).bind ?_
  rintro d m₁ ⟨ok, f, hd⟩
  refine Does.ite (fun ⟨all, same⟩ => ?_) fun _ => Does.pure (a.frame ok f).stop
  refine (Does.expand eff a.hi ok t).bind ?_
  rintro ⟨salt, rho, A⟩ m₂ ⟨ok₂, f₂, hs, hA⟩
  have sg : .inl (t.step 1, t.step 2 j) ∈ m₂.board.signed j := by rw [f₂.signed, f.signed]; exact (hc j).1 (all j)
  replace a := (a.frame ok f).frame ok₂ f₂
  obtain ⟨num, own⟩ := a.good.said _ _ sg
  have bytes (l) : (t.step 2 l).bytes = m₂.coins (t.step 1) l := by
    by_cases hl : l = j
    exacts [hl ▸ own, a.ok.2.coins _ l _ num hl (same l ▸ f₂.1 _ _ (hd l))]
  have none' (v t' o) (e : m₂.made (v, i) = some (t', o)) (o' : m₂.owner (v, i) = some run) : False := a.early len.le o' (a.good.made _ _ _ _ e).1
  have free : m₂.made (t.step 1, i) = none := by
    rcases e : m₂.made (t.step 1, i) with _ | ⟨t', d'⟩
    exacts [rfl, (none' _ _ _ e a.owner).elim]
  dsimp only
  refine Does.bind (Does.op eff a.ok ⟨⟨a.hi, a.owner, num, free, len, bytes⟩, fun _ _ _ _ _ e => ?_⟩) ?_
  · cases e
    exact ⟨rho, by rw [← funext bytes]; exact hs, hA⟩
  rintro o _ ⟨ok₃, rho', found, ⟨rfl, rfl⟩ | ⟨p, op, pad, m₃, rfl, f₃, tab, rfl⟩⟩
  · refine Does.pure fun ns => ⟨ok₃, a.good.next (((a.good.ended a.hx _ ns).seed found).hide (a.closed 2) ⟨num, ?_⟩ bytes none nofun)
      (fun _ _ _ _ _ => ⟨fun _ => id, fun _ => id, fun _ => upd_some free, id, rfl, fun _ _ => rfl⟩) (by simp)⟩
    show Found _ _ (update m₂.seed (t.step 1) (salt, rho', A) (t.step 1))
    rw [update_self]; exact found
  refine Does.pure fun ns => ⟨ok₃, ?_⟩
  obtain ⟨g, reach⟩ := a.next { digest := pad.1, hidden := image A p + pad.2 } (.entry { digest := pad.1, hidden := image A p + pad.2 }) ns
  have g₃ := ((g.seed found).reset none' p op).frame f₃
  obtain ⟨grow, T, b, c, s, -, rfl⟩ := f₃
  refine a.good.next (g₃.hide (len ▸ reach) ⟨num, ?_⟩ bytes _ ?_)
    (fun _ _ ne _ _ => ⟨fun _ => id, fun _ => id, fun _ => upd_some free, id, update_of_ne ne .., fun _ _ => rfl⟩) ?_
  · show Found _ _ (update m₂.seed (t.step 1) (salt, rho', A) (t.step 1))
    rw [update_self]; exact ⟨grow _ _ found.1, grow _ _ found.2⟩
  · rintro _ ⟨⟩ run' o
    obtain rfl : run = run' := Option.some.inj (a.owner.symm.trans o)
    refine ⟨pad, ?_, by simp⟩
    show T (.pad t i (update m₂.op (i, run) op (i, run))) = some pad
    rw [update_self]; exact tab
  · rintro _ ⟨⟩
    exact ⟨fun e => by simp [show t = [] from e] at len, fun _ => a.owner, fun _ => update_self .., fun e => by have : t.length = 3 := e; omega⟩

theorem third (len : t.length = 3) : Does test C j n Qr runs X i run (do
      let op ← op₇ (.open t); pure (Said₇.entry { bytes := op }, some ⟨t, { bytes := op }⟩)) m (Done C j runs w st i run x) := by
  have two : r.trail.length = 2 := by have := a.len; omega
  have made : m.made (t.step 1, i) = some (t.take 2, some ((t.step 3 i).digest, (t.step 3 i).hidden)) := by
    rw [← two, a.take, a.view, ← len, a.last]; exact a.live.two two
  refine Does.bind (Does.op eff a.ok ⟨⟨a.hi, a.owner, fun c => a.early len.le a.owner (a.good.shown _ _ c), len, made⟩,
    fun _ _ _ _ _ e => by cases e⟩) ?_
  rintro op _ ⟨ok, rfl, rfl⟩
  refine Does.pure fun ns => ⟨ok, ?_⟩
  obtain ⟨g, reach⟩ := a.next { bytes := m.op (i, run) } (.entry { bytes := m.op (i, run) }) ns
  have ne : t ≠ [] := by rintro rfl; cases len
  by_cases e : i = j
  · subst e
    simp only [Mach.before, if_true]
    refine a.good.next (g.opens (len ▸ reach) _) (fun l run' d r' _ => ⟨fun _ => id, fun _ => id, fun _ => id, .inr, rfl, fun c o => ?_⟩) ?_
    · subst c
      exact update_of_ne (fun c => d (by rw [c, a.owner] at o; cases o; rfl)) ..
    · rintro _ ⟨⟩
      exact ⟨fun c => (ne c).elim, fun _ => a.owner, fun c => by have : t.length = 2 := c; omega, fun _ => ⟨.inl rfl, rfl, made, fun _ => ⟨_, update_self ..⟩⟩⟩
  · simp only [Mach.before, if_neg e]
    refine a.good.next (g.opens (len ▸ reach) _) (fun l run' d r' _ => ⟨fun _ => id, fun _ => id, fun _ => id, .inr, rfl, fun _ _ => rfl⟩) ?_
    rintro _ ⟨⟩
    exact ⟨fun c => (ne c).elim, fun _ => a.owner, fun c => by have : t.length = 2 := c; omega, fun _ => ⟨.inl rfl, rfl, made, fun c => (e c).elim⟩⟩

theorem fourth {hides : Prop} (hh : hides) (len : t.length = 4) : Does test C j n Qr runs X i run (do
      let pads ← each _ fun l => op₇ (.ora (.pad (t.take 2) l (t.step 4 l).bytes))
      if ∀ l, (pads l).1 = (t.step 3 l).digest then
        let (salt, a) ← expand t; let x : Data Γ.ρ := ⟨t, salt, a, fun l => (t.step 3 l).hidden - if hides then (pads l).2 else 0⟩
        if ← op₇ (.keep x) then op₇ (.sign (.inr x)); pure (.signed x, none) else pure (.quiet, none)
      else pure (.quiet, none)) m (Done C j runs w st i run x) := by
  refine (Does.each (F := fun l d m => m.table (.pad (t.take 2) l (t.step 4 l).bytes) = some d)
    (fun _ _ _ _ h f => f.1 _ _ h) (fun l m ok => Does.read eff a.hi ok _) a.ok).bind ?_
  rintro pads m₁ ⟨ok, f, hd⟩
  refine Does.ite (fun same => ?_) fun _ => Does.pure (a.frame ok f).stop
  refine (Does.expand eff a.hi ok t).bind ?_
  rintro ⟨salt, rho, A⟩ m₂ ⟨ok₂, f₂, hs, hA⟩
  replace a := (a.frame ok f).frame ok₂ f₂
  replace hd (l) := f₂.1 _ _ (hd l)
  have three : r.trail.length = 3 := by have := a.len; omega
  have cut : r.trail = t.take 3 := by rw [← three, a.take]
  have two : r.trail.take 2 = t.take 2 := by rw [cut, List.take_take]; rfl
  have at₃ : r.trail.step 3 = t.step 3 := by rw [cut, step_take _ (by omega)]
  obtain ⟨shown, op, made, echo⟩ := a.live.three three
  rw [← a.view] at shown made echo
  rw [two, at₃] at made
  obtain ⟨-, seeded, bytes, pad⟩ := a.good.made _ _ _ _ made
  obtain ⟨pad, tab, hid⟩ := pad _ rfl run a.owner
  have seed : m₂.seed (t.step 1) = (salt, rho, A) := by
    rw [step_take _ (by omega)] at bytes
    exact seeded.2.unique ⟨by rw [← funext bytes]; exact hs, hA⟩
  have mine : pads i = pad := by
    have := hd i
    rw [← len, a.last, op, tab] at this
    exact (Option.some.inj this).symm
  dsimp only
  generalize hx : (⟨t, salt, (rho, A), _⟩ : Data Γ.ρ) = y
  have first : y.first = t.step 1 := hx ▸ rfl
  refine Does.bind (Does.op eff a.ok ⟨⟨a.hi, ?_⟩, fun _ _ _ _ _ e => by cases e⟩) ?_
  · subst hx
    refine ⟨a.owner, shown, seed, ?_, fun x' e => by_contra fun c => a.early len.le a.owner (by have := a.good.boxes _ _ c; rwa [e] at this),
      fun e y hy l hl => ?_⟩
    · simp only [if_pos hh, mine, (Prod.mk.inj hid).2, seed, add_sub_cancel_right]
    · obtain ⟨z, hz⟩ := echo e
      obtain rfl : y = (r.trail, z) := Option.some.inj (hy.symm.trans hz)
      have := a.ok.2.pads _ _ l _ (pads l) hz hl (two ▸ hd l) (at₃ ▸ same l)
      simpa only [if_pos hh, at₃] using this
  have kept (y' ns) := (a.good.ended a.hx y' ns).keep (x := y) (first ▸ a.closed 4) (m₂.piece (i, run))
  rintro pass _ ⟨ok₃, ⟨no, rfl⟩ | rfl⟩
  · exact Does.ite (fun yes => (no yes).elim) fun _ => Does.pure a.stop
  refine Does.ite (fun _ => (Does.sign eff a.hi ok₃ _).bind ?_) fun _ => Does.pure fun ns => ⟨ok₃, a.good.next (kept _ ns)
    (fun _ _ _ _ _ => ⟨fun _ => id, fun _ => id, fun _ => id, id, rfl, fun _ _ => rfl⟩) (by simp)⟩
  rintro _ _ ⟨ok', rfl⟩
  exact Does.pure fun ns => ⟨ok', a.good.next ((kept _ ns).sign _ (fun _ => nofun) (by rintro _ _ ⟨⟩; simp))
    (fun _ _ _ _ _ => ⟨fun _ => id, fun _ => id, fun _ => id, id, rfl, fun _ _ => rfl⟩) (by simp)⟩
end At

end Glaze.Game.RimeKeys.Plant.Order
