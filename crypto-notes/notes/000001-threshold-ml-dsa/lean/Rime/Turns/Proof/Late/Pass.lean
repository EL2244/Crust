import Rime.Turns.Proof.Late.Join
/-! # Rime in turns: Offer and Commit pass through both layers -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
section
variable {α β γ : Type}
/-- The right law has at least the mean of the left law, for values that J orders. -/
def Cpl (μ : PMF α) (μ' : PMF β) (J : α → β → Prop) : Prop := ∀ F F' : _ → ℝ≥0∞, (∀ a b, J a b → F a ≤ F' b) → avg μ F ≤ avg μ' F'
theorem Cpl.pure {a : α} {b : β} {J : α → β → Prop} (h : J a b) : Cpl (.pure a) (.pure b) J := fun F F' le =>
  (avg_pure _ F).le.trans ((le _ _ h).trans (avg_pure _ F').ge)
theorem Cpl.maps (ν : PMF γ) {f : γ → α} {f' : γ → β} {J : α → β → Prop} (h : ∀ c ∈ ν.support, J (f c) (f' c)) :
    Cpl (ν.map f) (ν.map f') J := fun F F' le => by rw [avg_map, avg_map]; exact avg_le_avg fun c hc => le _ _ (h c hc)
theorem Cpl.map {α' β' : Type} {μ : PMF α} {μ' : PMF β} {f : α → α'} {f' : β → β'} {J : α → β → Prop} {J' : α' → β' → Prop}
    (h : Cpl μ μ' J) (i : ∀ a b, J a b → J' (f a) (f' b)) : Cpl (μ.map f) (μ'.map f') J' := fun F F' le => by
  rw [avg_map, avg_map]; exact h _ _ fun a b j => le _ _ (i a b j)
theorem Cpl.any {μ : PMF α} {b : β} {J : α → β → Prop} (h : ∀ a ∈ μ.support, J a b) : Cpl μ (.pure b) J := fun _ F' le =>
  (avg_le_avg fun a ha => le a b (h a ha)).trans ((avg_const ..).trans (avg_pure _ F').symm).le
end
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {t : Lo ρ W} {ts : Si ρ W T} {L : Place ρ → Link ρ W T} {a : Above ρ W T} {d : DS ρ W}
  {g : Group (setting ρ W)} {k : Fin ρ.n → Key} {C' : PieceSet (setting ρ W)} {i : Fin ρ.n} {l : ℕ × ℕ} {E} {S : Sh ρ W T}
def Above.logged (a' : Above ρ W T) (i : Fin ρ.n) (ns : List (Note (setting ρ W))) (a : Above ρ W T) : Above ρ W T :=
  { a' with log := ns.map (i, ·) ++ a.log }
def Still (d d' : DS ρ W) : Prop := d' = { d with links := d'.links, log := d'.log }
theorem still_after (d : DS ρ W) (x dl ns) : Still d (d.after x dl ns) := rfl
theorem Still.refl (d : DS ρ W) : Still d d := rfl
theorem Still.seat {d d' : DS ρ W} (h : Still d d') {g i k} : Seat d' g i k ↔ Seat d g i k := by rw [h]; rfl
/-- What a step that passes leaves: the reply, the tie, and no new bound session or answer below. -/
structure Passes (t : Lo ρ W) (ts : Si ρ W T) (L : Place ρ → Link ρ W T) (a : Above ρ W T) (d : DS ρ W) (S : Sh ρ W T) (i : Fin ρ.n)
    (l : ℕ × ℕ) {Y : Type} (r : Option Y × Link ρ W T × List (Note (setting ρ W)))
    (y : ((Option Y × List (Note (setting ρ W))) × Above ρ W T) × DS ρ W × Sh ρ W T) : Prop where
  reply : y.1.1 = (r.1, r.2.2)
  shade : y.2.2 = S
  same : y.1.2 = { a with slots := y.1.2.slots }
  base : Base t ts (update L (i, l) r.2.1) (y.1.2.logged i r.2.2 a) y.2.1
  still : Still d y.2.1
  plain : ∀ e ∈ y.2.1.log, e ∈ d.log ∨ e.2 = .offer ∨ e.2 = .commit
  keep : ∀ x ∈ a.waiting.map (·.1), (y.2.1.links x).other = (d.links x).other
  held : ∀ x b, (y.1.2.slots x).held = some b → (a.slots x).held = some b
theorem held_put {s : Place ρ → Slot ρ W T} {x y : Place ρ} {u m b} (h : (update s x ⟨u, m, none⟩ y).held = some b) : (s y).held = some b := by
  by_cases e : y = x
  · subst e; simp at h
  · rwa [update_of_ne e] at h
theorem after_keep (d : DS ρ W) {x y : Place ρ} (dl ns) (e : y ≠ x) : ((d.after x dl ns).links y).other = (d.links y).other := by
  simp only [DS.after, update_of_ne e]
theorem Passes.idle (h : Base t ts L a d) {Y : Type} : Passes t ts L a d S i l (Y := Y) (none, L (i, l), []) (((none, []), a), d, S) :=
  ⟨rfl, rfl, rfl, by rw [update_eq_self]; exact h, rfl, fun _ => .inl, fun _ _ => rfl, fun _ _ => id⟩
theorem Passes.drop (h : Base t ts L a d) {Y : Type} (n : (a.slots (i, l)).made ≠ none ∨ (a.slots (i, l)).held ≠ none) :
    Passes t ts L a d S i l (Y := Y) (none, { L (i, l) with base := { (L (i, l)).base with other := none } }, [])
      (((none, []), a.put i l none), d, S) :=
  ⟨rfl, rfl, rfl, h.drop (i, l) n ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, rfl, fun _ => .inl, fun _ _ => rfl, fun _ _ => held_put⟩
theorem cpl_offer (h : Base t ts L a d) (hg : d.group = some g) (hs : d.shares i = some (E, k)) (free) :
    Cpl ((rimeAt t g ⟨i, d.ks i, E⟩ k (roomAt a.log g.gid free) .offer (L (i, l)).base).map fun r => (r.1, { L (i, l) with base := r.2.1 }, r.2.2))
      (lawWith (semR C' t ts) (passOffer i l free a) (d, S)) (Passes t ts L a d S i l) := by
  have e := (lawWith_map (·, a) (below (T := T) (.request i l free .offer)) (d, S)).trans
    (congrArg _ (run_request (C' := C') (t := t) (ts := ts) (u := (d, S)) hg hs l free .offer))
  refine (congrArg (Cpl _ · _) e).mpr ?_
  rw [rime_offer, rime_offer, (h.rooms g.gid free).1]
  split_ifs
  · simp only [PMF.map_comp]
    refine Cpl.maps _ fun r _ => ⟨rfl, rfl, rfl, h.offer (i, l) _ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, rfl, fun e he => ?_, fun y _ => ?_, fun _ _ => id⟩
    · exact (List.mem_cons.1 he).elim (fun c => .inr (.inl (by rw [c]))) .inl
    · by_cases e : y = (i, l)
      · subst e; simp [DS.after]
      · exact after_keep d _ _ e
  · simp only [PMF.pure_map]
    exact Cpl.pure (by rw [DS.after_self]; exact .idle h)
theorem cpl_commit (h : Base t ts L a d) (hg : d.group = some g) (hs : d.shares i = some (E, k)) (free u salt) :
    Cpl (if (L (i, l)).used then .pure (none, L (i, l), []) else
        (rimeAt t g ⟨i, d.ks i, E⟩ k (roomAt a.log g.gid free) (.commit u salt) (L (i, l)).base).map
          fun r => (r.1, { L (i, l) with base := r.2.1, used := !r.2.2.isEmpty }, r.2.2))
      (lawWith (semR C' t ts) (passCommit i l free u salt a) (d, S)) (Passes t ts L a d S i l) := by
  rw [passCommit, (h.slot (i, l)).used]
  split_ifs with n
  · exact Cpl.pure (.idle h)
  refine (congrArg (Cpl _ · _) ((lawWith_map _ _ _).trans
    (congrArg _ (run_request (C' := C') (t := t) (ts := ts) (u := (d, S)) hg hs l free (.commit u salt))))).mpr ?_
  rw [← (h.unused n).1, rime_room _ _ _ _ _ (h.rooms g.gid free).1 (h.rooms g.gid free).2, PMF.map_comp]
  refine Cpl.maps _ fun r hr => ⟨rfl, rfl, rfl, h.commit ⟨hg, E, hs⟩ n hr ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, rfl, fun e he => ?_,
    fun y hy => after_keep d _ _ fun e => h.not_waiting (.inl n) (e ▸ hy), fun _ _ => held_put⟩
  refine (List.mem_append.1 he).elim (fun c => .inr ?_) .inl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 c
  rcases rime_commit _ _ _ _ _ _ _ _ r hr with rfl | rfl | ⟨y, rfl, -⟩ <;> simp_all
theorem made_none (h : Base t ts L a d) (m : (a.slots (i, l)).made = none) (y) : (L (i, l)).base.other ≠ some (y, none) := by
  cases e : (a.slots (i, l)).held with
  | none => rw [(h.slot _).none m e]; simp
  | some b => obtain ⟨-, _, _, _, -, -, o, -⟩ := (h.slot _).held b e; rw [o]; simp
theorem held_none (h : Base t ts L a d) (m : (a.slots (i, l)).held = none) (y c) : (L (i, l)).base.other ≠ some (y, some c) := by
  cases e : (a.slots (i, l)).made with
  | none => rw [(h.slot _).none e m]; simp
  | some b => obtain ⟨-, _, _, _, -, o, -⟩ := (h.slot _).made b.1 b.2 e; rw [o]; simp
/-- The three outcomes of the tests of Reveal, on both sides. -/
theorem reveal_cases (h : Base t ts L a d) (hg : d.group = some g) (hs : d.shares i = some (E, k)) (free u Q Wk cms sum ctx M)
    (sub : Wk.1 ⊆ Q.1) : let r := rimeAt t g ⟨i, d.ks i, E⟩ k (roomAt a.log g.gid free) (.reveal u Wk cms sum ctx M) (L (i, l)).base
    let o := lawWith (semR C' t ts) (binding g i l k a u Q Wk cms sum ctx M) (d, S)
    (r = .pure (none, (L (i, l)).base, []) ∧ o = .pure (none, d, S)) ∨
    (r = .pure (none, { (L (i, l)).base with other := none }, []) ∧ o = .pure (some none, d, S) ∧ (a.slots (i, l)).made ≠ none) ∨
    ∃ salt cm, let b := heldAt t ts g i k u Q Wk cms sum ctx M
      r = .pure (some (vals t g i k u salt).sd, { (L (i, l)).base with other := some ((u, salt), some b.session) }, [b.note]) ∧
      o = .pure (some (some b), d, S) ∧ Good t ts g i k b salt ∧ (a.slots (i, l)).made = some (u, cm) ∧
      (L (i, l)).base.other = some ((u, salt), none) ∧ (roomAt a.log g.gid true).bind b.x.ssid := by
  intro r o
  have eo : o = _ := run_binding ..
  rcases m : (a.slots (i, l)).made with _ | ⟨u', cm⟩
  · rw [m] at eo; exact .inl ⟨rime_reveal_none _ _ _ _ _ (made_none h m) .., eo⟩
  obtain ⟨-, g', k', salt, st, o₁, -, c⟩ := (h.slot _).made _ _ m
  obtain ⟨rfl, rfl⟩ := st.eq ⟨hg, E, hs⟩
  have er : r = _ := rime_reveal _ _ _ _ _ o₁ ..
  rw [m, Option.bind_some] at eo
  by_cases c₁ : u' = u ∧ i ∈ Wk.1 ∧ ctx.length < 256
  swap
  · rw [if_neg c₁] at er; rw [if_neg fun z => c₁ z.2] at eo; exact .inl ⟨er, eo⟩
  rw [if_pos c₁] at er; rw [if_pos ⟨sub, c₁⟩] at eo
  obtain ⟨rfl, mem, short⟩ := c₁
  dsimp only at er eo c
  rw [val_eq, ← c] at er
  by_cases c₂ : cms i = cm ∧ (roomAt a.log g.gid true).bind (heldAt t ts g i k u' Q Wk cms sum ctx M).x.ssid
  · rw [if_pos (by exact c₂)] at er; rw [if_pos c₂] at eo
    exact .inr (.inr ⟨salt, cm, er, eo, ⟨rfl, sub, mem, short, c₂.1.trans c⟩, rfl, o₁, c₂.2⟩)
  · rw [if_neg (by exact c₂)] at er; rw [if_neg c₂] at eo
    exact .inr (.inl ⟨er, eo, by simp⟩)
theorem binding_out (Q : Signers ρ T) (Wk : Workers ρ W) (n : ¬ Wk.1 ⊆ Q.1) (u cms sum ctx M) :
    lawWith (semR C' t ts) (binding g i l k a u Q Wk cms sum ctx M) (d, S) = .pure (none, d, S) := by
  rw [run_binding]
  cases (a.slots (i, l)).made <;> simp [n]
end Rime.Turns
