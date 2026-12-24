import ExactSeeds.Robust.Proof.Join.ItemRel
/-! # Asks on items keep the two games side by side -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra)
open Shares (Rg Wire)
open Engine (front parties memory)
open LowerBounds.Exact (law)
open Batching
open SlotBatch.Joined.Proof.Ending (coupled_support coupled_then coupled_left coupled_map_left under_keeps_left under_keeps_right kept'
  law_leaves pure_inj forall₂_get forall₂_set get_set map_set_same)
namespace Items

section Pure
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {H : Bytes → Out} {cap : ℕ} {a : Rho × Mat} {s : Pair} {Q : Type} {R : Q → Type}
/-- The asks of party `i` on items. -/
def OnItems (i : Fin Γ.N) : Robust.Ask Γ ρ → Prop
  | .approve j _ | .closeRun j _ | .closeAttempt j _ | .drop j .. | .restart j => j = i
  | _ => False
/-- Such an ask leaves the marks and batches as they are, opens no run, and ends no wait unless it is a restart. -/
theorem memory_items {i : G.H} {x : Robust.Ask Γ ρ} (hx : OnItems i x) (st : Robust.State Γ (Held ρ)) :
    Leaves (fun r => r.2.signed = st.signed ∧ r.2.given = st.given ∧ r.2.batches = st.batches ∧
      (∀ u ∈ (r.2.party i).runs, u.live = true → u ∈ (st.party i).runs) ∧
      (r.2.party i).joined = if x = .restart i then (fun b => ((st.party i).joined b).map fun _ => false) else (st.party i).joined)
      (memory (G := G) (Q := Q) (R := R) ρ cap (fun z => pure (H z)) a s x st) := by
  cases x <;> simp only [OnItems] at hx <;> subst hx <;> simp only [memory, Robust.host, reduceCtorEq, if_false, if_true]
  · exact ⟨rfl, rfl, rfl, by simp +contextual, by simp⟩
  · split
    · split_ifs
      · refine ⟨rfl, rfl, rfl, fun u hu l => ?_, by simp [Local.closeRun, Local.close]⟩
        simp only [update_self, Local.closeRun, Local.close] at hu
        rcases List.mem_or_eq_of_mem_set hu with z | rfl
        exacts [z, nomatch l]
      · exact ⟨rfl, rfl, rfl, fun _ z _ => z, rfl⟩
    · exact ⟨rfl, rfl, rfl, fun _ z _ => z, rfl⟩
  · split_ifs
    exacts [⟨rfl, rfl, rfl, by simp +contextual [Local.close], by simp [Local.close]⟩, ⟨rfl, rfl, rfl, fun _ z _ => z, rfl⟩]
  · split_ifs
    exacts [⟨rfl, rfl, rfl, by simp +contextual, by simp⟩, ⟨rfl, rfl, rfl, fun _ z _ => z, rfl⟩]
  · refine ⟨rfl, rfl, rfl, fun u hu l => ?_, by simp⟩
    simp only [update_self, List.mem_map] at hu
    obtain ⟨_, -, rfl⟩ := hu
    exact nomatch l
end Pure

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {cap : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {u : Left J h a} {v : Right J h a}

/-- One ask on items. The open views change by `g` and the closed attempts by `g'`, on both sides. -/
theorem item_step (rr : RulesRenamed) (U : UsableStays) (M : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) (r : Rel H s u v)
    (c : (J a.2).Ask) (hc : Passes (.inr c)) (i : G.H) (x : Robust.Ask Γ noRule) (hx : OnItems i x)
    (hb : Below i ((u.1.st.party i).books.map (·.req)).length x)
    (g : Bool → List (Option G.Sight) → List (Option G.Sight))
    (g' : List (Refusal Γ × G.Dg × G.Seen) → List (Refusal Γ × G.Dg × G.Seen))
    (views : ∀ au φ m l l', Views φ m l l' → Views φ m (g au l) (g au l')) (fewer : ∀ au l, ∀ o ∈ g au l, o ∈ l ∨ o = none)
    (closes : ∀ φ m l l', Closes φ m l l' → Closes φ m (g' l) (g' l')) (fewer' : ∀ l, ∀ o ∈ g' l, o ∈ l)
    (n : Notes (G := G)) (waits : G.H → ℕ → Bool) (notes : G.H → Notes (G := G)) (tasks) (ended) (trail)
    (own : (∀ au, n.tasks au = g au ((u.1.st.party i).notes.tasks au)) ∧ n.ended = g' (u.1.st.party i).notes.ended)
    (own' : (∀ au, tasks au i = g au (v.2.1.1.tasks au i)) ∧ ended i = g' (v.2.1.1.ended i))
    (others : ∀ j, j ≠ i → (∀ au, tasks au j = v.2.1.1.tasks au j) ∧ ended j = v.2.1.1.ended j ∧ waits j = v.1.waits j ∧
      notes j = v.1.notes j)
    (wait : waits i = if x = .restart i then fun _ => false else v.1.waits i) (note : notes i = n)
    (left_is : ∀ o p', rules (J := J a.2) H a s i ((u.1.st.party i).books.map (·.req)) x (u.1.st.party i).mind = pure (o, p') →
      Batching.honest H a s hid (.inr c) u.1.st = pure (.of _ (.plain o), u.1.st.put i { u.1.st.party i with mind := p', notes := n }))
    (right_is : ∀ o st', ideal J h H E cap a s (onAsk (v.1.number i) x) v.2.1.2.1 = pure (o, st') →
      right J h H E cap a s hid (.inr c) v = .pure (.of _ (.plain o), { v.1 with waits := waits, notes := notes },
        ({ v.2.1.1 with tasks := tasks, ended := ended, trail := trail }, st', v.2.1.2.2), v.2.2)) :
    Coupled (fun r r' => Bad cap r.2 ∨ (r'.1 = r.1 ∧ Rel H s r.2 r'.2)) 1 0
      (left J h H a s hid (.inr c) u) (right J h H E cap a s hid (.inr c) v) := by
  have b := r.party i
  obtain ⟨o, p', o', st', e, e', ans, minds, keeps, rest, values, count, -⟩ := rr Γ G (J a.2) (rule J h) H cap a s _
    (Two (World.plain H E).R (Engine.Hash.Ans (G := G))) _ _ i x _ v.2.1.2.1 f'.profile hb (by simpa using b.minds)
    (stands b fun _ => rfl) fun n e => by subst e; exact hx.elim
  have L := left_is o p' e
  have hx' : OnItems i (onAsk (ρ' := rule J h) (v.1.number i) x) := by cases x <;> exact hx
  have marks := memory_items (G := G) (H := H) (cap := cap) (a := a) (s := s)
    (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) hx' v.2.1.2.1
  rw [e'] at marks
  have mine : Leaves (fun y => (∀ w ∈ y.2.runs, w.live = true → w ∈ (u.1.st.party i).mind.runs) ∧ y.2.joined =
      if x = .restart i then (fun b => ((u.1.st.party i).mind.joined b).map fun _ => false) else (u.1.st.party i).mind.joined)
      (rules (J := J a.2) H a s i ((u.1.st.party i).books.map (·.req)) x (u.1.st.party i).mind) :=
    ExactSeeds.Proof.leaves_map (memory_items hx _) fun _ w => w.2.2.2
  rw [e] at mine
  obtain ⟨live, joined⟩ : (∀ w ∈ p'.runs, w.live = true → w ∈ (u.1.st.party i).mind.runs) ∧ p'.joined = _ := mine
  have usable := usable_keep (hid := hid) U f f' r (.inr c)
  rw [L] at usable
  have part (j) : (u.1.st.put i { u.1.st.party i with mind := p', notes := n }).party j =
      if j = i then { u.1.st.party i with mind := p', notes := n } else u.1.st.party j := update_apply ..
  have closed (j) : Closed H a s ((u.1.st.put i { u.1.st.party i with mind := p', notes := n }).party j) := by
    rw [part]
    split_ifs
    exacts [fun w hw l => r.closed i w (live w hw l) l, r.closed j]
  have stay := marks_keep M f f' r (st' := u.1.st.put i { u.1.st.party i with mind := p', notes := n }) ⟨fun _ => rfl,
    fun j n B e => ⟨B, by rw [part]; split_ifs with c; exacts [c ▸ e, e], rfl, rfl, fun _ => rfl⟩, fun j w hw => by
      rw [part]
      split_ifs with c
      exacts [keeps w (c ▸ hw), ⟨w, hw, rfl, fun _ => rfl⟩]⟩
  rw [right_is o' st' e', show left J h H a s hid (.inr c) u = _ from left_pure hc L u.2]
  refine Coupled.pure (.inr ⟨?_, ?_⟩)
  · rcases ans with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> rfl
  · exact rel_put r i (mind := p') (n := n) (ss := st') ⟨marks.2.2.1, values, count⟩ (fun j c => ⟨rest j c, others j c⟩)
      (by simpa using minds)
      (fun n => by
        rw [wait, joined]
        split_ifs
        · cases (u.1.st.party i).mind.joined n <;> simp
        · exact b.waits n)
      (fun n => by
        rw [joined]
        split_ifs
        · cases (u.1.st.party i).mind.joined n <;> simp
        · exact id) note
      (fun au => by rw [own.1, own'.1]; exact views _ _ _ _ _ (b.tasks au)) (by rw [own.2, own'.2]; exact closes _ _ _ _ b.ended)
      (fun au => by
        rw [own.1, own'.1]
        exact ⟨fun w hw => (fewer _ _ w hw).elim ((r.walked i au).1 w) fun e _ m => by simp [e] at m,
          fun w hw => (fewer _ _ w hw).elim ((r.walked i au).2 w) fun e _ m => by simp [e] at m⟩)
      (by rw [own.2, own'.2]; exact ⟨fun w hw => (r.shut i).1 w (fewer' _ w hw), fun w hw => (r.shut i).2 w (fewer' _ w hw)⟩)
      usable closed (fun m hm => stay.1 m (r.signed m (marks.1 ▸ hm))) fun y hy => stay.2 _ _ (r.given y (marks.2.1 ▸ hy))

/-- The claim on one ask. -/
abbrev Stepped (H : Bytes → Out) (E : Rho → Mat) (cap : ℕ) (s : Pair) (hid : G.Streams) (u : Left J h a) (v : Right J h a) (c : (J a.2).Ask) :=
  Coupled (fun r r' => Bad cap r.2 ∨ (r'.1 = r.1 ∧ Rel H s r.2 r'.2)) 1 0
    (left J h H a s hid (.inr c) u) (right J h H E cap a s hid (.inr c) v)
theorem refused_step (r : Rel H s u v) (c : (J a.2).Ask) (hc : Passes (.inr c))
    (e : Batching.honest H a s hid (.inr c) u.1.st = pure (.refused, u.1.st))
    (e' : clerk (.plain H E) (a, image a.2 s) (.inr c) v.1 = pure (.refused, v.1)) : Stepped H E cap s hid u v c := by
  rw [Stepped, show left J h H a s hid (.inr c) u = _ from left_pure hc e u.2,
    show right J h H E cap a s hid (.inr c) v = _ from right_pure e' v.2]
  exact Coupled.pure (.inr ⟨rfl, r⟩)

theorem clerk_close (pk) (i y) (k : Clerk J h a.2) : clerk (.plain H E) pk (.inr (.closeAttempt i y)) k =
    (Setup.item (k.books i) y).elim (pure (.refused, k)) fun x =>
      (fun z => (Answer.of (J a.2) z, k)) <$> ask J h (.plain H E) (.plain (.closeAttempt i (onName (k.number i) x))) := rfl
theorem clerk_drop (pk) (i n y) (k : Clerk J h a.2) : clerk (.plain H E) pk (.inr (.drop i n y)) k =
    (Setup.item (k.books i) y).elim (pure (.refused, k)) fun x =>
      (fun z => (Answer.of (J a.2) z, k)) <$> ask J h (.plain H E) (.plain (.drop i n (onName (k.number i) x))) := rfl
theorem honest_close (i y) (st : (J a.2).State) : Batching.honest H a s hid (.inr (.closeAttempt i y)) st =
    (Setup.item (st.party i).books y).elim (pure (.refused, st)) fun x => acts H a s (moved hid) st i (.plain (.closeAttempt i x)) := rfl
theorem honest_drop (i n y) (st : (J a.2).State) : Batching.honest H a s hid (.inr (.drop i n y)) st =
    (Setup.item (st.party i).books y).elim (pure (.refused, st)) fun x => acts H a s (moved hid) st i (.plain (.drop i n x)) := rfl

section Asks
variable (rr : RulesRenamed) (U : UsableStays) (M : MarksStay) (f : (J a.2).Fits a.2) (f' : G.Fits) (r : Rel H s u v)
include rr U M f f' r
/-- An ask that leaves views and notes as they are. -/
theorem plain_step (c : (J a.2).Ask) (hc : Passes (.inr c)) (i : G.H) (x : Robust.Ask Γ noRule) (hx : OnItems i x)
    (hb : Below i ((u.1.st.party i).books.map (·.req)).length x) (ne : x ≠ .restart i)
    (left_is : ∀ o p', rules (J := J a.2) H a s i ((u.1.st.party i).books.map (·.req)) x (u.1.st.party i).mind = pure (o, p') →
      Batching.honest H a s hid (.inr c) u.1.st = pure (.of _ (.plain o), u.1.st.put i { u.1.st.party i with mind := p' }))
    (right_is : ∀ o st', ideal J h H E cap a s (onAsk (v.1.number i) x) v.2.1.2.1 = pure (o, st') →
      right J h H E cap a s hid (.inr c) v = .pure (.of _ (.plain o), v.1, (v.2.1.1, st', v.2.1.2.2), v.2.2)) : Stepped H E cap s hid u v c :=
  item_step rr U M f f' r c hc i x hx hb (fun _ => id) id (fun _ _ _ _ _ => id)
    (fun _ _ _ => .inl) (fun _ _ _ _ => id) (fun _ _ => id) (u.1.st.party i).notes v.1.waits v.1.notes v.2.1.1.tasks v.2.1.1.ended
    v.2.1.1.trail ⟨fun _ => rfl, rfl⟩ ⟨fun _ => rfl, rfl⟩ (fun _ _ => ⟨fun _ => rfl, rfl, rfl, rfl⟩) (if_neg ne).symm (r.party i).notes
    left_is right_is
theorem approve_step (i m) : Stepped H E cap s hid u v (.approve i m) := by
  refine plain_step rr U M f f' r _ trivial i (.approve i m) rfl rfl nofun (fun o p' e => ?_) fun o st' e => ?_
  · show acts H a s (moved hid) u.1.st i (.plain (.approve i m)) = _
    simp only [acts, Engine.front, side, e, map_pure]; rfl
  · exact right_pass (.approve i m) rfl (fun _ _ => rfl) e
theorem closeRun_step (i n) : Stepped H E cap s hid u v (.closeRun i n) := by
  let after (b : List (J a.2).Book) (z : Notes (G := G)) := z.after i ((mem (ρ := noRule) b z).put false i n none)
  have puts {ρ : Rule} (m : G.Mem ρ) (au) : (m.put false i n none).tasks au i =
      if au = false then (m.tasks au i).set n none else m.tasks au i := by
    cases au <;> simp [Engine.Mem.put]
  refine item_step rr U M f f' r _ trivial i (.closeRun i n) rfl rfl (fun au l => if au = false then l.set n none else l) id
    (fun au _ _ _ _ w => by split_ifs; exacts [views_set n w, w])
    (fun au l o m => by split_ifs at m; exacts [List.mem_or_eq_of_mem_set m, .inl m]) (fun _ _ _ _ => id) (fun _ _ => id)
    (after (u.1.st.party i).books (u.1.st.party i).notes) v.1.waits (update v.1.notes i (after (v.1.books i) (v.1.notes i)))
    (v.2.1.1.put false i n none).tasks v.2.1.1.ended v.2.1.1.trail
    ⟨puts (mem (ρ := noRule) (u.1.st.party i).books (u.1.st.party i).notes), rfl⟩ ⟨puts _, rfl⟩
    (fun j c => ⟨fun au => by cases au <;> simp [Engine.Mem.put, update_of_ne c], rfl, rfl, update_of_ne c ..⟩) (if_neg nofun).symm
    (by rw [update_self, (r.party i).notes]; rfl) (fun o p' e => ?_) fun o st' e => ?_
  · show acts H a s (moved hid) u.1.st i (.plain (.closeRun i n)) = _
    simp only [acts, Engine.front, side, e, map_pure]; rfl
  · exact right_pass (.closeRun i n) rfl (fun _ _ => rfl) e
theorem restart_step (i) : Stepped H E cap s hid u v (.restart i) := by
  let after (z : Notes (G := G)) : Notes (G := G) := { z with
    tasks := fun au => update (fun _ => z.tasks au) i ((z.tasks au).map fun _ => none) i
    ended := update (fun _ => z.ended) i [] i, trail := update (fun _ => z.trail) i [] i }
  refine item_step rr U M f f' r _ trivial i (.restart i) rfl rfl (fun _ l => l.map fun _ => none) (fun _ => [])
    (fun _ _ _ _ _ => views_none) (fun _ _ _ m => .inr (List.mem_map.1 m).choose_spec.2.symm) (fun _ _ _ _ _ => .nil) (fun _ _ => nofun)
    (after (u.1.st.party i).notes) (update v.1.waits i fun _ => false) (update v.1.notes i (after (v.1.notes i)))
    (fun au => update (v.2.1.1.tasks au) i ((v.2.1.1.tasks au i).map fun _ => none)) (update v.2.1.1.ended i []) (update v.2.1.1.trail i [])
    ⟨fun _ => by simp only [after, update_self], by simp only [after, update_self]⟩ ⟨fun _ => update_self .., update_self ..⟩
    (fun j c => ⟨fun _ => update_of_ne c .., update_of_ne c .., update_of_ne c .., update_of_ne c ..⟩)
    ((update_self ..).trans (if_pos rfl).symm) (by rw [update_self, (r.party i).notes]) (fun o p' e => ?_) fun o st' e => ?_
  · show acts H a s (moved hid) u.1.st i (.plain (.restart i)) = _
    simp only [acts, Engine.front, side, e, map_pure]; rfl
  · exact right_pass (.restart i) rfl (fun _ _ => rfl) e
theorem closeAttempt_step (i y) : Stepped H E cap s hid u v (.closeAttempt i y) := by
  have e' := beside_item (r.party i) y
  cases e : Setup.item (u.1.st.party i).books y with
  | none => exact refused_step r _ trivial (by rw [honest_close, e]; rfl) (by rw [clerk_close, e', e]; rfl)
  | some x =>
    refine plain_step rr U M f f' r _ trivial i (.closeAttempt i x) rfl ⟨rfl, by simpa using item_lt e⟩ nofun (fun o p' w => ?_)
      fun o st' w => ?_
    · simp only [honest_close, e, Option.elim, acts, Engine.front, side, w, map_pure]; rfl
    · exact right_pass (.closeAttempt i (onName (v.1.number i) x)) (by rw [clerk_close, e', e]; rfl) (fun _ _ => rfl) w
theorem drop_step (i n y) : Stepped H E cap s hid u v (.drop i n y) := by
  have e' := beside_item (r.party i) y
  cases e : Setup.item (u.1.st.party i).books y with
  | none => exact refused_step r _ trivial (by rw [honest_drop, e]; rfl) (by rw [clerk_drop, e', e]; rfl)
  | some x =>
    refine plain_step rr U M f f' r _ trivial i (.drop i n x) rfl ⟨rfl, by simpa using item_lt e⟩ nofun (fun o p' w => ?_) fun o st' w => ?_
    · simp only [honest_drop, e, Option.elim, acts, Engine.front, side, w, map_pure]; rfl
    · exact right_pass (.drop i n (onName (v.1.number i) x)) (by rw [clerk_drop, e', e]; rfl) (fun _ _ => rfl) w
end Asks
end Items

theorem stepItem_of (rules : RulesRenamed) (usable : UsableStays) (marks : MarksStay) : StepItem := by
  intro Γ G J h H E cap a s hid f f' c u v pick r _
  rcases c with c | c
  · exact pick.elim
  cases c <;> try exact pick.elim
  case approve i m => exact Items.approve_step rules usable marks f f' r i m
  case closeRun i n => exact Items.closeRun_step rules usable marks f f' r i n
  case closeAttempt i y => exact Items.closeAttempt_step rules usable marks f f' r i y
  case drop i n y => exact Items.drop_step rules usable marks f f' r i n y
  case restart i => exact Items.restart_step rules usable marks f f' r i
end ExactSeeds.Robust.Join.Proof
