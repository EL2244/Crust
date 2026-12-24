import ExactSeeds.SlotBatch.Proof.Joined.ItemRel
/-! # Asks on items keep the two games side by side -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (memory)
open Protocol (Local)

section Pure
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {H : Bytes → Out} {C : Finset G.H} {cap : ℕ} {a : Rho × Mat} {s : Pair}
  {Q : Type} {R : Q → Type}
/-- The asks of party `i` on items. -/
def OnItems (i : Fin Γ.N) : Protocol.Ask Γ.N ρ → Prop
  | .approve j _ | .closeRun j _ | .closeAttempt j _ | .drop j .. | .restart j => j = i
  | _ => False
/-- Such an ask leaves the marks and batches as they are, and ends no wait unless it is a restart. -/
theorem memory_items {i : G.H} {x : Protocol.Ask Γ.N ρ} (hx : OnItems i x) (st : Protocol.State Γ.N (Held ρ)) :
    Leaves (fun r => r.2.signed = st.signed ∧ r.2.given = st.given ∧ r.2.batches = st.batches ∧
      (r.2.party i).joined = if x = .restart i then (fun b => ((st.party i).joined b).map fun _ => false) else (st.party i).joined)
      (memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s x st) := by
  cases x <;> simp only [OnItems] at hx <;> subst hx <;> simp only [memory, Protocol.host, reduceCtorEq, if_false, if_true]
  · exact ⟨rfl, rfl, rfl, by simp⟩
  · split
    · split_ifs
      exacts [⟨rfl, rfl, rfl, by simp [Local.closeRun, Local.close]⟩, ⟨rfl, rfl, rfl, rfl⟩]
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · split_ifs
    exacts [⟨rfl, rfl, rfl, by simp [Local.close]⟩, ⟨rfl, rfl, rfl, rfl⟩]
  · split_ifs
    exacts [⟨rfl, rfl, rfl, by simp⟩, ⟨rfl, rfl, rfl, rfl⟩]
  · exact ⟨rfl, rfl, rfl, by simp⟩
end Pure

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {u : Left J h a} {v : Right J h a}

theorem Rel.fixed (r : Rel H C s u v) (i : G.H) (e : (u.1.party i).books ≠ []) : u.1.known ≠ none := by
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hB
  obtain ⟨R, hR, -⟩ := ((r.party i).record n B hn).2.1
  intro c
  exact r.desks.known.2.1 (r.tidy.named _ R hR).2.2.1 (by rw [r.known, c]; rfl)

/-- One ask on items, where `g` says how the open views change and `waits` are the new waits of the reduction. -/
theorem item_step (U : UsableStays) (M : MarksStay) (S : Set J C a k) (r : Rel H C s u v) (c : (J a.2).Ask) (i : G.H)
    (x : Protocol.Ask Γ.N noRule) (hx : OnItems i x) (hb : Below i (u.1.party i).mem.reqs.length x)
    (g : List (Option (Bool × G.Sight)) → List (Option (Bool × G.Sight))) (waits : G.H → ℕ → Bool)
    (views : ∀ φ t m l l', Views φ t m l l' → Views φ t m (g l) (g l')) (fewer : ∀ l, ∀ o ∈ g l, o ∈ l ∨ o = none)
    (others : ∀ j, j ≠ i → waits j = v.1.waits j) (wait : waits i = if x = .restart i then fun _ => false else v.1.waits i)
    (left_eq : ∀ o p', rules (J := J a.2) H C a s i (u.1.party i).mem.reqs x (u.1.party i).mind = pure (o, p') →
      host H C a s (moved C hid) (.inr c) u.1 =
        pure (.of _ (.plain o), u.1.put i { u.1.party i with mind := p', sights := g (u.1.party i).sights }))
    (right_eq : ∀ o st', memory (G := G) (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (rule J h) C cap
        (fun z => pure (H z)) a s (onAsk (v.1.number i) x) v.2.1.2 = pure (o, st') →
      right J h H E C cap a s hid (.inr c) v = .pure (.of _ (.plain o), { v.1 with waits := waits },
        ({ v.2.1.1 with runs := update v.2.1.1.runs i (g (v.2.1.1.runs i)) }, st'), v.2.2)) :
    Coupled (fun r r' => Bad C cap r.2 ∨ (r'.1 = r.1 ∧ Rel H C s r.2 r'.2)) 1 0
      (left J h H C a s hid (.inr c) u) (right J h H E C cap a s hid (.inr c) v) := by
  have b := r.party i
  obtain ⟨o, p', o', st', e, e', ans, minds, -, rest, values, count, -⟩ := rulesRenamed Γ G (J a.2) (rule J h) H C cap a s _
    (Two (World.plain H E).R (Engine.Hash.Ans (G := G))) _ _ i x _ v.2.1.2 S.runs.profile hb b.minds' b.holds
    (fun w hw => ⟨(b.usable.runs w hw).2.2.2.1, (b.usable.runs w hw).2.2.2.2.1, b.usable.unsent w hw⟩)
    fun n e => by subst e; exact hx.elim
  have L := left_eq o p' e
  have hx' : OnItems i (onAsk (ρ' := rule J h) (v.1.number i) x) := by cases x <;> exact hx
  have marks := memory_items (G := G) (H := H) (C := C) (cap := cap) (a := a) (s := s)
    (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) hx' v.2.1.2
  rw [e'] at marks
  have joined : Leaves (fun y => y.2.joined = if x = .restart i then (fun b => ((u.1.party i).mind.joined b).map fun _ => false)
      else (u.1.party i).mind.joined) (rules (J := J a.2) H C a s i (u.1.party i).mem.reqs x (u.1.party i).mind) :=
    ExactSeeds.Proof.leaves_map (memory_items hx _) fun _ w => w.2.2.2
  rw [e] at joined
  replace joined : p'.joined = _ := joined
  have usable := U Γ G (J a.2) H C a s (moved C hid) a.2 k (.inr c) u.1 S.batches
    (fun j => ⟨(r.party j).usable, _, _, (r.party j).minds⟩) fun j hj => List.eq_nil_iff_forall_not_mem.2 fun B hB =>
      let ⟨n, hn⟩ := List.getElem?_of_mem hB
      ((r.party j).record n B hn).1 hj
  have closed := hostClosed (C := C) (moved C hid) (.inr c) r.closed
  have grows := hostGrows (H := H) (C := C) (s := s) (moved C hid) (.inr c) fun j => (r.party j).usable.waiting
  rw [L] at usable closed grows
  have stay := (M Γ G J h H E C cap a s hid k S _ _ grows).2 fun j => ⟨(r.party j).usable, r.closed j, r.fixed j⟩
  rw [right_eq o' st' e', show left J h H C a s hid (.inr c) u = _ from left_pure L u.2]
  refine Coupled.pure (.inr ⟨?_, ?_⟩)
  · rcases ans with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> rfl
  · have key := r.put i (mind := p') (sights := g (u.1.party i).sights) (waits := waits) (ss := st') (T := u.2.1)
      (runs := update v.2.1.1.runs i (g (v.2.1.1.runs i))) ⟨marks.2.2.1, values, count⟩
      (fun j c => ⟨rest j c, update_of_ne c .., others j c⟩) (by simpa [Party.mem] using minds)
      (fun n => by
        rw [wait, joined]
        split_ifs
        · cases (u.1.party i).mind.joined n <;> simp
        · exact b.waits n)
      (fun n => by
        rw [joined]
        split_ifs
        · cases (u.1.party i).mind.joined n <;> simp
        · exact id)
      (by rw [update_self]; exact views _ _ _ _ _ b.sights)
      ⟨fun w hw => (fewer _ w hw).elim ((r.walked i).1 w) fun e _ m => by simp [e] at m, fun w hw => by
        rw [update_self] at hw
        exact (fewer _ w hw).elim ((r.walked i).2 w) fun e _ m => by simp [e] at m⟩
      usable closed (fun m hm => stay.1 m (r.signed m (marks.1 ▸ hm))) fun y hy => stay.2 _ _ (r.given y (marks.2.1 ▸ hy))
    rw [show v.2.2 = (u.2.1, ()) from Prod.ext r.tape rfl]
    exact key

theorem right_pass {c : (J a.2).Ask} (x : Protocol.Ask Γ.N (rule J h)) {k' m' o st'}
    (e : clerk (.plain H E) (.inr c) v.1 = (fun y => (Answer.of (J a.2) y, k')) <$> ask J h (.plain H E) (.plain x))
    (e' : ∀ up oracle, Engine.front (R₀ := (World.plain H E).R) up oracle (fun z => pure (H z)) (a, image a.2 s)
      (Engine.parties (rule J h) C cap (fun z => pure (H z)) a s hid) (.inr (.plain x)) v.2.1 = (fun y => (.plain y.1, m', y.2)) <$>
        memory (G := G) (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (rule J h) C cap (fun z => pure (H z)) a s x v.2.1.2)
    (w : memory (G := G) (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) (rule J h) C cap (fun z => pure (H z)) a s x
      v.2.1.2 = pure (o, st')) :
    right J h H E C cap a s hid (.inr c) v = .pure (.of _ (.plain o), k', (m', st'), v.2.2) :=
  right_ask e (by rw [e', w]; rfl) _
theorem views_set {φ t m} {l l' : List (Option (Bool × G.Sight))} (n : ℕ) (w : Views φ t m l l') :
    Views φ t m (l.set n none) (l'.set n none) := by
  induction w generalizing n with
  | nil => exact .nil
  | cons p q ih => cases n with
    | zero => exact .cons trivial q
    | succ n => exact .cons p (ih n)
theorem views_none {φ t m} {l l' : List (Option (Bool × G.Sight))} (w : Views φ t m l l') :
    Views φ t m (l.map fun _ => none) (l'.map fun _ => none) := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .cons trivial ih

theorem stepItem_of (U : UsableStays) (M : MarksStay) : StepItem := by
  intro Γ G J h H E C cap a s hid k S c u v pick r _
  have plain (c : (J a.2).Ask) (i : G.H) (x : Protocol.Ask Γ.N noRule) (hx : OnItems i x)
      (hb : Below i (u.1.party i).mem.reqs.length x) (ne : x ≠ .restart i) left_eq right_eq :=
    item_step (E := E) (cap := cap) (hid := hid) U M S r c i x hx hb id v.1.waits (fun _ _ _ _ _ => id) (fun _ _ => .inl)
      (fun _ _ => rfl) (if_neg ne).symm left_eq right_eq
  have refuse (c : (J a.2).Ask) (e : host H C a s (moved C hid) (.inr c) u.1 = pure (.refused, u.1))
      (e' : clerk (.plain H E) (.inr c) v.1 = pure (.refused, v.1)) :
      Coupled (fun r r' => Bad C cap r.2 ∨ (r'.1 = r.1 ∧ Rel H C s r.2 r'.2)) 1 0
        (left J h H C a s hid (.inr c) u) (right J h H E C cap a s hid (.inr c) v) := by
    rw [show left J h H C a s hid (.inr c) u = _ from left_pure e u.2,
      show right J h H E C cap a s hid (.inr c) v = _ from right_pure e' v.2]
    exact Coupled.pure (.inr ⟨rfl, r⟩)
  have len (i) : (u.1.party i).mem.reqs.length = (u.1.party i).books.length := List.length_map _
  rcases c with c | c
  · exact pick.elim
  cases c <;> try exact pick.elim
  case approve i m =>
    refine plain _ i (.approve i m) rfl rfl nofun (fun o p' e => ?_) fun o st' e => ?_
    · simp only [host, acts, Engine.front, side, e, map_pure]; rfl
    · rw [id, update_eq_self]
      exact right_pass (.approve i m) rfl (fun _ _ => rfl) e
  case closeRun i n =>
    refine item_step U M S r _ i (.closeRun i n) rfl rfl (·.set n none) v.1.waits (fun _ _ _ _ _ => views_set n)
      (fun _ _ => List.mem_or_eq_of_mem_set) (fun _ _ => rfl) (if_neg nofun).symm (fun o p' e => ?_) fun o st' e => ?_
    · simp only [host, acts, Engine.front, side, e, map_pure, Engine.Mem.put, update_self]; rfl
    · exact right_pass (.closeRun i n) rfl (fun _ _ => rfl) e
  case restart i =>
    refine item_step U M S r _ i (.restart i) rfl rfl (·.map fun _ => none) (update v.1.waits i fun _ => false)
      (fun _ _ _ _ _ => views_none) (fun _ _ m => .inr (List.mem_map.1 m).choose_spec.2.symm) (fun _ c => update_of_ne c ..)
      ((update_self ..).trans (if_pos rfl).symm) (fun o p' e => ?_) fun o st' e => ?_
    · simp only [host, acts, Engine.front, side, e, map_pure, update_self]; rfl
    · exact right_pass (.restart i) rfl (fun _ _ => rfl) e
  case closeAttempt i y =>
    have e' := (r.party i).item y
    cases e : Setup.item (u.1.party i).books y with
    | none => exact refuse _ (by simp only [host, e, Option.elim]) (by simp only [clerk, e', e, Option.elim])
    | some x =>
      refine plain _ i (.closeAttempt i x) rfl ⟨rfl, len i ▸ item_lt e⟩ nofun (fun o p' w => ?_) fun o st' w => ?_
      · simp only [host, e, Option.elim, acts, Engine.front, side, w, map_pure]; rfl
      · rw [id, update_eq_self]
        exact right_pass (.closeAttempt i (onName (v.1.number i) x)) (by simp only [clerk, e', e, Option.elim]; rfl)
          (fun _ _ => rfl) w
  case drop i n y =>
    have e' := (r.party i).item y
    cases e : Setup.item (u.1.party i).books y with
    | none => exact refuse _ (by simp only [host, e, Option.elim]) (by simp only [clerk, e', e, Option.elim])
    | some x =>
      refine plain _ i (.drop i n x) rfl ⟨rfl, len i ▸ item_lt e⟩ nofun (fun o p' w => ?_) fun o st' w => ?_
      · simp only [host, e, Option.elim, acts, Engine.front, side, w, map_pure]; rfl
      · rw [id, update_eq_self]
        exact right_pass (.drop i n (onName (v.1.number i) x)) (by simp only [clerk, e', e, Option.elim]; rfl) (fun _ _ => rfl) w
end ExactSeeds.SlotBatch.Joined.Proof
