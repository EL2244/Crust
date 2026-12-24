import KeyMoves.Proof.ShiftTools

/-! # A shift commutes with the steps of the first key, of loads and of erasure -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {σ : Shift T} {st : State T} {t t' δ : Pos T → Val T} {A : Prop} {p n : ℕ}

theorem enter_shift {K j} : Moved σ t t' A (enter D st p K j) (enter D (st.shift σ) p K j) :=
  .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.put_shift ..
theorem bear_shift {g b} : Moved σ t t' A (bear D st g b) (bear D (st.shift σ) g b) := .guard .rfl fun _ => .done (fun _ => rfl) fun _ => rfl
theorem keepFirst_shift {g} (h : A → ∀ b ∈ st.births g, ∀ K j, (st.place p).seat = some (K, j) →
      σ.first p (b.kid D g) = (D.rings K.setting.profile).off (if b.dealer then C.plus K else C.star D K b.kind b.L) j • σ.key g) :
    Moved σ t t' A (keepFirst D C k st p g) (keepFirst D C (k + σ.key) (st.shift σ) p g) := by
  refine .same (seat_shift p) ?_
  rintro ⟨K, j⟩ hK
  refine .same rfl fun b hb => .guard .rfl fun hg => .done (fun _ => rfl) fun hA => State.put_eq ?_
  obtain rfl := hg.2.1
  simp only [State.shift_place, Local.shift, update_map, Option.map_some, h hA b hb _ j (seat_of hK), Birth.point, Pi.add_apply, smul_add, add_assoc]
theorem badPoint_shift {g j} (h : A → ∀ b ∈ st.births g,
      (D.rings b.K.setting.profile).off (if b.dealer then C.plus b.K else C.star D b.K b.kind b.L) j • σ.key g = 0) :
    Moved σ t t' A (badPoint D C k st p g j) (badPoint D C (k + σ.key) (st.shift σ) p g j) :=
  .same rfl fun b hb => .guard (by simp only [State.shift_place, Local.shift, Option.isSome_map]) fun _ =>
    .done (fun hA => by simp only [Birth.point, Pi.add_apply, smul_add, h hA b hb, add_zero]) fun _ => rfl
theorem publish_shift {x G} : Moved σ t t' A (publish D st x G) (publish D (st.shift σ) x G) :=
  .guard (by simp only [State.shift_place, Local.shift, Option.map_map, comp_def]; rfl) fun _ => .done (fun _ => rfl) fun _ => rfl
theorem takeGenesis_shift (h : A → ∀ G ∈ st.gens (D.home p).1, ((st.place p).firsts G.kid).isSome → σ.stored p G.kid = σ.first p G.kid) :
    Moved σ t t' A (takeGenesis D st p) (takeGenesis D (st.shift σ) p) := by
  refine .same rfl fun G hG => .guard .rfl fun _ => .ite (by simp only [State.shift_place, Local.shift, Option.isSome_map]) (fun _ => .same rfl ?_)
    fun _ => .done (fun _ => rfl) fun _ => State.put_shift ..
  rintro ⟨K, j⟩ -
  refine .bind (f := fun y => (y.1, y.2 + σ.first p G.kid)) rfl fun y hy => .guard .rfl fun _ => .done (fun _ => rfl) fun hA => State.past_shift (State.put_eq ?_)
  rw [← h hA G hG (Option.isSome_iff_exists.2 ⟨y, hy⟩)]; rfl

theorem barePoint_shift {R su} (h : ∀ s ∈ (st.place p).setups su, ∀ K j, (st.place p).seat = some (K, j) → s.admitted = true → s.kind = .whole →
      ((st.place p).rows.lookup R).isSome → σ.stored p R = s.drawnV D δ (D.at p) su (D.forest s.K s.kind s.L) j (.shift R) (·.1.1)) :
    val (t + δ) ((st.shift σ).barePoint D p R su) = val t (st.barePoint D p R su) := by
  refine (Moves.out (g := id) (.same (admitted_shift p su) ?_)).trans (by rw [Option.map_id, id]; rfl)
  rintro ⟨s, j, y⟩ hs
  obtain ⟨⟨K, hK⟩, h₁, h₂, rfl⟩ := admitted_of hs
  refine .bind (f := fun y : Stored T => y.shift σ p R) (Local.shift_lookup _ p R) fun row hr => .guard .rfl fun hk _ => ?_
  simp only [val_map, val_drawn, Option.map_some, id, Stored.shift, h s h₁ K j hK h₂ hk (Option.isSome_iff_exists.2 ⟨row, hr⟩)]
  rw [Setup.drawnV_add _ _ _ _ _ _ _ _ _ fun _ _ => rfl, add_sub_add_right_eq_sub]
theorem hold_shift {K kid Q w} : Moved σ t t' A (st.hold D p K kid Q w) ((st.shift σ).hold D p K kid Q w) :=
  .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.put_shift ..
theorem vouch_shift {R su c} (h : val t' ((st.shift σ).barePoint D p R su) = val t (st.barePoint D p R su)) :
    Moved σ t t' A (vouch D st p R su c) (vouch D (st.shift σ) p R su c) :=
  .same (member_shift p) fun ⟨_, _, _⟩ _ => .same h fun _ _ => .guard .rfl fun _ => .done (fun _ => rfl) fun _ => rfl
theorem holdBare_shift {R su s r Q} : Moved σ t t' A (holdBare D st p R su s r Q) (holdBare D (st.shift σ) p R su s r Q) :=
  .same (member_shift p) fun ⟨_, _, _⟩ _ => .same (admitted_shift p su) fun ⟨_, _, _⟩ _ => .guard .rfl fun _ => hold_shift
theorem drawSalt_shift {R su} : Moved σ t t' A (drawSalt D st p R su) (drawSalt D (st.shift σ) p R su) :=
  .same (member_shift p) fun _ _ => .same (admitted_shift p su) fun ⟨_, _, _⟩ _ =>
    .guard (by rw [State.shift_place, Local.shift_lookup, Option.isSome_map]) fun _ => .done (fun _ => rfl) fun _ => State.put_shift ..
theorem holdPadded_shift {o e Q} : Moved σ t t' A (holdPadded D st p o e Q) (holdPadded D (st.shift σ) p o e Q) :=
  .same (member_shift p) fun ⟨_, _, _⟩ _ => .same (admitted_shift p _) fun ⟨_, _, _⟩ _ => .guard .rfl fun _ => hold_shift

theorem sendTerm_shift {o} (h : A → ∀ s ∈ (st.place p).setups o.su, ∀ K j, (st.place p).seat = some (K, j) → let name := D.H (.order o)
      σ.wire p name = σ.stored p o.source - s.drawnV D δ (D.at p) o.su (D.forest s.K s.kind s.L) j (.mask name) (·.1.1) ∧
      (D.at p).weight o.preparers.toFinset j 0 • σ.wire p name + s.paddingV D δ o.su o.preparers j (.pad name) (·.1.1) = 0) :
    Moved σ t (t + δ) A (sendTerm D st p o) (sendTerm D (st.shift σ) p o) := by
  refine .same (member_shift p) ?_
  rintro ⟨K, j, G⟩ hm
  refine .same (admitted_shift p _) ?_
  rintro ⟨s, j', y⟩ hs
  obtain ⟨-, h₁, -, rfl⟩ := admitted_of hs
  refine .same rfl ?_
  rintro ⟨nc, source, su⟩ -
  refine .bind (f := fun y : Stored T => y.shift σ p o.source) (Local.shift_lookup _ p _) fun row _ => .guard .rfl fun hg => ?_
  obtain ⟨-, rfl⟩ := Prod.mk.inj hg.2.2.1
  replace h := fun hA => h hA s h₁ K j (member_of hm).1
  have e (hA : A) : (row.shift σ p o.source).point - s.drawnV D (t + δ) (D.at p) o.su (D.forest s.K s.kind s.L) j (.mask (D.H (.order o))) (·.1.1) =
      row.point - s.drawnV D t (D.at p) o.su (D.forest s.K s.kind s.L) j (.mask (D.H (.order o))) (·.1.1) + σ.wire p (D.H (.order o)) := by
    rw [Setup.drawnV_add _ _ _ _ _ _ _ _ _ fun _ _ => rfl, (h hA).1, sub_add_sub_comm]; rfl
  refine .get (val_drawn ..) (val_drawn ..) <| .get (val_padding ..) (val_padding ..) <| .done (fun hA => ?_) fun hA => State.put_eq ?_
  · rw [e hA, Setup.paddingV_add _ _ _ _ _ _ _ _ fun _ _ => rfl, smul_add, add_add_add_comm, (h hA).2, add_zero]
  · rw [e hA]; simp only [State.shift_place, Local.shift, update_map, Option.map_some, Option.map_none]
theorem sendVerdict_shift {name e} (h : A → ∀ l ∈ (st.place p).loads name, ∀ s ∈ (st.place p).setups l.order.su, ∀ K j, (st.place p).seat = some (K, j) →
      let R := D.at p; let g := D.H (.chain name e); let α := (t (some .common, D.H (.weights g))).2; let y := D.forest s.K s.kind s.L
      let z := R.weigh α (l.wire - e); let P := l.order.preparers
      (δ (some .common, D.H (.weights g))).2 = 0 ∧ ∀ v, v ∈ P ∨ v = j →
        let b := s.drawnV D t R l.order.su y j (.blind name v) (·.1.2); let b' := s.drawnV D δ R l.order.su y j (.blind name v) (·.1.2)
        R.weight P.toFinset j 0 • ((b + b') * (z + R.weigh α (σ.wire p name)) - b * z) + s.paddingV D δ l.order.su P j (.verdict g v) (·.1.2) =
          if v = j then σ.own p name else 0) :
    Moved σ t (t + δ) A (sendVerdict D st p name e) (sendVerdict D (st.shift σ) p name e) := by
  refine .bind (f := fun l => { l with wire := l.wire + σ.wire p name, last := l.last.map fun y => (y.1, y.2 + σ.own p name) }) rfl fun l hl =>
    .same (admitted_shift p _) ?_
  rintro ⟨s, j, y⟩ hs
  obtain ⟨⟨K, hK⟩, h₁, -, rfl⟩ := admitted_of hs
  replace h := fun hA => h hA l hl s h₁ K j hK
  extract_lets R g α y z P at h
  let F (t : Pos T → Val T) (wire : T.V) (v : ℕ) : T.B := R.weight P.toFinset j 0 • (s.drawnV D t R l.order.su y j (.blind name v) (·.1.2) *
    R.weigh (t (some .common, D.H (.weights g))).2 (wire - e)) + s.paddingV D t l.order.su P j (.verdict g v) (·.1.2)
  have hF (hA : A) (v) (hv : v ∈ P ∨ v = j) : F (t + δ) (l.wire + σ.wire p name) v = F t l.wire v + if v = j then σ.own p name else 0 := by
    rw [← (h hA).2 v hv]
    simp only [F, Pi.add_apply, Prod.snd_add, (h hA).1, add_zero, add_sub_right_comm l.wire, map_add]
    rw [Setup.drawnV_add _ _ _ _ _ _ _ _ _ fun _ _ => rfl, Setup.paddingV_add _ _ _ _ _ _ _ _ fun _ _ => rfl, smul_sub]
    simp only [z, α]; abel
  refine .guard (by simp only [Option.isNone_map]) fun hl => .get (val_read ..) (val_read ..) <|
    .get (val_mapM _ _ _ (F t l.wire) fun v _ => ?_) (val_mapM _ _ _ (F (t + δ) (l.wire + σ.wire p name)) fun v _ => ?_) <|
    .get (a := F t l.wire j) (a' := F (t + δ) (l.wire + σ.wire p name) j) ?_ ?_ <| .done (fun hA => congrArg _ (List.map_congr_left fun v hv => ?_)) fun hA =>
      State.put_eq ?_
  iterate 4 simp only [val_bind, val_drawn, val_padding, val_pure, Option.bind_some]; rfl
  · obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hv
    rw [hF hA v (.inl h₁), if_neg (by simpa using h₂), add_zero]
  · rw [hF hA j (.inr rfl), if_pos rfl]; simp only [State.shift_place, Local.shift, update_map, Option.map_some]
theorem testVerdict_shift {name sum} (h : A → σ.own p name = 0) : Moved σ t t' A (testVerdict D st p name sum) (testVerdict D (st.shift σ) p name sum) := by
  refine .same (seat_shift p) ?_
  rintro ⟨K, j⟩ -
  refine .bind (f := fun l => { l with wire := l.wire + σ.wire p name, last := l.last.map fun y => (y.1, y.2 + σ.own p name) }) rfl fun l _ =>
    .bind (f := fun y => (y.1, y.2 + σ.own p name)) rfl ?_
  rintro ⟨g, own⟩ -
  have e : (st.put p { st.place p with loads := update (st.place p).loads name none }).shift σ =
      (st.shift σ).put p { (st.shift σ).place p with loads := update ((st.shift σ).place p).loads name none } :=
    State.put_eq (by simp only [State.shift_place, Local.shift, update_map, Option.map_none])
  refine .done (fun _ => rfl) fun hA => ?_
  simp only [h hA, add_zero, ← e]; split <;> rfl

theorem grow_shift {x b} : Moved σ t t' A (grow st x b) (grow (st.shift σ) x b) := .done (fun _ => rfl) fun _ => rfl
theorem see_shift : Moved σ t t' A (see D st p n) (see D (st.shift σ) p n) := .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.put_shift ..
theorem erase_shift {K R Q} : Moved σ t t' A (erase D st p K R Q) (erase D (st.shift σ) p K R Q) :=
  .same (member_shift p) fun ⟨_, _, _⟩ _ => .guard .rfl fun _ => .done (fun _ => rfl) fun _ => State.past_shift (State.put_shift ..)
theorem restart_shift : Moved σ t t' A (restart st p) (restart (st.shift σ) p) := .done (fun _ => rfl) fun _ => State.put_shift ..
theorem lose_shift {R} : Moved σ t t' A (lose st p R) (lose (st.shift σ) p R) :=
  .guard (by simp only [State.shift_place, Local.shift_lookup, Option.isSome_map]; simp only [Local.shift, Option.isSome_map]) fun _ =>
  .done (fun _ => rfl) fun _ => State.past_shift <| State.put_eq <| by
  simp only [State.shift_place, Local.shift, update_map, Option.map_none, List.filter_map, comp_def]

end KeyMoves
