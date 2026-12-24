import KeyMoves.Bytes.Witness.CostsLogic
import KeyMoves.Proof.StepsAll

/-! # What places hold stays short -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
variable {T : Sorts} {F : Frame T} {M : Meter F} {a ν : ℕ} {ι X : Type}

def Each (ok : X → Prop) (f : ι → Option X) : Prop := ∀ i x, f i = some x → ok x
theorem Each.none {ok : X → Prop} : Each ok fun _ : ι => none := fun _ _ => nofun
theorem Each.set [DecidableEq ι] {ok : X → Prop} {f : ι → Option X} (h : Each ok f) {i o} (ho : ∀ x ∈ o, ok x) : Each ok (update f i o) := fun j x e => by
  by_cases b : j = i
  · subst b; rw [update_self] at e; exact ho x e
  · rw [update_of_ne b] at e; exact h j x e
theorem Each.drop [DecidableEq ι] {ok : X → Prop} {f : ι → Option X} (h : Each ok f) {i} : Each ok (update f i .none) := h.set nofun
theorem Each.put [DecidableEq ι] {ok : X → Prop} {f : ι → Option X} (h : Each ok f) {i x} (hx : ok x) : Each ok (update f i (some x)) :=
  h.set fun _ e => Option.some.inj e ▸ hx
theorem Each.filter {ok : X → Prop} {f : ι → Option X} (h : Each ok f) {p} : Each ok fun i => (f i).filter p := fun i x e => h i x (Option.eq_some_of_filter_eq_some e)

variable (a) in
/-- Both lists of a run and both sets of its task are short. -/
structure RunOk (v : Invite (On T)) (t : Option (Task (On T))) : Prop where
  side : ∀ b, Up (v.side b).N a
  one : Up #((t.map Task.sets).getD (∅, ∅)).1 a
  two : Up #((t.map Task.sets).getD (∅, ∅)).2 a
variable (a) in
structure LocalOk (x : Local (On T)) : Prop where
  seat : ∀ y ∈ x.seat, Up y.1.N a
  runs : Each (fun r => RunOk a r.invite r.task) x.runs
  setups : Each (fun s => Up s.K.N a ∧ Up #s.L a) x.setups
  loads : Each (fun l => Up l.order.preparers.length a) x.loads
  rows : (x.rows.map Prod.fst).Nodup
variable (a) in
def Small (pl : Place → Local (On T)) : Prop := ∀ p, LocalOk a (pl p)
theorem small_start : Small a ({} : State (On T)).place := fun _ => ⟨nofun, .none, .none, .none, .nil⟩
variable {pl : Place → Local (On T)} {st : State (On T)} {p n : ℕ}
theorem Small.put (h : Small a pl) {x} (hx : LocalOk a x) : Small a (update pl p x) := fun q => by
  by_cases b : q = p
  · subst b; rwa [update_self]
  · rw [update_of_ne b]; exact h q
theorem Small.same (h : Small a pl) {x : Local (On T)} (e : (x.seat, x.runs, x.setups, x.loads, x.rows) = ((pl p).seat, (pl p).runs, (pl p).setups, (pl p).loads, (pl p).rows)) :
    Small a (update pl p x) := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨b, c, d, f, g⟩ := e
  exact h.put ⟨b ▸ (h p).1, c ▸ (h p).2, d ▸ (h p).3, f ▸ (h p).4, g ▸ (h p).5⟩
theorem Small.run (h : Small a st.place) {r : Run (On T)} (hr : RunOk a r.invite r.task) : Small a (st.putRun p n (some r)).place :=
  h.put ⟨(h p).1, (h p).2.put hr, (h p).3, (h p).4, (h p).5⟩
theorem Small.drop (h : Small a st.place) : Small a (st.putRun p n none).place := h.put ⟨(h p).1, (h p).2.drop, (h p).3, (h p).4, (h p).5⟩
theorem Small.setup (h : Small a st.place) {su s} (hs : Up s.K.N a ∧ Up #s.L a) :
    Small a (st.put p { st.place p with setups := update (st.place p).setups su (some s) }).place := h.put ⟨(h p).1, (h p).2, (h p).3.put hs, (h p).4, (h p).5⟩
theorem Small.load (h : Small a pl) {x : Local (On T)} {name l} (e : (x.seat, x.runs, x.setups, x.loads, x.rows) =
    ((pl p).seat, (pl p).runs, (pl p).setups, update (pl p).loads name l, (pl p).rows)) (hl : ∀ y ∈ l, Up y.order.preparers.length a) : Small a (update pl p x) := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨b, c, d, f, g⟩ := e
  exact h.put ⟨b ▸ (h p).1, c ▸ (h p).2, d ▸ (h p).3, f ▸ (h p).4.set hl, g ▸ (h p).5⟩
theorem Within.ok (W : Within F a ν) {K : Com (On T)} (h : K.Ok F.design) : Up K.N a := h.2.2.2.1.trans (W.room _)
theorem Within.flat (W : Within F a ν) {K : Com (On T)} {kind L} (h : Up K.N a) (h' : Up #L a) : Flat (F.design.forest K kind L) ν :=
  ⟨W.nodes _ _ _ _ h h', W.tops _ _ _ _⟩

variable (W : Within F a ν) (h : Small a st.place)
include h
theorem pays_seat : Pays M (seat st p) 0 fun y => Up y.1.N a := .after (costs_guard _) fun _ _ => (Pays.need _).mono fun y e => (h p).seat y e
theorem pays_member : Pays M (member st p) 0 fun y => Up y.1.N a := .after (pays_seat h) fun _ e => .after (costs_need _) fun _ _ => .pure e
theorem pays_run (s) : Pays M (run st p n s) 0 fun r => RunOk a r.invite r.task :=
  .after (pays_seat h) fun _ _ => .after (.need _) fun r e => .after (costs_guard _) fun _ _ => .pure ((h p).runs n r e)
theorem pays_rowsRun (s) : Pays M (rowsRun st p n s) 0 fun y => RunOk a y.1.invite y.1.task ∧ Up y.2.1.N a ∧ Up y.2.2.N a := .after (pays_run h s) fun r e => by
  split <;> rename_i q
  exacts [.pure ⟨e, by have := e.side false; rwa [q] at this, by have := e.side true; rwa [q] at this⟩, .failure]
theorem pays_keepRow (K j row s) : Pays M (keepRow st p K j row s) M.u fun r => Small a r.2.2.place :=
  .seq (n' := 0) (costs_hash _) fun name => .after (.guard _) fun _ g => .pure (by
    refine h.put ⟨(h p).1, (h p).2, (h p).3, (h p).4, ?_⟩
    rw [List.map_append, List.nodup_append]
    refine ⟨(h p).5, by simp, fun x hx y hy e => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    exact absurd (List.lookup_eq_none_iff.1 (Option.isNone_iff_eq_none.1 g) z hz) (by simp [e, hy]))
theorem pays_hold (ev K kid) {Q} (hQ : Up #Q a) (w) : Pays M (hold st ev p K kid Q w) (a * (2 * M.u)) fun r => Small a r.2.2.place :=
  .seq (n' := 0) (costs_all (up_rising hQ) fun _ _ => costs_signed ..) fun _ => .pure (by exact h.same rfl)
theorem costs_passing (s X) {Q k} (hQ : Up #Q k) : Costs M (passing st p s X Q) (M.u + k * (5 * M.u)) :=
  .after (pays_member h) fun _ _ => .seq (costs_hash _) fun _ => .after (costs_guard _) fun _ _ => .seq (n' := 0) (costs_all (up_rising hQ) fun _ _ =>
    .after (costs_need _) fun c _ => .le (.seq (n := M.u) (by cases c.2; exacts [(costs_pure _).le (Nat.zero_le _), costs_meets ..]) fun _ =>
      .seq (costs_saltOf ..) fun _ => .seq (costs_meets ..) fun _ => costs_pure _) (by omega)) fun _ => costs_pure _
theorem up_named {l : List ℕ} (hl : Up l.length a) : Up ((st.place p).rows.filter (·.1 ∈ l)).length a := by
  refine le_trans ?_ hl
  rw [← List.length_map Prod.fst]
  refine (List.subperm_of_subset ((h p).rows.sublist (List.filter_sublist.map _)) fun x hx => ?_).length_le
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  simpa using (List.mem_filter.1 hy).2
theorem pays_same {C k} {x : Act (On T)} (hx : match x with
      | .bear .. | .takeGenesis .. | .dropSetup .. | .grow .. | .see .. | .erase .. | .restart .. | .lose .. | .point .. => True
      | _ => False) : Pays M (same (KeyMoves.step F.design C k x st)) 0 fun r => Small a r.2.2.place := by
  refine .map ((Pays.need _).mono fun r e => ?_)
  obtain ⟨o, s⟩ := r
  cases Did.of_val e <;> first
    | exact hx.elim | exact h | exact h.same rfl
    | exact h.put ⟨(h _).1, (h _).2, (h _).3, (h _).4, List.nodup_singleton _⟩
    | exact h.put ⟨(h _).1, (h _).2, (h _).3.drop, (h _).4.filter, (h _).5⟩
    | exact h.put ⟨(h _).1, .none, .none, .none, .nil⟩
    | exact h.put ⟨(h _).1, .none, (h _).3, .none, (h _).5⟩
    | exact h.put ⟨(h _).1, (h _).2, (h _).3, (h _).4, (h _).5.sublist (List.filter_sublist.map _)⟩
include W
theorem pays_setupRun (s) : Pays M (setupRun st p n s) 0 fun y => RunOk a y.1.invite y.1.task ∧ Up y.2.1.N a ∧ Flat y.2.2.2 ν := .after (pays_run h s) fun r e => by
  split <;> rename_i q
  · have := e.side false
    rw [q] at this
    exact .pure ⟨e, this, W.flat this e.one⟩
  · exact .failure
theorem pays_admitted (su) : Pays M (admitted st p su) 0 fun y => Up y.1.K.N a ∧ Up #y.1.L a ∧ Flat y.2.2 ν :=
  .after (pays_seat h) fun _ _ => .after (.need _) fun s e => .after (costs_guard _) fun _ _ =>
    let g := (h p).setups su s e; .pure ⟨g.1, g.2, W.flat g.1 g.2⟩
theorem pays_seedAt (su U) : Pays M (seedAt st p su U) 0 fun y => Flat y.2 ν :=
  .after (pays_admitted W h su) fun _ e => .after (costs_guard _) fun _ _ => .pure e.2.2
theorem costs_barePoint (R su) : Costs M (barePoint st p R su) (ν * (2 * M.u)) :=
  .after (pays_admitted W h su) fun _ e => .after (costs_need _) fun _ _ => .after (costs_guard _) fun _ _ => costs_map (costs_drawn _ _ _ e.2.2 ..)

end KeyMoves.Bytes.Witness
