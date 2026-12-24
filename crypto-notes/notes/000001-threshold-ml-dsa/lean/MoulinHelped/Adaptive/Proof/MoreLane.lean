import MoulinHelped.Adaptive.Proof.MoreLaneOld
import MoulinHelped.Adaptive.Proof.MoreLaneDrawn
/-! # What holds on either side is kept -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

theorem Shut.linked (h : Shut D z d) (fit : G.Fit) (bears : G.Bears D) (neat : Neat g z) : d ∈ z.links.map (·.1) := by
  let _ := Bad.of (∅ : Finset (Party G))
  obtain ⟨C, hC, r⟩ := h.1
  obtain ⟨i, hi⟩ := signers_left fit bears neat.roster hC r.short.1.1
  exact neat.linked (h.2 i (r.under.t ▸ hi))
theorem whole_same (r : Round C d) (shares : ∀ no i, s₁.sharesOf no i = s.sharesOf no i) (hb : bare l₁ = bare l) (masks : n₁.masks d = n.masks d)
    (sums : ∀ e : Transcript G, e.past.length < d.past.length → e.Pre d → n₁.sums e = n.sums e) : whole g D s₁ n₁ l₁ C y d = whole g D s n l C y d := by
  have : gains g C d l₁ y.secret = gains g C d l y.secret := by simp only [gains, gain, base, hb]
  simp only [whole, this, shares, mask_congr r masks sums]
theorem shares_set {c : ℕ} {a b : OnlineRun G} (h : s.runs[c]? = some a) (e : s₁.runs = s.runs.set c b) (party : b.party = a.party) (own : b.own = a.own)
    (no : ℕ) (i : Party G) : s₁.sharesOf no i = s.sharesOf no i := by
  have key (s : State G) : s.sharesOf no i = ((s.runs.map fun b => (b.party, b.own)).find? fun b => b.1 = i ∧ b.2.1 = no).elim 0 (·.2.2) := by
    simp only [State.sharesOf, List.find?_map, Function.comp_def]; cases s.runs.find? _ <;> rfl
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [key, key, e, List.map_set, party, own]
  congr 2
  exact List.ext_getElem (by simp) fun k _ _ => by simp only [List.getElem_set, List.getElem_map]; split_ifs with q; exacts [by subst q; rfl, rfl]
theorem short_nth (u : Fin (2 ^ 21) → Twin) : cut (2 ^ 21, 2 ^ 21) (nth u) = nth u := by
  funext k
  simp only [cut, nth]
  split_ifs <;> rfl
theorem whole_short (fit : G.Fit) (ro : Roster w) (hC : C ∈ crowds w) (r : Round C d) : cut (2 ^ 21, 2 ^ 21) (whole g D s n l C y d) = whole g D s n l C y d := by
  simp only [whole, ← cutL_apply, map_add, map_sum]
  simp only [cutL_apply, fun o => (sum_short (g := g) fit ro hC r o n).1, fun o => (sum_short (g := g) fit ro hC r o n).2]
theorem wrote_ne {v : Vals} (h : ¬ (j = i ∧ d' = d)) : (wrote n d i v).sent d' j = n.sent d' j := by
  by_cases e : d' = d
  · subst e; simp only [wrote, update_self]; exact update_of_ne (fun q => h ⟨q, rfl⟩) _ _
  · simp only [wrote, update_of_ne e]
theorem wrote_self {v : Vals} : (wrote n d i v).sent d i = v := by simp only [wrote, update_self]
/-- A step at which no round closes. -/
theorem calm_lane (fit : G.Fit) (bears : G.Bears D) (h : Lane g Sx Sp ω D z n who l) (hw : z₁.w = z.w)
    (e : n₁.moved = n.moved ∧ n₁.extra = n.extra ∧ n₁.sums = n.sums) (masks : ∀ d ∈ z.links.map (·.1), n₁.masks d = n.masks d)
    (shut : ∀ d, Shut D z₁ d ↔ Shut D z d) (shares : ∀ no i, z₁.s.sharesOf no i = z.s.sharesOf no i)
    (sent : ∀ d i, z.s.Marked i d → n₁.sent d i = n.sent d i) :
    Boxed g Sx Sp (Shut D z₁) z₁.w n₁ l ∧ (Said g D z n l → ∀ C ∈ crowds z₁.w, ∀ y ∈ n₁.moved[C.no]?, ∀ d, Shut D z₁ d → C.Under d →
      ∑ i ∈ d.task.signers \ D, n₁.sent d i = whole g D z₁.s n₁ l C y d) := by
  refine ⟨h.boxed.notes (by rw [hw]) e (fun d cl => masks d (cl.linked fit bears h.neat)) shut, fun said C hC y hy d cl under => ?_⟩
  rw [shut] at cl; rw [hw] at hC; rw [e.1] at hy
  obtain ⟨C', hC', r⟩ := cl.1
  obtain rfl := h.neat.roster.apart C hC C' hC' d under r.under
  rw [whole_same r shares rfl (masks d (cl.linked fit bears h.neat)) fun _ _ _ => by rw [e.2.2], ← said.total _ hC y hy d cl under]
  exact sum_congr rfl fun i hi => sent d i (cl.2 i hi)
/-- A move of four rounds. -/
theorem turn_lane {r : t.move.Reply} (fit : G.Fit) (bears : G.Bears D') (sub : D ⊆ D') (h : Lane g Sx Sp ω D z n who l)
    (go : Goes (box G g) (moveAt ω D t.move z n) l τ ((r, z₁), n₁) l₁) (scope : Scope Sx Sp D' z₁) :
    Lane g Sx Sp ω D z₁ n₁ (who.next z (.move t.move) z₁) l₁ ∧ seen τ = [] ∧ z₁.w = z.w ∧ n₁.moved = n.moved ∧ bare l₁ = bare l ∧
      (∀ key b i, onBlocks Sx b i → tryAt l₁ key b i = tryAt l key b i) ∧ (∀ key, musAt l key ⊆ musAt l₁ key) ∧
      (∀ d i, z.s.Marked i d → n₁.sent d i = n.sent d i) ∧ (∀ d i, who d = some i → who.next z (.move t.move) z₁ d = some i) ∧
      (Said g D z n l → Said g D z₁ n₁ l₁) := by
  let _ := Bad.of (∅ : Finset (Party G))
  have bD := bears.mono sub
  have steps := go.steps
  obtain ⟨neat₁, up⟩ := move_neat fit h.tidy h.neat go
  obtain ⟨τ₂, es, tn⟩ := goes_turn go
  rw [← es]
  clear es go
  have lane (hw : z₁.w = z.w) (hm : n₁.moved = n.moved) {w₁ l₁} (b : Boxed g Sx Sp (Shut D z₁) z₁.w n₁ l₁) (dr : Drawn ω D z₁ n₁ w₁) :
      Lane g Sx Sp ω D z₁ n₁ w₁ l₁ := ⟨h.tidy.step steps, (congrArg List.toFinset steps.1).subset.trans h.sub, neat₁,
    by rw [hm, hw, dr.length, hw, ← h.drawn.length]; exact h.recs, b, dr⟩
  have still (hw : z₁.w = z.w) (marks : z₁.s.fast.marks = z.s.fast.marks) (d) : Shut D z₁ d ↔ Shut D z d := by
    simp only [Shut, State.Marked, hw, marks]
  have mono {d i} (m : z.s.Marked i d) : z₁.s.Marked i d := List.map_subset _ up.marks.subset m
  cases tn with
  | idle => rw [who_same h rfl]; exact ⟨h, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => id, fun _ _ _ => rfl, fun _ _ => id, id⟩
  | @stop u e hd =>
    obtain ⟨C, st⟩ := h.neat.start e
    set z₁ : Stand G := { z with s := u.s.called g u.a u.p, opened := z.opened ++ u.op }
    obtain ⟨b, tt⟩ := calm_lane (z₁ := z₁) (n₁ := n) fit bD h rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) (still rfl st.marks) st.own.2.2 fun _ _ _ => rfl
    rw [who_same (z₁ := z₁) h rfl]
    refine ⟨lane rfl rfl b (h.drawn.same rfl up st.marks rfl), rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => id, fun _ _ _ => rfl, fun _ _ => id,
      fun said => ⟨fun d i m => said.zero d i fun m' => m ⟨m'.1, mono m'.2⟩, said.short, tt said⟩⟩
  | @send u f k τ v s L n₁ l₁ e hd go =>
    obtain ⟨C, st⟩ := h.neat.start e
    obtain ⟨rfl, three, most, -⟩ := flow_send (st.flow ▸ hd)
    obtain ⟨rfl, pad⟩ := goes_pad.1 go
    clear go
    have hC := crowd_mem st.crowd
    have r : Round C u.a.transcript := ⟨st.under.1, st.under.2, most, st.tries⟩
    have get : (u.s.called g u.a u.p).runs[u.c]? = some u.a := by rw [called_runs]; exact st.get
    have out := st.unmarked h.neat
    have runs : s.runs = (u.s.called g u.a u.p).runs := by cases pad <;> rfl
    set z₁ : Stand G := { z with
      s := (s.flew u.c u.a (said g C u.a.party u.a.transcript) k v).2, opened := z.opened ++ u.op, links := (linked u.a z.links n).2.1 } with hz
    have shares (no i) : z₁.s.sharesOf no i = z.s.sharesOf no i := (shares_set (a := u.a)
      (b := { u.a with log := (said g C u.a.party u.a.transcript, { sum := v }) :: u.a.log }) (runs ▸ get) rfl rfl rfl no i).trans (by
      rw [← st.own.2.2]; simp only [State.sharesOf, runs])
    have step : Stepped z₁.s C u.a.party u.a.transcript :=
      ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 (runs ▸ get)).1), rfl, (st.no h.neat).symm, st.under.2, .refl _, three,
        by rw [← st.log.1]; exact Nat.lt_succ_self _⟩
    have send := fun hm => drawn_send (n₁ := n₁) st h most neat₁ up rfl hm rfl step
    have ne {d i} (m : z.s.Marked i d) : ¬ (i = u.a.party ∧ d = u.a.transcript) := fun q => out (q.1 ▸ q.2 ▸ m)
    have last : Lastly D (u.s.called g u.a u.p) u.a ↔ Lastly D z.s u.a := by simp only [Lastly, State.Marked, st.marks]
    obtain ⟨k1, k2, k3, k4, -, k6⟩ := linked_same u.a z.links n
    obtain ⟨d1, d2, d3, d4, -, d6⟩ := drew_same u.a z.links n
    have d7 (d) (hd : d ∈ z.links.map (·.1)) : (drew u.a z.links n).2.masks d = n.masks d := by rw [d6, k6 d hd]
    cases pad with
    | mute =>
      obtain ⟨dr, keep⟩ := send k1 (.inl ⟨st.marks, rfl, k2⟩)
      obtain ⟨b, tt⟩ := calm_lane (z₁ := z₁) fit bD h rfl ⟨k1, k4, k3⟩ k6 (still rfl st.marks) shares fun _ _ _ => by rw [k2]
      refine ⟨lane rfl k1 b dr, rfl, rfl, k1, rfl, fun _ _ _ _ => rfl, fun _ _ => id, fun _ _ _ => by rw [k2], keep,
        fun said => ⟨fun d i m => k2 ▸ said.zero d i fun m' => m ⟨m'.1, mono m'.2⟩, k2 ▸ said.short, tt said⟩⟩
    | game _ hD =>
      have marks : z₁.s.fast.marks = ((u.a.party, u.a.transcript), _) :: z.s.fast.marks := congrArg _ st.marks
      obtain ⟨dr, keep⟩ := send d1 (.inr ⟨_, marks, rfl, fun _ _ _ => by rw [d2], fun q => absurd hD q⟩)
      obtain ⟨b, tt⟩ := calm_lane (z₁ := z₁) fit bD h rfl ⟨d1, d4, d3⟩ d7 (fun d => and_congr_right fun _ => forall₂_congr fun i hi => by
        rw [marked_cons marks, or_iff_left fun q : i = _ ∧ d = _ => (mem_sdiff.1 hi).2 (q.1 ▸ hD)]) shares fun _ _ _ => by rw [d2]
      refine ⟨lane rfl d1 b dr, rfl, rfl, d1, rfl, fun _ _ _ _ => rfl, fun _ _ => id, fun _ _ _ => by rw [d2], keep,
        fun said => ⟨fun d i m => d2 ▸ said.zero d i fun m' => m ⟨m'.1, mono m'.2⟩, d2 ▸ said.short, tt said⟩⟩
    | free _ hD hl =>
      have marks : z₁.s.fast.marks = ((u.a.party, u.a.transcript), _) :: z.s.fast.marks := congrArg _ st.marks
      have sent (d i) (q : ¬ (i = u.a.party ∧ d = u.a.transcript)) := (wrote_ne (v := nth (drew u.a z.links n).1.2.1) q).trans (congrFun₂ d2 d i)
      obtain ⟨dr, keep⟩ := send d1 (.inr ⟨_, marks, rfl, sent, fun _ _ => wrote_self⟩)
      have shut (d) : Shut D z₁ d ↔ Shut D z d := by
        refine ⟨fun cl => ⟨cl.1, fun i hi => ((marked_cons marks).1 (cl.2 i hi)).resolve_right ?_⟩, fun cl => cl.on up⟩
        rintro ⟨-, rfl⟩
        exact hl (last.2 fun i' hi' => ((marked_cons marks).1 (cl.2 i' (mem_of_mem_erase hi'))).resolve_right fun q => ne_of_mem_erase hi' q.1)
      obtain ⟨b, tt⟩ := calm_lane (z₁ := z₁) (n₁ := wrote _ _ _ _) fit bD h rfl ⟨d1, d4, d3⟩ d7 shut shares fun d i m => sent d i (ne m)
      refine ⟨lane rfl d1 b dr, rfl, rfl, d1, rfl, fun _ _ _ _ => rfl, fun _ _ => id, fun d i m => sent d i (ne m), keep,
        fun said => ⟨fun d i m => ?_, fun d i => ?_, tt said⟩⟩
      · rw [sent d i, said.zero d i fun m' => m ⟨m'.1, mono m'.2⟩]
        rintro ⟨rfl, rfl⟩
        exact m ⟨mem_sdiff.2 ⟨(mem_sdiff.1 st.seat).1, hD⟩, (marked_cons marks).2 (.inr ⟨rfl, rfl⟩)⟩
      · by_cases q : i = u.a.party ∧ d = u.a.transcript
        · rw [q.1, q.2, wrote_self, short_nth]
        · rw [sent d i q, said.short]
    | @last S n₃ _ _ y _ hD hl close ey =>
      have marks : z₁.s.fast.marks = ((u.a.party, u.a.transcript), _) :: z.s.fast.marks := congrArg _ st.marks
      have seat : u.a.party ∈ u.a.transcript.task.signers \ D := mem_sdiff.2 ⟨(mem_sdiff.1 st.seat).1, hD⟩
      have new : ¬ Shut D z u.a.transcript := fun cl => out (cl.2 _ seat)
      have shut (d) : Shut D z₁ d ↔ Shut D z d ∨ d = u.a.transcript := by
        refine ⟨fun cl => or_iff_not_imp_right.2 fun q => ⟨cl.1, fun i hi => ((marked_cons marks).1 (cl.2 i hi)).resolve_right fun x => q x.2⟩, ?_⟩
        rintro (cl | rfl)
        · exact cl.on up
        · refine ⟨⟨C, hC, r⟩, fun i hi => (marked_cons marks).2 (or_iff_not_imp_right.2 fun q => last.1 hl i (mem_erase.2 ⟨fun x => q ⟨x, rfl⟩, hi⟩))⟩
      have ch := chain_shut fit bears sub h.neat (scope.back up)
      have ch' : Chain Sx Sp z.w fun e => Shut D z e ∨ e = u.a.transcript :=
        (funext fun d => propext (shut d) : Shut D z₁ = _) ▸ chain_shut (z := z₁) fit bears sub neat₁ scope
      obtain ⟨y₀, hy⟩ := h.record hC
      have b₂ : Boxed g Sx Sp (Shut D z) z.w (drew u.a z.links n).2 l :=
        h.boxed.notes rfl ⟨d1, d4, d3⟩ (fun d cl => d7 d (cl.linked fit bD h.neat)) fun _ => .rfl
      obtain ⟨τ', x, sm, l', go', quiet, b₃, hb, tries, mus, sums, -⟩ := b₂.close h.neat.roster ch ch' scope.few new hC r (d1 ▸ hy)
        ⟨rfl, (st.no h.neat).symm⟩ ⟨said_step g C _ _, said_sum g C _ _⟩ D (u.s.called g u.a u.p)
      obtain ⟨rfl, e', rfl⟩ := go'.quiet_eq quiet close
      cases e'
      have sent (d i) (q : ¬ (i = u.a.party ∧ d = u.a.transcript)) :=
        (wrote_ne (n := { (drew u.a z.links n).2 with extra := x, sums := sm }) (v := y) q).trans (congrFun₂ d2 d i)
      obtain ⟨dr, keep⟩ := send d1 (.inr ⟨_, marks, rfl, sent, fun _ q => absurd (last.1 hl) q⟩)
      refine ⟨lane rfl d1 (b₃.notes rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) shut) dr, quiet, rfl, d1, hb, tries, mus, fun d i m => sent d i (ne m), keep,
        fun said => ⟨fun d i m => ?_, fun d i => ?_, fun C' hC' y' hy' d cl under => ?_⟩⟩
      · rw [sent d i, said.zero d i fun m' => m ⟨m'.1, mono m'.2⟩]
        rintro ⟨rfl, rfl⟩
        exact m ⟨seat, (marked_cons marks).2 (.inr ⟨rfl, rfl⟩)⟩
      · by_cases q : i = u.a.party ∧ d = u.a.transcript
        · rw [q.1, q.2, wrote_self, ey, ← cutL_apply, map_sub, map_sum, cutL_apply, whole_short fit h.neat.roster hC r]
          exact congrArg _ (sum_congr rfl fun i _ => by rw [cutL_apply]; exact d2 ▸ said.short _ i)
        · rw [sent d i q, said.short]
      replace hy' : n.moved[C'.no]? = some y' := d1 ▸ hy'
      rcases (shut d).1 cl with cl | rfl
      · obtain ⟨C₁, hC₁, r'⟩ := cl.1
        obtain rfl := h.neat.roster.apart C' hC' C₁ hC₁ d under r'.under
        rw [whole_same (s := z.s) (n := n) (n₁ := wrote { (drew u.a z.links n).2 with extra := x, sums := sm } _ _ y) (l := l) r' shares hb (d7 d (cl.linked fit bD h.neat)) fun e _ pre => (sums e ?_).trans (congrFun d3 e),
          ← said.total _ hC' y' hy' d cl under]
        · exact sum_congr rfl fun i hi => sent d i (ne (cl.2 i hi))
        · rintro rfl
          exact new (ch.down hC cl pre r.under three)
      · obtain rfl := h.neat.roster.apart C' hC' C hC _ under r.under
        cases hy.symm.trans hy'
        rw [whole_same (s := u.s.called g u.a u.p) (n := (drew u.a z.links n).2)
          (n₁ := wrote { (drew u.a z.links n).2 with extra := x, sums := sm } _ _ y) (l := l) r (fun no i => (shares no i).trans (st.own.2.2 no i).symm) hb rfl
          fun e lt _ => sums e fun q => lt.ne (by rw [q]), ← add_sum_erase _ _ seat, wrote_self, ey,
          sum_congr rfl fun i hi => wrote_ne fun q => ne_of_mem_erase hi q.1, sub_add_cancel]
end MoulinHelped.Adaptive.More
