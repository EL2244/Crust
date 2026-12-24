import Block.Played.Proof.Runs
import Block.Played.Statement.Game
import Block.Joined.Proof.Given.Members
/-! # A session with corrupt parties under the rules around the engine -/
noncomputable section
namespace Block.Played.Listed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs World Tossed Outputs honest honestPart scene)
open Moulin.Engine (distM)
open MoulinBlock.Engine.Witness (Used)
open Block.Joined.Layout (kindOf opened coinOf)
open Block.Witness (table mem_pure mem_then)
open Block.Joined (Params Members Job Entry Lives rules layout handed taskOf Takes Live Opens box box_ok setup_ok)
open Block.Joined.Path (still pathString fixed_map')
open Block.Listed (Play face after admit gate entered)
open Block.Listed.Path (Plays Under Leads mem_real mem_tag look_real below_real leads_pass tosses)
attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs rounds layout
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {s : Crs (Z.setup C R)} {α : Type}

/-- The parties of a block can join in turn, from the states `J 0` to the states `J i`. Other sessions need no such step. -/
def Joins (o : ℕ) (t : Job Z C R) (live : Lives) (J : ℕ → Config (Requests.lists Q) → Prop) : Prop := ∀ i j g, (crowd t)[i]? = some j → J i g →
  match t.kind with
  | .batch _ _ old _ => ∃ y g', .token () ∈ y.2 ∧ J (i + 1) g' ∧ (some y, g') ∈ (fixed table (gate Q live (Requests.model' Q).answer
      (.step (Z.card j) (o + i) (.inl (.other (.inl (.coin (o + i) old))))) g)).support
  | _ => J (i + 1) g
/-- The count of opened tosses has grown only if the first run of a block has had a reply. -/
def Counts (o : ℕ) (t : Job Z C R) (m₀ : ℕ) (w : World (Z.setup C R)) (m : ℕ) : Prop :=
  m = m₀ ∨ kindOf t = .block ∧ ∃ a ∈ w.runs[o]?, a.dg.2 ≠ []
theorem leads_path {o : ℕ} {t : Job Z C R} {live J m₀ h coins} (hJ : Joins (Q := Q) o t live J) (hm : kindOf t = .block → m₀ < Q.blocks)
    (hh : (honest t.old).head? = some h) (hc : List.length coins < R) {p st a st'}
    (tr : Path (α := α) 0 (still (after Q Z C R) table) (·.2) (fun w c => (w.1, c)) (rules n) s (Step o t) p st a st') :
    ∀ m g, J (st.1.runs.length - o) g → Counts o t m₀ st.1 m → Leads s n p (m, st.1, (g, live), st.2 ++ coins) fun r z =>
      r = a ∧ ∃ m' g', z = (m', st'.1, (g', live), st'.2 ++ coins) ∧ J (st'.1.runs.length - o) g' ∧ Counts o t m₀ st'.1 m' := by
  have h0 := crowd_head hh
  induction tr with
  | ret a st => exact fun m g h1 h2 => .pure ⟨rfl, m, g, rfl, h1, h2⟩
  | draw b hb _ ih => exact fun m g h1 h2 => let ⟨r, hr, q⟩ := ih m g h1 h2; ⟨r, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, hr⟩, q⟩
  | @ask x k st y st' a st'' ok can _ ih =>
    intro m g h1 h2
    have go (g : Config (Requests.lists Q)) := mem_real (n := n) (s := s) (x := x)
      ((congrArg (fun p => _ ∈ (MoulinBlock.Engine.Witness.Enter.mid 0 _ p _).support) (bind_pure _)).mp (can ((g, live), coins) hc))
    refine Leads.then (p := call x) (P := fun r z => r = y ∧ ∃ m' g', z = (m', st'.1, (g', live), st'.2 ++ coins) ∧
      J (st'.1.runs.length - o) g' ∧ Counts o t m₀ st'.1 m') ?_ (by rintro _ _ ⟨rfl, m', g', rfl, a, b⟩; exact ih m' g' a b)
    rcases x with _ | ⟨j, t'⟩ | _ | _ | _ | ⟨c, r, held, off⟩ | _ <;> try exact ok.elim
    · obtain ⟨rfl, i, b, e1, e2, e3, -⟩ := ok
      have e4 : st'.1.runs.length - o = i + 1 := by rw [e3, List.length_append, e1, List.length_singleton]; omega
      have cn : Counts o t' m₀ st'.1 m := h2.imp_right fun ⟨k, a, ha, d⟩ =>
        ⟨k, a, by rw [e3, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]; exact ha, d⟩
      have := hJ i j g e2 (by rwa [e1, Nat.add_sub_cancel_left] at h1)
      obtain ⟨_ | ⟨S, home, old, K⟩ | _⟩ := t'
      · exact .call (mem_tag (·, m) (go g)) ⟨rfl, m, g, rfl, e4 ▸ this, cn⟩
      · obtain ⟨u, g', tk, j', mem⟩ := this
        refine .call (m' := m) (t' := (st'.1, (g', live), st'.2 ++ coins)) ?_ ⟨rfl, m, g', rfl, e4 ▸ j', cn⟩
        rw [admit, serve_seq, look_real, pure_bind, serve_seq, List.length_map, e1]
        refine mem_then (some (some u), st.1, (g', live), st.2 ++ coins) ?_ ?_
        · erw [below_real, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, mem, rfl⟩
        · dsimp only
          rw [if_pos ⟨u, rfl, tk⟩]; exact mem_tag (·, m) (go g')
      · exact .call (mem_tag (·, m) (go g)) ⟨rfl, m, g, rfl, e4 ▸ this, cn⟩
    · obtain ⟨i, a, b, rfl, e1, e2, e3, e4, e5⟩ := ok
      have lt := (List.getElem?_eq_some_iff.1 e1).1
      have len : st'.1.runs.length = st.1.runs.length := by rw [e4, List.length_set]
      by_cases op : Opens a.party a.dg
      · have bt : kindOf t = .block := by
          have := op.1; rw [e3] at this; obtain ⟨_ | _ | _⟩ := t <;> first | rfl | cases this
        obtain rfl : i = 0 := by_contra fun i0 => place_ne h0 e2 i0 (Option.some.inj ((e3 ▸ op.2.1).symm.trans hh))
        obtain rfl : m = m₀ := h2.resolve_right fun ⟨_, a', ha, d⟩ => d (Option.some.inj (e1.symm.trans ha) ▸ op.2.2)
        refine .call (m' := m + y.isSome.toNat) (t' := (st'.1, (g, live), st'.2 ++ coins)) ?_
          ⟨rfl, _, g, rfl, len ▸ h1, .inr ⟨bt, b, by rw [e4]; exact List.getElem?_set_self lt, e5⟩⟩
        rw [admit, serve_seq, look_real, pure_bind]
        dsimp only
        rw [if_pos ⟨_, by rw [List.getElem?_map, e1]; rfl, op⟩, if_pos (hm bt)]
        exact mem_tag (fun y => (y, m + y.isSome.toNat)) (go g)
      · refine .call (m' := m) (t' := (st'.1, (g, live), st'.2 ++ coins)) ?_ ⟨rfl, _, g, rfl, len ▸ h1, h2.imp_right fun ⟨k, a', ha, d⟩ => ⟨k, ?_⟩⟩
        · rw [admit, serve_seq, look_real, pure_bind]
          dsimp only
          rw [if_neg fun ⟨x, hx, q⟩ => by rw [List.getElem?_map, e1] at hx; cases hx; exact op q]
          exact mem_tag (·, m) (go g)
        · rw [e4]
          rcases i with _ | i
          exacts [⟨b, List.getElem?_set_self lt, e5⟩, ⟨a', (List.getElem?_set_ne (by omega)).trans ha, d⟩]
/-- A session of the path passes, and enters with some coin `k` and parts `f`. After a block all attempts are live. -/
theorem leads_session (ok : Z.Ok C) {t : Job Z C R} (ht : t.Ok) {h} (hh : (t.old.sort (· ≤ ·)).head? = some h) (hh₁ : (honest t.old).head? = some h)
    {w₀ ts κ} (u : Used w₀ ts κ) (new : t ∉ ts) (hR : t.to.isSome → κ < R) (hn : w₀.runs.length + (crowd t).length ≤ n) (v : Entry) {live coins m J g}
    (hc : List.length coins < R) (hv : kindOf t = .block → v.sid = w₀.runs.length ∧ m < Q.blocks) (hJ : Joins w₀.runs.length t live J) (h0 : J 0 g)
    (tk : ∀ g k, J (crowd t).length g → Takes Q false C g.shared.1.1 v.sid (taskOf v.key k t)) :
    Leads (pathString (box Z C R)) n (session (pathString (box Z C R)) w₀.runs.length t v) (m, w₀, (g, live), coins) fun r z => r = some () ∧
      ∃ m' w g' k f lv l, z = (m', w, entered Q false C (g', live) v.sid (taskOf v.key k t) lv f, l ++ coins) ∧ J (crowd t).length g' ∧
        (kindOf t ≠ .block → m' = m) ∧ (kindOf t = .block → ∀ a, lv a) ∧ List.length l ≤ (if t.to.isSome then 1 else 0) ∧
        Used w (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧ w.runs.length = w₀.runs.length + (crowd t).length := by
  obtain ⟨hF, hP, k, a, out, h1, h2, h3, h4⟩ := some_run (G := box Z C R) (setup_ok ok) ht (ρ := (rules n : MoulinBlock.Engine.Rules (Z.setup C R))) (by unfold rules layout; rfl)
  obtain ⟨e, l, w, b, rfl, told, hl, u', hw, tr, hb, bt, go⟩ := enters (s := pathString (box Z C R)) ht u new hR hn hh hh₁ (tosses (Q := Q)) hF hP h1 h2 h3
  rw [show (kindOf e.t).last - 3 + 7 = (kindOf e.t).last + 4 by cases kindOf e.t <;> rfl] at tr
  refine (leads_path hJ (fun q => (hv q).2) hh₁ hc tr m g (by rw [Nat.sub_self]; exact h0) (.inl rfl)).then ?_
  rintro _ _ ⟨rfl, m', g', rfl, j, cn⟩
  rw [hw, Nat.add_sub_cancel_left] at j
  obtain ⟨f, hf⟩ := (handed v (honestPart e)).support_nonempty
  have enter : (some (), entered Q false C (g', live) v.sid (taskOf v.key (coinOf e.told) e.t) (Live e.t (opened e.told)) f, l ++ coins) ∈
      (distM 0 ((still (after Q Z C R) table).enter v e ((g', live), l ++ coins))).support := by
    rw [show distM 0 ((still (after Q Z C R) table).enter v e ((g', live), l ++ coins)) = _ from Engine.Bridge.lawM_ofLaw ..,
      show (after Q Z C R).enter v e ((g', live), l ++ coins) = _ from (if_pos trivial).trans (congrArg _ (if_pos (tk g' _ j)))]
    exact (PMF.mem_support_bind_iff ..).2 ⟨f, hf, mem_pure _⟩
  refine (leads_pass hb (fun q => (hv (bt ▸ q)).1) (go v _ () _ enter)).mono fun _ _ q =>
    ⟨q.1, m', _, g', _, f, _, l, q.2, j, fun q => cn.resolve_right fun c => q c.1, fun q a => ?_, hl, u', hw⟩
  have := h4 q a
  generalize e.t = t at q
  obtain ⟨_ | _ | _⟩ := t <;> try cases q
  show ((Joined.Layout.blockFrom _ _).attempts a).isSome
  rw [Joined.Layout.blockFrom]; dsimp only; rw [told, this]; rfl
end Block.Played.Listed
