import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallDefs
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreGive
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallStock
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreLens
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {g : Fix G} {w : Both W} {m : ℕ} {j : Party G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (Out' lookup_mem)

theorem rights_read [Bad] (c : Extra G) (n : ¬ c matches .given ..) (σ : Under G) : rights g (extra c) σ = .pure (extraAt g c, σ) := by
  obtain ⟨d, z, u, s⟩ := σ
  cases c <;> first | exact PMF.pure_map .. | exact (n rfl).elim
/-- A loop whose steps change the shelf alone. -/
theorem loop_more {f : α → PUnit → Deeds G (ForInStep PUnit)} (Q : α → Shelf G → Prop) (mono : ∀ a u u', Q a u → OnBytes.Core.More (narrow g) u u' → Q a u') (l : List α)
    (h : ∀ a ∈ l, ∀ u, ∃ u', OnBytes.Core.More (narrow g) u u' ∧ Q a u' ∧ ∀ (c : Bad) d z s, rights g (f a ⟨⟩) (d, z, u, s) = .pure (.yield ⟨⟩, d, z, u', s)) (u : Shelf G) :
    ∃ u', OnBytes.Core.More (narrow g) u u' ∧ (∀ a ∈ l, Q a u') ∧ ∀ (c : Bad) d z s, rights g (forIn l PUnit.unit f) (d, z, u, s) = .pure (⟨⟩, d, z, u', s) := by
  induction l generalizing u with
  | nil => exact ⟨u, .refl u, nofun, fun _ _ _ _ => rights_pure ..⟩
  | cons a l ih =>
    obtain ⟨u₁, m₁, q₁, r₁⟩ := h a (.head _) u
    obtain ⟨u₂, m₂, q₂, r₂⟩ := ih (fun b mb => h b (.tail _ mb)) u₁
    refine ⟨u₂, m₁.trans m₂, fun b mb => (List.mem_cons.1 mb).elim (fun e => e ▸ mono a _ _ q₁ m₂) (q₂ b), fun c d z s => ?_⟩
    rw [List.forIn_cons]; exact (rights_then _ (r₁ c d z s)).trans (r₂ c d z s)
theorem show_key (rid p) (u : Shelf G) : ∃ y u', OnBytes.Core.More (narrow g) u u' ∧ Out' rid p u' ∧
    ∀ (c : Bad) d z s, rights g (aid (.showKey rid p)) (d, z, u, s) = .pure (y, d, z, u', s) := by
  by_cases l : u.Listed rid p
  · refine ⟨cellAt g (.key rid p), { u with keys := u.keys ++ [(rid, p, cellAt g (.key rid p))] },
      ⟨rfl, rfl, rfl, List.subset_append_left .., fun y my => (List.mem_append.1 my).imp_right fun e => by rw [List.mem_singleton.1 e]; rfl⟩,
      fun _ => ⟨_, List.mem_append_right _ (.head _), rfl⟩, fun c d z s => (rights_aid _).trans ?_⟩
    rw [Aid.under, Aid.serve, if_pos l] <;> first | exact PMF.pure_map .. | nofun
  · refine ⟨0, u, .refl u, fun e => (l e).elim, fun c d z s => (rights_aid _).trans ?_⟩
    rw [Aid.under, Aid.serve, if_neg l] <;> first | exact PMF.pure_map .. | nofun
theorem rights_settling (b : Books W) (o : Bad) (y : Moves.Held G) (u : Shelf G) : ∃ u', OnBytes.Core.More (narrow g) u u' ∧
    (∀ r ∈ b.roots, j ∈ r.2.1.parties → isBatch r.2.1 → (y.rows r.1).isSome → ∀ k ∈ @honest G o r.2.1.parties, Out' r.1 (pairOf j k) u') ∧
    ∀ (c : Bad) d z s, rights g (@settling G W b o j y) (d, z, u, s) = .pure (⟨⟩, d, z, u', s) := by
  have still {c : Bad} {x : Aid G} {a u} (e : x.under false u = pure (a, u)) (d z s) : rights g (aid x) (d, z, u, s) = .pure (a, d, z, u, s) :=
    (rights_aid _).trans (by rw [e]; exact PMF.pure_map ..)
  unfold settling
  generalize hf : (fun (x : Dig × Task G × (Party G → ℕ ⊕ ℕ)) (_ : PUnit) => _) = f
  obtain ⟨u₂, m₂, q₂, r₂⟩ := loop_more (g := g) (f := f)
    (fun r u => (y.rows r.1).isSome → ∀ k ∈ @honest G o r.2.1.parties, Out' r.1 (pairOf j k) u)
    (fun _ _ _ q mo s k mk => (q s k mk).more mo) (b.roots.filter fun r => j ∈ r.2.1.parties ∧ r.2.1 matches .batch ..) (fun ⟨rid, t, root⟩ _ u => by
      subst hf
      rcases e : y.rows rid with _ | row
      · exact ⟨u, .refl u, by simp, fun c d z s => by simp only [e]; exact rights_pure ..⟩
      obtain ⟨u', mo, q, r⟩ := loop_more (g := g) (f := fun k _ => do
          aid (.setStreams rid j k (row k).1); aid (.setStreams rid k j (row k).2); let _ ← aid (.showKey rid (pairOf j k)); pure (.yield ⟨⟩))
        (fun k u => Out' rid (pairOf j k) u) (fun _ _ _ q mo => q.more mo) (@honest G o t.parties) (fun k _ u => by
          obtain ⟨_, u', mo, q, r⟩ := show_key (g := g) rid (pairOf j k) u
          exact ⟨u', mo, q, fun c d z s => (rights_then _ (still rfl ..)).trans ((rights_then _ (still rfl ..)).trans
            ((rights_then _ (r c d z s)).trans (rights_pure ..)))⟩) u
      refine ⟨u', mo, fun _ => q, fun c d z s => ?_⟩
      simp only [e]
      refine (rights_then _ (r c d z s)).trans ?_
      rcases b.base.lookup (rid, j) with _ | p
      · exact rights_pure ..
      refine (rights_then (a := 0) (σ' := (d, z, u', s)) _ ?_).trans (rights_pure ..)
      cases p.drawn.filter fun _ => p.rounds
      exacts [rights_pure .., rights_each fun _ => still rfl ..]) u
  exact ⟨u₂, m₂, fun r mr mj bt => q₂ r (List.mem_filter.2 ⟨mr, decide_eq_true ⟨mj, isBatch_iff.symm.trans bt⟩⟩), fun c d z s => (rights_then _ (r₂ c d z s)).trans (rights_pure ..)⟩
theorem mate_pair {c : Chest G} {p k} (le : p.1 ≤ p.2) (e : c.mate j p = some k) : ¬ Opened c.vault.fallen p ∧ p = pairOf j k := by
  obtain ⟨a, b⟩ := p
  unfold Chest.mate at e; split_ifs at e with n u u'
  · cases e; cases u; exact ⟨n, by simp only [pairOf, min_eq_left le, max_eq_right le]⟩
  · cases e; cases u'; exact ⟨n, by simp only [pairOf, min_eq_right le, max_eq_left le]⟩
theorem pair_le (a b : Party G) : (pairOf a b).1 ≤ (pairOf a b).2 := min_le_max
/-- The chest after the fall, where the true streams and the wide integers are those of the table. -/
theorem rights_fell [Bad] (c : Chest G) {ref wide d z u s} (hj : j ∈ u.fallen)
    (r : ∀ x ∈ c.flowing j, rights g (ref x.1 x.2.1) (d, z, u, s) = .pure ((extraAt g (.flow x.1 j x.2.1), extraAt g (.flow x.1 x.2.1 j)), d, z, u, s))
    (r' : ∀ a th, rights g (wide a th) (d, z, u, s) = .pure (extraAt g (.wide j a th), d, z, u, s)) :
    rights g (c.fell shelved extra true j ref wide) (d, z, u, s) =
      .pure (c.fellAt g true j (fun rid k => (g.extra (.flow rid j k), g.extra (.flow rid k j))) (fun a th => g.extra (.wide j a th)), d, z, u, s) := by
  unfold Chest.fell
  refine (rights_then _ (rights_mapM (v := fun y : Named G => ((pairOf y.i y.j, y.h), g.value y)) _ fun y _ => rights_map _ (rights_value ..))).trans ?_
  refine (rights_then _ (rights_mapM (v := g.flows c.role j fun rid k => (g.extra (.flow rid j k), g.extra (.flow rid k j))) _ fun x mx => ?_)).trans ?_
  · obtain ⟨rid, k, h, b⟩ := x
    refine (rights_then _ (rights_read (.run h rid (pairOf j k) _) (by simp) _)).trans ((rights_then _ (r _ mx)).trans ?_)
    have last (x : List ((Party G × Party G) × PairStreams)) := rights_mapM (g := g) (σ := (d, z, u, s)) x fun y _ => rights_map
      (fun v => (((extraAt g (.run h rid (pairOf j k) (rising h (c.role rid) (pairOf j k))), nums h (c.role rid) y.1.1 y.1.2), update y.2 .online v),
        ((h, rid, y.1, marks h (c.role rid) y.1.1 y.1.2), y.2 .online))) (rights_read (.pad h rid y.1.1 y.1.2 (marks h (c.role rid) y.1.1 y.1.2)) (by simp) _)
    cases b
    · exact (rights_then _ (rights_read (.off h rid j k) (by simp) _)).trans
        ((rights_then _ (rights_read (.off h rid k j) (by simp) _)).trans ((rights_then _ (rights_pure ..)).trans (last _)))
    · exact (rights_then _ (rights_pure ..)).trans (last _)
  refine (rights_then _ (rights_mapM (v := fun x : Party G × Source × Dig => (g.cell (.seeds j x.2.1 x.2.2) 0, g.extra (.source j x.2.1 x.2.2), g.extra (.wide j x.2.1 x.2.2))) _ fun x _ => ?_)).trans ?_
  · refine (rights_then (a := cellAt g (.seeds j x.2.1 x.2.2)) (σ' := (d, z, u, s)) _ ((rights_aid (.seedsOf j x.2.1 x.2.2)).trans ?_)).trans
      ((rights_then _ (rights_read (.source j x.2.1 x.2.2) (by simp) _)).trans ((rights_then _ (r' ..)).trans (rights_pure ..)))
    rw [Aid.under, Aid.serve, if_pos hj] <;> first | exact PMF.pure_map .. | nofun
  exact (rights_then (a := Moves.fellAt g c.vault j) (σ' := (d, z, u, s)) _ ((rights_then _ (rights_mapM
    (v := fun x : Party G × Source => (⟨j, x.2, g.cell (.drawn j x.2), g.cell (.secret j x.2)⟩ : Drawn G)) _ fun x _ =>
      (rights_then _ (rights_cell (.drawn j x.2) _)).trans (rights_map (fun y => (⟨j, x.2, cellAt g (.drawn j x.2), y⟩ : Drawn G)) (rights_cell (.secret j x.2) _)))).trans (rights_pure ..))).trans (rights_pure ..)
namespace Both
/-- The row of a session that the fall shows. -/
theorem Falls.rows (h : w.Falls m j) {rid t root} (e : w.B.roots.lookup rid = some (t, root)) :
    (w.held j).rows rid = if j ∈ everyone t then (w.z.1.tables.lookup (sidOf t root rid)).map fun T i => (T j i, T i j) else none := by
  letI := OnBytes.Core.at' w.F
  have et : w.d.task true t = t := by cases t <;> rfl
  simp only [held, Dict.held, h.inv.runs.sids rid, e, Option.bind_some, et]
  split_ifs with c
  · exact history_row (z := (⟨[], w.z.1, w.z.2, []⟩ : Stand G)) c
  · refine Option.eq_none_iff_forall_ne_some.2 fun row q => c ?_
    obtain ⟨y, my, ey⟩ := List.mem_map.1 (lookup_mem q)
    have := of_decide_eq_true (List.mem_filter.1 my).2
    rw [show y.1 = sidOf t root rid from (Prod.mk.inj ey).1] at this; exact this
/-- The books read the true streams of each name that the fall shows. -/
theorem Falls.shown (h : w.Falls m j) (c : Bad) (σ) : ∀ x ∈ w.s.toChest.flowing j,
    rights w.g (w.B.shown j (w.held j) x.1 x.2.1) σ = .pure ((extraAt w.g (.flow x.1 j x.2.1), extraAt w.g (.flow x.1 x.2.1 j)), σ) := by
  rintro ⟨rid, k, o, b⟩ mx
  obtain ⟨d, z, u, s⟩ := σ
  rw [Books.shown]
  rcases f : ((w.held j).rows rid).filter fun _ => ∃ r ∈ w.B.roots.lookup rid, k ∈ everyone r.1 with _ | row
  · exact (rights_then _ (rights_read (.flow rid j k) (by simp) _)).trans
      ((rights_then _ (rights_read (.flow rid k j) (by simp) _)).trans (rights_pure ..))
  refine (rights_pure ..).trans (congrArg (fun y => PMF.pure (y, d, z, u, s)) ?_)
  clear c; letI := OnBytes.Core.at' w.F
  obtain ⟨f, q⟩ := Option.filter_eq_some_iff.1 f
  obtain ⟨⟨t, root⟩, e, mk⟩ := of_decide_eq_true q
  rw [h.rows e] at f
  split_ifs at f with mj
  obtain ⟨⟨n, r₀⟩, -, -, -, -, ⟨T, eT, tb⟩, S, eS, -, sub⟩ := h.inv.runs.roots rid t root e
  rw [eT] at f; cases f
  obtain ⟨no, kd⟩ : ¬ Opened w.F (pairOf j k) ∧ Kind w.s.seen rid true := by
    rcases List.mem_append.1 mx with mx | mx <;> obtain ⟨y, my, ey⟩ := List.mem_filterMap.1 mx <;> obtain ⟨k', ek, ey⟩ := Option.map_eq_some_iff.1 ey <;> cases ey
    · have n := (h.inv.names.truth y my)
      have no : ¬ Opened w.F y.1.2 := fun c => by rw [Chest.mate, if_pos c] at ek; cases ek
      obtain ⟨a, b, _, -, -, -, ey, -⟩ := n.2 no
      obtain ⟨-, ep⟩ := mate_pair (by rw [ey]; exact pair_le ..) ek
      exact ⟨ep ▸ no, n.1⟩
    · have n := (h.inv.names.offs y my)
      have no : ¬ Opened w.F y.2.1 := fun c => by rw [Chest.mate, if_pos c] at ek; cases ek
      obtain ⟨a, b, _, -, -, -, ey, -⟩ := n.2 no
      obtain ⟨-, ep⟩ := mate_pair (by rw [ey]; exact pair_le ..) ek
      exact ⟨ep ▸ no, n.1⟩
  have nb : ¬ isBatch t := fun c => by have := kd.unique h.apart.1 ⟨t, n, rfl, .inl r₀⟩; rw [c] at this; cases this
  obtain ⟨n₁, n₂⟩ := not_or.1 (mt opened_iff.2 no)
  have s₁ := sub (mem_sdiff.2 ⟨mj, mt (h.inv.static.fallen j).2 n₁⟩); have s₂ := sub (mem_sdiff.2 ⟨mk, mt (h.inv.static.fallen k).2 n₂⟩)
  have ls : w.u.Listed rid (pairOf j k) := by rcases le_total j k with v | v <;> exact ⟨S, eS, by simp [pairOf, v, s₁, s₂]⟩
  have a := tb j k ls; have b := tb k j (pair_comm j k ▸ ls)
  rw [if_neg nb] at a b
  exact Prod.ext (a no) (b (pair_comm j k ▸ no))
theorem Falls.stocking (h : w.Falls m j) : ∃ u : Shelf G, u.sown = w.u.sown ∧ u.listed = w.u.listed ∧ Stocked (narrow w.g) w.s.names (w.F ++ [j]) u ∧
    ∀ (c : Bad) z, @acts c G _ W w.g (stocking j (w.held j)) w.B (w.d, z, w.u, w.used) =
      .pure ((w.stocked j, { w.stocked j with left := w.outs j ++ w.B.left }), w.d, z, u, w.used) := by
  have ec : w.B.chest = w.s.toChest := @Static.chest (OnBytes.Core.at' w.F) G W w m (@Inv.static (OnBytes.Core.at' _) G W w m h.inv)
  obtain ⟨u, mo, q, r⟩ := rights_settling (g := w.g) (j := j) w.B (OnBytes.Core.at' w.B.chest.vault.fallen) (w.held j) w.u
  refine ⟨{ u with fallen := u.fallen ++ [j] }, mo.1, (mo.2.listed :), ?_, fun c z => ?_⟩
  · letI := OnBytes.Core.at' w.F
    have st := h.inv.static.stock.grown mo.2
    refine ⟨congrArg (· ++ [j]) st.fallen, st.keys, fun rid p nm l le op => ?_⟩
    by_cases old : Opened w.F p
    · exact st.out rid p nm l le old
    obtain ⟨S, eS, m₁, m₂⟩ := mo.2.lists.1 l
    obtain ⟨⟨t, root⟩, e⟩ := Option.ne_none_iff_exists'.1 fun e => by rw [h.inv.runs.unlisted rid e] at eS; cases eS
    obtain ⟨⟨n, r₀⟩, -, -, -, -, ⟨T, eT, -⟩, S', eS', sub, -⟩ := h.inv.runs.roots rid t root e
    have bt : isBatch t := by
      obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 nm
      simpa using (h.inv.names.names _ (lookup_mem ex)).1.unique h.apart.1 ⟨t, n, rfl, .inl r₀⟩
    cases eS.symm.trans eS'
    obtain ⟨n₁, n₂⟩ := not_or.1 old
    obtain ⟨k, mk, nk, mj, rfl⟩ : ∃ k ∈ S, k ∉ w.F ∧ j ∈ S ∧ p = pairOf j k := by
      obtain ⟨a, b⟩ := p
      rcases op with op | op
      · obtain rfl : a = j := List.mem_singleton.1 ((List.mem_append.1 op).resolve_left n₁)
        exact ⟨b, m₂, n₂, m₁, by simp [pairOf, show a ≤ b from le]⟩
      · obtain rfl : b = j := List.mem_singleton.1 ((List.mem_append.1 op).resolve_left n₂)
        exact ⟨a, m₁, n₁, m₂, by simp [pairOf, show a ≤ b from le]⟩
    refine q _ (lookup_mem e) (everyone_batch bt ▸ sub mj) bt (by rw [h.rows e, if_pos (sub mj), eT]; rfl) k ?_ l
    rw [ec]; exact OnBytes.Core.mem_honest.2 ⟨everyone_batch bt ▸ sub mk, fun c => nk ((h.inv.static.fallen k).2 c)⟩
  · have sh := h.shown c (w.d, z, { u with fallen := u.fallen ++ [j] }, w.used)
    have lit : Lit w.g (w.stocked j) w.K := h.fits.lit rfl
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ (r c _ z _))).trans
      ((acts_then _ (acts_lift (a := ()) (σ' := (w.d, z, { u with fallen := u.fallen ++ [j] }, w.used)) _ ((rights_aid (.fall j)).trans (PMF.pure_map ..)))).trans ?_))
    rw [ec]
    refine (acts_then _ (acts_lift _ (rights_mapM _ fun x mx => rights_map _ (sh x mx)))).trans ((acts_then _ (acts_lift _ (rights_fell _ (by simp) sh fun a th => ?_))).trans
      ((acts_then _ (acts_lift _ (rights_mapM (v := fun y => (w.B.formed.find? (·.1.2 = (y.1, y.2.2))).elim [] fun x =>
        [(y.1, y.2.1, y.2.2, mark w.g w.K y.2.2 x.2.seat.ring x.1.1 y.2.1 false y.1)]) _ fun y _ => ?_))).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))))
    · rw [Moves.Held.behind]; cases (w.held j).wide a th <;> exact PMF.pure_map ..
    · dsimp only
      generalize f : List.find? _ w.B.formed = o
      rcases o with _ | x
      · exact rights_pure ..
      refine rights_map _ (lit y.2.2 y.2.1 _ _ (.mark x.1.1 y.2.1 y.2.2 y.1) ?_ (pair_comm ..) (by simp) _)
      clear lit sh c; letI := OnBytes.Core.at' w.F
      have e := OnBytes.Core.lookup_of_mem h.inv.seals.once (List.mem_of_find?_eq_some f)
      have e' : x.1.2 = (y.1, y.2.2) := by simpa using List.find?_some f
      obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 ((h.inv.seals.gave x.1.1 x.1.2.1 x.1.2.2).2 (by rw [Books.Gave]; exact Option.isSome_iff_exists.2 ⟨_, e⟩))
      obtain ⟨x', ex, er⟩ := h.inv.seals.ring _ _ ea
      cases e.symm.trans ex
      have := (h.inv.seals.inside _ (lookup_mem ea)).2 y.2.1
      rw [e', ← er] at this; exact this
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
