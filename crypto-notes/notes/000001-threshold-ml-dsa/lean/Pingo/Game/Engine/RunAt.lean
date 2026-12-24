import Pingo.Game.Engine.Signer
import Pingo.Game.Engine.Start
import Pingo.Game.Engine.Join
/-! An honest run passes the engine at each table with no node at a level. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
open Pingo.Engine.Proof
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
variable {g : (z : κ.Ora) → κ.Ans z} {z : Tapes Γ × κ.Pages} {L : Layout Γ}

/-- The oracles at the table `g`. -/
def table (g : (z : κ.Ora) → κ.Ans z) (z : κ.Ora) (_ : Unit) : PMF (κ.Ans z × Unit) := .pure (g z, ())
theorem at_link {α : Type} (bad i z) (p : κ.Code α) : lawWith (table g) (p.serve ((whole κ).link bad i) z) () =
    (lawWith (at' g i z) p ()).map fun r => ((r.1, z), ()) := by
  induction p using Prog.induction_do with
  | hp a => exact (PMF.pure_map (fun r : α × Unit => ((r.1, z), ())) (a, ())).symm
  | hs _ p k ih => simp only [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.map_bind, ih]
  | hc x k ih =>
    rcases x with y | x
    · simp only [serve_seq, serve_call, Scheme.link, bind_map_left, lawWith_call_seq, at', PMF.pure_bind]
      exact (PMF.pure_bind _ _).trans (ih _)
    · simp only [serve_seq, serve_call, Scheme.link, pure_bind, lawWith_call_seq, ih, at', PMF.pure_bind]
/-- The host of the game at the table `g`. -/
def fhost (g : (z : κ.Ora) → κ.Ans z) (x : Move (whole κ)) (u : Config (whole κ) × Unit) : PMF (x.Reply × Config (whole κ) × Unit) :=
  under (table g) (model (whole κ)).answer x u
theorem fhost_step {c : Config (whole κ)} {i n x} (h : ¬ c.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)) :
    fhost g (.step i n x) (c, ()) = (lawWith (at' g i c.shared) ((c.state i).step i n x) ()).map fun r =>
      (some (r.1.1, []), ⟨c.log.add (.step i n x r.1.1 []), update c.state i r.1.2, c.shared⟩, ()) := by
  simp only [fhost, under, Model.answer, Model.static, true_and, if_pos h]
  rw [lawWith_sample_seq, PMF.pure_bind, lawWith_seq, at_link, lawWith_map]
  simp only [PMF.bind_map, PMF.map_comp, PMF.map_bind]
  exact congrArg _ (funext fun _ => by simp only [comp, lawWith_pure, PMF.pure_map]; congr; exact Subsingleton.elim _ _)

/-- The tapes stay, and no signer is corrupt. -/
def Calm' (z : Tapes Γ × κ.Pages) (L : Layout Γ) (u : Config (whole κ) × Unit) : Prop :=
  u.1.shared = z ∧ ∀ j, ¬ u.1.log.Corrupt (L.S j)
theorem round_mem {x} {u : Config (whole κ) × Unit} (hu : Calm' z L u) (new : ∀ j, (x j).isLeft → ∀ t, ¬ u.1.log.Started (L.S j) 0 t) :
    ∀ r ∈ (lawWith (fhost g) (κ.round L x) u).support, Calm' z L r.2 ∧ ∀ j, ((r.1 j, r.2.1.state (L.S j)), ()) ∈
      (lawWith (at' g (L.S j) z) ((u.1.state (L.S j)).step (L.S j) 0 (x j)) ()).support := by
  refine each_support _ (Calm' z L) (fun j v => v.1.state (L.S j) = u.1.state (L.S j) ∧ ((x j).isLeft → ∀ t, ¬ v.1.log.Started (L.S j) 0 t))
    (fun j a v => ((a, v.1.state (L.S j)), ()) ∈ (lawWith (at' g (L.S j) z) ((u.1.state (L.S j)).step (L.S j) 0 (x j)) ()).support)
    ?_ hu fun j => ⟨rfl, new j⟩
  rintro j ⟨c, ⟨⟩⟩ ⟨rfl, hc⟩ ⟨e, n⟩ r hr
  rw [lawWith_map, lawWith_call, fhost_step ⟨hc j, n⟩, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  have ne : ∀ l, l ≠ j → update c.state (L.S j) a.1.2 (L.S l) = c.state (L.S l) := fun l k => update_of_ne (L.S.injective.ne k) ..
  refine ⟨⟨rfl, fun l k => hc l ((corrupt_add ..).1 k)⟩, ?_, fun l k => ⟨fun b => ⟨(ne l k).trans b.1, fun d t s => ?_⟩, fun b d => ?_⟩⟩
  · change ((a.1.1, update c.state (L.S j) a.1.2 (L.S j)), ()) ∈ _
    rw [update_self, ← e]; exact ha
  · exact ((started_add ..).1 s).elim (b.2 d t) fun s => k (L.S.injective s.1)
  · change ((b, update c.state (L.S j) a.1.2 (L.S l)), ()) ∈ _
    rw [ne l k]; exact d

/-- All signers hold their parts and the true view `v`, and have sent on it. -/
def Along' (z : Tapes Γ × κ.Pages) (L : Layout Γ) (P : Place Γ → Finset (Party Γ) → Part) (v : κ.own.View) (o : Place Γ → κ.Sent) (c : Config (whole κ)) : Prop :=
  IsTrue (κ.lay L) v.seen (values (κ.lay L) (allOf z) v.pid) ∧ ∀ j, (c.state (L.S j)).state.desk.pool 0 = some ⟨L, j, .started v.pid⟩ ∧
    (c.state (L.S j)).view 0 = v ∧ o j = κ.sent (send (κ.lay L) j v (allOf z)) ∧ (c.state (L.S j)).state.part = P j

theorem rounds_mem (ok : κ.own.Ok) (hR : κ.own.circ.Reads) (no : Clean g L) (n : ℕ)
    {P v o} {u : Config (whole κ) × Unit} (hu : Calm' z L u) (ha : Along' z L P v o u.1) (e : v.len + n = last (G := κ.own) (κ.lay L)) :
    ∀ r ∈ (lawWith (fhost g) (κ.rounds L n o) u).support, Calm' z L r.2 ∧
      ∃ v', v'.len = last (G := κ.own) (κ.lay L) ∧ v'.pid = v.pid ∧ Along' z L P v' r.1 r.2.1 := by
  induction n generalizing v o u with
  | zero => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨hu, v, e, rfl, ha⟩
  | succ n ih =>
    intro r hr
    have lt : v.len < last (G := κ.own) (κ.lay L) := by omega
    have sum : (∑ j, ((o j).bind Sum.getLeft?).getD 0) = truth (κ.lay L) (v.len + 1) v.seen (values (κ.lay L) (allOf z) v.pid) := by
      rw [← sum_message ok]
      exact sum_congr rfl fun j _ => by rw [(ha.2 j).2.2.1, send, if_pos lt]; rfl
    set τ := truth (κ.lay L) (v.len + 1) v.seen (values (κ.lay L) (allOf z) v.pid) with hτ
    have kept : keep (κ.lay L) (v.len + 1) τ = τ := keep_term ..
    rw [Arith.rounds, sum] at hr
    obtain ⟨a, h1, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨c1, c2⟩ := round_mem hu (fun _ h => by cases h) a h1
    let y : Dig × κ.bare.Coins := g (.inr (v.len + 1, v.now, τ))
    refine ih (v := v.snoc τ y.2 y.1) c1 ⟨fun r r1 r2 => ?_, fun j => ?_⟩ (by rw [snoc_len]; omega) r hr
    · rw [snoc_seen] at r2 ⊢
      rw [List.length_append, List.length_singleton] at r2
      rw [truth, term_append hR _ _ _ _ _ r2]
      rcases r2.eq_or_lt with rfl | r2
      · rw [reply_snoc, seen_length]; rfl
      · rw [reply_append _ _ r1 (by omega)]; exact ha.1 r r1 (by omega)
    · obtain ⟨b1, b2, -, b3⟩ := ha.2 j
      have := c2 j
      rw [at_reply b1 (b2 ▸ lt) (b2 ▸ kept) no (a := y) (b2 ▸ rfl) (v := v.snoc τ y.2 y.1) (b2 ▸ rfl), PMF.mem_support_pure_iff] at this
      obtain ⟨d1, d2⟩ := Prod.mk.inj (Prod.mk.inj this).1
      rw [d2, d1]
      exact ⟨b1, by simp only [update_self], rfl, b3⟩

/-- The run after the set-up. -/
def after (C : Finset (Party Γ)) (L : Layout Γ) (y : Public Γ.X × (Party Γ → Signer κ) × Tapes Γ × κ.Pages) :=
  (κ.pool L (y.1, fun i => if i ∈ C then some (y.2.1 i) else none)).serve (model (whole κ)).answer
    ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩
/-- `Arith.Runs`, on any row that keeps a line. -/
def RunsOn (κ : Arith Γ) (L : Layout Γ) (C : Finset (Party Γ)) : Prop :=
  Lasting.OnLine Γ.row ∧ κ.Fit ∧ (∀ j, L.S j ∉ C) ∧ 0 < L.blocks.val * L.size ∧ L.blocks.val * L.size ≤ 2 ^ 16
theorem _root_.Pingo.Arith.Runs.on (h : κ.Runs L C) : RunsOn κ L C := ⟨.of_mem h.1, h.2⟩
theorem passes_at (h : RunsOn κ L C) (no : Clean g L) (y) : ∀ r ∈ (fixed g (after C L y)).support, r.2.shared = y.2.2 ∧
    (∀ j, (r.2.state (L.S j)).state.part = (y.2.1 (L.S j)).state.part) ∧ κ.Passed L r.1.2 r.2 (g (κ.name L r.1.1)) := fun r hm => by
  obtain ⟨hr, hκ, hC, p1, p2⟩ := h
  obtain ⟨p, st, z⟩ := y
  have ok : κ.own.Ok := setting_ok hr (by simp) hκ
  have good : κ.own.circ.Good := by
    obtain ⟨a, b, c⟩ := hr.chain
    have := (Pingo.Engine.circuitClaim Γ.row.active _ _ a b).1
    rwa [c] at this
  rw [← Env.law_fixed, show (Env.fixed g).law _ = (lawWith (table g) _ ()).map Prod.fst from PMF.pure_bind _ _,
    PMF.mem_support_map_iff] at hm
  obtain ⟨r, m1, rfl⟩ := hm
  rw [after, lawWith_serve, PMF.mem_support_map_iff] at m1
  obtain ⟨r, m2, rfl⟩ := m1
  obtain ⟨a, ha, m3⟩ := mem_lawWith_seq.1 m2
  clear m2
  obtain ⟨a1, a2⟩ := round_mem (z := z) ⟨rfl, fun j k => hC j ((corrupt_first p _).1 k)⟩
    (fun j _ t ⟨o, n, k⟩ => by simp at k) a ha
  obtain ⟨o, ho, m4⟩ := mem_lawWith_seq.1 m3
  clear m3
  obtain ⟨o1, o2⟩ := round_mem a1 (fun _ h => by cases h) o ho
  obtain ⟨v, hv, m5⟩ := mem_lawWith_seq.1 m4
  clear m4
  set list : Place Γ → Salt := fun j => bytesIn (a.1 j).1
  let pid : Dig := g (.inl (poolAt (L, list)))
  obtain ⟨v1, w, w1, w2, w3⟩ := rounds_mem (P := fun j => (st (L.S j)).state.part) (v := ⟨pid, []⟩) ok good.1 no _ o1 ⟨fun r r1 r2 => absurd (r1.trans r2) (by simp [View.seen]),
    fun j => by
      obtain ⟨ν, e⟩ := at_name ⟨⟨j, rfl⟩, p1, p2⟩ _ (a2 j)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have := o2 j
      rw [at_coins (pid := pid) (by simp only [e2, list, e1, bytesIn, moved, Desk.after, update_self]) rfl, PMF.mem_support_pure_iff] at this
      obtain ⟨d1, d2⟩ := Prod.mk.inj (Prod.mk.inj this).1
      rw [d2, d1]
      exact ⟨by simp only [moved, Desk.after, update_self], by simp only [update_self], rfl, by rw [e2]; rfl⟩⟩ (zero_add _) v hv
  obtain ⟨y, hy, m6⟩ := mem_lawWith_seq.1 m5
  clear m5
  obtain rfl := mem_lawWith_pure.1 m6
  clear m6
  obtain ⟨y1, y2⟩ := round_mem v1 (fun _ h => by cases h) y hy
  have lt : ¬ w.len < last (G := κ.own) (κ.lay L) := by omega
  have e' : w.seen.length = last (G := κ.own) (κ.lay L) := (seen_length w).trans w1
  have zero : delta (κ.lay L) w.seen (values (κ.lay L) (allOf z) w.pid) = 0 := by
    have := complete _ ok good.1 (κ.lay L) w.seen _ _ (by rw [e', last]; omega) e'.le w3.1
    rwa [error, if_neg (by omega)] at this
  have out := ((isTrue_iff ok good e' (fun r r1 r2 => by rw [w3.1 r r1 r2]; exact keep_term ..) _ _).1 w3.1).2
  have cs : κ.coins L z pid = curry (shownCoins w.seen) := by rw [← out, w2]; rfl
  suffices k : ∀ j, (y.2.1.state (L.S j)).state.part = (st (L.S j)).state.part ∧ (y.2.1.state (L.S j)).view 0 = w ∧
      if Unfit L z.1 (st (L.S j)).state.part pid j then (y.1 j).1 = none else ∃ b m, (y.1 j).1 = some (.roots m) ∧
        (y.2.1.state (L.S j)).state.desk.pool 0 = some ⟨L, j, .rooted ⟨pid, w.now, κ.coins L z pid, b⟩ m⟩ by
    refine ⟨y1.1, fun j => (k j).1, w.now, fun j => ?_⟩
    dsimp only
    rw [(k j).2.1, (k j).1, y1.1]
    exact ⟨w2, w1, rfl, cs.symm, (k j).2.2⟩
  intro j
  obtain ⟨b1, b2, -, b3⟩ := w3.2 j
  have sum : (∑ l ∈ univ.erase j, ((v.1 l).bind Sum.getRight?).getD 0 j) = toward (κ.lay L) w (allOf z) j j := by
    rw [← sum_toward ok _ _ _ _ zero]
    refine sum_congr (by congr) fun l hl => ?_
    rw [(w3.2 l).2.2.1, send, if_neg lt]; exact if_neg (ne_of_mem_erase hl).symm
  have := y2 j
  rw [sum, ← b2, at_verdict b1 (b2 ▸ lt), lawWith_map, PMF.mem_support_map_iff, b2] at this
  obtain ⟨x, hx, e⟩ := this
  obtain ⟨d1, d2⟩ := Prod.mk.inj (Prod.mk.inj e).1
  obtain ⟨f1, f2⟩ := at_roots _ _ _ _ x hx
  rw [← d1, ← d2]
  rw [w2, ← cs, b3] at f2
  refine ⟨f1.trans b3, b2, ?_⟩
  dsimp only [pid, poolAt] at f2 ⊢
  exact f2

end Pingo.Game.Engine
