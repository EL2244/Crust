import DealtWrap.Protocol.Proof.Views
/-! # A step of one party on one attempt, and what it leaves as it was -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] onVec onDig star check lock setValues
variable {S : Setting} {g : Ctx S}

/-! ## Records -/
theorem put_same (l : Log S) (a i x) : (l.put a i x).records a = update (l.records a) i (some x) := update_self ..
theorem put_self (l : Log S) (a i x) : (l.put a i x).records a i = some x := by rw [put_same, update_self]
theorem put_other (l : Log S) {a b} (h : b ≠ a) (i x) : (l.put a i x).records b = l.records b := update_of_ne h ..
theorem put_ne (l : Log S) (a) {i k} (h : k ≠ i) (x) : (l.put a i x).records a k = l.records a k := by rw [put_same, update_of_ne h]
theorem all_other {l : Log S} {a b} (h : b ≠ a) (i x s p) : (l.put a i x).All s b p ↔ l.All s b p := by
  simp only [Log.All, put_other l h]
theorem all_put {l : Log S} {a i x s p} (h : ∀ y ∈ l.records a i, x.req = y.req) (all : l.All s a p) : (l.put a i x).All s a p :=
  fun k hk => by
    obtain ⟨y, hy, py⟩ := all k hk
    by_cases e : k = i
    · subst e; exact ⟨x, put_self .., h y hy ▸ py⟩
    · exact ⟨y, (put_ne l a e x).trans hy, py⟩
theorem all_same {l : Log S} {a i x y s p} (hy : l.records a i = some y) (h : x.req = y.req) :
    (l.put a i x).All s a p ↔ l.All s a p := ⟨fun all k hk => by
  obtain ⟨z, hz, pz⟩ := all k hk
  by_cases e : k = i
  · subst e; rw [Option.mem_def, put_self] at hz; cases hz; exact ⟨y, hy, h ▸ pz⟩
  · exact ⟨z, (put_ne l a e x).symm.trans hz, pz⟩, all_put fun z hz => by cases hy.symm.trans hz; exact h⟩
theorem Log.All.any {l : Log S} {s a p} (h : l.All s a p) : l.All s a fun _ => True := fun k hk => (h k hk).imp fun _ y => ⟨y.1, trivial⟩

/-! ## Two spots with the same shares -/
structure Same (g : Ctx S) (p p' : Spot S) : Prop where
  (real : p'.real g = p.real g) (kw : p'.kw = p.kw) (ctW : p'.x.ctW = p.x.ctW) (ctV : p'.x.ctV = p.x.ctV) (dgV : p'.x.dgV = p.x.dgV)
  (dg : p'.x.dg = p.x.dg) (w : p'.w = p.w) (key : p'.key g = p.key g)
theorem mask_calm {p : Spot S} {i} (h : ∀ y ∈ p.recs i, ∀ c psi, y.step ≠ .locked c psi) : p.mask g i = (p.ht.2 i).2 := by
  unfold Spot.mask
  split
  · exact (h _ (by assumption) _ _ rfl).elim
  · rfl
theorem key_calm {p : Spot S} (h : ∀ y ∈ p.recs p.ring.G.star, ∀ c psi, y.step ≠ .locked c psi) : p.key g = p.ht.1.1 := by
  unfold Spot.key
  split
  · exact (h _ (by assumption) _ _ rfl).elim
  · rfl
/-- A step before the lock, which keeps the shares of `k_w`. -/
theorem same_calm {p p' : Spot S} {i} {rec : Record S} (ring : p'.ring = p.ring) (outside : p'.x.outside = p.x.outside)
    (ctW : p'.x.ctW = p.x.ctW) (ctV : p'.x.ctV = p.x.ctV) (dgV : p'.x.dgV = p.x.dgV) (dg : p'.x.dg = p.x.dg) (xi : p'.x.xi = p.x.xi)
    (sent : p'.x.sent = p.x.sent) (w : p'.w = p.w) (recs : p'.recs = update p.recs i (some rec)) (part : ∀ l, p'.part l = p.part l)
    (κ : p'.ht.1.1 = p.ht.1.1) (R : ∀ l, (p'.ht.2 l).2 = (p.ht.2 l).2)
    (old : ∀ y ∈ p.recs i, ∀ c psi, y.step ≠ .locked c psi) (new : ∀ c psi, rec.step ≠ .locked c psi) : Same g p p' := by
  have new' : ∀ y ∈ p'.recs i, ∀ c psi, y.step ≠ .locked c psi := fun y hy => by
    rw [recs, update_self] at hy; cases hy; exact new
  have bare (l) : p'.bare l = p.bare l := by rw [Spot.bare, Spot.bare, part, xi]
  have mask (l) : p'.mask g l = p.mask g l := by
    by_cases c : l = i
    · subst c; rw [mask_calm old, mask_calm new', R]
    · simp only [Spot.mask, recs, update_of_ne c, ring, sent, bare, R]
  have raw (l) : p'.raw g l = p.raw g l := by rw [Spot.raw, Spot.raw, part, xi, mask]
  have others : p'.others g = p.others g := by simp only [Spot.others, ring, outside, raw]
  have kw : p'.kw = p.kw := by simp only [Spot.kw, ring, outside, part]
  have total (k) : p'.totalAt k = p.totalAt k := by rw [Spot.totalAt, Spot.totalAt, kw, w, ring, dg]
  have key : p'.key g = p.key g := by
    by_cases c : p.ring.G.star = i
    · rw [key_calm (p := p) (by rw [c]; exact old), key_calm (p := p') (by rw [ring, c]; exact new'), κ]
    · simp only [Spot.key, recs, ring, update_of_ne c, sent, others, total, κ]
  have share : p'.share g = p.share g := funext fun l => by rw [Spot.share, Spot.share, ring, key, total, others, raw]
  exact ⟨by rw [Spot.real, Spot.real, share, dg, w], kw, ctW, ctV, dgV, dg, w, key⟩
theorem share_part (p : Spot S) (star : p.ring.G.star ∈ honest p.ring.G.members) (i) : (p.share g i).1.1 = p.part i := by
  rw [Spot.share]
  split_ifs with c
  · have : (p.others g).1.1 = p.x.outside.1.1 + ∑ l ∈ (honest p.ring.G.members).erase p.ring.G.star, p.part l := by
      simp only [Spot.others, Prod.fst_add, Prod.fst_sum, Spot.raw]
    rw [Prod.fst_sub, Prod.fst_sub, this, c]
    change p.kw - _ = _
    rw [Spot.kw, ← add_sum_erase _ _ star]
    abel
  · rfl

/-! ## Near states -/
/-- The points of an attempt at which the simulator may set a value. -/
def Oracle.At (a : Slot S) : Oracle S → Prop | .padW b _ | .padV b _ | .dig b .. | .stream b _ => b = a | _ => False
/-- The state `j'` follows `j` by a step of the party `i` on the attempt `a`. -/
structure Near (j j' : Ideal S) (a : Slot S) (i : Party S) (rec : Record S) (x' : Stored S) : Prop where
  sets : j'.1.sets = j.1.sets
  stores : j'.1.stores = update j.1.stores a (some x')
  log : j'.1.log = j.1.log.put a i rec
  table : ∀ z, ¬ z.At a → j'.1.table z = j.1.table z
  ghost : ∀ b, b ≠ a → j'.2.2 b = j.2.2 b
  longer : j.2.1.held.length ≤ j'.2.1.held.length
  held : ∀ b, b ≠ a → ∀ y ∈ j.1.stores b, ∀ n e, y.settled = some (.spoiled n e) → j'.2.1.held[n]? = j.2.1.held[n]?
variable {j j' : Ideal S} {a : Slot S} {i : Party S} {rec : Record S} {x x' : Stored S} {G : Group S} {N n n' : ℕ}
/-- The spot of a stored attempt. -/
abbrev Ideal.at (j : Ideal S) (h : Hid S) (a : Slot S) (G : Group S) (x : Stored S) : Spot S :=
  ⟨⟨G, j.1.log.vector a.1, h.1 a.1⟩, x, j.1.log.records a, (j.2.2 a).getD (h.2 a).1.2, h.2 a⟩
theorem spot_of (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x) (h) : j.spot h a = some (j.at h a G x) := by
  simp only [Ideal.spot, Ideal.ring, hG, hx, Option.map_some, Option.bind_some]
theorem real_sets (hG : j.1.sets a.1 = some G) (h) : (j.real g h).1.sets a.1 = some (Ring.real g ⟨G, j.1.log.vector a.1, h.1 a.1⟩) := by
  simp only [Ideal.real, Ideal.ring, hG, Option.map_some]
theorem real_entries (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x) (h) :
    (j.real g h).1.entries a = some ((j.at h a G x).real g) := by simp only [Ideal.real, spot_of hG hx, Option.map_some]
theorem real_unset (hG : j.1.sets a.1 = none) (h) : (j.real g h).1.sets a.1 = none := by simp only [Ideal.real, Ideal.ring, hG, Option.map_none]
theorem real_unstored (hx : j.1.stores a = none) (h) : (j.real g h).1.entries a = none := by
  simp only [Ideal.real, Ideal.spot, hx, Option.map_none, Option.bind_fun_none]

namespace Near
variable (H : Near j j' a i rec x')
include H
theorem potential (hx : j.1.stores a = some x) : Ψ j' = Ψ j := by
  have e (b) : j'.1.stores b = none ↔ j.1.stores b = none := by
    rw [H.stores]
    by_cases c : b = a
    · subst c; simp [hx]
    · rw [update_of_ne c]
  have early (z) : j'.1.Early z ↔ j.1.Early z := by cases z <;> simp only [Sim.Early, e, H.sets]
  unfold Ψ
  congr 2
  refine congrArg _ (Set.ext fun z => ?_)
  simp only [Set.mem_ofPred_eq, early]
  refine and_congr_left fun hz => ?_
  rw [H.table z fun c => ?_]
  cases z <;> first | exact c | (cases (c : _ = a); cases hx.symm.trans hz)
theorem real (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x) {h h' : Hid S} (h1 : h'.1 = h.1)
    (h2 : ∀ b, b ≠ a → h'.2 b = h.2 b) (same : Same g (j.at h a G x) (j'.at h' a G x'))
    (tab : ∀ z, j'.1.table z = j.1.table z ∨ (j.dealt g h z).isSome) :
    j'.real g h' = ({ (j.real g h).1 with log := j.1.log.put a i rec }, (j.real g h).2) := by
  have ring (m) : j'.ring h' m = j.ring h m := by simp only [Ideal.ring, H.sets, H.log, h1]; rfl
  have other (b) (c : b ≠ a) : j'.spot h' b = j.spot h b := by
    simp only [Ideal.spot, ring, H.stores, update_of_ne c, H.log, put_other _ c, H.ghost b c, h2 b c]
  have here := spot_of (j := j') (H.sets ▸ hG) (show j'.1.stores a = some x' by rw [H.stores, update_self]) h'
  have there := spot_of hG hx h
  have dealt (z) : j'.dealt g h' z = j.dealt g h z := by
    rcases z with ⟨b, k⟩ | ⟨b, k⟩ | _ | ⟨b, k, ct, d⟩ | ⟨b, k⟩ | _ | ⟨m, k⟩ <;> try rfl
    any_goals (simp only [Ideal.dealt, ring]; done)
    all_goals
      by_cases c : b = a
      · subst c
        generalize j.at h b G x = p at there same
        generalize j'.at h' b G x' = p' at here same
        simp only [Ideal.dealt, here, there, Option.bind_some, same.kw, same.ctW, same.ctV, same.dgV, same.dg, same.w, same.key]
      · simp only [Ideal.dealt, other b c]
  refine Prod.ext ?_ (funext fun z => ?_)
  · have e : (fun b => (j'.spot h' b).map (·.real g)) = fun b => (j.spot h b).map (·.real g) := funext fun b => by
      by_cases c : b = a
      · subst c; rw [here, there, Option.map_some, Option.map_some, same.real]
      · rw [other b c]
    simp only [Ideal.real, ring, e, H.log]
  · change (j'.dealt g h' z).or (j'.1.table z) = (j.dealt g h z).or (j.1.table z)
    rw [dealt]
    rcases tab z with e | e
    · rw [e]
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 e
      rw [hv]; rfl
theorem taken (hx : j.1.stores a = some x) (dg : x'.dg = x.dg)
    (value : ∀ z d, j'.1.table.value z = some d → j.1.table.value z = some d ∨ d = x.dg) : j'.1.Taken ⊆ j.1.Taken := by
  rintro d (⟨z, hz⟩ | ⟨b, y, hy, rfl⟩)
  · exact (value z d hz).elim (fun e => .inl ⟨z, e⟩) fun e => .inr ⟨a, x, hx, e.symm⟩
  · rw [H.stores] at hy
    by_cases c : b = a
    · subst c; rw [update_self] at hy; cases hy; exact .inr ⟨_, x, hx, dg.symm⟩
    · rw [update_of_ne c] at hy; exact .inr ⟨b, y, hy, rfl⟩
theorem inv (I : Inv g N n j) (hG : j.1.sets a.1 = some G) (hx : j.1.stores a = some x) (dg : x'.dg = x.dg)
    (value : ∀ z d, j'.1.table.value z = some d → j.1.table.value z = some d ∨ d = x.dg)
    (slot : rec.req.slot = a) (rq : j.1.table (.request rec.req) = some rec.rq)
    (mem : i ∈ honest G.members ∧ (G.holds ∨ i ∈ j.1.log.ready a.1))
    (ball : ∀ c, ((∃ k dgV w1, rec.step = .picked k dgV w1 c) ∨ ∃ psi, rec.step = .locked c psi) → ∃ o, c = sampleInBall o)
    (req : ∀ y ∈ j.1.log.records a i, rec.req = y.req) (kept : ∀ w ∈ j.2.2 a, w ∈ j'.2.2 a) (here : TryInv g j' a G x')
    (spoils : j'.1.spoils = j'.2.1.held.length)
    (places : ∀ m e, x'.settled = some (.spoiled m e) → ∀ b, b ≠ a → ∀ y ∈ j.1.stores b, ∀ e', y.settled ≠ some (.spoiled m e'))
    (log : ∀ e ∈ j'.2.1.log, e ∈ j.2.1.log ∨ ∃ w ∈ j'.2.2 a,
      j'.1.log.All (honest G.members) a (· = ⟨e.1, a, x.dg⟩) ∧ e.2 = (g.signed e.1 w).2) : Inv g N n j' := by
  have at' : j'.1.stores a = some x' := by rw [H.stores, update_self]
  have off (b) (c : b ≠ a) : j'.1.stores b = j.1.stores b := by rw [H.stores, update_of_ne c]
  have binds (z : Oracle S) (b : z.Binds) : j'.1.table.value z = j.1.table.value z := by
    cases z <;> first | exact b.elim | exact H.table _ id
  refine ⟨le_trans (add_le_add (Set.encard_le_encard (H.taken hx dg value)) le_rfl) I.room,
    fun z z' d b b' => by rw [binds z b, binds z' b']; exact I.apart z z' d b b', fun m G' hm => ?_,
    by rw [H.sets, H.log]; exact I.vectors, by rw [H.sets, H.log]; exact I.ready, fun b hb => ?_, fun b hb => ?_, fun b l y hy => ?_,
    fun b G' hG' y hy => ?_, spoils, fun b b' m e e' y hy y' hy' s s' => ?_, fun e he => ?_⟩
  · have := I.sets m G' (H.sets ▸ hm)
    exact ⟨this.star, this.size, this.loads, this.sum, fun c l => (H.table _ id).trans (this.set c (by rw [H.log] at l; exact l)),
      fun c l κ => by rw [H.table _ id]; exact this.shut c (by rw [H.log] at l; exact l) κ⟩
  · rw [H.sets]
    by_cases c : b = a
    · subst c; rw [hG]; nofun
    · exact I.stores b (off b c ▸ hb)
  · by_cases c : b = a
    · subst c; cases at'.symm.trans hb
    · rw [H.ghost b c]; exact I.unstored b (off b c ▸ hb)
  · have st : j.1.stores b ≠ none → j'.1.stores b ≠ none := fun s => by
      by_cases c : b = a
      · subst c; rw [at']; nofun
      · rwa [off b c]
    rw [H.sets, H.table _ id, H.log]
    rw [H.log] at hy
    by_cases c : b = a ∧ l = i
    · obtain ⟨rfl, rfl⟩ := c
      rw [Option.mem_def, put_self] at hy
      cases hy
      exact ⟨by rw [at']; nofun, slot, rq, fun G' e => by cases hG.symm.trans e; exact mem, ball⟩
    · have : y ∈ j.1.log.records b l := by
        by_cases c' : b = a
        · subst c'; rwa [Option.mem_def, put_ne _ _ fun e => c ⟨rfl, e⟩] at hy
        · rwa [put_other _ c'] at hy
      obtain ⟨a1, a2⟩ := I.records b l y this
      exact ⟨st a1, a2⟩
  · by_cases c : b = a
    · subst c
      cases at'.symm.trans hy
      cases (H.sets ▸ hG : j'.1.sets b.1 = some G).symm.trans hG'
      exact here
    have t := I.tries b G' (H.sets ▸ hG') y (off b c ▸ hy)
    have tb (z : Oracle S) (hz : z.At b) : j'.1.table z = j.1.table z := H.table z fun e => by
      cases z <;> first | exact e | exact c ((show _ = b from hz).symm.trans e)
    have all (p) : j'.1.log.All (honest G'.members) b p ↔ j.1.log.All (honest G'.members) b p := by rw [H.log, all_other c]
    have recs : j'.1.log.records b = j.1.log.records b := by rw [H.log, put_other _ c]
    refine ⟨(H.table _ id).trans t.digV, ?_, ?_, ?_, ?_, fun m e s => ?_, ?_⟩
    · simp only [all, tb (.dig b _ _ _) rfl]; exact t.shut
    · simp only [all, H.ghost b c, tb (.dig b _ _ _) rfl, tb (.padW b _) rfl, tb (.padV b _) rfl]; exact t.opened
    · simp only [H.ghost b c, recs]; exact t.waiting
    · simp only [all, H.ghost b c, recs]; exact t.signed
    · simp only [all, H.ghost b c, recs, H.held b c y (off b c ▸ hy) m e s]
      exact ⟨(t.spoiled m e s).1.trans_le H.longer, (t.spoiled m e s).2⟩
    · simp only [recs, tb (.stream b _) rfl]; exact t.released
  · by_cases c : b = a <;> by_cases c' : b' = a
    · rw [c, c']
    · subst c; cases at'.symm.trans hy; exact (places m e s b' c' y' (off b' c' ▸ hy') e' s').elim
    · subst c'; cases at'.symm.trans hy'; exact (places m e' s' b c y (off b c ▸ hy) e s).elim
    · exact I.places b b' m e e' y (off b c ▸ hy) y' (off b' c' ▸ hy') s s'
  · rcases log e he with o | ⟨w, hw, all, o⟩
    · obtain ⟨b, G', hG', y, hy, w, hw, all, o⟩ := I.log e o
      by_cases c : b = a
      · subst c
        cases hx.symm.trans hy
        exact ⟨b, G', H.sets ▸ hG', x', at', w, kept w hw, by rw [H.log, dg]; exact all_put req all, o⟩
      · exact ⟨b, G', H.sets ▸ hG', y, (off b c).trans hy, w, (H.ghost b c).trans hw, by rw [H.log, all_other c]; exact all, o⟩
    · exact ⟨a, G, H.sets ▸ hG, x', at', w, hw, dg ▸ all, o⟩
end Near

/-- A party that has a record holds the vector that the coordinator uses. -/
theorem Inv.vector_eq (I : Inv g N n j) {m} (hG : j.1.sets m = some G) (mem : i ∈ honest G.members)
    (h : G.holds ∨ i ∈ j.1.log.ready m) : j.1.log.vector m i = G.vector := by
  unfold Group.vector
  split_ifs with c
  · rcases e : j.1.log.vector m i with _ | D; · rfl
    obtain ⟨-, G', hG', -, no⟩ := I.vectors m i D e
    cases hG.symm.trans hG'
    exact (no c).elim
  · obtain ⟨G', hG', -, -, l⟩ := I.ready m i (h.resolve_left c)
    cases hG.symm.trans hG'
    exact l i mem
end DealtWrap.Protocol
