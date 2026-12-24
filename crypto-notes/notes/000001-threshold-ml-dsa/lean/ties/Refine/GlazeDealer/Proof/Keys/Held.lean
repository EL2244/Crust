import Refine.GlazeDealer.Proof.Keys.Load
import Refine.GlazeDealer.Proof.Deal.Calls
/-! # The members of a deal -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


section
variable {y : Deal} {r p M} (h : y.Held r p M)
include h
theorem Deal.Held.member {m} (hm : m ∈ M) : m.id.val < y.pieces.length ∧ m.share.val.map ip ∈ y.pieces ∧
    m.rest.val.map ip = m.share.val.map ip ∧ m.scale.val = 1 ∧ strs m.pairs.val = (range r.n.val).map (y.pair m.id.val) := by
  have := h.members ▸ List.mem_map_of_mem (f := fun m : dealer.Member =>
    (m.id.val, m.share.val.map ip, m.rest.val.map ip, m.scale.val, strs m.pairs.val)) hm
  obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 this
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  exact ⟨e1 ▸ hi, e2 ▸ List.getElem_mem hi, e3.symm.trans e2, e4.symm, e1 ▸ e5.symm⟩
theorem Deal.Held.ids : ids M = range y.pieces.length := by
  have := congrArg (List.map (·.1)) h.members
  rw [List.map_map] at this
  exact this.trans (List.ext_getElem (by simp) fun i _ _ => by simp)
theorem Deal.Held.shares : M.map (·.share.val.map ip) = y.pieces := by
  have := congrArg (List.map (·.2.1)) h.members
  rw [List.map_map] at this
  exact this.trans (List.ext_getElem (by simp) fun i _ _ => by simp)
theorem Deal.Held.adds (l : y.rho.length = 32) :
    AddsUp (y.matrix r.format) (Fips204.pkDecode _ (text p.pk)).2 (p.t0.val.map ip) 1 none y.pieces := by
  obtain ⟨t1, t2⟩ := h.t
  have e : total 1 none y.pieces = total 0 none y.pieces := funext fun j => by simp [total]
  rw [AddsUp, e, t1, t2]
  generalize image (y.matrix r.format) (total 0 none y.pieces) = t
  rw [(Steer.pk_back _ _ l _ fun k i => by
    have := Fips204.power2Round_spec t[k][i]
    simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢
    exact ⟨this.2.1, this.2.2.1⟩).1]
  refine Vector.ext fun i hi => Vector.ext fun c hc => ?_
  have : ((t[i][c]).val : ℤ) = (Fips204.power2Round t[i][c]).1 * 2 ^ 13 + (Fips204.power2Round t[i][c]).2 :=
    (Fips204.power2Round_spec t[i][c]).1
  simp only [Fips204.modq, Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin, one_mul,
    getElem!_pos (t.map _).toList i (by simpa using hi), Vector.getElem_toList]
  rw [mul_comm, ← this]
  simp
end
theorem deal_sym {r hash seed y} (e : deal r hash seed = some y) (a b) : y.pair a b = y.pair b a := by
  obtain ⟨⟨x, i⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  by_cases c : a = b
  · rw [c]
  · simp only [if_neg c, if_neg (Ne.symm c), min_comm a, max_comm a]
theorem scale_one {r : params.Row} (h : r.t = r.n) : scaleOf r = 1 := by rw [scaleOf, h, Nat.sub_self]; rfl
theorem sums : Sums := by
  intro r hash seed p M hr e y ey h
  obtain ⟨n, l, sh⟩ := deal_short hr ey
  have all : ids M = List.range r.n.val := by rw [h.ids, n]
  have same (m) (hm : m ∈ M) : m.share = m.rest :=
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => ip_inj) (h.member hm).2.2.1.symm)
  have len (m) (hm : m ∈ M) : m.pairs.val.length = r.n.val := by simpa [strs] using congrArg List.length (h.member hm).2.2.2.2
  have get (m) (hm : m ∈ M) (j) (hj : j < r.n.val) : (strs m.pairs.val)[j]! = y.pair m.id.val j := by
    rw [(h.member hm).2.2.2.2, getElem!_pos _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  refine ⟨fun W => ⟨W.paired.imp_of_mem fun {a b} ha hb c x hx z hz => (c x (hx.trans_eq (len a ha).symm) z (hz.trans_eq (len b hb).symm)).1,
      fun m hm => ⟨W.own m hm, all ▸ (W.apart m hm).2⟩⟩, fun ⟨c, a⟩ => ⟨?_, fun m hm => ?_,
    fun m hm => ⟨?_, all ▸ (a m hm).2⟩, fun m hm => (a m hm).1, fun m hm x hx => ?_, ?_, fun _ => same,
    c.imp_of_mem fun {a b} ha hb c x hx z hz => ⟨c x (hx.trans_eq (len a ha)) z (hz.trans_eq (len b hb)), fun ⟨ex, ez⟩ => by
      rw [get a ha x (hx.trans_eq (len a ha)), get b hb z (hz.trans_eq (len b hb)), ex, ez, deal_sym ey]⟩,
    fun m hm z => same m hm ▸ z⟩⟩
  · rw [h.ids, n]; exact ⟨List.pairwise_lt_range, fun i => List.mem_range.1⟩
  · obtain ⟨-, a, b, -, c⟩ := h.member hm
    have := (sh _ a).1
    refine ⟨by simpa using this, by rw [← b] at this; simpa using this, ?_⟩
    simpa [strs] using congrArg List.length c
  · rw [scale_one e]; exact (h.member hm).2.2.2.1
  · exact fun v hv => (sh.mem (h.member hm).2.1 _ (List.mem_map_of_mem hx) v hv).trans_lt (by norm_num)
  · rw [scale_one e, h.shares]; exact h.adds l
theorem dealtKeys_of (hD : Deals) (hA : Assembles) : DealtKeys := by
  intro _ r π seed hw hr y ey
  obtain ⟨d, ed, -⟩ := spec_imp_exists (rowsHold.1 r hr)
  obtain ⟨no, yes⟩ := (hD π seed hw).1 r
  by_cases D : Dealable r π
  swap
  · rw [no (.inr D), spec_ok]
    intro g K e
    cases e
  have := yes hr D
  rw [show deal _ _ _ = _ from ey] at this
  obtain ⟨p, M, h, e⟩ := this
  obtain ⟨n, l, sh⟩ := deal_short (.inl hr) ey
  rw [e]
  refine spec_mono ((hA r π p none M).2 d _ hw hr ed (h.given r)) ?_
  rintro _ t g K rfl
  obtain ⟨κ, e', t⟩ := told_ok t
  obtain ⟨tk, t', s, L, e1, made, ready⟩ := assembled_ready (u := none) hw hr ed e' t
  have fit := assembled_fitted (u := none) e' t
  cases e1
  exact ⟨_, L, .rfl, h.key.2.2, ⟨rfl, rfl, rfl⟩, made, ready, fit,
    (maps (tk.imp fun k m a => by rw [a.1])).trans (n ▸ h.ids)⟩
theorem listedLoad_of (hD : DealsListed) : ListedLoad := by
  intro _ l c π seed p E hw C e
  have rows : ∀ n : U8, ∃ r d, n ∈ l.rows.val → IsListed r ∧ r.number = n ∧ params.derive r = ok d := fun n => by
    obtain ⟨s, hs, -⟩ := C.2.2.2.1
    obtain ⟨d₀, -⟩ := spec_imp_exists (Wide.rowsHold.1 s hs)
    by_cases m : n ∈ l.rows.val
    · obtain ⟨r, hr, e, -⟩ := C.2.2.1 _ (Start.mem_nats.2 m)
      obtain ⟨d, ed, -⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
      exact ⟨r, d, fun _ => ⟨hr, UScalar.eq_of_val_eq e, ed⟩⟩
    · exact ⟨s, d₀, fun z => absurd z m⟩
  choose row d hrow using rows
  have := hD l π seed c row d hw C hrow
  dsimp only at this
  rw [e] at this
  split_ifs at this with D
  swap
  · simp only [ok.injEq] at this; cases this
  split at this
  · exact absurd this ok_not_div
  rename_i y ey
  obtain ⟨p', M, h, t⟩ := this
  rw [spec_ok] at t
  obtain ⟨κ, e', rfl, t⟩ := told_ok t
  refine (within (unzip (mapM_ok e') t)).imp ?_
  rintro E n' ⟨m, k, v, z⟩ r hr er
  obtain ⟨h1, h2, h3⟩ := hrow n' m
  obtain ⟨o, -, ho⟩ := spec_imp_exists (Wide.row_spec n')
  obtain rfl : r = row n' := Option.some.inj (((ho r).2 ⟨hr, er⟩).symm.trans ((ho _).2 ⟨h1, h2⟩))
  rw [h.key.2.2]
  exact ⟨h.given _, entries_load hw h1 h3 v z⟩

end Refine.Glaze.Dealer
