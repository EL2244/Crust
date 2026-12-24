import MoulinProg.OJudge
import MoulinProg.OLoad
/-! The store of a batch that turns ready. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (o : Ops) (U : Setup)

theorem shown_intro {P : SP} {pub₀ pub : Vec} (hK : P.hd.K ≤ 32) (ht : Tabled P.hd.K pub₀ pub) (hc : rd pub 8747 = 0 ∧ ∀ n, n < 24 → rd pub (18560 + n) = 0) (hp : P.phases = [])
    (hu : P.unused = List.range P.hd.K ++ tab (min 24 ((flagged P.hd.K pub₀).length / 3)) (1024 + ·)) : Shown U P (flagged P.hd.K pub₀) pub := by
  have m : ∀ c, c ∈ P.unused ↔ c < P.hd.K ∨ (1024 ≤ c ∧ c < 1024 + min 24 ((flagged P.hd.K pub₀).length / 3)) := fun c => by
    rw [hu, List.mem_append, List.mem_range, tab, List.mem_map]
    exact or_congr_right ⟨fun ⟨a, h, e⟩ => by have := List.mem_range.1 h; omega, fun h => ⟨c - 1024, List.mem_range.2 (by omega), by omega⟩⟩
  refine ⟨⟨ht.valid, List.pairwise_lt_range.filter _, fun t h => List.mem_range.1 (List.mem_filter.1 h).1⟩, fun c h => ?_,
    ⟨by rw [hp, hc.1]; rfl, fun t φ e => by simp [hp] at e⟩, ⟨fun c h => ?_, fun c h c' h' a a' e => ?_, fun φ e => by simp [hp] at e,
    fun t t' φ φ' e => by simp [hp] at e⟩, fun t φ e => by simp [hp] at e, fun n hn => .inl (hc.2 n hn)⟩
  · rw [ht.codes c h]
    simp only [m, used, hp, List.flatMap_nil, List.not_mem_nil, if_false]
  · have := (m c).1 h; omega
  · have := (m c).1 h; have := (m c').1 h'; omega
/-- The public part at the step that turns a batch ready; pub₀ is the store before the tables were written. -/
theorem readyPub_intro {P : SP} {pub₀ pub : Vec} (hb : P.hd.kind = .batch ∧ P.hd.K ≤ 32) (ht : Tabled P.hd.K pub₀ pub) (hc : rd pub 8747 = 0 ∧ ∀ n, n < 24 → rd pub (18560 + n) = 0)
    (hw : ∃ w, W4 pub (108800 + 30752) (2048 * P.hd.K) w) : ReadyPub U P pub :=
  ⟨hw, _, _, shown_intro U (P := { P with phases := [], unused := List.range P.hd.K ++ tab (min 24 ((flagged P.hd.K pub₀).length / 3)) (1024 + ·) })
    hb.2 ht hc rfl rfl⟩
theorem ready_intro {P P' : SP} {rid th : Y} {pub₀ pub px sec sx : Vec} (hb : P.hd.kind = .batch ∧ P.hd.K ≤ 32) (hp : P.phases = [])
    (h : Readies o U P rid th (Spec.still P') px sx) (ht : Tabled P.hd.K pub₀ pub) (hc : rd pub 8747 = 0 ∧ ∀ n, n < 24 → rd pub (18560 + n) = 0) (hs : 108800 + 292896 ≤ pub.size)
    (hu : ∀ n, n < 256 → rd pub₀ (108800 + n) = rd px n) (hw : ∀ n, 30752 ≤ n → n < 292896 → rd pub (108800 + n) = rd px n)
    (hx : sec.size = 85672 + sx.size ∧ ∀ n, n < sx.size → rd sec (85672 + n) = rd sx n) : Ready o U P' rid pub sec 85672 := by
  obtain ⟨Q, cs, k, e, al, -, c1, c2, c3, fl, wf, un, ps, pr, at', tp, ex⟩ := h
  obtain rfl : P' = Q := congrArg (·.2.1) e
  have eh : P'.hd = P.hd := by rw [al]
  have ep : P'.phases = [] := by rw [al]; exact hp
  rw [← eh] at hb c2 c3 fl wf un at' tp ht
  have eT : (U.par P'.hd).T = nKit P'.hd.K := rfl
  have lT : nKit P'.hd.K ≤ 80 := nKit_le
  have eV : (U.par P'.hd).valid cs = flagged P'.hd.K pub₀ := List.filter_congr fun t h => by
    have l := List.mem_range.1 h
    rw [hu t (by omega), fl t l]
    cases ((U.par P'.hd).cand cs t).isSome <;> simp [bit]
  have lV : (flagged P'.hd.K pub₀).length ≤ nKit P'.hd.K := Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  have sh := shown_intro U hb.2 ht hc ep (by rw [un, Par.codes, Par.nph, eV]; rfl)
  have mv : ∀ {p : Nat} [FermatPrime p] {s o m : Nat} {f : Nat → Zp p}, Wd s sx o m f → Wd s sec (85672 + o) m f := fun hh =>
    wd_moved hh (by have := hh.1; omega) fun k _ h2 => hx.2 k (by have := hh.1; omega)
  refine ⟨⟨hb.1, cs, k, c1, c2, c3, eV ▸ sh, wd_moved (u := 108800) wf (by have := hb.2; omega) fun n h1 h2 => hw n h1 (by have := hb.2; omega),
    fun n hn => ?_⟩, pr, fun a ha => ?_, by rw [ps, ep]; rfl, fun t φ e => by simp [ep] at e⟩
  · have ln : n < 24 := by
      rcases hn with hn | ⟨φ, hφ, -⟩
      · have := sh.apart.range _ hn; omega
      · simp [ep] at hφ
    refine ⟨by simpa only [Ext, Nat.zero_add, Nat.add_assoc, w8_iff] using mv (ex n ln), fun j t _ h => ?_⟩
    have := tp t (List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? h)).1)
    simpa only [NonceKit, Nat.zero_add, Nat.add_assoc, w8_iff] using mv this
  · have ln : a < P'.hd.K := by
      rcases ha with ⟨c, h, l, e⟩ | ⟨φ, hφ, -⟩
      · have := sh.apart.range _ h; omega
      · simp [ep] at hφ
    obtain ⟨x, y⟩ := at' a ln
    exact ⟨by simpa only [Nat.zero_add, Nat.add_assoc, w8_iff] using mv x, by simpa only [Nat.zero_add, Nat.add_assoc, w4_iff] using mv y⟩
end Threshold.JPf
