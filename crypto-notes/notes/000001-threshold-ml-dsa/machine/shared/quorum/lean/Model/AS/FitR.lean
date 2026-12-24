import Model.AS.Rowed
import Model.AR.AfterI
import Model.AR.PhG
import Model.PC.Always
/-! From the entries and shares of the real processes to those of the ideal ones. -/
namespace E2E.AS.Ft
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SK E2E.AR E2E.AX
attribute [local irreducible] unifT zShare partOf
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {U : Setup} {P : RProc K}

theorem mute_eq {Q : RProc K} (e : (if Cor U Q.p then { Q with hd := { Q.hd with kind := .keygen }, phases := [] } else Q) = P)
    (k : P.hd.kind = .batch ∨ P.phases ≠ []) : Q = P ∧ ¬ Cor U P.p := by
  split at e
  · subst e; exact k.elim nofun fun a => absurd rfl a
  · subst e; exact ⟨rfl, ‹_›⟩
theorem mute_mem (m : P ∈ (muted U s).procs) (k : P.hd.kind = .batch ∨ P.phases ≠ []) : P ∈ s.procs ∧ ¬ Cor U P.p := by
  obtain ⟨Q, a, e⟩ := List.mem_map.1 m
  obtain ⟨rfl, n⟩ := mute_eq e k
  exact ⟨a, n⟩
theorem mute_get {h t : Nat} {φ} (m : (muted U s).procs[h]? = some P) (k : P.phases[t]? = some φ) : s.procs[h]? = some P ∧ ¬ Cor U P.p := by
  obtain ⟨Q, a, e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  obtain ⟨rfl, n⟩ := mute_eq e (.inr (List.ne_nil_of_mem (List.mem_of_getElem? k)))
  exact ⟨a, n⟩
variable (H : RInv c s x σ z)
include H
theorem was {p : Party} {d : RDisk} (m : d ∈ s.disk p) : DiskWas c σ z p d := (H.inv.disk p d m).elim (·.2) DiskOk.was
theorem loaded (m : P ∈ s.procs ∧ ¬ Cor c.U P.p) (k : P.hd.kind = .batch) : ∃ d ∈ s.disk P.p, some d.name = P.name ∧ P.hd.kh = some d.key := by
  have a := (H.procs P m.1 m.2).static
  have o : Old P := ⟨by rw [k]; nofun, by rw [a.idx, if_neg fun e => by rw [k] at e; exact nomatch e.1]; exact P.p.2.isLt⟩
  have l := a.load
  rw [if_pos o] at l
  obtain ⟨d, a1, a2, a3, -⟩ := l
  exact ⟨d, a1, a2, a3⟩
theorem one_key (r : Rooted z.w.1) : OneKey (muted c.U s) := fun P mP Q mQ kP kQ e => by
  obtain ⟨d, d1, d2, d3⟩ := loaded H (mute_mem mP (.inl kP)) kP
  obtain ⟨d', e1, e2, e3⟩ := loaded H (mute_mem mQ (.inl kQ)) kQ
  obtain ⟨-, u, a1, a2, a3, -⟩ := was H d1
  obtain ⟨-, v, b1, b2, b3, -⟩ := was H e1
  rw [d3, e3, ← a3, ← b3, r.one_key a1 b1 (by rw [a2, b2, d2, e2, e])]
theorem run_of (m : P ∈ s.procs) (nf : ¬ Cor c.U P.p) {rid : Y} (r : P.rid = some rid) (d : P.dead = false) (n : P.cs ≠ none) :
    ∃ name, RunAt c s σ z rid P.hd name := by
  have I := H.inv.toInv0
  have p := H.procs P m nf
  obtain ⟨P₀, _, ρ, co, e, ⟨Q, q1, -, q2, -, -, q3, -⟩, -, y⟩ := p.live rid r d (Bool.eq_false_iff.2 fun g => n (p.dead_t g))
  have eh : P.hd = P₀.hd := by
    rcases y with rfl | ⟨⟨-, -, -, -, _, -, -, y⟩, -⟩
    · rfl
    · rw [y]
  rw [eh, ← q2]
  exact ⟨_, (I.eng Q rid ⟨q1, q3.trans (e ▸ (I.says co).rid.1)⟩).1⟩
theorem said_of (m : P ∈ s.procs) (nf : ¬ Cor c.U P.p) {rid name w v} (a : RunAt c s σ z rid P.hd name) (h : (rid, P.i, w, v) ∈ σ.said) :
    (heard c.W z.w.1).Said (σ.num rid) P.i w v := by
  refine List.mem_filter.2 ⟨?_, decide_eq_true fun r hr => ?_⟩
  · rw [H.inv.said.same]; exact List.mem_map.2 ⟨_, h, rfl⟩
  · cases Option.some.inj (a.2.1.symm.trans hr)
    rw [H.inv.toInv0.par_eq a.1]; exact (H.procs P m nf).static.hon
theorem rfit {o : List (Nat × Nat × Vec)} (t : Told σ o) (f : FitSaid c.W (heard c.W z.w.1)) (r : Rooted z.w.1) : RFit c.U (muted c.U s) o := by
  have I := H.inv.toInv0
  refine ⟨one_key H r, fun nd hd rid p a => ?_⟩
  suffices g : ∀ F : Id → List FP → Prop, (∀ j l, F j l → (∃ name, RunAt c s σ z rid hd name) ∧
      ∃ w v, (heard c.W z.w.1).Said (σ.num rid) j w v ∧ w.share v = some (p, a, l)) → OnLine (c.U.par hd) F by
    refine g _ ?_
    rintro _ _ ⟨e, he, ne, P, φ, a1, rfl, a2, rfl, a3, rfl, a4, rfl⟩
    obtain ⟨a1, nf⟩ := mute_get a1 a3
    obtain ⟨P', rid', ψ, w, b1, b2, b3, b4, b5, b6, b7⟩ := t nd e he ne
    rw [H.shadow, erase_get, a1] at b1
    cases Option.some.inj b1
    cases Option.some.inj (a2.symm.trans b4)
    cases Option.some.inj (a3.symm.trans b5)
    obtain ⟨_, ra⟩ := run_of H (List.mem_of_getElem? a1) nf a2 b2 b3
    refine ⟨⟨_, ra⟩, w, e.2.2, said_of H (List.mem_of_getElem? a1) nf ra b6, ?_⟩
    rw [b7, a4, Nat.add_sub_cancel]
    simp only [Nat.add_right_cancel_iff (n := 1) (k := 1)]
  intro F g
  by_cases ex : ∃ j l, F j l
  · obtain ⟨j, l, y⟩ := ex
    obtain ⟨_, a1, a2, -⟩ := (g j l y).1
    have b := f _ _ p a a2
    rw [I.par_eq a1] at b
    obtain ⟨n, fam, u, b1, b2⟩ := b
    exact ⟨n, fam, u, b1, fun j l y => b2 j l (g j l y).2⟩
  · exact ⟨0, fun _ _ => 0, fun _ => 0, fun _ => Fit.const _ _ _ _, fun j l y => absurd ⟨j, l, y⟩ ex⟩
/-- A living process with a phase has its outputs and its share in the vault. -/
theorem in_vault (m : P ∈ s.procs) (nf : ¬ Cor c.U P.p) {rid : Y} (r : P.rid = some rid) (d : P.dead = false) {cs}
    (n : P.cs = some cs) {φ} (f : φ ∈ P.phases) : z.w.2.1.out (σ.num rid) P.i = P.out ∧ z.w.2.1.key (σ.num rid) P.i = P.share ∧
      ∃ k, PhReal c s x σ P rid k cs φ := by
  have p := H.procs P m nf
  have kb : P.hd.kind ≠ .keygen := by
    obtain ⟨P₀, _, ρ, co, -, -, -, y⟩ := p.live rid r d (Bool.eq_false_iff.2 fun g => by rw [p.dead_t g] at n; cases n)
    rcases y with rfl | ⟨⟨b, -, -, -, _, -, -, y⟩, -⟩
    · rw [(H.inv.toInv0.says co).fresh.2.2.2.2] at f; cases f
    · rw [y]; show P₀.hd.kind ≠ _; rw [b]; nofun
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (p.static.kh kb).1
  obtain ⟨h, hP⟩ := List.getElem?_of_mem m
  obtain ⟨Q, _, ρ, _, _, He⟩ := here_of H hP nf d r n hk (.inr (List.ne_nil_of_mem f))
  have o := He.partySlot.out
  rw [He.hrid, He.eqs.1, He.eqs.2.2.2.2.1, He.eqs.2.2.2.2.2] at o
  exact ⟨o.1, o.2, k, He.phases φ f⟩
theorem encResps_fit (f : FitShut c.W (heard c.W z.w.1) z.w.2.1) (r : Rooted z.w.1) : REncResp c.U (muted c.U s) := by
  refine ⟨one_key H r, fun hd rid p g => ?_⟩
  by_cases ex : ∃ name, RunAt c s σ z rid hd name
  · obtain ⟨_, ra⟩ := ex
    have b := (f _ _ p g ra.2.1).1
    rw [H.inv.toInv0.par_eq ra.1] at b
    obtain ⟨fam, u, b1, b2⟩ := b
    refine ⟨fam, u, b1, ?_⟩
    rintro _ _ ⟨P, m, φ, mφ, d, n, rfl, e, rfl, rfl, r3, lt, rfl⟩
    obtain ⟨m, nf⟩ := mute_mem m (.inr (List.ne_nil_of_mem mφ))
    obtain ⟨cs, n⟩ := Option.ne_none_iff_exists'.1 n
    obtain ⟨o1, o2, k, ph⟩ := in_vault H m nf e d n mφ
    obtain ⟨-, l, sd⟩ := ph.two (by omega)
    have q : φ.picks[g]? = some (φ.picks.getD g 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show g < φ.picks.length by omega)]; rfl
    have w : ∃ a t, (withKits φ.I ((c.U.par P.hd).kits cs φ.I) φ.picks)[g]? = some (a, t, φ.picks.getD g 0) := by
      rw [withKits, List.getElem?_map, List.getElem?_zipIdx, q]; exact ⟨_, _, rfl⟩
    obtain ⟨a, t, w⟩ := w
    exact b2 _ _ ⟨_, _, _, _, a, t, φ.picks.getD g 0, said_of H m nf ra sd, rfl, w, by rw [o1, o2]⟩
  · exact ⟨fun _ _ => 0, fun _ => 0, fun _ => Fit.const _ _ _ _, fun j l ⟨P, m, _, mφ, d, n, e, y, _⟩ =>
      have m := mute_mem m (.inr (List.ne_nil_of_mem mφ)); absurd (e ▸ run_of H m.1 m.2 y d n) ex⟩
theorem parts_fit {o} (t : Rows2 c.U σ o) (f : FitShut c.W (heard c.W z.w.1) z.w.2.1) (r : Rooted z.w.1) : RPart c.U (muted c.U s) o := by
  refine ⟨one_key H r, fun nd hd rid p g => ?_⟩
  have key : ∀ e ∈ o, e.2.2.2.p ≠ [] → ∀ P φ cs, s.procs[e.1.1]? = some P → P.rid = some rid → P.cs = some cs → P.phases[e.1.2.1]? = some φ →
      φ.r = 3 → P.dead = false ∧
        (rid, P.i, .row ((c.U.par P.hd).partySlot P.i) φ.I ((c.U.par P.hd).opens cs φ.I e.1.2.2.1.x.com.ents), e.2.2.2) ∈ σ.said := by
    intro e he ne P φ cs a1 a2 a3 a4 a5
    obtain ⟨P', rid', cs', ψ, ⟨b1, b2, b3, b4, b5⟩, b6⟩ := t nd e he ne
    rw [H.shadow, erase_get, a1] at b1
    cases Option.some.inj b1
    cases Option.some.inj (a2.symm.trans b3)
    cases Option.some.inj (a3.symm.trans b4)
    cases Option.some.inj (a4.symm.trans b5)
    exact ⟨b2, b6 a5⟩
  by_cases ex : ∃ name, RunAt c s σ z rid hd name
  · obtain ⟨_, ra⟩ := ex
    have b := (f _ _ p g ra.2.1).2
    rw [H.inv.toInv0.par_eq ra.1] at b
    obtain ⟨n, fam, u, b1, b2⟩ := b
    refine ⟨n, fam, u, b1, ?_⟩
    rintro _ _ ⟨e, he, ne, P, φ, cs, m, rfl, e1, rfl, e2, e3, rfl, r3, lt, rfl⟩
    obtain ⟨m, nf⟩ := mute_get m e3
    obtain ⟨d, sd⟩ := key e he ne P φ cs m e1 e2 e3 r3
    have m := List.mem_of_getElem? m
    exact b2 _ _ ⟨_, _, _, _, said_of H m nf ra sd, rfl, lt, by rw [(in_vault H m nf e1 d e2 (List.mem_of_getElem? e3)).1]⟩
  · exact ⟨0, fun _ _ => 0, fun _ => 0, fun _ => Fit.const _ _ _ _, fun j l ⟨e, he, ne, P, φ, cs, m, e0, e1, _, e2, e3, _, r3, _⟩ =>
      have m := mute_get m e3
      absurd (e0 ▸ run_of H (List.mem_of_getElem? m.1) m.2 e1 (key e he ne P φ cs m.1 e1 e2 e3 r3).1 (by rw [e2]; nofun)) ex⟩

end E2E.AS.Ft
