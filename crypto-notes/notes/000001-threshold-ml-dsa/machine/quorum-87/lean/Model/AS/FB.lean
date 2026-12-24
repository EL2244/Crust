import Model.AS.FA
/-! Entries, responses and parts of places that are not corrupted lie on polynomials of degree f. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel E2E.AL E2E.AD E2E.AD.UB E2E.AB
open E2E.PB (form_fit form_len bShare_lc)
open E2E.PB.Tr (Func tab_len tab_getD ext_getD share_cases onLine_none onLineQ_none z_fit z_len ZAt XAt mem_kits T_le)
theorem z_congr {o o' : Sec} (e : o.q = o'.q) (k x c) : zShare o k x c = zShare o' k x c := by unfold zShare; rw [e]
attribute [local irreducible] bShare vShare phNo Par.cand zShare

def SAt (h : VH) (n p x : Nat) (j : Id) (l : List FP) : Prop := ∃ w u, h.Formed n j w u ∧ w.share u = some (p, x, l)
structure Lines (h : VH) (v : VSt) (n : Nat) (R : Par) : Prop where
  s : ∀ p x, OnLine R fun j l => R.C j = false ∧ SAt h n p x j l
  z : ∀ p u, OnLineQ R fun j l => R.C j = false ∧ ZAt h (v.out n) (fun i => (v.key n i).sec) n p u j l
  x : ∀ p u, OnLine R fun j l => R.C j = false ∧ XAt h (v.out n) n p u j l

variable {E : Env} {cap : Caps} {h : VH} {v : VSt} {n : Nat} {R : Par} {c0 : List Common} {O K : Id → Sec} {a ka : Sec}
section
variable (B : Bt E cap h v n R c0 O K a ka)
include B
theorem Bt.sub : R.hon R.S ⊆ olds := fun i m => in_olds (B.ok.S_old i (PA.mem_hon.1 m).1)
theorem Bt.fit_b (L : List (Nat × FP)) (u : Nat) :
    Fit ptP R.f (R.hon R.S) (fun i => bOf (L.map (bShare (O i))) u) (bOf (L.map (bShare a)) u) := by
  have one : ∀ u, Fit ptP R.f olds (fun i => (L.map (bShare (O i))).getD u 0) ((L.map (bShare a)).getD u 0) := fun u => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[u]? with
    | none => exact Fit.const _ _ _ _
    | some y => exact PB.Alg.bShare_fit B.fo y
  exact ((one _).sub (one _)).subset B.sub
theorem Bt.part {i G I L y} (f : h.Formed n i (.row G I L) y) (u : Nat) :
    i ∈ R.S ∧ (partOf G (v.out n i) I L u).take 1 = [bOf (L.map (bShare (O i))) u] := by
  obtain ⟨_, _, cs, -, -, p, -⟩ := B.was f
  obtain ⟨m, -, o1, -⟩ := B.out i cs p
  obtain ⟨_, _, _, _, -, eL⟩ := B.rdata f
  refine ⟨m, congrArg (fun z => [bOf z u]) (List.map_congr_left fun x hx => ?_)⟩
  have lt : x.1 < 160 := by
    rw [eL] at hx
    obtain ⟨t, ht, m2⟩ := List.mem_flatMap.1 (List.of_mem_zip (a := x.1) (b := x.2) hx).1
    have := (mem_kits ht).1; have := (T_le B.ok B.kb).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m2; omega
  rw [bShare_lc (O i) _ a 0 (fun t ht => by rw [o1 t ht]; grind) x lt]; grind
theorem Bt.lines : Lines h v n R := by
  refine ⟨fun p x => ?_, fun p u => ?_, fun p u => ?_⟩
  · by_cases c : ∃ j l, SAt h n p x j l
    case neg => exact onLine_none fun j l z => c ⟨j, l, z.2⟩
    obtain ⟨i, l, w, y, f, s⟩ := c
    obtain ⟨st, I, L, rfl, rfl, rfl, -⟩ | ⟨G, I, L, rfl, rfl, rfl, -⟩ := share_cases s
    · refine ⟨L.length, fun t j => (E2E.form E (O j) (K j) (.v st I L)).p.getD t 0, _,
        fun t => (form_fit E B.fo B.fk (.v st I L) rfl t).1.subset B.sub, ?_⟩
      rintro j l' ⟨hj, w', y', f', s'⟩
      obtain ⟨st', I', L', rfl, e, -, rfl⟩ | ⟨_, _, _, -, -, z, -⟩ := share_cases s'
      · obtain ⟨rfl, rfl, rfl⟩ := B.one_v f f' e.symm
        obtain ⟨m, ev⟩ := B.entry f' rfl
        have ln : y'.p.length = L'.length := by rw [ev]; exact (form_len E _ _ (.v st' I' L') nofun).1
        exact ⟨PA.mem_hon.2 ⟨m, hj⟩, ext_getD 0 (by rw [ln, tab_len]) fun t ht => by rw [tab_getD, if_pos (ln ▸ ht), ev]⟩
      · cases z
    · refine ⟨1, fun _ j => bOf (L.map (bShare (O j))) 0, _, fun _ => B.fit_b L 0, ?_⟩
      rintro j l' ⟨hj, w', y', f', s'⟩
      obtain ⟨_, _, _, -, -, z, -⟩ | ⟨G', I', L', rfl, e, -, rfl⟩ := share_cases s'
      · cases z
      obtain ⟨rfl, rfl⟩ := B.one_row f f' e.symm
      exact ⟨PA.mem_hon.2 ⟨(B.part f' 0).1, hj⟩, by rw [B.form _ _ _ f']; exact (B.part f' 0).2⟩
  · by_cases c : ∃ j l, ZAt h (v.out n) (fun i => (v.key n i).sec) n p u j l
    case neg => exact onLineQ_none fun j l z => c ⟨j, l, z.2⟩
    obtain ⟨i, l, st, I, L, y, a0, t0, c, f, rfl, e, -⟩ := c
    refine ⟨_, _, fun t => (z_fit B.fo B.fk ((nonces I).getD (u / 2) 0) c t).subset B.sub, ?_⟩
    rintro j _ ⟨hj, st', I', L', y', a', t', c', f', e', x, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := B.one_v f f' e'.symm
    cases Option.some.inj (e.symm.trans x)
    obtain ⟨_, _, cs, -, -, q, -⟩ := B.was f'
    obtain ⟨m, -, -, o2, o3⟩ := B.out j cs q
    refine ⟨PA.mem_hon.2 ⟨m, hj⟩, ext_getD 0 (by rw [z_len, tab_len]) fun t ht => ?_⟩
    rw [z_len] at ht
    rw [tab_getD, if_pos ht, z_congr o2]; dsimp only; rw [o3]
  · by_cases c : ∃ j l, XAt h (v.out n) n p u j l
    case neg => exact onLine_none fun j l z => c ⟨j, l, z.2⟩
    obtain ⟨i, l, G, I, L, y, f, rfl, -⟩ := c
    refine ⟨1, fun _ j => bOf (L.map (bShare (O j))) u, _, fun _ => B.fit_b L u, ?_⟩
    rintro j _ ⟨hj, G', I', L', y', f', e, -, rfl⟩
    obtain ⟨rfl, rfl⟩ := B.one_row f f' e.symm
    exact ⟨PA.mem_hon.2 ⟨(B.part f' u).1, hj⟩, (B.part f' u).2⟩
end

theorem lines_of {nC : Nat} {g : VHA} {s : S1} (b : Base .one E nC cap g s) (ft : BatFit (flat g) s) (fn : Func (flat g))
    (rt : ∀ m j p k d, (flat g).Stored m j p k d → ∃ n0, (flat g).Root m n0) (e : (flat g).pars[n]? = some R) :
    Lines (flat g) s.v n R := by
  have hs := b.legal.hs
  by_cases c : ∃ i st I L y, (flat g).Formed n i (.v st I L) y
  case neg =>
    have row : ∀ {i G I L y}, ¬ (flat g).Formed n i (.row G I L) y := fun f => by
      obtain ⟨_, _, _, _, l, -, -, -, -, -, -, _, -, x, -⟩ := hs.formed _ _ _ _ f
      obtain ⟨_, _, _, ⟨_, _, rfl⟩, z⟩ := some_has l x
      exact c ⟨_, _, _, _, _, z⟩
    refine ⟨fun p x => onLine_none fun j l ⟨_, w, y, f, z⟩ => ?_, fun p u => onLineQ_none fun j l ⟨_, _, _, _, _, _, _, _, f, _⟩ =>
      c ⟨_, _, _, _, _, f⟩, fun p u => onLine_none fun j l ⟨_, _, _, _, _, f, _⟩ => row f⟩
    obtain ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ := share_cases z
    · exact c ⟨_, _, _, _, _, f⟩
    · exact row f
  obtain ⟨i, st, I, L, y, f⟩ := c
  obtain ⟨g', R', R1, cs, l, e1, w, -, p, kb, -, m, k, d, _, _, _, _, _, _, _, pa, -⟩ := hs.formed _ _ _ _ f
  cases e.symm.trans e1
  have kb : R.kind = .batch := by rw [w.1]; exact kb
  have pa := l.parent pa
  obtain ⟨n0, r0⟩ := let ⟨_, _, _, _, x⟩ := pa; rt _ _ _ _ _ x
  have e2 := e
  rw [← b.pars, List.getElem?_map] at e2
  obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 e2
  have ro := b.run n r er
  have nr : r.1.R.kind ≠ .reshare := by rw [kb]; nofun
  have ps : ∀ j cs, (flat g).Passed n j cs → j ∈ r.1.R.S ∧ (∃ src, (flat g).Joined n j src) ∧
      s.v.out n j = (r.2.O j).add (r.2.W j) ∧ r.1.cs = some (cs.take (r.1.R.k + 6)) := fun j cs q => by
    obtain ⟨x1, x2, x3⟩ := ro.pass j cs q
    rw [if_neg nr] at x1
    rw [ro.md.1 nr, if_neg nr, outV, if_neg nr] at x3
    exact ⟨x1, x2, x3.resolve_left nofun⟩
  have ec := (ps i cs p).2.2.2
  obtain ⟨⟨a, fo⟩, K, ka, fk, ek⟩ := ft n r n0 er kb (by rw [ec]; rfl) (.step pa r0)
  refine Bt.lines (c0 := cs.take (r.1.R.k + 6)) ⟨hs, fn, e, kb, fo, fk, fun j cs' q => ?_, b.form n⟩
  obtain ⟨x1, ⟨src, x2⟩, x3, x4⟩ := ps j cs' q
  obtain ⟨R2, e3, -, sr⟩ := hs.src n j src x2
  cases e.symm.trans e3
  rw [if_neg fun z => z.elim (by rw [kb]; nofun) fun z => z x1] at sr
  obtain ⟨p', _, _, _, _, _, rfl, -⟩ := sr
  refine ⟨x1, Option.some.inj (x4.symm.trans ec), fun t ht => ?_, funext fun t => ?_, ek j p' x2⟩
  · rw [x3]; show _ + _ = _; rw [(ro.low j).1 t ht]; grind
  · rw [x3]; show _ + _ = _; rw [(ro.low j).2.1 t]; grind

end E2E.AS
