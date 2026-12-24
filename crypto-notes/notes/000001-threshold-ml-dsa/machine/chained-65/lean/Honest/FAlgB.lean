import Honest.FOpen
import Honest.BRead
/-! Encrypted shares of the response, picks and the response. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

theorem lb_rot {m c u : Nat} (hu : u < m) : ((u + m - c % m) % m + c) % m = u := by
  have hr := Nat.mod_lt c (show 0 < m by omega)
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod, show u + m - c % m + c % m = u + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
theorem lb_idx {S : List Place} (h : S.Nodup) {p : Nat} (hp : p < S.length) : S.getD p 0 ∈ S ∧ S.idxOf (S.getD p 0) = p := by
  have e : S.getD p 0 = S[p] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
  rw [e]
  refine ⟨List.getElem_mem hp, ?_⟩
  have l := List.idxOf_lt_length_of_mem (List.getElem_mem hp)
  have g : S[S.idxOf S[p]]'l = S[p] := List.getElem_idxOf l
  exact (List.getElem_inj h).1 g
theorem lb_many {R : Par} (h : R.Ok) (I : List Nat) (g : Nat) : R.f + 1 ≤ (R.S.filter (EncResps R I g ·)).length := by
  have G := grp_S h
  have hl := G.len
  generalize hc : (R.S.length - 1) * ((6 * phNo I + g) * (R.f + 1)) = c
  have hp : ∀ u, (u + R.S.length - c % R.S.length) % R.S.length < R.S.length := fun u => Nat.mod_lt _ (by omega)
  have nd : ((List.range (R.f + 1)).map fun u => R.S.getD ((u + R.S.length - c % R.S.length) % R.S.length) 0).Nodup := by
    refine nodup_map_of_injOn _ List.nodup_range fun u hu v hv e => ?_
    rw [List.mem_range] at hu hv
    have a := (lb_idx G.nodup (hp u)).2
    rw [e, (lb_idx G.nodup (hp v)).2] at a
    have b := lb_rot (m := R.S.length) (c := c) (u := u) (by omega)
    rw [← a, lb_rot (by omega)] at b
    exact b.symm
  have := nd.length_le_of_subset (l₂ := R.S.filter (EncResps R I g ·)) fun y hy => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range] at hu
    have a := lb_idx G.nodup (hp u)
    refine List.mem_filter.2 ⟨a.1, decide_eq_true ⟨a.1, ?_⟩⟩
    rw [a.2, hc, lb_rot (by omega)]; omega
  simpa using this
/-- The places that encrypt a share of the response of a challenge determine the value of a sharing. -/
theorem lockers {R : Par} (h : R.Ok) (I : List Nat) (g : Nat) : (∃ i, EncResps R I g i) ∧ ∀ {y : Place → Fq} {v : Fq},
    Fit ptQ R.f R.S y v → interp ptQ (R.S.filter (EncResps R I g ·)) y 0 = v := by
  have m := lb_many h I g
  refine ⟨?_, fun hf => (Fit.eq_interp ((grp_S h).dq.filter _) m (hf.subset List.filter_sublist.subset)).symm⟩
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (show 0 < (R.S.filter (EncResps R I g ·)).length by omega)
  exact ⟨i, of_decide_eq_true (List.mem_filter.1 hi).2⟩
theorem lb_sum {f : Nat} {G : List Place} (n : Nat) {s : Nat → Place → Fq} {v : Nat → Fq} (h : ∀ j, j < n → Fit ptQ f G (s j) (v j)) :
    Fit ptQ f G (fun i => Sig.sumTo n fun j => s j i) (Sig.sumTo n v) := by
  induction n with
  | zero => simp only [Sig.sumTo_zero]; exact Fit.const _ _ _ _
  | succ n ih => simp only [Sig.sumTo_succ]; exact (ih fun j hj => h j (by omega)).add (h n (by omega))
theorem lb_mul (c : Sig.Assemble.Rq) (u : Nat → Fq) (k : Nat) :
    (c * Sig.NP.ofCoeffs u).coeff k = Sig.sumTo 256 fun j => (c.f ((k : Int) - (j : Nat)) : Fq) * u j := by
  rw [Sig.NP.mul_comm]
  refine Eq.trans (Sig.NP.mul_f _ _ _) (Sig.sumTo_congr fun j hj => ?_)
  have e : (Sig.NP.ofCoeffs u : Sig.Assemble.Rq).f (j : Nat) = u j := Sig.NP.coeff_ofCoeffs u hj
  rw [e]; grind
theorem z_fit {G f} {o key : Place → Sec} {a : Sec} {x : Nat → Int} (hq : ∀ n, Fit ptQ f G (fun i => (o i).q n) (a.q n))
    (hk : FitS f G key (keySec x)) (e : Nat) (c : Sig.NP Int) {n : Nat} (hn : n < 1280) :
    Fit ptQ f G (fun i => (zShare (o i) (key i) e c).getD n 0) (a.q (2816 * e + n) + (toq c * polysQ x (n / 256)).coeff (n % 256)) := by
  have e1 : polysQ x (n / 256) = polyQ (keySec x).q 0 (n / 256) := (PB.Alg.polyQ_eq fun j hj => by
    simp only [keySec, Nat.zero_add]; rw [if_pos (by omega)]).symm
  have e2 : Fit ptQ f G (fun i => (toq c * polyQ (key i).q 0 (n / 256)).coeff (n % 256))
      ((toq c * polyQ (keySec x).q 0 (n / 256)).coeff (n % 256)) := by
    simp only [polyQ, lb_mul]
    exact lb_sum 256 fun j _ => (hk.2 _).smul _
  rw [e1]
  refine ((hq _).add e2).congr fun i _ => ?_
  simp only [zShare]
  rw [PB.Alg.tab_getD, if_pos hn]
theorem lb_poly {v : Nat → Fq} {p : Sig.Assemble.Rq} {l : Nat} (h : ∀ j, j < 256 → v (256 * l + j) = p.coeff j) : polyQ v 0 l = p :=
  Sig.NP.ext_coeff fun j hj => by
    refine Eq.trans (Sig.NP.coeff_ofCoeffs _ hj) ?_
    simp only [Nat.zero_add]; exact h j hj
/-- The equation of the response. -/
theorem resp_eq (A : Mat) (x : Nat → Int) (c : Sig.NP Int) (y z w : Nat → Fq) (δ : Nat → Int)
    (hz : ∀ n, n < 1280 → z n = y n + (toq c * polysQ x (n / 256)).coeff (n % 256) + (δ n : Fq))
    (hw : ∀ m, m < 1536 → w m = (abar A (polyQ y 0) (m / 256)).coeff (m % 256)) {i : Nat} (hi : i < 6) :
    matVec A (polyQ z 0) i - toq c * polyQ ((tOf A x).getD · 0) 0 i + (polyQ y 0 (5 + i) + toq c * polysQ x (5 + i)) =
      polyQ w 0 i + matVec A (polysQ δ) i := by
  have d1 : ∀ l j, j < 256 → (256 * l + j) / 256 = l ∧ (256 * l + j) % 256 = j := fun l j hj => by omega
  have ez : ∀ l, l < 5 → polyQ z 0 l = polyQ y 0 l + toq c * polysQ x l + polysQ δ l := fun l hl => lb_poly fun j hj => by
    have a1 : (polyQ y 0 l).coeff j = y (256 * l + j) := by
      refine Eq.trans (Sig.NP.coeff_ofCoeffs _ hj) ?_; simp only [Nat.zero_add]
    have a2 : (polysQ δ l).coeff j = ((δ (256 * l + j) : Int) : Fq)   := by
      rw [← PB.Alg.polyQ_eq (v := fun n => ((δ n : Int) : Fq)) (o := 0) (x := δ) fun j _ => by simp only [Nat.zero_add]]
      refine Eq.trans (Sig.NP.coeff_ofCoeffs _ hj) ?_; simp only [Nat.zero_add]
    rw [hz _ (by omega), (d1 l j hj).1, (d1 l j hj).2, PB.Alg.cf_add, PB.Alg.cf_add, a1, a2]
  have ew : polyQ w 0 i = abar A (polyQ y 0) i := lb_poly fun j hj => by rw [hw _ (by omega), (d1 i j hj).1, (d1 i j hj).2]
  have et : polyQ ((tOf A x).getD · 0) 0 i = abar A (polysQ x) i := lb_poly fun j hj => by
    simp only [tOf]
    rw [PB.Alg.tab_getD, if_pos (by omega), (d1 i j hj).1, (d1 i j hj).2]
  rw [ew, et]
  have s5 : ∀ g : Nat → Sig.Assemble.Rq, Sig.sumTo 5 g = 0 + g 0 + g 1 + g 2 + g 3 + g 4 := fun g =>
    (Sig.sumTo_succ 4 g).trans (congrArg (· + g 4) ((Sig.sumTo_succ 3 g).trans (congrArg (· + g 3) ((Sig.sumTo_succ 2 g).trans
      (congrArg (· + g 2) ((Sig.sumTo_succ 1 g).trans (congrArg (· + g 1) ((Sig.sumTo_succ 0 g).trans (congrArg (· + g 0) (Sig.sumTo_zero g))))))))))
  simp only [abar, matVec, s5]
  rw [ez 0 (by omega), ez 1 (by omega), ez 2 (by omega), ez 3 (by omega), ez 4 (by omega)]
  grind

def NC {α : Type} : Skel.Prog Bytes Y α → Prop
  | .ret _ => True
  | .ask _ k => ∀ y, NC (k y)
  | .coin .. => False
theorem NC.bind {α β : Type} {T : Skel.Prog Bytes Y α} (h : NC T) {f : α → Skel.Prog Bytes Y β} (hf : ∀ a, NC (f a)) : NC (T.bind f) := by
  induction T with
  | ret a => exact hf a
  | ask x k ih => exact fun y => ih y (h y)
  | coin d k ih => exact h.elim
theorem lb_bind {α β : Type} [Inhabited α] [Inhabited β] (H : Bytes → Y) {T : Skel.Prog Bytes Y α} (h : NC T) (f : α → Skel.Prog Bytes Y β) :
    evalH H (T.bind f) = evalH H (f (evalH H T)) := by
  induction T with
  | ret a => rfl
  | ask x k ih => exact ih _ (h _)
  | coin d k ih => exact h.elim
theorem lb_all (H : Bytes → Y) (l : List Bytes) : NC (askAll l) ∧ evalH H (askAll l) = l.map H := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons x l ih =>
    refine ⟨fun _ => ih.1.bind fun _ => trivial, ?_⟩
    rw [askAll, lb_bind H (show NC (askH _) from fun _ => trivial), Skel.Prog.map, lb_bind H ih.1, ih.2]
    rfl
theorem lb_seed (H : Bytes → Y) (E : Env) (A : Mat) (μ : Y) (ψ : List FP) (l : List ((Nat → Fq) × Nat)) : NC (pickSeed E A μ ψ l) ∧
    evalH H (pickSeed E A μ ψ l) = l.map fun x => selOf E (pickPts A μ (wShift A x.1 (H (gPt ψ x.2))))
      ((pickPts A μ (wShift A x.1 (H (gPt ψ x.2)))).map H) := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons x l ih =>
    refine ⟨fun _ => (lb_all H _).1.bind fun _ => ih.1.bind fun _ => trivial, ?_⟩
    rw [pickSeed, lb_bind H (show NC (askH _) from fun _ => trivial), lb_bind H (lb_all H _).1, Skel.Prog.map, lb_bind H ih.1, ih.2,
      (lb_all H _).2]
    rfl
theorem lb_mapM {α : Type} : ∀ {l : List (Option α)} {r : List α}, l.mapM id = some r → l = r.map some
  | [], _, h => by cases h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [lb_mapM h2, show a = some x from h1]; rfl
theorem lb_flat {α : Type} (z : α) : ∀ (l : List (α × α)), (flatP l).length = 2 * l.length ∧ ∀ g, g < 2 * l.length →
    ∃ p, l[g / 2]? = some p ∧ ((flatP l).getD g z = p.1 ∨ (flatP l).getD g z = p.2)
  | [] => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | p :: l => by
    have ih := lb_flat z l
    have e : flatP (p :: l) = p.1 :: p.2 :: flatP l := rfl
    refine ⟨by rw [e, List.length_cons, List.length_cons, ih.1, List.length_cons]; omega, fun g hg => ?_⟩
    match g, hg with
    | 0, _ => exact ⟨p, rfl, .inl rfl⟩
    | 1, _ => exact ⟨p, rfl, .inr rfl⟩
    | g + 2, hg =>
      obtain ⟨p', h1, h2⟩ := ih.2 g (by rw [List.length_cons] at hg; omega)
      refine ⟨p', ?_, h2⟩
      rw [show (g + 2) / 2 = g / 2 + 1 by omega]; exact h1
theorem lb_pair : ∀ (l seen : List (Sig.NP Int)) {p}, firstPair seen l = some p → (p.1 ∈ seen ∨ p.1 ∈ l) ∧ p.2 ∈ l
  | [], _, _, h => by cases h
  | c :: l, seen, p, h => by
    rw [firstPair] at h
    split at h
    · next c' e => cases h; exact ⟨.inl (List.mem_of_find?_eq_some e), List.mem_cons_self⟩
    · have ih := lb_pair l _ h
      refine ⟨?_, List.mem_cons_of_mem _ ih.2⟩
      rcases ih.1 with a | a
      · rcases List.mem_append.1 a with a | a
        · exact .inl a
        · exact .inr (by rw [List.mem_singleton.1 a]; exact List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ a)
theorem lb_sel {E : Env} {pts : List Bytes} {ys : List Y} {p} (h : selOf E pts ys = some p) : p.1 ∈ ys.map E.chal ∧ p.2 ∈ ys.map E.chal := by
  unfold selOf at h
  split at h
  · have a := lb_pair _ _ h
    refine ⟨?_, (List.mem_filter.1 a.2).1⟩
    rcases a.1 with b | b
    · cases b
    · exact (List.mem_filter.1 b).1
  · cases h
theorem lb_off (o : Ops) (k : Key) (M : Bytes) (wt : Nat → Nat → Int) {c : Sig.NP Int}
    (h : c ∈ ((pickPts (o.E.xa k.ρ) (evalH o.H (muProg k M)) wt).map o.H).map o.E.chal) :
    chalAt o k M wt (offsetOf o k M wt c) = c ∧ offsetOf o k M wt c ∈ best32 (o.E.xa k.ρ) wt := by
  rw [pickPts, List.map_map, List.map_map] at h
  obtain ⟨κ, h1, h2⟩ := List.mem_map.1 h
  unfold offsetOf
  cases e : (best32 (o.E.xa k.ρ) wt).find? fun κ => decide (chalAt o k M wt κ = c) with
  | none => exact absurd (decide_eq_true (show chalAt o k M wt κ = c from h2)) (List.find?_eq_none.1 e κ h1)
  | some κ' =>
    have a := List.find?_some e
    exact ⟨of_decide_eq_true a, List.mem_of_find?_eq_some e⟩
/-- The picks: two for each place, each the challenge at one of the 32 offsets of its place. -/
theorem picks_facts (o : Ops) (k : Key) (M : Bytes) (R : Par) (rs : RS) (wh : List Fq) (ψ : List FP) (I : List Nat) {L : List (Sig.NP Int)}
    (h : evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k M)) ψ I) = some L) :
    L.length = 2 * (nonces I).length ∧ ∀ g, g < L.length → let wt := wtAt o R k rs wh I ψ g
      chalAt o k M wt (offsetOf o k M wt (L.getD g 0)) = L.getD g 0 ∧ offsetOf o k M wt (L.getD g 0) ∈ best32 (o.E.xa k.ρ) wt := by
  rw [picksOf, Skel.Prog.map, lb_bind o.H (lb_seed o.H ..).1, (lb_seed o.H ..).2] at h
  obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have e := lb_mapM h1
  have hl : r.length = (nonces I).length := by
    have := congrArg List.length e
    simp only [List.length_map, List.length_zipIdx] at this; exact this.symm
  have fl := lb_flat (0 : Sig.NP Int) r
  refine ⟨by rw [fl.1, hl], fun g hg => ?_⟩
  rw [fl.1] at hg
  obtain ⟨p, hp, hv⟩ := fl.2 g hg
  have hj : g / 2 < (nonces I).length := by omega
  have e' := congrArg (·[g / 2]?) e
  simp only [List.getElem?_map, List.getElem?_zipIdx, hp, List.getElem?_eq_getElem hj, Option.map_some, Nat.zero_add,
    Option.some.injEq] at e'
  have s := lb_sel e'
  have en : (nonces I).getD (g / 2) 0 = (nonces I)[g / 2] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  intro wt
  refine lb_off o k M wt ?_
  simp only [wt, wtAt, shiftAt, en]
  rcases hv with v | v <;> rw [v]
  · exact s.1
  · exact s.2
theorem lb_encResp (H : Bytes → Y) (x : List FP) (z : List Fq) :
    evalH H (encRespProg x z) = xorB (encRespText z) ((tab 61 fun c => H (encRespPt x c)).flatMap bytesOf) := by
  rw [encRespProg, Skel.Prog.map, lb_bind H (lb_all H _).1, (lb_all H _).2, tab, tab, List.map_map]; rfl
theorem lb_bytes (y : Y) : (bytesOf y).length = 64 := by simp [bytesOf]
theorem lb_rows : ∀ l : List Y, (l.flatMap bytesOf).length = 64 * l.length
  | [] => rfl
  | y :: l => by rw [List.flatMap_cons, List.length_append, lb_bytes, lb_rows l, List.length_cons]; omega
theorem lb_slen (g : Nat → Y) : ((tab 61 g).flatMap bytesOf).length = 3904 := by rw [lb_rows, PB.Alg.tab_len]
theorem lb_head (g : Nat → Y) : ((tab 61 g).flatMap bytesOf).take 32 = (bytesOf (g 0)).take 32 := by
  rw [tab, show 61 = 60 + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.flatMap_cons,
    List.take_append_of_le_length (by rw [lb_bytes]; omega)]
theorem lb_tlen {z : List Fq} (hz : z.length = 1280) : (encRespText z).length = 3872 := by
  rw [(encResp_read (z := z) (n := 0) (by omega)).2.2, hz]
/-- An encrypted share of the response and its opening. -/
theorem encResp_len (H : Bytes → Y) (x : List FP) {z : List Fq} (hz : z.length = 1280) : (evalH H (encRespProg x z)).length = 3872 := by
  rw [lb_encResp, (xor_cancel (by rw [lb_tlen hz, lb_slen]; omega)).2, lb_tlen hz]
theorem encResp_open (H : Bytes → Y) (x : List FP) {z : List Fq} (hz : z.length = 1280) :
    let b := xorB (evalH H (encRespProg x z)) ((tab 61 fun c => H (encRespPt x c)).flatMap bytesOf)
    b.take 32 = List.replicate 32 0 ∧ ∀ n, n < 1280 → (nat (num (cut b (32 + 3 * n) 3)) : Fq) = z.getD n 0 := by
  intro b
  have e : b = encRespText z := by
    simp only [b]; rw [lb_encResp]; exact (xor_cancel (by rw [lb_tlen hz, lb_slen]; omega)).1
  rw [e]
  exact ⟨(encResp_read (z := z) (n := 0) (by omega)).2.1, fun n hn => (encResp_read (by omega)).1⟩
theorem lb_zero : ∀ (n : Nat) {a b : Bytes}, a.length = n → b.length = n →
    xorB (xorB (List.replicate n 0) a) b = List.replicate n 0 → b = a
  | 0, [], [], _, _, _ => rfl
  | n + 1, u :: a, v :: b, h1, h2, h => by
    simp only [xorB, List.replicate_succ, List.zipWith_cons_cons, List.cons.injEq, Nat.zero_xor] at h
    have e : v = u := by
      have := congrArg (u ^^^ ·) h.1
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this; exact this
    rw [e, lb_zero n (by simpa using h1) (by simpa using h2) h.2]
theorem encResp_stray (H : Bytes → Y) (x x' : List FP) {z : List Fq} (hz : z.length = 1280)
    (h : (xorB (evalH H (encRespProg x z)) ((tab 61 fun c => H (encRespPt x' c)).flatMap bytesOf)).take 32 = List.replicate 32 0) :
    (bytesOf (H (encRespPt x' 0))).take 32 = (bytesOf (H (encRespPt x 0))).take 32 := by
  rw [lb_encResp, xorB, xorB, List.take_zipWith, List.take_zipWith, (encResp_read (z := z) (n := 0) (by omega)).2.1, lb_head, lb_head] at h
  exact lb_zero 32 (by rw [List.length_take, lb_bytes]; rfl) (by rw [List.length_take, lb_bytes]; rfl) h

end
end Threshold.Moulin.Hon
