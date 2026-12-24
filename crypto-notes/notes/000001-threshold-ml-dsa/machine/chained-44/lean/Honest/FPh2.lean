import Honest.FPh1
/-! The second reply, the challenge and the key of an honest phase. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq} {un used : List Nat}
  {t : Nat} {P : Place → SP} {I : List Nat} {M : Bytes}
variable {L : List (Sig.NP Int)} {th : Y}

theorem p2_s_le {R : Par} (hR : R.Ok) : R.S.length ≤ 128 := by
  have nd : (R.S.map Fin.val).Nodup := List.pairwise_map.2 (hR.S_sorted.imp fun h => Nat.ne_of_lt h)
  have := nd.length_le_of_subset (l₂ := List.range 128) fun a ha => by
    obtain ⟨i, m, rfl⟩ := List.mem_map.1 ha; exact List.mem_range.2 (hR.S_old i m)
  simpa using this
theorem p2_set_snoc {α : Type} (l : List α) (a b : α) {n : Nat} (h : l.length = n) : (l ++ [a]).set n b = l ++ [b] := by
  subst h; simp
theorem p2_get_snoc {α : Type} (l : List α) (a : α) {n : Nat} (h : l.length = n) : (l ++ [a])[n]? = some a := by
  subst h; simp
theorem p2_tab_cut {α : Type} (g : Nat → α) {N s n : Nat} (h : s + n ≤ N) : ((tab N g).drop s).take n = tab n fun e => g (s + e) := by
  apply List.ext_getElem
  · simp [tab]; omega
  · intro i h1 h2; simp [tab]
theorem p2_filter_at {α : Type} (l : List α) (z : α) (p : Nat → Bool) {g : Nat} (hg : g < l.length) (hp : p g = true) :
    (l.zipIdx.filter fun y => p y.2)[((List.range g).filter p).length]? = some (l.getD g z, g) := by
  have e : l.zipIdx = (List.range l.length).map fun n => (l.getD n z, n) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp at h1; simp [h1]
  obtain ⟨u, hu⟩ : ∃ u, l.length = g + (u + 1) := ⟨l.length - g - 1, by omega⟩
  rw [e, List.filter_map, hu, List.range_add, List.range_succ_eq_map, List.filter_append, List.map_append]
  have e2 : (List.filter ((fun y : α × Nat => p y.2) ∘ fun n => (l.getD n z, n)) (List.range g)) = (List.range g).filter p := rfl
  rw [e2, List.getElem?_append_right (by simp)]
  simp [hp]
theorem p2_call_phase {Q : SP} {cs : List Common} {k : Key} {φ : RPhase} {inp msg : Bytes} {y : Got} (h1 : Q.dead = false) (h2 : Q.cs = some cs)
    (h3 : Q.hd.kh = some k) (h4 : Q.name.isSome) (h5 : Q.phases[inp.headD 255]? = some φ) (h6 : φ.over = false) (h7 : φ.r < 3)
    (h8 : (phasePlan U Q φ).read inp.tail = some y) : call o U Q .phase inp msg = online o U Q cs k (inp.headD 255) φ y.1 y.2.1 := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h4
  have c : ¬ (φ.over = true ∨ 3 ≤ φ.r) := by rw [h6]; simp; omega
  unfold call
  simp only [h1, h2, h3, hn, h5, h8, Bool.false_eq_true, if_false, if_neg c]
theorem p2_call_free {Q : SP} {φ : RPhase} {u g : Nat} {z : List FP} (h1 : Q.dead = false) (h5 : Q.phases[u]? = some φ) (h6 : φ.over = false)
    (hz : z.length = 10) : call o U Q .free (u :: g :: encP z) [] = free Q u φ g z := by
  unfold call
  simp only [h1, Bool.false_eq_true, if_false, List.headD_cons, List.drop_succ_cons, List.drop_zero, keyRead_enc hz, h5, h6,
    List.getD_cons_succ, List.getD_cons_zero]
theorem p2_team_at (h : Ready o U hd k x d a rs wh un used t P) (φ : Place → RPhase) :
    Team U (U.par hd).S (U.par hd).f fun i => stAt o (U.par hd) k rs I M (P i) (φ i) := ⟨h.team.me, h.team.pk⟩
theorem p2_low_form (E : Env) (z key : Sec) (w : What) (hw : w.lin) (hl : w.low) : form E z key w = form E (lowOf z) key w :=
  PB.form_low (o := z) (o' := lowOf z) E key (fun _ c => (if_pos c).symm) (Eq.refl z.q) w hw hl
theorem p2_z_len (z key : Sec) (e : Nat) (c : Sig.NP Int) : (zShare z key e c).length = 1024 := PB.Alg.tab_len _ _
theorem p2_fit_form (h : Ready o U hd k x d a rs wh un used t P) (w : What) (hw : w.lin) (hl : w.low) :
    FitVec (U.par hd).f (U.par hd).S (fun i => form o.E (P i).out (P i).share.sec w) (form o.E (lowOf a) (keySec x) w) :=
  fitVec_congr (fitVec_form o.E h.low h.key.2.2.2 w hw) fun _ _ => p2_low_form _ _ _ w hw hl
theorem p2_fit_v (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) :
    FitVec (U.par hd).f (U.par hd).S (fun i => vV o (U.par hd) rs I L (P i)) ⟨(rows (U.par hd) rs I L).map (vOf x d), []⟩ := by
  have r := (rows_facts h q hL).2.2.2.2.2
  have f := p2_fit_form h (.v (tab 2048 fun n => (x n : FP) - (d.sh n : FP)) I (rows (U.par hd) rs I L)) rfl
    fun z hz => ⟨by have := (r z hz).1; omega, by have := (r z hz).2.1; omega⟩
  have e : form o.E (lowOf a) (keySec x) (.v (tab 2048 fun n => (x n : FP) - (d.sh n : FP)) I (rows (U.par hd) rs I L)) =
      ⟨(rows (U.par hd) rs I L).map (vOf x d), []⟩ := by
    show Vec.mk _ _ = _
    rw [List.map_congr_left fun z hz => v_value h.draw.2 (r z hz).1 (r z hz).2.1 (r z hz).2.2 z.2.2]
  rw [e] at f
  exact fitVec_congr f fun j hj => by unfold vV; rw [(h.partySlot j hj).2.2.2.2.2.2.2.2.2.1]
theorem p2_vV_len (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) (Q : SP) :
    (vV o (U.par hd) rs I L Q).Len (L.length, 0) := ⟨by show (List.map _ _).length = _; rw [List.length_map, (rows_facts h q hL).1], rfl⟩

theorem ph_second (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans2 o U (U.par hd) rs I L th (P i))) {i : Place} (hi : i ∈ (U.par hd).S) :
    call o U (stAt o (U.par hd) k rs I M (P i) (ph2 o (U.par hd) k rs I M L th (P i))) .phase (reply2 (U.par hd) t I m i) [] =
      (ans3 o (U.par hd) x d rs I L (P i), stAt o (U.par hd) k rs I M (P i) (ph3 o k rs I M L th), none) := by
  obtain ⟨s1, s2, s3, -, s5, -, ⟨c, c', s7⟩, s8, -, -, -, -, s13, -⟩ := h.partySlot i hi
  have l6 := (rows_facts h q hL).2.2.1
  obtain ⟨y, y1, y2, y3, y4⟩ := echo_read h (len := L.length) (key := 0) (b := m) (sum := fun _ => []) (e := fun i => vV o (U.par hd) rs I L (P i))
    (th := th) (nm := .gv L) (by omega) (fun j _ => p2_vV_len h q hL _)
    (fun j hj => ⟨[], by rw [hm j hj]; simp [ans2, outOf, Text.enc]⟩) hi ⟨rfl, by simp⟩
    (Q := stAt o (U.par hd) k rs I M (P i) (ph2 o (U.par hd) k rs I M L th (P i))) ⟨s1, s2⟩
  have e0 : reply2 (U.par hd) t I m i = echoReply (U.par hd) t L.length m (fun _ => []) i := by unfold reply2; rw [hL]
  rw [e0, p2_call_phase (Q := stAt o (U.par hd) k rs I M (P i) (ph2 o (U.par hd) k rs I M L th (P i))) (cs := rs.cs ++ [c, c']) (k := k) (φ := ph2 o (U.par hd) k rs I M L th (P i)) (y := (y, [], [])) s3 s7
    (by show (P i).hd.kh = _; rw [s1]; exact h.ok.2.2) s5 (by rw [y1]; exact p2_get_snoc _ _ s13) rfl (by show 2 < 3; omega) y2, y1]
  have T := p2_team_at (I := I) (M := M) h fun j => ph2 o (U.par hd) k rs I M L th (P j)
  have ok := echoIn_ok o U T h.grp hi (th := th) (nm := .gv L) (p2_fit_v h q hL) (fun j _ => p2_vV_len h q hL _) (x := y)
    (by rw [y3]) (by rw [y3]) (fun j => by rw [y3]) y4
  have val : valV (U.par hd).S y.x.com.ents (L.length, 0) = ⟨(rows (U.par hd) rs I L).map (vOf x d), []⟩ :=
    fitVec_val h.grp (fitVec_congr (p2_fit_v h q hL) fun j hj => by rw [y3]; exact if_pos hj)
      ⟨by show (List.map _ _).length = _; rw [List.length_map, (rows_facts h q hL).1], rfl⟩
  have g1 := (T.me i hi).2.1
  have g2 := (T.me i hi).2.2
  have ts : (U.par (P i).hd).kits (rs.cs ++ [c, c']) I = (U.par hd).kits rs.cs I := by
    rw [s1]; exact (cs_ext _ s8 _ o.E (o.E.xa k.ρ) [] (fun _ => 0) [] I).1
  unfold Spec.online
  rw [if_neg (by show ¬ (2 : Nat) = 1; omega)]
  refine (ok _).trans ?_
  show (RAns.msg _ _ _, _, _) = _
  rw [g1, g2]
  show (RAns.msg { sum := form o.E (P i).out (P i).share.sec (.gate I (lag ptP (U.par hd).S (P i).i 0) ((U.par hd).S.idxOf (P i).i) (U.par hd).S.length
      ((sides ((U.par (P i).hd).kits (rs.cs ++ [c, c']) I)).zip (valV (U.par hd).S y.x.com.ents (L.length, 0)).p)), encResps := _ } [] [],
    { st1 o (U.par hd) k rs I M (P i) with phases := ((P i).phases ++ [ph2 o (U.par hd) k rs I M L th (P i)]).set t (ph3 o k rs I M L th) }, none) = _
  rw [ts, val, p2_set_snoc _ _ _ s13]
  rfl
theorem p2_chalIxV_len (R : Par) (Q : SP) : (chalIxV o R x d rs I L Q).Len (60 * R.S.length, 0) := ⟨PB.Alg.tab_len _ _, rfl⟩
theorem p2_enc3 (R : Par) (Q : SP) : outOf (ans3 o R x d rs I L Q) = Text.enc ⟨[], { sum := chalIxV o R x d rs I L Q }, []⟩ ++
    ((locked R.f (R.S.idxOf Q.i) R.S.length I L).map (encRespOf o I Q)).flatten := by
  simp [ans3, outOf, Text.enc, encM]
theorem p2_read3 (R : Par) (Q : SP) : (({ sum := (60 * R.S.length, 0) } : Form).read (outOf (ans3 o R x d rs I L Q))).m.sum = chalIxV o R x d rs I L Q := by
  rw [p2_enc3, Form.read_enc]
  unfold Form.Fits
  exact ⟨rfl, by simp, p2_chalIxV_len (o := o) (x := x) (d := d) (rs := rs) (I := I) (L := L) R Q, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl, rfl, rfl, by simp⟩
theorem p2_opens_eq (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) :
    (∀ z ∈ opens (U.par hd) x d rs I L, z.1 < 200) ∧
      (opens (U.par hd) x d rs I L).map (bShare (lowOf a)) = (rows (U.par hd) rs I L).map (bitOf x d) := by
  obtain ⟨-, -, -, r1, -, r⟩ := rows_facts h q hL
  unfold opens
  rw [← r1, List.zip_map', List.map_map]
  refine ⟨fun z hz => ?_, List.map_congr_left fun z hz => b_value h.draw.2 h.draw.1 (c := z.1) (r z hz).2.1 (r z hz).2.2 z.2.2⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  have := (r u hu).2.1
  show u.2.1 < 200
  omega
theorem p2_key_gen (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans3 o (U.par hd) x d rs I L (P i))) {g : Nat} (n1 : g < L.length)
    {i : Place} (hi : i ∈ (U.par hd).S) : keyFrom (U.par hd) m i g = tab 10 fun e =>
      a.p (xb + 8192 * phNo I + 10 + (60 * (U.par hd).S.idxOf i + 10 * g + e)) * (1 + nuOf ((rows (U.par hd) rs I L).map (bitOf x d)) g) +
        (keyOf (P i).out (phNo I) g).getD e 0 := by
  obtain ⟨r0, r2, r6, -⟩ := rows_facts h q hL
  obtain ⟨o1, o2⟩ := p2_opens_eq h q hL
  have hp : phNo I < 32 := q.shape.2.2.2.2.1
  have ix := List.idxOf_lt_length_of_mem hi
  unfold keyFrom sumV
  rw [p2_tab_cut _ (by show 60 * _ + 10 * g + 10 ≤ 60 * _; omega)]
  refine PB.Alg.tab_congr fun e he => ?_
  rw [lsum_congr (g := fun l => (form o.E (P l).out (P l).share.sec (.gate I (lag ptP (U.par hd).S l 0) ((U.par hd).S.idxOf l) (U.par hd).S.length
      (opens (U.par hd) x d rs I L))).p.getD (60 * (U.par hd).S.idxOf i + 10 * g + e) 0) fun l hl => by
    show (((_ : Form).read (m l)).m.sum).p.getD _ 0 = _
    rw [hm l hl, p2_read3]; unfold chalIxV; rw [(h.partySlot l hl).2.1],
    chalIx_total o.E h.grp (p2_s_le h.ok.1.1) (o := fun l => (P l).out) (key := fun l => (P l).share.sec) hp h.low (fun e he => h.pads _ e hp he) o1 hi
      (by omega) he, o2]
/-- At the selected challenge the sum is the key. -/
theorem key_sel (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans3 o (U.par hd) x d rs I L (P i))) {g : Nat} (hg : selected x d (rows (U.par hd) rs I L) = some g)
    {i : Place} (hi : i ∈ (U.par hd).S) : keyFrom (U.par hd) m i g = keyOf (P i).out (phNo I) g := by
  obtain ⟨r0, r2, r6, -⟩ := rows_facts h q hL
  obtain ⟨n1, n2⟩ := nu_sel (by rw [r0]; exact ⟨r2, r6⟩) hg
  rw [r0] at n1
  rw [p2_key_gen h q hL hm n1 hi, n2]
  unfold keyOf
  refine PB.Alg.tab_congr fun e he => ?_
  rw [PB.Alg.tab_getD, if_pos he]
  grind
theorem p2_newB_ex {f K : Nat} {live ins : Nat → Bool} {xk : Nat → FP} {yk : Nat → Fq} {n : Nat} (h1 : xb ≤ n) (h2 : ins n = true) :
    (newB f K live ins xk yk d).p n = (d.ex (n - xb) : FP) := by
  have : ¬ n < 2048 := by unfold xb at h1; omega
  simp only [newB, if_neg this, if_pos h1, h2, if_true]
theorem p2_last_mem {J : List Nat} (h : 2 ≤ J.length) : J.getLastD 0 ∈ J := by
  cases J with
  | nil => simp at h
  | cons u v => first | (rw [List.getLastD_cons]; exact List.getLastD_mem_cons ..) | (rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]; exact List.getLast_mem _) | simp
theorem p2_ex_val (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {u : Nat} (hu : u < 10 + 60 * (U.par hd).S.length) :
    a.p (xb + 8192 * phNo I + u) = (d.ex (8192 * phNo I + u) : FP) := by
  have hp : phNo I < 32 := q.shape.2.2.2.2.1
  have sl := p2_s_le h.ok.1.1
  have h24 : phNo I < nPh := by
    have l := p2_last_mem q.shape.2.1
    have c := (h.codes _ (q.un _ l)).2
    have := q.shape.2.2.2.1
    rw [if_neg (by omega)] at c
    exact Nat.lt_of_lt_of_le c (Nat.min_le_left ..)
  have c : xb + 8192 * phNo I + u < pv := by unfold xb pv; omega
  have ix : (U.par hd).inX (xb + 8192 * phNo I + u) = true := by
    unfold Par.inX
    refine decide_eq_true ⟨by omega, ?_, ?_⟩
    · rw [show (xb + 8192 * phNo I + u - xb) / 8192 = phNo I by omega]; exact h24
    · rw [show (xb + 8192 * phNo I + u - xb) % 8192 = u by omega]; omega
  rw [h.draw.2 _ c, p2_newB_ex (by omega) ix, show xb + 8192 * phNo I + u - xb = 8192 * phNo I + u by omega]
theorem p2_encM_sum (v : Vec) : encM ({ sum := v }, []) = body v := by
  have z : (ids.flatMap fun _ : Place => body Vec.nil ++ body Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  have b : body Vec.nil = [] := rfl
  show body v ++ body .nil ++ body .nil ++ body .nil ++ ids.flatMap (fun _ : Place => body Vec.nil ++ body Vec.nil) ++ [] = _
  rw [z]; simp only [b, List.append_nil]
/-- The coordinator cuts the encrypted share of the response of challenge g. -/
theorem unlock_eq (h : Ready o U hd k x d a rs wh un used t P) (hL : L.length = 2 * (nonces I).length) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans3 o (U.par hd) x d rs I L (P i))) {g : Nat} (hg : g < L.length) {i : Place}
    (hi : EncResps (U.par hd) I g i) : unlock o (U.par hd) I m i g = xorB (encRespOf o I (P i) (L.getD g 0, g))
      ((tab 49 fun c => o.H (encRespPt (keyFrom (U.par hd) m i g) c)).flatMap bytesOf) := by
  have s2 := (h.partySlot i hi.1).2.1
  have fa := p2_filter_at L 0 (fun u => decide (((U.par hd).S.idxOf i + ((U.par hd).S.length - 1) * ((6 * phNo I + u) * ((U.par hd).f + 1))) %
    (U.par hd).S.length ≤ (U.par hd).f)) hg (decide_eq_true hi.2)
  have e1 : (List.range g).filter (fun u => decide (EncResps (U.par hd) I u i)) = (List.range g).filter fun u =>
      decide (((U.par hd).S.idxOf i + ((U.par hd).S.length - 1) * ((6 * phNo I + u) * ((U.par hd).f + 1))) % (U.par hd).S.length ≤ (U.par hd).f) :=
    List.filter_congr fun u _ => decide_eq_decide.2 ⟨fun c => c.2, fun c => ⟨hi.1, c⟩⟩
  rw [← e1] at fa
  have fb : (locked (U.par hd).f ((U.par hd).S.idxOf i) (U.par hd).S.length I L)[((List.range g).filter fun u => decide (EncResps (U.par hd) I u i)).length]? =
    some (L.getD g 0, g) := fa
  have e2 : (Text.enc ⟨[], { sum := chalIxV o (U.par hd) x d rs I L (P i) }, []⟩).length = lenP (60 * (U.par hd).S.length) := by
    have := p2_chalIxV_len (o := o) (x := x) (d := d) (rs := rs) (I := I) (L := L) (U.par hd) (P i)
    show ([] ++ encM ({ sum := chalIxV o (U.par hd) x d rs I L (P i) }, [])).length = _
    rw [List.nil_append, p2_encM_sum, length_body, this.1, this.2]
    rfl
  have hF : ∀ y, (encRespOf o I (P i) y).length = 3104 := fun y => encResp_len o.H _ (p2_z_len _ _ _ _)
  have key : cut (m i) (lenP (60 * (U.par hd).S.length) + 3104 * ((List.range g).filter fun u => decide (EncResps (U.par hd) I u i)).length) 3104 =
      encRespOf o I (P i) (L.getD g 0, g) := by
    rw [hm i hi.1, p2_enc3, s2, ← e2]
    generalize encRespOf o I (P i) = F at hF ⊢
    generalize Text.enc _ = pre
    generalize locked _ _ _ I L = lk at fb ⊢
    generalize (List.filter _ (List.range g)).length = n at fb ⊢
    have := cut_flatten (l := lk.map F) (n := 3104) (fun b hb => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb; exact hF y) pre [] (k := n)
      (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 fb).1)
    rw [List.append_nil] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_map, fb]
    rfl
  unfold unlock
  rw [key]
theorem chalIx_sel (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans3 o (U.par hd) x d rs I L (P i)))
    (hs : ¬ Stray o (U.par hd) I d P m (selected x d (rows (U.par hd) rs I L))) :
    chalIxOf o (U.par hd) I m = selected x d (rows (U.par hd) rs I L) := by
  obtain ⟨r0, r2, r6, -⟩ := rows_facts h q hL
  have no : ∀ g, g < 2 * (nonces I).length → selected x d (rows (U.par hd) rs I L) ≠ some g →
      ¬ ∀ i, EncResps (U.par hd) I g i → (unlock o (U.par hd) I m i g).take 32 = List.replicate 32 0 := fun g h1 h2 c => by
    refine hs ⟨g, h1, h2, fun i hi => ?_⟩
    have n1 : g < L.length := by omega
    by_cases e : keyFrom (U.par hd) m i g = keyOf (P i).out (phNo I) g
    · refine .inl fun u hu => ?_
      have nz := nu_ne (x := x) (d := d) (L := rows (U.par hd) rs I L) (by rw [r0]; exact ⟨r2, r6⟩) (by rw [r0]; exact n1) h2
      have ix := List.idxOf_lt_length_of_mem hi.1
      have w := congrArg (fun l => l.getD u 0) ((p2_key_gen h q hL hm n1 hi.1).symm.trans e)
      have ev := p2_ex_val h q (u := 10 + (60 * (U.par hd).S.idxOf i + 10 * g + u)) (by omega)
      simp only [PB.Alg.tab_getD, if_pos hu] at w
      rw [show xb + 8192 * phNo I + 10 + (60 * (U.par hd).S.idxOf i + 10 * g + u) =
        xb + 8192 * phNo I + (10 + (60 * (U.par hd).S.idxOf i + 10 * g + u)) by omega, ev] at w
      rw [show 8192 * phNo I + 10 + 60 * (U.par hd).S.idxOf i + 10 * g + u = 8192 * phNo I + (10 + (60 * (U.par hd).S.idxOf i + 10 * g + u)) by omega]
      generalize ((d.ex _ : Nat) : FP) = A at w ⊢
      generalize nuOf _ g = N at w nz
      generalize List.getD _ u (0 : FP) = B at w
      grind
    · refine .inr ⟨e, encResp_stray o.H _ _ (p2_z_len (P i).out (P i).share.sec ((nonces I).getD (g / 2) 0) (L.getD g 0)) ?_⟩
      have := c i hi
      rw [unlock_eq h hL hm n1 hi] at this
      exact this
  unfold chalIxOf
  cases e : selected x d (rows (U.par hd) rs I L) with
  | none => exact List.find?_range_eq_none.2 fun g hg => by rw [decide_eq_false (no g hg (by rw [e]; simp))]; rfl
  | some g =>
    have n1 := (nu_sel (by rw [r0]; exact ⟨r2, r6⟩) e).1
    rw [r0] at n1
    refine List.find?_range_eq_some.2 ⟨decide_eq_true fun i hi => ?_, List.mem_range.2 (by omega), fun j hj => ?_⟩
    · rw [unlock_eq h hL hm n1 hi, key_sel h q hL hm e hi.1]
      exact (encResp_open o.H _ (p2_z_len (P i).out (P i).share.sec ((nonces I).getD (g / 2) 0) (L.getD g 0))).1
    · have := no j (by omega) (by rw [e]; simp; omega)
      rw [decide_eq_false this]; rfl
theorem resp_val (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) (hL : L.length = 2 * (nonces I).length) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans3 o (U.par hd) x d rs I L (P i))) {g : Nat} (hg : selected x d (rows (U.par hd) rs I L) = some g)
    (ψ : List FP) {n : Nat} (hn : n < 1024) : let e := (nonces I).getD (g / 2) 0
    response o (U.par hd) rs I ψ m g n = (a.q (2048 * e + n) + ypub (U.par hd) rs.cs rs.h e n) +
      (toq (L.getD g 0) * polysQ x (n / 256)).coeff (n % 256) + ((offs (shiftAt o ψ g) n : Int) : Fq) := by
  intro e
  obtain ⟨r0, r2, r6, -⟩ := rows_facts h q hL
  have n1 := (nu_sel (by rw [r0]; exact ⟨r2, r6⟩) hg).1
  rw [r0] at n1
  unfold response
  rw [interp_congr (w := fun i => (zShare (P i).out (P i).share.sec e (L.getD g 0)).getD n 0) fun i hi => by
      have hi' : EncResps (U.par hd) I g i := of_decide_eq_true (List.mem_filter.1 hi).2
      rw [unlock_eq h hL hm n1 hi', key_sel h q hL hm hg hi'.1]
      exact (encResp_open o.H _ (p2_z_len (P i).out (P i).share.sec e (L.getD g 0))).2 n hn,
    (lockers h.ok.1.1 I g).2 (z_fit (o := fun i => (P i).out) h.fit.2 h.key.2.2.2 e (L.getD g 0) hn)]
  show _ + ypub _ _ _ e n + _ = _
  grind
/-- The key ends the phase; at a challenge it returns the later nonces. -/
theorem ph_free (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {i : Place} (hi : i ∈ (U.par hd).S) :
    let Q := stAt o (U.par hd) k rs I M (P i) (ph3 o k rs I M L th); let Q' := stAt o (U.par hd) k rs I M (P i) { ph3 o k rs I M L th with over := true }
    (call o U Q .free (t :: 6 :: encP (List.replicate 10 0)) []).2.1 = Q' ∧ ∀ g, g < 2 * (nonces I).length →
      (call o U Q .free (t :: g :: encP (keyOf (P i).out (phNo I) g)) []).2.1 = { Q' with unused := returns (used ++ I) (un.filter (· ∉ I)) I g } := by
  obtain ⟨-, -, s3, -, -, -, -, -, -, -, s11, s12, s13, -⟩ := h.partySlot i hi
  intro Q Q'
  have n3 : (nonces I).length ≤ 3 := by have := q.shape.2.2.1; simp [nonces]; omega
  have st : Q.phases.set t { ph3 o k rs I M L th with over := true } = Q'.phases := p2_set_snoc _ _ _ s13
  refine ⟨?_, fun g hg => ?_⟩
  · rw [p2_call_free (Q := Q) (φ := ph3 o k rs I M L th) s3 (p2_get_snoc _ _ s13) rfl (by simp)]
    unfold free
    rw [if_pos (by show 2 * (nonces I).length ≤ 6; omega), st]
    rfl
  · rw [p2_call_free (Q := Q) (φ := ph3 o k rs I M L th) (z := keyOf (P i).out (phNo I) g) s3 (p2_get_snoc _ _ s13) rfl (PB.Alg.tab_len _ _)]
    unfold free
    have u1 : Q.phases.flatMap (·.I) = used ++ I := by show ((P i).phases ++ [_]).flatMap _ = _; rw [List.flatMap_append, s12]; simp [ph3, ph0]
    have u2 : Q.unused = un.filter (· ∉ I) := by show (P i).unused.filter _ = _; rw [s11]
    rw [if_neg (by show ¬ 2 * (nonces I).length ≤ g; omega), if_neg (by show ¬ (3 : Nat) ≠ 3; simp), if_pos (by rfl), st, u1, u2]
    rfl
end
end Threshold.Moulin.Hon
