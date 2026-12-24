import Honest.FPhDef
import Honest.BRead
/-! The request and the first reply of an honest phase. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq} {un used : List Nat}
  {t : Nat} {P : Place → SP} {I : List Nat} {M : Bytes}

theorem call_begin {Q : SP} {r n cs} (h0 : Q.dead = false) (h1 : Q.rid = some r) (h2 : Q.cs = some cs) (h3 : Q.hd.kh = some k)
    (h4 : Q.name = some n) {inp : Bytes} (h5 : inp.length % 2 = 0) (msg : Bytes) :
    call o U Q .begin inp msg = begin o U Q cs k (codesOf inp) msg := by
  unfold call
  simp only [h0, h1, h2, h3, h4, h5, if_true, Bool.false_eq_true, if_false]
theorem call_phase {Q : SP} {n cs φ y} (h0 : Q.dead = false) (h2 : Q.cs = some cs) (h3 : Q.hd.kh = some k) (h4 : Q.name = some n)
    {inp : Bytes} (h5 : Q.phases[inp.headD 255]? = some φ) (h6 : φ.over = false) (h7 : φ.r < 3) (h8 : (phasePlan U Q φ).read inp.tail = some y)
    (msg : Bytes) : call o U Q .phase inp msg = online o U Q cs k (inp.headD 255) φ y.1 y.2.1 := by
  have c : ¬ (φ.over = true ∨ 3 ≤ φ.r) := by rw [h6]; simp; omega
  unfold call
  simp only [h0, h2, h3, h4, h5, h8, Bool.false_eq_true, if_false, if_neg c]
theorem at_snoc {α : Type} {l : List α} {t : Nat} (h : l.length = t) (a : α) : (l ++ [a])[t]? = some a := by
  subst h; simp
theorem set_snoc {α : Type} {l : List α} {t : Nat} (h : l.length = t) (a b : α) : (l ++ [a]).set t b = l ++ [b] := by
  subst h; simp
theorem Ready.pk (h : Ready o U hd k x d a rs wh un used t P) : (U.par hd).k = 10 := by
  have k1 : (U.par hd).kind = .batch := h.ok.2.1
  unfold Par.k; rw [if_pos ⟨k1, (h.ok.1.1.K_ok k1).2⟩]
theorem echo_text (h : Ready o U hd k x d a rs wh un used t P) {len : Nat} {v : Vec} {th : Y} {nm : Tn} {y : Place → Vec} {i : Place}
    (hi : i ∈ (U.par hd).S) (hv : v.Len (len, 0)) (r : Bytes) :
    (postForm (U.par hd).S (.echo, len, 0) i).read (Text.enc ⟨[], { ent := v }, tagsFor o U (P i) th nm y⟩ ++ r) =
      ⟨[], { ent := v }, tagsFor o U (P i) th nm y⟩ := by
  have tf := tagsFor_form o U h.team hi th nm y
  have z : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
  exact Form.read_enc (F := { ent := (len, 0), to := (U.par hd).S.filter (· ≠ i) })
    ⟨rfl, fun _ m => absurd m List.not_mem_nil, z, hv, z, z, fun _ => ⟨z, z⟩, rfl, rfl, tf.1, tf.2⟩ r
/-- The coordinator's reply to texts of an echo among the signers is read as the entries and tags that were sent. -/
theorem echo_read (h : Ready o U hd k x d a rs wh un used t P) {len key : Nat} {b sum : Place → Bytes} {e : Place → Vec} {th : Y} {nm : Tn}
    (hl : len < 2 ^ 32) (he : ∀ i ∈ (U.par hd).S, (e i).Len (len, 0))
    (hb : ∀ i ∈ (U.par hd).S, ∃ r, b i = Text.enc ⟨[], { ent := e i }, tagsFor o U (P i) th nm fun _ => e i⟩ ++ r)
    {j : Place} (hj : j ∈ (U.par hd).S) (hs : Octs key (sum j)) {Q : SP} (hQ : Q.hd = hd ∧ Q.i = j) :
    ∃ y : RReply, (echoReply (U.par hd) t len b sum j).headD 255 = t ∧
      (echoPlan U Q (len, 0) key 0).read (echoReply (U.par hd) t len b sum j).tail = some (y, sum j, []) ∧
      y.x.com = ⟨.nil, fun i => if i ∈ (U.par hd).S then e i else .nil, .none, []⟩ ∧
      ∀ i ∈ (U.par hd).S, i ≠ j → y.tags i = tag o (P i) th nm i j j (e i) := by
  let S := (U.par hd).S
  let X := fun i => if i ∈ S then (postForm S (.echo, len, 0) i).read (b i) else ({} : Text)
  have hX : ∀ i ∈ S, X i = ⟨[], { ent := e i }, tagsFor o U (P i) th nm fun _ => e i⟩ := fun i hi => by
    obtain ⟨r, hr⟩ := hb i hi
    show (if i ∈ S then _ else _) = _
    rw [if_pos hi, hr]; exact echo_text h hi (he i hi) r
  have hX' : ∀ i, i ∉ S → X i = {} := fun i hi => if_neg hi
  have tg : ∀ i ∈ S, (X i).tag j = if j ≠ i then tag o (P i) th nm i j j (e i) else [] := fun i hi => by
    rw [hX i hi]
    show ((tagsFor o U (P i) th nm fun _ => e i).lookup j).getD [] = _
    rw [tagsFor_look o U h.team h.grp.nodup hi]
    by_cases c : j ≠ i
    · rw [if_pos ⟨hj, c⟩, if_pos c]
    · rw [if_neg (fun z => c z.2), if_neg c]
  have cm : postCom S (.echo, len, 0) (fun i => (X i).m) = ⟨.nil, fun i => if i ∈ S then e i else .nil, .none, []⟩ := by
    have : (fun i => if Post.echo = .echo ∧ i ∈ S then (X i).m.ent else Vec.nil) = fun i => if i ∈ S then e i else .nil := by
      funext i
      by_cases c : i ∈ S
      · rw [if_pos ⟨rfl, c⟩, if_pos c, hX i c]
      · rw [if_neg (fun z => c z.2), if_neg c]
    show Common.mk (if Post.echo = .sum then _ else .nil) (fun i => if Post.echo = .echo ∧ i ∈ S then (X i).m.ent else Vec.nil) .none [] = _
    rw [this, if_neg (by decide)]
  have G : (Q.at U).G = S := by
    have k : ¬ hd.kind = .reshare := by rw [h.ok.2.1]; decide
    show (if Q.hd.kind = .reshare then (U.par Q.hd).N else (U.par Q.hd).S) = _
    rw [hQ.1, if_neg k]
  have z : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
  refine ⟨⟨⟨postCom S (.echo, len, 0) fun i => (X i).m, noPriv⟩, fun i => (X i).tag j⟩, rfl, ?_, cm, fun i hi ne => ?_⟩
  · have w := wire_roots (pl := { rc := 0 }) (pl' := echoPlan U Q (len, 0) key 0) rfl
      (⟨⟨postCom S (.echo, len, 0) fun i => (X i).m, noPriv⟩, fun i => (X i).tag j⟩, sum j, [])
    refine (congrArg _ w).trans (read_wire (small_echo U Q ⟨hl, by simp⟩ key 0) ?_)
    unfold Plan.Fits
    simp only [cm]
    refine ⟨z, fun c => absurd c Bool.false_ne_true, rfl, trivial, fun i => ⟨?_, z, z, z, rfl, ?_⟩, rfl, z, hs, rfl⟩
    · show Vec.Len _ (on (Q.at U).G (len, 0) i)
      rw [G]; unfold on
      by_cases c : i ∈ S
      · rw [if_pos c, if_pos c]; exact he i c
      · rw [if_neg c, if_neg c]; exact z
    · have tq : (echoPlan U Q (len, 0) key 0).tag i ↔ i ∈ S ∧ i ≠ j := by
        show (i ∈ (Q.at U).G ∧ i ≠ Q.i) ↔ _
        rw [G, hQ.2]
      by_cases c : i ∈ S
      · rw [tg i c]
        by_cases c' : i = j
        · rw [if_neg (fun y => (tq.1 y).2 c'), if_neg (fun y => y c'.symm)]
        · rw [if_pos (tq.2 ⟨c, c'⟩), if_pos (fun y => c' y.symm)]; exact octs_take _ _
      · rw [if_neg (fun y => c (tq.1 y).1), hX' i c]; rfl
  · show (X i).tag j = _
    rw [tg i hi, if_pos (fun y => ne y.symm)]
theorem ph_begin (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {i : Place} (hi : i ∈ (U.par hd).S) :
    call o U (P i) .begin (codeBytes I) M = (ans1 o U (U.par hd) rs I M (P i), st1 o (U.par hd) k rs I M (P i), none) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, ⟨c, c', e7⟩, e8, -, -, e11, -⟩ := h.partySlot i hi
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 e4
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 e5
  have sm : ∀ c ∈ I, c < 2 ^ 16 := fun c hc => by
    obtain ⟨s1, s2, -, s4, s5, s6, -⟩ := q.shape
    have ne : I ≠ [] := fun z => by rw [z] at s2; simp at s2
    rw [← List.dropLast_concat_getLast ne, List.mem_append] at hc
    rcases hc with hc | hc
    · have := s6 c hc; omega
    · rw [List.mem_singleton] at hc
      have : I.getLastD 0 = I.getLast ne := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]; rfl
      unfold phNo at s5; omega
  have ce := codesOf_enc sm
  have G := (h.team.me i hi).2.1
  unfold codeBytes
  rw [call_begin e3 hr e7 (by rw [e1]; exact h.ok.2.2) hn ce.2, ce.1]; unfold Spec.begin
  rw [if_neg (fun z => z ⟨q.head, by rw [e1]; exact h.ok.2.1, by rw [e1, h.pk, List.length_append, e8]; rfl, q.shape,
    fun c hc => by rw [e11]; exact q.un c hc⟩)]
  unfold ans1 st1 ph0 th2 th1 others
  rw [← e6, ← G]; rfl
/-- The seals of the messages 1 open. -/
theorem ph_open (h : Ready o U hd k x d a rs wh un used t P) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans1 o U (U.par hd) rs I M (P i))) {i : Place} (hi : i ∈ (U.par hd).S) :
    sumFor (others (U.par hd)) m i = sumKey o (P i) (th1 o rs I M) none (others (U.par hd) i) ∧ Octs 48 (sumFor (others (U.par hd)) m i) ∧
    opened1 o (U.par hd) rs I M m i =
      Text.enc ⟨[], { ent := psiV o I M (P i) }, tagsFor o U (P i) (th2 o rs I M) .wListed fun _ => psiV o I M (P i)⟩ := by
  have mo : ∀ {l j : Place}, j ∈ others (U.par hd) l ↔ j ∈ (U.par hd).S ∧ j ≠ l := by
    intro l j; unfold others; rw [List.mem_filter, decide_eq_true_iff]
  have dl : ∀ (b : Bytes) (l j : Place), (derive o b (.vtag l j (th1 o rs I M) none)).length = 48 := fun b l j => length_take _ _
  have me := fun l hl => (h.team.me l hl).1
  have out : ∀ l ∈ (U.par hd).S, ∃ pl, pl = plain ({ ent := psiV o I M (P l) }, tagsFor o U (P l) (th2 o rs I M) .wListed fun _ => psiV o I M (P l)) [] ∧
      m l = ((others (U.par hd) l).map fun j => (j, derive o ((P l).pk j) (.vtag l j (th1 o rs I M) none))).flatMap (·.2) ++ ([] : List Bytes).flatten ++
        xorB pl ((o.ro (.key (sumKey o (P l) (th1 o rs I M) none (others (U.par hd) l)) (.stream (th1 o rs I M) l none))).take pl.length) := fun l hl => by
    refine ⟨_, rfl, ?_⟩
    rw [hm l hl]; unfold ans1 sealed; rw [me l hl]; rfl
  have s1 : sumFor (others (U.par hd)) m i = sumKey o (P i) (th1 o rs I M) none (others (U.par hd) i) := by
    unfold sumFor sumKey
    refine congrArg sumOf (List.map_congr_left fun l hl => ?_)
    obtain ⟨l1, l2⟩ := mo.1 hl
    obtain ⟨pl, -, e⟩ := out l l1
    rw [e, List.append_assoc, cut_tag (f := fun j => derive o ((P l).pk j) (.vtag l j (th1 o rs I M) none)) (fun j _ => dl _ _ _) _
      (mo.2 ⟨hi, fun z => l2 z.symm⟩), me i hi, h.team.pk i hi l l1 l2]
  refine ⟨s1, ?_, ?_⟩
  · rw [s1]; exact octs_sumOf fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact octs_take _ _
  · obtain ⟨pl, e0, e⟩ := out i hi
    have dr := drop_tags (G := others (U.par hd) i) (f := fun j => derive o ((P i).pk j) (.vtag i j (th1 o rs I M) none)) (fun j _ => dl _ _ _)
      (hh := []) (fun _ z => absurd z List.not_mem_nil)
      (xorB pl ((o.ro (.key (sumKey o (P i) (th1 o rs I M) none (others (U.par hd) i)) (.stream (th1 o rs I M) i none))).take pl.length))
    rw [← e] at dr
    have xc := xor_cancel (a := pl) (s := (o.ro (.key (sumKey o (P i) (th1 o rs I M) none (others (U.par hd) i))
      (.stream (th1 o rs I M) i none))).take pl.length) (Nat.le_of_eq (length_take _ _).symm)
    show (xorB ((m i).drop (48 * (others (U.par hd) i).length + 64 * ([] : List Bytes).length))
      ((o.ro (.key (sumFor (others (U.par hd)) m i) (.stream (th1 o rs I M) i none))).take
        ((m i).drop (48 * (others (U.par hd) i).length + 64 * ([] : List Bytes).length)).length)).drop 48 = _
    rw [dr, xc.2, s1, xc.1, e0]
    unfold plain Text.enc
    rw [List.append_assoc, List.drop_left' (List.length_replicate ..)]
theorem form_lowOf (E : Env) (z key : Sec) (w : What) (hw : w.lin) (hl : w.low) : form E z key w = form E (lowOf z) key w := by
  refine PB.form_low E (o := z) (o' := lowOf z) key (fun n hn => ?_) rfl w hw hl
  show _ = if n < pv then z.p n else 0
  rw [if_pos hn]
theorem psi_form (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans1 o U (U.par hd) rs I M (P i))) : (∀ Q, (psiV o I M Q).Len (10, 0)) ∧
    FitVec (U.par hd).f (U.par hd).S (fun i => psiV o I M (P i)) (form o.E (lowOf a) (keySec x) (.psi I M)) ∧
    (form o.E (lowOf a) (keySec x) (.psi I M)).Len (10, 0) ∧
    psiOf o (U.par hd) rs I M m = (form o.E (lowOf a) (keySec x) (.psi I M)).p := by
  have len : ∀ Q, (psiV o I M Q).Len (10, 0) := fun Q => PB.form_len o.E _ _ (.psi I M) (fun _ _ _ z => by cases z)
  have fit : FitVec (U.par hd).f (U.par hd).S (fun i => psiV o I M (P i)) (form o.E (lowOf a) (keySec x) (.psi I M)) :=
    fitVec_congr (fitVec_form o.E h.low h.key.2.2.2 (.psi I M) rfl) fun j _ =>
      form_lowOf o.E (P j).out (P j).share.sec (.psi I M) rfl q.shape.2.2.2.2.1
  have vl : (form o.E (lowOf a) (keySec x) (.psi I M)).Len (10, 0) := PB.form_len o.E _ _ (.psi I M) (fun _ _ _ z => by cases z)
  refine ⟨len, fit, vl, ?_⟩
  unfold psiOf
  rw [fitVec_val h.grp (fitVec_congr fit fun j hj => by
    have := echo_text h (th := th2 o rs I M) (nm := .wListed) (y := fun _ => psiV o I M (P j)) hj (len (P j)) []
    rw [List.append_nil] at this
    rw [(ph_open h hm hj).2.2, this]) vl]
theorem psi_val (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans1 o U (U.par hd) rs I M (P i))) :
    psiOf o (U.par hd) rs I M m = tab 10 fun e => (d.ex (8192 * phNo I + e) : FP) := by
  rw [(psi_form h q hm).2.2.2]
  have p : phNo I < 24 := Nat.lt_of_lt_of_le (phNo_lt h q) (Nat.min_le_left ..)
  refine PB.Alg.tab_congr fun e he => ?_
  have lt : xb + 8192 * phNo I + e < pv := by unfold xb pv; omega
  have ix : (U.par hd).inX (xb + 8192 * phNo I + e) = true := by
    unfold Par.inX nPh; refine decide_eq_true ⟨by omega, by omega, by omega⟩
  show (if xb + 8192 * phNo I + e < pv then a.p _ else 0) = _
  rw [if_pos lt, h.draw.2 _ lt]
  show (if xb + 8192 * phNo I + e < 2048 then _ else if xb ≤ xb + 8192 * phNo I + e then
    (if (U.par hd).inX (xb + 8192 * phNo I + e) = true then (d.ex (xb + 8192 * phNo I + e - xb) : FP) else 0) else _) = _
  rw [if_neg (by unfold xb; omega), if_pos (by omega), if_pos ix, show xb + 8192 * phNo I + e - xb = 8192 * phNo I + e by omega]
theorem ph_first (h : Ready o U hd k x d a rs wh un used t P) (q : Asked un t I M) {m : Place → Bytes}
    (hm : ∀ i ∈ (U.par hd).S, m i = outOf (ans1 o U (U.par hd) rs I M (P i))) :
    let R := U.par hd; let r := fun i => call o U (st1 o R k rs I M (P i)) .phase (reply1 o R rs t I M m i) []
    match evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k M)) (psiOf o R rs I M m) I) with
    | none => ∀ i ∈ R.S, r i = (.quiet, stAt o R k rs I M (P i) { ph0 o k rs I M with over := true }, none)
    | some L => ∃ th, ∀ i ∈ R.S, r i = (ans2 o U R rs I L th (P i), stAt o R k rs I M (P i) (ph2 o R k rs I M L th (P i)), none) := by
  intro R r
  obtain ⟨len, fit, vl, ψ⟩ := psi_form h q hm
  have op := fun i hi => ph_open (I := I) (M := M) h hm (i := i) hi
  let C : Common := ⟨.nil, fun i => if i ∈ R.S then psiV o I M (P i) else .nil, .none, []⟩
  have T : Team U R.S R.f fun i => st1 o R k rs I M (P i) := ⟨h.team.me, h.team.pk⟩
  have key : ∀ i ∈ R.S, r i = match evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k M)) (psiOf o R rs I M m) I) with
      | none => (.quiet, stAt o R k rs I M (P i) { ph0 o k rs I M with over := true }, none)
      | some L => (ans2 o U R rs I L (pubH o (.view (th2 o rs I M) (bare C))) (P i),
          stAt o R k rs I M (P i) (ph2 o R k rs I M L (pubH o (.view (th2 o rs I M) (bare C))) (P i)), none) := fun i hi => by
    obtain ⟨e1, e2, e3, -, e5, -, ⟨c, c', e7⟩, e8, e9, -, -, -, e13, e14, -⟩ := h.partySlot i hi
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 e5
    obtain ⟨y, y1, y2, y3, y4⟩ := echo_read h (len := 10) (key := 48) (b := opened1 o R rs I M m) (sum := sumFor (others R) m)
      (e := fun i => psiV o I M (P i)) (th := th2 o rs I M) (nm := .wListed) (by decide) (fun i _ => len (P i))
      (fun j hj => ⟨[], by rw [List.append_nil]; exact (op j hj).2.2⟩) hi (op i hi).2.1 (Q := st1 o R k rs I M (P i)) ⟨e1, e2⟩
    have ph : (st1 o R k rs I M (P i)).phases[(reply1 o R rs t I M m i).headD 255]? = some (ph0 o k rs I M) := by
      rw [show (reply1 o R rs t I M m i).headD 255 = t from y1]; exact at_snoc e13 _
    have cp := call_phase (o := o) (U := U) (k := k) (Q := st1 o R k rs I M (P i)) e3 e7 (by show (P i).hd.kh = _; rw [e1]; exact h.ok.2.2) hn ph rfl
      (by show 1 < 3; decide) y2 []
    have sm : ¬ sumFor (others R) m i ≠ (st1 o R k rs I M (P i)).psk.getD t [] := by
      refine fun z => z ?_
      show _ = ((P i).psk ++ [_]).getD t []
      rw [List.getD_eq_getElem?_getD, at_snoc e14, (op i hi).1, e2]; rfl
    have ei := echoIn_ok o U T h.grp hi (th := th2 o rs I M) (nm := .wListed) fit (fun i _ => len (P i)) (x := y)
      (by rw [y3]) (by rw [y3]) (fun j => by rw [y3]) y4
    have G : ((st1 o R k rs I M (P i)).at U).G = R.S := (h.team.me i hi).2.1
    have vv : valV R.S y.x.com.ents (10, 0) = form o.E (lowOf a) (keySec x) (.psi I M) :=
      fitVec_val h.grp (fitVec_congr fit fun j hj => by rw [y3]; exact if_pos hj) vl
    have ce := fun ψ => cs_ext R e8 [c, c'] o.E (o.E.xa k.ρ) wh (evalH o.H (muProg k M)) ψ I
    refine cp.trans ?_
    rw [show (reply1 o R rs t I M m i).headD 255 = t from y1]
    unfold Spec.online
    refine (if_pos (show (ph0 o k rs I M).r = 1 from rfl)).trans ((if_neg sm).trans ((ei _).trans ?_))
    have hR : U.par (st1 o R k rs I M (P i)).hd = R := congrArg U.par e1
    have hw : (st1 o R k rs I M (P i)).wh = wh := e9
    have hs : ∀ φ, (st1 o R k rs I M (P i)).phases.set t φ = (P i).phases ++ [φ] := fun φ => set_snoc e13 _ φ
    show (match evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par (st1 o R k rs I M (P i)).hd) (rs.cs ++ [c, c']) (st1 o R k rs I M (P i)).wh
      (evalH o.H (muProg k M)) (valV ((st1 o R k rs I M (P i)).at U).G y.x.com.ents (10, 0)).p I) with | none => _ | some L => _) = _
    rw [hR, hw, G, vv, (ce _).2.1, ψ]
    simp only [hs]
    cases evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k M)) (form o.E (lowOf a) (keySec x) (.psi I M)).p I) with
    | none => rw [← hw]; rfl
    | some L =>
      rw [← hw]
      have := (ce []).1
      show (RAns.msg { ent := form o.E (P i).out (P i).share.sec (.v (P i).st I (withKits I (R.kits (rs.cs ++ [c, c']) I) L)) }
        (tagsFor o U (P i) (pubH o (.view (th2 o rs I M) (bare y.x.com))) (.gv L) fun _ =>
          form o.E (P i).out (P i).share.sec (.v (P i).st I (withKits I (R.kits (rs.cs ++ [c, c']) I) L))) [],
        stAt o R k rs I M (P i) { ph0 o k rs I M with
          th := pubH o (.view (th2 o rs I M) (bare y.x.com)), r := 2
          sent := form o.E (P i).out (P i).share.sec (.v (P i).st I (withKits I (R.kits (rs.cs ++ [c, c']) I) L)), picks := L }, none) = _
      rw [this, y3]; rfl
  revert key
  cases evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k M)) (psiOf o R rs I M m) I) with
  | none => exact id
  | some L => exact fun key => ⟨_, key⟩
/-- A phase that is over takes nothing. -/
theorem ph_over (h : Ready o U hd k x d a rs wh un used t P) {i : Place} (hi : i ∈ (U.par hd).S) {φ : RPhase} (hφ : φ.over = true)
    {e : Entry} (he : e = .phase ∨ e = .free) (b : Bytes) :
    call o U (stAt o (U.par hd) k rs I M (P i) φ) e (t :: b) [] = still (stAt o (U.par hd) k rs I M (P i) φ) := by
  obtain ⟨e1, -, e3, -, e5, -, ⟨c, c', e7⟩, -, -, -, -, -, e13, -⟩ := h.partySlot i hi
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 e5
  have p : (stAt o (U.par hd) k rs I M (P i) φ).phases[(t :: b).headD 255]? = some φ := at_snoc e13 φ
  have h0 : (stAt o (U.par hd) k rs I M (P i) φ).dead = false := e3
  have h2 : (stAt o (U.par hd) k rs I M (P i) φ).cs = some _ := e7
  have h3 : (stAt o (U.par hd) k rs I M (P i) φ).hd.kh = some k := by show (P i).hd.kh = _; rw [e1]; exact h.ok.2.2
  have h4 : (stAt o (U.par hd) k rs I M (P i) φ).name = some n := hn
  generalize stAt o (U.par hd) k rs I M (P i) φ = Q at *
  unfold call
  rcases he with rfl | rfl
  · simp only [h0, h2, h3, h4, p, hφ, true_or, if_true, Bool.false_eq_true, if_false]
  · simp only [h0, p, Bool.false_eq_true, if_false]
    cases keyRead ((t :: b).drop 2) with
    | none => rfl
    | some z => simp only [hφ, if_true]
end
end Threshold.Moulin.Hon
