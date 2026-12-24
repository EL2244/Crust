import Potluck.Tight.Defs
/-! Without a clash, the first challenges can be drawn in advance. -/
namespace Faest.Tight.Early
open Prog hiding pure bind
open Quantum Quantum.Sim
open Ctx
variable {C : Ctx} {m d : Nat} {α β X : Type}

/-- The average over lists of length `n`. -/
noncomputable def avgs [Enum X] : Nat → (List X → Rat) → Rat
  | 0, f => f []
  | n + 1, f => avg fun x => avgs n fun l => f (x :: l)

theorem draws_avgs [Enum X] {H : Fn m} {P : Prog (RO m) α} {g : X → α} (h : ∀ f, P.ev H f = avg fun x => f (g x)) (n f) :
    draws H P n f = avgs n fun l => f (l.map g) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [draws, avgs, h, ih, List.map_cons]

theorem Es_avgs [Enum X] (L) (H0 : Fn m) (n) (f : Fn m → List X → Rat) :
    Es L (fun H => avgs n (f H)) H0 = avgs n fun l => Es L (f · l) H0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avgs, Es_avg, ih]

theorem avg_avgs [Enum X] [Enum β] (n) (f : β → List X → Rat) :
    (avg fun b => avgs n (f b)) = avgs n fun l => avg (f · l) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [avgs]; rw [avg_comm]; simp only [ih]

/-- Reading the oracle at distinct points is the same as overwriting it there. -/
theorem read_write [Enum X] {z : X → Query} {L} (hz : ∀ x, z x ∈ L) (H0 : Fn m) (n) (F : List (X × BitVec m) → Fn m → Rat)
    (hF : ∀ ws H, ¬ (ws.map (z ·.1)).Nodup → F ws H = 0) :
    Es L (fun H => avgs n fun xs => F (xs.map fun x => (x, H (z x))) H) H0 =
      Es L (fun H => avgs n fun ws => F ws (ovr ((ws.map fun w => (z w.1, w.2)).lookup ·) H)) H0 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [avgs, Es_avg, List.map_cons]
    rw [avg_prod]
    refine avg_congr fun x => ?_
    rw [ih (fun ws H => F ((x, H (z x)) :: ws) H) fun ws H h => hF _ _ fun k => h (List.nodup_cons.1 k).2]
    simp only [Es_avgs, avg_avgs]
    refine congrArg _ (funext fun ws => ?_)
    by_cases h : z x ∈ ws.map (z ·.1)
    · have : ∀ y H, F ((x, y) :: ws) H = 0 := fun y H => hF _ _ fun k => (List.nodup_cons.1 k).1 h
      simp only [this, Es_const, avg_zero]
    · have hn : (ws.map fun w => (z w.1, w.2)).lookup (z x) = none := lookup_eq_none_iff'.2 fun a ha => by
        obtain ⟨w, hw, e⟩ := List.mem_map.1 ha
        exact h (List.mem_map.2 ⟨w, hw, congrArg Prod.fst e⟩)
      generalize ws.map (fun w => (z w.1, w.2)) = tb at hn
      have e : ∀ H : Fn m, ovr (tb.lookup ·) H (z x) = H (z x) := fun H => by simp only [ovr, hn, Option.getD_none]
      simp only [e]
      rw [Es_read (hz x) fun y H => F ((x, y) :: ws) (ovr (tb.lookup ·) H)]
      refine avg_congr fun y => Es_congr fun H => congrArg _ (funext fun q => ?_)
      by_cases e : q = z x
      · subst e; simp [ovr, hn]
      · simp only [ovr, lookup_cons_ne e, upd_ne _ _ e]

/-- `H` with the hash `t` taken from `G`. -/
def mix (t : Tag) (G H : Fn m) : Fn m := fun q => if q.tag = t then G q else H q

theorem mix_mk (t t' i) (G H : Fn m) : mix t G H ⟨t', i⟩ = if t' = t then G ⟨t', i⟩ else H ⟨t', i⟩ := rfl

theorem same_mix {L : List Query} {t} {H G : Fn m} (h : Same (L.filter (·.tag = t)) H G) : G = mix t G H := by
  funext q; unfold mix; split
  · rfl
  · exact h q (by simp [*])

def z1Of (H : Fn C.P.M) (pk : PK C.P) (p : C.Pub) : Query := ⟨.H21, C.z1 (lblV H pk) (C.comV H p.coms) p.c p.cmult p.ivpre⟩

theorem z1Of_mem {L} (h : Covers L C.z1Len) (H pk p) : z1Of (C := C) H pk p ∈ L := h _ (Nat.le_of_eq (z1_length ..))
theorem z1Of_c {H H' pk} {p p' : C.Pub} (h : z1Of H pk p = z1Of H' pk p') : p.c = p'.c := z1_c_eq (Query.mk.inj h).2

def preV (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (x : C.Key × BitVec 128) : C.Presig :=
  let iv := ivV H x.2 (lblV H pk)
  let D := keyedD H k pk (lblV H pk) x.2 iv ((C.leaves (C.uhV H iv) iv (C.fullKeys iv x.1)).map (·.map (·.2))) []
    (C.g1PreOf x.1 iv (C.uhV H iv))
  ⟨D.pub, D.a, C.fullKeys iv x.1⟩

theorem ev_fresh (H : Fn C.P.M) (k pk f) : (C.freshPresig k pk).ev H f = avg fun x => f (preV H k pk x) := by
  rw [avg_prod]
  simp only [freshPresig, preSign, bind_eq, pure_eq, ev_bind, ev_pure, ev_bits, sev_hash, sev_uhash, sev_hashComs, ev_pairs, ev_label]
  rfl

section
variable (G H : Fn C.P.M)
theorem lbl_mix : lblV (mix .H21 G H) = lblV H := rfl
theorem iv_mix : ivV (mix .H21 G H) = ivV H := rfl
theorem uh_mix : C.uhV (mix .H21 G H) = C.uhV H := rfl
theorem com_mix : C.comV (mix .H21 G H) = C.comV H := rfl
theorem pairs_mix : pairsV (mix .H21 G H) = pairsV H := rfl
theorem ch1_mix : ch1V (mix .H21 G H) = ch1V G := rfl
theorem ch2_mix : ch2V (mix .H21 G H) = ch2V H := rfl

theorem z_mix (k pk x) : z1Of H pk (preV (mix .H21 G H) k pk x).pub = z1Of H pk (preV H k pk x).pub := by
  simp only [z1Of, preV, keyedD, finD, lbl_mix, iv_mix, uh_mix, pairs_mix]

theorem pre_mix (k pk x) : preV (mix .H21 G H) k pk x = preV (mix .H21 (fun _ => G (z1Of H pk (preV H k pk x).pub)) H) k pk x := by
  simp only [z1Of, preV, keyedD, finD, lbl_mix, iv_mix, uh_mix, pairs_mix, com_mix, ch1_mix, ch2_mix]
  simp only [ch1V]
end

/-- `early`, from the table `tb`, under a fixed oracle. -/
noncomputable def run (H : Fn C.P.M) (y : C.Ans) (p : Prog C.O α) (tb : Cache C.P.M) (f : α → Cache C.P.M → Rat) : Rat :=
  (p.simulate (S' := C.O) (fun (q : Query) tb =>
    if q.tag = .H21 then .pure (y, (q, y) :: tb) else (ask (S := C.O) q).bind fun a => .pure (a, tb)) tb).ev H fun r => f r.1 r.2

section
variable (H : Fn C.P.M) (y : C.Ans) (tb : Cache C.P.M)
theorem run_pure (a : α) (f) : run H y (.pure a) tb f = f a tb := rfl
theorem run_bind' (p : Prog C.O α) (g : α → Prog C.O β) (f) : run H y (p.bind g) tb f = run H y p tb fun a tb => run H y (g a) tb f := by
  unfold run; rw [Prog.simulate_bind, ev_bind]
theorem run_bits (n f) : run H y (bits n) tb f = avg (f · tb) := ev_bits H n (f · tb)
theorem run_hash (t i n f) : run H y (C.hash t i n) tb f =
    if t = .H21 then f (y.setWidth n) ((⟨t, i⟩, y) :: tb) else f ((H ⟨t, i⟩).setWidth n) tb := by cases t <;> rfl
theorem run_map {g : α → Prog C.O β} (v : α → β) (h : ∀ a f, run H y (g a) tb f = f (v a) tb) (l f) :
    run H y (mapList g l) tb f = f (l.map v) tb := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [mapList, run_bind', h, ih, run_pure, List.map_cons]
theorem run_label (pk f) : run H y (C.label pk) tb f = f (lblV H pk) tb := rfl
theorem run_uhash (iv f) : run H y (C.uhash iv) tb f = f (C.uhV H iv) tb := by
  unfold uhash uhV; split <;> rfl
theorem run_coms (cl f) : run H y (C.hashComs cl) tb f = f (C.comV H cl) tb := by
  rw [hashComs, run_bind', run_map H y tb (fun l => (H ⟨.H1, bitsL l⟩).setWidth _) fun _ _ => rfl]; rfl
theorem run_pairs (iv off) (lab : List C.Key) (f) :
    run H y (mapList (fun le : C.Key × Nat => (C.h5 iv le.2 le.1).bind fun h0 => (C.h5 iv le.2 (le.1 ^^^ off)).bind fun h1 =>
      .pure (h0, h1)) lab.zipIdx) tb f = f (pairsV H iv off lab) tb :=
  run_map H y tb _ (fun _ _ => rfl) _ _
end

theorem ev_earlyPresig (H : Fn C.P.M) (k pk f) : (earlyPresig C k pk).ev H f = avg fun w : _ × C.Ans =>
    f (preV (mix .H21 (fun _ => w.2) H) k pk w.1, [(z1Of H pk (preV H k pk w.1).pub, w.2)]) := by
  rw [avg_prod, avg_comm, earlyPresig, ev_bind, ev_bits]
  refine avg_congr fun y => ?_
  show run H y _ [] (fun a tb => f (a, tb)) = _
  rw [avg_prod]
  simp only [freshPresig, preSign, bind_eq, pure_eq, run_bind', run_pure, run_bits, run_hash, run_uhash, run_coms, run_pairs,
    run_label, reduceCtorEq, ite_true, ite_false]
  simp only [z1Of, preV, keyedD, finD, lbl_mix, iv_mix, uh_mix, pairs_mix, com_mix, ch1_mix, ch2_mix]
  rfl

theorem draw_early {L} (hL : Covers L C.z1Len) (k pk n) (F : List C.Presig → Fn C.P.M → Rat)
    (hF : ∀ ps H, clash C (ps.map (·.pub)) = true → F ps H = 0) (H0) :
    Es L (fun H => draws H (C.freshPresig k pk) n (F · H)) H0 =
      Es L (fun H => draws H (earlyPresig C k pk) n fun xs => F (xs.map (·.1)) (ovr ((xs.flatMap (·.2)).lookup ·) H)) H0 := by
  rw [Es_filter L (·.tag = .H21), Es_filter L (·.tag = .H21)]
  refine Es_congr fun H => ?_
  refine Eq.trans (Es_congr_on fun G hG => ?_) ((read_write (z := fun x => z1Of H pk (preV H k pk x).pub)
    (fun x => List.mem_filter.2 ⟨z1Of_mem hL .., rfl⟩) H n
    (fun ws => F (ws.map fun w => preV (mix .H21 (fun _ => w.2) H) k pk w.1)) fun ws G h => hF _ _ ?_).trans (Es_congr_on fun G hG => ?_))
  · rw [draws_avgs (ev_fresh G k pk)]
    simp only [List.map_map, Function.comp_def, ← pre_mix, ← same_mix hG]
  · simp only [clash, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine .inl fun hn => h ?_
    simp only [List.Nodup, List.pairwise_map] at hn ⊢
    exact hn.imp fun a e => a (z1Of_c (H := H) (H' := H) (pk := pk) (by rw [z_mix, z_mix, e]))
  · rw [draws_avgs (ev_earlyPresig G k pk)]
    have e1 : ∀ G', mix .H21 G' G = mix .H21 G' H := fun G' => by
      rw [same_mix hG]; funext q; unfold mix; split <;> rfl
    have e2 : ∀ x, z1Of G pk (preV G k pk x).pub = z1Of H pk (preV H k pk x).pub := fun x => by
      rw [same_mix hG, ← z_mix G H]; simp only [z1Of, lbl_mix, com_mix]
    simp only [List.map_map, Function.comp_def, e1, e2, List.flatMap_map, ← List.map_eq_flatMap]

end Faest.Tight.Early
