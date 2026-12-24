import Model.PC.Defs
import Model.PB.TrKeep
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB E2E.PB.Tr
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.outK Par.step

noncomputable def secF (R : Par) (ω : Om) (t : RunSt) (x : Fix) : Sec := (secOf (R.hon R.S) (R.outAt ω t x.cs)).add x.mv
def KBv (h : VH) (g : G2) (n : Nat) (R : Par) (ω : Om) (t : RunSt) (x : Fix) : Prop :=
  (∀ i cs, h.Passed n i cs → R.kind = .keygen → g.s.v.out n i = famKB R ω t x i) ∧ FitS R.f (R.hon R.S) (famKB R ω t x) (secF R ω t x) ∧
    (R.kind = .keygen → ∃ a0 w0 d, keyDraw.Supp d ∧ secF R ω t x = newK a0 w0 d)
def RSv (h : VH) (g : G2) (n : Nat) (R : Par) (ω : Om) (t : RunSt) : Prop := ∀ i cs, h.Passed n i cs →
  g.s.v.out n i = famR R ω t i ∧ ∀ ka, FitS R.f (R.hon R.S) (Par.keyAt t) ka →
    FitS R.f' (R.hon R.N) (fun j => (stored .reshare (famR R ω t j) (cs.getD 2 .nil).sum).sec) (R.kappa t)
structure Val (h : VH) (g : G2) : Prop where
  kb : ∀ (n : Nat) R ω t x, g.s.runs[n]? = some (R, ω, t, some x) → KBv h g n R ω t x
  rs : ∀ (n : Nat) R ω t fx, g.s.runs[n]? = some (R, ω, t, fx) → R.kind = .reshare → RSv h g n R ω t

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h h' : VH} {g g1 g' : G2}

theorem secOf_congr {H : List Id} {o o' : Id → Sec} (e : ∀ i ∈ H, o' i = o i) : secOf H o' = secOf H o := by
  unfold secOf
  congr 1 <;> funext n <;> unfold interp <;> apply MM.lsum_congr <;> intro i hi <;> simp only [e i hi]

theorem add_sub_sec (a b : Sec) : a.add (b.sub a) = b :=
  Sec.ext' (fun m => by show a.p m + (b.p m - a.p m) = _; grind) fun m => by show a.q m + (b.q m - a.q m) = _; grind

theorem val_set (hV : Val h g1) {n : Nat} {R ω t fx t' fx'} (r : g1.s.runs[n]? = some (R, ω, t, fx))
    (hr : g'.s.runs = g1.s.runs.set n (R, ω, t', fx')) (oth : ∀ m, m ≠ n → g'.s.v.out m = g1.s.v.out m)
    (ps : ∀ m i cs, m ≠ n → h'.Passed m i cs → h.Passed m i cs)
    (kb : ∀ x, fx' = some x → KBv h' g' n R ω t' x) (rs : R.kind = .reshare → RSv h' g' n R ω t') : Val h' g' := by
  have hn := (List.getElem?_eq_some_iff.1 r).1
  refine ⟨fun m R1 ω1 t1 x r1 => ?_, fun m R1 ω1 t1 fx1 r1 c => ?_⟩
  · by_cases e : m = n
    · subst e; rw [hr, List.getElem?_set_self hn] at r1; cases r1; exact kb x rfl
    · rw [hr, List.getElem?_set_ne (Ne.symm e)] at r1
      obtain ⟨a, b⟩ := hV.kb m R1 ω1 t1 x r1
      exact ⟨fun i cs p => by rw [oth m e]; exact a i cs (ps m i cs e p), b⟩
  · by_cases e : m = n
    · subst e; rw [hr, List.getElem?_set_self hn] at r1; cases r1; exact rs c
    · rw [hr, List.getElem?_set_ne (Ne.symm e)] at r1
      intro i cs p
      rw [oth m e]
      exact hV.rs m R1 ω1 t1 fx1 r1 c i cs (ps m i cs e p)

theorem val_kb (hB : Base E cap k j h g) (hV : Val h g1) {q} {n : Nat} {x R ω t fx} (A : Acts g g1 q n x)
    (r : g1.s.runs[n]? = some (R, ω, t, fx)) (nr : R.kind ≠ .reshare) (s0 : SSt) {y}
    (sy : (R.stepKB ω t (R.fresh ω (R.step ω t x).2) fx x).Supp y) (e1 : s0.runs = g1.s.runs) (e2 : s0.v = g1.s.v) :
    Val ((q, (keep s0 n (Par.actor x) R ω y).1) :: h) { g1 with s := (keep s0 n (Par.actor x) R ω y).2 } := by
  have rg := A.runs ▸ r
  have ok := hB.eng n R ω t fx rg
  have fixp := (hB.fix n R ω t fx rg).2.1 nr
  have hS : ∀ {i cs}, h.Passed n i cs → i ∈ R.hon R.S := fun p => by have := passed_hon hB rg p; rwa [if_neg nr] at this
  have keepKB : ∀ z, fx = some z → KBv h g1 n R ω (R.step ω t x).2 z := by
    rintro z rfl
    obtain ⟨i0, cs0, p0⟩ := fixp.1 rfl
    have st0 : ∀ i ∈ R.hon R.S, R.outAt ω (R.step ω t x).2 z.cs i = R.outAt ω t z.cs i := fun i hi =>
      outAt_step ok (passed_all hB rg p0 i (hon_S_places hi)) (passed_full hB rg p0 i (hon_S_places hi)) _
    have stab : ∀ i ∈ R.hon R.S, famKB R ω (R.step ω t x).2 z i = famKB R ω t z i := fun i hi => by
      unfold famKB; rw [st0 i hi]
    have se : secF R ω (R.step ω t x).2 z = secF R ω t z := by unfold secF; rw [secOf_congr st0]
    obtain ⟨b1, b2, b3⟩ := hV.kb n R ω t z r
    exact ⟨fun i cs p c => by rw [stab i (hS p), b1 i cs p c], by rw [se]; exact FitS.congr b2 stab, by rw [se]; exact b3⟩
  obtain ⟨y1, sy⟩ := stepKB_supp sy
  rcases sy with ⟨c, y2, y3⟩ | ⟨o, cs, f, z, c, y2, y3, y4, sy⟩
  · rw [keep_np _ _ _ _ _ (y2 ▸ c)]
    refine val_set hV (t' := y.2.1) (fx' := y.2.2) r (by rw [← e1]) (fun m e => by rw [← e2])
      (fun m i cs _ p => passed_np (y2 ▸ c) p) (fun z e => ?_) fun c => absurd c nr
    obtain ⟨b1, b2⟩ := keepKB z (y3 ▸ e)
    rw [y1]
    exact ⟨fun i cs p c' => by rw [← b1 i cs (passed_np (y2 ▸ c) p) c', ← e2], b2⟩
  · obtain ⟨i, y0, J, rfl, -⟩ := step_pass c
    obtain ⟨rfl, -⟩ := A.rep i y0 rfl
    rw [Tr.keep_pass _ _ _ _ _ y4]
    refine val_set hV (t' := y.2.1) (fx' := y.2.2) r (by rw [← e1])
      (fun m e => by rw [← e2]; exact upd2_run _ _ _ _ e)
      (fun m i' cs' e p => (passed_cons.1 p).resolve_left fun ⟨_, _, _, e', _⟩ => by cases e'; exact e rfl)
      (fun z' e => ?_) fun c => absurd c nr
    rw [y2] at e; cases e
    rw [y1]
    have out : (∀ i' cs', h.Passed n i' cs' → R.kind = .keygen → g1.s.v.out n i' = famKB R ω (R.step ω t (.reply i y0)).2 z i') →
        ∀ i' cs', VH.Passed ((VQ.reply n i y0, VA.out (.pass Vec.nil.sec cs
          (if i = R.i0 then ⟨f.p.zipIdx.map fun y => y.1 + z.lead y.2, f.q⟩ else f))) :: h) n i' cs' → R.kind = .keygen →
        upd2 s0.v.out n i ((famKB R ω (R.step ω t (.reply i y0)).2 z i).add
          (R.priv (R.viewAt (z.lt, ω.2) (R.step ω t (.reply i y0)).2 i) i)) n i' = famKB R ω (R.step ω t (.reply i y0)).2 z i' := by
      intro b i' cs' p kg
      by_cases e : i' = i
      · rw [e, upd2_self, add_priv kg]
      · rw [upd2_ne _ _ fun c => e c.2, e2]
        exact b i' cs' ((passed_cons.1 p).resolve_left fun ⟨_, _, _, e', _⟩ => by cases e'; exact e rfl) kg
    rcases sy with e | ⟨e, ft, d, sd, mv, -⟩
    · obtain ⟨b1, b2⟩ := keepKB z e
      exact ⟨out b1, b2⟩
    · refine ⟨out fun i' cs' p => ?_, FitS.add ft (fitS_at (ok_of_run hB rg).S_cor (R.hon R.S) z.mv), fun kg => ?_⟩
      · have := fixp.2 ⟨i', cs', p⟩; rw [e] at this; cases this
      · unfold Par.fresh at sd
        rw [if_pos kg] at sd
        obtain ⟨d0, s0', rfl⟩ := supp_map sd
        exact ⟨_, _, d0, s0', (congrArg (Sec.add _) mv).trans (add_sub_sec _ _)⟩

theorem zkey_fit' {R : Par} (hR : R.Ok) {t : RunSt} {ka : Sec} (fk : FitS R.f (R.hon R.S) (Par.keyAt t) ka) :
    R.kappa t = ka.vec.sec ∧ FitS R.f (R.hon R.S) (fun j => (zkey R t j).sec) .zero := by
  have kp : ∀ m, (R.kappa t).p m = if m < 2944 then ka.p m else 0 := fun m => by
    rw [Par.kappa, (vec_sec _ m).1, (fk.1 m).eq_interp (hon_distP hR) (hon_len hR)]; rfl
  have kq : ∀ m, (R.kappa t).q m = if m < 1280 then ka.q m else 0 := fun m => by
    rw [Par.kappa, (vec_sec _ m).2, (fk.2 m).eq_interp (hon_distQ hR) (hon_len hR)]; rfl
  have fl := fitS_at hR.S_cor (R.hon R.S) (R.kappa t)
  refine ⟨Sec.ext' (fun m => by rw [kp, (vec_sec _ m).1]) fun m => by rw [kq, (vec_sec _ m).2], fun m => ?_, fun m => ?_⟩
  · by_cases c : m < 2944
    · have := (fk.1 m).sub (fl.1 m)
      rw [kp, if_pos c, show ka.p m - ka.p m = Sec.zero.p m by show _ = 0; grind] at this
      exact this.congr fun i _ => by dsimp only; rw [zkey, (vec_sec _ m).1, if_pos c]; rfl
    · exact (Fit.const _ _ _ 0).congr fun i _ => by dsimp only; rw [zkey, (vec_sec _ m).1, if_neg c]
  · by_cases c : m < 1280
    · have := (fk.2 m).sub (fl.2 m)
      rw [kq, if_pos c, show ka.q m - ka.q m = Sec.zero.q m by show _ = 0; grind] at this
      exact this.congr fun i _ => by dsimp only; rw [zkey, (vec_sec _ m).2, if_pos c]; rfl
    · exact (Fit.const _ _ _ 0).congr fun i _ => by dsimp only; rw [zkey, (vec_sec _ m).2, if_neg c]

theorem val_r (hB : Base E cap k j h g) (hV : Val h g1) {q} {n : Nat} {x R ω t fx} (A : Acts g g1 q n x)
    (r : g1.s.runs[n]? = some (R, ω, t, fx)) (c : R.kind = .reshare) {y} (sy : (R.stepR ω t x).Supp y) :
    Val ((q, (keep g1.s n (Par.actor x) R ω (y.1, y.2, fx)).1) :: h)
      { g1 with s := (keep g1.s n (Par.actor x) R ω (y.1, y.2, fx)).2 } := by
  have rg := A.runs ▸ r
  have ok := hB.eng n R ω t fx rg
  have hR := ok_of_run hB rg
  obtain rfl := (hB.fix n R ω t fx rg).1 c
  have hN : ∀ {i cs}, h.Passed n i cs → i ∈ R.hon R.N := fun p => by have := passed_hon hB rg p; rwa [if_pos c] at this
  have stab : (∀ i ∈ R.hon R.places, (t.join i).isSome ∧ t.tr i ≠ []) → R.kappa (nextR R ω t x) = R.kappa t ∧
      (∀ i ∈ R.hon R.N, famR R ω (nextR R ω t x) i = famR R ω t i) ∧
      ∀ i ∈ R.hon R.S, Par.keyAt t i = Par.keyAt (nextR R ω t x) i := fun all => by
    have e := kappa_nextR (ω := ω) (x := x) fun i hi => (all i (hon_S_places hi)).1
    refine ⟨e, fun i hi => by unfold famR; rw [e, outAt_nextR c ok (all i (hon_N_places hi))], fun i hi => ?_⟩
    obtain ⟨J, eJ⟩ := Option.isSome_iff_exists.1 (all i (hon_S_places hi)).1
    unfold Par.keyAt; rw [nextR_join_some eJ, eJ]
  have old : RSv h g1 n R ω (nextR R ω t x) := fun i cs p => by
    obtain ⟨b1, b2⟩ := hV.rs n R ω t none r c i cs p
    obtain ⟨s1, s2, s3⟩ := stab (passed_all hB rg p)
    exact ⟨by rw [s2 i (hN p), b1], fun ka fk => by
      rw [s1]; exact FitS.congr (b2 ka (FitS.congr fk s3)) fun i' hi' => by rw [s2 i' hi']⟩
  obtain ⟨y2, sy⟩ := stepR_supp sy
  rcases sy with ⟨np, y1⟩ | ⟨o, cs, f, e, y1, gd⟩
  · rw [keep_np _ _ _ _ _ (y := (y.1, y.2, none)) (y1 ▸ np)]
    refine val_set hV (t' := y.2) (fx' := none) r rfl (fun _ _ => rfl)
      (fun m i cs _ p => passed_np (y1 ▸ np) p) (fun _ e => by cases e) fun _ => ?_
    rw [y2]
    exact fun i cs p => old i cs (passed_np (y1 ▸ np) p)
  · obtain ⟨i, y0, J, rfl, j1, j2, t1, -, -, c1, o1, -⟩ := step_pass e
    obtain ⟨rfl, rfl⟩ := A.rep i y0 rfl
    have all : ∀ i' ∈ R.hon R.places, (t.join i').isSome ∧ t.tr i' ≠ [] := fun i' hi' => by
      have := pass_all ((engOk_rekey (zkey R t)).2 ok) ⟨o, cs, f, e⟩ i' hi'
      rwa [rekey_isSome] at this
    obtain ⟨s1, s2, s3⟩ := stab all
    rw [Tr.keep_pass _ _ _ _ _ (y := (y.1, y.2, none)) y1]
    refine val_set hV (t' := y.2) (fx' := none) r rfl (fun m e => upd2_run _ _ _ _ e)
      (fun m i' cs' e p => (passed_cons.1 p).resolve_left fun ⟨_, _, _, e', _⟩ => by cases e'; exact e rfl)
      (fun _ e => by cases e) fun _ => ?_
    rw [y2]
    have raw : R.outAt ω (nextR R ω t (.reply i y0)) [] = R.outAt ω (rawR R ω t (.reply i y0)).2 cs := by
      unfold nextR; rw [outAt_rekey, outAt_reshare c [] cs]
    have me : o.add ((R.kappa t).at R.cNew i) = famR R ω (nextR R ω t (.reply i y0)) i := by
      unfold famR
      have t2 : (rawR R ω t (.reply i y0)).2.tr i = (Par.rekey t (zkey R t)).tr i ++ [y0] := by unfold rawR; rw [t1, upd_self]
      have := out_eq_outAt (R := R) (ω := ω) (t := (rawR R ω t (.reply i y0)).2) (i := i) (J := J) (by unfold rawR; rw [j2, j1]) (by rw [c]; decide)
      rw [s1, raw, o1, ← t2, this, outAt_reshare c _ cs]
    intro i' cs' p
    have out : upd2 g1.s.v.out n i (o.add ((R.kappa t).at R.cNew i)) n i' = famR R ω (nextR R ω t (.reply i y0)) i' := by
      by_cases e : i' = i
      · rw [e, upd2_self, me]
      · rw [upd2_ne _ _ fun c => e c.2]
        exact (old i' cs' ((passed_cons.1 p).resolve_left fun ⟨_, _, _, e', _⟩ => by cases e'; exact e rfl)).1
    refine ⟨out, ?_⟩
    rcases passed_cons.1 p with ⟨_, _, _, -, e'⟩ | p
    · cases e'
      intro ka fk
      obtain ⟨-, z2⟩ := zkey_fit' hR (t := t) (FitS.congr fk s3)
      rw [s1]
      have := FitS.add (gd z2) (fitS_at (hR.N_ok c).2.2.2.2 (R.hon R.N) (R.kappa t))
      rw [show Sec.zero.add (R.kappa t) = R.kappa t from Sec.ext' (fun m => by show 0 + _ = _; grind)
        fun m => by show 0 + _ = _; grind] at this
      exact FitS.congr this fun i' _ => by unfold famR; rw [s1, raw, stored_kappa]
    · exact (old i' cs' p).2

end E2E.PC
