import MoulinUnaided.Proof.Box.WaveShow
open Moulin
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
variable {G : Setup} {O : Table} {D : Duo G} {c : ℕ} {a : Request G} {P : Finset (Party G)} {key : StoredShare} {K : Known}
  {v : Noise} {i : Tn}

def veilAt (K : Known) (a : Request G) (i : Tn) (vl : F) : F := if a.out4 = none ∧ K.Clean i a then -(K.note i).sm else vl
theorem covered_eq (t : Covered) : K.covered v i a t = ⟨fun g => (covers t.cover (veilAt K a i (Local.veil (v.try i)))
    (Local.cover (v.try i)) g).unmasked, t.y1 + modq (K.τ i).y.1⟩ := rfl
theorem out4_eq (K : Known) (v : Noise) {L x} (h : a.out4 = some (L, x)) : (K.wave v a).out4 = some (L, fun i => (x i).map
    (· + (if (∃ ts, a.attempts = .four ts) ∧ K.Clean i a then 0 else Local.spare (v.try i)) - Local.veil (v.try i))) := by
  simp only [Known.wave, h, Option.map_some]
  refine congrArg (fun z => some (L, z)) (funext fun i =>
    congrArg (fun e => (x i).map (· + e - _)) (if_congr (and_congr_left' ?_) rfl rfl))
  cases a.attempts <;> simp
theorem tries_four (K : Known) (v : Noise) {ts} (e : a.attempts = .four ts) :
    (K.wave v a).attempts = .four fun i => (ts i).map (K.covered v i a) := by simp only [Known.wave, e]
theorem clean_noted {o : Tn → Option Note} (h : ∀ t ∈ o i, t.mw = (K.note i).mw) :
    (noted K o).Clean i a = K.Clean i a := by
  have e : ((noted K o).note i).mw = (K.note i).mw := by cases e : o i <;> simp [noted, e, h]
  have e1 : (noted K o).packed a.A i = K.packed a.A i := rfl
  have e2 : (noted K o).gvOn i a = K.gvOn i a := rfl
  rw [Known.Clean, Known.Clean, Known.TrueW, Known.TrueW, e, e1, e2]; rfl

def Shown (clean : Prop) (old new : Local) (sm : F) : Prop :=
  new.cover = old.cover ∧ (clean → sm = -old.veil) ∧ (¬ clean → sm = old.spare - old.veil ∧ new.veil = old.veil)
theorem show4_lift {L x} {T : Seen G → Prop} (h2 : a.out2 = none) (h3 : a.out3 = none) (h4 : a.out4 = some (L, x)) (ht : T L)
    (late : ∀ i, a.attempts.Late i → (x i).isSome) (st : (∃ ts, a.attempts = .four ts) ∨ a.attempts = .done) {ω : Tn → Local}
    {sm : Tn → F}
    (hω : ∀ i, (x i).isSome → Shown ((∃ ts, a.attempts = .four ts) ∧ K.Clean i a) (v.try i) (ω i) (sm i)) :
    unpadAt (K.wave v a) T = some (lift (noted K fun i => (x i).map fun _ => { K.note i with sm := sm i }) (v.setTry ω)
      (.values fun i => (x i).map (· + sm i), { a with out4 := none }, false)) := by
  have same : Same a { a with out4 := none } := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [unpadAt, show (K.wave v a).out2 = none by simp only [Known.wave, h2, Option.map_none],
    show (K.wave v a).out3 = none by simp only [Known.wave, h3, Option.map_none], out4_eq K v h4]
  refine (if_pos ht).trans (congrArg some (congrArg₂ (fun m b => (Msg.values m, b, false))
    (funext fun i => map_congr fun hi => funext fun z => ?_) (wave_ext rfl rfl rfl ?_ ?_ ?_ rfl)))
  · split_ifs with e
    · rw [(hω i hi).2.1 e, add_zero, sub_eq_add_neg]
    · rw [((hω i hi).2.2 e).1, add_sub_assoc]
  · rcases st with ⟨ts, e⟩ | e
    · refine (tries_four K v e).trans (Eq.trans (congrArg Attempts.four (funext fun i =>
        map_congr fun hi => funext fun t => ?_)) (tries_four (a := { a with out4 := none }) _ _ e).symm)
      have hx := late i (e ▸ hi)
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hx
      obtain ⟨e1, e2, e3⟩ := hω i hx
      rw [covered_eq, covered_eq]
      refine congrArg₂ (fun vl k => Covered.mk (fun g => (covers t.cover vl k g).unmasked) _) ?_ e1.symm
      rw [veilAt, veilAt, if_neg fun h => by simp [h4] at h, clean_noted (by simp only [hz]; rintro _ ⟨⟩; rfl),
        same.clean K i rfl]
      by_cases hk : K.Clean i a
      · rw [if_pos ⟨rfl, hk⟩]
        simp only [noted, hz, Option.map_some, Option.getD_some, e2 ⟨⟨ts, e⟩, hk⟩, neg_neg]
      · rw [if_neg fun h => hk h.2]
        exact (e3 fun h => hk h.2).2.symm
    · simp only [Known.wave, e]
  · simp only [Known.wave, h2, Option.map_none]
  · simp only [Known.wave, h3, Option.map_none]
theorem couples_show4 (f : D.Facts O) (h : Led D c a P key) {L x} (h2 : a.out2 = none) (h3 : a.out3 = none)
    (h4 : a.out4 = some (L, x)) (ht : D.1.s.Tagged P a.run L) : Couples O D (.unpad c) := by
  let K := D.known O 0 a.run (.batch P key)
  have w := h.waved f 0
  have took (i) (hi : (x i).isSome) : i ∈ a.took := (w.out4 _ h4 i).1 hi
  refine couples_aimed f h (φ := fun i => if i ∈ a.took then
      if (∃ ts, a.attempts = .four ts) ∧ K.Clean i a then showVeil else showSpare else keep) (fun i => ?_)
    (fun _ hi => if_neg hi) (by simp only [unpadAt, h2, h3, h4, ht]; rfl)
    (b := fun sm => { a with out4 := (L, fun i => (x i).map (· + sm i)) })
    (nt := fun sm i => (x i).map fun _ => { K.note i with sm := sm i }) (fun _ => rfl) (fun _ => rfl) ?_
    (fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩) (fun _ i hi => ?_)
    (o := fun sm => (.values fun i => (x i).map (· + sm i), { a with out4 := none }, false))
    (fun _ => by simp only [unpadAt, h2, h3, ht, if_true]) fun n u => ?_
  · split_ifs
    exacts [carries_showVeil, carries_showSpare, carries_keep]
  · simp only [Sim.aim, h2, h3, h4, onBox_map, onBox_sample, PMF.map_comp]; rfl
  · rw [show x i = none from Option.not_isSome_iff_eq_none.1 fun hs => hi (took i hs)]; rfl
  · intro K' v
    refine show4_lift h2 h3 h4 ht (fun i => (w.out4 _ h4 i).2) ?_ fun i hi => ?_
    · cases e : a.attempts with
      | two ts => exact absurd (h4.symm.trans (w.two ts e).2.1) (Option.some_ne_none _)
      | three ts => exact absurd (h4.symm.trans (w.three ts e).1) (Option.some_ne_none _)
      | four ts => exact .inl ⟨ts, rfl⟩
      | done => exact .inr rfl
    · rw [show K'.Clean i a = K.Clean i a from Agree.clean (n := v) (n' := v) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ a]
      simp only [moved, drawn, took i hi, if_true]
      split_ifs with e
      exacts [⟨rfl, fun _ => rfl, fun h => (h e).elim⟩, ⟨rfl, fun h => (e h).elim, fun _ => ⟨rfl, rfl⟩⟩]
end MoulinUnaided.Box.Waves
