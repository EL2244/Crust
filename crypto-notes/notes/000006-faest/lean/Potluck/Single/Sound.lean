import Potluck.Single.ForgeDefs
import Faest.Proof.Sound
/-! Soundness with straight-line extraction for FAEST′. An answer of `H₂³` is bad if it is bad in v3 for
the same input without `μ`; the rest follows `Faest/Proof/SoundFinal.lean` and `Faest/Proof/Sound.lean`. -/
namespace Faest.Single.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

/-- Remove `μ` from an input of `H₂³`. -/
def strip (C : Ctx) (l : Bits) : Bits :=
  l.take (3 * C.P.lam + 64 + 7 * C.P.lam) ++ (l.drop (3 * C.P.lam + 64 + 7 * C.P.lam)).drop (2 * C.P.lam)

theorem strip_z3 (ch2 : C.Ch2) (a0 : C.K) (a : Vector C.K 6) (mu : C.Mu) (ctr : BitVec 32) :
    strip C (C.z3' ch2 (a0 :: a.toList) mu ctr) = C.z3 ch2 (a0 :: a.toList) ctr := by
  have h : (toBits ch2 ++ bitsK (a0 :: a.toList)).length = 3 * C.P.lam + 64 + 7 * C.P.lam := by simp
  unfold strip z3' z3
  rw [List.append_assoc _ (toBits mu), List.take_left' h, List.drop_left' h, drop_toBits_append]

theorem ch2_prefix (ch2 : C.Ch2) (a mu ctr) : (toBits ch2).isPrefixOf (C.z3' ch2 a mu ctr) = true := by
  unfold z3'; simp only [List.append_assoc]
  exact (toBits_isPrefixOf_append _ _ _).2 rfl

def bad' (C : Ctx) (top : C.Top) (pk : PK C.P) (G : C.F04) (H : C.F5) (q : Query) (a : C.Ans)
    (c : Cache C.P.M) : Prop :=
  match q.tag with
  | .H1 => HitAns .H1 (2 * C.P.lam) a c ∨ C.Late q a c
  | .H21 => HitAns .H21 (8 * C.P.lam + 64) a c ∨ HitPre .H22 (8 * C.P.lam + 64) a c ∨ C.Bad1 G H q.inp a c
  | .H22 => HitAns .H22 (3 * C.P.lam + 64) a c ∨ HitPre .H23 (3 * C.P.lam + 64) a c
      ∨ C.Bad2 top pk G H q.inp a c
  | .H23 => C.Bad3 top pk G H (strip C q.inp) a c
  | _ => False

section
variable {top : C.Top} {pk : PK C.P} {G : C.F04} {H : C.F5}

theorem guard_of_notBad' {c : Cache C.P.M} (h : ¬ BadIn (bad' C top pk G H) c) : C.Guard c :=
  ⟨noColl_of_notBad (fun q a c ht hh => by unfold bad'; rw [ht]; exact Or.inl hh) h,
   noColl_of_notBad (fun q a c ht hh => by unfold bad'; rw [ht]; exact Or.inl hh) h,
   noColl_of_notBad (fun q a c ht hh => by unfold bad'; rw [ht]; exact Or.inl hh) h⟩

/-- A tree that exists at the end already existed when `z` was in the cache. -/
theorem hasTree_back' {c c0 : Cache C.P.M} (h : ¬ BadIn (bad' C top pk G H) c) (hs : c0 <:+ c) {z : Z1 C}
    {a1} (hz : ((⟨.H21, z.bits⟩ : Query), a1) ∈ c0) (ht : C.HasTree c z.com) : C.HasTree c0 z.com := by
  induction c with
  | nil => rw [List.suffix_nil.1 hs]; exact ht
  | cons x c ih =>
    rcases List.suffix_cons_iff.1 hs with rfl | hs'
    · exact ht
    · have hc : ¬ BadIn (bad' C top pk G H) c := fun hb => h (Or.inr hb)
      refine ih hc hs' ?_
      obtain ⟨q, a⟩ := x
      by_cases hq : q.tag = .H1
      · apply Classical.byContradiction; intro hn
        refine h (Or.inl ?_)
        unfold bad'; rw [hq]
        exact Or.inr ⟨(guard_of_notBad' hc).1, z, ⟨a1, hs'.subset hz⟩, hn, ht⟩
      · obtain ⟨T, hT⟩ := ht
        exact ⟨T, hT.of_cons hq⟩

end

theorem unsound_bad' (hC : C.OK) (top) (pk) {c : Cache C.P.M} (hk : KeysNodup c) (hu : Unsound' C pk c)
    {G H} (hG : Consistent C.enc04 c G) (hH : Consistent C.enc5 c H) : BadIn (bad' C top pk G H) c := by
  apply Classical.byContradiction; intro hb
  obtain ⟨σ, ⟨mu, iv, uh, rc, ch1, ch2⟩, dg, ⟨-, e4, eu, er, e1, e2⟩, hg, e3, hamb, hext⟩ := hu
  dsimp only [lastInput] at e4 eu er e1 e2 e3
  generalize hδ : (σ.ch3.setWidth C.P.nD : C.Chal) = δ at *
  have hiv : C.ivOf G σ.ivpre mu = iv := by
    obtain ⟨a, ha, hv⟩ := sf_hash.1 e4
    rw [ivOf, hG (.inr (σ.ivpre, mu)) a ha, hv]
  have huh : C.uhOf G iv = uh := by
    unfold uhOf; unfold uhash at eu
    split
    · rename_i h; rw [ite_eq_left h] at eu; simpa using eu
    · rename_i h; rw [ite_eq_right h] at eu
      obtain ⟨a, ha, hv⟩ := sf_hash.1 eu
      rw [hG (.inl iv) a ha, hv]
  unfold reconstruct at er
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at er
  obtain ⟨com, ec, hl, eh, hrc⟩ := er
  generalize hks : C.openedKeys iv δ σ.nodes.toList = ks at *
  let T := C.openedComs δ σ.coms (C.leaves uh iv ks)
  let z : Z1 C := ⟨mu, com, σ.c, σ.cmult, σ.ivpre⟩
  have hT : C.IsTree c com T := ⟨shaped_openedComs uh iv δ σ.coms ks, ec⟩
  have hFiv : (C.famOf G z T).iv = iv := hiv
  have hY : (C.famOf G z T).Y δ = C.verifierCols δ σ.c (C.streams iv (C.leaves uh iv ks)) := by
    refine verifierCols_congr δ σ.c (by simp [famOf, (shaped_streams uh iv ks).1]) ?_
    intro i j hi hj hne
    have hi : i < C.P.tau := by simpa [famOf] using hi
    simp only [famOf, ent, T, z]
    rw [hiv, huh, streams_leaves, openedComs_leaves, range_map_getD _ _ hi, range_map_getD _ _ hj,
      range_map_getD _ _ hi, range_map_getD _ _ hj, range_map_getD _ _ hi, range_map_getD _ _ hj,
      ite_eq_right hne, leafAt, sf_seed]
    intro r' hr'
    apply Classical.byContradiction; intro hn
    refine hamb ⟨i, j, hi, hj, hδ ▸ hne, r', ?_⟩
    dsimp only
    rw [hδ, hks]; exact ⟨hr', hn⟩
  have hresp : (C.famOf G z T).resp H δ = rc := by
    rw [← hrc, sf_h5 hH iv eh, Fam.resp, hY, hFiv]; rfl
  have hcom : rc.com = com := by rw [← hrc]
  rw [hcom] at e1
  obtain ⟨a1, l1, v1⟩ := sf_hash.1 e1
  obtain ⟨a2, l2, v2⟩ := sf_hash.1 e2
  obtain ⟨a3, l3, v3⟩ := sf_hash.1 e3
  let y : Msg2 C := ⟨ch1, σ.ut, C.dTilde ch1 rc (C.delta δ) σ.ut, σ.d⟩
  let x : Msg3 C := ⟨ch2, C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) (C.addMu dg σ.a), C.addMu dg σ.a, σ.ctr⟩
  obtain ⟨c1, s1⟩ := exists_suffix_of_mem (mem_of_lookup l1)
  obtain ⟨c2, s2⟩ := exists_suffix_of_mem (mem_of_lookup l2)
  obtain ⟨c3, s3⟩ := exists_suffix_of_mem (mem_of_lookup l3)
  have b1 := notBad_at hb s1
  have b2 := notBad_at hb s2
  have b3 := notBad_at hb s3
  simp only [bad', not_or] at b1 b2 b3
  have o12 := (suffix_order s1 s2 (by simp)).resolve_right fun h =>
    b1.2.1 ⟨_, h.subset (List.mem_cons_self ..), rfl, by rw [v1]; exact (isPrefixOf_z2 ..).2 rfl⟩
  have o23 := (suffix_order s2 s3 (by simp)).resolve_right fun h =>
    b2.2.1 ⟨_, h.subset (List.mem_cons_self ..), rfl, by rw [v2]; exact ch2_prefix _ _ _ _⟩
  have t1 : c1 <:+ c := (List.suffix_cons _ _).trans s1
  have t2 : c2 <:+ c := (List.suffix_cons _ _).trans s2
  have t3 : c3 <:+ c := (List.suffix_cons _ _).trans s3
  have t23 : c2 <:+ c3 := (List.suffix_cons _ _).trans o23
  have hT1 : C.IsTree c1 com T := by
    obtain ⟨T', hT'⟩ := hasTree_back' (z := z) hb s1 (List.mem_cons_self ..) ⟨T, hT⟩
    have hT' := hT'.of_cons (by simp)
    have := (hT'.ext (hk.suffix t1).2).unique hC.params (guard_of_notBad' hb).1 hT
    exact this ▸ hT'
  have t12 : c1 <:+ c2 := (List.suffix_cons _ _).trans o12
  have k2 := (hk.suffix t2).1
  have k3 := (hk.suffix t3).1
  have L2 : C.Link1 c2 ch1 z T :=
    ⟨⟨a1, o12.subset (List.mem_cons_self ..), v1⟩, hT1.ext (k2.suffix t12).2⟩
  have L3 : C.Link1 c3 ch1 z T :=
    ⟨⟨a1, (o12.trans t23).subset (List.mem_cons_self ..), v1⟩, L2.2.ext (k3.suffix t23).2⟩
  have g1 : C.Good1 ((C.famOf G z T).resp H) ch1 := Classical.byContradiction fun hn =>
    b1.2.2 ⟨(guard_of_notBad' (notBad_suffix hb t1)).1, z, T, rfl, hT1, by rw [v1]; exact hn⟩
  have g2 : C.Good2 top pk ((C.famOf G z T).resp H) y ch2 := Classical.byContradiction fun hn =>
    b2.2.2 ⟨guard_of_notBad' (notBad_suffix hb t2), y, z, T, rfl, L2, by rw [v2]; exact hn⟩
  refine b3 ⟨guard_of_notBad' (notBad_suffix hb t3), x, y, z, T, strip_z3 _ _ _ _ _,
    ⟨a2, o23.subset (List.mem_cons_self ..), v2⟩, L3, g1, g2, by rw [v3]; exact hg, ?_, ?_⟩
  · rw [v3, hδ]
    refine ⟨Bool.eq_false_iff.2 fun h => hext (Or.inl h), fun e X a he hm => Bool.eq_false_iff.2 fun h => ?_⟩
    refine hext (Or.inr ⟨e, X, a, he, ?_, ?_⟩)
    · have := t3.subset hm
      rwa [hFiv] at this
    · dsimp only [leavesOf]
      rw [hδ, hks, ← hY]; exact h
  · rw [v3, hδ]
    exact ⟨by unfold InA; rw [hresp], by rw [hresp]⟩

variable (top : C.Top) (pk : PK C.P)

noncomputable def Pot' (c : Cache C.P.M) : Rat := avg2 c fun G H => ind (BadIn (bad' C top pk G H) c)

theorem le_pot' {c : Cache C.P.M} {x : Rat} (h : ∀ G H, Consistent C.enc04 c G → Consistent C.enc5 c H →
    x ≤ ind (BadIn (bad' C top pk G H) c)) : x ≤ Pot' top pk c := by
  unfold Pot' avg2
  exact le_avgFun fun G hG => le_avgFun fun H hH => h G H hG hH

theorem pot_step_quiet' {c : Cache C.P.M} {q : Query} (hq : c.lookup q = none)
    (hb : ∀ G H a, ¬ bad' C top pk G H q a c) :
    avg (fun a => Pot' top pk ((q, a) :: c)) = Pot' top pk c := by
  have : ∀ a, Pot' top pk ((q, a) :: c) =
      avg2 ((q, a) :: c) fun G H => ind (BadIn (bad' C top pk G H) c) := fun a => by
    unfold Pot'; congr 1; funext G H
    exact ind_congr ⟨fun h => h.resolve_left (hb G H a), Or.inr⟩
  simp only [this]; exact avg2_fresh hq _

theorem pot_step' {c : Cache C.P.M} {q : Query} (h0 : q.tag ≠ .H0) (h4 : q.tag ≠ .H4) (h5 : q.tag ≠ .H5)
    {ε : Rat} (hb : ∀ G, avgFun C.enc5 c (fun H => avg fun a => ind (bad' C top pk G H q a c)) ≤ ε) :
    avg (fun a => Pot' top pk ((q, a) :: c)) ≤ Pot' top pk c + ε := by
  simp only [Pot', avg2_junk h0 h4 h5]
  unfold avg2
  rw [← avgFun_avg_comm (fun G a => avgFun C.enc5 c fun H => ind (BadIn (bad' C top pk G H) ((q, a) :: c))),
    ← avgFun_const (enc := C.enc04) (c := c) ε, ← avgFun_add]
  refine avgFun_mono fun G _ => ?_
  rw [← avgFun_avg_comm (fun H a => ind (BadIn (bad' C top pk G H) ((q, a) :: c)))]
  have h1 : avgFun C.enc5 c (fun H => avg fun a => ind (BadIn (bad' C top pk G H) ((q, a) :: c))) ≤
      avgFun C.enc5 c (fun H => ind (BadIn (bad' C top pk G H) c) +
        avg fun a => ind (bad' C top pk G H q a c)) := avgFun_mono fun H _ => by
    have := avg_ind_or_le (fun a => bad' C top pk G H q a c) fun _ => BadIn (bad' C top pk G H) c
    rw [avg_const] at this
    exact Rat.le_trans this (step_le_of_eq (Rat.add_comm _ _))
  rw [avgFun_add] at h1
  have := hb G
  grind

variable {top}

theorem pot_fresh' (hC : C.OK) (hcs : C.CSOK top) (h : Tag → Nat) (c : Cache C.P.M) (q : Query)
    (hk : KeysNodup c) (hq : c.lookup q = none) (hQ : ∀ t, count t c ≤ h t) :
    avg (fun a => Pot' top pk ((q, a) :: c)) ≤ Pot' top pk c + C.stepEps h q.tag := by
  have quiet : (∀ G H a, ¬ bad' C top pk G H q a c) → C.stepEps h q.tag = 0 →
      avg (fun a => Pot' top pk ((q, a) :: c)) ≤ Pot' top pk c + C.stepEps h q.tag := fun hb he => by
    rw [pot_step_quiet' top pk hq hb, he, Rat.add_zero]; exact Rat.le_refl
  have m1 : 2 * C.P.lam ≤ C.P.M := by unfold Params.M; omega
  have m2 : 8 * C.P.lam + 64 ≤ C.P.M := Nat.le_refl _
  have m3 : 3 * C.P.lam + 64 ≤ C.P.M := by unfold Params.M; omega
  obtain ⟨t, inp⟩ := q
  cases t
  case H1 =>
    refine pot_step' top pk (by simp) (by simp) (by simp) fun G => avgFun_le fun H _ => ?_
    have a1 := hitAns_bound m1 .H1 c
    have a2 := late_bound hC.params hk (q := ⟨.H1, inp⟩) rfl hq
    have a3 := avg_ind_or_le (fun a => HitAns .H1 (2 * C.P.lam) a c) fun a => C.Late ⟨.H1, inp⟩ a c
    have a4 := div_add_le (step_two_pow_pos (2 * C.P.lam)) (hQ .H1) (hQ .H21)
    simp only [bad', stepEps]; grind
  case H21 =>
    refine pot_step' top pk (by simp) (by simp) (by simp) fun G => avgFun_le fun H _ => ?_
    have a1 := hitAns_bound m2 .H21 c
    have a2 := hitPre_bound m2 .H22 c
    have a3 := bad1_bound hC G H inp c
    have a4 := avg_ind_or_le (fun a => HitAns .H21 (8 * C.P.lam + 64) a c)
      fun a => HitPre .H22 (8 * C.P.lam + 64) a c ∨ C.Bad1 G H inp a c
    have a5 := avg_ind_or_le (fun a => HitPre .H22 (8 * C.P.lam + 64) a c) fun a => C.Bad1 G H inp a c
    have a6 := div_add_le (step_two_pow_pos (8 * C.P.lam + 64)) (hQ .H21) (hQ .H22)
    simp only [bad', stepEps]; grind
  case H22 =>
    refine pot_step' top pk (by simp) (by simp) (by simp) fun G => avgFun_le fun H _ => ?_
    have a1 := hitAns_bound m3 .H22 c
    have a2 := hitPre_bound m3 .H23 c
    have a3 := bad2_bound hC hcs pk G H inp c
    have a4 := avg_ind_or_le (fun a => HitAns .H22 (3 * C.P.lam + 64) a c)
      fun a => HitPre .H23 (3 * C.P.lam + 64) a c ∨ C.Bad2 top pk G H inp a c
    have a5 := avg_ind_or_le (fun a => HitPre .H23 (3 * C.P.lam + 64) a c)
      fun a => C.Bad2 top pk G H inp a c
    have a6 := div_add_le (step_two_pow_pos (3 * C.P.lam + 64)) (hQ .H22) (hQ .H23)
    simp only [bad', stepEps]; grind
  case H23 =>
    exact pot_step' top pk (by simp) (by simp) (by simp) fun G => bad3_bound hC hcs pk G (strip C inp) c
  all_goals exact quiet (fun _ _ _ hb => hb) rfl

theorem soundness' (hC : C.OK) (pk : PK C.P) {α : Type} {p : Prog C.O α} {h} (hp : C.QB p h) :
    wp p [] (fun r => ind (Unsound' C pk r.2)) ≤ C.epsSnd h := by
  obtain ⟨top, hcs⟩ := hC.cs
  have hnil : KeysNodup ([] : Cache C.P.M) := List.nodup_nil
  have h1 : wp p [] (fun r => ind (Unsound' C pk r.2)) ≤ wp p [] fun r => Pot' top pk r.2 :=
    wp_mono_on (run_keysNodup p hnil) fun r hk => ind_le_of
      (le_pot' top pk fun _ _ _ _ => ind_nonneg _) fun hu => le_pot' top pk fun G H hG hH =>
        step_le_of_eq (ind_true (unsound_bad' hC top pk hk hu hG hH)).symm
  have h2 := potential_ro (Pot' top pk) h (C.stepEps h) (stepEps_nonneg h)
    (fun c q hk hq hQ _ => pot_fresh' pk hC hcs h c q hk hq hQ) hp hnil fun t => by simp [count]
  have h3 : Pot' top pk [] = 0 := by
    have : ∀ G H, ind (BadIn (bad' C top pk G H) []) = 0 := fun _ _ => ind_false id
    simp only [Pot', avg2, this, avgFun_const]
  refine Rat.le_trans h1 (Rat.le_trans h2 (step_le_of_eq ?_))
  simp only [h3, allTags, lsum_cons, lsum_nil, stepEps, epsSnd, epsV, epsZK]
  grind

end Faest.Single.Forge
