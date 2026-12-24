import Honest.BFollow
import Honest.BAsmTrue
import Honest.FAlgB
/-! From the specification to the program text. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical

attribute [local irreducible] session Job.run phase phaseC Job.after Crew.after Crew.lanes keyK
theorem reported_of {W U o J} {G : List Place} {x : Place → PartyCode} {P : Place → SP} {a : Place → RAns K} {fl : Place → Option File} {y k d z}
    (T : ∀ i ∈ G, Tie W U o J i (x i) (P i) (a i) (fl i)) (hf : ∀ i ∈ G, ∃ F, fl i = some F) (hr : ∀ i ∈ G, a i = .report d y k z) :
    Reported W J G x fl y k := fun i hi => by
  have t := T i hi
  obtain ⟨F, e⟩ := hf i hi
  exact ⟨t.clean, by rw [t.out, hr i hi]; rfl, t.report _ _ _ _ (hr i hi), F, e, t.ok _ e, by rw [t.file, e]; rfl⟩
theorem kept_some {o G f fl y k x} (h : Kept o G f fl y k x) : ∀ i ∈ G, ∃ F, fl i = some F := fun i hi =>
  h.2.2.2.elim fun F hF => ⟨F i, (hF.2 i hi).1⟩
theorem kept_new {o} {G : List Place} {f} {fl : Place → Option File} {y k x} (h : Kept o (G.map (· - 128)) f (fun i => fl (i + 128)) y k x) :
    ∀ i ∈ G, ∃ F, fl i = some F := fun j hj => by
  have e := kept_some h (j - 128) (List.mem_map.2 ⟨j, hj, rfl⟩)
  have z : j - 128 + 128 = j := by grind
  simpa only [z] using e
theorem after_nil (C : Crew) (o : Ops) (U : Setup) : C.after o U [] = (session o U C 20).P := by
  unfold Crew.after; generalize session o U C 20 = s; rfl
theorem pick_congr {α : Type} {p q : α → Prop} (e : p = q) (z : α) :
    (if h : ∃ c, p c then choose h else z) = if h : ∃ c, q c then choose h else z := by subst e; rfl
theorem readLong_congr {f n : Nat} {G : List Place} {e e' : Place → List Fq} (h : ∀ j ∈ G, e j = e' j) :
    readLong ptQ f G e n = readLong ptQ f G e' n := by
  unfold readLong coefs
  refine congrArg (tab n) (funext fun t => congrFun (pick_congr (funext fun c => propext ?_) _) _)
  exact ⟨fun x j hj => by have := x j hj; dsimp only at this ⊢; rwa [← h j hj], fun x j hj => by have := x j hj; dsimp only at this ⊢; rwa [h j hj]⟩
theorem peers_places (U : Setup) (hd : E2E.Head) (i : Place) (n : Nat) : ∀ j ∈ peers U hd i n, j ∈ (U.par hd).places := fun j hj => by
  have := (List.mem_filter.1 hj).1
  unfold listed at this
  split at this
  · exact List.mem_append_right _ this
  · split at this
    · exact List.mem_append_left _ this
    · exact this
theorem loaded_congr (o : Ops) (U : Setup) (hd : E2E.Head) (s : RS) {b b' : Place → Bytes} (h : ∀ i ∈ (U.par hd).places, b i = b' i) :
    loaded o U hd s b = loaded o U hd s b' := by
  refine readLong_congr fun j hj => ?_
  have e : sumFor (fun i => peers U hd i 20) b j = sumFor (fun i => peers U hd i 20) b' j :=
    congrArg sumOf (List.map_congr_left fun i hi => by rw [h i (peers_places U hd j 20 i hi)])
  unfold inside
  rw [e, h j (List.mem_append_left _ hj)]
theorem picks_pass {o : Ops} {A R cs wh μ ψ I L} (h : evalH o.H (picksOf o.E A R cs wh μ ψ I) = some L) {g : Nat} (hg : g < L.length) :
    Sig.IsChallenge 39 (L.getD g 0) := by
  rw [picksOf, Skel.Prog.map, lb_bind o.H (lb_seed o.H ..).1, (lb_seed o.H ..).2] at h
  obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have fl := lb_flat (0 : Sig.NP Int) r
  rw [fl.1] at hg
  obtain ⟨p, hp, hv⟩ := fl.2 g hg
  have m : some p ∈ r.map some := List.mem_map_of_mem (List.mem_of_getElem? hp)
  rw [← lb_mapM h1] at m
  obtain ⟨x, -, e⟩ := List.mem_map.1 m
  unfold selOf at e
  split at e
  · have a := lb_pair _ _ e
    have b1 : rowL.Passes p.1 := a.1.elim (fun b => nomatch b) fun b => of_decide_eq_true (List.mem_filter.1 b).2
    have b2 : rowL.Passes p.2 := of_decide_eq_true (List.mem_filter.1 a.2).2
    rcases hv with v | v <;> rw [v]
    · exact b1.1
    · exact b2.1
  · cases e
theorem selected_lt {x d I ts} {L : List (Sig.NP Int)} {g : Nat} (h : selected x d (withKits I ts L) = some g) : g < L.length := by
  have := List.mem_range.1 (List.mem_of_find?_eq_some h)
  simpa [withKits] using this

theorem keygenC (H : Keygen) : KeygenC := by
  intro O W h o J S hk
  dsimp only
  intro h1 h2 h3 h4
  have T := (tie_run S 28).2; have F := (head_facts S).1 hk
  have Q := H o _ J.C S.2.1 hk F.1 F.2 h1 h2 h3 h4
  generalize session o (setup W h) J.C 28 = s at T Q ⊢
  generalize J.run O W o (setup W h) 28 = c at T ⊢
  obtain ⟨y, k, K1, K2⟩ := Q
  exact ⟨y, k, K1, reported_of (fun i hi => T i (List.mem_append_left _ hi)) (kept_some K1) K2⟩
theorem reshareC (H : Reshare) : ReshareC := by
  intro O W h o J y k x S hk h1 h2
  dsimp only
  intro K0 hn he
  have T := (tie_run S 7).2
  have Q := H o _ J.C y k x S.2.1 hk ((head_facts S).2 hk) h1 h2 K0 hn he
  generalize session o (setup W h) J.C 7 = s at T Q ⊢
  generalize J.run O W o (setup W h) 7 = c at T ⊢
  obtain ⟨y', K1, K2⟩ := Q
  exact ⟨y', K1, reported_of (fun i hi => T i (List.mem_append_right _ hi)) (kept_new K1) K2, fun i hi => (T i (List.mem_append_left _ hi)).clean⟩
theorem batchC (H : Batch) : BatchC := by
  intro O W h o J y k x S hk h1 h2
  dsimp only
  intro K0 ha hs
  have T := tie_run S 20; have T' := tie_run S 19
  have Q := H o _ J.C y k x S.2.1 hk h1 h2 K0 ha hs
  rw [after_nil]
  dsimp only at T T' Q
  generalize session o (setup W h) J.C 20 = s at T Q ⊢
  generalize J.run O W o (setup W h) 20 = c at T ⊢
  generalize session o (setup W h) J.C 19 = s' at T' Q
  generalize J.run O W o (setup W h) 19 = c' at T' ⊢
  rw [T.1, T'.1, loaded_congr o _ _ _ fun i hi => (T'.2 i hi).out]
  exact ⟨fun i hi => (T.2 i hi).clean, Q⟩
set_option maxRecDepth 8000 in
theorem phaseC_of (H : Phase) : PhaseC := by
  intro O W h o J k x d a wh un used l I M S
  dsimp only
  intro hl hr ht hI hu hM hb
  have e := (tie_run S 20).1
  have T := tie_phase (J := J) S.1 (J.run O W o (setup W h) 20).2 (t := l.length) (by omega) hI hb (tie_after S l (by omega) hl)
  have hp := H o _ J.C.hd k x d a _ wh un used _ _ I M hr ht hI hu hM hb
  have kl : k.t.length = 1024 := by rw [hr.key.2.2.1]; simp [tOf, tab]
  have hO := S.1
  rw [after_snoc]
  dsimp only at e T hp
  rw [← e]
  clear hr e S
  generalize (J.run O W o (setup W h) 20).2 = rs at T hp ⊢
  generalize J.after O W o (setup W h) l = X at T ⊢
  generalize J.C.after o (setup W h) l = P at T hp ⊢
  generalize (setup W h).par J.C.hd = R at T hp ⊢
  generalize phaseC O o R rs l.length I M X = s at T ⊢
  generalize phase o (setup W h) R rs l.length I M P = s' at T hp ⊢
  have c1 := (phase_congr (t := 0) (I := I) o R rs M fun i hi => (T i hi).1).2.1
  obtain ⟨-, -, k3, g3, r3⟩ := phase_congr (t := 0) (I := I) o R rs M fun i hi => (T i hi).2.2.1
  rw [← c1] at hp
  generalize psiOf o R rs I M s.m1 = ψ at hp ⊢
  refine ⟨fun i hi => (T i hi).2.2.2.elim fun _ q => q.elim fun _ q => q.clean, hp.1, ?_⟩
  have hq := hp.2
  clear hp
  generalize er : evalH o.H (picksOf o.E (o.E.xa k.ρ) R rs.cs wh (evalH o.H (muProg k M)) ψ I) = r at hq ⊢
  cases r with
  | none => exact ⟨fun i hi => (T i hi).2.1.trans (hq.1 i hi), hq.2⟩
  | some L =>
    dsimp only at hq ⊢
    generalize es : selected x d (withKits I (R.kits rs.cs I) L) = sel at hq ⊢
    intro hs
    obtain ⟨g1, g2⟩ := hq (by unfold Stray at hs ⊢; rw [← k3]; exact hs)
    refine ⟨g3.trans g1, ?_⟩
    cases sel with
    | none => exact g2
    | some g =>
      dsimp only at g2 ⊢
      obtain ⟨n1, n2, n3, n5, n4⟩ := g2
      rw [← r3] at n5 n4
      obtain ⟨σ, a1, a2, a3⟩ := asm_on hO k kl hb _ (wShift_range _ _ _) (best32_lt n3) n2 (response o R rs I ψ s.m3 g)
      refine ⟨n1, n2, n3, n5, n4, σ, a1, a2, a3, fun hA => ?_⟩
      obtain ⟨σ', b1, -, b3⟩ := asm_true hO k M _ (wShift_range _ _ _) (best32_lt n3) n2 (response o R rs I ψ s.m3 g)
        (hA _ (Orc.gives_expandA O _)) (picks_pass er (selected_lt es))
      have z := a1.symm.trans b1
      injection z with z; injection z with z
      rw [z]; exact b3
end Threshold.Moulin.Hon
