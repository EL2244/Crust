import Adaptive.JRel
import Moulin.UEnd
import Model.PH.Legal
import Model.AS.Stmt
/-! A consistent model gives sound stored shares, at the final family. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AX E2E.SKC Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {R : Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env}
  {Ω : Pt → Big} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim}
  {past : List (Past Lang.Store)} {β : Num → List Nat} {κ : Nat → Fin 128 → Bool}
  {gk : ∀ d, (((setup W hW).com d).parties.filter (κ d)).length ≤ ((setup W hW).com d).f}
variable (cor : ∀ (d : Num) (i : Fin 128), κ d.val i = decide (i.val ∈ β d))
include cor

theorem good_two (d : Num) :
    ((setup W hW).recor κ gk).good d.val = ((List.finRange 128).filter fun i => Honest (rebad W β) (d, i.val)).map oldId := by
  show ((((setup W hW).com d.val).parties.filter fun i => !κ d.val i).map oldId) = _
  rw [setup_com, comAt_val, Cmt.parties, List.filter_filter]
  exact congrArg _ (List.filter_congr fun i _ => by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, cor]; simp [cmtOf, Honest, rebad, and_comm])
theorem cor_two {p : Id} (h : p.2 < (W p.1).N) : Cor ((setup W hW).recor κ gk) (party p) ↔ p.2 ∈ β p.1 := by
  show κ p.1.val (party p).2 = true ↔ _
  rw [cor, st_party_val hW h, decide_eq_true_iff]
theorem stands_two {p : Id} (h : Honest W p) (c : ¬ Cor ((setup W hW).recor κ gk) (party p)) : Honest (rebad W β) p :=
  ⟨h.1, fun m => c ((cor_two cor h.1).2 m)⟩
theorem sound_two (sub : ∀ p, Honest (rebad W β) p → Honest W p) (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (x : Extra code W Ω s.keys t past)
    (fx : Fix W w past) (c : RConsistent ((setup W hW).recor κ gk) E t) (a : AllStored ((setup W hW).recor κ gk) t)
    (la : AS.Lasting ((setup W hW).recor κ gk) t) :
    Sound (codeMachine code) (rebad W β) w ((fs.filter (Honest (rebad W β) ·.1)).map (entry W E)) past := by
  have ok := h.files.2
  have fd : ∀ z ∈ fs, ∃ d ∈ t.disk (party z.1), DiskBox (setup W hW) b (party z.1) d z.2 := fun z m =>
    (zip_both (P := fun d (y : Id × File) => DiskBox (setup W hW) b (party z.1) d y.2) (h.disk _ (ok z m).1).1 (h.disk _ (ok z m).1).2).2 z
      (List.mem_filter.2 ⟨m, by simp⟩)
  have df : ∀ p, Honest W p → ∀ d ∈ t.disk (party p), ∃ z ∈ fs, z.1 = p ∧ DiskBox (setup W hW) b (party p) d z.2 := fun p hp d m =>
    let ⟨z, mz, k⟩ := (zip_both (P := fun d (y : Id × File) => DiskBox (setup W hW) b (party p) d y.2) (h.disk _ hp).1 (h.disk _ hp).2).1 d m
    ⟨z, (List.mem_filter.1 mz).1, of_decide_eq_true (List.mem_filter.1 mz).2, k⟩
  have nm : ∀ z, nameIn (entry W E z).1 = bytesOf z.2.name := fun z => name_filePub ..
  have ky : ∀ z ∈ fs, keyIn (entry W E z).1 = z.2.key.pk ++ encQ z.2.key.t := fun z m => key_filePub _ (ok z m).2 _
  have sh : ∀ z ∈ fs, shareIn (entry W E z).1 = encP (tab 3968 z.2.share.sec.p) ++ encQ (tab 1792 z.2.share.sec.q) := fun z m =>
    share_fileSec _ (ok z m).2 _
  have inF : ∀ {z}, z ∈ fs.filter (Honest (rebad W β) ·.1) → z ∈ fs := fun m => (List.mem_filter.1 m).1
  have toF : ∀ {z}, z ∈ fs → Honest (rebad W β) z.1 → entry W E z ∈ (fs.filter (Honest (rebad W β) ·.1)).map (entry W E) := fun m q =>
    List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true q⟩)
  obtain ⟨ds, X, os, mk⟩ := c
  have nd : ∀ v ∈ past, ∀ y key, v.Names (codeMachine code) y key → ∃ d ∈ t.disk (party v.P.who), y = bytesOf d.name ∧
      key <+: d.key.pk ++ encQ d.key.t ∧ OldOf v.P d ∧ RidOf Ω W t v.P d := fun v m y key e => by
    rcases e with r | ⟨z, mz, rfl, rfl⟩
    · obtain ⟨-, n, k, rfl, rfl, -, d, r2, rfl, rfl, r5⟩ := x.reports v m y key r
      exact ⟨d, r2, rfl, List.prefix_append .., r5⟩
    · obtain ⟨d, d1, e1, e2, e3⟩ := x.wrote v m z mz
      exact ⟨d, d1, e1, e2 ▸ List.prefix_refl _, e3⟩
  refine ⟨List.forall_mem_map.2 fun z m => List.forall_mem_map.2 fun z' m' e => ?_, List.forall_mem_map.2 fun z m => ?_,
    fun pk ⟨Q, q1, q2, q3⟩ => ?_, fun y => X (yAt y 0), fun v m y pk r => ?_, fun v m y key e => ?_⟩
  · replace m := inF m
    replace m' := inF m'
    obtain ⟨d, d1, d2⟩ := fd z m
    obtain ⟨d', d1', d2'⟩ := fd z' m'
    rw [nm, nm] at e
    have := ds.one _ _ d d1 d' d1' (.inl (d2.same.1.trans ((bytesOf_inj e).trans d2'.same.1.symm)))
    rw [ky z m, ky z' m', sh z m, sh z' m', ← d2.same.2.1, ← d2'.same.2.1, ← d2.same.2.2, ← d2'.same.2.2, this.1]
    exact ⟨rfl, fun e => by rw [this.2.2 (congrArg party e)]⟩
  · replace m := inF m
    obtain ⟨d, d1, d2⟩ := fd z m
    obtain ⟨hd, p, r1, r2⟩ := (ds.run _ d d1).2
    rw [ky z m, ← d2.same.2.1]
    exact x.made hd p _ r1 r2
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem q1
    have k := (h.procs n Q hn).2
    split at k
    · have := congrArg List.head? q3
      rw [List.head?_take, if_neg (by decide)] at this
      exact absurd this k.2.2
    · obtain ⟨_, -, k⟩ := k
      obtain ⟨y, y1, rfl⟩ := k.born pk q2 q3
      exact x.keys y y1
  · obtain ⟨-, n, k, rfl, rfl, r1, d₀, r2, r3, r4, -⟩ := x.reports v m y pk r
    obtain ⟨c1, c2, k₀, fam, c3, c4, -, c5⟩ := mk _ n r1
    have st := a _ n r1
    have k0 : k = k₀ := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (PA.good_facts ((setup W hW).recor κ gk) (party v.P.who).1).2.1)
      obtain ⟨d, d1, d2⟩ := st i hi
      exact r4 ▸ (ds.one _ _ d₀ r2 d d1 (.inl (r3.trans d2.symm))).1.trans (c5 i hi d d1 d2).1
    have gd : ((setup W hW).recor κ gk).good (party v.P.who).1 = _ := good_two cor v.P.who.1
    have f : (((setup W hW).recor κ gk).com (party v.P.who).1).f = (rebad W β v.P.who.1).f := by
      show (2 * (comAt W v.P.who.1.val).f + 1 - 1) / 2 = (W v.P.who.1).f
      rw [comAt_val]; omega
    rw [gd] at c4 c5 st
    rw [f] at c4
    have inn : ∀ i : Fin 128, Honest (rebad W β) (v.P.who.1, i.val) →
        oldId i ∈ ((List.finRange 128).filter fun i => Honest (rebad W β) (v.P.who.1, i.val)).map oldId :=
      fun i hi => List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩
    subst k0
    dsimp only
    rw [yAt_bytes]
    refine ⟨c1, c2, k, fam, rfl, c4, fun i hi => ⟨?_, List.forall_mem_map.2 fun z mz e1 e2 => ?_⟩⟩
    · obtain ⟨d, d1, d2⟩ := st _ (inn i hi)
      obtain ⟨z, z1, z2, z3⟩ := df _ (sub _ hi) d d1
      exact ⟨_, toF z1 (z2 ▸ hi), z2, by rw [nm, ← z3.same.1, d2]⟩
    · replace mz := inF mz
      obtain ⟨d, d1, d2⟩ := fd z mz
      rw [show z.1 = (v.P.who.1, i.val) from e1] at d1
      rw [nm] at e2
      obtain ⟨q1, q2⟩ := c5 _ (inn i hi) d d1 (d2.same.1.trans (bytesOf_inj e2))
      rw [ky z mz, sh z mz, ← d2.same.2.1, ← d2.same.2.2, q1, q2]
      exact ⟨rfl, by rw [show (entry W E z).2 = E.xa z.2.key.ρ from rfl, ← d2.same.2.1, q1]; exact c3, rfl⟩
  · obtain ⟨d, d1, rfl, e2, e3, e4⟩ := nd v m y key e
    refine ⟨fun jn => ?_, fun v' m' y' key' r ns e' kg kg' ⟨_, i1, c, i2, i3⟩ ⟨_, i1', c', i2', i3'⟩ => ?_⟩
    · obtain ⟨y, e3, e4⟩ := e3 jn
      obtain ⟨p₁, d₁, v1, v2, v3⟩ := ds.old _ d d1 y e3
      obtain ⟨p', nc, d', o1, o2⟩ := la _ d d1 y e3
      have o3 : d'.key = d.key := (ds.one _ _ d' o1 d₁ v1 (.inl (o2.trans v2.symm))).1.trans v3
      obtain ⟨i, hi, rfl⟩ := x.own p' d' o1
      obtain ⟨z', z1, z2, z3⟩ := df i hi d' o1
      dsimp only
      rw [← e4, yAt_bytes, yAt_bytes]
      exact ⟨(os _ d d1).1 y e3, _, toF z1 (z2 ▸ stands_two cor hi nc), by rw [nm, ← z3.same.1, o2], by rw [ky z' z1, ← z3.same.2.1, o3]; exact e2⟩
    obtain ⟨d', d1', rfl, e2', -, e4'⟩ := nd v' m' y' key' e'
    obtain ⟨_, j1, j2⟩ := e4 kg
    obtain ⟨_, j1', j2'⟩ := e4' kg'
    cases (find_prefix (fx.2 v m).1 i2).symm.trans j1; cases (find_prefix (fx.2 v' m').1 i2').symm.trans j1'
    have who : v'.P.who.1 = v.P.who.1 := by rw [← (places_keygen (W := W) kg).1, ← (places_keygen (W := W) kg').1, i1, i1']
    have ro : v'.P.task.msg.drop 1569 = v.P.task.msg.drop 1569 :=
      Option.some.inj (((fx.2 v' m').2 kg').symm.trans (who ▸ (fx.2 v m).2 kg))
    have eqr : ridOf Ω W v'.P.who.1 (v'.P.task.msg.drop 1569) c'.inp = ridOf Ω W v.P.who.1 (v.P.task.msg.drop 1569) c.inp := by
      have e : c'.inp.take (64 * (places W r).length) = c.inp.take (64 * (places W r).length) := i3'.trans i3.symm
      rw [← i1, (places_keygen kg).2] at e
      rw [who, ro, ridOf, ridOf, show (tab (W v.P.who.1).N fun k => yAt c'.inp (64 * k)) = tab (W v.P.who.1).N fun k => yAt c.inp (64 * k) from
        List.map_congr_left fun k hk => funext fun j => by
          have lt : 64 * k + j.val < 64 * (W v.P.who.1).N := by have := List.mem_range.1 hk; have := j.isLt; omega
          simp only [yAt]; rw [← getD_take' c'.inp lt, e, getD_take' c.inp lt]]
    rw [eqr] at j2'
    dsimp only
    rw [yAt_bytes, yAt_bytes]
    rw [(ds.one _ _ d d1 d' d1' (.inr ⟨_, j2, j2'⟩)).1] at e2
    exact ⟨List.prefix_or_prefix_of_prefix e2 e2', (os _ d d1).2 _ d' d1' _ j2 j2'⟩
end Threshold.Moulin
