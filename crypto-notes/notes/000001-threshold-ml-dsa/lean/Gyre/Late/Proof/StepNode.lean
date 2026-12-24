import Gyre.Late.Proof.Facts
/-! # The node of a process, in the late game and under the translation -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem log_sub {ρ s : State κ} (h : Under ρ s) {e : Entry κ} (he : e ∈ s.log) : e ∈ ρ.log := h.1.subset he

theorem rows_eq_rowsOf (job : Job κ) (M : Hellos κ) : rows job M = rowsOf (job.task (p := p) 0 0, listed M) := rfl

/-- Two tasks of one kind, key and counts give one program. -/
theorem program_congr (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) {a b : Name p} {w B : ℕ} (h1 : a.rho = b.rho) (h2 : a.t = b.t) :
    program Γ H E n s1 τ (.sign a w B) = program Γ H E n s1 τ (.sign b w B) := by
  simp only [program, h1, h2]

section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hf : Facts F Γ H E ν ρ)
include hf

theorem sid'_eq {job : Job κ} {M : Hellos κ} {obj key sid} (h : .datum (.list job M obj key) sid ∈ ρ.log) :
    sid' ρ sid = (task' ρ job, members ρ sid) := by
  obtain ⟨n, hn⟩ := hf.listOf_eq job M obj key sid h
  simp [sid', hn]

theorem rowsOf_eq_s {job : Job κ} {M : Hellos κ} {obj key sid} (h : .datum (.list job M obj key) sid ∈ ρ.log) :
    rowsOf (sid' ρ sid) = rows job M := by
  rw [sid'_eq hf h, rows_eq_rowsOf]
  have hc : #{i | (members ρ sid i).isSome} = #{i | (listed M i).isSome} := by
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and, listed, Option.isSome_map]
    exact (hf.members_eq job M obj key sid h i).1
  unfold rowsOf
  rw [hc]
  cases job <;> rfl
end
section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hf : Facts F Γ H E ν ρ)
include hf

/-- The names that the disk holds are read alike in both games. -/
theorem stored_eq {s : State κ} {s' : Engine.State p} {ω : Coins p} (hrel : Rel ρ ω s s') (hu : Under ρ s) (hi : Inv ν s)
    (j : Party p) {a : κ.Digest} (ha : ∃ sid V rho t, .datum (.name sid V rho t) a ∈ ρ.log) :
    s'.stored j (name' ρ a) = (s.stored j a).map (·.s1) := by
  unfold Engine.State.stored State.stored
  rw [hrel.disk, List.find?_map, Option.map_map]
  congr 1
  refine List.find?_congr fun k hk => ?_
  obtain ⟨x, -, -, -, -, -, -, -, V, -, -, hd⟩ := hi.disk k hk
  have hk' : ∃ sid V rho t, .datum (.name sid V rho t) k.name ∈ ρ.log := ⟨_, _, _, _, log_sub hu hd⟩
  simp only [Function.comp, decide_eq_decide]
  exact and_congr_right fun _ => ⟨fun e => hf.name_inj _ _ hk' ha e, fun e => e ▸ rfl⟩
end
theorem member_idx {s : State κ} {sid : κ.Digest} {i : Party p} {y : Proc κ × ℕ} (h : s.member sid i = some y) :
    s.procs[y.2]? = some y.1 ∧ y.1.party = i ∧ y.1.batch.map (·.1) = some sid := by
  unfold State.member at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  obtain ⟨a, b⟩ := y
  rw [List.mem_zipIdx_iff_getElem?] at hm
  exact ⟨by simpa using hm, hp.1, hp.2⟩

section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hf : Facts F Γ H E ν ρ)
include hf

omit hf in
/-- A process in the record's batch has the record's list. -/
theorem hellos_eq {s : State κ} (hu : Under ρ s) (hi : Inv ν s) (hB : Bound ρ.log) {x y : Proc κ} (hx : x ∈ s.procs) (hy : y ∈ s.procs)
    {sid M M'} (hbx : x.batch = some (sid, M)) (hby : y.batch = some (sid, M')) : M = M' := by
  obtain ⟨o, h1, -⟩ := hi.joined x hx sid M hbx
  obtain ⟨o', h2, -⟩ := hi.joined y hy sid M' hby
  have := hB _ _ _ (log_sub hu h1) (log_sub hu h2)
  simp only [Datum.list.injEq] at this
  exact this.2.1

/-- The translated node is the process's own node. -/
theorem node_eq {s : State κ} {s' : Engine.State p} {ω : Coins p} (hrel : Rel ρ ω s s') (hu : Under ρ s) (hi : Inv ν s)
    (hB : Bound ρ.log) {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {sid M} (hb : x.batch = some (sid, M)) {V : Seen κ}
    (hV : x.seen = some V) (rest : View p) :
    Engine.node Γ H E ω s' (sid' ρ sid) x.party (view ρ V.head rest) = node Γ H E s x V.D rest := by
  have hxm : x ∈ s.procs := List.mem_of_getElem? hx
  obtain ⟨-, hjD, -, h, u, hfirst, hcases⟩ := hi.tested x hxm (sid, M) hb V hV
  obtain ⟨obj, hlist, -⟩ := hi.joined x hxm sid M hb
  have hlist' := log_sub hu hlist
  have hsize : Engine.size (sid' ρ sid) V.D = rows x.job M * (#V.D - p.f) := by unfold Engine.size; rw [rowsOf_eq_s hf hlist']
  rw [hf.view_eq sid V.D h u V.head rest (log_sub hu hfirst)]
  obtain ⟨n₀, hn₀⟩ := hf.listOf_eq _ _ _ _ _ hlist'
  obtain ⟨hxC, -, hsign, -⟩ := hi.honest n x hx
  have htape : (tape V.D fun i => pointsOf ω (members ρ sid) (fun i => (h i).map (header' ρ sid i)) i x.party) = tape V.D x.points := by
    funext u'
    refine Finset.sum_congr rfl fun i hi' => ?_
    congr 2
    have hc := hcases i
    rw [if_pos hi'] at hc
    obtain ⟨hMi, k, hk, hck⟩ := hc
    have hk : h i = some k := hk
    by_cases hiC : i ∈ p.C
    · rw [if_pos hiC] at hck
      simp only [pointsOf, hk, Option.map_some, Option.bind_some, header', if_pos hiC]
      obtain ⟨y, hy, hg⟩ := hu.2 n x hx
      obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hg
      have hby : y.batch = some (sid, M) := (hp4 (sid, M) hb).1
      obtain ⟨W, hW, hWD, hWh, -, hpts, -⟩ := hp5 V hV
      refine hf.accepted sid i k.digests x.party _ hiC hxC ⟨(y, n), hf.member_eq sid x.party n y hy (by rw [hp1]; rfl) (by simp [hby]),
        h, ⟨sid, W, u, by simp [hby], hW, by rw [hWD, hWh]; exact log_sub hu hfirst⟩, by simp [hk], ?_⟩
      show y.points i = x.points i
      rw [hpts]; simp [Proc.blank, hiC]
    · rw [if_neg hiC] at hck
      obtain ⟨y, hy, -⟩ := hck
      obtain ⟨hy1, hy2, hy3⟩ := member_idx hy
      simp only [pointsOf, hk, Option.map_some, Option.bind_some, header', if_neg hiC, hn₀, Option.elim_some]
      rw [hrel.points x hxm (sid, M) hb V hV i hi' hiC y hy]
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hMi
      obtain ⟨n', hn', y', hy', hy'h, -⟩ := (hf.members_eq _ _ _ _ _ hlist' i).2 hiC m hm
      have hyb : ∃ M', y.1.batch = some (sid, M') := by
        cases e : y.1.batch with
        | none => simp [e] at hy3
        | some b => exact ⟨b.2, by simp [e] at hy3; rw [← hy3]⟩
      obtain ⟨M', hM'⟩ := hyb
      have hMM := hellos_eq hu hi hB hxm (List.mem_of_getElem? hy1) hb hM'
      subst hMM
      have hyh : M i = some y.1.hello := by rw [← hy2]; exact hi.listed y.1 (List.mem_of_getElem? hy1) (sid, M) hM'
      obtain ⟨z, hz, hzg⟩ := hu.2 y.2 y.1 hy1
      have e1 : n' = y.2 := hf.hello_inj n' y.2 y' z hy' hz (by rw [hy'h, hzg.2.2.1]; simp [Proc.blank]; rw [← Option.some.inj (hm.symm.trans hyh)])
      simp [hn', e1]
  unfold Engine.node
  simp only [hsize]
  rw [sid'_eq hf hlist']
  simp only [node, hb, Option.elim_some, htape]
  cases hj : x.job with
  | keygen c => simp [task', Job.task, program]
  | sign c a w B =>
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hsign c a w B hj)
    have hkd : k ∈ s.disk := List.mem_of_find?_eq_some hk
    have hkn : k.name = a := (by simpa using List.find?_some hk : k.party = x.party ∧ k.name = a).2
    obtain ⟨y, -, -, -, -, -, -, -, W, -, -, hd⟩ := hi.disk k hkd
    rw [hkn] at hd
    have ha : ∃ sid V rho t, .datum (.name sid V rho t) a ∈ ρ.log := ⟨_, _, _, _, log_sub hu hd⟩
    have hs := stored_eq hf hrel hu hi x.party ha
    simp only [task', State.key, hj, Job.task]
    rw [hs, hk, hf.name_eq _ _ _ _ _ (log_sub hu hd)]
    simp [program]
end
end Gyre.Late
