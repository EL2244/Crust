import Gyre.Records.Late.Proof.Facts
/-! # The node of a process, in the late game and under the translation -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open Gyre.Reshare (rowsOf pointsOf)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem log_sub {ρ s : State κ} (h : Under ρ s) {e : Entry κ} (he : e ∈ s.log) : e ∈ ρ.log := h.1.subset he
theorem stored_spec_s {s : State κ} {i : Party p} {a : κ.Digest} {k : Share κ} (h : s.stored i a = some k) :
    k ∈ s.disk ∧ k.party = i ∧ k.line.name = a :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
/-- The share that a process with a named key holds. -/
theorem held_of {ν : Fin p.procs → κ.Digest} {s : State κ} (hi : Inv ν s) {x : Proc κ} (hx : x ∈ s.procs) {a : κ.Digest}
    (ha : x.job.name = some a) : ∃ k, s.stored x.party a = some k ∧ x.line = some k.line ∧ k.line.com = x.job.com := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  obtain ⟨-, -, h1, h2, -⟩ := hi.honest n x hn
  obtain ⟨l, hl, hc⟩ := h2 (by simp [ha])
  have hl : x.line = some l := hl
  rw [ha, Option.bind_some, hl] at h1
  obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h1.symm
  exact ⟨k, hk, by rw [hl, e], by rw [e, hc]⟩
/-- A node reads the disk alone. -/
theorem node_disk {ω : Coins p} {s t : Reshare.State p} (h : s.disk = t.disk) : Reshare.node Γ H E ω s = Reshare.node Γ H E ω t := by
  funext sid j V
  unfold Reshare.node Reshare.State.stored
  rw [h]
/-- Two tasks of one kind, key and counts give one program. -/
theorem program_congr (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) {a b : Name p} {w B : ℕ} (h : a.key = b.key) :
    program Γ H E n s1 τ (.sign a w B) = program Γ H E n s1 τ (.sign b w B) := by
  simp only [program, h]

section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hf : Facts F Γ H E ν ρ)
include hf

theorem sid'_eq {job : Job κ} {M : Hellos κ} {obj key sid} (h : .datum (.list job M obj key) sid ∈ ρ.log) :
    sid' ρ sid = (task' ρ job, members ρ sid) := by
  obtain ⟨n, hn⟩ := hf.listOf_eq job M obj key sid h
  simp [sid', hn]
theorem count_eq_s {job : Job κ} {M : Hellos κ} {obj key sid} (h : .datum (.list job M obj key) sid ∈ ρ.log) :
    #{i | (members ρ sid i).isSome} = count M := by
  unfold count
  congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
  exact (hf.members_eq job M obj key sid h i).1
theorem rowsOf_eq_s {job : Job κ} {M : Hellos κ} {obj key sid} (h : .datum (.list job M obj key) sid ∈ ρ.log) :
    rowsOf (sid' ρ sid) = rows job M := by
  rw [sid'_eq hf h]
  unfold rowsOf rows
  rw [count_eq_s hf h]; rfl
/-- The names that the disk holds are read alike in both games. -/
theorem stored_eq {s : State κ} {s' : Reshare.State p} {ω : Coins p} (hrel : Rel Γ H E ρ ω s s') (hu : Under ρ s)
    (j : Party p) {a : κ.Digest} (ha : ∃ l, ρ.Held l ∧ l.name = a) :
    s'.stored j (nameOf ρ a) = (s.stored j a).map (·.s1) := by
  obtain ⟨l, hl, rfl⟩ := ha
  unfold Reshare.State.stored State.stored
  rw [hrel.disk, List.find?_map, Option.map_map]
  congr 1
  refine List.find?_congr fun k hk => ?_
  simp only [Function.comp, decide_eq_decide]
  refine and_congr_right fun _ => ⟨fun e => ?_, fun e => by rw [← e, hf.name_eq _ (hu.held hk)]⟩
  rw [hf.name_eq _ hl] at e
  exact congrArg Line.name (hf.name_inj _ _ (hu.held hk) hl e)
theorem nameOf_held {s : State κ} (hu : Under ρ s) {i a k} (hk : s.stored i a = some k) : nameOf ρ a = name' ρ k.line := by
  rw [← (stored_spec_s hk).2.2, hf.name_eq _ (hu.held (stored_spec_s hk).1)]
/-- The translated task of a process runs in its committee. -/
theorem task'_com {s : State κ} (hu : Under ρ s) (hi : Inv ν s) {x : Proc κ} (hx : x ∈ s.procs) : (task' ρ x.job).com = x.job.com := by
  have key : ∀ a, x.job.name = some a → (nameOf ρ a).com = x.job.com := fun a ha => by
    obtain ⟨k, hk, -, hc⟩ := held_of hi hx ha
    rw [nameOf_held hf hu hk, name'_com, hc]
  cases hj : x.job with
  | keygen c => rfl
  | sign c a w B => rw [hj] at key; exact key a rfl
  | reshare c a => rw [hj] at key; exact key a rfl
/-- The translated task of a process has its program. -/
theorem task'_program {s : State κ} (hu : Under ρ s) (hi : Inv ν s) {x : Proc κ} (hx : x ∈ s.procs) (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) :
    program Γ H E n s1 τ (task' ρ x.job).kind = program Γ H E n s1 τ (x.job.kind (x.named.getD 0).1 (x.named.getD 0).2) := by
  cases hj : x.job with
  | keygen c => rfl
  | reshare c a => rfl
  | sign c a w B =>
    obtain ⟨k, hk, hl, -⟩ := held_of hi hx (a := a) (by rw [hj]; rfl)
    refine program_congr n s1 τ ?_
    rw [nameOf_held hf hu hk, name'_key]
    simp [Face.named, hl, Reshare.Name.key]
/-- The translated process holds the same share. -/
theorem share_eq {s : State κ} {s' : Reshare.State p} {ω : Coins p} (hrel : Rel Γ H E ρ ω s s') (hu : Under ρ s) (hi : Inv ν s)
    {x : Proc κ} (hx : x ∈ s.procs) : ((task' ρ x.job).name.bind (s'.stored x.party)).getD 0 = s.share x := by
  rw [task'_name, State.share]
  cases ha : x.job.name with
  | none => rfl
  | some a =>
    obtain ⟨k, hk, -⟩ := held_of hi hx ha
    rw [Option.map_some, Option.bind_some, Option.bind_some,
      stored_eq hf hrel hu x.party ⟨_, hu.held (stored_spec_s hk).1, (stored_spec_s hk).2.2⟩]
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
theorem batch_of_map {x : Proc κ} {sid : κ.Digest} (h : x.batch.map (·.1) = some sid) : ∃ M, x.batch = some (sid, M) := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨b.2, hb⟩
/-- Processes in one batch of the record have one job, list and key. -/
theorem batch_eq {ν : Fin p.procs → κ.Digest} {ρ : Record κ} {s : State κ} (hu : Under ρ s) (hi : Inv ν s) (hB : Bound ρ.log)
    {x y : Proc κ} (hx : x ∈ s.procs) (hy : y ∈ s.procs) {sid M M'} (hbx : x.batch = some (sid, M)) (hby : y.batch = some (sid, M')) :
    x.job = y.job ∧ M = M' ∧ x.named = y.named := by
  obtain ⟨o, h1, -⟩ := hi.joined x hx sid M hbx
  obtain ⟨o', h2, -⟩ := hi.joined y hy sid M' hby
  have := hB _ _ _ (log_sub hu h1) (log_sub hu h2)
  simp only [Datum.list.injEq] at this
  exact ⟨this.1, this.2.1, this.2.2.2⟩
/-- A process in the record's batch has the record's list. -/
theorem hellos_eq {ν : Fin p.procs → κ.Digest} {ρ : Record κ} {s : State κ} (hu : Under ρ s) (hi : Inv ν s) (hB : Bound ρ.log)
    {x y : Proc κ} (hx : x ∈ s.procs) (hy : y ∈ s.procs) {sid M M'} (hbx : x.batch = some (sid, M)) (hby : y.batch = some (sid, M')) :
    M = M' := (batch_eq hu hi hB hx hy hbx hby).2.1
/-- The dealers of a first transcript are members of the committee. -/
theorem dealers_sub_s {ν : Fin p.procs → κ.Digest} {s : State κ} (hi : Inv ν s) {x : Proc κ} (hx : x ∈ s.procs) {b} (hb : x.batch = some b)
    {V : Seen κ} (hV : x.seen = some V) : V.D ⊆ x.job.com.members := by
  intro i hiD
  obtain ⟨-, -, -, h, u, -, hc⟩ := hi.tested x hx b hb V hV
  have hc := hc i
  rw [if_pos hiD] at hc
  obtain ⟨obj, hl, -⟩ := hi.joined x hx b.1 b.2 hb
  exact (hi.lists _ _ _ _ _ hl).2.2.2.1 i hc.1

section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hf : Facts F Γ H E ν ρ)
include hf

/-- The translated node is the process's own node. -/
theorem node_eq {s : State κ} {s' : Reshare.State p} {ω : Coins p} (hrel : Rel Γ H E ρ ω s s') (hu : Under ρ s) (hi : Inv ν s)
    (hB : Bound ρ.log) {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {sid M} (hb : x.batch = some (sid, M)) {V : Seen κ}
    (hV : x.seen = some V) (rest : View p) :
    Reshare.node Γ H E ω s' (sid' ρ sid) x.party (view ρ V.head rest) = node Γ H E s x V.D rest := by
  have hxm : x ∈ s.procs := List.mem_of_getElem? hx
  obtain ⟨-, hjD, -, h, u, hfirst, hcases⟩ := hi.tested x hxm (sid, M) hb V hV
  obtain ⟨obj, hlist, -⟩ := hi.joined x hxm sid M hb
  have hlist' := log_sub hu hlist
  have hcom : (sid' ρ sid).1.com = x.job.com := by rw [sid'_eq hf hlist']; exact task'_com hf hu hi hxm
  have hsize : Reshare.size (sid' ρ sid) V.D = rows x.job M * (#V.D - x.job.com.f) := by
    unfold Reshare.size; rw [rowsOf_eq_s hf hlist', hcom]
  rw [hf.view_eq sid _ _ V.D h u V.head rest (log_sub hu hfirst)]
  obtain ⟨hxC, -⟩ := hi.honest n x hx
  have htape : (tape x.job.com V.D fun i => pointsOf ω (sid' ρ sid) (fun i => (h i).map (header' ρ sid i)) i x.party) =
      tape x.job.com V.D x.points := by
    funext u'
    refine Finset.sum_congr rfl fun i hi' => ?_
    congr 2
    have hc := hcases i
    rw [if_pos hi'] at hc
    obtain ⟨hMi, k, hk, hck⟩ := hc
    have hk : h i = some k := hk
    by_cases hiC : i ∈ p.C
    · simp only [pointsOf, hk, Option.map_some, Option.bind_some, header', if_pos hiC]
      obtain ⟨y, hy, hp1, hp2, -, -, hp4, hp5⟩ := hu.2.1 n x hx
      have hby : y.batch = some (sid, M) := (hp4 (sid, M) hb).1
      obtain ⟨W, hW, hWD, hWh, -, hpts, -⟩ := hp5 V hV
      refine hf.accepted sid i k.digests x.party _ hiC hxC ⟨(y, n), hf.member_eq sid x.party n y hy (by rw [hp1]; rfl) (by simp [hby]),
        h, ⟨(sid, M), W, u, hby, hW, by rw [hWD, hWh, hp2]; exact log_sub hu hfirst⟩, by simp [hk], ?_⟩
      show y.points i = x.points i
      rw [hpts]; simp [Proc.blank, hiC]
    · rw [if_neg hiC] at hck
      obtain ⟨y, hy, -⟩ := hck
      obtain ⟨hy1, hy2, hy3⟩ := member_idx hy
      simp only [pointsOf, hk, Option.map_some, Option.bind_some, header', if_neg hiC, hcom, rowsOf_eq_s hf hlist']
      rw [hrel.points x hxm (sid, M) hb V hV i hi' hiC y hy]
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hMi
      obtain ⟨n', hn', y', hy', hy'h, -⟩ := (hf.members_eq _ _ _ _ _ hlist' i).2 hiC m hm
      obtain ⟨M', hM'⟩ := batch_of_map hy3
      have hMM := hellos_eq hu hi hB hxm (List.mem_of_getElem? hy1) hb hM'
      subst hMM
      have hyh : M i = some y.1.hello := by rw [← hy2]; exact hi.listed y.1 (List.mem_of_getElem? hy1) (sid, M) hM'
      obtain ⟨z, hz, hzg⟩ := hu.2.1 y.2 y.1 hy1
      have e1 : n' = y.2 := hf.hello_inj n' y.2 y' z hy' hz (by
        rw [hy'h, hzg.2.2.2.1]; exact Option.some.inj (hm.symm.trans hyh))
      have e2 : (sid' ρ sid).2 i = some y.2 := by rw [← e1, ← hn']; rfl
      simp [e2]
  unfold Reshare.node
  simp only [hsize, hcom, htape]
  rw [sid'_eq hf hlist']
  simp only [node, hb, Option.elim_some]
  rw [share_eq hf hrel hu hi hxm, task'_program hf hu hi hxm]
end
end Gyre.Records.Late
