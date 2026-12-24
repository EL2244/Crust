import MoulinHelped.Proof.KeyConsistency.StepWorldStay
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup}
namespace Key.SW

theorem lookup_zip_om (x : Output) (f : ℕ → Party G → OutputShares) (hf : ∀ i j, f i j x = 0) (j : Party G) (I : SessionId G) :
    ∀ (l : List (SessionId G × (Party G → OutputShares))) (k : ℕ),
      (((l.zipIdx k).map fun y => (y.1.1, y.1.2 + f y.2)).lookup I).getD 0 j x = ((l.lookup I).getD 0 j x)
  | [], _ => rfl
  | y :: l, k => by
    simp only [List.zipIdx_cons, List.map_cons, List.lookup]
    split
    · simp [hf]
    · exact lookup_zip_om x f hf j I l (k + 1)
theorem shift_om (z : Upst G) (n : ℕ → Omega) {x : Output} (hx : x ≠ .seedCoin) (no : ℕ) (j : Party G) : z.shift n no j x = 0 := by
  unfold Upst.shift
  rcases z.1.committed[no]? with _ | ⟨⟨t, nn, dd⟩, v⟩
  · rfl
  · cases t <;> (try split_ifs) <;> simp [Pi.single_apply, hx]
theorem keepAt_plant (z : Upst G) (n : ℕ → Omega) (d : Transcript G) (j : Party G) {x : Output} (hx : x ≠ .seedCoin) :
    (z.plant n).1.keepAt d j x = z.1.keepAt d j x := by
  cases hI : d.sid with
  | none => simp [World.keepAt, Upst.plant, hI]; rfl
  | some I =>
    simp only [World.keepAt, Upst.plant, hI, Option.bind_some]
    cases (List.find? _ z.1.runs).bind (·.result) with
    | none => rfl
    | some κ =>
      simp only [Option.elim_some, Pi.add_apply]
      rw [lookup_zip_om x (fun i j => z.shift n i j) (fun i j => shift_om z n hx i j) j I z.1.committed 0]
      rfl

theorem idxOf_lt {α : Type} [BEq α] (l : List α) (a : α) (n : ℕ) (h : l.idxOf? a = some n) : n < l.length := by
  unfold List.idxOf? at h
  exact (List.findIdx?_eq_some_iff_findIdx_eq.1 h).1
theorem not_mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} (h : l.lookup a = none) :
    a ∉ l.map (·.1) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.lookup] at h
    split at h
    · cases h
    · rename_i hne
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => by simp [e] at hne, ih h⟩

theorem least_sub (s : Finset (Party G)) (f : ℕ) : (((s \ G.corrupt).sort (· ≤ ·)).take (f + 1)).toFinset ⊆ s \ G.corrupt :=
  fun j hj => (Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
theorem total_eq_of {s : Finset (Party G)} {f : ℕ} {v v' : Party G → OutputShares} {x : Output} (h : ∀ j ∈ s \ G.corrupt, v j x = v' j x) :
    secretOf s f v x = secretOf s f v' x := by
  simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j hj => by rw [h j (least_sub s f hj)]
theorem total_addZ (ok : G.Ok) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) {v v' : Party G → OutputShares} {x : Output} {e : Vals}
    (h : ∀ j ∈ G.members ρ \ G.corrupt, v' j x = v j x + vanishing ρ j • e) :
    secretOf (G.members ρ) (G.f ρ) v' x = secretOf (G.members ρ) (G.f ρ) v x + e := by
  set S := (((G.members ρ \ G.corrupt).sort (· ≤ ·)).take (G.f ρ + 1)).toFinset with hSdef
  have hS : S ⊆ G.members ρ := fun j hj => (Finset.mem_sdiff.1 (least_sub _ _ hj)).1
  have hcard : G.f ρ + 1 ≤ #S := by
    have fb := f_bounds ok ht rfl
    have cl := corrupt_le ok ht
    simp only [Task.f, Task.committee, Task.parties] at fb cl
    have hsd : G.f ρ + 1 ≤ #(G.members ρ \ G.corrupt) := by
      have := Finset.card_sdiff_add_card_inter (G.members ρ) G.corrupt
      omega
    rw [hSdef, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
      List.length_take, Finset.length_sort]
    omega
  have hz : through G.point S (fun j => vanishing ρ j) 0 = 1 := by
    have := through_deg (x := G.point) ((point_injOn ok ρ).mono hS) (fun a _ => (point_le ok a).2) hcard (zAt_deg ok ρ) 0
    simpa [Z_eq, zAt_zero] using this
  simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply] at hz ⊢
  rw [← hSdef, Finset.sum_congr rfl fun j hj => by rw [h j (least_sub _ _ hj), smul_add], Finset.sum_add_distrib]
  congr 1
  simp only [smul_smul, ← Finset.sum_smul]
  simp only [smul_eq_mul] at hz
  rw [hz, one_smul]

theorem find_kept (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {W : World G} (hW : W.Sane Task.plan) {d : Transcript G}
    {κ : PrepResult G} (hd : d.sid.isSome) (hx : ∃ x ∈ W.runs, x.transcript.sid = d.sid ∧ x.result = some κ) :
    (W.runs.find? fun b => b.transcript.sid = d.sid ∧ b.result.isSome).bind (·.result) = some κ := by
  obtain ⟨x, hx, hxr, hxk⟩ := hx
  cases e : W.runs.find? fun b => b.transcript.sid = d.sid ∧ b.result.isSome with
  | none =>
    have := List.find?_eq_none.1 e x hx
    simp [hxr, hxk] at this
  | some y =>
    have hy := List.find?_some e
    have hym := List.mem_of_find?_eq_some e
    simp only [decide_eq_true_eq] at hy
    obtain ⟨κy, hκy⟩ := Option.isSome_iff_exists.1 hy.2
    simp only [Option.bind_some, hκy]
    rw [kept_same passed planned ok hW hym hx (hy.1.trans hxr.symm) (by rw [hy.1]; exact hd) hκy hxk]

theorem index_below {w2 : World G} {a : PrepRun G} {I : SessionId G} {v : Party G → OutputShares}
    (hW : ({ w2 with committed := w2.committed ++ [(I, v)] } : World G).Sane Task.plan) (ha : a ∈ w2.runs)
    (hr : a.transcript.sid = some I) : ∃ n ∈ w2.index a.transcript, n < G.maxRuns := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have hne : a.transcript.past ≠ [] := Transcript.rid_isSome.1 (by rw [hr]; rfl)
  have hi := ((hW.runs c a hc).mate hne).2
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hi
  refine ⟨n, hn, ?_⟩
  have hlt : n < w2.tables.length := by
    simp only [World.index, hr, Option.bind_some] at hn
    simpa using idxOf_lt _ _ _ hn
  have hc1 := hW.count.1
  have hc2 := hW.count.2.1
  have hc3 := List.countP_le_length (p := fun b : PrepRun G => decide (b.transcript.past ≠ [])) (l := w2.runs)
  simp only at hc1 hc2
  omega

theorem tots_new (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {w2 : World G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
    {aim : OutputShares} {π : Table G} (hW : ({ w2 with committed := w2.committed ++ [(I, w2.added a κ aim π)] } : World G).Sane Task.plan)
    (ha : a ∈ w2.runs) (hk : a.result = some κ) (hr : a.transcript.sid = some I) (hl : w2.committed.lookup I = none) {ρ : ℕ}
    (hρ : a.transcript.task = .keygen ρ) {d : Transcript G} (hd : d.sid = some I) {x : Output} (hx : x ≠ .pad) :
    ({ w2 with committed := w2.committed ++ [(I, w2.added a κ aim π)] } : World G).tots d x = aim x := by
  set W : World G := { w2 with committed := w2.committed ++ [(I, w2.added a κ aim π)] } with hWdef
  have hdt : d.task = a.transcript.task := by rw [← rid_task hd, rid_task hr]
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  have htok : (Task.keygen ρ : Task G).Ok := hρ ▸ (hW.runs c a hc).task.1
  have hfind := find_kept passed planned ok hW (d := d) (by rw [hd]; rfl) ⟨a, ha, hr.trans hd.symm, hk⟩
  have hlk : W.committed.lookup I = some (w2.added a κ aim π) := by
    show (w2.committed ++ [(I, w2.added a κ aim π)]).lookup I = _
    rw [lookup_append_right _ _ (not_mem_of_lookup hl)]
    simp [List.lookup]
  have hkeep : ∀ j, W.keepAt d j x = κ.out j (W.holds d j) x + vanishing ρ j • (aim x - w2.secrets a κ x) := by
    intro j
    unfold World.keepAt
    rw [hfind]
    simp only [Option.elim_some, hd, Option.bind_some, hlk, Option.getD_some, Pi.add_apply, World.added, shiftTo, hρ,
      Task.committee, Pi.single_apply, hx, if_false, add_zero]
  show secretOf d.task.parties d.task.f (W.keepAt d) x = aim x
  rw [hdt, hρ]
  simp only [Task.parties, Task.f, Task.committee]
  rw [total_addZ ok htok (v := fun j => κ.out j (W.holds d j)) fun j _ => hkeep j]
  have htot : secretOf (G.members ρ) (G.f ρ) (fun j => κ.out j (W.holds d j)) x = w2.secrets a κ x := by
    simp only [World.secrets, hρ, Task.receivers, Task.parties, Task.f, Task.committee, ne_eq, not_true_eq_false, and_false, if_false]
    refine total_eq_of fun j hj => ?_
    have hj' : j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt := by
      rw [hρ]; simpa [Task.parties, Task.receivers] using hj
    obtain ⟨b, hb, -⟩ := passed G Task.plan W ok (planned G ok) hW a ha κ hk j hj'
    have hm : W.peerRun d j = some b := by
      rw [show W.peerRun d j = W.peerRun a.transcript j from ?_]; exact hb
      unfold World.peerRun; rw [hd, hr]
    have hm2 : w2.peerRun a.transcript j = some b := hb
    simp only [World.holds, hm, hm2, Option.elim_some]
    rfl
  rw [htot]
  abel
end Key.SW
end MoulinHelped
