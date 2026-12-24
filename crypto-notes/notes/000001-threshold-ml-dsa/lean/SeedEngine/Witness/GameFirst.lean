import SeedEngine.Witness.GameTools
import SeedEngine.Statement.Honest
import Common.Tools.Calls
/-! # Controls in the game: the first round of a batch

An environment names the known streams, lets all honest holders form one name, and reads their messages of the first round. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
variable {G : Setting} [G.Chosen]

/-- The listed holders draw salts. -/
def draws : List G.H → Prog G.Call (Call.Ans G) (G.H → G.Dg)
  | [] => pure fun _ => Classical.arbitrary _
  | j :: l => call (Call.draw j) >>= fun a : Option G.Dg => draws l >>= fun ν => pure (update ν j (a.getD (Classical.arbitrary _)))

/-- They start, and the result holds their MACs. -/
def starts (x : G.Name) (priv : G.Priv) : List G.H → Prog G.Call (Call.Ans G) (G.H → G.H → G.Mac)
  | [] => pure 0
  | j :: l => call (Call.start j x priv) >>= fun a : Option (G.Dg × (G.H → G.Mac)) => starts x priv l >>= fun m =>
      pure (update m j ((a.map Prod.snd).getD 0))

/-- They get the replies to Join, and the result holds their messages. -/
def joins (y : G.H → G.Mac) (e : G.Entry) : List G.H → Prog G.Call (Call.Ans G) (G.H → G.Msg)
  | [] => pure 0
  | j :: l => call (Call.join j 1 (y j) fun _ => e) >>= fun a : G.Sent => joins y e l >>= fun m => pure (update m j a.msg)

/-- The messages of the first round. -/
def firstRound (k : G.Table) (name : (G.H → G.Dg) → G.Name) (priv : G.Priv) (e : G.Entry) (l : List G.H) :
    Prog G.Call (Call.Ans G) (G.H → G.Msg) :=
  call (Call.fix fun _ => k) >>= fun _ => draws l >>= fun ν => call (Call.hash (.name (name ν))) >>= fun _ =>
    starts (name ν) priv l >>= fun m => joins (fun i => ∑ j ∈ univ.erase i, m j i) e l

theorem firstRound_calls {o : G.Call → Bool} {n : ℕ} (h : ∀ c, (∀ i n, c ≠ .result i n) → (o c).toNat ≤ n) (k name priv e l) :
    (firstRound k name priv e l).Calls o ((3 * l.length + 2) * n) := by
  have one (c : G.Call) (hc : ∀ i n, c ≠ .result i n) : (call c : Prog G.Call (Call.Ans G) _).Calls o n := (Prog.Calls.call c).mono (h c hc)
  have a (l : List G.H) : (draws l).Calls o (l.length * n) := by
    induction l with
    | nil => trivial
    | cons j l ih => exact .bind_le (one _ nofun) (fun _ => .bind (b := 0) ih fun _ => trivial) (by simp [add_mul, add_comm])
  have b (x) (l : List G.H) : (starts x priv l).Calls o (l.length * n) := by
    induction l with
    | nil => trivial
    | cons j l ih => exact .bind_le (one _ nofun) (fun _ => .bind (b := 0) ih fun _ => trivial) (by simp [add_mul, add_comm])
  have c (y) (l : List G.H) : (joins y e l).Calls o (l.length * n) := by
    induction l with
    | nil => trivial
    | cons j l ih => exact .bind_le (one _ nofun) (fun _ => .bind (b := 0) ih fun _ => trivial) (by simp [add_mul, add_comm])
  exact .bind_le (one _ nofun) (fun _ => .bind (a l) fun _ => .bind (one _ nofun) fun _ => .bind (b _ l) fun _ => c _ l) (by ring_nf; rfl)

/-- A run with no carried wire that has just formed its name. -/
def fresh (y : G.Request) (priv : G.Priv) (las : G.Lass) (rid : G.Dg) : G.Live :=
  ⟨y, priv, fun _ _ => none, 0, las, ⟨rid, []⟩, 0, fun _ => none⟩

variable {F : G.Dg → G.Table → G.Table} {X : G.Profile}

theorem relabel_none {c s} (h : runOf s c = none) : relabel F X c s = engine X c s := by simp only [relabel, h]

theorem draws_run {l : List G.H} (nd : l.Nodup) (hl : ∀ j ∈ l, j ∉ G.corrupt) {s : G.Real} (hk : s.known.isSome) (T : Tb G) :
    Runs (relabel F X) (draws l) s T fun ν s' T' => T' = T ∧ s'.hid = s.hid ∧ s'.known = s.known ∧ s'.store = s.store ∧
      (∀ j ∈ l, s'.salt j = some (ν j) ∧ s'.count j = s.count j + 1 ∧ s'.stood j = s.store) ∧
      ∀ j ∉ l, s'.salt j = s.salt j ∧ s'.count j = s.count j ∧ s'.stood j = s.stood j := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, nofun, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | cons j l ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    refine runs_call.2 ?_
    rw [relabel_none rfl]
    refine ends_draw (hl j (by simp)) hk fun a => Runs.bind ((ih nd (fun i hi => hl i (by simp [hi])) (by exact hk)).mono ?_)
    rintro ν s' T' ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩
    refine ⟨a₁, a₂, a₃, a₄, fun i hi => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · simpa using a₆ i hj
      · have ne : i ≠ j := fun e => hj (e ▸ hi)
        simpa [ne] using a₅ i hi
    · obtain ⟨ne, hi⟩ := not_or.1 (mt List.mem_cons.2 hi)
      simpa [ne] using a₆ i hi

theorem starts_run {x priv y rid} (hx : X.parse x = some y) (reads : ∀ s c, y.prog.reads s c = none) {l : List G.H} (nd : l.Nodup)
    {s : G.Real} {T : Tb G} (hT : T (.name x) = some rid) (hl : ∀ j ∈ l, j ∈ y.prog.targets ∧ s.salt j = some (y.salt j) ∧
      y.prog.allowed j priv ∧ (∀ k n, y.prog.needs k n → (s.stood j k n).isSome) ∧ s.count j = 1) :
    Runs (relabel F X) (starts x priv l) s T fun m s' _ => s'.table = s.table ∧
      (∀ j ∈ l, s'.runs j 1 = .joining (fresh y priv (s.store.at (some j)) rid) ∧
        m j = fun v => if v ∈ y.prog.targets ∧ v ≠ j then (s.table y.prog).join rid j v else 0) ∧
      ∀ j ∉ l, s'.runs j = s.runs j ∧ m j = 0 := by
  induction l generalizing s T with
  | nil => exact ⟨rfl, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons j l ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hl j (by simp)
    have ne (i) (hi : i ∈ l) : i ≠ j := fun e => hj (e ▸ hi)
    refine runs_call.2 ?_
    rw [relabel_none rfl]
    refine ends_start hx ⟨b₁, b₂, b₃, b₄, by simp [reads], by simp [reads]⟩ fun r T' k g => ?_
    obtain rfl := g.eq hT k
    refine Runs.bind ((ih nd k fun i hi => by simpa [ne i hi] using hl i (by simp [hi])).mono ?_)
    rintro m s' - ⟨a₁, a₂, a₃⟩
    refine ⟨a₁, fun i hi => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · refine ⟨?_, by simp⟩
        rw [(a₃ i hj).1]
        simp [put, b₅, opening, fresh, reads]
        rfl
      · rw [update_of_ne (ne i hi)]
        exact a₂ i hi
    · obtain ⟨ne, hi⟩ := not_or.1 (mt List.mem_cons.2 hi)
      simpa [ne, put] using a₃ i hi

theorem joins_run {y e} {L : G.H → G.Live} {l : List G.H} (nd : l.Nodup) {s : G.Real} (T : Tb G)
    (hl : ∀ j ∈ l, s.runs j 1 = .joining (L j) ∧ (L j).req.prog.dealers = ∅ ∧ (L j).view.len < (L j).req.prog.last ∧
      y j = ∑ i ∈ (L j).req.prog.targets.erase j, (F (L j).view.rid (s.table (L j).req.prog)).join (L j).view.rid i j) :
    Runs (relabel F X) (joins y e l) s T fun m _ _ =>
      ∀ j ∈ l, m j = (L j).message (F (L j).view.rid (s.table (L j).req.prog)) j e 0 := by
  induction l generalizing s with
  | nil => exact nofun
  | cons j l ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hl j (by simp)
    have ne (i) (hi : i ∈ l) : i ≠ j := fun e => hj (e ▸ hi)
    refine runs_call.2 (ends_relabel (L := L j) (by simp only [runOf, b₁]) (ends_join b₁ b₂ ?_ ?_))
    · simp only [b₄, Real.table, Option.getD_some, mix_self]
    · simp only [Real.table, Option.getD_some, mix_self, sending, if_pos b₃]
      refine Runs.bind ((ih nd fun i hi => by simpa [put, ne i hi, Real.table] using hl i (by simp [hi])).mono fun m _ _ a i hi => ?_)
      rcases List.mem_cons.1 hi with rfl | hi
      · exact update_self ..
      · exact (update_of_ne (ne i hi) ..).trans (a i hi)

/-- All honest holders send their first messages on one name, on the streams that the variant reads. -/
theorem firstRound_run {k name priv e P src} {l : List G.H} (nd : l.Nodup) (hl : ∀ j, j ∈ l ↔ j ∉ G.corrupt)
    (hx : ∀ ν, X.parse (name ν) = some ⟨P, ν, src⟩) (all : P.targets = univ) (reads : ∀ s c, P.reads s c = none)
    (allowed : ∀ j, P.allowed j priv) (dealers : P.dealers = ∅) (last : 0 < P.last) (hk : k.join = 0)
    (hF : ∀ r u, (F r u).join = u.join) (t : G.Table) (σ : G.Store) (needs : ∀ s n, P.needs s n → (σ s n).isSome) (T : Tb G) :
    Runs (relabel F X) (firstRound k name priv e l) { begin t with store := σ } T fun m _ _ => ∃ ν rid, ∀ j ∈ l,
      m j = (fresh ⟨P, ν, src⟩ priv (σ.at (some j)) rid).message (F rid (t.mix k)) j e 0 := by
  refine runs_call.2 ?_
  rw [relabel_none rfl]
  refine ends_fix (Runs.bind ((draws_run nd (fun j => (hl j).1) rfl T).mono ?_))
  rintro ν s _ ⟨rfl, a₁, a₂, a₃, a₄, -⟩
  have tb (Q) : s.table Q = t.mix k := by rw [Real.table, a₁, a₂]; rfl
  refine runs_call.2 ?_
  rw [relabel_none rfl]
  intro rid T₁ hT _
  refine Runs.bind ((starts_run (hx ν) reads nd hT fun j hj => ⟨all ▸ mem_univ j, (a₄ j hj).1, allowed j,
    fun c n h => by rw [(a₄ j hj).2.2]; exact needs c n h, (a₄ j hj).2.1⟩).mono ?_)
  rintro m s' T₂ ⟨b₁, b₂, b₃⟩
  refine (joins_run (L := fun j => fresh ⟨P, ν, src⟩ priv (σ.at (some j)) rid) nd T₂ fun j hj =>
    ⟨by rw [(b₂ j hj).1, a₃], dealers, last, ?_⟩).mono fun m _ _ h => ⟨ν, rid, fun j hj => by rw [h j hj, b₁, tb]; rfl⟩
  rw [hF, b₁]
  refine sum_congr (by rw [← all]; rfl) fun i hi => ?_
  by_cases c : i ∈ l
  · rw [(b₂ i c).2]
    exact if_pos ⟨all ▸ mem_univ j, (ne_of_mem_erase hi).symm⟩
  · rw [(b₃ i c).2, tb]
    refine (if_neg fun q => c ((hl i).2 (q i (by simp)))).trans (by rw [hk]; rfl) |>.symm

end SeedEngine.Witness
