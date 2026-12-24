import Refine.MoulinMajorityFull.Proof.ClaimKeepsOwners
import Refine.MoulinMajorityFull.Proof.ClaimSideRelay
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup}

def ProcOwnersS (p : Proc G) : Prop := ProcOwners p ∧ ∀ e ∈ p.runs, e.1 ≤ p.started ∧ e.2.owner ≤ p.started
def OwnersS (s : St G) : Prop := ∀ h p, s.procs h = some p → ProcOwnersS p

theorem OwnersS.apart {s : St G} (hs : OwnersS s) : OwnersApart s := fun h p hp => (hs h p hp).1
theorem OwnersS.put {s : St G} (hs : OwnersS s) {h : Party G} {p : Proc G} (hp : ProcOwnersS p) : OwnersS (s.put h p) := by
  intro h' p' hp'
  by_cases e : h' = h
  · subst e
    have : p' = p := by simpa [St.put] using hp'.symm
    subst this; exact hp
  · exact hs h' p' (by simpa [St.put, update_of_ne e] using hp')
theorem OwnersS.procs {s s' : St G} (hs : OwnersS s) (e : s'.procs = s.procs) : OwnersS s' := fun h p hp => hs h p (e ▸ hp)

theorem lookup_drop'_eq {ν : Type} (l : List (ℕ × ν)) (o b : ℕ) :
    (drop' l o).lookup b = if b = o then none else l.lookup b := by
  induction l with
  | nil => simp [drop']
  | cons x l ih =>
    obtain ⟨a, w⟩ := x
    unfold drop' at ih ⊢
    by_cases ha : a = o
    · subst ha
      rw [List.filter_cons_of_neg (by simp), ih]
      by_cases hb : b = a
      · simp [hb]
      · have hba : (b == a) = false := by simp [hb]
        simp [hb, List.lookup, hba]
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      by_cases hb : b = a
      · subst hb; simp [List.lookup, ha]
      · have hba : (b == a) = false := by simp [hb]
        simp only [List.lookup, hba]
        exact ih
theorem lookup_drop'_sub {ν : Type} {l : List (ℕ × ν)} {o b : ℕ} {v : ν} (e : (drop' l o).lookup b = some v) :
    l.lookup b = some v := by
  rw [lookup_drop'_eq] at e
  split_ifs at e
  exact e

theorem ProcOwnersS.sub {p p' : Proc G} (hp : ProcOwnersS p) (hr : ∀ e ∈ p'.runs, e ∈ p.runs)
    (hrd : ∀ b rd, p'.ready.lookup b = some rd → p.ready.lookup b = some rd) (hst : p'.started = p.started) :
    ProcOwnersS p' :=
  ⟨hp.1.sub hr hrd hst.ge, fun e he => by rw [hst]; exact hp.2 e (hr e he)⟩
theorem ProcOwnersS.dropOwner {p : Proc G} (hp : ProcOwnersS p) (o : ℕ) : ProcOwnersS (p.dropOwner o) :=
  hp.sub (fun e he => (List.mem_filter.1 he).1) (fun b rd e => lookup_drop'_sub e) rfl
theorem ProcOwnersS.dropRun {p : Proc G} (hp : ProcOwnersS p) (n : ℕ) : ProcOwnersS { p with runs := drop' p.runs n } :=
  hp.sub (fun e he => (List.mem_filter.1 he).1) (fun b rd e => e) rfl
theorem ProcOwnersS.dead {p : Proc G} : ProcOwnersS ({ p with dead := true, runs := [], ready := [] } : Proc G) :=
  ⟨ProcOwners.empty rfl rfl, fun e he => by simp at he⟩
theorem ProcOwnersS.reply {p : Proc G} (hp : ProcOwnersS p) {n0 : ℕ} {r0 r' : RunOf G} (hmem : (n0, r0) ∈ p.runs)
    (hk : r'.kind = r0.kind) (ho : r'.owner = r0.owner) : ProcOwnersS { p with runs := assoc p.runs n0 r' } := by
  refine ⟨hp.1.reply hmem hk ho rfl rfl rfl, fun e he => ?_⟩
  unfold assoc at he
  rcases List.mem_cons.1 he with rfl | he
  · have := hp.2 _ hmem; exact ⟨this.1, by rw [ho]; exact this.2⟩
  · exact hp.2 e (List.mem_filter.1 he).1
theorem ProcOwnersS.ready {p : Proc G} (hp : ProcOwnersS p) {n0 : ℕ} {r0 : RunOf G} (hmem : (n0, r0) ∈ p.runs)
    (rd : ReadyOf G) : ProcOwnersS { p with runs := drop' p.runs n0, ready := (n0, rd) :: p.ready } :=
  ⟨hp.1.ready (fun e he => (hp.2 e he).1) hmem rd rfl rfl rfl, fun e he => hp.2 e (List.mem_filter.1 he).1⟩

def WordedR (p : Proc G) (y : Bool × Proc G) : Prop :=
  y.2.ready = p.ready ∧ y.2.started = p.started ∧ ∀ e ∈ y.2.runs, e ∈ p.runs
theorem wordedR_same {p : Proc G} (b : Bool) : WordedR p (b, p) := ⟨rfl, rfl, fun _ a => a⟩
theorem wordedR_back {p : Proc G} (b : Bool) (marks : Bytes → Prop) : WordedR p (b, p.takeBack marks) :=
  ⟨rfl, rfl, fun _ a => (List.mem_filter.1 a).1⟩
theorem passing_endsR {p : Proc G} {f : Proc G → Dn G (Proc G)} (hf : Leafs (fun p' => WordedR p (true, p')) (f p))
    (r : Option Unit) : Leafs (WordedR p) (passing p f r) := by
  unfold passing
  split_ifs
  · exact hf.map fun _ a => a
  · exact leafs_pure (wordedR_same _)
theorem reshare_endsR {p : Proc G} {h : Party G} (k : Kit G) (joins : Bool) (d new : Bytes) (n : ℕ) :
    Leafs (WordedR p) (p.reshare k h joins d new n) := by
  unfold Proc.reshare
  refine leafs_bind fun y => ?_
  split
  · refine leafs_bind fun _ => ?_
    split_ifs
    all_goals first
      | exact leafs_pure (wordedR_same _)
      | exact leafs_bind fun r => passing_endsR (leafs_map fun _ => ⟨rfl, rfl, fun _ a => a⟩) r
  · exact leafs_pure (wordedR_same _)
theorem word_endsR {p : Proc G} {h : Party G} (k : Kit G) (f : Fault) (x : Public) : Leafs (WordedR p) (p.word k h f x) := by
  cases x with
  | approveKey =>
    simp only [Proc.word]; split_ifs
    · exact leafs_pure (wordedR_same _)
    · refine leafs_bind fun r => passing_endsR ?_ r
      exact leafs_pure ⟨rfl, rfl, fun _ a => a⟩
  | approve d c m =>
    simp only [Proc.word]
    refine leafs_bind fun _ => ?_
    split_ifs
    · unfold Proc.approve
      refine leafs_bind fun y => ?_
      split
      · refine leafs_bind fun r => passing_endsR ?_ r
        exact leafs_bind fun _ => leafs_pure ⟨rfl, rfl, fun _ a => a⟩
      · exact leafs_pure (wordedR_same _)
    · exact leafs_pure (wordedR_same _)
  | vouch rb =>
    simp only [Proc.word]
    by_cases mk : f.confirms = true
    swap; · rw [if_neg mk]; exact leafs_pure (wordedR_same _)
    rw [if_pos mk]
    unfold Proc.vouch
    split
    · split_ifs
      · refine leafs_bind fun r => passing_endsR ?_ r
        exact leafs_bind fun _ => leafs_bind fun _ => leafs_pure ⟨rfl, rfl, fun _ a => a⟩
      · exact leafs_pure (wordedR_same _)
    · exact leafs_pure (wordedR_same _)
  | withdraw c m =>
    simp only [Proc.word]; split_ifs
    · exact leafs_bind fun _ => leafs_map fun _ => wordedR_back _ _
    · exact leafs_pure (wordedR_same _)
  | withdrawVouch rb => exact leafs_bind fun _ => leafs_bind fun _ => leafs_bind fun _ => leafs_pure (wordedR_back _ _)
  | withdrawVouches => exact leafs_map fun _ => wordedR_back _ _
  | approveResharing d new n => exact leafs_bind fun _ => reshare_endsR k false d new n
  | approveJoining d new n =>
    simp only [Proc.word]
    refine leafs_bind fun _ => ?_
    split_ifs
    · exact leafs_pure (wordedR_same _)
    · exact reshare_endsR k true d new n
  | _ => exact leafs_pure (wordedR_same _)
theorem ProcOwnersS.worded {p : Proc G} (hp : ProcOwnersS p) {y : Bool × Proc G} (a : WordedR p y) : ProcOwnersS y.2 :=
  hp.sub a.2.2 (fun b rd e => by rwa [a.1] at e) a.2.1

theorem readTask_kind' {dd : Bytes} {x : TaskOf} (hx : readTask dd = some x) : x.kind = 1 ∨ x.kind = 2 ∨ x.kind = 3 ∨ x.kind = 4 := by
  unfold readTask at hx
  obtain ⟨q, -, hq⟩ := Option.bind_eq_some_iff.1 hx
  split at hq
  · split_ifs at hq with hk
    all_goals first | (cases hq; done) | (cases hq; simpa using hk)
  · cases hq
theorem spend_fields (p : Proc G) (new : Bool) (x : TaskOf) :
    (p.spend new x).ready = p.ready ∧ (p.spend new x).runs = p.runs ∧ (p.spend new x).started = p.started := by
  unfold Proc.spend; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem start_owners {flt : Fault} {s : St G} {h : Party G} {p : Proc G} (hs : OwnersS s) (hp : ProcOwnersS p) (c : ℕ) (new : Bool)
    (d : Bytes) : Leafs (fun a => OwnersS a.2) (s.start h p flt c new d) := by
  unfold St.start
  split
  · next x j e1 e2 =>
    by_cases a : (p.Approves new x ∧ s.Free h flt new x) ∧ (x.kind = 2 → ∃ t ∈ s.batchTask d, Carried' t) ∧
        (x.kind = 4 → ∃ t ∈ s.batchTask d, CarriedPacked t) ∧ (x.kind = 4 → PackFits (G := G) s.committees ((decodeParts d).getD []))
    · rw [if_pos a]
      refine leafs_bind fun _ => leafs_bind fun y => ?_
      cases y with
      | none => exact leafs_pure hs
      | some m =>
        obtain ⟨sr, sru, sst⟩ := spend_fields p new x
        refine leafs_pure ?_
        refine OwnersS.procs (hs.put (h := h) ?_) rfl
        refine ⟨hp.1.start (fun e he => (hp.2 e he).2) ?_ rfl rfl sr rfl, fun e he => ?_⟩
        · show (if new then 4 else if x.kind = 4 then 2 else x.kind) ≠ 5
          cases new
          · rcases readTask_kind' e1 with e | e | e | e <;> simp [e]
          · simp
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨le_rfl, le_rfl⟩
        · have := hp.2 e he; exact ⟨by show _ ≤ p.started + 1; omega, by show _ ≤ p.started + 1; omega⟩
    · rw [if_neg a]; exact leafs_pure hs
  · exact leafs_pure hs

theorem online_owners {s : St G} {h : Party G} {p : Proc G} (hs : OwnersS s) (hp : ProcOwnersS p) (c : ℕ) (b : Handle)
    (o : Bytes) : Leafs (fun a => OwnersS a.2) (s.sign h p c b o) := by
  unfold St.sign
  split
  · next rd rid ts m e1 e2 =>
    have hb : p.ready.lookup b.2 = some rd := by split_ifs at e1; exact e1
    have hble := (hp.1.2.2 b.2 rd hb).1
    refine leafs_bind fun _ => ?_
    by_cases a : rd.sid = rid ∧ (rd.named, m) ∈ p.approved
    · rw [if_pos a]
      refine leafs_bind fun _ => leafs_bind fun y => ?_
      cases y with
      | none => exact leafs_pure hs
      | some msg =>
        refine leafs_pure ?_
        refine OwnersS.procs (hs.put (h := h) ?_) rfl
        refine ⟨hp.1.online (fun e he => (hp.2 e he).2) rfl hb rfl rfl rfl, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨le_rfl, by show b.2 ≤ p.started + 1; omega⟩
        · have := hp.2 e he; exact ⟨by show _ ≤ p.started + 1; omega, by show _ ≤ p.started + 1; omega⟩
    · rw [if_neg a]; exact leafs_pure hs
  · exact leafs_pure hs

theorem show_owners {s : St G} {h : Party G} {p : Proc G} (hs : OwnersS s) (hp : ProcOwnersS p) (b : Handle) :
    Leafs (fun a => OwnersS a.2) (s.disclose h p b) := by
  unfold St.disclose
  split
  · exact leafs_pure hs
  · next r e => exact leafs_map fun _ => hs.put (hp.dropOwner r.owner)

def OwnersAt (a : Shown × St G) : Prop := OwnersS a.2
theorem after_owners {s : St G} {h : Party G} {p : Proc G} (hs : OwnersS s) (hp : ProcOwnersS p) {n : ℕ} {r0 r : RunOf G}
    (hmem : (n, r0) ∈ p.runs) (hk : r.kind = r0.kind) (ho : r.owner = r0.owner) (f : Fault) (key c q : Bytes)
    (y : Option Bytes) : OwnersS (s.after h p f n r key c q y).2 := by
  cases y with
  | none => exact hs.put (hp.dropOwner _)
  | some m =>
    show OwnersAt (s.after h p f n r key c q (some m))
    unfold St.after
    dsimp only
    repeat' refine ite_both (P := OwnersAt) (fun _ => ?_) fun _ => ?_
    all_goals first
      | exact hs.put (hp.dropOwner _)
      | exact hs.put (hp.dropRun _)
      | exact hs.put ProcOwnersS.dead
      | exact hs.put (hp.ready hmem _)
      | exact hs.put (hp.reply hmem (by simp only; split_ifs <;> exact hk) (by simp only; split_ifs <;> exact ho))
      | exact hs.put (hp.reply hmem hk ho)
      | exact OwnersS.procs (hs.put (hp.reply hmem hk ho)) rfl
      | exact OwnersS.procs (hs.put (hp.dropOwner _)) rfl

theorem digest_owner (r : RunOf G) (c : Bytes) : Leafs (fun r1 : RunOf G => r1.kind = r.kind ∧ r1.owner = r.owner) (r.digest c) := by
  unfold RunOf.digest
  split_ifs <;> exact leafs_bind fun _ => leafs_bind fun _ => leafs_pure ⟨rfl, rfl⟩
theorem keyed_owner (r : RunOf G) (c q : Bytes) : (r.keyed c q).kind = r.kind ∧ (r.keyed c q).owner = r.owner := by
  unfold RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩

theorem step_owners {s : St G} {h : Party G} {p : Proc G} (hs : OwnersS s) (hp : ProcOwnersS p) (f : Fault) (c : ℕ)
    (b : Handle) (cm pr : Bytes) (φ : ℕ) : Leafs (fun a => OwnersS a.2) (s.step h p f c b cm pr φ) := by
  unfold St.step
  split
  · exact leafs_pure hs
  · next r e =>
    have hmem : (b.2, r) ∈ p.runs := by
      split_ifs at e
      exact mem_of_lookup_side e
    by_cases a1 : r.wire ≠ φ
    · rw [if_pos a1]; exact leafs_pure hs
    rw [if_neg a1]
    by_cases a2 : (r.kind = 1 ∨ r.kind = 4) ∧ φ = storesAt r.kind ∧ (f.taken ∨ ¬ f.writes ∨ s.Has h r.storedUnder)
    · rw [if_pos a2]; exact leafs_pure (hs.put (hp.dropOwner _))
    rw [if_neg a2]
    refine leafs_bind fun _ => leafs_bind fun y => ?_
    have tail : ∀ r' : RunOf G, r'.kind = r.kind ∧ r'.owner = r.owner → ∀ (K : Dn G Bytes),
        Leafs (fun a => OwnersS a.2) (K >>= fun key => pure (s.after h p f b.2 r' key cm pr y)) := fun r' hr K =>
      leafs_bind fun key => leafs_pure (after_owners hs hp hmem hr.1 hr.2 f key cm pr y)
    have hk : Leafs (fun r' : RunOf G => r'.kind = r.kind ∧ r'.owner = r.owner) ((·.keyed cm pr) <$> r.digest cm) :=
      (digest_owner r cm).map fun r1 u => ⟨(keyed_owner r1 cm pr).1.trans u.1, (keyed_owner r1 cm pr).2.trans u.2⟩
    dsimp only
    split_ifs
    all_goals first
      | exact (leafs_pure (P := fun r' : RunOf G => r'.kind = r.kind ∧ r'.owner = r.owner) ⟨rfl, rfl⟩).bind fun r' hr => tail r' hr _
      | exact hk.bind fun r' hr => tail r' hr _

theorem owners_host (k : Kit G) (N : ℕ) (x : Move G) {s : St G} (hs : OwnersS s) :
    Leafs (fun a => OwnersS a.2) (St.host k N x s) := by
  cases x with
  | ora z => exact leafs_map fun _ => hs
  | fn f => exact leafs_map fun _ => hs
  | committee ρ data =>
    refine leafs_bind fun y => ?_
    cases y with
    | none => exact leafs_pure hs
    | some _ => exact leafs_map fun _ => hs.procs rfl
  | spawn h ro hedge c f =>
    simp only [St.host]
    split_ifs
    · exact leafs_map fun _ => OwnersS.procs (hs.put (h := h) ⟨ProcOwners.empty rfl rfl, fun e he => by simp at he⟩) rfl
    · exact leafs_pure hs
  | ask h x f c =>
    show Leafs (fun a => OwnersS a.2) (s.ask k N h x f c)
    cases hp : s.procs h with
    | none => simp only [St.ask, hp]; exact leafs_pure hs
    | some p =>
      unfold St.ask
      rw [hp]
      dsimp only
      split_ifs with a
      swap
      · exact leafs_pure hs
      have hp1 : ProcOwnersS ({ p with calls := p.calls + 1 } : Proc G) := hs h p hp
      have hs1 : OwnersS (s.put h { p with calls := p.calls + 1 }) := hs.put hp1
      cases x with
      | start d => exact (start_owners hs1 hp1 c false d).map fun y u => u.procs rfl
      | join d => exact (start_owners hs1 hp1 c true d).map fun y u => u.procs rfl
      | openSigning b o => exact online_owners hs1 hp1 c b o
      | step b cm pr φ => exact step_owners hs1 hp1 f c b cm pr φ
      | disclose b => exact show_owners hs1 hp1 b
      | abort b =>
        refine leafs_pure ?_
        unfold St.finish
        dsimp only
        split_ifs
        · exact hs1.put (hp1.dropOwner _)
        · exact hs1
      | _ =>
        dsimp only
        split_ifs
        all_goals first
          | exact leafs_map fun _ => hs1
          | exact (word_endsR k f _).map fun y u => hs1.put (hp1.worded u)
end Refine.MoulinMajorityFull
