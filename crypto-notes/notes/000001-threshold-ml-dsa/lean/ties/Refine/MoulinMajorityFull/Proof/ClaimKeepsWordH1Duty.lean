import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCert
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {X : Tables}

def committeeIn (d : Bytes) : Bytes := encode [label "cohort", d]
theorem saw_saw (d : Hosts G) (a b : List Bytes) : (d.saw a).saw b = d.saw (b ++ a) := by
  simp only [Hosts.saw, List.append_assoc]
def ReshareOk (k : Kit G) (X : Tables) (d : Hosts G) (h : Party G) (joins : Bool) (f : File) (old new : Bytes)
    (r : Report) : Prop :=
  (Certifies X f.1 f.2 ∧ f.1.committee = X.hashed "cohort" [old] ∧ titleOf old = titleOf new) ∧
  (joins = true → r = f.1 ∧ Hosts.read k d h (X.hashed "cohort" [new]) = none ∧
    ∀ g ∈ d.grants.find? fun g => g.host = h ∧ g.joins ∧ g.r.name = f.1.name ∧ g.new = X.hashed "cohort" [new],
      g.r.committee = f.1.committee ∧ X.keyHash g.r.rho g.r.t = X.keyHash f.1.rho f.1.t) ∧
  (joins = false → ∃ e, Hosts.read k d h f.1.committee = some e ∧ r = e.2 ∧
    f.1.Reads ∧ e.2.name = f.1.name ∧ e.2.origin = f.1.origin ∧ X.keyHash e.2.rho e.2.t = X.keyHash f.1.rho f.1.t)
def received (X : Tables) (d : Hosts G) (l : List Bytes) (h : Party G) (joins : Bool) (r : Report) (old new : Bytes)
    (n : ℕ) : Hosts G :=
  { d.saw l with grants := .replicate n ⟨h, joins, r, X.hashed "cohort" [new], labelOf old ≠ labelOf new⟩ ++ d.grants }
def ResharePost (k : Kit G) (X : Tables) (d : Hosts G) (h : Party G) (joins : Bool) (f : File) (old new : Bytes) (n : ℕ)
    (o : Option Unit) (d' : Hosts G) : Prop := ∃ l,
  (o = none ∧ (¬ ∃ r, ReshareOk k X d h joins f old new r) ∧ d' = d.saw l) ∨
  (o = some () ∧ ∃ r, ReshareOk k X d h joins f old new r ∧ d' = received X d l h joins r old new n ∧
    committeeIn old ∈ l ∧ committeeIn new ∈ l ∧ (joins = false → ∀ z ∈ keyLog X r ++ keyLog X f.1, z ∈ l))

theorem wpR_reshare (k : Kit G) (d : Hosts G) (h : Party G) (joins : Bool) (f : File) (old new : Bytes) (n : ℕ) :
    WpR X ((OperatorCall.reshare h joins f old new n).answer k) d (ResharePost k X d h joins f old new n) := by
  simp only [OperatorCall.answer]
  rw [wpR_bind, wpR_hashed]; simp only []
  rw [wpR_bind, wpR_certified]; simp only []
  rw [wpR_bind, wpR_hashed]; simp only []
  rw [wpR_bind, wpR_need]; simp only [saw_saw, decide_eq_true_eq]
  refine ⟨fun pre => ?_, fun pre => ⟨_, .inl ⟨rfl, fun ⟨_, ok⟩ => pre ok.1, rfl⟩⟩⟩
  cases joins
  · simp only [Bool.false_eq_true, if_false]
    rw [wpR_bind, wpR_map, wpR_ownKeyShare]
    rcases he : Hosts.read k d h f.1.committee with _ | e
    · rw [show Hosts.read k (d.saw _) h f.1.committee = none from he]
      refine ⟨_, .inl ⟨rfl, fun ⟨_, ok⟩ => ?_, rfl⟩⟩
      obtain ⟨e, he', -⟩ := ok.2.2 rfl
      rw [he] at he'; cases he'
    · rw [show Hosts.read k (d.saw _) h f.1.committee = some e from he]
      simp only [saw_saw, Option.map_some, Option.map_none, wpR_modify]
      refine ⟨fun own => ⟨_, .inr ⟨rfl, e.2, ⟨pre, nofun, fun _ => ⟨e, he, rfl, own⟩⟩, rfl, ?_, ?_, fun _ z hz => ?_⟩⟩,
        fun own => ⟨_, .inl ⟨rfl, fun ⟨_, ok⟩ => ?_, rfl⟩⟩⟩
      · simp [committeeIn]
      · simp [committeeIn]
      · simp only [List.mem_append] at hz ⊢; tauto
      · obtain ⟨e', he', -, own'⟩ := ok.2.2 rfl
        rw [he] at he'; cases he'; exact own own'
  · simp only [if_true]
    rw [wpR_bind, wpR_get]; simp only []
    rw [wpR_bind, wpR_need]; simp only []
    refine ⟨fun free => ?_, fun free => ⟨_, .inl ⟨rfl, fun ⟨_, ok⟩ => free (ok.2.1 rfl).2.1, rfl⟩⟩⟩
    split
    · next g hg =>
      rw [wpR_bind, wpR_keyHash]; simp only []
      rw [wpR_bind, wpR_keyHash]; simp only []
      rw [wpR_bind, wpR_need]
      simp only [saw_saw, wpR_bind, wpR_pure, wpR_modify]
      refine ⟨fun same => ⟨_, .inr ⟨rfl, f.1, ⟨pre, fun _ => ⟨rfl, free, fun g' hg' => ?_⟩, nofun⟩, rfl, ?_, ?_, nofun⟩⟩,
        fun same => ⟨_, .inl ⟨rfl, fun ⟨_, ok⟩ => same ((ok.2.1 rfl).2.2 g hg), rfl⟩⟩⟩
      · obtain rfl : g' = g := Option.some.inj ((Option.mem_def.1 hg').symm.trans hg)
        exact same
      · simp [committeeIn]
      · simp [committeeIn]
    · next hg =>
      simp only [wpR_bind, wpR_pure, wpR_modify]
      refine ⟨_, .inr ⟨rfl, f.1, ⟨pre, fun _ => ⟨rfl, free, fun g' hg' => (hg g' hg').elim⟩, nofun⟩, rfl, ?_, ?_, nofun⟩⟩
      · simp [committeeIn]
      · simp [committeeIn]
end Refine.MoulinMajorityFull
