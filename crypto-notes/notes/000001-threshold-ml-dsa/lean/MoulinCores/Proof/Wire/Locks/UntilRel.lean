import MoulinCores.Proof.Wire.Locks.Steps

/-! # The relation between the board with no pads and the first middle board -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

abbrev rel (l : Lab) : Label := .release l.1 l.2
def ownerOf : Hash R → Option p.Party | .weights .. => none | .wrap _ _ j _ | .lock _ _ j _ => some j
/-- The point holds the true keys of the keeper apart. -/
def Hits (S : St R) (K : Cells R) (z : Hash R) (J : Job R) : Prop :=
  S.B.jobs (rel (labOf z)) = some J ∧ ∃ k, K (.keys (labOf z)) = some k ∧ Holds z (labOf z) (lone C' J, k)
def Bad (t : St R × Cells R) : Prop := (∀ l, t.1.shown l = none) ∧ ∃ z ∈ t.1.log, ∃ J, Hits C' t.1 t.2 z J
/-- The keeper apart has sent under this wrap or lock. -/
def Sealed (S : St R) (K : Cells R) (z : Hash R) : Prop := ∃ J, Hits C' S K z J ∧ lone C' J ∈ S.B.who (rel (labOf z))

structure Rel (s : Board R × Tbl R) (t : St R × Cells R) : Prop where
  who : s.1.who = t.1.B.who
  fixed : s.1.fixed = t.1.B.fixed
  jobs : s.1.jobs = t.1.B.jobs
  unset : ∀ z, s.1.set z = none
  shown : ∀ l, t.1.shown l = none
  plain : ∀ l, (∀ a v, l ≠ .release a v) → s.1.sent l = t.1.B.sent l
  other : ∀ l i, (∀ J, t.1.B.jobs (rel l) = some J → i ≠ lone C' J) → s.1.sent (rel l) i = t.1.B.sent (rel l) i
  three : ∀ l i w, w ≠ Tested.pass → (s.1.sent (rel l) i).1 w = (t.1.B.sent (rel l) i).1 w
  fresh : ∀ l, t.1.B.jobs (rel l) = none → t.1.B.who (rel l) = ∅ ∧ s.2 (.secrets l.1 l.2) = none ∧ t.1.T (.secrets l.1 l.2) = none ∧
    t.2 (.keys l) = none ∧ t.2 (.blinds l) = none ∧ t.2 (.inner l) = none
  begun : ∀ l J, t.1.B.jobs (rel l) = some J → ∃ s' k β, t.1.T (.secrets l.1 l.2) = some s' ∧ t.2 (.keys l) = some k ∧
    t.2 (.blinds l) = some β ∧ s.2 (.secrets l.1 l.2) = some (merge (apart (R := R) C' J.setting.crew) s' k β) ∧
    (lone C' J ∉ t.1.B.who (rel l) → t.2 (.inner l) = none) ∧
    (lone C' J ∈ t.1.B.who (rel l) → let d := hid (t.1.B.sent (rel l) (lone C' J)) - hid (s.1.sent (rel l) (lone C' J))
      s.2 (.hash (wrapAt l.1 l.2 (lone C' J) k)) = some d.1 ∧ s.2 (.hash (.lock l.1 l.2 (lone C' J) k)) = some d.2 ∧
      (¬ crowd C J ⊆ t.1.B.who (rel l) → t.2 (.inner l) = some (hid (s.1.sent (rel l) (lone C' J)))))
  hash : ∀ z, ¬ Sealed C' t.1 t.2 z → s.2 (.hash z) = t.1.T (.hash z)
  set : ∀ z y, t.1.B.set z = some y → s.2 (.hash z) = some y
  logged : ∀ z o, ownerOf z = some o → t.1.T (.hash z) ≠ none → z ∈ t.1.log ∨ ∃ J, t.1.B.jobs (rel (labOf z)) = some J ∧ o ≠ lone C' J

variable {C C'} {B : Board R} {T : Tbl R} {S : St R} {K : Cells R}
theorem Holds.lab {z : Hash R} {l : Lab} {o} (h : Holds z l o) : labOf z = l := by rcases h with rfl | rfl <;> rfl
theorem Holds.owner {z : Hash R} {l : Lab} {o} (h : Holds z l o) : ownerOf z = some o.1 := by rcases h with rfl | rfl <;> rfl
theorem rel_inj {l l' : Lab} (h : rel l = rel l') : l = l' := by cases l; cases l'; cases h; rfl
theorem Rel.allows (r : Rel C C' (B, T) (S, K)) (x : Post R) : B.Allows C x ↔ S.B.Allows C x := by
  have := r.who; have := r.fixed; have := r.jobs
  cases x with
  | hash z => cases z <;> simp_all [Board.Allows]
  | _ => simp_all [Board.Allows]

/-- Both tables grow at points that are not sealed. -/
theorem Rel.grow (r : Rel C C' (B, T) (S, K)) {T' U : Tbl R} {log : List (Hash R)} (hl : S.log ⊆ log)
    (g : ∀ z, T' z = T z ∧ U z = S.T z ∨ ∃ h, z = .hash h ∧ ¬ Sealed C' S K h ∧ T' (.hash h) = U (.hash h) ∧
      (∀ y, T (.hash h) = some y → T' (.hash h) = some y) ∧
      ∀ o, ownerOf h = some o → h ∈ log ∨ ∃ J, S.B.jobs (rel (labOf h)) = some J ∧ o ≠ lone C' J) :
    Rel C C' (B, T') ({ S with T := U, log := log }, K) := by
  have sec (a v) : T' (.secrets a v) = T (.secrets a v) ∧ U (.secrets a v) = S.T (.secrets a v) :=
    (g _).resolve_right fun ⟨_, e, _⟩ => by cases e
  have keep (h y) (e : T (.hash h) = some y) : T' (.hash h) = some y := by
    rcases g (.hash h) with c | ⟨_, e', -, -, c, -⟩
    · exact c.1.trans e
    · cases e'; exact c y e
  refine ⟨r.who, r.fixed, r.jobs, r.unset, r.shown, r.plain, r.other, r.three, fun l h => ?_, fun l J h => ?_, fun z h => ?_,
    fun z y h => keep z y (r.set z y h), fun z o ho h => ?_⟩
  · have := r.fresh l h; simp only [(sec _ _).1, (sec _ _).2]; exact this
  · obtain ⟨s', k, β, h1, h2, h3, h4, h5, h6⟩ := r.begun l J h
    exact ⟨s', k, β, (sec _ _).2.trans h1, h2, h3, (sec _ _).1.trans h4, h5, fun c => ⟨keep _ _ (h6 c).1, keep _ _ (h6 c).2.1, (h6 c).2.2⟩⟩
  · rcases g (.hash z) with c | ⟨_, e', -, c, -⟩
    · exact c.1.trans ((r.hash z h).trans c.2.symm)
    · cases e'; exact c
  · rcases g (.hash z) with c | ⟨_, e', -, -, -, c⟩
    · exact (r.logged z o ho (c.2 ▸ h)).imp_left (hl ·)
    · cases e'; exact c o ho

theorem Rel.fix (r : Rel C C' (B, T) (S, K)) (a : Name) (y : Fixed) : Rel C C' ({ B with fixed := update B.fixed a (some y) }, T)
    ({ S with B := { S.B with fixed := update S.B.fixed a (some y) } }, K) :=
  ⟨r.who, congrArg (update · a (some y)) r.fixed, r.jobs, r.unset, r.shown, r.plain, r.other, r.three, r.fresh, r.begun, r.hash, r.set, r.logged⟩

theorem Rel.note_plain (r : Rel C C' (B, T) (S, K)) {l : Label} (hl : ∀ a v, l ≠ .release a v) (j : p.Party) (J : Job R) (m : l.Msg R) :
    Rel C C' (noted B j l J m, T) ({ S with B := noted S.B j l J m }, K) := by
  have ne (l' : Lab) : rel l' ≠ l := (hl _ _).symm
  have e1 (l') : (noted S.B j l J m).jobs (rel l') = S.B.jobs (rel l') := update_of_ne (ne l') ..
  have e2 (l') : (noted S.B j l J m).who (rel l') = S.B.who (rel l') := update_of_ne (ne l') ..
  have e3 (l') : (noted S.B j l J m).sent (rel l') = S.B.sent (rel l') := update_of_ne (ne l') ..
  have e4 (l') : (noted B j l J m).sent (rel l') = B.sent (rel l') := update_of_ne (ne l') ..
  refine ⟨?_, r.fixed, by have := r.jobs; simp only [noted] at this ⊢; rw [this], r.unset, r.shown, fun l' h => ?_, ?_, ?_, ?_, ?_, ?_, r.set, ?_⟩
  · have := r.who; simp only [noted] at this ⊢; rw [this]
  · by_cases c : l' = l
    · subst c; have := r.plain l' h; simp only [noted, update_self] at this ⊢; rw [this]
    · exact (update_of_ne c ..).trans ((r.plain l' h).trans (update_of_ne c ..).symm)
  · simpa only [e1, e3, e4] using r.other
  · simpa only [e3, e4] using r.three
  · simpa only [e1, e2] using r.fresh
  · simpa only [e1, e2, e3, e4] using r.begun
  · simpa only [Sealed, Hits, e1, e2] using r.hash
  · simpa only [e1] using r.logged

/-- The board with the job of a label set. -/
def withJob (B : Board R) (l : Lab) (J : Job R) : Board R := { B with jobs := update B.jobs (rel l) (some J) }
@[simp] theorem withJob_who (B : Board R) (l : Lab) (J : Job R) : (withJob B l J).who = B.who := rfl
@[simp] theorem withJob_sent (B : Board R) (l : Lab) (J : Job R) : (withJob B l J).sent = B.sent := rfl
theorem noted_withJob (B : Board R) (l : Lab) (J : Job R) (j m) : noted (withJob B l J) j (rel l) J m = noted B j (rel l) J m := by
  simp [noted, withJob]
theorem withJob_self {B : Board R} {l : Lab} {J : Job R} (h : B.jobs (rel l) = some J) : withJob B l J = B := by
  simp [withJob, ← h]
/-- The first message under a label draws the secrets. -/
theorem Rel.begin (r : Rel C C' (B, T) (S, K)) {l : Lab} (h : S.B.jobs (rel l) = none) (J : Job R) (s' : R.Secrets) (k β : Four R) :
    Rel C C' (withJob B l J, update T (.secrets l.1 l.2) (some (merge (apart (R := R) C' J.setting.crew) s' k β)))
      ({ S with B := withJob S.B l J, T := update S.T (.secrets l.1 l.2) (some s') },
        update (update K (.keys l) (some k)) (.blinds l) (some β)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := r.fresh l h
  have e1 {l'} (c : l' ≠ l) : (withJob S.B l J).jobs (rel l') = S.B.jobs (rel l') := update_of_ne (fun e => c (rel_inj e)) ..
  have e0 : (withJob S.B l J).jobs (rel l) = some J := by simp [withJob]
  have sec {l' : Lab} (c : l' ≠ l) : Table.secrets (R := R) l'.1 l'.2 ≠ .secrets l.1 l.2 := fun e => c (by cases l; cases l'; cases e; rfl)
  refine ⟨r.who, r.fixed, by have := r.jobs; simp only [withJob] at this ⊢; rw [this], r.unset, r.shown, r.plain, fun l' i hi => ?_, r.three,
    fun l' h' => ?_, fun l' J' h' => ?_, fun z hz => ?_, fun z y hz => ?_, fun z o ho hz => ?_⟩
  · by_cases c : l' = l
    · subst c; exact r.other l' i fun J' e => by simp [h] at e
    · exact r.other l' i fun J' e => hi J' ((e1 c).trans e)
  · have c : l' ≠ l := fun c => by subst c; simp [e0] at h'
    have := r.fresh l' ((e1 c).symm.trans h')
    simpa [update_of_ne (sec c), update_of_ne, c] using this
  · by_cases c : l' = l
    · subst c
      obtain rfl : J = J' := Option.some.inj (e0.symm.trans h')
      refine ⟨s', k, β, by simp, by simp [update_of_ne], update_self (β := fun z : Cell => Option (z.Val R)) .., update_self (β := fun z : Table R => Option z.Val) _ _ T, fun _ => by simpa [update_of_ne] using f6,
        fun c => ?_⟩
      exact absurd (show lone C' J ∈ S.B.who (rel l') from c) (by rw [show S.B.who (rel l') = ∅ from f1]; simp)
    · have := r.begun l' J' ((e1 c).symm.trans h')
      simpa [update_of_ne (sec c), update_of_ne, c] using this
  · refine (update_of_ne (by nofun) ..).trans ((r.hash z fun ⟨J', ⟨a, k', b, b'⟩, d⟩ => hz ?_).trans (update_of_ne (by nofun) ..).symm)
    have c : labOf z ≠ l := fun c => by simp [c, h] at a
    exact ⟨J', ⟨(e1 c).trans a, k', by simpa [update_of_ne, c] using b, b'⟩, d⟩
  · exact (update_of_ne (by nofun) ..).trans (r.set z y hz)
  · refine (r.logged z o ho ((update_of_ne (by nofun) ..).symm.trans_ne hz)).imp_right fun ⟨J', a, b⟩ => ⟨J', ?_, b⟩
    exact (e1 fun c => by simp [c, h] at a).trans a

section Note
variable {l : Lab} {J : Job R} {j : p.Party} {m m' : Last R}
theorem jobs_noted (h : S.B.jobs (rel l) = some J) (j m) : (noted S.B j (rel l) J m).jobs = S.B.jobs := by simp [noted, ← h]
theorem who_noted (B : Board R) (l l' : Lab) (J j m) : (noted B j (rel l) J m).who (rel l') =
    if l' = l then insert j (B.who (rel l)) else B.who (rel l') := by
  split_ifs with c
  · subst c; simp [noted]
  · exact update_of_ne (fun e => c (rel_inj e)) ..
theorem sent_noted (B : Board R) (l l' : Lab) (J j i) (m : Last R) : (noted B j (rel l) J m).sent (rel l') i =
    if l' = l ∧ i = j then m else B.sent (rel l') i := by
  by_cases c : l' = l
  · subst c; by_cases d : i = j <;> simp [noted, d, update_of_ne]
  · rw [if_neg (c ·.1)]; exact congrFun (update_of_ne (fun e => c (rel_inj e)) ..) i
theorem plain_noted (B : Board R) (l : Lab) {l' : Label} (h : ∀ a v, l' ≠ .release a v) (J j m) :
    (noted B j (rel l) J m).sent l' = B.sent l' := update_of_ne (h _ _) ..
theorem rel_head (r : Rel C C' (B, T) (S, K)) (l J j) (m m' : Last R) : (noted B j (rel l) J m).who = (noted S.B j (rel l) J m').who ∧
    (noted B j (rel l) J m).jobs = (noted S.B j (rel l) J m').jobs := by
  have a := r.who; have b := r.jobs; simp only [noted] at a b ⊢; rw [a, b]; exact ⟨rfl, rfl⟩

/-- A message of a signer other than the keeper apart. -/
theorem Rel.note_other (r : Rel C C' (B, T) (S, K)) (h : S.B.jobs (rel l) = some J) (hj : j ≠ lone C' J) (m : Last R) :
    Rel C C' (noted B j (rel l) J m, T) ({ S with B := noted S.B j (rel l) J m }, K) := by
  have lw {l' J'} (e : S.B.jobs (rel l') = some J') : lone C' J' ∈ (noted S.B j (rel l) J m).who (rel l') ↔ lone C' J' ∈ S.B.who (rel l') := by
    rw [who_noted]; split_ifs with c
    · subst c; obtain rfl : J = J' := Option.some.inj (h.symm.trans e); simp [hj.symm]
    · rfl
  have ls {l' J'} (e : S.B.jobs (rel l') = some J') (B : Board R) :
      (noted B j (rel l) J m).sent (rel l') (lone C' J') = B.sent (rel l') (lone C' J') := by
    rw [sent_noted, if_neg]; rintro ⟨rfl, c⟩
    obtain rfl : J = J' := Option.some.inj (h.symm.trans e); exact hj c.symm
  refine ⟨(rel_head r ..).1, r.fixed, (rel_head r ..).2, r.unset, r.shown, fun l' h' => ?_, fun l' i hi => ?_, fun l' i w hw => ?_,
    fun l' h' => ?_, fun l' J' h' => ?_, fun z hz => r.hash z fun ⟨J', a, b⟩ => hz ⟨J', ?_, (lw a.1).2 b⟩, r.set, fun z o ho hz => ?_⟩
  · exact (plain_noted _ _ h' ..).trans ((r.plain l' h').trans (plain_noted _ _ h' ..).symm)
  · simp only [sent_noted]; split_ifs
    · rfl
    · exact r.other l' i (by simpa only [jobs_noted h] using hi)
  · simp only [sent_noted]; split_ifs
    · rfl
    · exact r.three l' i w hw
  · simp only [jobs_noted h] at h'
    have c : l' ≠ l := fun c => by simp [c, h] at h'
    simpa only [who_noted, if_neg c] using r.fresh l' h'
  · simp only [jobs_noted h] at h'
    obtain ⟨s', k, β, h1, h2, h3, h4, h5, h6⟩ := r.begun l' J' h'
    refine ⟨s', k, β, h1, h2, h3, h4, fun c => h5 fun d => c ((lw h').2 d), fun c => ?_⟩
    have := h6 ((lw h').1 c)
    simp only [ls h']
    refine ⟨this.1, this.2.1, fun d => this.2.2 fun e => d (e.trans ?_)⟩
    simp only [who_noted]; split_ifs with c
    · subst c; exact subset_insert _ _
    · exact subset_rfl
  · simpa only [Hits, jobs_noted h] using a
  · simpa only [jobs_noted h] using r.logged z o ho hz

theorem wrap_ne_lock (a v j k a' v' j' k') : Table.hash (R := R) (wrapAt a v j k) ≠ .hash (.lock a' v' j' k') := by nofun
/-- The message of the keeper apart. -/
theorem Rel.note_lone (r : Rel C C' (B, T) (S, K)) (h : S.B.jobs (rel l) = some J) (hj : lone C' J ∉ S.B.who (rel l)) {k : Four R}
    (hk : K (.keys l) = some k) (e : ∀ w ≠ Tested.pass, m.1 w = m'.1 w) {K' : Cells R} (hK : ∀ c, c ≠ .inner l → K' c = K c)
    (hi : ¬ crowd C J ⊆ insert (lone C' J) (S.B.who (rel l)) → K' (.inner l) = some (hid m))
    (f1 : T (.hash (wrapAt l.1 l.2 (lone C' J) k)) = none) (f2 : T (.hash (.lock l.1 l.2 (lone C' J) k)) = none) :
    Rel C C' (noted B (lone C' J) (rel l) J m, update (update T (.hash (wrapAt l.1 l.2 (lone C' J) k)) (some (hid m' - hid m).1))
      (.hash (.lock l.1 l.2 (lone C' J) k)) (some (hid m' - hid m).2)) ({ S with B := noted S.B (lone C' J) (rel l) J m' }, K') := by
  have off {z : Table R} (a : z ≠ .hash (wrapAt l.1 l.2 (lone C' J) k)) (b : z ≠ .hash (.lock l.1 l.2 (lone C' J) k)) (x y) :
      update (update T (.hash (wrapAt l.1 l.2 (lone C' J) k)) x) (.hash (.lock l.1 l.2 (lone C' J) k)) y z = T z :=
    (update_of_ne b ..).trans (update_of_ne a ..)
  have keep {z : Table R} {y} (a : T z = some y) (x x') :
      update (update T (.hash (wrapAt l.1 l.2 (lone C' J) k)) x) (.hash (.lock l.1 l.2 (lone C' J) k)) x' z = some y :=
    (off (fun c => by subst c; simp [f1] at a) (fun c => by subst c; simp [f2] at a) ..).trans a
  have kk (l') : K' (.keys l') = K (.keys l') := hK _ nofun
  have kb (l') : K' (.blinds l') = K (.blinds l') := hK _ nofun
  have ki {l'} (c : l' ≠ l) : K' (.inner l') = K (.inner l') := hK _ fun e => c (by cases e; rfl)
  refine ⟨(rel_head r ..).1, r.fixed, (rel_head r ..).2, r.unset, r.shown, fun l' h' => ?_, fun l' i hi => ?_, fun l' i w hw => ?_,
    fun l' h' => ?_, fun l' J' h' => ?_, fun z hz => ?_, fun z y hz => keep (r.set z y hz) .., fun z o ho hz => ?_⟩
  · exact (plain_noted _ _ h' ..).trans ((r.plain l' h').trans (plain_noted _ _ h' ..).symm)
  · simp only [jobs_noted h] at hi
    simp only [sent_noted]; split_ifs with c
    · exact absurd c.2 (hi J (c.1 ▸ h))
    · exact r.other l' i hi
  · simp only [sent_noted]; split_ifs
    · exact e w hw
    · exact r.three l' i w hw
  · simp only [jobs_noted h] at h'
    have c : l' ≠ l := fun c => by simp [c, h] at h'
    have := r.fresh l' h'
    simp only [who_noted, if_neg c, kk, kb, ki c]
    exact ⟨this.1, (off (z := .secrets l'.1 l'.2) nofun nofun ..).trans this.2.1, this.2.2⟩
  · simp only [jobs_noted h] at h'
    obtain ⟨s', k', β, h1, h2, h3, h4, h5, h6⟩ := r.begun l' J' h'
    refine ⟨s', k', β, h1, (kk _).trans h2, (kb _).trans h3, keep h4 .., ?_⟩
    by_cases c : l' = l
    · subst c
      obtain rfl : J = J' := Option.some.inj (h.symm.trans h')
      obtain rfl : k = k' := Option.some.inj (hk.symm.trans h2)
      simp only [who_noted, sent_noted, and_self, if_true, mem_insert_self, not_true, false_imp_iff, true_and, true_imp_iff]
      exact ⟨(update_of_ne (wrap_ne_lock _ _ _ _ _ _ _ _) ..).trans (update_self (β := fun z : Table R => Option z.Val) ..),
        update_self (β := fun z : Table R => Option z.Val) .., hi⟩
    · simp only [who_noted, sent_noted, c, false_and, if_false, ki c]
      exact ⟨h5, fun d => ⟨keep (h6 d).1 .., keep (h6 d).2.1 .., (h6 d).2.2⟩⟩
  · have new (o : Holds z l (lone C' J, k)) : False := hz ⟨J, ⟨by simpa only [jobs_noted h, o.lab] using h, k,
      by rw [o.lab]; exact (kk _).trans hk, o.lab ▸ o⟩, by simp only [o.lab, who_noted, if_true, mem_insert_self]⟩
    refine (off (fun c => new (.inl (by cases c; rfl))) (fun c => new (.inr (by cases c; rfl))) ..).trans (r.hash z fun ⟨J', a, b⟩ => hz ⟨J', ?_, ?_⟩)
    · simpa only [Hits, jobs_noted h, kk] using a
    · simp only [who_noted]; split_ifs with c
      · exact mem_insert_of_mem (c ▸ b)
      · exact b
  · simpa only [jobs_noted h] using r.logged z o ho hz

/-- Values are set over the hash where the first table holds them. -/
theorem Rel.setting (r : Rel C C' (B, T) (S, K)) {B' : Board R} (h1 : B'.who = S.B.who) (h2 : B'.sent = S.B.sent) (h3 : B'.fixed = S.B.fixed)
    (h4 : B'.jobs = S.B.jobs) (h : ∀ z y, B'.set z = some y → T (.hash z) = some y) : Rel C C' (B, T) ({ S with B := B' }, K) := by
  refine ⟨r.who.trans h1.symm, r.fixed.trans h3.symm, r.jobs.trans h4.symm, r.unset, r.shown, ?_, ?_, ?_, ?_, ?_, ?_, h, ?_⟩
  · simpa only [h2] using r.plain
  · simpa only [h2, h4] using r.other
  · simpa only [h2] using r.three
  · simpa only [h1, h4] using r.fresh
  · simpa only [h1, h2, h4] using r.begun
  · simpa only [Sealed, Hits, h1, h4] using r.hash
  · simpa only [h4] using r.logged
end Note

end MoulinCores.Wire.Locks
