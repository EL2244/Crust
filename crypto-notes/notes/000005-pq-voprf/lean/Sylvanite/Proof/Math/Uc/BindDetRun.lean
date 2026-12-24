import Sylvanite.Proof.Math.Uc.BindDetKey
import Sylvanite.Proof.Math.Final.Early
/-! Runs of logged programs under a fixed function. -/
namespace Sylvanite.Final.Uc.Bind
open Function (partialInv)
open Nizk Consts Seeding Suite
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
  (T : Final.Setting C (proofs C.hashes c k)) (H : ∀ q, TR' C c k q) {α β Leak : Type}
  {Y : Parties C (proofs C.hashes c k) Leak}
  {L L' : TLog C c k}

def RunsIn (p : LProg C c k α) (L : TLog C c k) (a : α) (L' : TLog C c k) : Prop :=
  (a, L') ∈ (p.run (fun x L => (full T x L).eval H) L).support

variable {T H}

theorem RunsIn.bind {p : LProg C c k α} {f : α → LProg C c k β} {b} (h : RunsIn T H (p >>= f) L b L') :
    ∃ a L₁, RunsIn T H p L a L₁ ∧ RunsIn T H (f a) L₁ b L' := by
  simp only [RunsIn, Comp.run_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨o, h1, h2⟩ := h
  exact ⟨o.1, o.2, h1, h2⟩

theorem RunsIn.pure {a b : α} (h : RunsIn T H (Pure.pure a) L b L') : b = a ∧ L' = L := by
  simpa [RunsIn] using h

theorem RunsIn.map {p : LProg C c k α} {f : α → β} {b} (h : RunsIn T H (f <$> p) L b L') :
    ∃ a, RunsIn T H p L a L' ∧ b = f a := by
  obtain ⟨a, L₁, h1, h2⟩ := RunsIn.bind (f := fun a => Pure.pure (f a)) h
  obtain ⟨rfl, rfl⟩ := h2.pure
  exact ⟨a, h1, rfl⟩

theorem RunsIn.readLog {a} (h : RunsIn T H readLog L a L') : a = L ∧ L' = L := by
  simpa [RunsIn, Bind.readLog, full] using h

theorem note_good (hg : Good (zf H) L) (q) : Good (zf H) (note q (zf H q) L) ∧
    L <:+ note q (zf H q) L ∧ (note q (zf H q) L).get q = some (zf H q) := by
  unfold note
  split_ifs with e
  · exact ⟨⟨List.nodupKeys_cons.2 ⟨Log.get_eq_none.1 e, hg.1⟩,
      List.forall_mem_cons.2 ⟨rfl, hg.2⟩⟩, List.suffix_cons _ _, Log.get_cons_self ..⟩
  · obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 e
    exact ⟨hg, List.suffix_refl _, e.trans (congrArg some (hg.2 _ (Log.mem_of_get e)))⟩

theorem full_inl {q o} (h : o ∈ ((full T (.inl q) L).eval H).support) :
    o.1 = H q ∧ (o.2 = L ∨ ∃ z, o.2 = note z (zf H z) L) ∧
      ∀ z, q = .inr z → o.2 = note z (zf H z) L := by
  rcases q with b | z
  · simp only [full] at h
    split at h
    · rename_i x _
      have : o = (H (.inl b), note x.1 (zf H x.1) L) := by simpa [askT, PMF.pure_map] using h
      subst this; exact ⟨rfl, .inr ⟨_, rfl⟩, nofun⟩
    · have : o = (H (.inl b), L) := by simpa [PMF.pure_map] using h
      subst this; exact ⟨rfl, .inl rfl, nofun⟩
  · have : o = (H (.inr z), note z (zf H z) L) := by simpa [full, askT, PMF.pure_map] using h
    subst this; exact ⟨rfl, .inr ⟨_, rfl⟩, fun _ e => by cases e; rfl⟩

theorem RunsIn.good {p : LProg C c k α} {a} (h : RunsIn T H p L a L') (hg : Good (zf H) L) :
    Good (zf H) L' ∧ L <:+ L' := by
  refine run_inv _ (fun X => Good (zf H) X ∧ L <:+ X) ?_ p L ⟨hg, List.suffix_refl _⟩ _ h
  rintro (q | _) X hX o ho
  · rcases (full_inl ho).2.1 with e | ⟨z, e⟩ <;> rw [e]
    exacts [hX, ⟨(note_good hX.1 z).1, hX.2.trans (note_good hX.1 z).2.1⟩]
  · have : o = (X, X) := by simpa [full] using ho
    subst this; exact hX

theorem RunsIn.may {p : Comp (TQ' C c k) (TR' C c k) α} {a} (h : RunsIn T H (liftL p) L a L') :
    May H p a := by
  induction p generalizing L with
  | pure b => rw [h.pure.1]; simp [May]
  | query q f ih =>
    obtain ⟨o, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 h
    have := (full_inl h1).1
    exact ih _ (this ▸ h2)
  | sample p f ih =>
    obtain ⟨o, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (PMF.mem_support_bind_iff ..).2 ⟨o, h1, ih _ h2⟩

theorem RunsIn.det {p : (C.seeding (proofs C.hashes c k)).M α} (hp : p.Det) {a}
    (h : RunsIn T H (liftL (liftR p)) L a L') (hg : Good (zf H) L) : L'.evalLog p = some a := by
  induction hp generalizing L with
  | pure b => rw [h.pure.1]; rfl
  | query q f _ ih =>
    obtain ⟨o, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨e1, -, e2⟩ := full_inl h1
    obtain ⟨g1, -, g3⟩ := note_good hg q
    rw [← e2 q rfl] at g1 g3
    obtain ⟨g4, g5⟩ := RunsIn.good (p := liftL (liftR (f o.1))) h2 g1
    rw [Log.evalLog_query, Log.Le.of_suffix g5 g4.1 _ _ g3]
    have := ih _ h2 g1
    rwa [e1] at this

theorem liftL_bind {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (p : Comp Q R α) (f : α → Comp Q R β) :
    (liftL (p >>= f) : Comp (Q ⊕ Q') (SumR R R') β) = liftL p >>= fun a => liftL (f a) :=
  Comp.subst_bind ..

theorem liftL_map {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (p : Comp Q R α) (f : α → β) :
    (liftL (f <$> p) : Comp (Q ⊕ Q') (SumR R R') β) = f <$> liftL p := Comp.subst_map ..

theorem liftR_map {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (p : Comp Q' R' α) (f : α → β) :
    (liftR (f <$> p) : Comp (Q ⊕ Q') (SumR R R') β) = f <$> liftR p := Comp.subst_map ..

theorem RunsIn.bindL {p : Comp (TQ' C c k) (TR' C c k) α} {f : α → Comp (TQ' C c k) (TR' C c k) β} {b}
    (h : RunsIn T H (liftL (p >>= f)) L b L') :
    ∃ a L₁, RunsIn T H (liftL p) L a L₁ ∧ RunsIn T H (liftL (f a)) L₁ b L' := (liftL_bind p f ▸ h :).bind

theorem RunsIn.mapL {p : Comp (TQ' C c k) (TR' C c k) α} {f : α → β} {b}
    (h : RunsIn T H (liftL (f <$> p)) L b L') : ∃ a, RunsIn T H (liftL p) L a L' ∧ b = f a :=
  (liftL_map p f ▸ h :).map

theorem RunsIn.mapLR {p : (C.seeding (proofs C.hashes c k)).M α} {f : α → β} {b}
    (h : RunsIn T H (liftL (liftR (f <$> p))) L b L') :
    ∃ a, RunsIn T H (liftL (liftR p)) L a L' ∧ b = f a := RunsIn.mapL (liftR_map p f ▸ h :)

variable [pl : Plainly T Y]

theorem RunsIn.validate {b pk ref o} (h : RunsIn T H (liftL ((sch T Y b).validate pk ref)) L o L')
    (hg : Good (zf H) L) : ∃ r, L'.evalLog ((C.seeding _).wValidate T.W (cut pk)) = some r ∧
      o.2 = r.filter fun x => ref.all (· = kref C x.kid) := by
  obtain ⟨l, e⟩ := pl.validate
  have h1 := RunsIn.mapL (f := expect ref) (p := liftR (Y.validate pk)) h
  rw [e] at h1
  obtain ⟨_, h2, rfl⟩ := h1
  obtain ⟨r, h3, rfl⟩ := RunsIn.mapLR h2
  exact ⟨r, h3.det (T.det_wValidate _) hg, rfl⟩

theorem RunsIn.stored {b sh ref o} (h : RunsIn T H (liftL ((sch T Y b).stored sh ref)) L o L')
    (hg : Good (zf H) L) : ∃ r, L'.evalLog (loadShort C _ sh) = some r ∧
      o.2 = r.filter fun x => (some ref).all (· = kref C x.kid) := by
  obtain ⟨l, e⟩ := pl.load
  have h1 := RunsIn.mapL (f := expect (some ref)) (p := liftR (Y.load sh)) h
  rw [e] at h1
  obtain ⟨_, h2, rfl⟩ := h1
  obtain ⟨r, h3, rfl⟩ := RunsIn.mapLR h2
  exact ⟨r, h3.det (Setting.det_loadShort _) hg, rfl⟩

theorem RunsIn.keyGen {b seed l sk pk}
    (h : RunsIn T H (liftL ((sch T Y b).keyGen seed)) L (l, some (sk, pk)) L') (hg : Good (zf H) L) :
    ∃ s a, encD s = seed ∧ L'.evalLog ((C.seeding _).keyGen s) = some (some (a, sk.1)) := by
  simp only [sch, typed] at h
  split at h
  · cases h.pure.1
  rename_i s hs
  have := h.det (Det.bind (pl.det s) (by
    rintro ⟨l, _ | ⟨a, x⟩⟩
    exacts [.pure _, Det.bind (.ask _) fun _ => .pure _])) hg
  obtain ⟨⟨l', _ | ⟨a, x⟩⟩, e, h⟩ := Option.bind_eq_some_iff.1 ((Log.evalLog_bind ..).symm.trans this)
  · cases h
  have e' := pl.log _ _ _ e
  obtain ⟨d, -, h'⟩ := Option.bind_eq_some_iff.1 ((Log.evalLog_bind ..).symm.trans h)
  cases h'
  exact ⟨s, a, (encD_injective.isPartialInv _ _).1 hs, e'⟩

end Sylvanite.Final.Uc.Bind
