import Refine.GraupelReshare.Marked.Proof.Field
import Refine.GraupelReshare.Marked.Statement
/-! # A machine of signing with another share and another key file in all its values -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Deployment (vector)
namespace Field
variable {E B A : Type} (v : alloc.vec.Vec U8) (sh : Option graupel.key.KeyShare)
def held : Held E B A → Held E B A
  | .idle => .idle | .committed x => .committed (committed v x) | .opened x => .opened (opened v x) | .bound x => .bound (bound v x)
  | .requested x => .requested (requested v x) | .told x => .told (told v x)
def dress (m : Machine E B A) : Machine E B A :=
  { m with share := sh, run := held v ∘ m.run, batch := Option.map (Option.map (batch v)) ∘ m.batch }
theorem dress_dress (v' sh') (m : Machine E B A) : dress v sh (dress v' sh' m) = dress v sh m := by
  unfold dress
  congr 1
  · funext r; simp only [comp]; cases m.run r <;> rfl
  · funext d; simp only [comp]; rcases m.batch d with _ | _ | _ <;> rfl
theorem ok_of_map {α β : Type} {f : α → β} {x : Result α} {b : β} (h : f <$> x = .ok b) : ∃ a, x = .ok a ∧ b = f a := by
  cases x with
  | ret a => rw [map_ok, Result.ok.injEq] at h; exact ⟨a, rfl, h.symm⟩
  | div => rw [show f <$> (Result.div : Result _) = Result.div from bind_tc_div ..] at h; simp at h
  | vis i c => rw [show f <$> (Result.vis i c : Result _) = _ from bind_tc_vis ..] at h; simp at h
variable (G : Refine.Graupel.Deployment) (X : graupel.Ext) (r : ℕ) (seed : Seed) (m : G.Machine)
open Refine.Graupel.GameStepWBase in
theorem after_map {α β ε ε' : Type} {c : Result (core.result.Result α ε)} {c' : Result (core.result.Result β ε')} {f : α → β} {g : ε → ε'}
    {ok' : β → G.Outcome} {ok : α → G.Outcome} {err err' : G.Outcome} {Φ : G.Outcome → G.Outcome} (hc : c' = onOk f g <$> c)
    (h : ∀ a, ok' (f a) = Φ (ok a)) (e : err' = Φ err) :
    Refine.Graupel.Deployment.after c' ok' err' = Φ (Refine.Graupel.Deployment.after c ok err) := by
  subst hc
  by_cases u : ∃ a, c = .ok (.Ok a)
  · obtain ⟨a, rfl⟩ := u
    rw [map_ok, onOk, after_ok rfl, after_ok rfl, h]
  · rw [Refine.Graupel.Deployment.after, Refine.Graupel.Deployment.after, dif_neg u, dif_neg, e]
    rintro ⟨y, hy⟩
    obtain ⟨_ | _, a, b⟩ := ok_of_map hy
    exacts [u ⟨_, a⟩, nomatch b]
theorem ok_map {α β : Type} {f : α → β} {c : Result α} {c' : Result β} (h : c' = f <$> c) :
    core.result.Result.Ok (E := Unit) <$> c' = onOk f id <$> core.result.Result.Ok (E := Unit) <$> c := by
  rw [h]
  exact (then_map ..).trans (Eq.symm (then_map _ c fun a => .ok (onOk f id a)))
/-- Each step but P1 and W1 on a key file. -/
theorem step_dress (x : Command _root_.Graupel.types ⊕ Option Bytes) (start : ∀ t, x ≠ .inl (.other (.inl t)))
    (plain : ∀ q ∈ x.getLeft?, ∀ h S msg y, q = .sign ⟨h, S, msg, y⟩ → ∀ f ∈ vector msg, ∀ a s, graupel.party.Approval.is_key_file ⟨a, s, f⟩ = .ok false) :
    G.step X r x seed (dress v sh m) = Prod.map id (dress v sh) (G.step X r x seed m) := by
  have put (h) : ({ dress v sh m with run := update (dress v sh m).run r (held v h) } : G.Machine) =
      dress v sh { m with run := update m.run r h } := by simp only [dress, comp_update]
  have keep (h d b) : ({ dress v sh m with
      run := update (dress v sh m).run r (held v h), batch := update (dress v sh m).batch d (some (Option.map (batch v) b)) } : G.Machine) =
      dress v sh { m with run := update m.run r h, batch := update m.batch d (some b) } := by simp only [dress, comp_update]; rfl
  have here : (dress v sh m).run r = held v (m.run r) := rfl
  unfold Refine.Graupel.Deployment.step
  dsimp only
  rw [here]
  rcases x with c | _ | y
  · cases e : m.run r <;> try rfl
    rcases c with _ | _ | ⟨h, S, msg, _ | ⟨d, I⟩⟩ | _ | (t | _) <;> try rfl
    · simp only [held]
      have : (dress v sh m).batch d = (m.batch d).map (·.map (batch v)) := rfl
      rw [this]
      rcases m.batch d with _ | _ | b <;> try rfl
      cases vector (requestBytes d I) <;> cases vector (numbers S) <;> cases f : vector msg <;> try rfl
      simp only [Option.map]
      by_cases c : h = ⟨m.table.pk, _root_.Graupel.committee G.T G.N⟩
      swap; · rw [if_neg c]; exact if_neg c
      rw [if_pos c]
      exact (if_pos c).trans (after_map G (@open_w X _ _ _ G.I v b _ _ (plain _ rfl _ _ _ _ rfl _ f _ _))
        (fun z => congrArg (Prod.mk _) (keep (.requested z.1) d none)) rfl)
    · exact (start t rfl).elim
  · have stop := congrArg (Prod.mk ((none, []) : Option Bytes × List (Note _root_.Graupel.types))) (put .idle)
    cases e : m.run r <;> simp only [held]
    · rfl
    iterate 3 exact stop
    · exact after_map G (ok_map (abandon ..)) (fun b => congrArg (Prod.mk _) (keep .idle _ (some b))) stop
    · exact after_map G (ok_map (abandon' ..)) (fun b => congrArg (Prod.mk _) (keep .idle _ (some b))) stop
  · have stop := congrArg (Prod.mk ((none, []) : Option Bytes × List (Note _root_.Graupel.types))) (put .idle)
    rcases ey : vector y with _ | y; · cases m.run r <;> simp only [held, ey] <;> rfl
    cases e : m.run r <;> simp only [held, ey]
    · rfl
    · exact after_map G (open_coin ..) (fun z => congrArg (Prod.mk _) (put (.opened z.1))) stop
    · refine after_map G (@commit_nonces X _ _ _ _ _ _ _ _) (fun z => ?_) stop
      by_cases c : m.batch (dig z.1.batch) = none
      · rw [if_pos c]
        exact (if_pos (by simp [dress, bound, c])).trans (congrArg (Prod.mk _) (keep (.bound z.1) _ none))
      · rw [if_neg c]
        exact (if_neg (by simpa [dress, bound] using c)).trans stop
    · exact after_map G (@finish X _ _ _ _ _ _ _) (fun b => congrArg (Prod.mk _) (keep .idle _ (some b))) stop
    · exact after_map G (@share_statistic X _ _ _ _ _ _ _ _) (fun z => congrArg (Prod.mk _) (put (.told z.1))) stop
    · exact after_map G (@respond X _ _ _ _ _ _ _ _) (fun z => congrArg (Prod.mk _) (keep .idle _ (some z.1))) stop
/-- P1, where the share gives the form f. -/
theorem start_dress (t) {k f} (hk : m.share = some k) (h : (if k.mark then k.report >>= fun r => @graupel.session.key_file_form X r.deref
      else .ok (alloc.vec.Vec.new U8)) = .ok f) :
    G.step X r (.inl (.other (.inl t))) seed (dress (alloc.vec.Vec.new U8) (some { k with mark := false }) m) =
      Prod.map id (dress (alloc.vec.Vec.new U8) (some { k with mark := false })) (G.step X r (.inl (.other (.inl t))) seed m) := by
  have here : (dress (alloc.vec.Vec.new U8) (some { k with mark := false }) m).run r = held (alloc.vec.Vec.new U8) (m.run r) := rfl
  unfold Refine.Graupel.Deployment.step
  dsimp only
  rw [here, hk]
  cases e : m.run r <;> try rfl
  simp only [held, dress]
  cases vector (taskBytes m.handle t); · rfl
  exact after_map G (@start X _ k (G.load m.table) _ (arr 48#usize seed) f h).1
    (fun z => congrArg (Prod.mk _) (by simp only [dress, comp_update]; rfl)) rfl

/-! ## The key file of each value -/
/-- The value of run r holds the file of its run, or of its batch once this has an identifier. -/
def Holds (known : Digest → Prop) (f : Bytes) (fb : Digest → Bytes) : Held E B A → Prop
  | .idle => True | .committed x => bytes x.signer.key_file.val = f | .opened x => bytes x.signer.key_file.val = f
  | .bound x => bytes x.signer.key_file.val = fb (dig x.batch) ∧ known (dig x.batch)
  | .requested x => bytes x.batch.signer.key_file.val = fb (dig x.batch.id) ∧ known (dig x.batch.id)
  | .told x => bytes x.batch.signer.key_file.val = fb (dig x.batch.id) ∧ known (dig x.batch.id)
def Files (m : Machine E B A) (fr : ℕ → Bytes) (fb : Digest → Bytes) : Prop :=
  (∀ r, Holds (m.batch · ≠ none) (fr r) fb (m.run r)) ∧ ∀ d b, m.batch d = some (some b) → dig b.id = d ∧ bytes b.signer.key_file.val = fb d
/-- The files of batches after a step from h to h' in a run with the file f. -/
def filing (f : Bytes) (fb : Digest → Bytes) : Held E B A → Held E B A → Digest → Bytes
  | .opened _, .bound y => update fb (dig y.batch) f | _, _ => fb
theorem Files.put {m : Machine E B A} {fr fr' fb fb' r} (h : Files m fr fb) (y) (c) (runs : ∀ q ≠ r, fr' q = fr q) (old : ∀ d, m.batch d ≠ none → fb' d = fb d ∧ c d ≠ none)
    (new : Holds (c · ≠ none) (fr' r) fb' y) (rest : ∀ d b, c d = some (some b) → m.batch d = some (some b) ∨ dig b.id = d ∧ bytes b.signer.key_file.val = fb' d) :
    Files { m with run := update m.run r y, batch := c } fr' fb' := by
  refine ⟨fun q => ?_, fun d b e => (rest d b e).elim (fun e => ⟨(h.2 d b e).1, (old d (by simp [e])).1 ▸ (h.2 d b e).2⟩) id⟩
  by_cases e : q = r
  · subst e; simpa only [update_self] using new
  have := h.1 q
  simp only [update_of_ne e, runs q e]
  cases z : m.run q <;> rw [z] at this <;> first | exact this | exact ⟨(old _ this.2).1 ▸ this.1, (old _ this.2).2⟩
open Refine.Graupel.GameStepWBase in
theorem after_one {α ε : Type} {c : Result (core.result.Result α ε)} {ok : α → G.Outcome} {err : G.Outcome} (P : G.Outcome → Prop)
    (h : ∀ a, c = .ok (.Ok a) → P (ok a)) (e : P err) : P (Refine.Graupel.Deployment.after c ok err) := by
  unfold Refine.Graupel.Deployment.after
  split
  exacts [h _ (Exists.choose_spec ‹_›), e]
theorem files_step {fr fb} (h : Files m fr fb) (x : Command _root_.Graupel.types ⊕ Option Bytes) (f : Bytes) (fresh : x.isLeft → m.run r = .idle)
    (form : ∀ k ∈ m.share, ∃ v, (if k.mark then k.report >>= fun r => @graupel.session.key_file_form X r.deref
      else .ok (alloc.vec.Vec.new U8)) = .ok v ∧ bytes v.val = f) : let y := G.step X r x seed m
    Files y.2 (if x.isLeft then update fr r f else fr) (filing (fr r) fb (m.run r) (y.2.run r)) := by
  have here := h.1 r
  let P (fr' : ℕ → Bytes) (z : G.Held) (y : G.Outcome) := Files y.2 fr' (filing (fr r) fb z (y.2.run r))
  have run {fr'} (y) (a : ∀ q ≠ r, fr' q = fr q) (b : Holds (m.batch · ≠ none) (fr' r) fb y) : Files { m with run := update m.run r y } fr' fb :=
    h.put y m.batch a (fun _ e => ⟨rfl, e⟩) b fun _ _ => .inl
  have known (d d') (b) (e : m.batch d ≠ none) : update m.batch d' (some b) d ≠ none := by
    by_cases z : d = d'
    · subst z; simp
    · rwa [update_of_ne z]
  have keep (b : graupel.party.Batch G.Eng G.Blk G.Att) (e : bytes b.signer.key_file.val = fb (dig b.id)) :
      Files { m with run := update m.run r .idle, batch := update m.batch (dig b.id) (some (some b)) } fr fb :=
    h.put _ _ (fun _ _ => rfl) (fun d e => ⟨rfl, known _ _ _ e⟩) trivial fun d b' z => by
      by_cases c : d = dig b.id
      · subst c; rw [update_self] at z; cases z; exact .inr ⟨rfl, e⟩
      · exact .inl (by rwa [update_of_ne c] at z)
  have ok' {α : Type} {c : Result α} {a} (e : core.result.Result.Ok (E := Unit) <$> c = .ok (.Ok a)) : c = .ok a := by
    obtain ⟨_, e, z⟩ := ok_of_map e; cases z; exact e
  have stop := run (fr' := fr) .idle (fun _ _ => rfl) trivial
  unfold Refine.Graupel.Deployment.step
  dsimp only
  rcases x with c | _ | y
  · have idle := fresh rfl
    have same : Files m (update fr r f) fb := by
      have := run (fr' := update fr r f) .idle (fun _ e => update_of_ne e ..) trivial
      rwa [← idle, update_eq_self] at this
    simp only [idle, Sum.isLeft, if_true, filing]
    rcases c with _ | _ | ⟨a, S, msg, _ | ⟨d, I⟩⟩ | _ | (t | _) <;> try exact same
    · dsimp only
      split; swap; · exact same
      rename_i b _ _ _ hb _ _ _
      split; swap; · exact same
      refine after_one G (fun y => Files y.2 _ fb) (fun z e => ?_) same
      obtain ⟨a, a'⟩ := @open_w_batch X _ _ _ _ _ _ _ _ e
      refine h.put _ _ (fun _ e => update_of_ne e ..) (fun d e => ⟨rfl, known _ _ _ e⟩) ?_ fun d' b' z => .inl ?_
      · simp only [Holds, a, a', (h.2 d b hb).1, update_self]; exact ⟨(h.2 d b hb).2, nofun⟩
      · by_cases c : d' = d
        · subst c; simp at z
        · rwa [update_of_ne c] at z
    · dsimp only
      split; swap; · exact same
      rename_i k _ hk _
      obtain ⟨v, e, hv⟩ := form k hk
      refine after_one G (fun y => Files y.2 _ fb) (fun z e' => run _ (fun _ e => update_of_ne e ..) ?_) same
      simp only [Holds, (@start X _ k _ _ _ v e).2 z e', update_self, hv]
  · simp only [Sum.isLeft, Bool.false_eq_true, if_false]
    cases e : m.run r <;> rw [e] at here <;> simp only [filing, update_self]
    · exact h
    iterate 3 exact stop
    · refine after_one G (fun y => Files y.2 fr fb) (fun b z => keep b ?_) stop
      rw [abandon_id _ (ok' z), ← here.1, abandon_file _ (ok' z)]
    · refine after_one G (fun y => Files y.2 fr fb) (fun b z => keep b ?_) stop
      rw [abandon_id' _ (ok' z), ← here.1, abandon_file' _ (ok' z)]
  · simp only [Sum.isLeft, Bool.false_eq_true, if_false]
    rcases ey : vector y with _ | y; · cases e : m.run r <;> simp only [ey, e, filing] <;> exact h
    cases e : m.run r <;> rw [e] at here <;> simp only [ey]
    · exact h
    · refine after_one G (fun y => Files y.2 fr fb) (fun z c => run _ (fun _ _ => rfl) ?_) stop
      simp only [Holds, open_coin_file c]; exact here
    · refine after_one G (P fr _) (fun z c => ?_) (by simpa only [P, update_self, filing] using stop)
      split; swap; · simpa only [P, update_self, filing] using stop
      rename_i free
      simp only [P, update_self, filing]
      refine h.put _ _ (fun _ _ => rfl) (fun d e => ⟨update_of_ne (fun a : d = dig z.1.batch => e (a ▸ free)) .., known _ _ _ e⟩) ?_ fun d' b' a => .inl ?_
      · simp only [Holds, update_self, @commit_nonces_file X _ _ _ _ _ _ _ _ c]
        exact ⟨here, nofun⟩
      · by_cases c : d' = dig z.1.batch
        · subst c; simp at a
        · rwa [update_of_ne c] at a
    · refine after_one G (fun y => Files y.2 fr fb) (fun b z => keep b ?_) stop
      rw [@finish_id X _ _ _ _ _ _ _ z, ← here.1, @finish_file X _ _ _ _ _ _ _ z]
    · refine after_one G (fun y => Files y.2 fr fb) (fun z c => run _ (fun _ _ => rfl) ?_) stop
      simp only [Holds, @share_statistic_id X _ _ _ _ _ _ _ _ c, @share_statistic_file X _ _ _ _ _ _ _ _ c]
      exact here
    · refine after_one G (fun y => Files y.2 fr fb) (fun b z => keep b.1 ?_) stop
      rw [@respond_id X _ _ _ _ _ _ _ _ z, ← here.1, @respond_file X _ _ _ _ _ _ _ _ z]
theorem key_file_iff (a : graupel.party.Approval) : graupel.party.Approval.is_key_file a ⦃ b => (b ↔ (bytes a.formatted.val).head? = some 255) ⦄ := by
  unfold graupel.party.Approval.is_key_file
  have e : (bytes a.formatted.val).head? = a.formatted.val.head?.map byte := by simp [bytes, List.head?_map]
  rw [e]
  step as ⟨b, hb⟩
  split
  · have : a.formatted.val = [] := by simp_all
    simp [this]
  · have hne : a.formatted.val ≠ [] := by simp_all
    obtain ⟨x, l, h⟩ := List.exists_cons_of_ne_nil hne
    step as ⟨y, hy⟩
    have : y = x := by simp [hy, h]
    subst this
    simp only [h, List.head?_cons, Option.map_some, Option.some.injEq, decide_eq_true_eq]
    constructor
    · rintro rfl; rfl
    · intro hh; exact UScalar.eq_of_val_eq (by have := congrArg Fin.val hh; simpa using this)
theorem form_ok {R} (hR : Reports X R) (k : graupel.key.KeyShare) :
    (k.report >>= fun r => @graupel.session.key_file_form X r.deref) ⦃ f => bytes f.val = 255 :: List.ofFn (R (reportBytes k)) ⦄ := by
  simp only [graupel.key.KeyShare.report]
  step with Keys.report_spec as ⟨r', hr'⟩
  have hl : r'.deref.length ≤ 2 ^ 24 := by
    rw [Slice.length, Rust.deref_val, ← bytes_length, hr']; simp [groupBytes]
  have := usize_big
  unfold graupel.session.key_file_form
  step as ⟨o1, e1⟩
  · simp [alloc.vec.Vec.with_capacity]; omega
  rw [show @graupel.hash.report X r'.deref = X.hash_report r'.deref from rfl]
  step with hR _ hl as ⟨d, hd⟩
  simp only [lift, bind_tc_ok]
  step as ⟨o2, e2⟩
  · rw [e1]; simp [alloc.vec.Vec.with_capacity]; omega
  rw [e2, e1, ← show _ = reportBytes k from (congrArg bytes (Rust.deref_val r')).trans hr', ← hd, dig, ofFn_fixed 64 _ (by simp)]
  simp [alloc.vec.Vec.with_capacity]; rfl

/-! ## W1 on a key file -/
section
variable {C : Refine.Graupel.Setting} {f : Bytes} (hv : bytes v.val = f)
include hv
theorem holds_batch {b s t w x y} (h : C.HoldsBatch b s t w x y) : ({ C with file := f } : Refine.Graupel.Setting).HoldsBatch (batch v b) s t w x y :=
  let ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _⟩, rest⟩ := h
  ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hv⟩, rest⟩
theorem ready {b x} (h : C.Ready b x) : ({ C with file := f } : Refine.Graupel.Setting).Ready (batch v b) x := by
  rcases x with _ | _ | _ <;> try exact h
  obtain ⟨s, b₀, h₁, h₂, rfl⟩ := h
  exact ⟨s, batch v b₀, holds_batch v hv h₁, h₂, by split <;> rfl⟩
theorem asked {z x y} (h : C.Requested z x y) : ({ C with file := f } : Refine.Graupel.Setting).Requested (requested v z) x y := by
  cases x <;> rcases y with _ | _ | _ <;> try exact h
  obtain ⟨h₁, h₂, s, h₃, rest⟩ := h
  exact ⟨h₁, h₂, s, holds_batch v hv h₃, rest⟩
end
end Field
end Refine.GraupelReshare
