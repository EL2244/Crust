import MoulinMajority.Sealed.Identify.Proof.CheckedPlan
import MoulinMajority.Sealed.Identify.Proof.LabelTop
/-! # The helpers of each logged phase have sent the echo that commits -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}

/-- A process that seals a message on a reply and drops its batch has sent the echo that commits. -/
theorem sealed_dead {g : (x : Want G) → x.Ans} {l armed r handed tags sum list u} {a b : Proc G}
    (e : eval g (a.take j D l armed (.reply r handed tags sum list)) = some (.sealed u, b)) (d : b.live = false) : commits b.memory ∧ b.rid = a.rid := by
  unfold Proc.take at e
  split at e
  · cases e
  rename_i lv
  dsimp only at e
  split at e
  swap; · cases e
  unfold Proc.reply at e; dsimp only at e; rw [eval_bind] at e
  split at e
  · cases e
  have tail {P : Prop} (q : Steps G Bool) (f : Bool → Steps G (Option (Word G × Proc G))) (hf : ∀ v, eval g (f v) = some (.sealed u, b) → P) :
      eval g (q >>= f) = some (.sealed u, b) → P := fun v => hf _ (eval_bind .. ▸ v)
  split at e <;> refine tail _ _ (fun v e => ?_) e <;> split at e
  any_goals cases e
  all_goals
    simp only [eval_bind, Proc.inner, eval_via] at e
    split at e
    · simp only [eval_bind, eval_pure] at e; cases e
      exact ⟨by simpa using (by simpa using d : _ ∧ _).2, rfl⟩
    · cases e
    · split at e <;> cases e
/-- Each honest helper has dropped its batch after the echo that commits. -/
def Gone (t : Task G) (c : Party G → ℕ) (rid : Dig) (z : St D) : Prop := ∀ j ∈ (t.parties \ t.signers) \ G.corrupt,
  ∃ a, proc z j (c j) = some a ∧ a.live = false ∧ a.t = t ∧ a.rid = rid ∧ commits a.memory
theorem gone_one {o : Table G} {p rid} : Steady o fun z : St D => ∃ a, proc z j p = some a ∧ a.live = false ∧ a.t = t ∧ a.rid = rid ∧ commits a.memory :=
  steady_proc fun _ _ _ _ _ _ _ e v => by unfold Proc.take at e; rw [if_pos (by simp [v.1])] at e; cases e
theorem gone_steady {o : Table G} {rid} : Steady o (Gone (D := D) t c rid) := Steady.all fun _ _ => gone_one
theorem opened_sealed {o : Table G} {s last y} : Gives o (h.opened (D := D) dec t s last c y) m z fun r _ _ => ∀ f, r = .inr f → ∀ j ∈ s, ∃ u, y j = .sealed u := by
  by_cases all : ∀ j ∈ s, ∃ u, y j = .sealed u
  · exact (show Gives o _ m z fun _ _ _ => True from Wp.trivial).mono fun _ _ _ _ _ _ => all
  unfold Record.opened unwrapped
  refine Gives.bind ?_
  dsimp only
  rw [if_pos (by_contra fun n => all fun j hj => (sorted_none n hj).2.2.imp fun _ u => u.1)]
  exact Gives.pure (Gives.pure nofun)
theorem next_gone (hG : G.Ok) (hb : t.Batch) {x s} (b : Base w z) (tied : Tied w t h e c m z) (len : h.log.rounds.length = lock t)
    (valid : ∀ j ∈ taggers t h.log.rounds.length \ G.corrupt, Valid w t h e j (x j)) {i k} (go : (t.plan.party t i).after h.log.gots = .send s k) :
    Gives w.o (give (taggers t h.log.rounds.length) false c x >>= opening (D := D) dec t c s h) m z fun r _ z' => ∀ y, r = .inr y → Gone t c y.1.rid z' := by
  have two := tied.two
  have tg := taggers_early len.le
  have procs := tied.procs
  rw [tg] at valid procs ⊢
  have : Nonempty (Proc G) := ⟨{ t := t, source := (0, 0), nonce := 0 }⟩
  choose! a ha wa using fun j hj => (procs j hj).2
  choose u κ hu using fun j => gots_as_heard h ▸ follows hG hb (gots_as_heard h ▸ go) j
  refine Gives.bind ((give_rule b fun j hj => ⟨(procs j hj).1, ha j hj⟩).mono fun y m₁ z₁ ⟨armed, b₁, le, em', tr, heard, pr⟩ => ?_)
  have now : ∀ j, (j ∈ (t.parties \ t.signers) \ G.corrupt ∧ ∃ v, y j = .sealed v) →
      ∃ a, proc z₁ j (c j) = some a ∧ a.live = false ∧ a.t = t ∧ a.rid = h.rid ∧ commits a.memory := fun j ⟨hj, v, ev⟩ => by
    obtain ⟨hp, hs⟩ := mem_sdiff.1 (mem_sdiff.1 hj).1
    have hj' : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨hp, (mem_sdiff.1 hj).2⟩
    have ne : y j ≠ .nothing := by rw [ev]; nofun
    have said := ((heard j hj').resolve_left fun u => ne u.1).1
    dsimp only at said
    rcases takes (last := true) hG hb tied len.le hj' (wa j hj') (valid j hj') (hu j)
      (iff_of_true rfl ⟨hs, (locks hb hp (hu j)).2 (by rw [length_gots, len])⟩) (armed j) with ⟨i, -, a', r⟩ | ⟨a', r, l₁, l₂, -⟩
    · rw [r, ev] at said; cases said
    obtain ⟨_, -, tags, sum, list, ex, -⟩ := valid j hj'
    have p := (pr j hj').resolve_left fun u => ne u.1
    simp only [r, Option.elim_some] at p
    rw [ex] at r
    obtain ⟨cm, er⟩ := sealed_dead r l₁
    exact ⟨_, p, l₁, l₂, er.trans (wa j hj').rid, cm⟩
  rw [opening, if_neg (by omega), tg]
  exact Gives.map (opened_sealed.both (Steady.all fun _ _ => gone_one) now fun r _ _ u v y ey j hj => by
    rcases r with r | r <;> cases ey
    exact u j ⟨hj, v _ rfl j (mem_sdiff.1 (mem_sdiff.1 hj).1).1⟩)
theorem early_gone (hG : G.Ok) (hb : t.Batch) (reads : Reads D dec) (key : KeyInfo) {i} (hi : i ∈ t.signers) (p : PreCommit G (PrepResult G)) :
    ∀ (h : Record G) (e : Seat G) x m (z : St D), Base w z → p = (t.plan.party t i).after h.log.gots →
      (Fresh w t h e c x m z ∨ Tied w t h e c m z ∧ ∀ j ∈ taggers t h.log.rounds.length \ G.corrupt, Valid w t h e j (x j)) →
      (lock t < h.log.rounds.length → Gone t c h.rid z) →
      Gives w.o (early (D := D) dec t key c p h x) m z fun y m' z' => Clashed w m' ∨ ∀ κ h' x', y = .inr (κ, h', x') → lock t < h'.log.rounds.length → Gone t c h'.rid z' := by
  have pi := signers_sub hi
  have big := lock_le t
  have left {γ : Type} {q : Coordinator D (Finding G)} {m z} : Gives w.o ((Sum.inl <$> q : Coordinator D (Finding G ⊕ PrepResult G × Record G × γ))) m z fun y m' z' =>
      Clashed w m' ∨ ∀ κ h' x', y = .inr (κ, h', x') → lock t < h'.log.rounds.length → Gone t c h'.rid z' :=
    Gives.map ((show Gives w.o _ m z fun _ _ _ => True from Wp.trivial).mono fun _ _ _ _ => .inr nofun)
  induction p with
  | ask x k => exact x.elim
  | done κ => exact fun h e x m z _ _ _ g => Gives.pure (.inr fun _ _ _ u => by cases u; exact g)
  | fail => exact fun h e x m z _ _ _ _ => left
  | send s k ih =>
    intro h e x m z b q st _
    have few : h.log.rounds.length ≤ lock t := length_gots h ▸ (shape hb pi q.symm).2.2.2.1
    rw [early_send, ← LawfulMonad.bind_assoc]
    have gone : Gives w.o (give (taggers t h.log.rounds.length) false c x >>= opening (D := D) dec t c s h) m z fun r _ z' =>
        h.log.rounds.length = lock t → ∀ y, r = .inr y → Gone t c y.1.rid z' := by
      by_cases len : h.log.rounds.length = lock t
      · have st := st.resolve_left fun ⟨_, u, _⟩ => by rw [u] at len; simp at len; omega
        exact (next_gone hG hb b st.1 len st.2 q.symm).mono fun _ _ _ u _ => u
      · exact (show Gives w.o _ m z fun _ _ _ => True from Wp.trivial).mono fun _ _ _ _ u => (len u).elim
    refine Gives.bind (((st.elim (first_rule hG hb b) fun st => next_rule hG hb reads hi q.symm b st.1 st.2).and gone).mono fun r m₁ z₁ ⟨⟨b₁, u⟩, gn⟩ => ?_)
    rcases r with f | ⟨h₁, y⟩
    · exact Gives.pure (.inr nofun)
    rcases u with u | ⟨-, lg, op⟩
    · exact (spares_closing m₁ z₁ b₁).mono fun _ _ _ v => .inl (u.mono v.2.1)
    dsimp only at lg op ⊢
    rw [← lg] at q few gn ⊢
    generalize ho : h₁.log.rounds.getLast?.elim ({} : Broadcast G) (·.2.broadcast) = old
    have one : h₁.log.rounds ≠ [] := by
      rw [lg]; rcases st with ⟨_, u, _⟩ | st
      · simp [u]
      · intro u; simpa [u] using st.1.two
    refine Gives.bind (further_rule hG hb fun r fm => ?_)
    set v := viewOf t h₁ (fun j => (y j).1.1) r h₁.log.rounds.length
    obtain ⟨names, rd⟩ : ∃ names, Reading w.o (if h₁.log.rounds.length = 3 then h₁.unbound (D := D) t old.audited y else pure []) names := by
      split_ifs with three
      · obtain ⟨l, y₀, el⟩ := (List.eq_nil_or_concat' h₁.log.rounds).resolve_left one
        obtain ⟨a₁, a₂, a₃⟩ := op.shown three y₀ (by simp [el])
        rw [el, List.getLast?_concat] at ho
        subst ho
        exact (unbound_rule a₁ a₂ a₃).imp fun _ u => u.1
      · exact ⟨[], .pure _⟩
    refine ite_rule (Gives.bind (rd _ _ _ ?_))
    dsimp only
    by_cases nn : names ≠ []
    · rw [if_pos nn]
      exact Gives.pure (.inr nofun)
    rw [if_neg nn, taggers_early few]
    refine Gives.bind (wrap_reading _ _ _ _ _ _ ?_)
    dsimp only
    set list := only t.parties fun j => (w.o (.inr (.hash (.part (v.priv j).received (fun i => (y i).1.2.2 j) (y j).2))) : Dig)
    set h₂ : Record G := { h₁ with th := w.o (.inr (.hash (.view h₁.th v.broadcast list))), log.rounds := h₁.log.rounds ++ [(fun j => (y j).1.1, v)] }
    have st₂ : Step h₁ h₂ e { e with old := h₁.th } (fun j => (y j).1.1, v) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have td := op.tied h₂ v st₂ fm
    have n₂ : h₂.log.rounds.length = h₁.log.rounds.length + 1 := by simp [st₂.rounds]
    split_ifs with bad
    · exact left
    refine ih _ _ h₂ _ _ m₁ z₁ b₁ (by rw [st₂.gots.2, PartySteps.after_append, ← q]; exact (PartySteps.after_nil _).symm) (.inr ⟨td, fun j hj => ?_⟩)
      fun lt => gn (by omega) (h₁, y) rfl
    have hj' : j ∈ t.parties \ G.corrupt := sdiff_subset_sdiff (by unfold taggers; split_ifs; exacts [signers_sub, Subset.refl _]) (Subset.refl _) hj
    have tg : taggers t (h₂.log.rounds.length - 1) = t.parties := by rw [n₂, Nat.add_sub_cancel]; exact taggers_early few
    refine ⟨(fun j => (y j).1.1, v), by simp [st₂.rounds], _, _, list, rfl, if_pos (mem_sdiff.1 hj').1, ?_, ?_, fun i hi' u κ g ec hs => ?_⟩
    · rw [op.sums j hj', tg, n₂]; simp only [Nat.add_right_cancel_iff (n := 1) (k := 1)]
    · rw [tg, only_only]
    · exact op.tags i hi' u κ (st₂.gots.1 ▸ g) ec j hs
/-- The helpers are gone under the identifier of the signers. -/
def Aid (t : Task G) (c : Party G → ℕ) (z : St D) : Prop := ∃ rid, Gone t c rid z ∧ ∀ j ∈ t.signers \ G.corrupt, ∃ a, proc z j (c j) = some a ∧ a.depth ≠ 0 ∧ a.rid = rid
theorem aid_steady {o : Table G} : Steady o (Aid (D := D) t c) := by
  have one (rid : Dig) : Steady o fun z : St D => Gone t c rid z ∧ ∀ j ∈ t.signers \ G.corrupt, ∃ a, proc z j (c j) = some a ∧ a.depth ≠ 0 ∧ a.rid = rid :=
    gone_steady.and (Steady.all fun _ _ => steady_proc fun _ _ _ _ _ _ b e v => ⟨(take_deep (b := b) e v.1).1, (take_deep (b := b) e v.1).2.2.trans v.2⟩)
  exact ⟨fun x z ⟨r, u⟩ => ⟨r, (one r).1 x z u⟩, fun x z ⟨r, u⟩ => ⟨r, (one r).2 x z u⟩⟩
def Aids (z : St D) : Outcome G → Prop | .load .. => True | .phase t c .. => Aid t c z
theorem aids_steady {o : Table G} (l : List (Outcome G)) : Steady o fun z : St D => ∀ e ∈ l, Aids z e := Steady.all fun e _ => by
  cases e
  exacts [⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩, aid_steady]
theorem phases_of {o : Table G} {pub i part} (n : ℕ) : ∀ {p signed m} {z : St D},
    Gives o (phasesKept (D := D) dec t pub i c h part n p signed) m z fun y _ _ => ∀ e ∈ y.2, Of t c e := by
  induction n with
  | zero => exact Gives.pure nofun
  | succ n ih =>
    intro p signed m z
    rw [phasesKept]
    refine Gives.bind (Gives.hear fun a z₁ _ => ?_)
    split
    swap
    · exact Gives.pure nofun
    refine Gives.bind ((show Gives o _ _ _ fun _ _ _ => True from Wp.trivial).mono fun ⟨y, got⟩ m₂ z₂ _ => ?_)
    rcases y with y | y
    · exact Gives.pure nofun
    exact Gives.bind (Gives.hear fun a z₃ _ => Gives.bind (ih.mono fun _ _ _ u => Gives.pure fun e he => (List.mem_cons.1 he).elim (fun v => v ▸ ⟨rfl, rfl⟩) (u e)))
theorem rest_of {o : Table G} {pub i key n κ x} : Gives o (restKept (D := D) t h dec pub i key c n κ x) m z fun y _ _ => ∀ e ∈ y.2, Of t c e := by
  refine Gives.bind ((show Gives o _ _ _ fun _ _ _ => True from Wp.trivial).mono fun y m₁ z₁ _ => ?_)
  rcases y with y | ⟨_ | p, h'⟩
  · exact Gives.pure nofun
  · exact Gives.pure fun e he => by cases List.mem_singleton.1 he; trivial
  · exact Gives.bind ((phases_of n).mono fun _ _ _ u => Gives.pure fun e he => (List.mem_cons.1 he).elim (fun v => v ▸ trivial) (u e))
theorem batch_aid (hG : G.Ok) (reads : Reads D dec) {S : List (Party G)} {key K i n} (ok : (Task.batch S.toFinset key K).Ok)
    (hi : i ∈ (Task.batch S.toFinset key K).signers) (b : Base w z) :
    Gives w.o (batchKept (D := D) dec w.pub.1 S i key K n) m z fun y m' z' => Clashed w m' ∨ ∀ e ∈ y.2, Aids z' e := by
  rw [batchKept]
  refine Gives.bind (Gives.hear fun a z₁ fr => Gives.bind (Gives.modify ?_))
  have b₁ : Base w z₁ := base_steady.free fr b
  refine Gives.bind ((start_rule (t := .batch S.toFinset key K) (c := a.proc) (z := z₁) rfl b₁ fun j hj =>
    List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩)).mono fun x m₂ z₂ ⟨b₂, le, eqm, tr, _, said⟩ => ?_)
  dsimp only
  split
  · exact Gives.pure (.inr nofun)
  rename_i none
  have hb : (Task.batch S.toFinset key K).Batch := ⟨ok, _, _, _, rfl⟩
  refine Gives.bind (Gives.point (Gives.bind (Gives.point (Gives.bind (Gives.point (Gives.bind ?_))))))
  have go {h e x p} (q : p = ((Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i).after h.log.gots) (fr : Fresh w (.batch S.toFinset key K) h e a.proc x m₂ z₂) :=
    ((early_rule hG hb reads key hi p h e x m₂ z₂ b₂ q (.inl fr)).and (early_gone hG hb reads key hi p h e x m₂ z₂ b₂ q (.inl fr) fun lt => by
      obtain ⟨_, u, -⟩ := fr
      have := lock_le (Task.batch S.toFinset key K); rw [u] at lt; simp at lt; omega))
  refine (go (e := ⟨a.source, _, 0⟩) (by generalize Plan.party _ _ _ = p; cases p <;> first | rfl | exact (PartySteps.after_nil _).symm)
    ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩).both base_steady b₂ fun y m₃ z₃ b₃ ⟨u, gn⟩ => ?_
  · exact funext fun j => by simp only [only]; split_ifs <;> rfl
  · rcases said j hj with ⟨e, -⟩ | ⟨u, e, -, adm, p⟩
    · exact absurd e (sorted_none none (mem_sdiff.1 hj).1).1
    · refine ⟨by rw [eqm]; exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 (mem_sdiff.1 hj).1, rfl⟩), adm, p.trans ?_⟩
      simp only [only, if_pos (mem_sdiff.1 hj).1, e]
  rcases y with f | ⟨κ, h', x'⟩
  · exact Gives.pure (.inr nofun)
  have clash (cl : Clashed w m₃) := clashed_kept (Q := fun y _ z' => ∀ e ∈ y.2, Aids z' e) (rest_eq (t := .batch S.toFinset key K) (h := h') (dec := dec) (c := a.proc) (pub := w.pub.1)
    (i := i) (key := key) (n := n) (κ := κ) (x := x')) spares_rest b₃ cl
  rcases u with u | ⟨-, e', tied, valid, done, len⟩
  · exact clash u
  rcases gn with u | gn
  · exact clash u
  have aid : Aid (.batch S.toFinset key K) a.proc z₃ := ⟨h'.rid, gn _ _ _ rfl (by omega), fun j hj =>
    let ⟨a, ha, nr⟩ := tied_near hG hb hi tied done len hj; ⟨a, ha, nr.deep, nr.2.1⟩⟩
  refine rest_of.both aid_steady aid fun _ _ _ u v => .inr fun e he => ?_
  have := v e he
  cases e with
  | load => trivial
  | phase => obtain ⟨rfl, rfl⟩ := this; exact u
theorem life_aid (hG : G.Ok) (reads : Reads D dec) {key : KeyInfo} {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k) (n : ℕ) {p : Selector G} (hz : Base w z) (hp : Two p) :
    Gives w.o (lifetimeKept (D := D) dec w.pub.1 key k n p) m z fun y m' z' => Clashed w m' ∨ ∀ e ∈ y.2, Aids z' e := by
  induction n generalizing p z m with
  | zero => exact Gives.pure (.inr nofun)
  | succ n ih =>
    rw [lifetimeKept]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have h₁ : Base w z₁ := base_steady.free hf hz
    change Gives w.o _ m z₁ _
    split
    swap
    · exact Gives.pure (.inr nofun)
    rename_i p₁ i W e
    have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
    have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨hA, -, -, hon⟩ := Packed.Bound.pick_prefix e2
    have ok : (Task.batch (i :: W).toFinset key ((if p₁.failed then 4 else k : ℕ) : Size)).Ok :=
      ⟨fun j hj => hon j (hA.subset (List.mem_toFinset.1 hj)), ⟨i, by simp [Task.parties]⟩, pick_size' hp e2, by
        dsimp only; split_ifs
        exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    subst e1
    obtain ⟨okw, keep, -⟩ := Packed.Bound.widen_task e2 ok
    generalize hw : (p.pick key.committee a.search).1.widen key.committee (i :: W) = sw at okw keep ⊢
    rcases sw with ⟨S, k', w'⟩
    dsimp only at okw keep ⊢
    have hi : i ∈ (Task.batch S.toFinset key ⟨if (p.pick key.committee a.search).1.failed then 4 else k, k', w'⟩).signers := by
      rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
    refine Gives.bind (((batch_aid hG reads okw hi h₁).and (Gives.unmap batch_eq (batch_rule hG reads okw hi h₁))).both base_steady h₁
      fun ⟨⟨y, b⟩, l⟩ m₂ z₂ h₂ ⟨u, h⟩ => Gives.bind ?_)
    have clash (cl : Clashed w m₂) {q} : Gives w.o (lifetimeKept (D := D) dec w.pub.1 key k n q) m₂ z₂ fun _ m' _ => Clashed w m' :=
      (clashed_kept (Q := fun _ _ _ => False) (lifetime_eq _ _) spares_lifetime h₂ cl).mono fun _ _ _ a => a.resolve_right id
    rcases u with cl | u
    · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
    rcases h with cl | ⟨-, h⟩
    · exact (clash cl).mono fun _ _ _ a => Gives.pure (.inl a)
    have two : Two (p.after key.committee a.search b) := by cases b <;> exact fun e he => hp e (pick_disputes _ p a.search ▸ he)
    have go {q} (two : Two q) : Gives w.o (lifetimeKept (D := D) dec w.pub.1 key k n q) m₂ z₂ fun y m' z' => Clashed w m' ∨ ∀ e ∈ l ++ y.2, Aids z' e :=
      (ih h₂ two).both (aids_steady _) u fun _ _ _ r v => v.imp_right fun v e he => (List.mem_append.1 he).elim (r e) (v e)
    rcases y with _ | y
    · exact (go (q := p.after key.committee a.search b) two).mono fun _ _ _ a => Gives.pure a
    refine (go (q := (p.after key.committee a.search b).note key.committee (i :: W) y) fun e he => ?_).mono fun _ _ _ a => Gives.pure a
    rw [(note_fields _ _ _ _).2.1] at he
    refine (((foldl_addNew _ _).2 e).1 he).elim (two e) fun u => ?_
    rcases h y rfl with h' | ⟨-, h'⟩
    · exact (h'.2.1 e u).1
    · rw [h'] at u; cases u
theorem ends_aid (hG : G.Ok) (reads : Reads D dec) (B : Cheaters D) (n) (o : Table G) : ∀ y ∈ (fixed o ((model D).play G.corrupt (B.kept dec n))).support,
    (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨ ∃ tr, ∀ e ∈ y.1.1.2, Aids (y.2, tr) e := fun y hy => by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨w, r, rfl, e₁, e₂, kept, -, -⟩ := setup_ends hs
  dsimp only at e₁ e₂ hy
  subst e₁ e₂
  have b₀ : Base w (first' w) := ⟨rfl, fun i => by simp [first', Log.Corrupt], fun _ => rfl, kept⟩
  rw [kept_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  have g : Gives w.o (whole' (D := D) dec w.pub.1 n) {} (first' w) fun y m z => Base w z ∧ (Clashed w m ∨ ∀ e ∈ y.2.2, Aids z e) :=
    Gives.bind (Gives.hear fun a z' fr => by
      have b := base_steady.free fr b₀
      refine Gives.bind ((life_aid (p := {}) hG reads ?_ n b nofun).both base_steady b fun _ _ _ b u => ⟨b, u⟩)
      split_ifs with e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; omega
      · omega)
  obtain ⟨tr, b, q⟩ := Wp.sound B g _ u hu
  refine q.imp (fun ⟨x, a, c⟩ => ⟨x, a, ?_⟩) fun v => ⟨tr, v⟩
  rw [show (fun i => (u.2.state i).1.2.1) = w.keys from funext fun i => by rw [b.st i]; rfl]; exact c
theorem logHelped : LogHelped := fun G V D dec B n _ _ hG reads gr hv hM =>
  clash_by hG gr hv hM (tally_kept B n) _ (fun _ _ => trivial) fun o y m ⟨e, he, bad⟩ => by
    obtain ⟨w, tr, L, rfl, b, u⟩ := ends_kept hG reads B n o y m
    refine u.elim id fun u => (ends_aid hG reads B n w.o y m).resolve_right fun ⟨tr', v⟩ => bad ?_
    have s := u.2.out hG e he
    have a := v e he
    rw [show y.2.log.pub = w.pub from b.pub]
    cases e with
    | load => trivial
    | phase t c =>
      obtain ⟨rid, gn, sg⟩ := a
      refine ⟨s.1, fun j hj => ?_⟩
      obtain ⟨a, ha, -, et, er, cm⟩ := gn j hj
      refine ⟨a, ha, et, cm, fun i hi a' ha' => ?_⟩
      obtain ⟨a'', ha'', -, er'⟩ := sg i hi
      cases (Option.mem_def.1 ha').symm.trans ha''
      exact er.trans er'.symm
end MoulinMajority.Sealed.Identify.Sure
