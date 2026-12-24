import Refine.Freshet.Statement.Prepare.Signer
import Refine.Freshet.Proof.Carry.Forged
import Refine.Freshet.Proof.Carry.Simple
import Refine.Freshet.Proof.Carry.Votes.Claim
/-! # What a finalization excludes -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas.Code (value)
open _root_.RangeKeys (leaves_any leaves_bind leaves_map leaves_mono)
namespace Safety
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {s : State Y}

/-- Two sets of N - 2f honest parties meet. -/
theorem meet (ok : Y.Ok) {S S' : Finset (Party Y)} (h : ∀ i ∈ S, i ∉ Y.C) (h' : ∀ i ∈ S', i ∉ Y.C) (c : ¬ S.card < Y.s.n - 2 * Y.s.f)
    (c' : ¬ S'.card < Y.s.n - 2 * Y.s.f) : ∃ i ∈ S, i ∈ S' := by
  by_contra none
  have apart : Disjoint S S' := Finset.disjoint_left.2 fun i hi hi' => none ⟨i, hi, hi'⟩
  have := Finset.card_le_card (Finset.union_subset (fun i hi => Finset.mem_compl.2 (h i hi)) fun i hi => Finset.mem_compl.2 (h' i hi))
  rw [Finset.card_union_of_disjoint apart, Finset.card_compl, Fintype.card_fin, ok.corrupt] at this
  have hf : Y.s.f = (Y.s.n - 1) / 3 := rfl
  have := ok.size.1
  omega
/-- Messages of one view under one note have one place. -/
theorem view_same {M M' : Bytes} (h : SameView Y M M') : Y.view M = Y.view M' := by
  obtain ⟨κ, v, h, h'⟩ := h
  have read {τ : Terms} {M v} : τ.viewOf M = .ok v ↔ 9 + τ.note.length ≤ M.length ∧ M[8]!.val = τ.note.length ∧
      Refine.RangeKeys.Spec.cut M 9 τ.note.length = τ.note ∧ numberAt M 0 8 = v := by
    unfold Terms.viewOf
    split
    · next c => exact ⟨nofun, fun d => by rcases c with c | c | c; exacts [absurd d.1 (by omega), absurd d.2.1 c, absurd d.2.2.1 c]⟩
    · next c =>
      simp only [not_or, not_lt, not_not] at c
      exact ⟨fun e => ⟨c.1, c.2.1, c.2.2, Except.ok.inj e⟩, fun d => congrArg _ d.2.2.2⟩
  have one {M M'} (h : ((shapeOf (Y.sh κ)).terms []).viewOf M = .ok v) (h' : ((shapeOf (Y.sh κ)).terms []).viewOf M' = .ok v) {τ : Terms} {u}
      (e : τ.viewOf M = .ok u) : τ.viewOf M' = .ok u := by
    obtain ⟨-, a2, a3, a4⟩ := read.1 h
    obtain ⟨b1, b2, b3, b4⟩ := read.1 h'
    obtain ⟨-, c2, c3, c4⟩ := read.1 e
    have len := c2.symm.trans a2
    rw [len] at c3
    exact read.2 (by rw [len]; exact ⟨b1, b2, b3.trans (a3.symm.trans c3), b4.trans (a4.symm.trans c4)⟩)
  have same (τ : Terms) (p : ℕ) : (τ.viewOf M >>= τ.place = .ok p) = (τ.viewOf M' >>= τ.place = .ok p) := by
    refine propext ⟨fun e => ?_, fun e => ?_⟩ <;> obtain ⟨u, e1, e2⟩ := Run.ok_of_bind e
    · rw [one h h' e1]; exact e2
    · rw [one h' h e1]; exact e2
  simp only [Setting.view, same]
theorem same_symm {M M' : Bytes} (h : SameView Y M M') : SameView Y M' M := let ⟨κ, v, a, b⟩ := h; ⟨κ, v, b, a⟩

/-! ## What one move adds -/

/-- The move keeps the group or makes it, and it adds no vote, a notarize vote, or a finalize vote that its reply shows. -/
def Adds (x : Move Y) (s : State Y) (u : x.Reply × State Y) : Prop :=
  (u.2.votes = s.votes ∧ u.2.finals = s.finals ∧ u.2.fooled = s.fooled ∧ heard x u.1 = []) ∨
  (∃ κ l M, u.2.votes = (κ, l, false, M) :: s.votes ∧ u.2.finals = s.finals ∧ u.2.fooled = s.fooled ∧ heard x u.1 = []) ∨
  ∃ κ l pk M, l ∉ Y.C ∧ u.2.votes = (κ, l, true, M) :: s.votes ∧ u.2.finals = (l, pk, M) :: s.finals ∧
    u.2.fooled = (s.fooled ∨ s.Few κ false M) ∧ heard x u.1 = [(l, M)]
theorem heard_none {κ} {l : Party Y} {c} {y : Said × More Y} (h : ∀ M b v, c = .finalize M b → y.1 ≠ some (.ok v)) : heard (.ask κ l c) y = [] := by
  cases c <;> try rfl
  rw [heard]
  split
  · next e => exact absurd e (h _ _ _ rfl)
  · rfl
theorem closed_adds {g κ l c R p p' r} (hl : l ∉ Y.C) (H : ∀ M b v, c = .finalize M b → r = some (.ok v) → ∃ τ h, p.read = .voter τ h) {y : Said}
    (hy : (∃ v, y = some (.ok v)) ↔ ∃ v, r = some (.ok v)) :
    Adds (.ask κ l c) s ((y, (Frame.closed g T a s κ l c R p p' r).1), (Frame.closed g T a s κ l c R p p' r).2) := by
  have quiet (more : More Y) (n : ∀ M b τ h v, c = .finalize M b → p.read = .voter τ h → r = some (.ok v) → False) :
      heard (.ask κ l c) (y, more) = [] := heard_none fun M b v e e' => by
    obtain ⟨w, hw⟩ := hy.1 ⟨v, e'⟩
    obtain ⟨τ, h, e''⟩ := H M b w e hw
    exact n _ _ _ _ _ e e'' hw
  unfold Frame.closed
  dsimp only
  generalize p.read = x at quiet
  generalize p'.read = x'
  split
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl, quiet _ nofun⟩
  · exact .inl ⟨rfl, rfl, rfl, quiet _ nofun⟩
  · obtain ⟨v, rfl⟩ := hy.2 ⟨_, rfl⟩
    exact .inr (.inr ⟨κ, l, _, _, hl, rfl, rfl, rfl, rfl⟩)
  · exact .inr (.inl ⟨κ, l, _, rfl, rfl, rfl, rfl⟩)
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · rename_i no _ _
    exact .inl ⟨rfl, rfl, rfl, quiet _ fun _ _ _ _ _ e e' e'' => no _ _ _ _ _ e' e e''⟩
omit [Lock] in
theorem signed_ok {Q : Type} {V : Q → Type} (sign : Bytes → Prog Q V Bytes) (r : Told) :
    Leaves (fun y => (∃ v, y = some (.ok v)) ↔ ∃ v, r = some (.ok v)) (signed sign r) := by
  unfold signed
  split
  · exact leaves_map _ fun _ => iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  · rcases r with _ | _ | _
    · exact iff_of_false nofun nofun
    · exact iff_of_false nofun nofun
    · exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
omit [Lock] in
theorem final_voter [Ext] {grp sh me seed lasting} {p p' : Proc} {M b v} (h : value (run grp sh me seed lasting p (.finalize M b)) = some (p', some v)) :
    ∃ τ u, p.read = .voter τ u := by
  cases p
  case voter => exact ⟨_, _, rfl⟩
  all_goals cases (Run.value_ok (x := (_, none)) rfl).symm.trans h
theorem host_adds (x : Move Y) (s : State Y) : Leaves (Adds x s) (host T a k x s) := by
  cases x with
  | enrol keys =>
    show Adds ..
    split
    · split <;> exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | sign i m => rw [host]; split; exacts [leaves_map _ fun _ => .inl ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, rfl⟩]
  | ask κ l c =>
    have none {s' : State Y} (e : s'.votes = s.votes ∧ s'.finals = s.finals ∧ s'.fooled = s.fooled) : Adds (.ask κ l c) s ((none, none), s') :=
      .inl ⟨e.1, e.2.1, e.2.2, heard_none nofun⟩
    rw [host]; split
    · split
      · exact none ⟨rfl, rfl, rfl⟩
      · next hc =>
        refine leaves_any _ fun R => ?_
        dsimp only
        generalize e : value _ = v
        rcases v with _ | ⟨p', r⟩
        · exact none ⟨rfl, rfl, rfl⟩
        · rw [Option.elim_some, Frame.closes_eq]; split
          · exact none ⟨rfl, rfl, rfl⟩
          · refine leaves_bind (signed_ok _ r) fun y hy => closed_adds (not_or.1 hc).1 (fun M b v e1 e2 => ?_) hy
            subst e1 e2
            exact @final_voter (Y.X _) _ _ _ _ _ _ _ _ _ _ e
    · exact none ⟨rfl, rfl, rfl⟩
  | _ => exact .inl ⟨rfl, rfl, rfl, rfl⟩
/-- The group has the setting, the matrix, the frame and the honest keys of the game. -/
def Enrolled (a : Rho × Mat) (k : Pairs Y) (s : State Y) : Prop := ∀ grp ∈ s.group, GroupIs grp (groupOf Y a grp) ∧ (membersOf grp.members).frame = .ofFn Y.frame ∧
  (membersOf grp.members).Fit Y.s ∧ ∀ i ∉ Y.C, keyAt (membersOf grp.members).keys i = (k i).1
theorem host_enrolled (ok : Y.Ok) (x : Move Y) (h : Enrolled a k s) : Leaves (fun u => Enrolled a k u.2) (host T a k x s) := by
  cases x with
  | enrol keys =>
    rw [host]
    by_cases c : s.group = none ∧ ∀ i ∉ Y.C, keyAt (bytes keys.val) i = (k i).1
    swap
    · rw [if_neg c]; exact h
    have n : (⟨.ofNat _ Y.s.n⟩ : Usize).val = Y.s.n := by
      have := ok.size.2
      show Y.s.n % 2 ^ System.Platform.numBits = _
      exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [*] <;> omega)
    obtain ⟨x, ex, hx⟩ := spec_imp_exists (setting_new_spec ⟨.ofNat _ Y.s.n⟩)
    rw [n, if_pos ok.size] at hx
    obtain ⟨x, rfl, hx⟩ := hx
    have U : Under (Y.X (based Y a)) (based Y a) x Y.s := ⟨ok.wide, runs_based ok a, hx⟩
    obtain ⟨res, er, post⟩ := spec_imp_exists ((@lists (based Y a) Y.s (Y.X (based Y a)) x U).1 (arr 61#usize Y.frame) keys)
    rw [show bytes (arr 61#usize Y.frame).val = .ofFn Y.frame from bytes_arr 61#usize _] at post
    rw [if_pos c, ex]
    cases res with
    | Err z => simp only [bind_tc_ok, er, Refine.Nilas.Code.value_ok rfl]; exact h
    | Ok mb =>
      obtain ⟨grp, eg, hg, -⟩ := spec_imp_exists ((groups (based Y a)).1 (X := Y.X (based Y a)) x Y.s mb Y.domain U)
      simp only [Oracle.based_rho, Oracle.based_mat] at hg
      have f := post.1
      simp only [bind_tc_ok, er, eg, map_eq_pure_bind, pure, Refine.Nilas.Code.value_ok rfl]
      rw [newMembers] at f
      split_ifs at f with len
      rintro _ ⟨rfl⟩
      have e : membersOf grp.members = membersOf mb := hg.members
      refine ⟨by rw [groupOf, e]; exact hg, ?_⟩
      rw [e, show membersOf mb = _ from (Except.ok.inj f).symm]
      exact ⟨rfl, not_not.1 len, c.2⟩
  | sign i m => rw [host]; split; exacts [leaves_map _ fun _ => h, h]
  | ask κ l c =>
    rw [host]; split
    · split
      · exact h
      · refine leaves_any _ fun R => ?_
        dsimp only
        generalize value _ = v
        rcases v with _ | ⟨p', r⟩
        · exact h
        · rw [Option.elim_some, Frame.closes_eq]; split
          · exact h
          · refine leaves_map _ fun _ => ?_
            unfold Frame.closed
            dsimp only
            split <;> exact h
    · exact h
  | _ => exact h

/-! ## What holds at the end of a run -/

/-- Each finalize vote under a key is a vote of some session, which had its notarize votes unless the party was fooled. -/
structure Logged (s : State Y) : Prop where
  (finals : ∀ e ∈ s.finals, ∃ κ, (κ, e.1, true, e.2.2) ∈ s.votes) (backed : ∀ κ i M, (κ, i, true, M) ∈ s.votes → s.fooled ∨ ¬ s.Few κ false M)
theorem few_less {s' : State Y} (h : s.votes ⊆ s'.votes) {κ final M} (c : s'.Few κ final M) : s.Few κ final M :=
  lt_of_le_of_lt (Finset.card_le_card fun i hi => by rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, h hi.2.2⟩) c
theorem Adds.logged {x : Move Y} {u} (A : Adds x s u) (h : Logged s) : Logged u.2 := by
  rcases A with ⟨v, f, w, -⟩ | ⟨κ, l, M, v, f, w, -⟩ | ⟨κ, l, pk, M, -, v, f, w, -⟩
  · exact ⟨by rw [v, f]; exact h.finals, fun κ i M c => by
      rw [w]; exact (h.backed κ i M (v ▸ c)).imp_right (mt (few_less (v ▸ List.Subset.refl _)))⟩
  · have sub : s.votes ⊆ u.2.votes := v ▸ List.subset_cons_self ..
    refine ⟨fun e he => (h.finals e (f ▸ he)).imp fun _ c => sub c, fun κ' i M' c => ?_⟩
    rw [v] at c
    rw [w]; exact (h.backed κ' i M' ((List.mem_cons.1 c).resolve_left nofun)).imp_right (mt (few_less sub))
  · have sub : s.votes ⊆ u.2.votes := v ▸ List.subset_cons_self ..
    refine ⟨fun e he => ?_, fun κ' i M' c => ?_⟩
    · rw [f] at he
      rcases List.mem_cons.1 he with rfl | he
      exacts [⟨κ, v ▸ List.mem_cons_self⟩, (h.finals e he).imp fun _ c => sub c]
    · rw [v] at c
      rw [w]
      rcases List.mem_cons.1 c with c | c
      · cases c
        exact or_iff_not_imp_right.2 fun d => .inr (few_less sub (not_not.1 d))
      · exact (h.backed κ' i M' c).imp .inl (mt (few_less sub))
theorem serve_keeps {I : State Y → Prop} (step : ∀ x s, I s → Leaves (fun u => I u.2) (host T a k x s)) {α : Type} (p : Prog (Move Y) Move.Reply α)
    (h : I s) : Leaves (fun u => I u.2) (p.serve (host T a k) s) := by
  induction p generalizing s with
  | ret x => exact h
  | draw q f ih => exact fun b => ih b h
  | ask x f ih => exact leaves_bind (step x _ h) fun u hu => ih u.1 hu
theorem Ends.logged (h : Ends T a k s) : Logged s :=
  let ⟨_, p, _, hp⟩ := h
  Keyed.fixed_leaves _ (serve_keeps (I := Logged) (fun x s h => leaves_mono (host_adds x s) fun _ A => A.logged h) p
    ⟨fun _ c => absurd c List.not_mem_nil, fun _ _ _ c => absurd c List.not_mem_nil⟩) _ hp
theorem Ends.enrolled (ok : Y.Ok) (h : Ends T a k s) : Enrolled a k s :=
  let ⟨_, p, _, hp⟩ := h
  Keyed.fixed_leaves _ (serve_keeps (I := Enrolled a k) (fun x _ h => host_enrolled ok x h) p fun _ c => by cases c) _ hp
/-- A finalization that passes and is no win has N - 2f honest finalize votes under one key. -/
theorem many {o : Code.Output} (h : Final T a o s) (w : ¬ Forged T a o s) : ∃ S : Finset (Party Y), ¬ S.card < Y.s.n - 2 * Y.s.f ∧
    ∀ i ∈ S, i ∉ Y.C ∧ ∃ pk, (i, pk, bytes o.M.val) ∈ s.finals := by
  obtain ⟨short, grp, hg, c, e, note, takes⟩ := h
  refine ⟨_, fun few => w (.inr ⟨short, grp, hg, by rw [e]; exact ⟨note, .inr ⟨takes, few⟩⟩⟩), fun i hi => ?_⟩
  rw [Finset.mem_filter] at hi
  exact ⟨hi.2.1, _, hi.2.2⟩
theorem calm (twice : ¬ s.Twice) {κ i final M} (v : (κ, i, final, M) ∈ s.votes) : ¬ s.Against κ i final M := fun v' =>
  twice ⟨κ, i, final, M, v, v'.symm.imp And.right fun ⟨M', ne, same, w⟩ => ⟨M', ne, w, (view_same same).symm⟩⟩
/-- Backed messages leave fewer than N - 2f honest votes of one kind on another message of the view. -/
theorem apart (ok : Y.Ok) {final} {M M' : Bytes} (once : s.Once M) (ne : M ≠ M') (same : SameView Y M M') {S S' : Finset (Party Y)}
    (c : ¬ S.card < Y.s.n - 2 * Y.s.f) (h : ∀ i ∈ S, i ∉ Y.C ∧ ∃ κ, (κ, i, final, M) ∈ s.votes ∧ ¬ s.Against κ i final M)
    (c' : ¬ S'.card < Y.s.n - 2 * Y.s.f) (h' : ∀ i ∈ S', i ∉ Y.C ∧ ∃ κ, (κ, i, final, M') ∈ s.votes) : False := by
  obtain ⟨i, hi, hi'⟩ := meet ok (fun i hi => (h i hi).1) (fun i hi => (h' i hi).1) c c'
  obtain ⟨κ, v, no⟩ := (h i hi).2
  obtain ⟨κ', v'⟩ := (h' i hi').2
  by_cases q : κ = κ'
  · subst q; exact no (.inl ⟨M', ne.symm, same, v'⟩)
  · exact once κ κ' i final q v ⟨M', ne.symm, same, v'⟩
theorem Backs.apart (ok : Y.Ok) {final} {M M' : Bytes} (B : s.Backs M) (once : s.Once M) (ne : M ≠ M') (same : SameView Y M M') {S' : Finset (Party Y)}
    (c' : ¬ S'.card < Y.s.n - 2 * Y.s.f) (h' : ∀ i ∈ S', i ∉ Y.C ∧ ∃ κ, (κ, i, final, M') ∈ s.votes) : False :=
  let ⟨_, c, _, h⟩ := B final; Safety.apart ok once ne same (not_lt.2 c) h c' h'
theorem Backs.alone (ok : Y.Ok) {M : Bytes} (B : s.Backs M) (once : s.Once M) (plain : s.Unpassed M) : ¬ s.Opposed M := fun ⟨final, c'⟩ => by
  obtain ⟨S, c, -, h⟩ := B final
  obtain ⟨i, hi, hi'⟩ := meet ok (fun i hi => (h i hi).1) (fun _ c => by rw [Finset.mem_filter] at c; exact c.2.1) (not_lt.2 c) (not_lt.2 c')
  rw [Finset.mem_filter] at hi'
  obtain ⟨κ, v, no⟩ := (h i hi).2
  obtain ⟨κ', v'⟩ := hi'.2.2
  by_cases q : κ = κ'
  · subst q; exact no v'
  · exact v'.elim (once κ κ' i final q v) (plain κ κ' i final q v)
end Safety
open Safety

theorem oneBlock : OneBlock := by
  intro _ Y s κ final M M' ok once view h h'
  obtain ⟨i, hi, hi'⟩ := meet ok (fun _ c => by rw [Finset.mem_filter] at c; exact c.2.1) (fun _ c => by rw [Finset.mem_filter] at c; exact c.2.1) h h'
  rw [Finset.mem_filter] at hi hi'
  by_contra ne
  exact once ⟨κ, i, final, M, hi.2.2, .inr ⟨M', Ne.symm ne, hi'.2.2, view.symm⟩⟩
theorem across : Across := by
  intro _ Y s final M M' ok twice once same h h'
  by_contra ne
  refine apart (final := final) ok once ne same (not_lt.2 h) (fun i hi => ?_) (not_lt.2 h') fun i hi => ?_ <;> rw [Finset.mem_filter] at hi
  · exact ⟨hi.2.1, hi.2.2.imp fun _ v => ⟨v, calm twice v⟩⟩
  · exact hi.2
theorem backed : Backed := by
  intro _ Y T a k s ok run o h
  refine or_iff_not_imp_left.2 fun w final => ?_
  have log := Ends.logged run
  have twice : ¬ s.Twice := fun c => w (.inl (.inr (.inr (.inl c))))
  have meets {S : Finset (Party Y)} (c : Y.s.n - 2 * Y.s.f ≤ S.card) (Q : Finset (Party Y)) (hQ : Y.s.t ≤ Q.card) : ∃ i ∈ Q, i ∈ S := by
    by_contra none
    have apart : Disjoint Q S := Finset.disjoint_left.2 fun i hi hi' => none ⟨i, hi, hi'⟩
    have := Finset.card_le_univ (Q ∪ S)
    rw [Finset.card_union_of_disjoint apart, Fintype.card_fin] at this
    have hf : Y.s.f = (Y.s.n - 1) / 3 := rfl
    have ht : Y.s.t = Y.s.n - Y.s.f := rfl
    have := ok.size.1
    omega
  obtain ⟨S, c, hS⟩ := many h w
  have votes : ∀ i ∈ S, i ∉ Y.C ∧ ∃ κ, (κ, i, true, bytes o.M.val) ∈ s.votes := fun i hi =>
    let ⟨a, _, b⟩ := hS i hi; ⟨a, log.finals _ b⟩
  cases final
  · obtain ⟨i, hi, -⟩ := meet ok (fun i hi => (hS i hi).1) (fun i hi => (hS i hi).1) c c
    obtain ⟨κ, v⟩ := (votes i hi).2
    have c' := not_lt.1 ((log.backed κ i _ v).resolve_left fun d => w (.inl (.inr (.inl d))))
    refine ⟨_, c', meets c', fun j hj => ?_⟩
    rw [Finset.mem_filter] at hj
    exact ⟨hj.2.1, κ, hj.2.2, calm twice hj.2.2⟩
  · exact ⟨S, not_lt.1 c, meets (not_lt.1 c), fun i hi => let ⟨a, κ, v⟩ := votes i hi; ⟨a, κ, v, calm twice v⟩⟩
theorem unopposed : Unopposed := fun Y T a k s ok run o once plain h => (backed Y T a k s ok run o h).imp_right fun B => Backs.alone ok B once plain
theorem oneFinal : OneFinal := by
  intro _ Y T a k s ok run o o' once h h' same
  refine or_iff_not_imp_left.2 fun ne => or_iff_not_imp_right.2 fun w' => (backed Y T a k s ok run o h).resolve_right fun B => ?_
  obtain ⟨S, c, hS⟩ := many h' w'
  exact Backs.apart ok B once ne same c fun i hi => let ⟨a, _, b⟩ := hS i hi; ⟨a, (Ends.logged run).finals _ b⟩
section
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {s : State Y}
/-- The string that party i signs for a notarize vote. -/
abbrev voteString (i : Party Y) (tab chk M : Bytes) : Bytes := Nilas.formatted [] (Members.message ⟨.ofFn Y.frame, [], []⟩ (i + 1) (statement tab chk M))
theorem reserved_vote {i : Party Y} {tab chk M : Bytes} (h : tab.length = 64) (h' : chk.length = 32) (n : Noted Y M) : Reserved i (voteString i tab chk M) :=
  ⟨_, rfl, .inr (.inl ⟨rfl, by rwa [statement, List.drop_left' (by simp only [List.length_append, List.length_singleton, h, h'])]⟩)⟩
/-- The signature that no vote explains is the one that the forger reads. -/
def Unexplained (k : Pairs Y) (s : State Y) (O : Oracles) (M x : Bytes) (i : Party Y) : Prop := i ∉ Y.C ∧ (∀ κ, (κ, i, false, M) ∉ s.votes) ∧ Noted Y M ∧
  ∃ tab chk, tab.length = 64 ∧ chk.length = 32 ∧ (signedIn i O M x).1 = voteString i tab chk M ∧
    Y.O.verify 65 (k i).1 (signedIn i O M x).1 (signedIn i O M x).2 = true
theorem unvoted_at (ok : Y.Ok) (run : Ends T a k s) {o : Code.Output} {O M x} (once : s.Once (bytes o.M.val)) (h : Final T a o s) (w : ¬ Forged T a o s) (n : Notarized O s M x)
    (view : SameView Y (bytes o.M.val) (bytes M.val)) (ne : bytes o.M.val ≠ bytes M.val) :
    ∃ i, Unexplained k s O (bytes M.val) (bytes x.val) i ∧ i.val + 1 ∈ (signers Y.s Y.s.t ((bytes x.val).drop Y.s.claimLen)).getD [] := by
  obtain ⟨short, lengths, score, same, grp, hg, c, e⟩ := n
  refine by_contra fun voted => ?_
  have B := (backed Y T a k s ok run o h).resolve_left w
  obtain ⟨setting, frame, fit, keys⟩ := Ends.enrolled ok run grp hg
  obtain ⟨r, er, hr⟩ := spec_imp_exists (((@notarizations _ O Y.s (Y.X O) grp.setting ⟨ok.wide, ok.runs O lengths score, setting.setting⟩).1 M x short).2.1 grp.members fit)
  rw [Run.value_ok er] at e
  cases e
  replace hr := hr.1
  generalize bytes x.val = b at hr voted
  generalize bytes M.val = N at hr voted view ne
  rw [checkClaim] at hr
  split at hr
  · cases hr
  next long =>
  obtain ⟨cl, e1, hr⟩ := Run.ok_of_bind hr
  have tab : cl.tab.length = 64 ∧ cl.message = N := by
    rw [readClaim] at e1
    split at e1
    · cases e1
    obtain ⟨_, -, e1⟩ := Run.ok_of_bind e1
    cases e1
    refine ⟨?_, rfl⟩
    have : 64 ≤ Y.s.claimLen := Nat.le_add_right ..
    simp only [List.length_take]; omega
  dsimp only at hr
  split at hr
  · cases hr
  next who hw =>
  split at hr
  swap
  · cases hr
  next signs =>
  obtain ⟨rise, count, -⟩ := signers_some hw
  refine Backs.apart (final := false) ok B once ne view (S' := (Finset.univ.filter fun j : Party Y => j.val + 1 ∈ who) \ Y.C) (not_lt.2 ?_) fun j hj => ?_
  · refine le_trans ?_ (Finset.le_card_sdiff ..)
    rw [Votes.listed_card rise count, ok.corrupt, Spec.Setting.t]; omega
  · rw [Finset.mem_sdiff, Finset.mem_filter] at hj
    refine ⟨hj.2, by_contra fun none => voted ⟨j, ⟨hj.2, not_exists.1 none, let ⟨κ, u, _, d⟩ := view; ⟨κ, u, d⟩, cl.tab,
      Spec.check O cl.dig 0 (j + 1) (valueAt cl.poly (j + 1)), tab.1, by rw [Spec.check, if_pos rfl]; exact List.length_ofFn, ?_⟩, by rw [hw]; exact hj.1.2⟩⟩
    have q := List.idxOf_lt_length_of_mem hj.1.2
    have v := (signs _ q).2.2
    rw [getElem!_pos who _ q, List.getElem_idxOf q, same, Nat.add_sub_cancel, keys j hj.2, Members.message, frame] at v
    simp only [signedIn, e1, hw, Except.toOption, Option.map_some, Option.getD_some]
    exact ⟨by rw [Claim.body, tab.2], v⟩
end
theorem otherNotarization : OtherNotarization := by
  intro _ Y T a k s ok run o O M x once h n view
  refine or_iff_not_imp_left.2 fun ne => or_iff_not_imp_left.2 fun w => ?_
  obtain ⟨i, ⟨hi, none, noted, tab, chk, l, l', e, v⟩, mem⟩ := unvoted_at ok run once h w n view ne
  exact ⟨i, hi, mem, none, e ▸ reserved_vote l l' noted, v⟩

end Refine.Freshet.Whole
