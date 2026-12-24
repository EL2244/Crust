import Refine.Freshet.Proof.Carry.Safety
import Refine.Freshet.Proof.Carry.Votes.Keep
/-! # A notarization beside a finalization costs a forged identity key -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas.Code (value)
open _root_.RangeKeys (leaves_any leaves_bind leaves_map leaves_mono)
open scoped ENNReal
namespace Safety
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k k' : Pairs Y} {s : State Y} {i : Party Y}

/-! ## What a party signs -/

omit [Lock] in
theorem next_ok {α : Type} {p y : Local} {r : Except Spec.Abort α} {f v} (e : next p r f = (y, some (.ok v))) : ∃ x, r = .ok x ∧ (f x).2 = v := by
  cases r <;> cases e
  exact ⟨_, rfl, rfl⟩
theorem step_signs {O g sh me seed lasting x c y r m} (e : step O g sh me seed lasting x c = (y, some (.ok (r, some m)))) : ∃ body, m = stringOf g me body ∧
    (body.head? = some 15 ∨ body.head? = some 13 ∨
      ∃ τ h M chk, x = .voter τ h ∧ c = .notarize M ∧ chk.length = 32 ∧ body = statement τ.tab chk (bytes M.val)) := by
  unfold step at e
  split at e
  all_goals first | (cases e; done) | (obtain ⟨z, e1, e2⟩ := next_ok e; cases e2)
  · refine ⟨_, rfl, .inl ?_⟩
    unfold Greeted.join at e1
    split_ifs at e1
    cases e1; rfl
  · obtain ⟨u, e2, e3⟩ := Run.ok_of_bind e1
    refine ⟨_, rfl, .inr (.inl ?_)⟩
    revert e3
    cases load u.table u.holding <;> intro e3 <;> cases e3
    rw [(Run.vouch_facts e2).2]; rfl
  · refine ⟨_, rfl, .inr (.inr ⟨_, _, _, _, rfl, rfl, ?_, rfl⟩)⟩
    unfold Holding.notarize at e1
    obtain ⟨_, -, e1⟩ := Run.ok_of_bind e1
    obtain ⟨_, -, e1⟩ := Run.ok_of_bind e1
    obtain ⟨_, -, e1⟩ := Run.ok_of_bind e1
    obtain ⟨_, -, e1⟩ := Run.ok_of_bind e1
    cases e1
    rw [List.length_take, Holding.ballot, Spec.check, if_pos rfl]
    simp only [List.length_append, bytesG, Refine.Nilas.first, List.length_ofFn]; omega

/-! ## The processes keep their invariants -/

def Sane (a : Rho × Mat) (s : State Y) : Prop := (s.group = none → (∀ κ l, s.hall.proc κ l = .idle) ∧ s.hall.pool = []) ∧
  ∀ grp ∈ s.group, (∀ κ l, (s.hall.proc κ l).Good (groupOf Y a grp)) ∧ ∀ e ∈ s.hall.pool, e.2.Good (groupOf Y a grp)
theorem enter_good {g} {H : Hall Y Proc} (h : (∀ κ l, (H.proc κ l).Good g) ∧ ∀ e ∈ H.pool, e.2.Good g) (κ l c) :
    (H.enter Proc.read .idle .gone κ l c).Good g := by
  cases c
  case hello => trivial
  case join n lives =>
    simp only [Hall.enter]
    split
    · cases e : H.pool[n]? with
      | none => trivial
      | some y =>
        simp only [Option.filter]
        split
        exacts [h.2 y (List.mem_of_getElem? e), trivial]
    · trivial
  all_goals exact h.1 κ l
theorem leave_good {g} {H : Hall Y Proc} (h : (∀ κ l, (H.proc κ l).Good g) ∧ ∀ e ∈ H.pool, e.2.Good g) (κ l c) {p : Proc} (hp : p.Good g) :
    let H' := H.leave Proc.read .gone κ l p c; (∀ κ l, (H'.proc κ l).Good g) ∧ ∀ e ∈ H'.pool, e.2.Good g := by
  have put (κ' j) : (update H.proc κ (update (H.proc κ) l p) κ' j).Good g := by
    by_cases e : κ' = κ
    · subst e
      rw [update_self]
      by_cases e : j = l
      · rwa [e, update_self]
      · rw [update_of_ne e]; exact h.1 _ _
    · rw [update_of_ne e]; exact h.1 _ _
  cases c
  case hello => exact ⟨h.1, fun e he => (List.mem_append.1 he).elim (h.2 e) fun c => by rwa [List.mem_singleton.1 c]⟩
  case join n lives =>
    have pool : ∀ e ∈ H.pool.set n (l, .gone), e.2.Good g := fun e he => (List.mem_or_eq_of_mem_set he).elim (h.2 e) fun c => by rw [c]; trivial
    simp only [Hall.leave]
    split
    · split
      exacts [⟨put, pool⟩, ⟨h.1, pool⟩]
    · exact h
  all_goals exact ⟨put, h.2⟩
theorem closed_sane {grp κ l c R p p' r} (h : Sane a s) (hg : s.group = some grp) (hp : p'.Good (groupOf Y a grp)) :
    Sane a (Frame.closed (groupOf Y a grp) T a s κ l c R p p' r).2 := by
  have e : let z := (Frame.closed (groupOf Y a grp) T a s κ l c R p p' r).2; z.group = s.group ∧ z.hall = s.hall.leave Proc.read .gone κ l p' c := by
    unfold Frame.closed
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  rw [Sane, e.1, e.2, hg]
  exact ⟨nofun, fun _ c' => by cases c'; exact leave_good (h.2 grp hg) κ l c hp⟩
/-- A call returns, and gives the step of the specification. -/
theorem called (ok : Y.Ok) (e : Enrolled a k s) (h : Sane a s) {grp} (hg : s.group = some grp) (κ) (l : Party Y) {c : Ask} (hc : c.Fits) (R) :
    let p := s.hall.enter Proc.read .idle .gone κ l c; let g := groupOf Y a grp; let O := oraclesFor g T a s κ l R p.read c
    ∃ p' r, value (@run (Y.X O) grp (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) p c) = some (p', r) ∧ p'.Good g ∧
      ∃ sh seed lasting, step O g sh (l.val + 1) seed lasting p.read c = (p'.read, r) := by
  intro p g O
  obtain ⟨⟨p', r⟩, e1, e2⟩ := spec_imp_exists (@Run.run_spec _ O g (Y.X O) grp ⟨ok.wide, runs_for ok _ T a s κ l R _ c, (e grp hg).1, (e grp hg).2.2.1⟩ (Y.sh κ)
    ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) p (enter_good (h.2 grp hg) κ l c) c hc)
  exact ⟨p', r, Run.value_ok e1, e2.1, _, _, _, Frame.me_val ok l ▸ e2.2.symm⟩
theorem host_sane (ok : Y.Ok) (x : Move Y) (e : Enrolled a k s) (h : Sane a s) : Leaves (fun u => Sane a u.2) (host T a k x s) := by
  cases x with
  | enrol keys =>
    show Sane ..
    split
    · next c =>
      split
      · exact ⟨nofun, fun _ _ => ⟨fun κ l => by rw [(h.1 c.1).1]; trivial, by rw [(h.1 c.1).2]; nofun⟩⟩
      · exact h
      · exact h
    · exact h
  | sign i m => rw [host]; split; exacts [leaves_map _ fun _ => h, h]
  | ask κ l c =>
    rw [host]; split
    · next grp hg =>
      split
      · exact h
      · next hc =>
        refine leaves_any _ fun R => ?_
        obtain ⟨p', r, e1, e2, -⟩ := called (T := T) ok e h hg κ l (not_not.1 (not_or.1 hc).2) R
        dsimp only
        rw [e1, Option.elim_some, Frame.closes_eq]; split
        exacts [h, leaves_map _ fun _ => closed_sane h hg e2]
    · exact h
  | _ => exact h

/-! ## The forger's host follows the game -/

variable {ω : Type} {h : (x : Bytes ⊕ Bytes) → ω → PMF (Two (fun _ => Out) (fun _ => Option Bytes) x × ω)} {more : Bytes → Bytes → ω → ω}
  {log : ω → List Bytes} {w : ω}
omit [Lock] in
theorem mean_play {α : Type} (p : Play α) (φ : α × ω → ℝ≥0∞) :
    mean (lawWith h (Asking.play p) w) φ = mean (Common.fixed (fun _ => ()) p) fun x => φ (x, w) := by
  induction p with
  | ret x => exact (mean_pure ..).trans (mean_pure x fun x => φ (x, w)).symm
  | draw q f ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b).trans (mean_bind ..).symm)
  | ask x => exact x.elim
/-- The signer holds the key of party i and logs each string, and the forger knows all other keys. -/
structure Signs (k k' : Pairs Y) (i : Party Y) (h : (x : Bytes ⊕ Bytes) → ω → PMF (Two (fun _ => Out) (fun _ => Option Bytes) x × ω))
    (more : Bytes → Bytes → ω → ω) (log : ω → List Bytes) : Prop where
  (signs : ∀ m w, h (.inr m) w = (Y.sign (k i).2 m).map fun σ => (some σ, more m σ w)) (logs : ∀ m σ w, log (more m σ w) = m :: log w)
  (pub : ∀ j, (k' j).1 = (k j).1) (other : ∀ j ≠ i, k' j = k j)
/-- Each logged string of a notarize vote has its vote. -/
def Explained (i : Party Y) (s : State Y) (L : List Bytes) : Prop := ∀ tab chk M, tab.length = 64 → chk.length = 32 → Noted Y M →
  voteString i tab chk M ∈ L → ∃ κ, (κ, i, false, M) ∈ s.votes
theorem Adds.grows {x : Move Y} {u} (A : Adds x s u) : s.votes ⊆ u.2.votes := by
  rcases A with ⟨v, -⟩ | ⟨_, _, _, v, -⟩ | ⟨_, _, _, _, -, v, -⟩ <;> rewrite [v]
  exacts [List.Subset.refl _, List.subset_cons_self .., List.subset_cons_self ..]
theorem Explained.grow {s' : State Y} {L} (e : Explained i s L) (h : s.votes ⊆ s'.votes) : Explained i s' L :=
  fun tab chk M a b c d => (e tab chk M a b c d).imp fun _ v => h v
theorem mean_signed (S : Signs k k' i h more log) (r : Told) {G : Said → ℝ≥0∞} {G' : Said × ω → ℝ≥0∞}
    (H : ∀ y w', ((∃ v, y = some (.ok v)) ↔ ∃ v, r = some (.ok v)) → (w' = w ∨ ∃ v m σ, r = some (.ok (v, some m)) ∧ w' = more m σ w) → G y ≤ G' (y, w')) :
    mean (Common.fixed (fun _ => ()) (signed (fun m => (sample (Y.sign (k i).2 m) : Play _)) r)) G ≤
      mean (lawWith h (signed (fun m => (·.getD []) <$> Asking.sign m) r) w) G' := by
  rcases r with _ | _ | ⟨v, _ | m⟩
  iterate 3
    refine (mean_pure ..).trans_le ((H _ _ ?_ (.inl rfl)).trans_eq (mean_pure ..).symm)
    first | exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩ | exact iff_of_false nofun nofun
  rw [signed, signed, Fix.map, Fix.sample, mean_map, mean_lawWith_map, mean_lawWith_map, Asking.sign, lawWith_call, S.signs, mean_map]
  exact mean_mono _ fun σ _ => H _ _ (iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩) (.inr ⟨_, _, _, rfl, rfl⟩)
/-- The invariant of the joint run. -/
def Joint (a : Rho × Mat) (k : Pairs Y) (i : Party Y) (s : State Y) (L : List Bytes) : Prop := Enrolled a k s ∧ Sane a s ∧ Explained i s L
theorem asking_le (ok : Y.Ok) (S : Signs k k' i h more log) (x : Move Y) (J : Joint a k i s (log w)) {F : x.Reply × State Y → ℝ≥0∞}
    {F' : (x.Reply × State Y) × ω → ℝ≥0∞} (H : ∀ u w', Joint a k i u.2 (log w') → F u ≤ F' (u, w')) :
    mean (Common.fixed (fun _ => ()) (host T a k x s)) F ≤ mean (lawWith h (asking T a k' i x s) w) F' := by
  have same (e : asking T a k' i x s = .play (host T a k x s)) :
      mean (Common.fixed (fun _ => ()) (host T a k x s)) F ≤ mean (lawWith h (asking T a k' i x s) w) F' := by
    rw [e, mean_play]
    exact mean_mono _ fun u hu => H u w ⟨Keyed.fixed_leaves _ (host_enrolled ok x J.1) u hu, Keyed.fixed_leaves _ (host_sane ok x J.1 J.2.1) u hu,
      J.2.2.grow (Adds.grows (Keyed.fixed_leaves _ (host_adds x s) u hu))⟩
  cases x with
  | point z => exact same rfl
  | parcel κ j l pc => exact same rfl
  | guess x => exact same rfl
  | enrol keys => exact same (by simp only [asking, host, S.pub])
  | sign j m =>
    by_cases c : j = i ∧ j ∉ Y.C ∧ ¬ Reserved j m
    · obtain ⟨rfl, c⟩ := c
      rw [asking, if_pos ⟨rfl, c⟩, host, if_pos c, Fix.map, Fix.sample, mean_map, mean_lawWith_map, Asking.sign, lawWith_call, S.signs, mean_map]
      refine mean_mono _ fun σ _ => H _ _ ⟨J.1, J.2.1, fun tab chk M e1 e2 e3 e4 => ?_⟩
      rw [S.logs] at e4
      exact J.2.2 tab chk M e1 e2 e3 ((List.mem_cons.1 e4).resolve_left fun d => c.2 (d ▸ reserved_vote e1 e2 e3))
    · refine same ?_
      rw [asking, if_neg c, host, host]
      split
      · next d => rw [S.other j fun e => c ⟨e, d⟩]
      · rfl
  | ask κ l c =>
    cases hg : s.group with
    | none => exact same (by simp only [asking, host, hg]; rfl)
    | some grp =>
      by_cases d : l ≠ i ∨ l ∈ Y.C ∨ ¬ c.Fits
      · refine same ?_
        simp only [asking, hg, if_pos d]
        congr 1
        simp only [host, hg]
        split
        · rfl
        · next d' => simp only [Frame.closes_eq, S.other l (d.resolve_right d')]
      obtain ⟨e, d'⟩ := not_or.1 d
      obtain rfl := not_not.1 e
      simp only [asking, host, hg, if_neg d, if_neg d']
      rw [Fix.bind, Fix.sample, mean_bind, mean_lawWith_sample_seq]
      refine mean_mono _ fun R _ => ?_
      obtain ⟨p', r, e1, e2, sh, seed, lasting, e3⟩ := called (T := T) ok J.1 J.2.1 hg κ l (not_not.1 (not_or.1 d').2) R
      rw [e1, Option.elim_some, Option.elim_some, mean_lawWith_seq, mean_play, Frame.closes_eq, Frame.closes_eq]
      by_cases ad : s.hall.Admits κ c p'.read
      swap
      · simp only [if_pos ad, if_neg ad, Fix.pure, mean_pure, mean_lawWith_pure]
        exact H _ _ J
      simp only [if_pos ad, if_neg (not_not.2 ad), Fix.map, mean_map, mean_lawWith_map, mean_const]
      refine mean_signed S r fun y w' hy hw => ?_
      have A := closed_adds (T := T) (a := a) (s := s) (g := groupOf Y a grp) (κ := κ) (c := c) (R := R) (p := s.hall.enter Proc.read .idle .gone κ l c) (p' := p') (not_or.1 d').1
        (fun M b v c1 c2 => by subst c1 c2; exact @final_voter (Y.X _) _ _ _ _ _ _ _ _ _ _ e1) hy
      refine H _ _ ⟨fun g' hg' => J.1 g' ?_, closed_sane J.2.1 hg e2, ?_⟩
      · revert hg'
        unfold Frame.closed
        dsimp only
        split <;> exact id
      rcases hw with rfl | ⟨v, m, σ, rfl, rfl⟩
      · exact J.2.2.grow A.grows
      intro tab chk M l1 l2 n e4
      rw [S.logs] at e4
      rcases List.mem_cons.1 e4 with e4 | e4
      swap
      · exact J.2.2.grow A.grows tab chk M l1 l2 n e4
      obtain ⟨body, rfl, hb⟩ := step_signs e3
      have eb : statement tab chk M = body := Votes.body_of_string (g := groupOf Y a grp) (i := l + 1) (by
        rw [← e4, stringOf, Members.message, show (groupOf Y a grp).m.frame = _ from (J.1 grp hg).2.1]; rfl)
      rcases hb with hb | hb | ⟨τ, u, N, chk', c1, rfl, c3, rfl⟩
      · rw [← eb] at hb; cases hb
      · rw [← eb] at hb; cases hb
      have t : τ.tab.length = 64 := by
        generalize s.hall.enter Proc.read .idle .gone κ l (.notarize N) = p at c1
        cases p <;> cases c1
        rw [tableOf, bytes_length]; exact Aeneas.Std.Array.property _
      simp only [statement, List.append_assoc, List.append_cancel_left_eq] at eb
      obtain rfl := (List.append_inj (List.append_inj eb (l1.trans t.symm)).2 (l2.trans c3.symm)).2
      refine ⟨κ, ?_⟩
      unfold Frame.closed
      simp only [c1]
      exact List.mem_cons_self
theorem serve_le (ok : Y.Ok) (S : Signs k k' i h more log) {α : Type} (p : Prog (Move Y) Move.Reply α) (J : Joint a k i s (log w))
    {F : α × State Y → ℝ≥0∞} {F' : (α × State Y) × ω → ℝ≥0∞} (H : ∀ u w', Joint a k i u.2 (log w') → F u ≤ F' (u, w')) :
    mean (Common.fixed (fun _ => ()) (p.serve (host T a k) s)) F ≤ mean (lawWith h (p.serve (asking T a k' i) s) w) F' := by
  induction p generalizing s w with
  | ret x => exact (mean_pure ..).trans_le ((H _ _ J).trans_eq (mean_pure ..).symm)
  | draw q f ih => exact (mean_bind ..).trans_le ((mean_mono _ fun b _ => ih b J).trans_eq (mean_bind ..).symm)
  | ask x f ih =>
    show mean (Common.fixed _ (host T a k x s >>= _)) F ≤ mean (lawWith h (asking T a k' i x s >>= _) w) F'
    rw [Fix.bind, mean_bind, mean_lawWith_seq]
    exact asking_le ok S x J fun u w' J' => ih u.1 J'

theorem forges (ok : Y.Ok) (E : Env Bytes fun _ => Out) (O : Rho × Mat → Oracles) (B : Giving Y (Code.Output × Slice U8 × Slice U8)) (i : Party Y) :
    (mean (unif (Rho × Mat)) fun a => mean (each Y.s.n fun _ => Y.keygen) fun k =>
      mean (Common.fixed (fun _ => ()) ((B (a, fun j => (k j).1)).serve (host T a k) .start)) fun r =>
        ind (Unexplained k r.2 (O a) (bytes r.1.2.1.val) (bytes r.1.2.2.val) i)) ≤ .ofReal (Y.scheme.euf E (toSigner T i O B)) := by
  rw [SigScheme.euf, Env.ofReal_pr, Env.law_true]
  refine le_mean _ fun σ _ => ?_
  rw [mean_congr _ fun a _ => mean_each_update _ i _, mean_comm, mean_lawWith_sample_seq]
  refine mean_mono _ fun k₀ _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_serve, toSigner, mean_lawWith_sample_seq]
  refine mean_mono _ fun a _ => ?_
  have keys : (each Y.s.n fun _ => sample Y.keygen : Asking _) = .play (each Y.s.n fun _ => sample Y.keygen) := by rw [Asking.play, via_each]; rfl
  rw [mean_lawWith_seq]
  erw [keys, mean_play]
  simp only [Fix.each, Fix.sample]
  refine mean_mono _ fun v _ => ?_
  have pub (j) : (update v i (k₀.1, (v i).2) j).1 = (update v i k₀ j).1 := by
    by_cases e : j = i
    · rw [e, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]
  rw [mean_lawWith_seq, funext pub]
  refine serve_le (more := fun m σ w => ((m, some σ) :: w.1, w.2)) (log := fun w => w.1.map Prod.fst) ok
    ⟨fun m w => ?_, fun _ _ _ => rfl, pub, fun j e => by rw [update_of_ne e, update_of_ne e]⟩ _
    ⟨fun _ c => (by cases c), ⟨fun _ => ⟨fun _ _ => rfl, rfl⟩, fun _ c => by cases c⟩, fun _ _ _ _ _ _ c => absurd c List.not_mem_nil⟩ fun u w J => ?_
  · rw [update_self, Common.under, SigScheme.oracle, lawWith_map, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · rw [mean_lawWith_pure]
    simp only [pure_bind, mean_lawWith_pure]
    refine ind_mono fun ⟨_, never, noted, tab, chk, l, l', e, v⟩ => ?_
    rw [update_self] at v
    exact ⟨v, fun c => let ⟨κ, d⟩ := J.2.2 tab chk _ l l' noted (e ▸ c); never κ d⟩

/-! ## Counts -/

omit [Lock] in
theorem play_calls {α : Type} (p : Play α) (o n) : (Asking.play p).Calls o n := by
  induction p with
  | ret x => trivial
  | draw q f ih => exact ih
  | ask x => exact x.elim
theorem asking_calls (o : Bytes ⊕ Bytes → Bool) {n : ℕ} (ho : ∀ m, (o (.inr m)).toNat ≤ n) (x : Move Y) (s) :
    (asking T a k i x s).Calls o (n * (Move.isSent x).toNat) := by
  have sign (m) : (Asking.sign m).Calls o (n * 1) := (Prog.Calls.call _).mono (by simpa using ho m)
  cases x with
  | sign j m => exact .ite (sign m).map (play_calls ..)
  | ask κ l c =>
    rw [asking]
    split
    · refine .ite (play_calls ..) (.sample_bind fun R => ?_)
      dsimp only
      generalize value _ = v
      rcases v with _ | y
      · trivial
      refine (play_calls _ _ 0).bind_le (b := n * 1) (fun u => .ite (.map ?_) trivial) (Nat.zero_add _).le
      unfold signed
      split
      exacts [(sign _).map.map, trivial]
    · trivial
  | _ => exact play_calls ..
end Safety
open Safety

theorem notarizationCost : NotarizationCost := by
  intro _ Y B O ok
  refine ⟨lintegral_mono fun T => ?_, fun q n u hc T i pk => ?_⟩
  swap
  · have c (o : Bytes ⊕ Bytes → Bool) (m : ℕ) (ho : ∀ x, (o (.inr x)).toNat ≤ m) : (toSigner T i (O T) B pk).Calls o (m * n) :=
      .sample_bind fun a => Prog.Calls.bind_le (a := Y.s.n * 0) (b := m * n) (.each fun _ => .sample _ _)
        (fun k => (Prog.Calls.serve (asking_calls o ho) (hc _).2.1.of_map _).map) (by omega)
    exact ⟨Nat.zero_mul n ▸ c _ 0 fun _ => le_rfl, Nat.one_mul n ▸ c _ 1 fun _ => le_rfl⟩
  refine le_trans ?_ (ENNReal.ofReal_sum_of_nonneg fun i _ => Env.pr_nonneg _ _).ge
  simp only [← mean_ind_true, Fix.bind, Fix.sample, Fix.pure, Fix.each, mean_bind, mean_pure]
  refine le_trans (mean_mono _ fun a _ => mean_mono _ fun k _ => (mean_ind_mono _ (E' := fun r => ∃ i ∈ Finset.univ,
    Unexplained k r.2 (O T a) (bytes r.1.2.1.val) (bytes r.1.2.2.val) i) fun r hr ⟨once, h, w, n, view, ne⟩ =>
      let ⟨i, hi, _⟩ := unvoted_at ok ⟨_, _, _, hr⟩ once h w n view ne; ⟨i, Finset.mem_univ _, hi⟩).trans (mean_ind_exists_le ..)) ?_
  simp only [mean_sum]
  exact Finset.sum_le_sum fun i _ => forges ok (Env.random fun _ => unif Out) (O T) B i

end Refine.Freshet.Whole
