import Twins.FourTwinsUnfolding
import Twins.VerifierCells
/-! A judge on the log, the verifier TVLast, and k for the checked ids only. -/
open Classical
noncomputable section
namespace LazyTwins
/-- run P, keeping a copy of the log -/
def logged {C V α} : Prog C V α → Log C V → Prog C V (α × Log C V)
  | .ret a, D => .ret (a, D)
  | .fail, _ => .fail
  | .call c k, D => .call c fun v => logged (k v) (if get D c = none then (c, v) :: D else D)
/-- every run of TV is on an id in I -/
def WorldMemo.Ids {T} (I : T.Id → Prop) : WorldMemo T → Prop
  | .stop => True
  | .call _ k => ∀ v, (k v).Ids I
  | .check u _ k => I u.id ∧ ∀ x, (k x).Ids I
namespace Sys
variable {T : Ty} (S : Sys T) (b : Com T)
def all (f : Node T → L T → P T (Option (L T))) : List (Node T) → L T → P T (Option (L T))
  | [], D => .ret (some D)
  | c :: cs, D => (f c D).bind fun r => match r with | none => .ret none | some D' => all f cs D'
/-- The judge on the log D. It returns none if it concedes or goes deeper than n; it may refuse. -/
def judge : ℕ → Node T → L T → P T (Option (L T))
  | 0, _, _ => .ret none
  | n + 1, u, D => match S.tab D u with
    | none => .ret none
    | some W => if ∃ x ∈ run (get D) (S.stm S.reg u.id u.rk u.root u.acc), S.valid ⟨u.id, u.rk, x⟩ W then
        (logged (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs u.id (S.Lam u.id W))) D).bind fun r =>
          if run (get r.2) (S.app u.id W ((S.frame u.id W).kids.map (·.root))) = some u.root
          then all (judge n) (S.frame u.id W).kids r.2 else .ret none
      else .ret none
/-- the party A names an object; Check; then the judge, with the length of the log as depth limit -/
def trial (A : P T (Node T)) (D0 : L T) : P T (Option (L T)) := (logged A D0).bind fun x =>
  (logged ((S.ver S.reg x.1).bind fun o => test (S.True' x.1 o.2)) x.2).bind fun y => S.judge y.2.length x.1 y.2
def vers : List (Node T) → P T (Log (Node T) (T.G × Ct T))
  | [] => .ret []
  | c :: cs => (S.ver S.reg c).bind fun o => (vers cs).bind fun l => .ret ((c, o) :: l)
/-- TV is given the words of the last node, runs the children's verifiers and the fold, decides, visits -/
def TVLast (i : T.Id) (rk : ℕ) (w : Frame T) (Rs : Log (Link T) (Rcd T)) : P T (Finset (Tag T)) :=
  (S.vers w.kids).bind fun l => let out := fun c => (get l c).getD (S.zero, [])
    (S.fold i rk w (w.kids.filter fun c => !S.leaf c.id) out).bind fun _ =>
    (test (w.key = S.reg ∧ S.tru (S.accCl i w.acc))).bind fun _ =>
    S.visitBoth b (get Rs) (Rs.map fun p => b.key p.1).toFinset (w.kids.map fun c => S.link c (out c).2)
/-- every run of the native verifier on an id in I adds at most k entries in classes -/
def AddsOn (I : T.Id → Prop) (k : ℕ) : Prop := ∀ u D r E, I u.id → Ends (S.ver S.reg u) D r E → S.size E ≤ S.size D + k

variable {S b} {D D' E D0 : L T} {α : Type} {I : T.Id → Prop} {k q n Q nJ : ℕ}
theorem logged_ends {P : P T α} {r} (x : Ends (logged P D) D r E) : ∃ r', Ends P D r' E ∧ r = r'.map (·, E) := by
  induction P generalizing D with
  | ret a => cases x; exact ⟨_, .ret, rfl⟩
  | fail => cases x; exact ⟨_, .fail, rfl⟩
  | call c j ih =>
    cases x with
    | old g y => exact (ih _ (by simpa [g] using y)).imp fun _ a => ⟨.old g a.1, a.2⟩
    | @new _ _ v _ _ _ g y => exact (ih v (by simpa [g] using y)).imp fun _ a => ⟨.new g a.1, a.2⟩
theorem logged_run {P : P T α} {x} (h : run (get D) (logged P D) = some x) : x.2 = D ∧ run (get D) P = some x.1 := by
  induction P with
  | ret a => cases h; exact ⟨rfl, rfl⟩
  | fail => cases h
  | call c j ih =>
    obtain ⟨v, g, y⟩ := Option.bind_eq_some_iff.1 h
    simpa [g] using ih v (by simpa [g] using y)
theorem judge_ok (H : S.SoundBoth b) (hc : ∀ i, b.com i) (k : S.Keys D) (h : Free (S.EvBoth b) D) {n u o z} (a : S.Semi D u o)
    (az : S.At D u (b.an u.id) z) (lt : (older D z).length < n) : Tight (S.EvBoth b) D (S.judge n u D) ∧
      ∀ x ∈ run (get D) (S.judge n u D), x = some D ∧ S.UnfBoth b D u := by
  induction n generalizing u o z with
  | zero => cases lt
  | succ n ih =>
    obtain ⟨t, -, -, -, -, tb, -⟩ := read_tr k (freeBoth h) a
    have ti : S.Tied b D u o (S.Lam u.id (S.Ext t)) := .inr ⟨hc _, _, tb, rfl⟩
    obtain ⟨W, x, -, y, tb', hx, va, e, -, rg, -⟩ := ti.read H k h a
    cases tb.symm.trans tb'
    have key : S.Opened (get D) u.id (S.Lam u.id (S.Ext t)) → run (get D) (S.app u.id (S.Ext t)
        ((S.frame u.id (S.Ext t)).kids.map (·.root))) = some u.root ∧ (Tight (S.EvBoth b) D
        (all (S.judge n) (S.frame u.id (S.Ext t)).kids D) ∧ ∀ x ∈ run (get D) (all (S.judge n)
        (S.frame u.id (S.Ext t)).kids D), x = some D ∧ S.UnfBoth b D u) := fun op => by
      obtain ⟨W, z', F, -, out, -, j⟩ := stepBoth H k h a ti op
      cases tb.symm.trans F.tab
      cases az.uniq F.anc
      refine ⟨run_mono (h.get_mono (older_suffix D z)) F.app, ?_⟩
      suffices ∀ l : List (Node T), (∀ c ∈ l, S.Semi D c (out c) ∧ run (get (older D z)) (S.ver S.reg c) = some (out c)) →
          Tight (S.EvBoth b) D (all (S.judge n) l D) ∧ ∀ x ∈ run (get D) (all (S.judge n) l D), x = some D ∧
            ∀ c ∈ l, S.UnfBoth b D c from (this _ j).imp_right fun g x m => (g x m).imp_right (.mk F)
      intro l hl
      induction l with
      | nil => exact ⟨.ret, fun x m => by cases m; simp⟩
      | cons c l il =>
        obtain ⟨⟨c1, c2⟩, hl⟩ := List.forall_mem_cons.1 hl
        obtain ⟨w, aw⟩ := ver_at k h (older_suffix D z) c2 (H.an _).1
        obtain ⟨-, -, -, v, -, -, -, m, -⟩ := aw.ch k
        obtain ⟨i1, i2⟩ := ih c1 (aw.mono (h.get_mono (older_suffix D z))) (by have := h.time_lt m; omega)
        refine ⟨i1.bind fun x m => (i2 x m).1 ▸ (il hl).1, fun x m => ?_⟩
        obtain ⟨y, m1, m2⟩ := run_bind_some.1 m
        obtain ⟨rfl, u1⟩ := i2 y m1
        exact ((il hl).2 x m2).imp_right fun g => List.forall_mem_cons.2 ⟨u1, g⟩
    simp only [judge, tb]
    rw [if_pos ⟨x, hx, va⟩]
    refine ⟨Tight.bind (fun r E y => ?_) fun x m => ?_, fun x m => ?_⟩
    · obtain ⟨r', y', rfl⟩ := logged_ends y
      exact (rg.tight h r' E y').imp_right fun ⟨p, s, q⟩ => ⟨p, s, q.imp_left fun q => ⟨q.1, by rw [q.2]; rfl⟩⟩
    · obtain ⟨e, m⟩ := logged_run m
      rw [e, if_pos (key (each_pairs.1 m)).1]; exact (key (each_pairs.1 m)).2.1
    · obtain ⟨y, m1, m2⟩ := run_bind_some.1 m
      obtain ⟨e, m1⟩ := logged_run m1
      rw [e, if_pos (key (each_pairs.1 m1)).1] at m2; exact (key (each_pairs.1 m1)).2.2 x m2
theorem trial_ok (H : S.SoundBoth b) (hc : ∀ i, b.com i) (K : S.Keys D0) (hk : S.Adds k) {A : P T (Node T)} (hq : Len A q)
    {r} (x : Ends (S.trial A D0) D0 r E) : (Free (S.EvBoth b) E → r ≠ some none) ∧
      ∀ D, D <:+ E → Free (S.EvBoth b) D.tail → S.size D ≤ S.size D0 + q + k + 1 := by
  have nn : ∀ {β γ} {P : P T β} {f : β → Sys.P T γ} {D r}, Ends (P.bind f) D r E → Ends P D none E → r = none :=
    fun x y => by rw [← x.ran, run_bind, y.ran]; rfl
  rcases x.of_bind with y | ⟨⟨u, D1⟩, _, y, x1⟩
  · obtain ⟨_, z, -⟩ := logged_ends y
    have := size_le_add (S := S) z.suf (hq _ _ _ z)
    exact ⟨fun _ => by simp [nn x y], fun D s _ => by have := size_suf (S := S) s; omega⟩
  obtain ⟨_ | _, z, e⟩ := logged_ends y <;> cases e
  have l1 := size_le_add (S := S) z.suf (hq _ _ _ z)
  have ck : ∀ {r E}, Ends ((S.ver S.reg u).bind fun o => test (S.True' u o.2)) D1 r E → S.size E ≤ S.size D1 + k :=
    fun w => w.of_bind.elim (hk _ _ _ _) fun ⟨_, _, a, c⟩ => test_ends c ▸ hk _ _ _ _ a
  rcases x1.of_bind with y1 | ⟨⟨_, D2⟩, _, y1, x2⟩
  · obtain ⟨_, w, -⟩ := logged_ends y1
    have := ck w
    exact ⟨fun _ => by simp [nn x1 y1], fun D s _ => by have := size_suf (S := S) s; omega⟩
  obtain ⟨_ | _, w, e⟩ := logged_ends y1 <;> cases e
  have l2 := ck w
  have j : Free (S.EvBoth b) D2 → Tight (S.EvBoth b) D2 (S.judge D2.length u D2) ∧
      ∀ x ∈ run (get D2) (S.judge D2.length u D2), x = some D2 ∧ S.UnfBoth b D2 u := fun f => by
    obtain ⟨o, a, t⟩ := run_bind_some.1 w.ran
    have k2 := (K.ends z).ends w
    obtain ⟨c, ac⟩ := ver_at k2 f List.suffix_rfl a (H.an _).1
    obtain ⟨-, -, -, v, -, -, -, m, -⟩ := ac.ch k2
    exact judge_ok H hc k2 f ⟨a, run_test.1 t⟩ ac (older_cons (f.get m)).length_le
  refine ⟨fun f e => ?_, fun D s f => ?_⟩
  · obtain ⟨j1, j2⟩ := j (f.suffix x2.suf)
    rcases j1 _ _ x2 with rfl | ⟨p, s, ⟨-, c⟩ | c⟩
    · cases (j2 none (x2.ran.trans e)).1
    · rw [c] at e; cases e
    · exact c (f.suffix s)
  · rcases List.suffix_or_suffix_of_suffix s x2.suf with c | c
    · have := size_suf (S := S) c; omega
    rcases suffix_tail c with rfl | c
    · omega
    have := (j (f.suffix c)).1.size (S := S) x2 s f
    omega

theorem vers_ok {B : T.C → Option T.V} {ks l} (a : run B (S.vers ks) = some l) :
    ∀ c ∈ ks, run B (S.ver S.reg c) = some ((get l c).getD (S.zero, [])) := by
  induction ks generalizing l with
  | nil => simp
  | cons y ks ih =>
    simp only [vers, run_bind_some, run_ret, Option.some.injEq] at a
    obtain ⟨o, a1, l, a2, rfl⟩ := a
    intro c m
    by_cases e : y = c
    · simpa [get, e] using e ▸ a1
    · simpa [get, e] using ih a2 c ((List.mem_cons.1 m).resolve_left (Ne.symm e))

theorem addsOn (h : ∀ i t, I i → 2 + (S.len i + 1) + (((S.qs i t).map (·.1)).toFinset.card +
    ((S.qs i t).map fun q => q.2.2.length + 1).sum) ≤ k) : S.AddsOn I k := fun u D r E i x => by
  refine size_le_add x.suf (Len.le (n := 1 + (1 + (S.len u.id + 1 + (k - (2 + (S.len u.id + 1)))))) ?_ ?_ D r E x)
  · refine Len.key.bind fun _ => Len.stm.bind fun _ => .test_bind fun e => (Len.chain.le e.1.le).bind fun o => ?_
    refine Len.le (Len.bind (m := 0) (Len.opns _) fun _ => Len.test_bind fun _ => ?_) ?_
    · exact .ret
    · have := h u.id o.2 i; omega
  · have := h u.id [] i; omega

variable [Fintype T.V] [Nonempty T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a : ℕ}
/-- **The judge bound.** The judge concedes, or goes deeper than the log is long, with chance at most kapRows plus nJ Q p. -/
theorem judge_bound (H : S.SoundBoth b) (hc : ∀ i, b.com i) (R : S.RareRows fam p ε t εf a)
    (hJ : ∀ i m U, (b.cand i m U).length ≤ nJ) (K : S.Keys D0) (f : Free (S.EvBoth b) D0) (hk : S.Adds k)
    {A : P T (Node T)} (hq : Len A q) (hQ : Q = S.size D0 + q + k + 1) :
    ex (fun r _ => if r = some none then 1 else 0) (S.trial A D0) D0 ≤ kapRows p ε t εf a Q + nJ * Q * p := by
  refine le_trans (ex_mono fun r E x => ?_) (eventBoth_le R hJ f fun r E x => hQ ▸ (trial_ok H hc K hk hq x).2)
  by_cases c : Free (S.EvBoth b) E
  · simp [c, (trial_ok H hc K hk hq x).1 c]
  · simp only [c, not_false_eq_true, ite_true]; split_ifs <;> norm_num
end Sys
end LazyTwins
