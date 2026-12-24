import Glaze.Game.Quantum.Proof.Sessions.TiedSeq
import Glaze.Game.Quantum.Proof.Sessions.TiedPools
/-! # The step Score on both sides -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
variable {F : Ctx Γ} {α : Type} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ} {i : Party Γ.ρ} {id : B32} {b run : ℕ}
  {seeds : Party Γ.ρ → B32}

/-- What lies under the seeds that were opened. -/
abbrev opn (N : Notes Γ) (a : Site Γ) (sd : B32) : Option (Sown Γ) := (N.opened a).filter (·.1 = sd)
theorem members_pure {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} (S : Finset (Party Γ.ρ)) (d : α)
    {f : Party Γ.ρ → Prog Q R α} {val : Party Γ.ρ → α} (e : ∀ l, lawWith h (f l) s = .pure (val l, s)) :
    lawWith h (forMembers S d f) s = .pure (fun l => if l ∈ S then val l else d, s) :=
  Sess.lawWith_each_pure fun l => by split_ifs; exacts [e l, rfl]
theorem eq_of_pure {p : PMF α} {a y : α} (e : p = .pure a) (h : y ∈ p.support) : y = a := (PMF.mem_support_pure_iff ..).1 (e ▸ h)
/-- A block that is not bound gets a refusal. -/
theorem score_refused (k) {l : Ledger Γ} (h : ∀ p, l.pools id = some p → ∀ w ct, p.stage b ≠ .bound w ct) :
    control k i run (.inr (.score id b seeds)) l = pure (.refused, l) := by
  simp only [control]
  split
  · split
    · exact absurd ‹_› (h _ ‹_› _ _)
    · rfl
  · rfl

/-! ## Reads on one side -/
/-- The program reads points that the table `T` holds, and returns `a`. -/
def Rereads (F : Ctx Γ) (N : Notes Γ) (led : Party Γ.ρ → Ledger Γ) (u : LSt Γ) (i : Party Γ.ρ) (T : Sess.Table Γ) (p : Code Γ α) (a : α) : Prop :=
  ∀ s : RSt Γ, s.2 = T → s.1.2.stop ≠ none ∨ Good F N led u s → ∀ r ∈ (lawWith (rightOp F i) p s).support,
    r.1 = a ∧ r.2.2 = T ∧ (r.2.1.2.stop ≠ none ∨ Good F N led u r.2)
theorem rereads_ora {T : Sess.Table Γ} {z : Ora Γ} {a} (h : T z = some a) : Rereads F N led u i T (op (.ora z)) a := by
  rintro s rfl hs r hr
  rw [op, lawWith_call] at hr
  refine hs.elim (fun c => ?_) fun H => ?_
  · have := stop_rightIn F (.act i (.ora z)) s c r hr
    rw [right_ora_some F i h, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, rfl, .inl this⟩
  · rw [right_ora_some F i h, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨rfl, rfl, H.reread h⟩
theorem rereads_members {T : Sess.Table Γ} (S : Finset (Party Γ.ρ)) (d : α) {f : Party Γ.ρ → Code Γ α} {val : Party Γ.ρ → α}
    (h : ∀ l ∈ S, Rereads F N led u i T (f l) (val l)) : Rereads F N led u i T (forMembers S d f) fun l => if l ∈ S then val l else d := by
  intro s hT hs r hr
  have := Sess.each_inv _ (fun D (s : RSt Γ) => (∀ m x, D m = some x → x = if m ∈ S then val m else d) ∧ s.2 = T ∧
    (s.1.2.stop ≠ none ∨ Good F N led u s)) (fun m D s _ I y hy => ?_) ⟨nofun, hT, hs⟩ r hr
  · exact ⟨funext fun m => this.1 m _ rfl, this.2⟩
  have : y.1 = (if m ∈ S then val m else d) ∧ y.2.2 = T ∧ (y.2.1.2.stop ≠ none ∨ Good F N led u y.2) := by
    split_ifs at hy ⊢ with c
    · exact h m c s I.2.1 I.2.2 y hy
    · rw [mem_lawWith_pure.1 hy]; exact ⟨rfl, I.2⟩
  refine ⟨fun m' x e => ?_, this.2⟩
  by_cases c : m' = m
  · subst c; rw [update_self] at e; exact (Option.some.inj e).symm.trans this.1
  · exact I.1 m' x ((update_of_ne c ..).symm.trans e)
/-- The commitments that the left party looks up. One that a hidden party made comes from its opened seed, or sets the flag. -/
theorem left_commits (H : Good F N led u v) (S : Finset (Party Γ.ρ)) :
    ∀ r ∈ (lawWith (leftOp F i) (forMembers S 0 fun l => op (.ora (.padCommit id l b (seeds l)))) u).support,
      r.1 = (fun l => if l ∈ S then rd F (opn N) (.padCommit id l b (seeds l)) else 0) ∧ Good F N led r.2 v ∧ ∀ l ∈ S, r.2.2.bad ∨
        opn N (id, b, l) (seeds l) ≠ none ∨ N.made (id, b, l) ≠ some (rd F (opn N) (.padCommit id l b (seeds l))) := by
  intro r hr
  have := Sess.each_inv _ (fun D (s : LSt Γ) => Good F N led s v ∧ ∀ l x, D l = some x →
    x = (if l ∈ S then rd F (opn N) (.padCommit id l b (seeds l)) else 0) ∧ (l ∈ S → s.2.bad ∨
      opn N (id, b, l) (seeds l) ≠ none ∨ N.made (id, b, l) ≠ some (rd F (opn N) (.padCommit id l b (seeds l)))))
    (fun m D s _ I y hy => ?_) ⟨H, nofun⟩ r hr
  · exact ⟨funext fun m => (this.2 m _ rfl).1, this.1, fun l => (this.2 l _ rfl).2⟩
  have : Good F N led y.2 v ∧ (s.2.bad → y.2.2.bad) ∧ y.1 = (if m ∈ S then rd F (opn N) (.padCommit id m b (seeds m)) else 0) ∧
      (m ∈ S → y.2.2.bad ∨ opn N (id, b, m) (seeds m) ≠ none ∨
        N.made (id, b, m) ≠ some (rd F (opn N) (.padCommit id m b (seeds m)))) := by
    split_ifs at hy ⊢ with c
    · obtain rfl := eq_of_pure ((lawWith_call ..).trans (left_ora F i (.padCommit id m b (seeds m)) s)) hy
      refine ⟨I.1.looked (z := .padCommit id m b (seeds m)) (fun h => h) _, bad_looked _ _ _, by rw [I.1.under_eq], fun _ => ?_⟩
      by_cases e : opn N (id, b, m) (seeds m) ≠ none
      · exact .inr (.inl e)
      refine or_iff_not_imp_left.2 fun n => .inr fun k => n ?_
      have e' : ¬ s.2.under (id, b, m) (seeds m) ≠ none := by rw [I.1.under_eq]; exact e
      rw [I.1.seeds.made] at k
      obtain ⟨x, hx, k⟩ := Option.map_eq_some_iff.1 k
      simp only [Late.looked, if_neg e']
      exact .inr ⟨x, hx, by rw [I.1.under_eq]; exact k⟩
    · rw [mem_lawWith_pure.1 hy]; exact ⟨I.1, fun h => h, rfl, fun h => absurd h c⟩
  refine ⟨this.1, fun l x e => ?_⟩
  by_cases c : l = m
  · subst c; rw [update_self] at e; exact ⟨(Option.some.inj e).symm.trans this.2.2.1, this.2.2.2⟩
  · have k := I.2 l x ((update_of_ne c ..).symm.trans e)
    exact ⟨k.1, fun h => (k.2 h).imp_left this.2.1⟩
theorem left_pad (H : Good F N led u v) (l sd n) :
    lawWith (leftOp F i) (op (.ora (.cellPad id l b sd n))) u = .pure (rd F (opn N) (.cellPad id l b sd n), u) := by
  rw [op, lawWith_call, left_ora, H.under_eq]; rfl
/-- The table of the right side holds the commitment and the pads of the seed that the translator sends on. -/
theorem Good.sent (H : Good F N led u v) {l sd cm} (known : Known N.made N.stand (id, b, l) cm)
    (e : rd F (opn N) (.padCommit id l b sd) = cm) (fit : opn N (id, b, l) sd ≠ none ∨ N.made (id, b, l) ≠ some cm) :
    v.2 (.padCommit id l b ((N.stand ((id, b, l), cm)).elim sd (·.1))) = some (cmR N.stand (id, b, l) cm) ∧
    ∀ n, v.2 (.cellPad id l b ((N.stand ((id, b, l), cm)).elim sd (·.1)) n) =
      some (rd F (opn N) (.cellPad id l b sd n) + shift F N.stand (id, b, l) cm n) := by
  have shown {y} (h : opn N (id, b, l) sd = some y) : u.2.sealed (id, b, l) = some y ∧ y.1 = sd := by
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
    rw [H.seeds.opened] at h1
    split_ifs at h1; exact ⟨h1, of_decide_eq_true h2⟩
  unfold cmR shift
  rcases k : N.stand ((id, b, l), cm) with _ | x
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (fit.resolve_right fun c => c (known.resolve_right fun c => c k))
    obtain ⟨h1, rfl⟩ := shown hy
    have has := (H.seeds.sealed _ y h1).2.2
    simp only [rd, hy, Option.elim] at e ⊢
    exact ⟨e ▸ has.1, fun n => (has.2 n).trans (congrArg some (add_zero _).symm)⟩
  · have hx := H.seeds.stand _ _ x k
    rcases hy : opn N (id, b, l) sd with _ | y
    · simp only [rd, hy, Option.elim] at e ⊢
      exact ⟨hx.1.1, fun n => (hx.1.2 n).trans (congrArg some (by rw [e]; exact (add_sub_cancel ..).symm))⟩
    · simp only [rd, hy, Option.elim] at e
      exact absurd (by rw [H.seeds.made]; simp only [(shown hy).1, Option.map, e]) hx.2.2.1

/-! ## The step -/
/-- The challenge that is picked in attempt `n`. -/
def picked (F : Ctx Γ) (N : Notes Γ) (id : B32) (b : ℕ) (seeds : Party Γ.ρ → B32) (S : Finset (Party Γ.ρ)) (w : View Γ) (n : Fin Γ.ρ.K) :
    Option Chal :=
  Sess.pickAt (Γ := Γ) F.g F.k (muOf F.g F.k.pk w.msg) (w.sums n - ∑ l ∈ S, if l ∈ S then rd F (opn N) (.cellPad id l b (seeds l) n) else 0)
/-- The ledger that the translator finds. -/
theorem score_echo {l : Ledger Γ} {p w ct} (hp : l.pools id = some p) (st : p.stage b = .bound w ct)
    (ok : ∀ j ∈ p.set, rd F (opn N) (.padCommit id j b (seeds j)) = w.cms j) (o : Block Γ Score)
    (zero : ∀ n, picked F N id b seeds p.set w n = none → o n = 0) (z) :
    ∀ e ∈ (fixed (echoed F N z (.scores o)) (control F.k i run (.inr (.score id b seeds)) l)).support,
      e.2 = l.staged id p b (.scored ct (picked F N id b seeds p.set w) o) := by
  let h : (x : Op Γ) → Unit → PMF (x.Ans × Unit) := fun x _ => .pure (echoed F N z (.scores o) x, ())
  have e0 (x) : lawWith h (op x) () = .pure (echoed F N z (.scores o) x, ()) := lawWith_call ..
  have e1 : lawWith h (forMembers p.set (0 : Dig) fun j => op (.ora (.padCommit id j b (seeds j)))) () =
      .pure (fun l => if l ∈ p.set then rd F (opn N) (.padCommit id l b (seeds l)) else 0, ()) :=
    members_pure p.set 0 fun j => e0 (.ora (.padCommit id j b (seeds j)))
  have e2 (n) := members_pure p.set 0 fun j => e0 (.ora (.cellPad id j b (seeds j) n))
  have e3 : lawWith h (each Γ.ρ.K fun n => do
      let pads ← forMembers p.set 0 fun j => op (.ora (.cellPad id j b (seeds j) n))
      let c ← steer F.k (muOf F.g F.k.pk w.msg) (w.sums n - ∑ j ∈ p.set, pads j)
      (c, ·) <$> c.elim (pure 0) fun c => op (.score id p.set (number b n) c)) () =
      .pure (fun n => (picked F N id b seeds p.set w n, o n), ()) := Sess.lawWith_each_pure fun n => by
    rw [lawWith_seq, e2, PMF.pure_bind, lawWith_seq, Sess.lawWith_steer (g := F.g) fun _ => rfl, PMF.pure_bind, lawWith_map]
    change PMF.map (fun r => ((picked F N id b seeds p.set w n, r.1), r.2))
      (lawWith h ((picked F N id b seeds p.set w n).elim (pure 0) fun c => op (.score id p.set (number b n) c)) ()) = _
    rcases k : picked F N id b seeds p.set w n with _ | c
    · rw [zero n k]; exact PMF.pure_map ..
    · have m : number b n % Γ.ρ.K = n.val := by simp [number, Nat.mod_eq_of_lt n.2]
      have a : anyOf (fun k : Fin Γ.ρ.K => number b n % Γ.ρ.K = k.val) = some n := by
        rw [anyOf, dif_pos ⟨n, m⟩]; exact congrArg some (Fin.ext ((Exists.choose_spec (p := fun k : Fin Γ.ρ.K => _ = k.val) _).symm.trans m))
      refine (congrArg (PMF.map _) (e0 (.score id p.set (number b n) c))).trans ((PMF.pure_map ..).trans ?_)
      simp only [echoed, a, Option.map, Option.getD]
  intro e he
  have hy : (e, ()) ∈ (lawWith h (control F.k i run (.inr (.score id b seeds)) l) ()).support := by
    rw [lawWith_still (G := echoed F N z (.scores o)) fun _ => rfl]; exact (PMF.mem_support_map_iff ..).2 ⟨e, he, rfl⟩
  simp only [control, hp, st] at hy
  rw [lawWith_seq, e1, PMF.pure_bind, if_pos fun j hj => (if_pos hj).trans (ok j hj), lawWith_seq,
    Sess.lawWith_digest (g := F.g) fun _ => rfl, PMF.pure_bind, lawWith_seq, e3, PMF.pure_bind] at hy
  rw [(Prod.mk.inj (mem_lawWith_pure.1 hy)).1]
/-- One attempt of the block. -/
theorem score_pass (H : Good F N led u v) {S : Finset (Party Γ.ρ)} {w w' : View Γ} {seeds' : Party Γ.ρ → B32} (n : Fin Γ.ρ.K)
    (sums : w'.sums = w.sums + ∑ l ∈ S, shift F N.stand (id, b, l) (w.cms l))
    (pads : ∀ l ∈ S, v.2 (.cellPad id l b (seeds' l) n) =
      some (rd F (opn N) (.cellPad id l b (seeds l) n) + shift F N.stand (id, b, l) (w.cms l) n)) :
    Ties F i (fun r r' => r.1 = r'.1 ∧ r.1.1 = picked F N id b seeds S w n ∧ (r.1.1 = none → r.1.2 = 0) ∧ Good F N led r.2 r'.2 ∧ r'.2.2 = v.2)
      (do let pads ← forMembers S 0 fun j => op (.ora (.cellPad id j b (seeds j) n))
          let c ← steer F.k (muOf F.g F.k.pk w.msg) (w.sums n - ∑ j ∈ S, pads j)
          (c, ·) <$> c.elim (pure 0) fun c => op (.score id S (number b n) c)) u
      (do let pads ← forMembers S 0 fun j => op (.ora (.cellPad id j b (seeds' j) n))
          let c ← steer F.k (muOf F.g F.k.pk w.msg) (w'.sums n - ∑ j ∈ S, pads j)
          (c, ·) <$> c.elim (pure 0) fun c => op (.score id S (number b n) c)) v := by
  refine .left fun r hr _ => .right fun r' hr' go => ?_
  rw [members_pure S 0 fun l => left_pad H l (seeds l) n, PMF.mem_support_pure_iff] at hr; subst hr
  obtain ⟨e1, e2, e3⟩ := rereads_members S (0 : Pad 10) (f := fun j => op (.ora (.cellPad id j b (seeds' j) n)))
    (fun l hl => rereads_ora (pads l hl)) v rfl (.inr H) r' hr'
  have H' := e3.resolve_left fun c => c go
  have e : w'.sums n - ∑ j ∈ S, r'.1 j = w.sums n - ∑ l ∈ S, if l ∈ S then rd F (opn N) (.cellPad id l b (seeds l) n) else 0 := by
    rw [e1, sums, sum_congr rfl fun l hl => if_pos hl, sum_congr rfl fun l hl => if_pos hl, sum_add_distrib, Pi.add_apply, Finset.sum_apply]
    abel
  refine .left fun y hy _ => .right fun y' hy' _ => ?_
  rw [Sess.lawWith_steer (left_hash F i · u), PMF.mem_support_pure_iff] at hy; subst hy
  rw [Sess.lawWith_steer (right_hash F i · r'.2), e, PMF.mem_support_pure_iff] at hy'; subst hy'
  change Ties F i _ ((picked F N id b seeds S w n, ·) <$> (picked F N id b seeds S w n).elim (pure 0) _) u
    ((picked F N id b seeds S w n, ·) <$> (picked F N id b seeds S w n).elim (pure 0) _) r'.2
  rcases picked F N id b seeds S w n with _ | c
  · exact .pure (.inr ⟨rfl, rfl, fun _ => rfl, H', e2⟩)
  · have one := Ties.op (x := .score id S (number b n) c) (x' := .score id S (number b n) c)
      ((score_tied H' i id S (number b n) c).mono (fun _ _ k => Or.inr k) le_rfl le_rfl)
    refine Ties.seq (α := Score) (β := Score) one fun a a' _ k => ?_
    exact .pure (.inr ⟨congrArg (some c, ·) k.1, rfl, nofun, k.2.1, k.2.2.2.2.trans e2⟩)

theorem stepOk_score (F : Ctx Γ) (id b seeds) : StepOk F (.score id b seeds) := by
  intro N led u v i run H r hr
  by_cases bd : ∃ p w ct, (N.ledger i).pools id = some p ∧ p.stage b = .bound w ct
  · obtain ⟨p, w, ct, hp, st⟩ := bd
    have hi := (H.backed i id p hp).1
    simp only [Notes.before, Notes.stage, hp, st, Option.map] at hr
    rw [lawWith_seq, members_pure p.set 0 fun l => side_read F N (.padCommit id l b (seeds l)) v, PMF.pure_bind] at hr
    rw [mem_lawWith_pure.1 hr]
    refine .inr ?_
    by_cases ok : ∀ l ∈ p.set, (if l ∈ p.set then rd F (opn N) (.padCommit id l b (seeds l)) else 0) = w.cms l
    swap
    · simp only [if_neg ok, control, hp, st]
      refine ⟨hi, fun y hy => ?_⟩
      obtain ⟨x, hx, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨e1, e2, -⟩ := left_commits H p.set x hx
      rw [e1, if_neg ok] at hy
      rw [mem_lawWith_pure.1 hy]; exact .inr ⟨rfl, e2⟩
    simp only [if_pos ok]
    refine ⟨fun _ => H, fun _ => ?_⟩
    obtain ⟨stage, hp', rel⟩ := (H.ledger i).held id p hp
    have rel := rel b
    rw [st] at rel
    generalize st' : stage b = s' at rel
    cases rel with
    | bound _ _ w' ct' tw msg cms sums =>
    have ok' (l) (hl : l ∈ p.set) : rd F (opn N) (.padCommit id l b (seeds l)) = w.cms l := (if_pos hl).symm.trans (ok l hl)
    simp only [control, hp, st, hp', st', msg]
    refine Ties.left fun x hx good => ?_
    obtain ⟨e1, H1, e3⟩ := left_commits H p.set x hx
    have sent (l) (hl : l ∈ p.set) := H1.sent (cms l hl).1 (ok' l hl) (ok' l hl ▸ (e3 l hl).resolve_left good)
    refine Ties.right fun x' hx' go => ?_
    obtain ⟨f1, f2, f3⟩ := rereads_members p.set (0 : Dig) (f := fun j => op (.ora (.padCommit id j b
      ((N.stand ((id, b, j), w.cms j)).elim (seeds j) (·.1))))) (fun l hl => rereads_ora (sent l hl).1) v rfl (.inr H1) x' hx'
    have H2 := f3.resolve_left fun c => c go
    rw [e1, f1, if_pos ok, if_pos fun l hl => (if_pos hl).trans (cms l hl).2.symm]
    refine .left fun y hy _ => .right fun y' hy' _ => ?_
    rw [left_digest, PMF.mem_support_pure_iff] at hy; subst hy
    rw [right_digest, PMF.mem_support_pure_iff] at hy'; subst hy'
    refine Ties.seq (Ties.each _ _ (fun D u' v' => Good F N led u' v' ∧ v'.2 = v.2 ∧ ∀ m a, D m = some a → a.1 = a.2 ∧
      a.1.1 = picked F N id b seeds p.set w m ∧ (a.1.1 = none → a.1.2 = 0)) (fun m D u' v' _ I => ?_) ⟨H2, f2, nofun⟩) fun a a' _ I => ?_
    · refine (score_pass I.1 m sums fun l hl => I.2.1 ▸ (sent l hl).2 m).mono fun a a' _ k => ⟨k.2.2.2.1, k.2.2.2.2.trans I.2.1, fun m' c e => ?_⟩
      by_cases j : m' = m
      · subst j; rw [update_self] at e; cases e; exact ⟨k.1, k.2.1, k.2.2.1⟩
      · exact I.2.2 m' c ((update_of_ne j ..).symm.trans e)
    have same : a'.1 = a.1 := funext fun m => (I.2.2 m _ rfl).1.symm
    have pk : (fun n => (a.1 n).1) = picked F N id b seeds p.set w := funext fun m => (I.2.2 m _ rfl).2.1
    rw [same, pk]
    refine .pure (.inr fun y hy => ?_)
    rw [mem_lawWith_pure.1 hy]
    exact .inr ⟨rfl, score_echo hp st ok' _ (fun n e => (I.2.2 n _ rfl).2.2 ((congrFun pk n).trans e)) _,
      I.1.restage hp hp' (.scored ct ct' _ _ tw)⟩
  · have no (p) (hp : (N.ledger i).pools id = some p) (w ct) : p.stage b ≠ .bound w ct := fun e => bd ⟨p, w, ct, hp, e⟩
    have no' (p') (hp' : (led i).pools id = some p') (w' ct') : p'.stage b ≠ .bound w' ct' := fun e => by
      rcases hp : (N.ledger i).pools id with _ | p
      · rw [((H.ledger i).absent id hp).1] at hp'; cases hp'
      · obtain ⟨stage, k, rel⟩ := (H.ledger i).held id p hp
        obtain rfl := Option.some.inj (k.symm.trans hp')
        have rel := rel b
        rw [show stage b = _ from e] at rel
        generalize st : p.stage b = s at rel
        cases rel; exact no p hp _ _ st
    have e : N.before F.U.1 i run (.score id b seeds) = pure (some (.score id b seeds), N) := by
      simp only [Notes.before]
      split
      · next p w ct k =>
        obtain ⟨q, hq, k⟩ := Option.map_eq_some_iff.1 k
        exact absurd (Prod.mk.inj k).2 (no q hq _ _)
      · rfl
    rw [e] at hr
    rw [mem_lawWith_pure.1 hr]
    refine .inr ⟨fun _ => H, fun _ => ?_⟩
    rw [score_refused _ no, score_refused _ no']
    refine Coupled.pure (.inr fun y hy => ?_)
    rw [mem_lawWith_pure.1 hy]
    refine .inr ⟨rfl, fun e he => ?_, H.same i⟩
    rw [score_refused _ no] at he
    rw [(PMF.mem_support_pure_iff ..).1 he]

end Glaze.Game.Quantum.Sessions.Pairing
