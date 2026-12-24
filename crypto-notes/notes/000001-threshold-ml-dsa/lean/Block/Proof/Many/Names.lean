import Block.Proof.Many.Routes
/-! # New parties, names and the board -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {w u : Cfg G Q} {r : Config (scheme Q)} {σ : Type}

def inc : Task → ℕ × ℕ × ℕ | .keygen _ => (1, 0, 0) | .reshare .. => (0, 1, 0) | .batch .. => (0, 0, 1)
def accept (b : Prep) (sid : ℕ) (t : Task) (N : Named) : Prep := { b with named := update b.named sid (t, N), count := b.count + inc t }
theorem name_eq (b : Prep) (sid t N) : b.name Q bad sid t N =
    if b.named sid = none ∧ t.Fit bad ∧ b.count + inc t ≤ (1, Q.resharings, Q.blocks) ∧ b.Tossed sid t then accept b sid t N else b := by cases t <;> rfl
theorem nameUpTo_eq (b : Prep) (sid t N) : b.nameUpTo G Q bad sid t N =
    if b.named sid = none ∧ t.Fit bad ∧ b.count + inc t ≤ (G, Q.resharings, Q.blocks) ∧ b.Tossed sid t ∧ t.Homed sid then accept b sid t N else b := by
  cases t <;> rfl
variable (H : Tied bad g w u r)
include H
theorem Tied.boards {B Bu Br : Board rounds} (c : ∀ o, BoardCell o w.shared.2 B) (cu : ∀ o, BoardCell o u.shared.2 Bu)
    (cr : ∀ o, BoardCell o r.shared.2 Br) (a : Bu.offer = B.offer ∧ Bu.leave = B.leave ∧ Bu.heads = B.heads)
    (b : Br.offer = B.offer ∧ Br.leave = B.leave ∧ Br.heads = []) :
    Tied bad g ⟨w.log, w.state, w.shared.1, B⟩ ⟨u.log, u.state, u.shared.1, Bu⟩ ⟨r.log, r.state, r.shared.1, Br⟩ :=
  have T := H.tidy
  { H with
    tidy := { T with counted := fun x j h => (congrFun ((c _).counted x rfl) j).trans (T.counted x j h) }
    unear := ⟨H.unear.part, H.unear.prep, fun o p => (c o).symm.trans ((H.unear.board o p).trans (cu o)), a.1, a.2.1⟩
    uheads := a.2.2
    rnear := ⟨H.rnear.part, H.rnear.prep, fun o p => (c o).symm.trans ((H.rnear.board o p).trans (cr o)), b.1, b.2.1⟩
    rheads := b.2.2 }
theorem Tied.renumber {sid} (h : w.shared.1.1.named sid = none) (v) :
    Tied bad g ⟨w.log, w.state, (w.shared.1.1, ⟨w.shared.1.2.key, update w.shared.1.2.number sid v⟩), w.shared.2⟩
      ⟨u.log, u.state, (u.shared.1.1, ⟨u.shared.1.2.key, update u.shared.1.2.number sid v⟩), u.shared.2⟩ r := by
  have T := H.tidy
  have ne {o} (a : w.shared.1.1.named o ≠ none) : update w.shared.1.2.number sid v o = w.shared.1.2.number o := update_of_ne (a := o) (fun e => a (e ▸ h)) ..
  have ours {j o} : Ours j (w.shared.1.1, ⟨w.shared.1.2.key, update w.shared.1.2.number sid v⟩) o ↔ Ours j w.shared.1 o :=
    ⟨fun b => Ours.mono (z := (w.shared.1.1, ⟨w.shared.1.2.key, update w.shared.1.2.number sid v⟩)) (z' := w.shared.1) (fun _ _ => id)
      (fun _ _ _ a => (ne (a.trans_ne nofun)).symm) b,
      fun b => Ours.mono (z := w.shared.1) (z' := (w.shared.1.1, ⟨w.shared.1.2.key, update w.shared.1.2.number sid v⟩)) (fun _ _ => id)
      (fun _ _ _ a => ne (a.trans_ne nofun)) b⟩
  have free {o} (f : Free g (w.shared.1.1, ⟨w.shared.1.2.key, update w.shared.1.2.number sid v⟩) o) : Free g w.shared.1 o :=
    fun j a b => f j a (ours.2 b)
  exact { H with
    tidy := { T with numbered := fun o c N a => (ne (a.trans_ne nofun)).trans_lt (T.numbered o c N a)
                     rooted := fun o a => ours.2 (by have b := T.rooted o a; rwa [← ne (Ours.named b)] at b) }
    unear := let N := H.unear.mono fun o a => a ∘ ours.2; ⟨N.1, N.2, N.3, N.4, N.5⟩
    unumber := fun o a => by
      by_cases e : o = sid
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]; exact H.unumber o (a.imp_left (· ∘ ours.2))
    uruns := fun i n a => H.uruns i n fun c o st sc => a c o st sc ∘ ours.2
    rnear := let N := H.rnear.mono fun o => free; ⟨N.1, N.2, N.3, N.4, N.5⟩
    rruns := fun i n a => H.rruns i n fun c st => (a c st).imp fun _ b => ⟨b.1, free b.2⟩
    back := fun i n c o st sc f => H.back i n c o st sc (free f)
    rours := fun j k y a => let ⟨c, o, b⟩ := H.rours j k y a; ⟨c, o, b.1, b.2.1, ours.2 b.2.2⟩ }
theorem Tied.unnamed {sid} (h : w.shared.1.1.named sid = none) : r.shared.1.1.named sid = none :=
  (H.rnear.prep sid fun _ _ a => Ours.named a h).named.trans h
theorem Tied.accept {sid t N} (h : w.shared.1.1.named sid = none) (fit : t.Fit bad) (cap : (w.shared.1.1.count + inc t).1 ≤ G)
    (num : w.shared.1.2.number sid = w.shared.1.1.count.1) (root : ∀ old h S k, t = .batch old h S k → w.shared.1.1.drawn old ≠ none) :
    Tied bad g ⟨w.log, w.state, (accept w.shared.1.1 sid t N, w.shared.1.2), w.shared.2⟩ ⟨u.log, u.state, (accept u.shared.1.1 sid t N, u.shared.1.2), u.shared.2⟩
      ⟨r.log, r.state, (if Serves g w.shared.1 t then accept r.shared.1.1 sid t N else r.shared.1.1, r.shared.1.2), r.shared.2⟩ := by
  have T := H.tidy
  have grow (o x) (a : w.shared.1.1.named o = some x) : (Many.accept w.shared.1.1 sid t N).named o = some x :=
    (update_of_ne (fun e => nomatch (e ▸ h).symm.trans a) ..).trans a
  have back {o x} (a : (Many.accept w.shared.1.1 sid t N).named o = some x) : o = sid ∧ x = (t, N) ∨ w.shared.1.1.named o = some x := by
    by_cases e : o = sid
    · subst e; simp only [Many.accept, update_self] at a; exact .inl ⟨rfl, (Option.some.inj a).symm⟩
    · exact .inr ((update_of_ne e ..).symm.trans a)
  have ours {j o} : Ours j w.shared.1 o → Ours j (Many.accept w.shared.1.1 sid t N, w.shared.1.2) o :=
    fun b => Ours.mono (z := w.shared.1) (z' := (Many.accept w.shared.1.1 sid t N, w.shared.1.2)) grow (fun _ _ _ _ => rfl) b
  have free {o} (f : Free g (Many.accept w.shared.1.1 sid t N, w.shared.1.2) o) : Free g w.shared.1 o := fun j a b => f j a (ours b)
  have fed {i o t' v} (f : Fed w.shared.1.1.named i o t' v) : Fed (Many.accept w.shared.1.1 sid t N).named i o t' v := ⟨f.1.imp fun _ => grow _ _, f.2⟩
  have cell {b : Prep} {o} (c : PrepCell o w.shared.1.1 b) : PrepCell o (Many.accept w.shared.1.1 sid t N) (Many.accept b sid t N) :=
    ⟨by by_cases e : o = sid <;> simp [Many.accept, e, c.named], c.2, c.3, c.4, c.5⟩
  exact { H with
    tidy := { T with
      fit := fun o t' N' a => (back a).elim (fun e => by cases e.2; exact fit) (T.fit _ _ _)
      cap := cap
      numbered := fun o c N' a => (back a).elim (fun ⟨e, e'⟩ => by cases e'; subst e; exact num.trans_lt (Nat.lt_succ_self _))
        fun a => (T.numbered _ _ _ a).trans_le (Nat.le_add_right ..)
      rooted := fun o a => ours (T.rooted o a)
      facts := fun i => ⟨fun o l a => fed ((T.facts i).1 o l a), fun k o t' v hd L a => fed ((T.facts i).2 k o t' v hd L a)⟩ }
    unear := let N := H.unear.mono fun o a => a ∘ ours; ⟨N.1, fun o p => cell (N.2 o p), N.3, N.4, N.5⟩
    unamed := by simp only [Many.accept, H.unamed]
    ucount := by simp only [Many.accept, H.ucount]
    unumber := fun o a => H.unumber o (a.elim (fun a => .inl (a ∘ ours)) fun ⟨c, N', a⟩ => (back a).imp
      (fun (e : o = sid ∧ _) b => Ours.named b (e.1 ▸ h)) fun a => ⟨c, N', a⟩)
    uruns := fun i n a => H.uruns i n fun c o st sc => a c o st sc ∘ ours
    rnear := let M := H.rnear.mono fun o => free; ⟨M.1, fun o p => by
      dsimp only; split_ifs with c
      · exact cell (M.2 o p)
      · have ne : o ≠ sid := by
          rintro rfl
          cases t with
          | keygen => exact p _ c (.born (update_self ..) num)
          | reshare => exact c trivial
          | batch old =>
            have b := T.rooted old (root _ _ _ _ rfl)
            exact p _ (fun e => c (e ▸ b)) (.next (update_self ..) rfl (ours b))
        exact ⟨(M.2 o p).named.trans (update_of_ne ne ..).symm, (M.2 o p).2, (M.2 o p).3, (M.2 o p).4, (M.2 o p).5⟩, M.3, M.4, M.5⟩
    rcount := by
      obtain ⟨a, b₁, b₂⟩ := H.rcount
      dsimp only
      by_cases c : Serves g w.shared.1 t
      · rw [if_pos c]
        cases t <;> simp only [Many.accept, inc, Serves, Prod.fst_add, Prod.snd_add, Prod.le_def] at c ⊢ <;> omega
      · rw [if_neg c]
        cases t <;> simp only [Many.accept, inc, Serves, Prod.fst_add, Prod.snd_add, Prod.le_def] at c ⊢ <;> omega
    rcoins := by dsimp only; split_ifs <;> exact H.rcoins
    rruns := fun i n a => H.rruns i n fun c st => (a c st).imp fun _ b => ⟨b.1, free b.2⟩
    back := fun i n c o st sc f => H.back i n c o st sc (free f)
    rours := fun j k y a => let ⟨c, o, b⟩ := H.rours j k y a; ⟨c, o, b.1, b.2.1, ours b.2.2⟩ }
/-- A coin is drawn in the game with many keys and on the copy, and in the game with one key if it serves that key. -/
theorem Tied.toss {sid k} (j : sid ∈ w.shared.1.1.joined) :
    Tied bad g ⟨w.log, w.state, (w.shared.1.1.toss sid k, w.shared.1.2), w.shared.2⟩ ⟨u.log, u.state, (u.shared.1.1.toss sid k, u.shared.1.2), u.shared.2⟩
      ⟨r.log, r.state, (if Ours g w.shared.1 (home sid) then r.shared.1.1.toss sid k else r.shared.1.1, r.shared.1.2), r.shared.2⟩ := by
  have T := H.tidy
  have ours {j o} : Ours j (w.shared.1.1.toss sid k, w.shared.1.2) o ↔ Ours j w.shared.1 o :=
    ⟨fun b => Ours.mono (z := (w.shared.1.1.toss sid k, w.shared.1.2)) (z' := w.shared.1) (fun _ _ => id) (fun _ _ _ _ => rfl) b,
      fun b => Ours.mono (z := w.shared.1) (z' := (w.shared.1.1.toss sid k, w.shared.1.2)) (fun _ _ => id) (fun _ _ _ _ => rfl) b⟩
  have free {o} (f : Free g (w.shared.1.1.toss sid k, w.shared.1.2) o) : Free g w.shared.1 o := fun j a b => f j a (ours.2 b)
  exact { H with
    tidy := { T with
      rooted := fun o a => ours.2 (T.rooted o a)
      coined := fun v a => by
        by_cases e : v = sid
        · exact e ▸ T.joined sid j
        · refine T.coined v fun c => a ?_
          rw [lookup_toss, c, if_neg e]; rfl }
    unear := let N := H.unear.mono fun o a => a ∘ ours.2; ⟨N.1, fun o p => toss_pair (N.2 o p) _ _, N.3, N.4, N.5⟩
    unumber := fun o a => H.unumber o (a.imp_left (· ∘ ours.2))
    uruns := fun i n a => H.uruns i n fun c o st sc => a c o st sc ∘ ours.2
    rnear := let M := H.rnear.mono fun o => free; ⟨M.1, fun o p => by
      dsimp only; split_ifs with c
      · exact toss_pair (M.2 o p) _ _
      · refine (toss_frame ?_).symm.trans (M.2 o p)
        rintro rfl
        have b := T.rooted _ (T.joined sid j)
        exact free p _ (fun e => c (e ▸ b)) b, M.3, M.4, M.5⟩
    rcount := by dsimp only; split_ifs <;> exact H.rcount
    rruns := fun i n a => H.rruns i n fun c st => (a c st).imp fun _ b => ⟨b.1, free b.2⟩
    back := fun i n c o st sc f => H.back i n c o st sc (free f)
    rours := fun j k y a => let ⟨c, o, b⟩ := H.rours j k y a; ⟨c, o, b.1, b.2.1, ours.2 b.2.2⟩
    ucoins := by simp only [Prep.toss, H.ucoins]
    rcoins := by have := H.rcoins; dsimp only; split_ifs <;> simp only [Prep.toss, List.length_append, List.length_singleton] <;> omega }
/-- A command that the party refuses enters the logs of the game with many keys and of the copy, and changes nothing else. -/
theorem Tied.refused {c} (no : ∀ c, ¬ w.log.Started i n c) :
    Tied bad g ⟨w.log.add (.step i n (.inl c) none []), w.state, w.shared⟩ ⟨u.log.add (.step i n (.inl c) none []), u.state, u.shared⟩ r := by
  have T := H.tidy
  have up {j k c'} (a : w.log.Started j k c') : (w.log.add (.step i n (.inl c) none [])).Started j k c' := started_add.2 (.inl a)
  have old {j k y} (a : (w.log.add (.step i n (.inl c) none [])).Noted j k y) : w.log.Noted j k y :=
    (noted_add.1 a).resolve_right fun a => nomatch a.2.2
  exact { H with
    tidy := { T with
      corrupt := corrupt_add.trans T.corrupt
      once := fun j k a b x y => by
        rcases started_add.1 x with x' | ⟨rfl, rfl, x'⟩ <;> rcases started_add.1 y with y' | ⟨h₁, h₂, y'⟩
        · exact T.once _ _ _ _ x' y'
        · subst h₁ h₂; exact (no _ x').elim
        · exact (no _ y').elim
        · exact Sum.inl.inj (x'.symm.trans y')
      runs := fun j k ρ e => let ⟨a, st, b⟩ := T.runs j k ρ e; ⟨a, up st, b⟩
      noted := fun j k y e => let ⟨a, st, b⟩ := T.noted j k y (old e); ⟨a, up st, b⟩ }
    ulog := by simp only [H.ulog]
    unear := ⟨H.unear.1, H.unear.2, H.unear.3, H.unear.4, H.unear.5⟩
    uruns := fun j k a => H.uruns j k fun c o st => a c o (up st)
    rnear := ⟨H.rnear.1, H.rnear.2, H.rnear.3, H.rnear.4, H.rnear.5⟩
    rruns := fun j k a => H.rruns j k fun c st => a c (up st)
    rstarted := fun j k c a => up (H.rstarted j k c a)
    rnoted := fun j k y a => noted_add.2 (.inl (H.rnoted j k y a))
    rours := fun j k y a => let ⟨c, o, b⟩ := H.rours j k y a; ⟨c, o, up b.1, b.2⟩
    back := fun j k c o st sc f => by
      rcases started_add.1 st with b | ⟨rfl, rfl, -⟩
      · exact ⟨(H.back j k c o b sc f).1, fun y a => (H.back j k c o b sc f).2 y (old a)⟩
      · exact ⟨fun a => (a (T.idle no)).elim, fun y a => let ⟨c', b', _⟩ := T.noted _ _ _ (old a); (no c' b').elim⟩ }
/-- A new party starts its run in all three games. -/
theorem Tied.joins {h c sid old S} (R : Runs w.log i n (.inl (.reshare h c (.reshare sid old S true))) (some sid)) :
    let x : Command τ ⊕ In := .inl (.reshare h c (.reshare sid old S true))
    let run := Run.joining sid (.reshare old h S c) ⟨h.key, c⟩ false
    Tied bad g (next w i n x (((none, []), (w.state i).set n run), w.shared)) (next u i n x (((none, []), (u.state i).set n run), u.shared))
      ⟨r.log.add (.step i n x none []), update r.state i ((r.state i).set n run), r.shared⟩ := by
  intro x run
  have no := R.fresh rfl
  have ed {m : Machine} {s} : Edit s n m (m.set n run) := ⟨fun _ _ => rfl, fun _ e => update_of_ne e ..⟩
  have d : Did G Q bad i n x (some sid) (w.state i) w.shared (((none, []), (w.state i).set n run), w.shared) := by
    refine ⟨ed, ⟨(H.tidy.facts i).1, fun k o t v hd L a => ?_⟩, fun ρ a => ?_, nofun, .refl, .inl ⟨rfl, fun _ _ => .rfl⟩,
      fun _ e _ _ => by cases e; exact ⟨rfl, .inr ⟨⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩, rfl, .refl⟩, nofun⟩
    · by_cases e : k = n
      · subst e; simp only [Machine.set, update_self, run] at a; cases a
      · exact (H.tidy.facts i).2 k _ _ _ _ _ ((ed (s := none).2 k e).symm.trans a)
    · simp only [Machine.set, update_self] at a; cases a; rfl
  have near {σ P st} {z : World σ} (N : Near P w st z) :
      Near P (next w i n x (((none, []), (w.state i).set n run), w.shared)) (update st i ((st i).set n run)) z := by
    refine ⟨fun j o p => ?_, N.2, N.3, N.4, N.5⟩
    by_cases e : j = i
    · subst e; rw [next_self, update_self]; exact N.part j o p
    · rw [next_ne e, update_of_ne e]; exact N.part j o p
  have runs {st : ℕ → Machine} {j k} (a : ¬ (j = i ∧ k = n) → (st j).runs k = (w.state j).runs k) :
      (update st i ((st i).set n run) j).runs k = (update w.state i ((w.state i).set n run) j).runs k := by
    by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e; simp only [Machine.set, update_self]
    · exact (runs_other (s := none) ed e).trans ((a e).trans (runs_other (s := none) ed e).symm)
  exact { H with
    tidy := H.tidy.next R d
    ulog := by simp only [next, H.ulog]
    unear := near H.unear
    uruns := fun j k a => runs fun _ => H.uruns j k fun c o st => a c o (started_add.2 (.inl st))
    rnear := near H.rnear
    rruns := fun j k a => runs fun _ => H.rruns j k fun c st => a c (started_add.2 (.inl st))
    rcorrupt := corrupt_add.trans H.rcorrupt
    rstarted := fun j k c a => started_add.2 ((started_add.1 a).imp_left (H.rstarted j k c))
    rnoted := fun j k y a => noted_add.2 ((noted_add.1 a).imp_left (H.rnoted j k y))
    rours := fun j k y a => let ⟨c, o, b⟩ := H.rours j k y ((noted_add.1 a).resolve_right fun a => nomatch a.2.2)
      ⟨c, o, started_add.2 (.inl b.1), b.2⟩
    back := fun j k c o st sc f => by
      have old {y} (a : (next w i n x (((none, []), (w.state i).set n run), w.shared)).log.Noted j k y) : w.log.Noted j k y :=
        (noted_add.1 a).resolve_right fun a => nomatch a.2.2
      rcases started_add.1 st with b | b
      · have e : ¬ (j = i ∧ k = n) := fun ⟨a, a'⟩ => no c (a ▸ a' ▸ b)
        have := H.back j k c o b sc f
        exact ⟨fun a => started_add.2 (.inl (this.1 ((runs_other (s := none) ed e).symm.trans_ne a))),
          fun y a => (this.2 y (old a)).imp (fun a => started_add.2 (.inl a)) fun a => noted_add.2 (.inl a)⟩
      · exact ⟨fun _ => started_add.2 (.inr b), fun y a => let ⟨c', b', _⟩ := H.tidy.noted _ _ _ (old a); (no c' (b.1 ▸ b.2.1 ▸ b')).elim⟩ }
end Block.Many
