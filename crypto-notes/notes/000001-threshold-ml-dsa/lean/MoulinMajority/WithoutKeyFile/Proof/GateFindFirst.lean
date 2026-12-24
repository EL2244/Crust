import MoulinMajority.Proof.LinkFindFirst
import MoulinMajority.Proof.LinkFindReply
import MoulinMajority.Proof.LinkKeepFront
import MoulinMajority.WithoutKeyFile.Proof.GateFindEnd
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding MoulinMajority.ByteBlame.Road.Empty
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} {k : Kit G} {g : Fix'} {m : ByteBlame.CoordRuns G} {z z' : Road.St G} {t : Task G} {c : Party G → ℕ} {L : Party G → Link G}

theorem each_ord {n : ℕ} {f : Fin n → ByteBlame.Coordinator G α} (I : ℕ → ByteBlame.CoordRuns G → Road.St G → Prop) (Post : Fin n → α → ByteBlame.CoordRuns G → Road.St G → Prop)
    (turn : ∀ j : Fin n, ∀ m z, I j m z → Gives k g (f j) m z fun y m' z' => I (j + 1) m' z' ∧ Post j y m' z' ∧
      ∀ j' < j, ∀ y', Post j' y' m z → Post j' y' m' z') (hI : I 0 m z) :
    Gives k g (each n f) m z fun y m' z' => I n m' z' ∧ ∀ j, Post j (y j) m' z' := by
  induction n generalizing m z I with
  | zero => exact ⟨hI, fun j => j.elim0⟩
  | succ n ih =>
    refine Gives.bind ((turn 0 m z hI).mono fun y m₁ z₁ h₁ => Gives.bind ?_)
    refine (ih (fun a m z => I (a + 1) m z ∧ Post 0 y m z) (fun j => Post j.succ) (fun j m z hI => ?_) ⟨h₁.1, h₁.2.1⟩).mono
      fun v m₂ z₂ h₂ => ⟨h₂.1.1, fun j => Fin.cases h₂.1.2 h₂.2 j⟩
    exact (turn j.succ m z hI.1).mono fun y' m' z' h => ⟨⟨h.1, h.2.2 0 j.succ_pos y hI.2⟩, h.2.1,
      fun j' e => h.2.2 j'.succ (Fin.succ_lt_succ_iff.2 e)⟩
theorem startsFirst (F : Road.Facts) (shut : ShutStep) (vault : Vaulted) : StartsFirst := fun G k g ok law l data m z hz => by
  refine Gives.bind ((each_ord (f := fun j => if j ∈ l.task.parties \ G.corrupt then Road.visit (.start j data) else pure (none, 0))
    (fun a _ z₁ => Good k g z₁ ∧ ((∀ i ∈ l.task.parties \ G.corrupt, a ≤ i.val) → z₁ = z))
    (fun j y m₁ z₁ => Least l.task j → y.1 ≠ none → y.2 ∈ m₁.1 ∧ ∃ l' ∈ z₁.1.links[y.2]?, l'.first = (wd z.2).runs.length)
    (fun j m₁ z₁ ⟨g₁, e⟩ => ?_) ⟨hz, fun _ => rfl⟩).mono fun y m₁ z₁ ⟨⟨g₁, _⟩, hp⟩ => Gives.bind (Gives.hear fun a z₂ hf => ?_))
  · split_ifs with hj
    swap; · exact Gives.pure ⟨⟨g₁, fun u => e fun i hi => (Nat.le_succ _).trans (u i hi)⟩, fun u => (hj u.1).elim, fun _ _ _ => id⟩
    refine Gives.visit fun w z₂ u => ?_
    rcases u with u | ⟨rfl, rfl⟩
    swap; · exact ⟨⟨g₁, fun v => absurd (v j hj) (by simp)⟩, fun _ n => (n rfl).elim, fun _ _ _ p le n => ⟨List.mem_append_left _ (p le n).1, (p le n).2⟩⟩
    obtain ⟨g₂, -, sp⟩ := says_frame F ok law g₁ u
    refine ⟨⟨g₂, fun v => absurd (v j hj) (by simp)⟩, fun le n => ?_, fun j' _ y' p le n =>
      ⟨List.mem_append_left _ (p le n).1, (p le n).2.imp fun _ v => ⟨(sp _ id _ v.1).1, v.2⟩⟩⟩
    obtain rfl := e fun i hi => le.2 i hi
    obtain ⟨-, v | ⟨_, -, len, -⟩⟩ := F.starts G k g ok law j data _ w z₂ g₁ u
    · exact (n v.1).elim
    have lt' : z₁.1.links.length < z₂.1.links.length := by omega
    exact ⟨List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, lt'⟩), _, List.getElem?_eq_getElem lt',
      start_first ⟨shut, vault, ok, law⟩ g₁ u _ (List.getElem?_eq_getElem lt')⟩
  · intro n j le l' e
    obtain ⟨d, hd, -⟩ := Road.taken_none n (mem_sdiff.1 le.1).1
    have : (y j).1 ≠ none := fun u => by
      simp only [if_neg (mem_sdiff.1 le.1).2, u, ite_self] at hd; cases hd
    obtain ⟨a1, l₁, a2, a3⟩ := hp j le this
    cases ((Road.free_frame F ok law g₁ hf).2.2 _ a1 _ a2).1.symm.trans e; exact a3

theorem order (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) {l : Link G} {v : ByteBlame.View G} (e : l.task = t)
    (u : ∀ j ∈ t.parties \ G.corrupt, c j ∈ m.1 ∧ z.1.links[c j]? = some (L j) ∧ (L j).party = j ∧ (L j).runBelow = .inl (L j).first) :
    Gives k g (ByteBlame.gather l v false fun j => .reply (c j) v.common (v.own j)) m z fun _ _ z' => ∀ j, Least t j → ∀ l' ∈ z'.1.links[c j]?,
      l'.runBelow = .inl (L j).first → ∃ mid, (∀ f ∈ mid, f.1 = (L j).first) ∧ Past' (L j).first (mid ++ z.2.2.firsts) z'.2.2.firsts := by
  subst e
  have ne {i j} (hi : i ∈ l.task.parties \ G.corrupt) (hj : j ∈ l.task.parties \ G.corrupt) (n : i ≠ j) : c i ≠ c j := fun e =>
    n ((u i hi).2.2.1.symm.trans ((congrArg (·.party) (Option.some.inj ((u i hi).2.1.symm.trans (e ▸ (u j hj).2.1)))).trans (u j hj).2.2.1))
  refine Gives.bind ((each_ord (f := fun j => if j ∈ l.task.parties \ G.corrupt then Road.visit (.reply (c j) v.common (v.own j)) else pure (none, 0))
    (fun a m₁ z₁ => Good k g z₁ ∧ m.1 ⊆ m₁.1 ∧ z.1.links.length ≤ z₁.1.links.length ∧
      (∀ j ∈ l.task.parties \ G.corrupt, a ≤ j.val → z₁.1.links[c j]? = some (L j)) ∧ ((∀ i ∈ l.task.parties \ G.corrupt, a ≤ i.val) → z₁ = z) ∧ ∀ j, Least l.task j → j.val < a →
        ∃ mid, (∀ f ∈ mid, f.1 = (L j).first) ∧ Past' (L j).first (mid ++ z.2.2.firsts) z₁.2.2.firsts) (fun _ _ _ _ => True)
    (fun j m₁ z₁ ⟨g₁, le, len, at', same, pre⟩ => ?_) ⟨hz, fun _ h => h, le_rfl, fun j hj _ => (u j hj).2.1, fun _ => rfl, nofun⟩).mono
    fun y m₁ z₁ ⟨⟨g₁, le, len, _, _, pre⟩, _⟩ => Gives.bind (Gives.hear fun a z₂ hf => ?_))
  · split_ifs with hj
    swap
    · refine Gives.pure ⟨⟨g₁, le, len, fun i hi w => at' i hi (by omega), fun w => same fun i hi => (Nat.le_succ _).trans (w i hi),
        fun i w lt' => pre i w ?_⟩, trivial, fun _ _ _ _ => trivial⟩
      exact (Nat.lt_succ_iff.1 lt').lt_of_ne fun e => hj (Fin.ext e ▸ w.1)
    refine Gives.visit fun w z₂ mk => ?_
    rcases mk with mk | ⟨rfl, rfl⟩
    swap
    · refine ⟨⟨g₁, List.Subset.trans le (List.subset_append_left ..), len, fun i hi w => at' i hi (by omega), fun w => absurd (w j hj) (by simp),
        fun i w lt' => ?_⟩, trivial, fun _ _ _ _ => trivial⟩
      rcases (Nat.lt_succ_iff.1 lt').eq_or_lt with e | e
      · obtain rfl := Fin.ext e
        obtain rfl := same fun i hi => w.2 i hi
        exact ⟨[], nofun, [], rfl, nofun⟩
      · exact pre i w e
    obtain ⟨g₂, gr, sp⟩ := says_frame F ok law g₁ mk
    obtain ⟨new, e1, e2⟩ := firsts_move ok mk
    have idx (f) (hf : f ∈ new) : f.1 = (L j).first := by
      obtain ⟨c', l', b1, b2, b3⟩ := e2 f hf
      rw [← List.mem_singleton.1 b1, at' j hj le_rfl] at b2; cases b2
      exact Sum.inl.inj (b3.symm.trans (u j hj).2.2.2)
    refine ⟨⟨g₂, List.Subset.trans le (List.subset_append_left ..), len.trans gr.links, fun i hi w => (sp _ (fun v => ne hj hi
      (fun e => by subst e; omega) (List.mem_singleton.1 v)) _ (at' i hi (by omega))).1, fun w => absurd (w j hj) (by simp), fun i w lt' => ?_⟩,
      trivial, fun _ _ _ _ => trivial⟩
    rcases (Nat.lt_succ_iff.1 lt').eq_or_lt with e | e
    · obtain rfl := Fin.ext e
      obtain rfl := same fun i hi => w.2 i hi
      exact ⟨new, idx, [], e1, nofun⟩
    · refine (pre i w e).imp fun _ v => ⟨v.1, v.2.trans ⟨new, e1, fun f hf b => ne hj w.1 (fun e' => by subst e'; omega) ?_⟩⟩
      exact hz.1.1.places _ _ _ _ (u j hj).2.1 (u i w.1).2.1 (by rw [(u j hj).2.2.2, (u i w.1).2.2.2, ← idx f hf, b])
  · intro j w l' e a
    have lt' : c j < z₁.1.links.length := (List.getElem?_eq_some_iff.1 (u j w.1).2.1).1.trans_le len
    have := ((Road.free_frame F ok law g₁ hf).2.2 _ (le (u j w.1).1) _ (List.getElem?_eq_getElem lt')).1
    exact (pre j w j.2).imp fun _ v => ⟨v.1, v.2.trans (past_free F ok law g₁ hf (le (u j w.1).1) (List.getElem?_eq_getElem lt')
      (Option.some.inj (this.symm.trans e) ▸ a))⟩
theorem repliesFirst (F : Road.Facts) : RepliesFirst := fun G k g ok law t key y word c L i s f m z hz b H R fly => by
  have wr (j) (hj : j ∈ t.parties \ G.corrupt) := R.written.wrote j (H.task ▸ hj)
  have A := order (l := y.next g) (v := y.2.2.1) F ok law hz H.task fun j hj =>
    ⟨(R.waits j hj).1, (R.waits j hj).2.1, (wr j hj).1, (R.waits j hj).2.2.2.1⟩
  obtain rfl := H.task
  have op {j} (hj : j ∈ y.1.task.parties \ G.corrupt) : (L j).isOpen := R.open rfl (lock_far (H.n.trans_lt (by simp))) hj
  obtain ⟨given, view⟩ := H.view
  have B := gather_rule (l := y.next g) (v := y.2.2.1) (opens := false) (x := fun j => .reply (c j) y.2.2.1.common (y.2.2.1.own j)) F ok law hz false
    (fun j => [c j]) (fun _ => True) (fun j z => z.1.links[c j]? = some (L j) ∧ Road.Waits g y.1.task [] j (L j) z)
    (fun j w _ z => Road.Blames y.1.task j w ∨ ∃ l', Road.Kin (L j) l' ∧ Sent' g y.1.task [y] j (y.next g) (c j) w l' z ∧ ∃ a ∈ (wd z.2).runs[l'.first]?,
      ∃ r, a.transcript.past = [r] ∧ ∀ i ∈ y.1.task.parties ∩ G.corrupt, r.nonces i = .inr (integer (nonceAt [y] i)))
    (apart_links (fun j hj => ⟨(R.waits j hj).1, (R.waits j hj).2.1, (wr j hj).1⟩) fun _ _ u => (List.mem_singleton.1 u).symm)
    (fun j _ _ _ _ gr sp u => have := sp _ (List.mem_singleton_self _); ⟨(this _ u.1).1, u.2.keep u.1 gr this⟩)
    (fun _ _ _ _ _ _ _ gr sp u => u.imp_right fun ⟨l', a, u, a', ma, v⟩ => ⟨l', a, u.keep gr (sp _ (by simp)), a', by
      obtain ⟨_, -, b2, -, -, -, -, b3, -⟩ := u
      have := (sp _ (by simp) _ b2).2; rw [b3] at this; exact this.trans ma, v⟩)
    (fun j hj z₁ w z₂ g₁ _ gr gr' _ u mk => ⟨trivial, ?_, nofun⟩)
    (fun j hj _ u => .inr ((mutes u.1 (wr j hj).1 ((wr j hj).2.1.t ▸ b)).1 _ _)) trivial fun j hj => ⟨(R.waits j hj).2.1, (R.waits j hj).2.2.2⟩
  swap
  · refine (seat_step F ok law g₁ gr' b H (R.written.grown gr) hj u.1 (op hj) u.2 fly mk).imp_right fun ⟨l', kin, sent⟩ =>
      ⟨l', kin, sent, ?_⟩
    obtain ⟨_, -, -, -, -, -, -, -, -, a', ma', -, -, -, len, -⟩ := sent
    obtain ⟨u1, -, a, ma, -, -, -, len₀, -⟩ := u.2
    have mk' := mk; rw [view] at mk'
    obtain ⟨ps, bad, l₂, said, -, -, -, -, -, -, -, mv, -⟩ := takes F ok law g₁ b H.seat (fun _ => H.tries) H.fitted H.fits (R.written.grown gr)
      (fun name x e => by have := batch_fields b H.tries (.batched name x) (by simp [e]); have := H.n; simp_all) hj u.1 (op hj) mk'
    rw [u1] at mv; obtain ⟨named, d, v, mv, -⟩ := mv
    obtain ⟨a₂, e, -, w⟩ := Core.of_leaves _ (Place.reply_runs ma ..) _ mv
    have : a' = a₂ := by
      have := ma'; rw [kin.first, Option.mem_def, show (wd z₂.2).runs = _ from e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ma).1] at this
      exact (Option.some.inj this).symm
    subst this
    split_ifs at w
    swap; · rw [w] at len; exact absurd (len.symm.trans len₀) (by simp)
    refine ⟨a', ma', _, by rw [w.2, List.length_eq_zero_iff.1 len₀], fun i hi => ?_⟩
    rw [heardAs, common_nonces, if_neg fun u => u.2 (mem_inter.1 hi).2, ← view, (bytes_first b H (mem_inter.1 hi).1 ps).1]
  refine (A.and B).mono fun w m' z' ⟨ord, _, g', _, _, said, hd, post⟩ none' => ?_
  have Fm := g'.1.1
  have got (j) (hj : j ∈ y.1.task.parties \ G.corrupt) : ∃ x ∈ z'.2.2.firsts, x.1 = (L j).first ∧ x.2.2.party = j ∧ x.2.2.task = y.1.task ∧
      x.2.2.sid = (y.next g).sid ∧ x.2.2.apart = [] ∧ (∃ l' ∈ z'.1.links[c j]?, l'.runBelow = .inl (L j).first) ∧
      (∃ a ∈ z'.2.1.1.1.runs[x.1]?, a.wait.isSome ∧ a.transcript.past.length = 1) ∧ x.2.2.sid.length = 64 ∧
      ∀ i ∈ y.1.task.parties ∩ G.corrupt, x.2.1.2.1 i = some (.inr (integer (nonceAt [y] i))) := by
    obtain ⟨l', kin, ⟨_, -, b2, b3, b4, b5, -, b6, -, a, ma, -, -, -, len, ⟨_, _, wt, -⟩, -⟩, a', ma', r, pr, nn⟩ :=
      ((post j hj).1.resolve_left fun u => (taken_honest hd none' hj).2.1 u.1).resolve_left (taken_honest hd none' hj).2.2
    have Rd := (g'.1.2 l' (List.mem_of_getElem? b2)).2; rw [b6] at Rd
    obtain ⟨_, -, -, -, -, sn, -⟩ := Rd.2.2 (b3.resolve_right fun u => lock_far (b5.n.trans_lt (by simp [next, Road.took, H.n])) u.2)
    obtain ⟨x, mx, c1, c2, c3, -, -, -, tn⟩ := (sn (by rw [b5.n]; exact Nat.le_add_left ..)).1
    obtain ⟨-, -, ⟨r', e', rd⟩, a₃, m₃, ri⟩ := Fm.firsts.1 x mx
    have xt : x.2.2.task = y.1.task := (tn.left b6).symm.trans b5.t
    obtain ⟨nb, _, ch⟩ := rd.chain
    refine ⟨x, mx, c1.trans kin.first, (congrArg (·.party) c2).trans b4, xt, c3.trans b5.rid, List.eq_nil_of_subset_nil ?_,
      ⟨l', b2, kin.first ▸ b6⟩, ⟨a, c1 ▸ ma, by simp [wt], len⟩, Pure.hashed_length Fm (Pure.chain_base ch).2, fun i hi => ?_⟩
    · refine List.Subset.trans rd.keys.1 ?_
      rw [targets, xt, (batch_octets b).1]; simp [Field.targets, List.filter_cons]; split_ifs <;> simp
    · cases (c1 ▸ m₃ : (wd z'.2).runs[l'.first]? = some a₃).symm.trans ma'
      rw [Transcript.sid, pr] at ri
      have tt : a'.transcript.task = y.1.task := (congrArg (·.1) (Option.some.inj ri)).trans ((congrArg (·.1) e').trans xt)
      rw [← Option.some.inj ri]; simp only [tt, if_pos (mem_union_left _ (mem_inter.1 hi).1)]; exact congrArg some (nn i hi)
  have : Nonempty (ℕ × SessionId G × Link G) := ⟨(0, ridOf y.1.task {}, y.1)⟩
  choose! X hX using got
  obtain ⟨j₀, h₀⟩ := honest_nonempty ok.1 b.1
  have same (j) (hj : j ∈ y.1.task.parties \ G.corrupt) : (X j).2.1 = (X j₀).2.1 :=
    Pure.first_rid Fm g'.2.1 (hX j hj).1 (hX j₀ h₀).1 ((hX j hj).2.2.2.2.1.trans (hX j₀ h₀).2.2.2.2.1.symm)
  have task {x} (mx : x ∈ z'.2.2.firsts) : x.2.1.1 = x.2.2.task := by obtain ⟨-, -, ⟨_, e, -⟩, -⟩ := Fm.firsts.1 x mx; rw [e]; rfl
  have only {x} (mx : x ∈ z'.2.2.firsts) (e : x.2.1 = (X j₀).2.1) : x.2.2.party ∈ y.1.task.parties \ G.corrupt ∧ x = X x.2.2.party := by
    obtain ⟨-, -, ⟨_, -, rd⟩, -⟩ := Fm.firsts.1 x mx
    have := (Pure.made_stat Fm rd.origin).seat
    rw [← task mx, e, task (hX j₀ h₀).1, (hX j₀ h₀).2.2.2.1, b.old.new, union_empty] at this
    exact ⟨this, Pure.first_eq Fm mx (hX _ this).1 (e.trans (same _ this).symm) (hX _ this).2.2.1.symm⟩
  refine ⟨(X j₀).2.1, fun j le => ⟨⟨b, (task (hX j₀ h₀).1).trans (hX j₀ h₀).2.2.2.1, ?_, fun x mx e => ?_,
    fun j hj => ⟨_, (hX j hj).1, same j hj, (hX j hj).2.2.1⟩⟩, ?_⟩, fun j hj => ?_, fun i hi => ⟨(hX j₀ h₀).2.2.2.2.2.2.2.2.2 i hi,
      (bytes_first b H (mem_inter.1 hi).1 []).2⟩, (hX j₀ h₀).2.2.2.2.1 ▸ (hX j₀ h₀).2.2.2.2.2.2.2.2.1, _, (hX j₀ h₀).1, rfl,
      (hX j₀ h₀).2.2.2.1, (hX j₀ h₀).2.2.2.2.1⟩
  · obtain ⟨l', a1, a2⟩ := (hX j le.1).2.2.2.2.2.2.1
    obtain ⟨mid, b1, pre, b2, b3⟩ := ord j le l' a1 a2
    have old (x) (mx : x ∈ z.2.2.firsts) : x.2.1 ≠ (X j₀).2.1 := fun e => by
      obtain ⟨c1, c2⟩ := only (b2 ▸ List.mem_append_right _ (List.mem_append_right _ mx)) e
      have c3 : x.1 = (L x.2.2.party).first := (congrArg (·.1) c2).trans (hX _ c1).2.1
      have := (hz.1.1.firsts.1 x mx).2.1 _ (List.mem_of_getElem? (R.waits _ c1).2.1) c3.symm
        ((wr _ c1).2.1.n.trans H.n)
      rw [op c1] at this; cases this
    have mem : X j ∈ mid := by
      have := (hX j le.1).1; rw [b2, List.mem_append, List.mem_append] at this
      exact (this.resolve_left fun u => b3 _ u (hX j le.1).2.1).resolve_right fun u => old _ u (same j le.1)
    have ne : mid.filter (·.2.1 = (X j₀).2.1) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨mem, decide_eq_true (same j le.1)⟩)
    rw [b2, List.filter_append, List.filter_append, (List.filter_eq_nil_iff (l := z.2.2.firsts)).2 fun x mx => by simpa using old x mx, List.append_nil,
      List.getLast?_append_of_ne_nil _ ne, List.getLast?_eq_some_getLast ne]
    exact congrArg some (b1 _ (List.mem_of_mem_filter (List.getLast_mem ne)))
  · obtain ⟨c1, c2⟩ := only mx e
    rw [c2]; exact ⟨(hX _ c1).2.2.2.2.2.1, (hX _ c1).2.2.2.2.2.2.2.1⟩
  · rcases e : z'.2.2.firsts.lookup (L j).first with _ | x
    · simpa [(hX j le.1).2.1] using List.lookup_eq_none_iff.1 e _ (hX j le.1).1
    · obtain ⟨l₁, l₂, u, -⟩ := List.lookup_eq_some_iff.1 e
      have := Fm.firsts.2 ((L j).first, x) (u ▸ by simp) _ (hX j le.1).1 (hX j le.1).2.1.symm
      exact congrArg some ((congrArg (·.2.1) this).trans (same j le.1))
  · rcases e : z'.2.2.firsts.find? (fun x => x.2.1 = (X j₀).2.1 ∧ x.2.2.party = j) with _ | x
    · simpa [same j hj, (hX j hj).2.2.1] using List.find?_eq_none.1 e _ (hX j hj).1
    · have p := List.find?_some e; simp only [decide_eq_true_eq] at p
      rw [runOf', e, Option.elim, (only (List.mem_of_find?_eq_some e) p.1).2, p.2]; exact (hX j hj).2.1
end MoulinMajority.WithoutKeyFile.Gate.Empty
