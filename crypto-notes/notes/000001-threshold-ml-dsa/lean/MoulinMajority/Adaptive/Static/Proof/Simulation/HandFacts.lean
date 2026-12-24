-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandFacts`.
import MoulinMajority.Adaptive.Static.Proof.Packed.UpAfter
import MoulinMajority.Adaptive.Static.Proof.Simulation.Shape
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {cs : List (Crowd G)} {C C' : Crowd G}
  {i i' j : Party G} {d d' : Transcript G}

theorem store_of {key share} (h : Ask.store key share ∈ (C.flow g i d).asks g) :
    ((∃ ρ, C.t = .keygen ρ) ∧ C.at d = 4 ∧ C.T27 g ∧ key = C.made g ∧ share = keyStored (C.rep d 1).sum) ∨
      ∃ S k ρ, C.t = .reshare S k ρ ∧ C.at d = 3 ∧ key = C.moved k ρ ∧ share = handShare (C.rep d 1).sum := by
  have D := C.does g i d
  generalize (C.flow g i d).head g = p, (C.flow g i d).asks g = l at D h
  cases D with
  | key4 ht hn h27 _ => obtain ⟨rfl, rfl⟩ : key = _ ∧ share = _ := by simpa using h
                        exact .inl ⟨⟨_, ht⟩, hn, h27, rfl, rfl⟩
  | hand3 ht hn => obtain ⟨rfl, rfl⟩ : key = _ ∧ share = _ := by simpa using h
                   exact .inr ⟨_, _, _, ht, hn, rfl, rfl⟩
  | fail hl => exact absurd (hl _ h) (by simp)
  | _ => simp at h
theorem echo_of {f k} (h : (C.flow g i d).head g = .send f k) : f.echo = C.echo (C.at d) := by
  have D := C.does g i d
  generalize (C.flow g i d).asks g = l at D
  rw [h] at D
  generalize e : PartySteps.send f k = p at D
  cases D <;> cases e <;> simp [Crowd.echo, upList, spreadSent, restSent, keySent, handSent, Crowd.zSent, *]
theorem echo_one (h : ¬ C.t matches .batch ..) : C.echo 1 = C.t.parties := by
  unfold Crowd.echo; split <;> simp_all
theorem echo_zero (h : ¬ C.t matches .batch ..) : C.echo 0 = ∅ := by
  unfold Crowd.echo; split <;> simp_all

theorem crowd_index (T : s.Tidy g cs) (h : C ∈ cs) : cs[C.no]? = some C := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h
  rw [(T.crowds.2 n C hn).1]; exact hn
theorem crowd_facts (T : s.Tidy g cs) (h : C ∈ cs) : C.t.Ok ∧ 1 ≤ C.base.past.length :=
  let x := T.crowds.2 _ C (crowd_index T h); ⟨x.2.1, x.2.2.1⟩
theorem crowd_unique (T : s.Tidy g cs) (h : C ∈ cs) (h' : C' ∈ cs) (u : C.Under d) (u' : C'.Under d) : C = C' :=
  List.inj_on_of_nodup_map T.crowds.1 h h' ((u.rid (crowd_facts T h).2).symm.trans (u'.rid (crowd_facts T h').2))
theorem tag_under (T : s.Tidy g cs) (h : C ∈ cs) {τ : Tag G} (ht : τ ∈ s.tags) (u : C.Under τ.2.1) :
    s.Reached C τ.1 τ.2.1 ∧ τ.1 ∈ C.echo (C.at τ.2.1) ∧ ∃ a ∈ s.runs, a.own.1 = C.no ∧ a.party = τ.1 ∧ τ.2.1.Pre a.transcript := by
  obtain ⟨a, ha, C', hC, seat, had, reach, ⟨f, k, hf, he, -⟩, -⟩ := T.tags τ ht
  obtain rfl := crowd_unique T h (List.mem_of_getElem? hC) u reach.under
  exact ⟨reach, echo_of hf ▸ he, a, ha, ((T.crowds.2 _ _ hC).1).symm, seat, had.pre⟩
theorem one_run (T : s.Tidy g cs) (h : C ∈ cs) (hb : ¬ C.t matches .batch ..) {a b : OnlineRun G} (ha : a ∈ s.runs) (hb' : b ∈ s.runs)
    (na : a.own.1 = C.no) (nb : b.own.1 = C.no) (e : a.party = b.party) : a = b := by
  by_contra ne
  have sym : Std.Symm fun a b : OnlineRun G => a.party = b.party → a.own.1 = b.own.1 → a.own.1 = C.no → False :=
    ⟨fun a b x y z v => x y.symm z.symm (z ▸ v)⟩
  have pw : s.runs.Pairwise fun a b : OnlineRun G => a.party = b.party → a.own.1 = b.own.1 → a.own.1 = C.no → False :=
    T.apart.imp fun {a b} x y z v => by rcases (x y z C (v ▸ crowd_index T h)).1 with x | x <;> exact hb x.1
  exact pw.forall ha hb' ne e (na.trans nb.symm) na
theorem tagged_eq (T : s.Tidy g cs) (h : C ∈ cs) (hb : ¬ C.t matches .batch ..) (t : s.Tagged j d) (t' : s.Tagged j d')
    (u : C.Under d) (u' : C.Under d') (e : C.at d = C.at d') : d = d' := by
  obtain ⟨τ, hτ, rfl, rfl⟩ := t
  obtain ⟨τ', hτ', e', rfl⟩ := t'
  obtain ⟨-, -, a, ha, na, sa, pa⟩ := tag_under T h hτ u
  obtain ⟨-, -, b, hb', nb, sb, pb⟩ := tag_under T h hτ' u'
  obtain rfl := one_run T h hb ha hb' na nb (sa.trans (e'.symm.trans sb.symm))
  exact pa.eq pb (by rw [u.length, u'.length, e])
theorem sum_tagged (T : s.Tidy g cs) (h : C ∈ cs) (hb : ¬ C.t matches .batch ..) (r : s.Reached C i d) (h2 : 2 ≤ C.at d)
    (t : s.Tagged j d') (u : C.Under d') (h1 : C.at d' = 1) : C.rep d' 1 = C.rep d 1 := by
  have hj : j ∈ C.echo 1 \ G.corrupt := by
    obtain ⟨τ, hτ, rfl, rfl⟩ := t
    obtain ⟨x, y, -⟩ := tag_under T h hτ u
    exact mem_sdiff.2 ⟨h1 ▸ y, (mem_sdiff.1 x.seat).2⟩
  have e := tagged_eq T h hb t (r.vouched 1 h2 j hj) u (r.under.upto 1) (h1.trans (Crowd.at_upto (by omega)).symm)
  rw [e]
  exact Crowd.rep_pre (d.pre_upto _) (Crowd.at_upto (by omega)).ge le_rfl
theorem opened_of (hG : G.Ok) (T : s.Tidy g cs) (h : C ∈ cs) (hb : ¬ C.t matches .batch ..) (r : s.Reached C i d) (h2 : 2 ≤ C.at d) :
    ∃ τ ∈ s.tags, C.Under τ.2.1 ∧ C.at τ.2.1 = 1 := by
  obtain ⟨j, hj⟩ := honest_nonempty hG (crowd_facts T h).1
  obtain ⟨τ, hτ, -, e⟩ := r.vouched 1 h2 j (echo_one hb ▸ hj)
  exact ⟨τ, hτ, e ▸ r.under.upto 1, e ▸ Crowd.at_upto (by omega)⟩
theorem sum_eq (hG : G.Ok) (T : s.Tidy g cs) (h : C ∈ cs) (hb : ¬ C.t matches .batch ..) (r : s.Reached C i d) (h2 : 2 ≤ C.at d)
    (r' : s.Reached C i' d') (h2' : 2 ≤ C.at d') : C.rep d 1 = C.rep d' 1 := by
  obtain ⟨τ, hτ, u, h1⟩ := opened_of hG T h hb r h2
  rw [← sum_tagged T h hb r h2 ⟨τ, hτ, rfl, rfl⟩ u h1, sum_tagged T h hb r' h2' ⟨τ, hτ, rfl, rfl⟩ u h1]

def crowdOf (w : World G) (no : ℕ) (D : Due G) : Crowd G :=
  ⟨no, w.of no, D.base.afterCommit, D.told, fun j => fill D.base.afterCommit.task j (D.key j) (D.raw j + w.committed[no]?.elim 0 (·.2 j))⟩
theorem crowds_get (n : ℕ) : (w.crowds ds)[n]? = ds[n]?.map (crowdOf w n) := List.getElem?_mapIdx ..
theorem mem_crowds : C ∈ w.crowds ds ↔ ∃ n D, ds[n]? = some D ∧ C = crowdOf w n D := by
  simp only [List.mem_iff_getElem?, crowds_get, Option.map_eq_some_iff, eq_comm (a := C)]
theorem owes_get (o : w.Owes ds) {n : ℕ} {D : Due G} (h : ds[n]? = some D) :
    ∃ y, w.committed[n]? = some y ∧ D.base.sid = some y.1 ∧ y.1.1 = D.base.task := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hl := o.length_eq
  have x := (List.forall₂_iff_get.1 o).2 n hn (hl ▸ hn)
  refine ⟨_, List.getElem?_eq_getElem (hl ▸ hn), x.1, ?_⟩
  obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 x.1
  exact (congrArg (·.1) e).symm
theorem owes_pays (o : w.Owes ds) {n : ℕ} {D : Due G} (h : ds[n]? = some D) : w.Pays D := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ((List.forall₂_iff_get.1 o).2 n hn (o.length_eq ▸ hn)).2
theorem make_unique (o : w.Owes ds) (h : C ∈ w.crowds ds) (h' : C' ∈ w.crowds ds) (m : ∃ ρ, C.t = .keygen ρ)
    (m' : ∃ ρ, C'.t = .keygen ρ) (e : C.of = C'.of) : C = C' := by
  have lt {n n' : ℕ} {D : Due G} (h : ds[n]? = some D) (m : ∃ ρ, D.base.afterCommit.task = .keygen ρ) (l : n < n') : w.of n < w.of n' := by
    obtain ⟨y, hy, -, ty⟩ := owes_get o h
    obtain ⟨ρ, m⟩ := m
    rw [Transcript.after_t, Task.after_make] at m
    have : w.of (n + 1) = w.of n + 1 := by
      rw [World.of, List.take_add_one, hy, List.countP_append]; simp [World.of, ty, m]
    have le : w.of (n + 1) ≤ w.of n' := (List.take_prefix_take_left l).sublist.countP_le
    omega
  obtain ⟨n, D, hD, rfl⟩ := mem_crowds.1 h
  obtain ⟨n', D', hD', rfl⟩ := mem_crowds.1 h'
  rcases lt_trichotomy n n' with l | rfl | l
  · exact absurd e (lt hD m l).ne
  · rw [Option.some.inj (hD.symm.trans hD')]
  · exact absurd e (lt hD' m' l).ne'
theorem holds_key (W : Well w g s ds) (h : C ∈ w.crowds ds) {S key}
    (ht : (∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) :
    key.runNo < C.no ∧ C.t.committee = key.committee ∧ ∀ j ∈ C.t.parties \ G.corrupt, (j, key, C.E j .key) ∈ s.stored := by
  obtain ⟨n, D, hD, rfl⟩ := mem_crowds.1 h
  refine ⟨(W.keys n D hD).2 S key ht, ?_, fun j hj => ?_⟩
  · rcases ht with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  have x := (W.keys n D hD).1 j hj
  have hS : j ∈ D.base.afterCommit.task.parties := (mem_sdiff.1 hj).1
  have e : (crowdOf w n D).E j .key = D.key j ∧ s.share D.base.afterCommit.task j =
      (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) := by
    show fill D.base.afterCommit.task j _ _ .key = _ ∧ _
    unfold State.share fill
    rcases ht with ⟨_, e⟩ | ⟨_, e⟩ <;> change D.base.afterCommit.task = _ at e <;> rw [e] at hS ⊢
    · exact ⟨update_self .., if_pos hS⟩
    · exact ⟨if_neg (not_not.2 hS), if_pos hS⟩
  rw [e.2] at x
  obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 x
  have p := List.find?_some hy
  simp only [decide_eq_true_eq] at p
  rw [e.1, ← ey, ← p.1, ← p.2]
  exact List.mem_of_find?_eq_some hy
end MoulinMajority.Adaptive.Hand
