-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.HandFacts`.
import MoulinHelped.Adaptive.Static.Proof.Packed.UpAfter
import MoulinHelped.Adaptive.Static.Proof.Simulation.HandRoots
import MoulinHelped.Adaptive.Static.Proof.Simulation.Shape
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {cs : List (Crowd G)} {C C' : Crowd G}
  {i i' j : Party G} {d d' : Transcript G}

theorem store_of {key share} (h : Ask.store key share ∈ (C.flow g i d).asks g) :
    ¬ C.t matches .batch .. ∧ C.at d = C.lag 6 ∧ wide (C.z d) = 0 ∧ key = C.writes g ∧ share = C.record d := by
  have D := C.does g i d
  generalize (C.flow g i d).head g = p, (C.flow g i d).asks g = l at D h
  cases D with
  | store ht hn hz => obtain ⟨rfl, rfl⟩ : key = _ ∧ share = _ := by simpa using h
                      exact ⟨ht, hn, hz, rfl, rfl⟩
  | fail hl => exact absurd (hl _ h) (by simp)
  | _ => simp at h
theorem stores_eq (ok : C.t.Ok) : C.stores = C.t.testers := by
  unfold Crowd.stores Task.testers
  rcases e : C.t with ρ | _ | ⟨S, key, ρ⟩
  exacts [(if_pos rfl).symm, (if_pos rfl).symm, (if_neg (e ▸ ok).2.2.2.2.2.ne_empty).symm]
theorem echo_mid (ok : C.t.Ok) (h : ¬ C.t matches .batch ..) {n : ℕ} (h1 : 1 ≤ n) (h6 : n ≤ C.lag 6) : C.echo n = C.t.testers := by
  have st := stores_eq ok
  unfold Crowd.lag at h6; unfold Crowd.stores at st; unfold Crowd.echo
  rcases e : C.t with ρ | _ | ⟨S, key, ρ⟩ <;> rw [e] at h6 h st
  · exact (if_pos (And.intro h1 h6)).trans st
  · exact absurd rfl h
  · dsimp only at h6 st ⊢
    split_ifs with a b
    exacts [rfl, st, by omega]
theorem lag_bounds (k : ℕ) : k - 1 ≤ C.lag k ∧ ∀ k', k ≤ k' → C.lag k ≤ C.lag k' := by
  unfold Crowd.lag; split <;> exact ⟨by omega, fun _ _ => by omega⟩
theorem lag_succ {k : ℕ} (h : 1 ≤ k) : C.lag (k + 1) = C.lag k + 1 := by unfold Crowd.lag; split <;> omega
theorem echo_lag (ok : C.t.Ok) (h : ¬ C.t matches .batch ..) {k : ℕ} (hk : k ∈ Icc 2 6) : C.echo (C.lag k) = C.t.testers :=
  echo_mid ok h (by have := (lag_bounds (C := C) k).1; have := (mem_Icc.1 hk).1; omega) ((lag_bounds k).2 6 (mem_Icc.1 hk).2)
theorem echo_one (ok : C.t.Ok) (h : ¬ C.t matches .batch ..) : C.echo 1 = C.t.testers :=
  echo_mid ok h le_rfl (le_trans (by decide) (lag_bounds 6).1)
theorem echo_of (ok : C.t.Ok) {f k} (h : (C.flow g i d).head g = .send f k) : f.echo = C.echo (C.at d) := by
  have D := C.does g i d
  generalize (C.flow g i d).asks g = l at D
  rw [h] at D
  generalize e : PartySteps.send f k = p at D
  cases D with
  | tag hb hk hn => cases e; rw [hn, echo_lag ok hb (Icc_subset_Icc_right (by decide) hk)]; rfl
  | store hb hn => cases e; rw [hn, echo_lag ok hb (by decide), ← stores_eq ok]
  | _ => cases e <;> simp [Crowd.echo, upList, spreadSent, restSent, keySent, handSent, Crowd.zSent, *]
theorem testers_on (ok : C.t.Ok) (h : ¬ C.t matches .batch ..) : ∃ ρ, C.t.testers = G.members ρ ∧ C.t.degree true = G.f ρ ∧ (G.members ρ).Nonempty := by
  rw [← stores_eq ok]; unfold Crowd.stores
  rcases e : C.t with ρ | _ | ⟨S, key, ρ⟩ <;> rw [e] at ok h
  exacts [⟨ρ, rfl, rfl, ok.2.1⟩, absurd rfl h, ⟨ρ, rfl, rfl, ok.2.2.2.2.2⟩]
theorem honest_testers (hG : G.Ok) (ok : C.t.Ok) (h : ¬ C.t matches .batch ..) : C.t.degree true + 1 ≤ #(C.t.testers \ G.corrupt) := by
  obtain ⟨ρ, e, e', ne⟩ := testers_on ok h
  rw [e, e']; exact honest_on hG ne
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
  exact ⟨reach, echo_of (crowd_facts T h).1 hf ▸ he, a, ha, ((T.crowds.2 _ _ hC).1).symm, seat, had.pre⟩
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
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (honest_testers hG (crowd_facts T h).1 hb))
  obtain ⟨τ, hτ, -, e⟩ := r.vouched 1 h2 j (echo_one (crowd_facts T h).1 hb ▸ hj)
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
    key.runNo < C.no ∧ C.t.committee = key.committee ∧ ∀ j ∈ C.t.parties \ G.corrupt, ∃ x, (j, key, x) ∈ s.stored ∧
      C.E j .key = if C.t matches .batch .. then cut (2944, 1280) x else x := by
  obtain ⟨n, D, hD, rfl⟩ := mem_crowds.1 h
  refine ⟨(W.keys n D hD).2 S key ht, ?_, fun j hj => ?_⟩
  · rcases ht with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl
  have x := (W.keys n D hD).1 j hj
  have hS : j ∈ D.base.afterCommit.task.parties := (mem_sdiff.1 hj).1
  have e : ((crowdOf w n D).E j .key = if D.base.afterCommit.task matches .batch .. then cut (2944, 1280) (D.key j) else D.key j) ∧
      s.share D.base.afterCommit.task j = (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) := by
    show fill D.base.afterCommit.task j _ _ .key = _ ∧ _
    unfold State.share fill
    rcases ht with ⟨_, e⟩ | ⟨_, e⟩ <;> change D.base.afterCommit.task = _ at e <;> rw [e] at hS ⊢
    · exact ⟨update_self .., if_pos hS⟩
    · exact ⟨by simp only [decide_eq_true (show j ∈ S from hS)]; rfl, if_pos hS⟩
  rw [e.2] at x
  obtain ⟨y, hy, ey⟩ := Option.map_eq_some_iff.1 x
  have p := List.find?_some hy
  simp only [decide_eq_true_eq] at p
  exact ⟨D.key j, by rw [← ey, ← p.1, ← p.2]; exact List.mem_of_find?_eq_some hy, e.1⟩
end MoulinHelped.Adaptive.Hand
