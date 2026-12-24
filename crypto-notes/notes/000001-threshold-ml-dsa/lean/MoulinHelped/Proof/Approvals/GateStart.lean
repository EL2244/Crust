import MoulinHelped.Proof.Approvals.GateMove
noncomputable section
namespace MoulinHelped.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d : Hosts G} {z z' : St G}

theorem mem_on {j : Party G} {ρ} : j ∈ G.members ρ ↔ G.committee j = ρ := by simp [Setup.members]
structure Admits (k : Kit G) (o : Oracles) (h : Bytes → Dig) (d : Hosts G) (seen : List Bytes) (τ : Trace G) (g : Option (Grant G))
    (kind : Fin 256) (roster name : Bytes) (more : List Bytes) : Prop where
  parts : ∃ v K seats, τ.parts = v :: [kind] :: K :: roster :: seats :: name :: more
  new : τ.new = if kind = 3 then more.headD [] else roster
  makes : τ.makes = decide (kind = 1)
  joins : τ.joins = decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee τ.party, τ.new) ∈ d.committees)
  grant : (kind = 2 ∨ kind = 4) ∨ ∃ x, g = some x ∧ x ∈ d.grants ∧ x.host = k.host τ.party ∧ x.joins = τ.joins ∧ x.r.name = name ∧ x.new = τ.new
  record : if τ.joins then g.map (·.r) = some τ.r else (τ.party, τ.r) ∈ d.disk
  key : kind ≠ 1 → τ.r.committee = roster ∧ τ.r.name = name ∧ more.getLast? = some (keyOf o h τ.r.rho τ.r.t) ∧ keyIn o h τ.r ∈ seen
theorem Admits.spent {d' : Hosts G} {τ g kind roster name more l} (a : Admits k o h d d'.seen τ g kind roster name more) (gd : Good k o h d z)
    (w : WireFacts o h z) (c : Calm z z') (n : ¬ Clash h d'.seen) (s : Grows d d') (sp : ∀ x ∈ g, (τ.party, x) ∈ d'.spent)
    (r : Reads o h z' l) (e : l.party = τ.party) (e' : l.parts = τ.parts) : Spent d' τ l.task := by
  obtain ⟨ok, hj, -, v, K, ro, se, nm, r⟩ := r
  obtain ⟨v', K', se', p⟩ := a.parts
  have home {y ρ} (u : Home z'.1 y ρ) : (ρ, y) ∈ d.committees := gd.home.2 (by simpa only [Home, c.1] using u)
  have n' : ¬ Clash h d.seen := fun u => n (u.mono s.seen)
  have nw := a.new; have mk := a.makes; have jn := a.joins
  rw [e] at hj; rw [e', p] at r
  generalize l.task = t at ok hj r
  cases t with
  | keygen ρ =>
    simp only [List.cons.injEq, and_true] at r
    obtain ⟨⟨-, rfl, -, rfl, -, rfl, rfl⟩, u⟩ := r
    have hh : G.committee τ.party = ρ := by simpa [honest, Task.parties, Task.receivers, mem_on] using (Finset.mem_sdiff.1 hj).1
    obtain ⟨x, rfl, -, -, -, x1, x2⟩ := a.grant.resolve_left (by decide)
    have nw : τ.new = roster := nw
    exact ⟨by simp [mk], by simp [jn, hh, nw, home u], nw ▸ s.rosters (home u), by simp [p, nw], x, sp x rfl, x1, x2 ▸ nw ▸ s.rosters (home u)⟩
  | batch S key K =>
    obtain ⟨T, r, -⟩ := r
    rcases r with r | ⟨x, r⟩ <;> simp only [List.cons.injEq, and_true] at r <;> obtain ⟨-, rfl, -⟩ := r <;>
      exact ⟨by simp [mk], by simp [jn]⟩
  | reshare S key ρ =>
    obtain ⟨new, r, u, u', j₀, pb⟩ := r
    simp only [List.cons.injEq, and_true] at r
    obtain ⟨-, rfl, -, rfl, -, rfl, rfl⟩ := r
    have nw : τ.new = new := nw
    obtain ⟨x, rfl, xm, x0, xj, x1, x2⟩ := a.grant.resolve_left (by decide)
    obtain ⟨k1, k2, k3, k4⟩ := a.key (by decide)
    obtain ⟨e₀, m₀, -, f1, f2⟩ := gd.of_pub (c.pubs ▸ pb)
    have ky := key_inj n k4 (s.seen (gd.filed e₀ m₀).key) (by rw [f1, f2]; simpa using k3.symm)
    have js : τ.joins ↔ τ.party ∉ S := by
      rw [jn, nw]; simp only [decide_eq_true_eq]
      refine ⟨fun v m => ok.2.2.2.1 (gd.roster_of w n' (home u') ((show G.committee τ.party = key.committee from mem_on.1 (ok.1 m)) ▸ v.2)), fun v => ⟨by decide, ?_⟩⟩
      have : G.committee τ.party = ρ := by simpa [Task.parties, Task.receivers, v, mem_on] using (Finset.mem_sdiff.1 hj).1
      exact this ▸ home u'
    have xr : x.r = τ.r := by
      have := a.record
      split_ifs at this with b
      · simpa using this
      · obtain ⟨j', b1, b2⟩ := gd.grants x xm (xj ▸ b)
        exact (Prod.mk.inj (gd.named n' b2 this (b1.trans x0) (x1.trans k2.symm))).2
    exact ⟨by simp [mk], js, nw ▸ s.rosters (home u'), by simp [p, nw], ky.1.trans f1, ky.2.trans f2, x, sp x rfl, by simp [p, x1],
      xj ▸ js, x2 ▸ nw ▸ s.rosters (home u'), xr ▸ k1 ▸ s.rosters (home u), xr ▸ ky.1.trans f1, xr ▸ ky.2.trans f2⟩

variable {I : St G → Prop} (hI : ∀ z, I z → WireFacts o h z) (hs : ∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z')
  (i : I z)
include hI hs i
theorem start_tail {j data τ g kind roster name more} (l : List Bytes) (e : decodeParts data = some τ.parts) (sj : τ.party = j) (n0 : τ.n = 0)
    (a : Admits k o h d (l ++ d.seen) τ g kind roster name more) : ∀ y z', Makes k o h (.start j data) z y z' → I z' ∧ match y with
      | some _ => Keeps k o h d z { d.saw l with
          grants := g.elim d.grants d.grants.erase, spent := g.toList.map (j, ·) ++ d.spent, traces := d.traces ++ [τ] } z'
      | none => Keeps k o h d z (d.saw l) z' := fun y z' mk => by
  obtain ⟨i', c, u⟩ := hs _ _ _ _ i mk
  refine ⟨i', ?_⟩
  rcases u with ⟨rfl, u⟩ | ⟨sm, L, hl, e1, e2, e3⟩
  · exact ⟨(grows_saw l).seen, fun _ g => (g.saw l).calm c ((g.saw l).tied_same grows_refl rfl u c.2)⟩
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 sm
  have s : Grows d { d.saw l with
      grants := g.elim d.grants d.grants.erase, spent := g.toList.map (j, ·) ++ d.spent, traces := d.traces ++ [τ] } :=
    ⟨fun _ => id, fun _ => id, List.subset_append_right .., fun _ => id, List.subset_append_right ..⟩
  refine ⟨s.seen, fun n gd => gd.moves s (gd.same_rosters s rfl c.1) rfl c.pubs (by cases g; exacts [fun _ => id, List.erase_subset]) rfl
    (fun j m u => gd.began j m (c.began u)) (fun _ m _ => .inl m) (gd.tied_at s d.traces.length (by simp [hl, gd.traces.1])
      (fun c' ne => ⟨append_ne ne, hl ▸ append_ne (gd.traces.1 ▸ ne)⟩) (fun _ _ l _ => ⟨by simp only [rhoSeen, late, c.2], by simp only [listSeen, late, c.2]⟩) fun τ' l₁ a' b => ?_)⟩
  rw [hl, gd.traces.1] at b
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at a' b
  subst a' b
  have pt : L.parts = τ.parts := Option.some.inj (e2.symm.trans e)
  refine ⟨sj.trans e1.symm, pt.symm, a.spent gd (hI z i) c n s (fun x m => ?_) ((hI z' i').links L (by simp [hl])) (e1.trans sj.symm) pt,
    fun u => by have := a.record; rwa [if_neg u] at this, fun _ _ => n0.trans e3.symm, fun _ u => (u e3).elim, fun _ _ u => by omega,
    fun _ _ u => by omega, fun u => (u n0).elim⟩
  obtain rfl : g = some x := m
  simp [sj]
theorem start_keeps (j data) : Wp k o h (act k (.start j data)) d z fun _ d' z' => I z' ∧ Keeps k o h d z d' z' := by
  simp only [act, starting, wp_bind, wp_get]
  split
  swap; · exact wp_failure.2 ⟨i, keeps_refl⟩
  rename_i v kind K roster seats name more e
  simp only [wp_bind, wp_need]
  refine ⟨fun gr => ?_, fun _ => ⟨i, keeps_refl⟩⟩
  split
  swap; · exact wp_failure.2 ⟨i, keeps_refl⟩
  rename_i r er
  generalize en : (if kind = 3 then more.headD [] else roster) = new at *
  generalize ej : decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, new) ∈ d.committees) = joins at *
  generalize eg : (if kind = 2 ∨ kind = 4 then none else d.grants.find? _) = g at *
  have a (l : List Bytes) (u : kind ≠ 1 → r.committee = roster ∧ r.name = name ∧ more.getLast? = some (keyOf o h r.rho r.t) ∧ keyIn o h r ∈ l) :
      Admits k o h d l ⟨j, v :: [kind] :: K :: roster :: seats :: name :: more, r, new, decide (kind = 1), joins, 0, [], true⟩ g kind roster name more := by
    refine ⟨⟨_, _, _, rfl⟩, en.symm, rfl, ej.symm, or_iff_not_imp_left.2 fun k2 => ?_, ?_, u⟩
    · obtain ⟨x, mx, -⟩ := gr.resolve_left k2
      obtain rfl : g = some x := mx
      rw [if_neg k2] at eg
      exact ⟨x, rfl, List.mem_of_find?_eq_some eg, by simpa using List.find?_some eg⟩
    · show if joins then _ else _
      split_ifs at er ⊢ with b
      · exact er
      · obtain ⟨e', b1, rfl⟩ := Option.map_eq_some_iff.1 er
        obtain ⟨b2, b3⟩ := Option.filter_eq_some_iff.1 b1
        obtain rfl : e'.1 = j := by simpa using b3
        exact (read_some b2).1
  simp only [wp_ite, wp_bind, wp_keyHash, wp_need, wp_pass, wp_modify, wp_pure, id]
  refine ⟨fun _ => ⟨fun u y z' mk => ?_, fun _ => ⟨i, keeps_saw _⟩⟩, fun k1 y z' mk => ?_⟩
  · have := start_tail hI hs i [keyIn o h r, imageIn o r] e rfl rfl (a _ fun _ => ⟨u.1, u.2.1, u.2.2, by simp⟩) y z' mk
    cases y <;> exact this
  · have := start_tail hI hs i [] e rfl rfl (a _ fun u => (k1 u).elim) y z' mk
    cases y <;> exact this
end MoulinHelped.Approvals
