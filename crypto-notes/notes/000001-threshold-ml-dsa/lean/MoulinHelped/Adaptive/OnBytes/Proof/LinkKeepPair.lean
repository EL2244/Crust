-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepPair`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepCall
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G}

theorem getD_of {α : Type} {l : List α} {n : ℕ} {a d : α} (h : l[n]? = some a) : l.getD n d = a := by simp [List.getD, h]
theorem get_last {α : Type} (l : List α) (a : α) : (l ++ [a])[l.length]? = some a := by simp
theorem get_snoc {α : Type} {l : List α} {e a : α} {n : ℕ} (u : (l ++ [e])[n]? = some a) : l[n]? = some a ∨ n = l.length ∧ e = a := by
  rcases lt_or_ge n l.length with h | h
  · exact .inl (by rwa [List.getElem?_append_left h] at u)
  · rw [List.getElem?_append_right h, List.getElem?_singleton] at u; split_ifs at u with w
    exact .inr ⟨by omega, Option.some.inj u⟩
theorem Fell.push_pair (u : Fell k s σ) (h : Grows s σ s σ') {e hh E} (z : σ'.1.1 = σ.1.1)
    (st : sh σ' = { sh σ with pairs := (sh σ).pairs ++ [e], pairsOf := (sh σ).pairsOf ++ [some hh], edges := E })
    (m1 : σ'.2.seeded = σ.2.seeded) (m2 : σ'.2.out = σ.2.out) (m3 : σ'.2.wides = σ.2.wides)
    (new : ∀ x ∈ E, x ∈ (sh σ).edges ∨ x.1.1 ∉ (sh σ).shownKems)
    (he : ∀ c, e = .inl c → c ∈ E.map (·.1.1) ∧ Ends (sh σ) c hh) : Fell k s σ' := by
  have f : fl σ' = fl σ := congrArg (·.fallen) z
  have sub : (sh σ).edges ⊆ E := by have := h.edges; rwa [st] at this
  have en : Ends (sh σ') = Ends (sh σ) := by rw [st]; rfl
  refine ⟨u.wire.trans f.symm, f ▸ u.bears, ?_, ?_, ?_, fun c => ?_, fun n c m => ?_, ?_, ?_, fun w m => ?_⟩
  · rw [f, st]; exact u.down
  · rw [st]; exact ⟨u.lens.1, by simp [u.lens.2.1], u.lens.2.2⟩
  · rw [en, st]; exact u.shown
  · rw [st]
    refine (u.told c).trans (and_congr_right fun v => ⟨fun m => List.map_subset _ sub m, fun m => ?_⟩)
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    exact List.mem_map_of_mem ((new x mx).resolve_right fun n => n v)
  · rw [en, st]; rw [st] at m
    rcases get_snoc m with m | ⟨rfl, me⟩
    · refine ⟨List.map_subset _ sub (u.pairs n c m).1, fun x v => ?_⟩
      rcases get_snoc v with v | ⟨v, -⟩
      · exact (u.pairs n c m).2 x v
      · exact absurd (List.getElem?_eq_some_iff.1 m).1 (by rw [v, u.lens.2.1]; exact lt_irrefl _)
    · refine ⟨(he c me).1, fun x v => ?_⟩
      rw [← u.lens.2.1, get_last] at v
      obtain rfl : hh = x := Option.some.inj (Option.some.inj v)
      exact (he c me).2
  · rw [en, m1, st]; exact u.names
  · rw [m2, m1, st]; exact u.out
  · obtain ⟨a, b, y, my, v⟩ := u.wides w (m3 ▸ m)
    exact ⟨m1 ▸ a, b, y, h.firsts my, v.1, get_of_prefix h.namesOf v.2⟩
theorem Fell.push_name (u : Fell k s σ) (h : Grows s σ s σ') {e ow N} (z : σ'.1.1 = σ.1.1)
    (st : sh σ' = { sh σ with names := (sh σ).names ++ [e], namesOf := (sh σ).namesOf ++ [ow], made := N })
    (m1 : σ'.2.seeded = σ.2.seeded) (m2 : σ'.2.out = σ.2.out) (m3 : σ'.2.wides = σ.2.wides)
    (new : ∀ x ∈ N, x ∈ (sh σ).made ∨ x.2 = (sh σ).names.length)
    (he : ∀ c hh, e = .inl c → ow = some hh → ∃ x ∈ N, x.2 = c ∧ Ends (sh σ) x.1.1 hh) : Fell k s σ' := by
  have f : fl σ' = fl σ := congrArg (·.fallen) z
  have sub : (sh σ).made ⊆ N := by have := h.made; rwa [st] at this
  have en : Ends (sh σ') = Ends (sh σ) := by rw [st]; rfl
  refine ⟨u.wire.trans f.symm, f ▸ u.bears, ?_, ?_, ?_, ?_, ?_, fun n c x m v => ?_, fun c m => ?_, fun w m => ?_⟩
  · rw [f, st]; exact u.down
  · rw [st]; exact ⟨u.lens.1, u.lens.2.1, by simp [u.lens.2.2]⟩
  · rw [en, st]; exact u.shown
  · rw [st]; exact u.told
  · rw [en, st]; exact u.pairs
  · rw [en, m1, st]; rw [st] at m v
    rcases get_snoc m with m | ⟨rfl, me⟩
    · rcases get_snoc v with v | ⟨v, -⟩
      · exact (u.names n c x m v).imp_right fun ⟨y, my, w⟩ => ⟨y, sub my, w⟩
      · exact absurd (List.getElem?_eq_some_iff.1 m).1 (by rw [v, u.lens.2.2]; exact lt_irrefl _)
    · rw [← u.lens.2.2, get_last] at v
      exact .inr (he c x me (Option.some.inj v))
  · obtain ⟨a, b, d⟩ := u.out c (m2 ▸ m)
    refine ⟨a.trans_le h.names.length_le, fun v => ?_, fun x mx e => ?_⟩
    · obtain ⟨x, mx, w⟩ := b (m1 ▸ v)
      exact ⟨x, by rw [st]; exact mx, get_of_prefix h.namesOf w⟩
    · rw [st] at mx ⊢
      rcases new x mx with o | o
      exacts [d x o e, absurd a (by rw [← e, o]; exact lt_irrefl _)]
  · obtain ⟨a, b, y, my, v⟩ := u.wides w (m3 ▸ m)
    exact ⟨m1 ▸ a, b, y, h.firsts my, v.1, get_of_prefix h.namesOf v.2⟩
theorem Fell.push_cap (u : Fell k s σ) (h : Grows s σ s σ') {K o hh ct} (z : σ'.1.1 = σ.1.1)
    (st : sh σ' = { sh σ with kems := K, cts := (sh σ).cts ++ [(hh, ct)], caps := (sh σ).caps ++ [(o, [])] })
    (m1 : σ'.2.seeded = σ.2.seeded) (m2 : σ'.2.out = σ.2.out) (m3 : σ'.2.wides = σ.2.wides)
    (n1 : o ∉ (sh σ).down) (n2 : hh ∉ (sh σ).down) : Fell k s σ' := by
  have f : fl σ' = fl σ := congrArg (·.fallen) z
  have up {c x} (e : Ends (sh σ) c x) : Ends (sh σ') c x :=
    e.imp (fun ⟨y, m, w⟩ => ⟨y, get_of_prefix h.caps m, w⟩) fun ⟨y, m, w⟩ => ⟨y, get_of_prefix h.cts m, w⟩
  have dn {c x} (e : Ends (sh σ') c x) (m : x ∈ (sh σ).down) : Ends (sh σ) c x := by
    rw [st] at e
    rcases e with ⟨y, v, rfl⟩ | ⟨y, v, rfl⟩ <;> rcases get_snoc v with v | ⟨-, rfl⟩
    exacts [.inl ⟨y, v, rfl⟩, (n1 m).elim, .inr ⟨y, v, rfl⟩, (n2 m).elim]
  have e1 : (sh σ').down = (sh σ).down := by rw [st]
  have e2 : (sh σ').shownKems = (sh σ).shownKems := by rw [st]
  refine ⟨u.wire.trans f.symm, f ▸ u.bears, ?_, ?_, fun c => ?_, ?_, fun n c m => ?_, fun n c x m v => ?_, ?_, fun w m => ?_⟩
  · rw [f, st]; exact u.down
  · rw [st]; exact ⟨by simp [u.lens.1], u.lens.2⟩
  · rw [e1, e2, u.shown]
    exact ⟨fun ⟨x, m, e⟩ => ⟨x, m, up e⟩, fun ⟨x, m, e⟩ => ⟨x, m, dn e m⟩⟩
  · rw [st]; exact u.told
  · have := u.pairs n c (by rw [st] at m; exact m)
    exact ⟨by rw [st]; exact this.1, fun x v => up (this.2 x (by rw [st] at v; exact v))⟩
  · rw [m1]
    exact (u.names n c x (by rw [st] at m; exact m) (by rw [st] at v; exact v)).imp_right fun ⟨y, my, w⟩ => ⟨y, h.made my, w.1, up w.2⟩
  · rw [m2, m1, st]; exact u.out
  · obtain ⟨a, b, y, my, v⟩ := u.wides w (m3 ▸ m)
    exact ⟨m1 ▸ a, b, y, h.firsts my, v.1, get_of_prefix h.namesOf v.2⟩
theorem dec_left {t : HiddenStore G} {h ct a} (e : t.dec k h ct = .inl a) : t.cts[a]? = some (h, ct) := by
  simp only [HiddenStore.dec] at e
  rcases f : t.cts.idxOf? (h, ct) with _ | n <;> rw [f] at e <;> cases e
  exact List.idxOf?_eq_some_iff.1 f |>.elim fun l w => by simp [List.getElem?_eq_getElem l, w.1]
variable (s σ) in
def Paired' (o : Link G) (j : Party G) (y ct : Bytes) (n : ℕ) : Prop := if j ∈ fl σ then ∃ b, (sh σ).pairs[n]? = some (.inr b) else
  ∃ c a, (sh σ).pairs[n]? = some (.inl c) ∧ Belongs s σ c o.party j ∧ (sh σ).kems[(o.sent j).2]? = some (.inl a) ∧
    (c = a ∧ (∃ b, ((a, encode (xOf o j y ct)), b, encode (yOf o j y ct)) ∈ (sh σ).edges ∧
      ((∃ o' ∈ origins s, o'.party = j ∧ o'.parts = o.parts ∧ (o'.sent o.party).1 = ct) → b.isLeft)) ∨
    ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges)
theorem Paired'.mono {o j y ct n} (r : Still k g s σ σ') (u : Paired' s σ o j y ct n) : Paired' s σ' o j y ct n := by
  have h := r.grows
  unfold Paired' at *; rw [r.fl]; split_ifs at * with c
  · exact u.imp fun _ => get_of_prefix h.pairs
  · obtain ⟨c, a, a1, a2, a3, a4⟩ := u
    exact ⟨c, a, get_of_prefix h.pairs a1, a2.mono h, get_of_prefix h.kems a3,
      a4.imp (fun x => ⟨x.1, x.2.imp fun _ m => ⟨h.edges m.1, m.2⟩⟩) (h.edges ·)⟩
theorem ok_pair (oc : OpenCalm) (pc : PairCalm) (ok : k.Ok) (i : Inv k g s σ) {o j y ct} (mo : o ∈ origins s) (mj : j ∈ targets o)
    (cx : Ctx σ o y) (len : ct.length = 1568) (rep : Replied s o.first) (up : o.party ∉ fl σ)
    (new : ∀ a, (sh σ).kems[(o.sent j).2]? = some (.inl a) → a ∉ (sh σ).edges.map (·.1.1)) :
    Ok k g (down (.sec (.pair (k.host o.party) ct (o.sent j).2 (xOf o j y ct) (yOf o j y ct)))) s σ fun n s' σ' =>
      s' = s ∧ Still k g s σ σ' ∧ Paired' s σ' o j y ct n ∧ (sh σ').kems = (sh σ).kems ∧ ∀ a ∈ (sh σ').edges.map (·.1.1),
        a ∈ (sh σ).edges.map (·.1.1) ∨ (sh σ).kems[(o.sent j).2]? = some (.inl a) := ok_assume fun x => ok_down fun r σ' d _ => by
  obtain ⟨z, ⟨a0, a1⟩, a3⟩ := d.1
  obtain ⟨-, -, -, -, m1, -, m2, m3⟩ := still_sec i d
  have m := ((i.1.made o mo).1.sent j mj).2
  have bl {a} (m : (sh σ).kems[(o.sent j).2]? = some (.inl a)) : Belongs s σ a o.party j := ⟨o, mo, j, mj, m, .inl ⟨rfl, rfl⟩⟩
  by_cases c : j ∈ fl σ
  · have hk : (sh σ).hiddenKem (o.sent j).2 = none := by
      unfold HiddenStore.hiddenKem
      rcases m with ⟨-, b, m⟩ | ⟨a, m, -⟩
      · rw [getD_of m]; rfl
      · have := ((bl m).shown i.1).2 (.inr c)
        rw [getD_of m]; simp [Option.filter, this]
    simp only [Log.note, hk] at a1 a3; obtain ⟨b', a1⟩ := a1
    have oo (c' : ℕ) : OpenOut s σ (c', encode (yOf o j y ct)) := .inr ⟨o, mo, j, mj, c, y, ct, cx, len, rfl⟩
    obtain ⟨u1, u2, u4, u3⟩ := calm_open i (b := (sh σ).dec k (k.host o.party) ct) (y := yOf o j y ct)
      fun c' _ n => oc G k g s σ ok i.1 x _ (oo c') n
    rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
    have h' := sec_grows i d (fun _ m => u2 ▸ m) (pairs := List.prefix_append ..) (tried := fun _ m => try_grows _ _ _ _ (u4 ▸ m))
    exact ⟨rfl, sec_still i d h' u1 (fun _ m => .inl (u2 ▸ m))
      (opened := fun p m => (u3 p m).imp_right fun ⟨c', _, e⟩ => e ▸ .inl ((oo c').mono h'))
      (fell := .inr (i.1.fell.push_pair h' rfl rfl m1 m2 m3 (fun _ m => .inl m) nofun)),
      (if_pos c).mpr ⟨_, get_last ..⟩, rfl, fun _ m => .inl m⟩
  · obtain ⟨a, m, -, mc⟩ := m.resolve_left fun u => c u.1
    have ns : a ∉ (sh σ).shownKems := fun u => (((bl m).shown i.1).1 u).elim up c
    have hk : (sh σ).hiddenKem (o.sent j).2 = some a := by
      unfold HiddenStore.hiddenKem; rw [getD_of m]; simp [Option.filter, ns]
    obtain ⟨p1, p2, p3⟩ := pc G k g s σ ok i.1 x o mo j mj y ct a cx len m (new a m) ns
    simp only [Log.note, hk] at a1 a3
    by_cases u : ∃ c, (sh σ).dec k (k.host o.party) ct = .inl c ∧ c ∉ (sh σ).shownKems ∧
        ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges
    · rw [if_pos u] at a1 a3; obtain ⟨c', e1, -, e2⟩ := u
      rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
      have h' := sec_grows i d (pairs := List.prefix_append ..) (tried := try_grows _ _ _ _)
      refine ⟨rfl, sec_still i d h' i.1.calm.1 (fell := .inr (i.1.fell.push_pair h' rfl rfl m1 m2 m3 (fun _ m => .inl m) fun c₁ e => ?_)),
        (if_neg c).mpr ⟨c', a, e1 ▸ get_last .., (p1 c' e2).2.1.mono h', m, .inr e2⟩, rfl, fun _ m => .inl m⟩
      obtain rfl : c' = c₁ := Sum.inl.inj (e1.symm.trans e)
      exact ⟨List.mem_map_of_mem (f := (·.1.1)) e2, .inr ⟨_, dec_left e1, rfl⟩⟩
    · rw [if_neg u] at a1 a3; obtain ⟨q1, q2, q3⟩ := p2 u
      obtain ⟨u1, u2, u4, u3⟩ := calm_open i (b := (sh σ).dec k (k.host o.party) ct) (y := yOf o j y ct) q3
      rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
      have h' := sec_grows i d (fun _ m => u2 ▸ m) (pairs := List.prefix_append ..) (edges := List.subset_append_left ..)
        (tried := fun _ m => try_grows _ _ _ _ (u4 ▸ m))
      refine ⟨rfl, sec_still i d h' ?_ (fun _ m => .inl (u2 ▸ m))
        (edges := .inr ⟨⟨?_, fun e me => (List.mem_append.1 me).imp_right fun me => ?_⟩, fun a₁ x₁ c₁ y₁ m₁ m₂ => ?_⟩)
        (opened := fun p m => (u3 p m).imp_right fun ⟨c', e₁, e⟩ => e ▸ .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by rw [e₁]⟩)
        (fell := .inr (i.1.fell.push_pair h' rfl rfl m1 m2 m3 (fun e me => (List.mem_append.1 me).imp_right fun me => by
          rw [List.mem_singleton.1 me]; exact ns) fun c₁ e => ?_)),
        (if_neg c).mpr ⟨a, a, get_last .., ⟨o, mo, j, mj, m, .inl ⟨rfl, rfl⟩⟩, m, .inl ⟨rfl, _, List.mem_append_right _ (List.mem_singleton_self _), p3⟩⟩,
        rfl, fun a' m' => ?_⟩
      · have n4 : ¬ ∀ z ∈ (sh σ).caps[a]?, z.1 ≠ k.host o.party := fun v => v _ mc rfl
        simp only [lg, Log.try, u1, decide_eq_false (not_or.2 ⟨new a m, not_or.2 ⟨q1, not_or.2 ⟨q2, n4⟩⟩⟩), Bool.and_false, Bool.or_false]
      · simp only [List.map_append, List.map_singleton]
        exact List.nodup_append.2 ⟨i.1.edges.1, List.nodup_singleton _, fun _ u _ v e => new a m (List.mem_singleton.1 v ▸ e ▸ u)⟩
      · obtain rfl := List.mem_singleton.1 me
        refine ⟨o, mo, j, mj, m, rep, y, ct, cx.mono h', len, rfl, rfl, fun a' e => dec_left e, fun e => ?_⟩
        simp only [lg, Log.try]
        rw [if_pos e]; exact List.mem_append_right _ (List.mem_singleton_self _)
      · rcases List.mem_append.1 m₁ with n₁ | n₁ <;> rcases List.mem_append.1 m₂ with n₂ | n₂
        · exact i.1.once _ _ _ _ n₁ n₂
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg (·.1) (List.mem_singleton.1 n₂))
          exact q2 (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.2)) n₁))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg (·.1) (List.mem_singleton.1 n₁))
          exact q2 (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := (·.2)) n₂))
        · have e₁ := List.mem_singleton.1 n₁; have e₂ := List.mem_singleton.1 n₂
          exact q2 (List.mem_cons.2 (.inl ((congrArg (fun e => (Sum.inl e.1.1, e.1.2)) e₁).symm.trans (congrArg (·.2) e₂))))
      · obtain rfl := Sum.inl.inj e
        exact ⟨by simp, .inl ⟨_, mc, rfl⟩⟩
      · simp only [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at m'
        exact m'.imp_right fun e => by rw [e]; exact m
/-- What a call for a run key leaves at place r: a hidden name under a pair key that is not shown, and else bytes. -/
def Ran (K : List ℕ) (t : HiddenStore G) (e : ℕ ⊕ Bytes) (y : List Bytes) (r : ℕ) : Prop :=
  (∀ c, e = .inl c → c ∉ K → ∃ c', t.names[r]? = some (.inl c') ∧ ((c, encode y), c') ∈ t.made) ∧
  ((∀ c, e = .inl c → c ∈ K) → ∃ b, t.names[r]? = some (.inr b))
theorem Ran.mono {K e y r} (h : Grows s σ s σ') (u : Ran K (sh σ) e y r) : Ran K (sh σ') e y r :=
  ⟨fun c a b => (u.1 c a b).imp fun _ w => ⟨get_of_prefix h.names w.1, h.made w.2⟩, fun a => (u.2 a).imp fun _ => get_of_prefix h.names⟩
theorem ok_run (i : Inv k g s σ) {n y e} (p : (sh σ).pairs[n]? = some e) : Ok k g (down (.sec (.run n y))) s σ fun r s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ (sh σ').shownKems = (sh σ).shownKems ∧ Ran (sh σ).shownKems (sh σ') e y r := ok_down fun r σ' d _ => by
  obtain ⟨z, ⟨a0, a1⟩, a3⟩ := d.1
  obtain ⟨-, -, -, -, m1, -, m2, m3⟩ := still_sec i d
  rw [getD_of p] at a1
  by_cases hid : ∃ c, e = .inl c ∧ c ∉ (sh σ).shownKems
  · obtain ⟨c, rfl, ns⟩ := hid
    have hp : c ∉ (sh σ).shownPairs.map (·.1) := fun u => ns ((i.1.fell.told c).1 u).1
    have f : (Sum.inl c : ℕ ⊕ Bytes).getLeft?.filter (· ∉ (sh σ).shownPairs.map (·.1)) = some c := by
      simp only [Sum.getLeft?_inl, Option.filter, hp, not_false_eq_true, decide_true, if_true]
    rw [f] at a1
    rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
    have h' := sec_grows i d (names := List.prefix_append ..) (made := List.subset_append_left ..) (namesOf := List.prefix_append ..)
    refine ⟨rfl, sec_still i d h' i.1.calm.1 (names := .inr ?_) (fell := .inr (i.1.fell.push_name h' rfl rfl m1 m2 m3 (fun x mx => ?_)
      fun c₁ hh e₁ e₂ => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Sum.inl.inj e₁, (i.1.fell.pairs n c p).2 hh ?_⟩)), rfl,
      fun c₁ e₁ _ => Sum.inl.inj e₁ ▸ ⟨_, get_last .., List.mem_append_right _ (List.mem_singleton_self _)⟩, fun v => (ns (v c rfl)).elim⟩
    rotate_left
    · rcases List.mem_append.1 mx with mx | mx
      · exact .inl mx
      · obtain rfl := List.mem_singleton.1 mx
        rcases f : σ.1.2.1.made.lookup (c, encode y) with _ | e
        · exact .inr rfl
        · obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.1 f
          exact .inl (by rw [show (sh σ).made = _ from h]; simp)
    · have l : n < (sh σ).pairsOf.length := i.1.fell.lens.2.1 ▸ (List.getElem?_eq_some_iff.1 p).1
      rw [List.getElem?_eq_getElem l, ← e₂]; simp [List.getD, List.getElem?_eq_getElem l]
    have N := i.1.names
    simp only [sh, List.length_append, List.length_singleton, List.mem_append, List.mem_singleton] at N ⊢
    rcases f : σ.1.2.1.made.lookup (c, encode y) with _ | e
    · have n : ∀ x ∈ σ.1.2.1.made, x.1 ≠ (c, encode y) := fun x m e => by
        have := List.lookup_eq_none_iff.1 f x m; simp [e] at this
      rintro x (m | rfl)
      · refine ⟨(N.1 x m).1.trans (Nat.lt_succ_self _), (N.1 x m).2.1, ?_⟩
        rintro x' (m' | rfl)
        exacts [(N.1 x m).2.2 x' m', iff_of_false (n x m) (N.1 x m).1.ne]
      · refine ⟨Nat.lt_succ_self _, fun m => (N.2 _ m).ne rfl, ?_⟩
        rintro x' (m' | rfl)
        exacts [iff_of_false (n x' m').symm (N.1 x' m').1.ne', iff_of_true rfl rfl]
    · have m₀ : ((c, encode y), e) ∈ σ.1.2.1.made := by
        obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.1 f; rw [h]; simp
      have all (x) (m : x ∈ σ.1.2.1.made ∨ x = ((c, encode y), (some e).getD σ.1.2.1.names.length)) : x ∈ σ.1.2.1.made := m.elim id (· ▸ m₀)
      exact fun x m => ⟨(N.1 x (all x m)).1.trans (Nat.lt_succ_self _), (N.1 x (all x m)).2.1, fun x' m' => (N.1 x (all x m)).2.2 x' (all x' m')⟩
  · have f : e.getLeft?.filter (· ∉ (sh σ).shownPairs.map (·.1)) = none := by
      rcases e with c | b
      · have : c ∈ (sh σ).shownPairs.map (·.1) :=
          (i.1.fell.told c).2 ⟨by_contra fun v => hid ⟨c, rfl, v⟩, (i.1.fell.pairs n c p).1⟩
        simp only [Sum.getLeft?_inl, Option.filter, this, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      · rfl
    rw [f] at a1
    obtain ⟨b', a1⟩ := a1
    rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3; obtain rfl := a0
    have h' := sec_grows i d (names := List.prefix_append ..) (namesOf := List.prefix_append ..)
    exact ⟨rfl, sec_still i d h' i.1.calm.1 (fell := .inr (i.1.fell.push_name h' rfl rfl m1 m2 m3 (fun _ m => .inl m) nofun)), rfl,
      fun c e₁ v => (hid ⟨c, e₁, v⟩).elim, fun _ => ⟨_, get_last ..⟩⟩
theorem ok_enc (i : Inv k g s σ) (h : Party G ⊕ Bytes) : Ok k g (down (.sec (.enc h))) s σ fun r s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ σ'.2.seen = σ.2.seen ∧ (sh σ').owner = (sh σ).owner ∧ ∀ x ∈ r, x.1.length = 1568 ∧ x.2 = (sh σ).kems.length ∧
      x.2 < (sh σ').kems.length ∧ h.elim (fun h => ∃ a o, (sh σ).owner = some o ∧ (sh σ').kems[x.2]? = some (.inl a) ∧ (sh σ').cts[a]? = some (h, x.1) ∧
        (sh σ').caps[a]? = some (o, [])) fun _ => ∃ b, (sh σ').kems[x.2]? = some (.inr b) :=
  ok_down (fun r σ' d _ => by
    obtain ⟨z, a1, a3⟩ := d.1
    obtain ⟨-, -, -, e, m1, -, m2, m3⟩ := still_sec i d
    have K := i.1.kems
    have old {e : ℕ ⊕ Bytes} {n a : ℕ} (u : ((sh σ).kems ++ [e])[n]? = some (.inl a)) :
        (sh σ).kems[n]? = some (.inl a) ∨ n = (sh σ).kems.length ∧ e = .inl a := get_snoc u
    rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a3
    rcases a1 with ⟨rfl, rfl⟩ | ⟨ct, len, rfl, a1⟩
    · exact ⟨rfl, sec_still i d (sec_grows i d) i.1.calm.1, e, rfl, by simp⟩
    rcases h with h | key
    · obtain ⟨o, ho, n1, n2, rfl⟩ := a1
      have h' := sec_grows i d (kems := List.prefix_append ..) (cts := List.prefix_append ..) (caps := List.prefix_append ..)
      refine ⟨rfl, sec_still i d h' i.1.calm.1 (kems := .inr fun n n' a u v => ?_)
        (fell := .inr (i.1.fell.push_cap h' rfl rfl m1 m2 m3 n1 n2)), e, rfl, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        rcases old u with u' | ⟨rfl, u'⟩ <;> rcases old v with v' | ⟨e', v'⟩
        · exact ⟨(K n n' a u' v').1, (K n n' a u' v').2.trans (Nat.lt_succ_self _)⟩
        · exact ((K n n _ u' u').2.ne (Sum.inl.inj v').symm).elim
        · exact ((K n' n' _ v' v').2.ne (Sum.inl.inj u').symm).elim
        · exact ⟨e'.symm, Sum.inl.inj u' ▸ Nat.lt_succ_self _⟩
      · rintro _ ⟨⟩
        refine ⟨len, rfl, by simp, _, o, ho, get_last .., get_last .., ?_⟩
        have := get_last (sh σ).caps (o, []); rw [i.1.fell.lens.1] at this; exact this
    · obtain ⟨b, rfl⟩ := a1
      have h' := sec_grows i d (kems := List.prefix_append ..)
      refine ⟨rfl, sec_still i d h' i.1.calm.1 (kems := .inr fun n n' a u v => ?_), e, rfl, ?_⟩
      · rcases old u with u | ⟨-, ⟨⟩⟩; rcases old v with v | ⟨-, ⟨⟩⟩; exact K n n' a u v
      · rintro _ ⟨⟩; exact ⟨len, rfl, by simp, _, get_last ..⟩) fun _ => i.1.calm.1
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
