import MoulinHelped.Proof.Approvals.GateInv
noncomputable section
namespace MoulinHelped.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d : Hosts G} {z : St G}

variable (k o h) in
def Keeps (d : Hosts G) (z : St G) (d' : Hosts G) (z' : St G) : Prop :=
  d.seen ⊆ d'.seen ∧ (¬ Clash h d'.seen → Good k o h d z → Good k o h d' z')
theorem Good.words (g : Good k o h d z) {d' : Hosts G} (r : d'.committees = d.committees) (t : d'.traces = d.traces) (e : d'.disk = d.disk)
    (p : d'.opened = d.opened) (s : Grows d d') (hg : ∀ g ∈ d'.grants, ¬ g.joins → g ∈ d.grants ∨ ∃ j, k.host j = g.host ∧ (j, g.r) ∈ d'.disk)
    (ha : ∀ x ∈ d'.approved, x.2.2.take 1 = [255] → x ∈ d.approved ∨ ∃ e, k.host e.1 = x.1 ∧ e.2.name = x.2.1 ∧ Vouched h d' e x.2.2) :
    Good k o h d' z :=
  ⟨⟨r ▸ g.rosters.1, fun x m => s.seen (g.rosters.2 x m)⟩,
    ⟨t ▸ g.traces.1, fun c τ l a b => (g.traces.2 c τ l (t ▸ a) b).mono s _ _ id rfl rfl⟩, e ▸ g.disk,
    fun x m => (g.filed x (e ▸ m)).mono s, e ▸ g.apart, fun x m a => (hg x m a).elim (fun m => e ▸ g.grants x m a) id,
    fun x m a => (ha x m a).elim (fun m => (g.approved x m a).imp fun _ v => ⟨v.1, v.2.1, v.2.2.mono s⟩) id, p ▸ g.began, fun x m a => (g.opened x (p ▸ m) a).imp fun _ v => v.mono s⟩
theorem grows_saw (l : List Bytes) : Grows d (d.saw l) := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, List.subset_append_right ..⟩
theorem Good.old (g : Good k o h d z) {d'} (s : Grows d d') (x) (m : x ∈ d.approved) (a : x.2.2.take 1 = [255]) :
    ∃ e, k.host e.1 = x.1 ∧ e.2.name = x.2.1 ∧ Vouched h d' e x.2.2 := (g.approved x m a).imp fun _ v => ⟨v.1, v.2.1, v.2.2.mono s⟩
theorem Good.saw (g : Good k o h d z) (l : List Bytes) : Good k o h (d.saw l) z :=
  g.words rfl rfl rfl rfl (grows_saw l) (fun _ m _ => .inl m) fun _ m _ => .inl m
theorem saw_saw (l l' : List Bytes) : (d.saw l).saw l' = d.saw (l' ++ l) := by simp [Hosts.saw]
theorem keeps_saw (l : List Bytes) : Keeps k o h d z (d.saw l) z := ⟨(grows_saw l).seen, fun _ g => g.saw l⟩
theorem keeps_refl : Keeps k o h d z d z := ⟨fun _ => id, fun _ => id⟩
variable (k o h) in
def Owns (d : Hosts G) (hh : Party G) (r : Report) (e : Party G × Report) : Prop := d.read k hh r.committee = some e ∧ r.Reads ∧
  e.2.name = r.name ∧ e.2.origin = r.origin ∧ keyOf o h e.2.rho e.2.t = keyOf o h r.rho r.t
theorem wp_own {hh r} {P : Option (Party G × Report) → Hosts G → St G → Prop} (bad : ∀ l, P none (d.saw l) z)
    (good : ∀ e l, Owns k o h d hh r e → keyIn o h r ∈ l → P (some e) (d.saw l) z) : Wp k o h (ownRecord k hh r) d z P := by
  simp only [ownRecord, wp_bind, wp_get]
  rcases u : d.read k hh r.committee with _ | e
  · exact wp_failure.2 (bad [])
  · simp only [wp_bind, wp_keyHash, wp_need, wp_pure, saw_saw]
    exact ⟨fun v => good e _ ⟨u, v⟩ (by simp), fun _ => bad _⟩
theorem Owns.eq {hh r e l} (u : Owns k o h d hh r e) (g : Good k o h d z) (n : ¬ Clash h l) (s : d.seen ⊆ l) (m : keyIn o h r ∈ l) : e.2 = r := by
  obtain ⟨a, -, b⟩ := read_some u.1
  obtain ⟨c, c'⟩ := key_inj n (s (g.filed e a).key) m u.2.2.2.2
  have := u.2.2.1; have := u.2.2.2.1
  rcases e with ⟨_, _, _, _, _, _⟩; cases r; simp_all

theorem word_keeps (w : OperatorCall G) : Wp k o h (w.answer k) d z fun _ d' z' => z' = z ∧ Keeps k o h d z d' z := by
  cases w with
  | key hh roster =>
    simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_get, wp_need, wp_modify]
    refine ⟨fun _ => ⟨trivial, (grows_saw _).seen, fun _ g => g.words rfl rfl rfl rfl ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, List.subset_append_right ..⟩
      (fun x m a => ?_) fun _ m _ => .inl m⟩, fun _ => ⟨trivial, keeps_saw _⟩⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [(a rfl).elim, .inl (List.mem_filter.1 m).1]
  | approve hh f m =>
    simp only [OperatorCall.answer, wp_bind, wp_certified, wp_need, wp_modify]
    refine ⟨fun u => wp_own (fun l => ⟨rfl, saw_saw _ _ ▸ keeps_saw _⟩) fun e l _ _ => ⟨rfl, fun _ m => by simp [Hosts.saw, m], fun _ g =>
      g.words rfl rfl rfl rfl ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ m => by simp [Hosts.saw, m]⟩ (fun _ m _ => .inl m) fun x mx a => ?_⟩,
      fun _ => ⟨trivial, keeps_saw _⟩⟩
    rcases List.mem_cons.1 mx with rfl | mx
    exacts [(u.1 a).elim, .inl mx]
  | vouch hh r =>
    simp only [OperatorCall.answer, wp_bind, wp_holding, wp_modify]
    refine wp_own (fun l => ⟨rfl, keeps_saw _⟩) fun e l u ml => ⟨rfl, fun _ m => by simp [Hosts.saw, m], fun n g =>
      g.words rfl rfl rfl rfl ⟨fun _ => id, fun _ => id, fun _ => id, fun _ m => List.mem_cons_of_mem _ m, fun _ m => by simp [Hosts.saw, m]⟩
        (fun _ m _ => .inl m) fun x mx a => ?_⟩
    rcases List.mem_cons.1 mx with rfl | mx
    · have e' := u.eq g n (fun _ m => by simp [Hosts.saw, m]) (by simp [Hosts.saw, ml])
      exact .inr ⟨(e.1, r), (read_some u.1).2.1, by rw [← e'], List.mem_cons_self, e' ▸ (read_some u.1).1, u.2.1, by simp [Hosts.saw], rfl⟩
    · exact .inl mx
  | withdraw hh m =>
    simp only [OperatorCall.answer, wp_modify]
    exact ⟨trivial, fun _ => id, fun _ g => g.words rfl rfl rfl rfl ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩ (fun _ m _ => .inl m)
      fun x mx a => .inl (List.mem_filter.1 mx).1⟩
  | reshare hh joins f old new runs =>
    have fin (l : List Bytes) (r : Report) (y a) (u : ¬ joins → ∃ j, k.host j = hh ∧ (j, r) ∈ d.disk) : Keeps k o h d z
        { d.saw l with grants := .replicate runs ⟨hh, joins, r, y, a⟩ ++ (d.saw l).grants } z :=
      ⟨List.subset_append_right .., fun _ g => g.words rfl rfl rfl rfl ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, List.subset_append_right ..⟩
        (fun x m a => (List.mem_append.1 m).elim (fun m => by rw [List.eq_of_mem_replicate m] at a ⊢; exact .inr (u a)) .inl)
        fun _ m _ => .inl m⟩
    simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_certified, wp_need, saw_saw]
    refine ⟨fun _ => ?_, fun _ => ⟨trivial, keeps_saw _⟩⟩
    cases joins
    · simp only [Bool.false_eq_true, if_false, wp_bind, wp_map, wp_modify]
      refine wp_own (fun l => ⟨rfl, ?_⟩) fun e l u _ => ⟨rfl, ?_⟩ <;> simp only [saw_saw]
      exacts [keeps_saw _, fin _ _ _ _ fun _ => ⟨e.1, (read_some u.1).2.1, (read_some u.1).1⟩]
    · simp only [if_true, wp_bind, wp_get, wp_need]
      refine ⟨fun _ => ?_, fun _ => ⟨trivial, keeps_saw _⟩⟩
      split
      · simp only [wp_bind, wp_keyHash, wp_need, wp_pure, wp_modify, saw_saw]
        exact ⟨fun _ => ⟨trivial, fin _ _ _ _ fun u => (u rfl).elim⟩, fun _ => ⟨trivial, keeps_saw _⟩⟩
      · simp only [wp_bind, wp_pure, wp_modify]
        exact ⟨trivial, fin _ _ _ _ fun u => (u rfl).elim⟩
  | restart hh =>
    simp only [OperatorCall.answer, wp_modify]
    have s (a b c) : Grows d { d with grants := a, approved := b, traces := c } := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩
    refine ⟨trivial, fun _ => id, fun _ g => ⟨g.rosters, ⟨by simpa using g.traces.1, fun c τ l a b => ?_⟩, g.disk,
      fun e m => (g.filed e m).mono (s ..), g.apart, fun x m => g.grants x (List.mem_filter.1 m).1,
      fun x m => g.old (s ..) x (List.mem_filter.1 m).1, g.began, fun x m a => (g.opened x m a).imp fun _ v => v.mono (s ..)⟩⟩
    simp only [List.getElem?_map, Option.map_eq_some_iff] at a
    obtain ⟨τ, a, rfl⟩ := a
    exact (g.traces.2 c τ l a b).mono (s ..) _ _ id rfl rfl
end MoulinHelped.Approvals
