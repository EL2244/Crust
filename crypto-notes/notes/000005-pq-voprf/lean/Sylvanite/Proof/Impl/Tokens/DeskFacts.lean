import Sylvanite.Proof.Impl.Tokens.DeskFactsSwap
import Sylvanite.Proof.Impl.Tokens.DeskFactsSingle
import Sylvanite.Proof.Impl.Tokens.DeskFactsSpread
import Sylvanite.Proof.Impl.Tokens.DeskParts
/-! The exchange of clients in the ideal world (`swap_eq`), and the proof of `Facts`. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate
variable {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ} {k : Kind} {N : ℕ → Name} {tabs : ℕ → Option (ℕ × ℕ × U8)}
  {T : ℕ → Finset ℕ} {s s' : Ideal Λ} {h n : ℕ} {op : U8}

theorem Tie.setup (x : Tie D P N tabs T s s') (e : s.clients n = none) (c) {lead : Fin 3001} (d : lead.val ≤ D) :
    Tie D P N tabs T { s with clients := update s.clients n (some (c, { lead })) }
      { s' with clients := update s'.clients (N n).rest (some (c, { lead })) } := by
  have f := x.folk
  have pl := (f.plain n (f.none n e).2).1
  have r y (z : y ≠ n) : (N y).rest ≠ (N n).rest := fun o => z (f.ρ o)
  have w y (z : y ≠ n) : (N y).now ≠ (N n).rest := fun o => z (f.π (o.trans pl.symm))
  refine { x with folk := ⟨f.π, f.ρ, f.plain, fun y g => ?_, fun y c m g => ?_, fun y c m g => ?_, fun y c g => ?_, fun y c g => ?_⟩ }
  iterate 4 all_goals try dsimp only at g ⊢
  all_goals rw [update_apply] at g; split at g
  · cases g
  · rw [update_of_ne (r y ‹_›)]; exact f.none y g
  · subst y; cases g; exact ⟨_, update_self .., rfl, fun _ => rfl⟩
  · rw [update_of_ne (r y ‹_›)]; exact f.rest y c m g
  · subst y; cases g; exact ⟨_, pl ▸ update_self .., rfl⟩
  · rw [update_of_ne (w y ‹_›)]; exact f.now y c m g
  · cases g; exact d
  · exact f.lead y c g
  · cases g; exact d
  · exact f.lead' y c g

theorem Tie.make (x : Tie D P N tabs T s s') (o : op ∈ [0#u8, 1#u8, 3#u8]) (site)
    (v : ¬ ((N n).veiled ∧ (op = 3#u8 ∨ op = 0#u8 ∧ (N n).left = 0))) :
    ∃ T', Tie D P (update N n { N n with left := if op = 0#u8 then (N n).left - 1 else (N n).left })
      (update tabs h (some (n, (N n).age (op = 1#u8), op))) T' (s.set h { owner := n, op, site }) (s'.set h { owner := (N n).addr op, op, site }) := by
  generalize hN : update N n _ = N'
  have same m : N' m = { N m with left := (N' m).left } := by subst hN; rw [update_apply]; split <;> simp [*]
  have vl m : (N' m).veiled = (N m).veiled := by rw [same]
  have ag m : (N' m).age = (N m).age := by rw [same]
  have ad m : (N' m).addr = (N m).addr := by rw [same]; rfl
  have top m (z : (N' m).veiled = false) : (N' m).left = ⊤ := by
    have := x.top m (vl m ▸ z)
    subst hN; rw [update_apply]; split
    · subst m; simp [this]
    · exact this
  let T' := update T n (if op = 0#u8 then insert h (T n) else T n)
  have sub m : T m ⊆ T' m := by
    simp only [T', update_apply]; split
    · subst m; split; exacts [Finset.subset_insert .., fun _ => id]
    · exact fun _ => id
  have le m : (N' m).left + (T' m).card ≤ (N m).left + ((T m).card : ℕ∞) := by
    subst hN; simp only [T', update_apply]; split
    swap; · rfl
    subst m; split
    swap; · rfl
    have : (N n).left ≠ 0 := fun z => by
      by_cases u : (N n).veiled = true
      · exact v ⟨u, .inr ⟨‹_›, z⟩⟩
      · simp [x.top n (by simpa using u)] at z
    calc _ ≤ (N n).left - 1 + (1 + (T n).card) := by
          gcongr; exact_mod_cast (Finset.card_insert_le ..).trans_eq (add_comm ..)
      _ = _ := by rw [← add_assoc, tsub_add_cancel_of_le (Order.one_le_iff_ne_zero.2 this)]
  have f := x.folk.less le fun m z => by simp [top m (vl m ▸ z)]
  refine ⟨T', x.now, x.issued, x.newest, ?_, top, fun g => ?_, fun g m a q z => ?_, fun g m q z => ?_⟩
  · have a m : (N' m).now = (N m).now := by rw [same]
    have b m : (N' m).rest = (N m).rest := by rw [same]
    have c m : (N' m).blurred = (N m).blurred := by rw [same]
    exact ⟨by simpa only [a] using f.π, by simpa only [b] using f.ρ, by simpa only [a, b, vl] using f.plain,
      by simpa only [b, vl, Ideal.set] using f.none, by simpa only [b, c, Ideal.set] using f.rest, by simpa only [a, Ideal.set] using f.now, f.lead, f.lead'⟩
  · by_cases c : g = h <;> simp [Ideal.set, c, x.dom]
  all_goals rw [update_apply] at z; rw [ag] at *; split at z
  · cases z; simp [Ideal.set, *]
  · simpa [Ideal.set, *] using x.age g m a q z
  · obtain ⟨rfl, -, rfl⟩ : n = m ∧ _ ∧ op = q := by simpa only [Option.some.injEq, Prod.mk.injEq] using z
    subst g
    refine ⟨_, _, update_self .., update_self .., by rw [ad], rfl, rfl, by simpa using o, nofun, nofun, nofun, fun u => ⟨fun z =>
      v ⟨vl n ▸ u, .inl z⟩, fun z => ⟨nofun, fun _ => by simp [T', z]⟩⟩⟩
  · obtain ⟨j, j', y, y', p⟩ := x.live g m q z
    exact ⟨j, j', by simp [Ideal.set, *], by simp [Ideal.set, *], ad m ▸ p.same, p.owner, p.is, p.ops, p.kind, p.fresh, p.timed,
      fun u => ⟨(p.veiled (vl m ▸ u)).1, fun z => ⟨((p.veiled (vl m ▸ u)).2 z).1, fun a => sub m (((p.veiled (vl m ▸ u)).2 z).2 a)⟩⟩⟩

theorem Tie.tick (x : Tie D P N tabs T s s') {p : ℕ × Λ.H} (le : s.now.1 ≤ p.1) :
    Tie D P (fun n => if (N n).veiled ∧ era P p.1 ≠ era P s.now.1 then
        { N n with now := (N n).rest, veiled := false, left := ⊤, age := (N n).drop false } else N n) tabs T
      { s with now := p, clients := fun n => (s.clients n).map fun c => (c.1, c.2.later P s.now.1 p.1) }
      { s' with now := p, clients := fun n => (s'.clients n).map fun c => (c.1, c.2.later P s.now.1 p.1) } := by
  by_cases e : era P p.1 = era P s.now.1
  · simp only [e, ne_eq, not_true, and_false, if_false]
    refine x.names le (x.folk.map (·.later P s.now.1 p.1) (fun _ => ?_) (fun _ _ r => ?_) fun _ => ?_) x.top (fun _ _ => le_rfl)
      fun _ _ _ => ⟨rfl, fun v _ => ⟨v, e, fun _ => id⟩⟩
    · simp [Mem.later, e]
    · simp only [Mem.rest, Prod.mk.injEq] at r; simp [Mem.later, e, Mem.rest, r]
    · simp [Mem.later, e]
  have pl n (v : ¬ (N n).veiled = true) := And.intro (x.folk.plain n (by simpa using v)).1 (x.top n (by simpa using v))
  simp only [ne_eq, e, not_false_iff, and_true]
  refine x.names le ((x.folk.turn e fun n => ?_).less (fun _ => le_top) fun n _ => ?_) (fun n => ?_) (fun n r => ?_) fun n o => ?_
  all_goals split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [pl n ‹_›, *]
  · simp
  · simp [pl n ‹_›]
  · exact fun _ => rfl
  · exact fun _ => (pl n ‹_›).2
  · simp only [Name.drop]; split <;> omega
  · exact le_rfl
  · intro h
    obtain rfl : o = 1#u8 := by by_contra c; simp [Name.drop, c] at h
    exact ⟨rfl, nofun⟩
  · exact fun _ => ⟨rfl, fun v => absurd v ‹_›⟩

variable {Q : Type} {R : Q → Type} {M : Model Q R} {G : Type} {RG : G → Type} {Y : Simulation M G RG}

abbrev Name.own (x : Name) (n : ℕ) : Name := { x with now := n, rest := n }

theorem live_eq {a} (e : (tabs h).filter (fun x => (N x.1).age (x.2.2 = 1#u8) = x.2.1) = some (n, a, op)) :
    tabs h = some (n, (N n).age (op = 1#u8), op) := by
  obtain ⟨e, f⟩ := Option.filter_eq_some_iff.1 e
  rw [e, of_decide_eq_true f]

variable (D P) in
def Rel (x y : Veils × Ideal Λ × Y.σ) : Prop := y.2.2 = x.2.2 ∧ y.1.time = x.2.1.now.1 ∧
  x.1 = { y.1 with names := fun n => (y.1.names n).own n } ∧ ∃ T, Tie D P y.1.names y.1.tabs T x.2.1 y.2.1

theorem rel {t N₀} {σ : Y.σ} (x : ∃ T, Tie D P N tabs T s s') (e : t = s.now.1 := by rfl) (n : N₀ = fun m => (N m).own m := by rfl) :
    Rel D P (⟨t, N₀, tabs⟩, s, σ) (⟨t, N, tabs⟩, s', σ) := ⟨rfl, e, n ▸ rfl, x⟩

theorem swap_eq (hP : 86400 ≤ P) {α} (A : M.Adv _ _ α) :
    Y.play F l D P k (exchanged Λ D P false A) = Y.play F l D P k (exchanged Λ D P true A) := by
  simp only [Simulation.play, exchanged, wrap_map, wrap_wrap, Functor.map_map]
  refine ((Bis.wrap (Rel D P) ?_ A (s := ({}, _)) (t := ({}, _))
    ⟨rfl, rfl, rfl, fun _ => ∅, rfl, rfl, rfl, ⟨fun _ _ => id, fun _ _ => id, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ e => (by cases e),
      fun _ _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ e => by cases e⟩, fun _ _ => rfl, fun _ => Iff.rfl, nofun, nofun⟩).map fun _ _ e => e.1).eq
  rintro q ⟨_, s, _⟩ ⟨⟨_, N, tabs⟩, s', σ⟩ x
  dsimp only [Rel] at x
  obtain ⟨rfl, rfl, rfl, T, x⟩ := x
  have no := rel (σ := σ) ⟨T, x⟩
  have stay {β} (a : β) : Bis (fun o o' => o.1 = o'.1 ∧ Rel D P o.2 o'.2)
      (Q := (M.E ⊕ Q) ⊕ G) (R := SumR (SumR M.RE R) RG) (.pure (a, _)) (.pure (a, _)) := .pure ⟨rfl, no⟩
  rcases q with (⟨n, c, lead⟩ | ⟨n, h, op, site⟩ | ⟨h, field, jit⟩ | ⟨h, y⟩ | y | n) | ⟨n, n', q⟩ | ⟨n, n'⟩
  all_goals dsimp +instances only [veil, Name.own]
  · simp only [wrap_map, wrap_call, ideal, map_pure]
    refine .pure ?_
    rcases e : s.clients n with _ | ⟨c, m⟩
    · simp only [(x.folk.none n e).1, true_and]
      by_cases d : lead.val ≤ D
      swap; · simp only [if_neg d]; exact ⟨trivial, no⟩
      simp only [if_pos d, true_and]
      cases (Y.admits c σ).1
      exacts [rel ⟨T, x⟩, rel ⟨T, x.setup e c d⟩]
    · obtain ⟨_, f, -⟩ := x.folk.rest n c m e
      simp only [f, reduceCtorEq, false_and, if_false]
      exact ⟨trivial, no⟩
  · by_cases v : (N n).veiled = true ∧ (op = 3#u8 ∨ op = 0#u8 ∧ (N n).left = 0)
    · simp only [if_pos v]; exact stay _
    simp only [if_neg v]
    have sm : (s'.clients ((N n).addr op)).isSome = (s.clients n).isSome := by
      unfold Name.addr; split
      exacts [some_of_map (x.folk.look_now (q := 0) zero_le), some_of_map x.folk.look_rest.1]
    simp only [Name.addr] at sm
    simp only [wrap_map, wrap_call, ideal, map_pure, ite_self, sm, x.dom]
    refine .pure ?_
    by_cases c : s.jobs h = none ∧ (s.clients n).isSome ∧ op ∈ [0#u8, 1#u8, 3#u8]
    swap; · simp only [if_neg c]; exact ⟨trivial, no⟩
    simp only [if_pos c, if_true]
    refine ⟨trivial, rel (x.make c.2.2 site v) rfl ?_⟩
    funext m; unfold Name.own; simp only [update_apply]; split <;> simp [*]
  · generalize e : Option.filter _ (tabs h) = o
    rcases o with _ | ⟨n, _, op⟩
    · exact stay _
    dsimp only
    by_cases v : op = 0#u8 ∧ ((N n).veiled = true ∨ (N n).blurred = true) ∧ Turn D P s.now.1 ∨
      op = 1#u8 ∧ (N n).blurred = true ∧ Gate D P s.now.1
    · simp only [if_pos v]; exact stay _
    simp only [if_neg v]
    have lv := live_eq e
    obtain ⟨j, j', y, y', p⟩ := x.live h n op lv
    have ow : j'.owner = (N n).addr op := by rw [p.same]
    have ph : j'.phase = j.phase ∧ j'.op = j.op := by rw [p.same]; exact ⟨rfl, rfl⟩
    simp only [wrap_map, wrap_call, ideal, map_pure, y, y', Option.bind_some, ow, p.owner]
    refine .pure ?_
    rcases e : s.clients n with _ | ⟨c, m⟩
    · have : s'.clients ((N n).addr op) = none := by
        have := x.folk.none n e
        unfold Name.addr; rw [(x.folk.plain n this.2).1, ite_self, this.1]
      simp only [this]; exact ⟨rfl, no⟩
    obtain ⟨m', e', w⟩ := x.twin op e
    simp only [e', Option.map_some]
    by_cases g : jit ≤ 300 ∧ Within l D s.now.1 ∧ (j.phase = .idle ∨ j.op = 0#u8)
    swap; · rw [if_neg g, if_neg (by rwa [x.now, ph.1, ph.2])]; exact ⟨rfl, no⟩
    rw [if_pos g, if_pos (by rwa [x.now, ph.1, ph.2]), congrArg Prod.fst x.now]
    have d := x.folk.lead _ _ e
    have : j'.start P c field (s.now.1 + jit) (s.now.1 + m'.lead + jit) = j'.start P c field (s.now.1 + jit) (s.now.1 + m.lead + jit) := by
      by_cases u : m'.lead = m.lead
      · rw [u]
      have b : op ≠ 0#u8 → (N n).blurred := fun o => by_contra fun z => u ((w.rest (addr_rest o)).2 (by simpa using z))
      rw [← p.is, ← ph.2] at v b
      refine startBlind hP _ _ _ _ _ _ _ _ (x.folk.lead' _ _ e') d g.1 (fun o t => v (.inl ⟨o, ?_, t⟩)) fun o o' t => v (.inr ⟨?_, b o, t⟩)
      · by_contra z
        simp only [not_or, Bool.not_eq_true] at z
        exact u ((w.rest (by unfold Name.addr; rw [(x.folk.plain n z.1).1, ite_self])).2 z.2)
      · have := p.ops; rw [← p.is, ← ph.2] at this; tauto
    obtain ⟨a, b⟩ := p.start hP (c := c) (field := field) d g.1 g.2.2 fun o z t => v (.inl ⟨o, .inl z, t⟩)
    rw [this]
    exact ⟨by rw [a], rel ⟨T, x.set lv b⟩⟩
  · generalize e : Option.filter _ (tabs h) = o
    rcases o with _ | ⟨n, _, op⟩
    · exact stay _
    simp only [Option.isSome_some, if_true]
    have lv := live_eq e
    obtain ⟨j, j', z, z', p⟩ := x.live h n op lv
    have ow : j'.owner = (N n).addr op := by rw [p.same]
    simp only [wrap_map, wrap_call, Functor.map_map]
    rcases e : s.clients n with _ | ⟨c, m⟩
    · have : s'.clients ((N n).addr op) = none := by
        have := x.folk.none n e
        unfold Name.addr; rw [(x.folk.plain n this.2).1, ite_self, this.1]
      simp only [ideal, z, z', Option.bind_some, ow, p.owner, this, e]; exact stay _
    obtain ⟨m', e', w⟩ := x.twin op e
    refine (go_bis (c := (c, m)) (c' := (c, m')) σ z z' (p.owner ▸ e) (ow ▸ e') rfl x.now x.issued (by rw [ow]; exact p.same) (bit_eq p w)).map ?_
    rintro ⟨a, u, τ⟩ ⟨_, u', _⟩ g
    dsimp only [Went] at g
    obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, p', key, f, rfl, rfl⟩⟩ := g
    · exact ⟨rfl, rel ⟨T, x⟩⟩
    · exact ⟨rfl, rel ⟨T, x.set lv p.idle⟩⟩
    obtain ⟨T', t⟩ := x.effect (k := k) lv p e e' w i f y.fault (bit P m j s.now.1 y.jitter)
    have ph : j'.phase = j.phase := by rw [p.same]
    simp only [Ideal.fin, ph, x.now, bit_eq p w i]
    refine ⟨trivial, rel ⟨T', ?_⟩ ?_⟩
    all_goals split; cases key
    iterate 3 first | exact t | exact t.issue _
    · rfl
    · simp only [Option.elim, Ideal.issue]; split <;> rfl
    · rfl
  · have e : Sum.elim (fun t => if t < 2 ^ 62 then max s.now.1 t else s.now.1) (fun _ => s.now.1) y = (F.pass y s.now).1 := by
      cases y <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr]
      split <;> split <;> omega
    simp only [wrap_map, wrap_call, ideal, map_pure, e, x.now, x.issued]
    refine .pure ⟨rfl, rel ⟨T, by simpa only [x.issued] using x.tick (pass_le y _)⟩ rfl ?_⟩
    funext m; split <;> rfl
  · by_cases v : (N n).veiled = true ∨ (N n).blurred = true
    · simp only [if_pos v]; exact stay _
    simp only [if_neg v]
    simp only [not_or, Bool.not_eq_true] at v
    simp only [wrap_map, wrap_call, ideal, map_pure]
    refine .pure ⟨congrArg some ?_, no⟩
    rcases e : s.clients n with _ | ⟨c, m⟩
    · exact (x.folk.none n e).1.symm
    · obtain ⟨m', f, -, g⟩ := x.folk.rest n c m e
      rw [f, x.folk.whole v.1 e f, g v.2]
  · by_cases v : n ≠ n' ∧ ¬ Turn D P s.now.1 ∧ q ≤ (N n).left ∧ q ≤ (N n').left
    swap; · simp only [if_neg v]; exact stay _
    simp only [if_pos v]
    have a := x.folk.look_now (n := n) (le_add_right v.2.2.1)
    have a' := x.folk.look_now (n := n') (le_add_right v.2.2.2)
    simp only [wrap_bind, wrap_call, ideal, pure_bind, a, a', some_of_map a]
    refine .pure ?_
    by_cases z : (s.clients n).isSome ∧ (s.clients n).map (fun c => (c.1, c.2.now q)) = (s.clients n').map fun c => (c.1, c.2.now q)
    swap; · simp only [if_neg z]; exact ⟨trivial, no⟩
    simp only [if_pos z]
    exact ⟨trivial, rel (x.visits v.1 v.2.2.1 v.2.2.2 z.1 z.2) rfl (funext fun m => by
      simp only [update_apply]; split_ifs <;> first | contradiction | (subst_vars; rfl))⟩
  · by_cases v : n ≠ n' ∧ ¬ Turn D P s.now.1
    swap; · simp only [if_neg v]; exact stay _
    simp only [if_pos v]
    obtain ⟨a, b⟩ := x.folk.look_rest (n := n)
    obtain ⟨a', b'⟩ := x.folk.look_rest (n := n')
    simp only [wrap_bind, wrap_call, ideal, pure_bind, a, a', some_of_map a]
    refine .pure ?_
    by_cases z : (s.clients n).isSome ∧ (s.clients n).map (fun c => (c.1, c.2.rest)) = (s.clients n').map fun c => (c.1, c.2.rest)
    swap; · simp only [if_neg z]; exact ⟨trivial, no⟩
    simp only [if_pos z]
    refine ⟨trivial, rel (x.rest v.1 z.1 z.2 fun c u u' => by rw [← b u, ← b' u']; exact not_not.1 c) rfl ?_⟩
    funext m
    by_cases u : (N n).blurred = false ∧ (N n').blurred = false
    · simp only [b u.1, b' u.2, update_apply]; split_ifs <;> first | contradiction | (subst_vars; rfl)
    · have : (N n).blurred = true ∨ (N n').blurred = true := by simp only [Bool.eq_false_iff] at u; tauto
      rcases this with u | u <;> simp only [update_apply, u, true_or, or_true] <;> split_ifs <;> first | contradiction | (subst_vars; rfl)

theorem facts : Facts := fun _ _ _ _ _ _ hP => ⟨swap_eq hP, single_eq hP, spread_false _ hP⟩

end Sylvanite.Tok.Desk
