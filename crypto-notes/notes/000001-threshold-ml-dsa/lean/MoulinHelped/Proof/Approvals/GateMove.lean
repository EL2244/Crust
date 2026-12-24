import MoulinHelped.Proof.Approvals.GateWord
noncomputable section
namespace MoulinHelped.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d d' : Hosts G} {z z' : St G}

def TiedAll (h : Bytes → Dig) (d : Hosts G) (z : St G) : Prop :=
  d.traces.length = z.1.links.length ∧ ∀ (c : ℕ) τ l, d.traces[c]? = some τ → z.1.links[c]? = some l → Tied h d z τ l
theorem Good.tied_at (g : Good k o h d z) (s : Grows d d') (c : ℕ) (len : d'.traces.length = z'.1.links.length)
    (t : ∀ c' ≠ c, d'.traces[c']? = d.traces[c']? ∧ z'.1.links[c']? = z.1.links[c']?)
    (r : ∀ c' ≠ c, ∀ l ∈ z.1.links[c']?, rhoSeen z'.2 l = rhoSeen z.2 l ∧ listSeen z'.2 l = listSeen z.2 l)
    (n : ∀ τ l, d'.traces[c]? = some τ → z'.1.links[c]? = some l → Tied h d' z' τ l) : TiedAll h d' z' :=
  ⟨len, fun c' τ l a b => if e : c' = c then n τ l (e ▸ a) (e ▸ b) else
    have b' := (t c' e).2 ▸ b
    (g.traces.2 c' τ l ((t c' e).1 ▸ a) b').mono s _ _ id (r c' e l b').1 (r c' e l b').2⟩
theorem Good.tied_same (g : Good k o h d z) (s : Grows d d') (t : d'.traces = d.traces) (t' : z'.1.links = z.1.links)
    (r : z'.2.2 = z.2.2) : TiedAll h d' z' :=
  ⟨by rw [t, t', g.traces.1], fun c τ l a b => (g.traces.2 c τ l (t ▸ a) (t' ▸ b)).mono s _ _ id (by simp only [rhoSeen, late, r])
    (by simp only [listSeen, late, r])⟩
theorem Good.moves (g : Good k o h d z) (s : Grows d d')
    (r : d'.committees = z'.1.committees.map (fun x => (x.1, x.2.2)) ∧ ∀ x ∈ z'.1.committees, encode [label "cohort", x.2.1] ∈ d'.seen)
    (e : d'.disk = d.disk) (e' : pubs z'.2 = pubs z.2) (hg : d'.grants ⊆ d.grants) (ha : d'.approved = d.approved)
    (b : ∀ j m, Began z'.2 j m → (j, m) ∈ d'.opened) (p : ∀ x ∈ d'.opened, x.2.take 1 = [255] → x ∈ d.opened ∨ ∃ r, Vouched h d' (x.1, r) x.2)
    (t : TiedAll h d' z') : Good k o h d' z' :=
  ⟨r, t, e ▸ e' ▸ g.disk, fun x m => (g.filed x (e ▸ m)).mono s, e ▸ g.apart, fun x m a => e ▸ g.grants x (hg m) a,
    fun x m => g.old s x (ha ▸ m), b, fun x m a => (p x m a).elim (fun m => (g.opened x m a).imp fun _ v => v.mono s) id⟩
theorem Good.same_rosters (g : Good k o h d z) (s : Grows d d') (r : d'.committees = d.committees) (r' : z'.1.committees = z.1.committees) :
    d'.committees = z'.1.committees.map (fun x => (x.1, x.2.2)) ∧ ∀ x ∈ z'.1.committees, encode [label "cohort", x.2.1] ∈ d'.seen :=
  ⟨r ▸ r' ▸ g.rosters.1, fun x m => s.seen (g.rosters.2 x (r' ▸ m))⟩
theorem grows_refl : Grows d d := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩
theorem Calm.pubs (c : Calm z z') : Approvals.pubs z'.2 = Approvals.pubs z.2 := by simp only [Approvals.pubs, c.2]
theorem Calm.began (c : Calm z z') {j m} (u : Began z'.2 j m) : Began z.2 j m := by simpa only [Began, c.2] using u
theorem Good.calm (g : Good k o h d z) (c : Calm z z') (t : TiedAll h d z') : Good k o h d z' :=
  g.moves grows_refl (g.same_rosters grows_refl rfl c.1) rfl c.pubs (fun _ => id) rfl (fun j m u => g.began j m (c.began u))
    (fun _ m _ => .inl m) t
theorem Good.closed (g : Good k o h d z) {c} (u : Calm z z') (v : Closed c z.1 z'.1) : Good k o h d z' := by
  have r (l) : rhoSeen z'.2 l = rhoSeen z.2 l ∧ listSeen z'.2 l = listSeen z.2 l :=
    ⟨by simp only [rhoSeen, late, u.2], by simp only [listSeen, late, u.2]⟩
  refine g.calm u (v.elim (fun v => g.tied_same grows_refl rfl v u.2) fun ⟨l, a, b⟩ => g.tied_at grows_refl c (by simp [b, g.traces.1])
    (fun c' e => ⟨rfl, by rw [b, List.getElem?_set_ne e.symm]⟩) (fun _ _ l _ => r l) fun τ l' a' b' => ?_)
  rw [b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1] at b'; cases b'
  exact (g.traces.2 c τ l a' a).mono grows_refl _ false (by simp) (r l).1 (r l).2
theorem Good.link (g : Good k o h d z) {c : ℕ} {τ} (a : d.traces[c]? = some τ) : ∃ l, z.1.links[c]? = some l ∧ Tied h d z τ l :=
  have : c < z.1.links.length := g.traces.1 ▸ (List.getElem?_eq_some_iff.1 a).1
  ⟨_, List.getElem?_eq_getElem this, g.traces.2 c τ _ a (List.getElem?_eq_getElem this)⟩
theorem batch_tries {t : Task G} (ok : t.Ok) (b : ∃ S key K, t = .batch S key K) : t.attempts ≠ 0 := by
  obtain ⟨S, key, ⟨K, k, w⟩, rfl⟩ := b; have := ok.2.2.2.1; show K ≠ 0; omega
theorem append_ne {α : Type} {l : List α} {a : α} {c : ℕ} (u : c ≠ l.length) : (l ++ [a])[c]? = l[c]? := by
  rcases Nat.lt_or_gt_of_ne u with v | v
  · exact List.getElem?_append_left v
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none v.le]

theorem keeps_of {z : St G} {l : Link G} (r : Reads o h z l) (bt : l.task matches .batch ..) :
    (.ofNat 256 (G.point l.party) ∈ (l.parts.getD 6 []).tail ↔ l.party ∈ l.task.signers) := by
  obtain ⟨-, -, -, v, K, ro, se, na, r⟩ := r
  revert r bt
  cases l.task with
  | keygen => simp
  | batch S key K' =>
    intro _ r
    obtain ⟨T, p, -, u⟩ := r
    rcases p with p | ⟨x, p⟩ <;> rw [p] <;> exact u
  | reshare => simp
variable {I : St G → Prop} (hI : ∀ z, I z → WireFacts o h z) (hs : ∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z')
  (i : I z)
include hs i
theorem roster_keeps (ρ data) : Wp k o h (act k (.committee ρ data)) d z fun _ d' z' => I z' ∧ Keeps k o h d z d' z' := by
  simp only [act, wp_bind, wp_pass, wp_hashed, wp_modify, wp_pure, id]
  intro y z' m; obtain ⟨i', a, b, c⟩ := hs _ _ _ _ i m
  have pb : pubs z'.2 = pubs z.2 := by rw [a]
  cases y with
  | none => exact ⟨i', fun _ => id, fun _ g => g.calm ⟨c, by rw [a]⟩ (g.tied_same grows_refl rfl b (by rw [a]))⟩
  | some y =>
    have s : Grows d { d.saw [encode [label "cohort", data]] with committees := (ρ, hashOf h "cohort" [data]) :: d.committees } :=
      ⟨fun _ m => List.mem_cons_of_mem _ m, fun _ => id, fun _ => id, fun _ => id, List.subset_append_right ..⟩
    refine ⟨i', s.seen, fun _ g => g.moves s ⟨by rw [c]; exact congrArg (_ :: ·) g.rosters.1, fun x m => ?_⟩ rfl pb (fun _ => id) rfl
      (fun j m u => g.began j m (a ▸ u)) (fun _ m _ => .inl m) (g.tied_same s rfl b (by rw [a]))⟩
    rw [c] at m
    rcases List.mem_cons.1 m with rfl | m
    exacts [List.mem_cons_self, s.seen (g.rosters.2 x m)]
theorem stop_keeps (c) : Wp k o h (act k (.abort c)) d z fun _ d' z' => I z' ∧ Keeps k o h d z d' z' := by
  simp only [act, wp_bind, wp_pass, wp_get, wp_need]
  exact ⟨fun _ y z' m => let ⟨i', a, b⟩ := hs _ _ _ _ i m; ⟨i', fun _ => id, fun _ g => g.closed a b⟩, fun _ => ⟨i, keeps_refl⟩⟩
include hI
theorem wave_tail {c data a b x m τ} {O : List (Party G × Bytes)} (e1 : d.traces[c]? = some τ) (hd : decodeParts data = some [a, b, m, x])
    (nj : ¬ τ.joins) (hsub : d.opened ⊆ O)
    (hO : ∀ x ∈ O, x ∈ d.opened ∨ x = (τ.party, m) ∧ .ofNat 256 (G.point τ.party) ∈ (τ.parts.getD 6 []).tail)
    (ap : .ofNat 256 (G.point τ.party) ∈ (τ.parts.getD 6 []).tail → (k.host τ.party, τ.r.name, m) ∈ d.approved)
    (hin : .ofNat 256 (G.point τ.party) ∈ (τ.parts.getD 6 []).tail → (τ.party, m) ∈ O) :
    (∀ z', Makes k o h (.sign c data) z none z' → I z' ∧ Keeps k o h d z { d with opened := O } z') ∧
    ∀ y z', Makes k o h (.sign c data) z (some y) z' → I z' ∧ Keeps k o h d z { d with opened := O, traces := d.traces ++ [τ] } z' := by
  have s (t) : Grows d { d with opened := O, traces := t } := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩
  have op (t) (n : ¬ Clash h d.seen) (g : Good k o h d z) : ∀ x ∈ O, x.2.take 1 = [255] → x ∈ d.opened ∨
      ∃ r, Vouched h { d with opened := O, traces := t } (x.1, r) x.2 := fun x mx a => by
    rcases hO x mx with mx | ⟨rfl, kp⟩
    · exact .inl mx
    obtain ⟨l, -, T⟩ := g.link e1
    obtain ⟨e, a1, a2, v⟩ := g.approved _ (ap kp) a
    obtain rfl := g.named n v.2.1 (T.own nj) a1 a2
    exact .inr ⟨_, v⟩
  refine ⟨fun z' mk => ?_, fun y z' mk => ?_⟩
  · obtain ⟨i', r, p, rs, u⟩ := hs _ _ _ _ i mk
    rcases u with ⟨-, u, v⟩ | ⟨sm, -⟩
    · exact ⟨i', fun _ => id, fun n g => g.moves (s d.traces) (g.same_rosters (s _) rfl r) rfl p (fun _ => id) rfl
        (fun j m u => hsub (g.began j m (v ▸ u))) (op _ n g) (g.tied_same (s _) rfl u (by rw [v]))⟩
    · cases sm
  obtain ⟨i', r, p, rs, u⟩ := hs _ _ _ _ i mk
  rcases u with ⟨e, -⟩ | ⟨-, l, l', a', b', m', x', hl, hd', hl', bt, e3, e4, e5, bg⟩
  · cases e
  have : m' = m := by rw [hd] at hd'; simpa using (List.cons.inj (List.cons.inj (List.cons.inj (Option.some.inj hd')).2).2).1.symm
  subst this
  refine ⟨i', fun _ => id, fun n g => ?_⟩
  have T := g.traces.2 c τ l e1 hl
  have rd := (hI z i).links l (List.mem_of_getElem? hl)
  refine g.moves (s _) (g.same_rosters (s _) rfl r) rfl p (fun _ => id) rfl (fun j m u => ?_) (op _ n g)
    (g.tied_at (s _) d.traces.length (by simp [hl', g.traces.1]) (fun c' ne => ?_) (fun _ _ l m => rs l (List.mem_of_getElem? m)) fun τ' l₁ a b => ?_)
  · rcases bg j m u with u | ⟨rfl, rfl, kl⟩
    · exact hsub (g.began j m u)
    · exact T.seat ▸ hin (by rw [T.seat, T.parts]; exact (keeps_of rd bt).2 kl)
  · exact ⟨append_ne ne, hl' ▸ append_ne (g.traces.1 ▸ ne)⟩
  · rw [hl', g.traces.1] at b
    simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at a b
    subst a b
    have nz := batch_tries rd.1 (by revert bt; cases l.task <;> simp)
    have sp := T.spent
    refine ⟨T.seat.trans e3.symm, T.parts.trans e4.symm, e5 ▸ sp.mono (s _) rfl rfl rfl rfl rfl fun _ => rfl, T.own, fun u => (nz (e5 ▸ u)).elim,
      fun u => (nz (e5 ▸ u)).elim, fun u => ?_, fun u => ?_, T.rooted⟩
    all_goals revert bt sp; cases l.task <;> simp [Spent, u]
theorem wave_keeps (c data) : Wp k o h (act k (.sign c data)) d z fun _ d' z' => I z' ∧ Keeps k o h d z d' z' := by
  simp only [act, wp_bind, wp_get]
  split
  swap; · exact wp_failure.2 ⟨i, keeps_refl⟩
  rename_i τ a b m x e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only [wp_bind, wp_need, wp_ite, wp_set, wp_pass, wp_modify, wp_pure, id]
  refine ⟨fun ⟨_, nj, ap⟩ => ⟨fun kp => ?_, fun kp => ?_⟩, fun _ => ⟨i, keeps_refl⟩⟩
  · have W := wave_tail hI hs i e1 e2 nj (fun _ => List.mem_cons_of_mem _)
      (fun x m => (List.mem_cons.1 m).elim (fun e => .inr ⟨e, kp⟩) .inl) ap (fun _ => List.mem_cons_self)
    rintro (_ | y) z' mk
    exacts [W.1 z' mk, W.2 y z' mk]
  · have W := wave_tail hI hs i (O := d.opened) e1 e2 nj (fun _ => id) (fun x m => .inl m) ap (fun u => (kp u).elim)
    rintro (_ | y) z' mk
    exacts [W.1 z' mk, W.2 y z' mk]
end MoulinHelped.Approvals
