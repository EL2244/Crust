import MoulinUnaided.Proof.Box.KeepRunBase
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {r : ℕ} {j : Party G} {u : Run G}

theorem Duo.Facts.waved_new (F : D.Facts O) {P key} (e : D.1.s.runs[r]? = some (.batch P key)) {b : Request G} {ts m L met}
    (seat : b.party = j) (run : b.run = r) (start : b.start = .request ts m :: L) (seen : b.seen = .request ts m :: L)
    (count : met = D.1.s.met + if lead P = some j then #ts else 0) (cap : met ≤ G.N)
    (free : ∀ p ∈ (D.1.s.place r j).stage.pool, ∀ i, (p.attempts i).isSome → i ∉ ts)
    (apart : lead P = some j → ∀ a ∈ D.1.s.requests, a.run = r → D.1.s.Leads r a.party → Disjoint a.took ts)
    (waved : lead P = some j → D.Waved O b key (D.known O 0 r (.batch P key))) :
    (D.set { D.1.s with requests := D.1.s.requests ++ [b], tags := (j, r, .request ts m :: L, none) :: D.1.s.tags, met := met }).Facts O := by
  set D' := D.set _
  have g : D.Grows D' := ⟨le_rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, List.subset_cons_self _ _,
    List.Subset.refl _⟩
  have took : b.took = ts := by simp only [Request.took, start]
  have split {a} (ha : a ∈ D'.1.s.requests) : a ∈ D.1.s.requests ∨ a = b := (List.mem_append.1 ha).imp_right List.mem_singleton.1
  subst seat run
  refine F.of_waves g rfl rfl rfl rfl rfl rfl rfl rfl cap (fun t ht => ?_) (fun k hk => ?_) (fun r' P' key' j' e' l p hp => ?_)
    (fun a ha => ?_) (fun a ha P' key' e' l => ?_) ?_ (fun of k hk mu hm => ?_) fun a ha => ?_
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact .inr ⟨lt_runs e, ⟨ts, m, List.mem_cons_self⟩, rfl, nofun⟩
    · exact .inl ht
  · obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := F.keys k hk
    refine ⟨y1, y2, y3, y4, y5, y6, ?_⟩
    have : D'.1.s.hidden = D.1.s.hidden + if D.1.s.Leads b.run b.party ∧ b.out2.isSome then #b.took else 0 := by
      simp only [State.hidden, D', List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rfl
    rw [this, took, show D'.1.s.met = _ from count, State.leads_iff e]
    split_ifs with c c'
    · omega
    · exact absurd c.1 c'
    · omega
    · omega
  · refine (F.pooled r' P' key' j' e' l p hp).congr (fun _ _ => ⟨id, rfl⟩) fun a ha e2 l' => ?_
    rcases split ha with ha | rfl
    · exact .inr ⟨a, ha, e2, l', rfl⟩
    · subst e2
      cases State.Leads.unique (s := D.1.s) l' ⟨_, e', l⟩
      exact .inl (took ▸ free p hp)
  · rcases split ha with ha | rfl
    exacts [F.started a ha, ⟨P, key, e⟩]
  · rcases split ha with ha | rfl
    · exact (F.waved a ha P' key' e' l).grows g (lt_runs e') (F.has e').lt fun _ _ => ⟨rfl, rfl⟩
    · cases e.symm.trans e'
      exact (waved l).grows g (lt_runs e') (F.has e').lt fun _ _ => ⟨rfl, rfl⟩
  · refine List.pairwise_append.2 ⟨F.apart, List.pairwise_singleton .., fun a ha _ hb e' l l' => ?_⟩
    cases List.mem_singleton.1 hb
    exact took ▸ apart ((State.leads_iff e).1 l') a ha e' (e' ▸ l)
  · obtain ⟨a, ha, y, z⟩ := F.signed of k hk mu hm
    exact ⟨a, List.mem_append_left _ ha, g.signs y, z⟩
  · rcases split ha with ha | rfl
    exacts [F.wavy a ha, ⟨ts, m, seen ▸ List.mem_cons_self⟩]

theorem Duo.Facts.begin (F : D.Facts O) {P key} (e : D.1.s.runs[r]? = some (.batch P key)) {L d dw pool}
    (hb : D.1.s.place r j = ⟨L, .serving d dw pool⟩) (ts m) :
    D.Kept O (D.1.s.begin r j (.batch P key) key L d dw pool ts m) := by
  unfold State.begin
  refine Duo.kept_if fun c => ?_
  have was (l : lead P = some j) : D.Pooled O r key pool := F.pooled r P key j e l pool (by rw [hb]; rfl)
  obtain ⟨sig, S⟩ := F.sound
  let rest : Pool := { pool with attempts := fun i => if i ∈ ts then none else pool.attempts i }
  have T := D.still_wrote r j ⟨L, .serving d dw rest⟩ [] [] []
  have F' : (D.set (D.1.s.put r j ⟨L, .serving d dw rest⟩)).Facts O := by
    refine F.of_member T e (x := none) rfl (fun _ => .inl) (fun _ => .inl) rfl (fun _ _ _ l z => ?_) ?_ (by simp [hb])
      (by simpa [hb] using F.plain r j) nofun (fun _ => nofun) (fun d dw b l n z => F.guessed r j d dw b _ e l n (by rwa [hb]))
      ⟨sig, S.step F T rfl (fun _ => .inl) nofun⟩
    · cases z; exact F.serving r j d dw pool ⟨_, e, l⟩ (by rw [hb])
    · rintro _ _ ⟨⟩ l _ ⟨⟩
      refine ⟨(was l).A, fun i t ht => (was l).tries i t ?_⟩
      dsimp only [rest] at ht
      split_ifs at ht <;> first | exact ht | cases ht
  refine Duo.kept_then (fixed_digest ..) (Duo.kept_some
    (F'.waved_new e rfl rfl rfl rfl rfl c.2.2 (fun p hp i hi hi' => ?_) (fun l a ha e' l' => ?_) fun l => ?_))
  · simp only [State.put_member] at hp
    cases hp
    simp [rest, hi'] at hi
  · refine disjoint_right.2 fun i hi => ?_
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (c.2.1 i hi)
    exact ((was l).tries i t ht).2.2.2 a ha e' l'
  · have made (i) (hi : i ∈ ts) : D.At key.of r i .made :=
      let ⟨t, ht⟩ := Option.isSome_iff_exists.1 (c.2.1 i hi); ((was l).tries i t ht).1
    have took (i) : (if i ∈ ts then pool.attempts i else none).isSome ↔ i ∈ ts := by
      split_ifs with hi <;> simp [hi, c.2.1]
    refine ⟨⟨L, rfl⟩, (was l).A, F.serving r j d dw pool ⟨_, e, l⟩ (by rw [hb]), by dsimp only, fun i hi => ⟨_, made i hi⟩, ?_,
      nofun, nofun, ?_, nofun, nofun, nofun, nofun⟩
    · rintro _ ⟨⟩ i
      exact ⟨by rw [Option.isSome_map]; exact took i, made i⟩
    · rintro _ ⟨⟩
      refine ⟨rfl, rfl, fun i => ⟨took i, fun t ht => ?_⟩⟩
      beta_reduce at ht
      split_ifs at ht <;> first | exact ⟨((was l).tries i t ht).2.1, ((was l).tries i t ht).2.2.1⟩ | cases ht

theorem Duo.Facts.follow (F : D.Facts O) (e : D.1.s.runs[r]? = some u) (L : Seen G) : D.Kept O (D.1.s.follow r j u L) := by
  obtain ⟨sig, S⟩ := F.sound
  have shape := F.shaped r u e j
  have ran := F.runs r u e
  have other (l : lead u.parties = some j) := F.seated r j ⟨u, e, l⟩
  unfold State.follow
  split
  · next l yq c y yq' d dw a st =>
    refine Duo.kept_if fun t => ?_
    simp only [PartyRun.Shaped, st] at shape other
    obtain ⟨h, hl⟩ := Option.isSome_iff_exists.1 ran.lead
    obtain ⟨P, key, ρ, id, rfl⟩ := is_hand shape.1
    have w : omegaOf y = (D.1.told r).ω := F.weights h r P key ρ id _ _ _ _ _ _ e hl (t h (lead_mem hl))
    have T := D.still_wrote r j ⟨[.opens l yq, .coms c, .opened y yq', .sums d dw a],
      .listed (O (.tie id (omegaOf y))) d (shifted a.1 d.v.s.1)⟩ [] [] []
    exact Duo.kept_some (F.of_member T e (x := none) rfl (fun _ => .inl) (fun _ => .inl) ⟨rfl, by rw [w], rfl⟩ nofun nofun
      (by simp [shape.2]) (by simp) (fun _ _ _ _ _ _ _ _ _ _ _ z => by cases z; exact w) (fun l => (other l trivial).elim)
      (fun _ _ _ l => (other l trivial).elim) ⟨sig, S.step F T rfl (fun _ => .inl) nofun⟩)
  · next l yq c y yq' old g d dq P key ρ id st =>
    refine Duo.kept_ite fun ⟨c1, _, _⟩ => ?_
    simp only [PartyRun.Shaped, st] at shape other
    have has := (ran.hand P key ρ id rfl).1
    have T := D.still_wrote r j ⟨.opens l yq :: .coms c :: .opened y yq' :: old,
      .stored { key with run := r, home := ρ, d := d, dq := dq }⟩ [(j, r, .opens l yq :: .coms c :: .opened y yq' :: old, none)]
      [(j, { key with run := r, home := ρ, d := d, dq := dq })] []
    refine F.of_member T e (x := none) rfl (fun _ ht => (List.mem_cons.1 ht).symm) (fun _ hy => ?_) trivial nofun nofun
      (by simp [c1]; omega) (by simpa [c1] using F.plain r j) (fun _ _ _ _ _ _ _ _ _ _ _ z => ?_) (fun l => (other l trivial).elim)
      (fun _ _ _ l => (other l trivial).elim)
      ⟨sig, S.step F T rfl (fun _ ht => (List.mem_cons.1 ht).symm.imp_right fun z => by rw [z]) nofun⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [.inr ⟨has.lt, has.live, ⟨_, e, trivial, rfl, rfl⟩, has.shown⟩, .inl hy]
    · have := congrArg List.length z
      simp [c1, shape.2.2] at this
  · exact Duo.kept_none

theorem Then.Fits.took {t g} {k : Then G} {L} (f : k.Fits t g u L) (yq) : (k.took yq).Fits t g u L ∧
    ∀ y σ, (Stage.coms y σ (k.took yq)).pool = none := by
  rcases f.cases with ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩ <;> exact ⟨f, fun _ _ => rfl⟩
theorem Duo.Facts.step (F : D.Facts O) (e : D.1.s.runs[r]? = some u) {L st} (hb : D.1.s.place r j = ⟨L, st⟩) (x : Item G)
    (noted : ∀ d dw a, x = .sums d dw a → lead u.parties = some j →
      (∃ key pool, st = .entered key pool) ∨ (∃ key move, st = .resharing key move) → (u.of, guess (d - (D.1.told r).d)) ∈ D.1.found)
    (miss : ∀ l y σ k, x = .coms l → st = .coms y σ k → D.1.s.Tagged u.parties r L → ∃ sig, D.Sound O sig ∧
      (lead u.parties = some j → (D.known O 0 r u).Holds u L ∨
        σ + ∑ i ∈ (u.parties \ G.C).erase j, sig i r L + ∑ i ∈ u.parties ∩ G.C, l i ≠ 0)) :
    D.Kept O (D.1.s.step r j u x) := by
  have shape := F.shaped r u e j
  unfold State.step
  simp only [hb] at shape ⊢
  split
  · obtain ⟨gen, rfl⟩ := shape
    obtain ⟨of, ρ, id, rfl⟩ := is_gen gen
    refine Duo.kept_some (F.push e hb (o := none) (ts := []) (rs := []) (ps := []) nofun nofun nofun ⟨rfl, ?_⟩ nofun nofun nofun
      nofun (fun _ _ _ _ _ _ n => (n rfl).elim) (.inl rfl))
    rintro (_ | _) <;> simp [omegaLines, Then.Opens]
  · obtain ⟨batch, rfl⟩ := shape
    obtain ⟨P, key, rfl⟩ := is_batch batch
    exact Duo.kept_some (F.push e hb (o := none) (ts := [_]) (rs := []) (ps := []) (fun _ => List.mem_singleton.1) nofun nofun
      (.inl ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩) nofun (fun _ h => h) nofun nofun
      (fun _ _ _ _ z l _ => noted _ _ _ z l (.inl ⟨_, _, rfl⟩)) (.inl rfl))
  · obtain ⟨hand, rfl⟩ := shape
    obtain ⟨P, key, ρ, id, rfl⟩ := is_hand hand
    refine Duo.kept_some (F.push e hb (o := none) (ts := []) (rs := []) (ps := []) nofun nofun nofun ⟨⟨rfl, rfl⟩, ?_⟩ nofun nofun
      nofun nofun (fun _ _ _ _ z l _ => noted _ _ _ z l (.inr ⟨_, _, rfl⟩)) (.inl rfl))
    rintro (_ | _) <;> simp [omegaLines, Then.Opens]
  · exact Duo.kept_some (F.push e hb (o := none) (ts := [_]) (rs := []) (ps := []) (fun _ => List.mem_singleton.1) nofun nofun
      (.inr ⟨_, _, rfl, (shape.1.took _).1⟩) nofun (by rw [(shape.1.took _).2]; nofun) nofun nofun nofun (.inl rfl))
  · next l y σ k =>
    refine Duo.kept_ite fun t => ?_
    obtain ⟨sig, S, miss⟩ := miss _ _ _ _ rfl rfl t
    exact F.push e hb (o := some σ) (ts := [_]) (rs := []) (ps := []) (fun _ => List.mem_singleton.1) nofun nofun ⟨L, rfl, shape⟩
      nofun (by cases k <;> exact fun _ h => h) nofun nofun nofun
      (.inr ⟨sig, S.opening F (D.still_wrote ..) e hb t rfl (fun _ ht => (List.mem_cons.1 ht).symm) miss⟩)
  · obtain ⟨L, rfl, fits⟩ := shape
    exact Duo.kept_if fun c => F.after e hb fits (F.vouches e c.1 c.2.1 c.2.2)
  · exact Duo.kept_ite fun _ => F.push e hb (o := none) (ts := []) (rs := []) (ps := [_]) nofun nofun nofun trivial nofun nofun
      nofun nofun nofun (.inl rfl)
  · exact F.begin e hb _ _
  · next κ key pool =>
    obtain ⟨sig, S⟩ := F.sound
    obtain rfl : L = [] := shape.2
    have T := D.still_wrote r j ⟨[], .entered key { pool with ks := pool.ks + κ }⟩ [] [] []
    refine Duo.kept_some (F.of_member T e (x := none) rfl (fun _ => .inl) (fun _ => .inl) shape nofun ?_ (by simp [hb])
      nofun nofun (fun _ => nofun) nofun
      ⟨sig, S.step F T rfl (fun _ => .inl) nofun⟩)
    rintro P key' rfl l _ ⟨⟩
    have was := F.pooled r P key' j e l pool (by rw [hb]; rfl)
    exact ⟨was.A, was.tries⟩
  · exact Duo.kept_none
end MoulinUnaided.Box
