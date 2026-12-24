import ExactSeeds.SlotBatch.Proof.Joined.RelabelHost
import ExactSeeds.SlotBatch.Proof.Joined.RelabelCore
import ExactSeeds.SlotBatch.Proof.Joined.Plan
/-! # Hidden masks and blinds under last digests in place of names -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns SlotRuns.Engine
open scoped ENNReal
namespace Label

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
variable {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair} {streams streams' : J.State → G.H → G.Streams} {st : J.State}

/-- Each ask keeps the books in step with the functionality. -/
theorem host_good (x : J.Calls) (t : Low J h) (c : Good C st (func t.2)) : Post (host H C a s streams x st) t
    fun y t' => Good C y.2 (func t'.2) ∧ Grows (func t.2) (func t'.2) := by
  have no {y : J.Answer} : Post (pure (y, st) : J.Code (J.Answer × J.State)) t
      fun y t' => Good C y.2 (func t'.2) ∧ Grows (func t.2) (func t'.2) := post_pure ⟨c, .refl _⟩
  have quiet (z) (n : ∀ i, z ≠ .draw i) (t : Low J h) (c : Good C st (func t.2)) :
      Post (engine z) t fun _ t' => Good C st (func t'.2) ∧ Grows (func t.2) (func t'.2) :=
    (post_engine (leaves_and (watch_grows t.2 z) (watch_count t.2 z n))).mono fun _ _ q => ⟨c.grow q.1 q.2, q.1⟩
  have act {i x} (p : Plain (Found (st.party i).books) (st.party i).mem i x) : Post (acts H C a s streams st i x) t
      fun y t' => Good C y.2 (func t'.2) ∧ Grows (func t.2) (func t'.2) :=
    (post_still (still_acts x) (acts_good c p)).mono fun _ _ q => by rw [q.2]; exact ⟨q.1, .refl _⟩
  have wait {i b} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).mind.joined b = some true →
      (st.party i).books[b]? = some B → Post (k B) t fun y t' => Good C y.2 (func t'.2) ∧ Grows (func t.2) (func t'.2)) :
      Post (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st))
        t fun y t' => Good C y.2 (func t'.2) ∧ Grows (func t.2) (func t'.2) := by
    split_ifs with w
    · rcases e : (st.party i).books[b]? with _ | B
      exacts [no, hk B w e]
    · exact no
  have stop {i b B} (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) {t' : Low J h}
      (q : Good C st (func t'.2) ∧ Grows (func t.2) (func t'.2)) {out} (o : ∀ o, out = some o → ∃ y, First (func t'.2) B.rid (o.digest, y)) :
      Post (ends H C a s st i b B out) t' fun y t' => Good C y.2 (func t'.2) ∧ Grows (func t.2) (func t'.2) :=
    (ends_good q.1 w e o t').mono fun _ _ p => by rw [p.2]; exact ⟨p.1, q.2⟩
  rcases x with (z | z) | x
  · exact post_map (quiet _ (by intro _ e; cases e) t c)
  · exact post_map ((post_still (P := fun _ => True) (Prog.Calls.call_zero rfl _) (leaves_all (fun _ => trivial) _)).mono
      fun _ _ q => by rw [q.2]; exact ⟨c, .refl _⟩)
  cases x <;> simp only [host]
  case fix =>
    split_ifs
    · exact post_map ((quiet _ (by intro _ e; cases e) t c).mono fun _ _ q => ⟨⟨q.1.apart, q.1.fine⟩, q.2⟩)
    · exact no
  case draw i =>
    refine post_seq (post_engine (leaves_and (watch_grows t.2 _) (watch_draw t.2 (J.holder i)))) fun y t' q => ?_
    rcases y with _ | g
    · exact post_pure ⟨c.grow q.1 q.2, q.1⟩
    · have e : (func t'.2).count = update (func t.2).count (J.holder i) ((func t.2).count (J.holder i) + 1) := q.2
      refine post_pure ⟨⟨q.1.apart c.apart, fun j => ?_⟩, q.1⟩
      by_cases p : j = i
      · subst p
        have k := c.fine j
        simp only [State.put, update_self]
        exact ⟨by rw [e, update_self, k.salts], fun B m => q.1.owns _ _ _ (k.owns B m),
          fun B m o p => (k.passed B m o p).imp fun _ => q.1.first _ _, k.waits, k.tags⟩
      · simp only [State.put, update_of_ne p]
        exact (c.fine j).grow q.1 (by rw [e, update_of_ne (J.holder.injective.ne p)])
  case start i x =>
    rcases J.request x _ _ with _ | r
    · exact no
    refine post_seq (post_still (still_rules ..) (rules_join H C a s i _ _ _)) fun y t' q => ?_
    obtain ⟨T, w⟩ := t
    obtain ⟨T', w'⟩ := t'
    obtain ⟨k, rfl : w' = w⟩ := q
    split
    swap
    · exact post_pure ⟨c, .refl _⟩
    refine post_seq (post_engine (leaves_and (leaves_and (watch_grows w' _) (watch_count w' _ fun _ => nofun))
      (watch_start w' (J.holder i) x ()))) fun z t'' q => ?_
    have c' := c.grow q.1.1 q.1.2
    rcases z with _ | ⟨rid, m⟩
    · exact post_pure ⟨c', q.1.1⟩
    have p := c'.fine i
    refine post_pure ⟨c'.put ⟨p.salts, fun B e => ?_, fun B e => ?_, fun b e => ?_, fun b u e n l => ?_⟩, q.1.1⟩
    · rcases List.mem_append.1 e with e | e
      · exact p.owns B e
      · obtain rfl := List.mem_singleton.1 e
        exact (c.fine i).salts ▸ q.2 rid m rfl
    · rcases List.mem_append.1 e with e | e
      · exact p.passed B e
      · obtain rfl := List.mem_singleton.1 e
        nofun
    · refine ⟨k.2 rfl, ?_⟩
      rcases k.1 b e with rfl | e
      · exact ⟨_, List.getElem?_concat_length, rfl⟩
      · obtain ⟨-, B, e, n⟩ := p.waits b e
        exact ⟨B, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e], n⟩
    · obtain ⟨B, m, g⟩ := p.tags b u e n l
      exact ⟨B, List.mem_append_left _ m, g⟩
  case join i b y | round i b y =>
    refine wait fun B w e => post_seq (quiet _ (by intro _ e; cases e) t c) fun m t' q => ?_
    split
    exacts [stop w e q nofun, post_pure q]
  case verdict i b y =>
    refine wait fun B w e => post_seq (quiet _ (by intro _ e; cases e) t c) fun _ t' q => ?_
    refine post_seq (post_engine (leaves_and (leaves_and (watch_grows t'.2 _) (watch_count t'.2 _ fun _ => nofun))
      (watch_result t'.2 (J.holder i) B.run))) fun out t'' p => stop w e ⟨q.1.grow p.1.1 p.1.2, q.2.trans p.1.1⟩ fun o k => ?_
    exact (((q.1.fine i).owns B (List.mem_of_getElem? e)).passed (p.2 o k)).imp fun _ => p.1.1.first _ _
  case fail i b => exact wait fun B w e => stop w e ⟨c, .refl _⟩ nofun
  case run i r =>
    rcases e : own (st.party i).books r with _ | x
    · exact no
    · simp only [Option.elim]
      split_ifs
      exacts [act ⟨rfl, own_found e⟩, no]
  case closeAttempt i x | drop i k x =>
    rcases item (st.party i).books x with _ | x
    exacts [no, act trivial]
  case approve => exact act trivial
  all_goals exact act rfl

/-- Streams that agree on the attempts of passed batches give the same acts. -/
theorem host_congr {f : J.E.Func} (c : Good C st f) (n : ∀ i u, Found (st.party i).books u → Near u (streams st i) (streams' st i))
    (x : J.Calls) : host H C a s streams x st = host H C a s streams' x st := by
  have act {i x} (p : Plain (Found (st.party i).books) (st.party i).mem i x) :
      acts H C a s streams st i x = acts H C a s streams' st i x := by
    have e : Alike (Found (st.party i).books) (side H C a s streams st i) (side H C a s streams' st i) :=
      ⟨rfl, fun _ _ u _ o => by simp only [side, (n i u o).mac], fun _ _ u _ _ o => by simp only [side, (n i u o).mac],
        fun _ _ u _ _ o => by simp only [side, (n i u o).toward], fun _ _ u _ _ o => by simp only [side, (n i u o).message]⟩
    unfold acts
    dsimp only
    rw [front_congr _ _ _ _ (found_stable _) e (c.fine i).tags p]
  have opt {β : Type} (o : Option β) {k k' : β → J.Code (J.Answer × J.State)} (e : ∀ b, o = some b → k b = k' b) :
      o.elim (pure (.refused, st)) k = o.elim (pure (.refused, st)) k' := by
    cases o
    exacts [rfl, e _ rfl]
  rcases x with (z | z) | x
  · rfl
  · rfl
  cases x with
  | run i r => exact opt _ fun x e => if_congr Iff.rfl (act (x := .start i x r.plan) ⟨rfl, own_found e⟩) rfl
  | closeAttempt i x => exact opt _ fun x _ => act (x := .plain (.closeAttempt i x)) trivial
  | drop i k x => exact opt _ fun x _ => act (x := .plain (.drop i k x)) trivial
  | approve i m => exact act (x := .plain (.approve i m)) trivial
  | approved i n y => exact act (x := .approved i n y) rfl
  | reply i n e y => exact act (x := .reply i n e y) rfl
  | closeRun i n => exact act (x := .plain (.closeRun i n)) rfl
  | restart i => exact act (x := .plain (.restart i)) rfl
  | _ => rfl

variable (G) in
/-- The masks and blinds of `C⁺` under one label of a batch. -/
abbrev Cell := (ZMod (2 ^ 16) → G.One) × (ZMod (2 ^ 16) → Fin 3 → G.H → G.Blinds)
instance : Fintype (Cell G) := inferInstance
/-- The streams `t` with the masks and blinds of `C⁺` from `M`. -/
def patch (t : G.Streams) (M : G.Dg → Cell G) : G.Streams :=
  { t with
    mask := fun x U => if U = G.plus then (M x.1).1 x.2 else t.mask x U
    blind := fun x U => if U = G.plus then (M x.1).2 x.2 else t.blind x U }
theorem mean_patch (g : G.Streams → ℝ≥0∞) :
    mean (unif G.Streams) g = mean (unif G.Streams) fun t => mean (unif (G.Dg → Cell G)) fun M => g (patch t M) := by
  let e : G.Streams × (G.Dg → Cell G) ≃ G.Streams × (G.Dg → Cell G) := Involutive.toPerm
    (fun x => (patch x.1 x.2, fun d => (fun k => x.1.mask (d, k) G.plus, fun k => x.1.blind (d, k) G.plus))) fun ⟨t, M⟩ => by
      refine Prod.ext ?_ (by simp [patch])
      obtain ⟨m, b, _, _, _, _⟩ := t
      simp only [patch, Streams.mk.injEq, and_true]
      constructor <;> funext x U <;> split_ifs with q <;> simp [q]
  calc _ = mean (unif (G.Streams × (G.Dg → Cell G))) fun x => g x.1 := by simp only [mean_unif_prod, mean_const]
    _ = mean (unif (G.Streams × (G.Dg → Cell G))) fun x => g (e x).1 := (mean_unif_equiv e fun x => g x.1).symm
    _ = _ := mean_unif_prod fun x => g (e x).1

/-- The name of a batch and its last digest, as labels. -/
def Link (f : J.E.Func) (x y : G.Dg) : Prop := ∃ rid p, First f rid p ∧ x = J.digest rid ∧ y = J.digest p.1
theorem near_patch {f : J.E.Func} (c : Good C st f) (t : G.Streams) {M M' : G.Dg → Cell G} (e : ∀ x y, Link f x y → M x = M' y) (i u)
    (o : Found (st.party i).books u) : Near u (reads C (patch t M) st i) (moved C (patch t M') st i) := by
  have cell (n) (l : n < u.req.attempts.length) : M (((byDigest (st.party i).books (u.seen n).tag.1).bind
      ((st.party i).books[·]?)).elim (u.seen n).tag.1 (J.digest ·.rid)) = M' (u.seen n).tag.1 := by
    obtain ⟨B, m, g⟩ := o n l
    rcases q : byDigest (st.party i).books (u.seen n).tag.1 with _ | b
    · simpa [g] using List.findIdx?_eq_none_iff.1 q B m
    obtain ⟨B', m', g'⟩ := byDigest_some q
    obtain ⟨out, k, d⟩ := Option.map_eq_some_iff.1 g'
    obtain ⟨y, p⟩ := (c.fine i).passed B' (List.mem_of_getElem? m') out k
    rw [Option.bind_some, m']
    exact e _ _ ⟨_, _, p, rfl, d.symm⟩
  refine ⟨?_, ?_, ?_, ?_, fun n l => ?_, fun n l => ?_⟩
  any_goals rcases q : st.known with _ | k <;> simp only [reads, moved, labelled, Streams.mix, q, Option.elim, patch]
  all_goals
    funext U
    have := cell n l
    simp only [Option.elim] at this
    split_ifs <;> simp only [this]

theorem relabels (t : G.Streams) : Relabels (fun M => under (low J h) (host H C a s (reads C (patch t M))))
    (fun M => under (low J h) (host H C a s (moved C (patch t M)))) (fun u => Good C u.1 (func u.2.2))
    fun u => Link (func u.2.2) where
  one u c := ⟨fun _ _ _ ⟨r, p, f, e, q⟩ ⟨r', p', f', e', q'⟩ => by
      obtain rfl := J.digest.injective (e.symm.trans e')
      rw [q, q', f.unique f'], fun _ _ _ ⟨r, p, f, e, q⟩ ⟨r', p', f', e', q'⟩ => by
      rw [e, e', c.apart.names _ _ _ _ f f' (J.digest.injective (q.symm.trans q'))]⟩
  keeps M x u c r hr := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have := host_good x u.2 c y hy
    exact ⟨this.1, fun _ _ ⟨r, p, f, e⟩ => ⟨r, p, this.2.first _ _ f, e⟩⟩
  same M M' x u c e := by simp only [under, host_congr c (near_patch c t e) x]
end Label

open Label in
theorem relabel : Relabel := by
  intro H Γ G J h C a s α B F
  have whole (streams : J.State → G.H → G.Streams) : mean (ran J h (plays H C a s streams B)) F =
      mean (lawWith (under (low J h) (host H C a s streams)) B (State.start J, fun _ => none, first J h))
        fun r => F ((r.1, r.2.1), r.2.2.2) := by
    exact (mean_lawWith_map (watched J h).answer F _ _ _).trans ((mean_lawWith_serve (watched J h).answer _ _ _ _ _).trans
      (mean_lawWith_serve (low J h) _ B _ _ _))
  simp only [whole]
  rw [mean_patch, mean_patch fun hid => mean (lawWith (under (low J h) (host H C a s (moved C hid))) B _) _]
  refine congrArg _ (funext fun t => (relabels t).run _ B ⟨first_apart, fun i => ⟨rfl, nofun, nofun, nofun, nofun⟩⟩ ?_)
  rintro _ _ ⟨_, _, ⟨_, e, _⟩, _⟩
  cases e
end ExactSeeds.SlotBatch.Joined.Proof
