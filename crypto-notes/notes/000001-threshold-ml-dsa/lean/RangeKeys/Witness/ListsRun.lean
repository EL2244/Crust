import RangeKeys.Witness.Lists
import RangeKeys.Proof.Reaches
/-! # A run on a list, and its positive chance -/
noncomputable section
namespace RangeKeys.Lists.Run
open Common ShortLived Classical Finset Function Witness Progress
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {α β : Type} {g : Fixed G X} {a : Rho × Mat} {κ : Fin G.U}
  {L : Listing Y} {sk : Fin Y.n → G.Γ.SK}

abbrev Actor (Y : Pool G) (X : Full.Dealing G) := Prog (Move Y X) Move.Reply
/-- The run of a program under fixed functions. -/
def sem (g : Fixed G X) (a : Rho × Mat) (sk : Fin Y.n → G.Γ.SK) (p : Actor Y X α) (s : State Y) : PMF (α × State Y) :=
  fixed g ((p.serve (host a) s).via (below sk))
theorem sem_bind (p : Actor Y X α) (f : α → Actor Y X β) (s) :
    sem g a sk (p >>= f) s = (sem g a sk p s).bind fun r => sem g a sk (f r.1) r.2 := by
  simp only [sem, serve_seq, Common.via_bind, Witness.fixed_bind]
theorem sem_then {p : Actor Y X α} {s x s'} (e : sem g a sk p s = .pure (x, s')) (f : α → Actor Y X β) :
    sem g a sk (p >>= f) s = sem g a sk (f x) s' := by rw [sem_bind, e, PMF.pure_bind]
theorem up_below (p : Full.Code G X α) : (up (Y := Y) p).via (below sk) = p := by
  rw [up, Common.via_via]
  refine Eq.trans (congrArg p.via (funext fun z => Common.via_call ..)) (via_self p)
theorem fixed_onH (p : P α) : fixed g (onH p) = fixed (fun x => g (.h x)) p := fixed_via g (fun _ => rfl) p
theorem fixed_seen (p : O L.on α) : fixed g ((p.via Full.route).via (common L)) = fixed (seen g L) p := by
  rw [Common.via_via]
  exact fixed_via g (fun z => by cases z <;> rfl) p
def turn (L : Listing Y) (κ : Fin G.U) (l : Party G) (x : Ask L.on) : Actor Y X (Option (Option x.Value)) :=
  call (Move.turn L κ (.ask l x))
/-- Sends the requests of a schedule in turn. -/
def turns (L : Listing Y) (κ : Fin G.U) : List (Witness.Turn L.on) → Actor Y X Unit
  | [] => pure ()
  | t :: ts => turn L κ t.1 t.2.1 >>= fun _ => turns L κ ts
theorem sem_turn {s : State Y} (o : s.opened κ = some L) {l : Party G} {x : Ask L.on} (hl : l ∉ L.bad) {r st}
    (h : Gives (seen g L) ((act (s.steps L).1 κ l a x).via (real a.2)) (r, st)) :
    sem g a sk (turn L κ l x) s = .pure (some r, s.after (X := X) L κ (.ask l x) (st, (s.steps L).2)) := by
  have e : ((RangeKeys.host (G := L.on) a (.ask κ l x) (s.steps L).1).via (RangeKeys.below a.2 fun _ => ())) =
      (act (s.steps L).1 κ l a x).via (real a.2) := by
    rw [RangeKeys.host, if_neg hl, Common.via_via]
    exact congrArg (Prog.via · _) (funext fun y => Common.via_call ..)
  rw [sem, turn, serve_call, host, if_pos o, Common.via_map, up_below, Hop.fixed_map, Full.host, Common.via_map, Hop.fixed_map,
    fixed_seen, e, h, PMF.pure_map, PMF.pure_map]
theorem open_holds {G : Setting} {g : Oracles G} {s s' : RangeKeys.State G} {κ l v r}
    (h : Gives g ((act s κ l a (.open v)).via (real a.2)) (some r, s')) : ∃ π q, s.HoldsRequest κ l π v q := by
  by_contra c
  have e : act s κ l a (.open v) = pure (none, s) := by
    simp only [act]; split
    · exact if_neg fun z => c ⟨_, _, z⟩
    · rfl
  have : (some r, s') ∈ (fixed g ((act s κ l a (.open v)).via (real a.2))).support := by
    rw [h]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  rw [e] at this
  cases (PMF.mem_support_pure_iff _ _).1 this
theorem sem_turns {ts st st'} (r : Runs (seen g L) a κ ts st st') {s : State Y} (o : s.opened κ = some L)
    (e : (s.steps L).1 = st) : ∃ s', (∀ sk, sem g a sk (turns (X := X) L κ ts) s = .pure ((), s')) ∧ (s'.steps L).1 = st' ∧
      s.passed ⊆ s'.passed ∧ ∀ t ∈ ts, ∀ v, t.2.1 = .open v → (κ, v) ∈ s'.passed := by
  induction r generalizing s with
  | nil st => exact ⟨s, fun _ => rfl, e, subset_rfl, fun _ h => by cases h⟩
  | @cons l x y rest s₀ s₁ s₂ hl h1 _ ih =>
    subst e
    obtain ⟨s', a1, a2, a3, a4⟩ := ih (s := s.after (X := X) L κ (.ask l x) (s₁, (s.steps L).2)) o
      (by simp only [State.after, update_self])
    refine ⟨s', fun sk => (sem_then (sem_turn o hl h1) _).trans (a1 sk), a2, Set.subset_union_left.trans a3, fun t ht v c => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · obtain rfl : x = .open v := c
      exact a3 (.inr ⟨rfl, rfl, hl, open_holds h1⟩)
    · exact a4 t ht v c
theorem turns_calls (terms : Bytes) (ts) : (turns (X := X) L κ ts).Calls (Move.opensOn terms) 0 := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨le_rfl, fun _ => ih⟩
theorem signs_calls (terms : Bytes) {n : ℕ} (who : Fin n → Fin Y.n) (m : Bytes) :
    (each n fun i => (call (Move.sign (who i) m) : Actor Y X _)).Calls (Move.opensOn terms) 0 := by
  exact Prog.Calls.each (a := 0) fun _ => Prog.Calls.call_zero rfl 0
theorem sem_signs (well : SignsUnder G fun x => g (.h x)) {k : Fin Y.n → G.Γ.PK × G.Γ.SK}
    (hk : ∀ j, k j ∈ (fixed (fun x => g (.h x)) G.Γ.keygen).support) {n : ℕ} (who : Fin n → Fin Y.n) (m : Bytes) {s : State Y}
    (may : ∀ i, s.MaySign (who i) m) :
    ∀ r ∈ (sem g a (fun j => (k j).2) (each n fun i => (call (Move.sign (who i) m) : Actor Y X _)) s).support, r.2 = s ∧
      ∀ i, ∃ σ, r.1 i = some σ ∧ fixed (fun x => g (.h x)) (G.Γ.verify (k (who i)).1 m σ) = .pure True := by
  induction n with
  | zero => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro r hr
    rw [each_succ, sem_bind] at hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [sem, serve_call, host, if_pos (may 0), Common.via_map, Common.via_call, Hop.fixed_map, below, fixed_onH] at hx
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    rw [sem_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e1, e2⟩ := ih (fun i => who i.succ) (fun i => may i.succ) y hy
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨e1, Fin.cases (well _ (hk _) m o ho) e2⟩
theorem passes_one {H : Bytes → Out} {pub : Fin Y.n → G.Γ.PK} {f : Forgery Y} {σ} (hL : f.L.Sound) (hs : f.sigs = [σ])
    (hA : f.pk.A = a.2) (card : ∀ i j, f.L.1 (f.who i) = some j → fixed H (G.Γ.verify (pub j) (Y.str f.L f.pk) (f.vouches i)) = .pure True)
    (sig : fixed H (accepts call 55 f.pk f.msg σ : P Prop) = .pure True) : ∀ ok ∈ (fixed H (passes a pub f)).support, ok := by
  intro ok h
  simp only [passes, hs, List.mapM_cons, List.mapM_nil, Witness.fixed_bind, sig, PMF.pure_bind, Hop.fixed_pure] at h
  obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  rw [(PMF.mem_support_pure_iff _ _).1 h]
  refine ⟨hL, fun i => ?_, fun _ => hA, List.nodup_singleton _, by simp⟩
  rw [fixed_each', PMF.mem_support_iff, each_apply] at hv
  have := prod_ne_zero_iff.1 hv i (mem_univ i)
  have e : fixed H ((f.L.1 (f.who i)).elim (pure True) fun j => G.Γ.verify (pub j) (Y.str f.L f.pk) (f.vouches i)) = .pure True := by
    cases c : f.L.1 (f.who i) with
    | none => rfl
    | some j => exact card i j c
  rw [e, ← PMF.mem_support_iff, PMF.mem_support_pure_iff] at this
  exact this ▸ trivial
theorem fit_on (h : CanOpen Y κ) : ∃ E, (Listing.on (Y := Y) (Y.named κ)).Fit E 0 := by
  obtain ⟨T, hT, hc⟩ := exists_superset_card_eq h.2.1.1 (by rw [Fintype.card_fin]; unfold Setting.f; omega)
  refine ⟨(T.orderEmbOfFin hc).toEmbedding, h.1, fun j hj => ?_, fun pk _ pk' _ e => h.2.2.2 pk pk' e, trivial,
    fun _ _ => trivial, fun _ _ _ => trivial⟩
  have : j ∈ Set.range (T.orderEmbOfFin hc) := by rw [range_orderEmbOfFin]; exact hT hj
  exact this
theorem sig_some {H} (well : SignsUnder G H) : Nonempty G.Γ.Sig :=
  let ⟨k, hk⟩ := (fixed H G.Γ.keygen).support_nonempty
  let ⟨o, ho⟩ := (fixed H (G.Γ.sign k.2 [])).support_nonempty
  let ⟨σ, _⟩ := well k hk [] o ho; ⟨σ⟩
attribute [local irreducible] sampleInBall PK.encode in
theorem reaches : Lists.Reaches := by
  intro G Y X κ hO L g a π v msg mu ct c g' well hk hn hon hsum hv hB s y W z h hmu hc n1 n2 n3
  obtain ⟨E, hG⟩ := fit_on hO
  obtain ⟨dealt, spare, ko, s₁, r₁, -, -, ready, -, fresh⟩ := makesKey L.on E 0 hG g' a κ π [] hk hon hsum
  obtain ⟨o, rfl⟩ := challenge_ball hc
  obtain ⟨no, zs, s₂, r₂, -, -, ready', last⟩ := answers L.on E 0 hG g' a κ π s₁ v msg mu ct _ hn ready hv hmu hc fun l hl =>
    ⟨congrFun (fresh l hl).2.1 v, congrFun (fresh l hl).2.2 v, fun j =>
      (load_le (v := v) (o := o) (congrArg (update · v _) (fresh l hl).2.2) le_rfl j).trans (room_of hB)⟩
  obtain ⟨σ₀⟩ := sig_some well
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := L.badᶜ) (n := G.D)
    (le_trans (by unfold Setting.D; show G.f + 1 ≤ 2 * G.f + 1; omega) (many_honest hG))
  let who : Fin G.D ↪ Party G := (T.orderEmbOfFin ht).toEmbedding
  have honest (i) : who i ∉ L.bad := mem_compl.1 (hT (orderEmbOfFin_mem _ ht i))
  choose id hid using fun i => Option.ne_none_iff_exists'.1 fun c : L.1 (who i) = none => honest i (mem_filter.2 ⟨mem_univ _, c⟩)
  let pk := PK.of a (image a.2 s)
  let s₀ : State Y := { (State.empty : State Y) with opened := update (fun _ => none) κ (some L) }
  have first (sk) : sem g a sk (call (Move.open κ L) : Actor Y X _) .empty = .pure ((), s₀) := by
    rw [sem, serve_call, host, State.begin, if_pos ⟨rfl, rfl, hO.2.1, by simpa [State.empty] using hO.2.2.1⟩]; rfl
  obtain ⟨ts, s₃, run, e₃, opened⟩ : ∃ ts s₃, (∀ sk, sem g a sk (turns (X := X) L κ ts) s₀ = .pure ((), s₃)) ∧
      (s₃.steps L).1 = s₂ ∧ (κ, v) ∈ s₃.passed := by
    obtain ⟨s₃, b1, b2, -, b4⟩ := sem_turns (X := X) (r₁.append r₂) (s := s₀) (by simp only [s₀, update_self]) rfl
    refine ⟨_, s₃, b1, b2, b4 ⟨who 0, .open v, no (who 0)⟩ ?_ v rfl⟩
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨who 0, mem_hs.2 (honest 0), rfl⟩)))
  have grow := (runs_le r₂).vouched
  have sig : fixed (fun x => g (.h x)) (accepts call 55 pk msg ⟨ct, z, h⟩ : P Prop) = .pure True :=
    (fixed_via g' (h := hash) (u := fun x => g (.h x)) (fun _ => rfl) (accepts call 55 pk msg ⟨ct, z, h⟩)).symm.trans
      ((signs L.on g' a κ π v msg mu ct _).2 hmu hc n1 n2 n3)
  clear r₁ r₂ n1 n2 n3 hc hmu
  clear_value h z W
  refine ⟨fun _ => call (Move.open κ L) >>= fun _ => turns L κ ts >>= fun _ =>
    (each G.D fun i => call (Move.sign (id i) (Y.str L pk))) >>= fun o =>
      pure ⟨L, pk, who, fun i => (o i).getD σ₀, msg, [⟨ct, z, h⟩]⟩, fun terms ne _ => ?_, fun e he => ?_⟩
  · exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.call_zero (by simp [Move.opensOn, ne.symm]) 0) fun _ =>
      Prog.Calls.bind (a := 0) (b := 0) (turns_calls terms ts) fun _ => Prog.Calls.bind (a := 0) (b := 0)
        (signs_calls terms id _) fun _ => trivial
  simp only [lastOf, Witness.fixed_bind] at he
  obtain ⟨k, hk, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨r, hr, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨ok, hok, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  rw [(PMF.mem_support_pure_iff _ _).1 he]
  replace hr : r ∈ (sem g a (fun j => (k j).2) _ .empty).support := hr
  rw [sem_then (first _), sem_then (run _), sem_bind] at hr
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have keys (j) : k j ∈ (fixed (fun x => g (.h x)) G.Γ.keygen).support := by
    rw [fixed_each', PMF.mem_support_iff, each_apply] at hk
    rw [← fixed_onH]; exact prod_ne_zero_iff.1 hk j (mem_univ j)
  obtain ⟨e1, e2⟩ := sem_signs well keys id _
    (fun i => .inl ⟨L, who i, hid i, by rw [e₃]; exact grow _ (fresh _ (honest i)).1⟩) x hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  have held : (κ, v) ∈ x.2.held a ⟨L, pk, who, fun i => (x.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩ := by
    rw [e1]
    refine mem_filter.2 ⟨?_, opened⟩
    show (κ, v) ∈ (s₃.steps L).1.heldOn a pk msg
    rw [e₃]
    have all : ∀ j ∉ L.bad, (s₂.proc κ j).plan = some π ∧ (s₂.proc κ j).req v = some ⟨msg, mu, _⟩ := fun j hj =>
      ⟨(ready' j hj).1, by rw [last j hj]; exact update_self ..⟩
    have hl := honest 0
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (hv.trans_le (min_le_left _ _))⟩, who 0, π, _, _,
      ⟨(all _ hl).1, (all _ hl).2, quorum_all fun j hj => ⟨(all j hj).1, _, (all j hj).2, rfl, rfl⟩⟩, rfl, (ready' _ hl).2, rfl⟩
  have fin : ok := by
    rw [fixed_onH] at hok
    refine passes_one (f := ⟨L, pk, who, fun i => (x.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩) (σ := ⟨ct, z, h⟩) hO.2.1 rfl rfl
      (fun i j c => ?_) sig ok hok
    obtain rfl : id i = j := Option.some.inj ((hid i).symm.trans c)
    obtain ⟨σ, e3, e4⟩ := e2 i
    dsimp only
    rw [e3]; exact e4
  refine ⟨fin, rfl, rfl, rfl, rfl, held, fun f => ?_⟩
  have few : #(x.2.held a ⟨L, pk, who, fun i => (x.1 i).getD σ₀, msg, [⟨ct, z, h⟩]⟩) < 1 := f
  exact few.not_ge (card_pos.2 ⟨_, held⟩)

/-! ## Positive chance -/
/-- A result under fixed functions that the distributions can give is a result under random oracles. -/
theorem mem_lazy {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (hg : ∀ z, g z ∈ (ν z).support)
    (p : Prog Z V α) (T : Tab V) (hT : ∀ z v, T z = some v → g z = v) {x : α} (hx : x ∈ (fixed g p).support) :
    x ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret a => exact hx
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b T hT h⟩
  | ask z k ih =>
    simp only [lazy]
    split
    · rename_i v hv; obtain rfl := hT z v hv; exact ih _ T hT hx
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨g z, hg z, ih _ _ (fun y v e => ?_) hx⟩
      by_cases c : y = z
      · subst c; rw [update_self] at e; exact Option.some.inj e
      · rw [update_of_ne c] at e; exact hT y v e
theorem odds_pos {E : Rho × Mat → Forgery Y → State Y → Prop} {𝒜 : Adversary Y X} (g : Fixed G X) (a : Rho × Mat)
    (h : ∀ e ∈ (fixed g (lastOf a 𝒜)).support, e.2.1 ∧ E a e.1 e.2.2) : 0 < odds passes E 𝒜 := by
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (mem_lazy _ g (fun z => by
    cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ (fun _ _ e => by cases e) ?_)) (PMF.apply_ne_top _ _)
  obtain ⟨e, he⟩ := (fixed g (lastOf a 𝒜)).support_nonempty
  have e1 : (do
      let k ← each Y.n fun _ => onH G.Γ.keygen
      let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
      let ok ← onH (passes a (fun j => (k j).1) y.1)
      pure (ok ∧ E a y.1 y.2) : Full.Code G X Prop) = (fun e => e.2.1 ∧ E a e.1 e.2.2) <$> lastOf a 𝒜 := by
    simp only [lastOf, _root_.map_bind, map_pure]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨a, PMF.mem_support_uniformOfFintype _, ?_⟩
  have : True ∈ (fixed g ((fun e => e.2.1 ∧ E a e.1 e.2.2) <$> lastOf a 𝒜)).support := by
    rw [Hop.fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨e, he, eq_true (h e he)⟩
  rw [← e1] at this
  exact this
theorem quiet_run (hQ : Quiet Y X κ) (msg : Bytes) : ∃ (g : Fixed G X) (a : Rho × Mat) (𝒜 : Adversary Y X),
    (∀ terms ≠ (Y.named κ).2.2, ∀ i, (𝒜 i).Calls (Move.opensOn terms) 0) ∧
    ∀ e ∈ (fixed g (lastOf a 𝒜)).support, e.2.1 ∧ e.1.msg = msg ∧ e.1.sigs ≠ [] ∧ ¬ Wins a e.1 e.2.2 := by
  obtain ⟨hO, zero, hL, hy, hB, ⟨d₀, hd⟩, H, well⟩ := hQ
  choose bits hb using zero
  let L : Listing Y := Y.named κ
  let g : Fixed G X := fun
    | .h x => H x | .g .. => 0 | .draw e _ => (bits e.2.2, 0) | .seed _ => 0 | .coef _ => 0 | .mask .. => 0
  let a : Rho × Mat := (0, 0)
  let g' := seen g L
  obtain ⟨E, hG⟩ := fit_on hO
  obtain ⟨T, -, ht⟩ := exists_subset_card_eq (s := L.badᶜ) (n := G.D)
    (le_trans (by unfold Setting.D; show G.f + 1 ≤ 2 * G.f + 1; omega) (many_honest hG))
  let K : Fin G.D ↪ Party G := (T.orderEmbOfFin ht).toEmbedding
  let d : Deal L.on := ⟨univ.map K, fun i b => (Progress.cover g' a κ (i, b)).1, d₀.key, d₀.kept⟩
  let π₀ : Plan L.on := ⟨d, G.f, K, K, 0⟩
  let π : Plan L.on := ⟨d, G.f, K, K, ∑ i, (Progress.cover g' a κ (π₀.place none i)).2.1⟩
  have sound (w) : Progress.Sound g' a κ π w :=
    ⟨⟨fun n => mem_map_of_mem _ (mem_univ n), fun n => ⟨n, rfl⟩⟩, ⟨(by simp : G.D ≤ #(univ.map K)), hd.2⟩, fun _ => rfl⟩
  have size : 0 < π.size := lt_min hL (by
    show 0 < (G.f + 1) * G.ny / (G.f + 1); rwa [Nat.mul_div_cancel_left _ (Nat.succ_pos _)])
  obtain ⟨mu, hmu⟩ : ∃ mu, Gives g' (digest hash (PK.of a (image a.2 (total g' κ π none))) msg) mu := ⟨_, rfl⟩
  obtain ⟨⟨ct, c⟩, hc⟩ : ∃ r, Gives g' (challengeOf hash mu (steered G.R a.2 (dec (rounded g' a κ π 0)))) r := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := quietly L.on g' a κ π 0 c fun e => hb e.2
  obtain ⟨𝒜, h1, h2⟩ := reaches G Y X κ hO g a π 0 msg mu ct c well (sound _) (sound _) (fun _ _ _ _ => rfl) rfl size
    (by omega) hmu hc n1 n2 n3
  exact ⟨g, a, 𝒜, h1, fun e he => let ⟨b1, _, _, b4, b5, _, b7⟩ := h2 e he; ⟨b1, b4, b5 ▸ List.cons_ne_nil _ _, b7⟩⟩
/-- Four parties, two lots a dealer, short vectors 0 and identity keys that test nothing. -/
def small : Setting := ⟨4, 1, 1, 2402, 2, 1, 1, 9, 0, ∅, .pure 0, .pure 0, blank, fun pk _ => pk.encode⟩
theorem lively : Lively := by
  refine ⟨fun G Y X κ hQ msg => ?_, small, ⟨4, 1, fun _ => (some, [], []), fun _ pk => pk.encode⟩, ⟨0, Unit, fun _ _ => 0⟩,
    (0 : Fin 1), rfl, fun b => ?_, ⟨⟨by decide, ⟨?_, fun i j x hi hj => Option.some.inj (hi.trans hj.symm)⟩, one_pos,
      fun _ _ => id⟩, fun _ => ⟨(), rfl⟩, one_pos, one_pos, le_rfl, ?_, fun _ => 0, ?_⟩, fun _ _ _ _ => rfl⟩
  · obtain ⟨g, a, 𝒜, h1, h2⟩ := quiet_run hQ msg
    have acc : 0 < accepted 𝒜 := odds_pos g a fun e he => ⟨(h2 e he).1, (h2 e he).2.2.1⟩
    exact ⟨𝒜, odds_pos g a h2, acc, fun drop terms ne => (Control.termsNeeded G Y X drop terms 𝒜 (h1 terms ne)).symm ▸ acc⟩
  · refine (PMF.map_const ..).trans ?_
    unfold lotLaw; split <;> rfl
  · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ => Option.some_ne_none _)).trans_le (Nat.zero_le _)
  · exact ⟨⟨univ, fun _ _ => 0, fun _ => (0 : Fin 2), fun _ _ => (1 : Fin 2)⟩, by decide, fun _ => ⟨one_pos, fun _ => le_rfl,
      fun n hn n' hn' _ => (Nat.lt_one_iff.1 hn).trans (Nat.lt_one_iff.1 hn').symm⟩⟩
  · rintro k - m o ho
    exact ⟨(), (PMF.mem_support_pure_iff _ _).1 ho, rfl⟩

/-! ## Keys that bind nothing -/
def stranger (L : Listing Y) (who : Fin G.D ↪ Party G) (σ : G.Γ.Sig) : Adversary Y X := fun i => do
  let pk : PK := ⟨i.1.1, i.1.2, 0⟩
  let mu ← digest (fun x => (call (Move.hash x) : Actor Y X Out)) pk []
  let o : Out ← call (Move.hash (mu ++ w1Encode 0))
  pure ⟨L, pk, who, fun _ => σ, [], [⟨take 48 o, 0, 0⟩]⟩
theorem unbound : Unbound := by
  intro G Y X L hN hL ⟨σ⟩ open'
  let who : Fin G.D ↪ Party G := Fin.castLEEmb (by unfold Setting.D Setting.f; omega)
  have never (i) : (stranger (X := X) L who σ i).Calls Move.releases 0 :=
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  suffices h : accepted (stranger (X := X) L who σ) = 1 from
    ⟨_, never, h, ((Control.echoesAlone G Y X).1 _ never).trans h⟩
  refine Control.sure_of_at _ fun g => At.any _ fun a => At.any _ fun k => ?_
  let H (x : Bytes) : Out := g (.h x)
  let pk : PK := ⟨a.1, a.2, 0⟩
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ [])) ++ w1Encode 0))
  refine At.bind (P := (· = (⟨L, pk, who, fun _ => σ, [], [⟨ct, 0, 0⟩]⟩, .empty))) (At.of_eq rfl rfl) ?_
  rintro _ rfl
  refine At.bind (P := id) (fun x hx => ?_) fun ok h => At.pure ⟨h, List.cons_ne_nil _ _⟩
  rw [fixed_onH] at hx
  refine passes_one (σ := ⟨ct, 0, 0⟩) hL rfl rfl (fun _ _ _ => by rw [open']; rfl) ?_ x hx
  refine (Nilas.fixed_accepts ..).trans (congrArg PMF.pure (eq_true ⟨⟨?_, ?_⟩, by simp [weight]⟩))
  · rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
  · exact congrArg (fun w => take 48 (H (_ ++ w1Encode w))) ((w1At_zero a ct (H ct)).symm.trans (w1At_eq ..))
end RangeKeys.Lists.Run
