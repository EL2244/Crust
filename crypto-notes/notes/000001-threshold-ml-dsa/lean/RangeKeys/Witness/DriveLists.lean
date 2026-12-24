import RangeKeys.Witness.Drive
/-! # The honest network on a list -/
noncomputable section
namespace RangeKeys.Lists.Run
open Common ShortLived Classical Finset Function Witness Progress Drive
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {α : Type} {g : Fixed G X} {a : Rho × Mat} {κ : Fin G.U} {L : Listing Y}

theorem sem_plays {p : Line L.on α} {st x st' R} (h : Plays (seen g L) a κ p st x st' R) {s : State Y} (o : s.opened κ = some L)
    (e : (s.steps L).1 = st) : ∃ s', (∀ sk, sem g a sk (p.via (deskMove (X := X) L κ)) s = .pure (x, s')) ∧ (s'.steps L).1 = st' ∧
      s'.passed = s.passed ∪ {y | y.1 = κ ∧ y.2 ∈ R} := by
  induction h generalizing s with
  | ret x st => exact ⟨s, fun _ => rfl, e, by simp⟩
  | @hash y k _ _ _ _ _ ih =>
    obtain ⟨s', a1, a2⟩ := ih o e
    exact ⟨s', fun sk => (sem_then (p := call (Move.hash y)) (x := g (.h y)) (s' := s) rfl _).trans (a1 sk), a2⟩
  | @commit l op k _ _ _ _ _ ih =>
    obtain ⟨s', a1, a2⟩ := ih o e
    exact ⟨s', fun sk => (sem_then (p := call (Move.commit (κ, l) op)) (x := g (.g (κ, l) op)) (s' := s) rfl _).trans (a1 sk), a2⟩
  | @ask l y r k _ s₁ _ _ R hl h1 _ ih =>
    subst e
    obtain ⟨s', a1, a2, a3⟩ := ih (s := s.after (X := X) L κ (.ask l y) (s₁, (s.steps L).2)) o (by simp only [State.after, update_self])
    refine ⟨s', fun sk => (sem_then (p := turn L κ l y) (sem_turn o hl h1) _).trans (a1 sk), a2, a3.trans (Set.ext fun z => ?_)⟩
    simp only [State.after, Set.mem_union, Set.mem_ofPred_eq, passes_iff hl h1]
    tauto
/-- The last part of the network: the vouches and the output. -/
theorem ends (hL : L.Sound) (well : SignsUnder G fun x => g (.h x)) {who : Fin G.D ↪ Party G} (honest : ∀ i, who i ∉ L.bad) {pk msg σ σ₀ v}
    {s : State Y} (vouched : ∀ l ∉ L.bad, (l, Y.str L pk) ∈ (s.steps L).1.vouched) (hA : pk.A = a.2)
    (sig : fixed (fun x => g (.h x)) (accepts call 55 pk msg σ : P Prop) = .pure True)
    (held : (κ, v) ∈ (s.steps L).1.heldOn a pk msg) (only : s.passed = ∅ ∪ {y | y.1 = κ ∧ y.2 ∈ ({v} : Set ℕ)})
    {k : Fin Y.n → G.Γ.PK × G.Γ.SK} (keys : ∀ j, k j ∈ (fixed (fun x => g (.h x)) G.Γ.keygen).support) :
    ∀ r ∈ (sem g a (fun j => (k j).2) (do
      let o : Fin G.D → Option G.Γ.Sig ← each G.D fun k => (L.1 (who k)).elim (pure none) fun id => call (Move.sign id (Y.str L pk))
      pure ⟨L, pk, who, fun k => (o k).getD σ₀, msg, [σ]⟩ : Actor Y X (Forgery Y)) s).support,
      (∀ ok ∈ (fixed (fun x => g (.h x)) (passes a (fun j => (k j).1) r.1)).support, ok) ∧ r.2 = s ∧ r.1.L = L ∧ r.1.pk = pk ∧
        r.1.msg = msg ∧ r.1.sigs = [σ] ∧ r.2.held a r.1 = {(κ, v)} := by
  choose id hid using fun i => Option.ne_none_iff_exists'.1 fun c : L.1 (who i) = none => honest i (mem_filter.2 ⟨mem_univ _, c⟩)
  intro r hr
  simp only [hid, Option.elim_some] at hr
  rw [sem_bind] at hr
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨e1, e2⟩ := sem_signs well keys id _ (fun i => .inl ⟨L, who i, hid i, vouched _ (honest i)⟩) x hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  refine ⟨passes_one (σ := σ) hL rfl hA (fun i n c => ?_) sig, e1, rfl, rfl, rfl, rfl, ?_⟩
  · obtain rfl : id i = n := Option.some.inj ((hid i).symm.trans c)
    obtain ⟨σ, e3, e4⟩ := e2 i
    dsimp only
    rw [e3]; exact e4
  · dsimp only
    rw [e1]
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨held, only ▸ .inr ⟨rfl, rfl⟩⟩, fun y hy => ?_⟩
    have := (only ▸ (mem_filter.1 hy).2 :).resolve_left fun c => c
    exact Prod.ext this.1 this.2
attribute [local irreducible] sampleInBall PK.encode drive Job.sig in
theorem signs : Lists.Signs := by
  intro G Y X κ hO g a j σ₀ ok well quiet e he
  let L : Listing Y := Y.named κ
  obtain ⟨E, hG⟩ := fit_on hO
  obtain ⟨s₂, run, held, charged, vouched⟩ := drive_passes (g := seen g L) (a := a) (κ := κ) hG j ok
  let s₀ : State Y := { (State.empty : State Y) with opened := update (fun _ => none) κ (some L) }
  have first (sk) : sem g a sk (call (Move.open κ L) : Actor Y X _) .empty = .pure ((), s₀) := by
    rw [sem, serve_call, host, State.begin, if_pos ⟨rfl, rfl, hO.2.1, by simpa [State.empty] using hO.2.2.1⟩]; rfl
  obtain ⟨s₃, run', e₃, only⟩ := sem_plays (X := X) run (s := s₀) (by simp only [s₀, update_self]) rfl
  subst e₃
  simp only [lastOf, Witness.fixed_bind] at he
  obtain ⟨k, hk, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨r, hr, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨ok', hok, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  rw [(PMF.mem_support_pure_iff _ _).1 he]
  have keys (j) : k j ∈ (fixed (fun x => g (.h x)) G.Γ.keygen).support := by
    rw [fixed_each', PMF.mem_support_iff, each_apply] at hk
    rw [← fixed_onH]; exact prod_ne_zero_iff.1 hk j (mem_univ j)
  have go : sem g a (fun j => (k j).2) (network κ j σ₀ (a, fun j => (k j).1) : Actor Y X _) .empty = _ :=
    (sem_then (first _) _).trans (sem_then (run' _) _)
  replace hr : r ∈ (sem g a (fun j => (k j).2) (network κ j σ₀ (a, fun j => (k j).1) : Actor Y X _) .empty).support := hr
  rw [go, Option.elim_some] at hr
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ends (X := X) (σ₀ := σ₀) hO.2.1 well ok.honest vouched rfl (sig_passes j quiet) held only keys r hr
  rw [fixed_onH] at hok
  refine ⟨b1 _ hok, b3, b4, b5, b6, b7, b2 ▸ charged, fun f => ?_⟩
  rw [Wins, b7, b6] at f
  exact absurd f (by simp)
attribute [local irreducible] sampleInBall PK.encode drive Job.sig network Done Job.Quiet Job.Calm in
/-- Draws of lots can be set to small vectors beside any other functions. -/
theorem calm_run (hO : CanOpen Y κ) (small : ∀ b (y : Pair), size y.1 ≤ 1 → size y.2 ≤ 1 → ∃ u, X.shape b u = y) (hL : 0 < G.L) (hy : 0 < G.ny)
    (hB : 2402 ≤ G.B) (hb : 9 ≤ G.b) (hR : G.R ≤ 250000) (hd : ∃ d : Deal G, d.Ok) (well : ∀ H, SignsUnder G H) (msg : Bytes) :
    ∃ j, j.Ok ∧ j.msg = msg ∧ ∀ a (g₀ : Fixed G X) (s : Pair) σ₀, size s.1 ≤ 1 → size s.2 ≤ 1 →
      let 𝒜 : Lists.Adversary Y X := network κ j σ₀
      ∃ g : Fixed G X, (∀ z, (∀ e σ, z ≠ .draw e σ) → g z = g₀ z) ∧ j.secret (seen g (Y.named κ)) κ = s ∧
        (∀ e ∈ (fixed g (lastOf a 𝒜)).support, e.2.1 ∧ Done g a κ j e.1 e.2.2) ∧
        0 < odds Lists.passes (fun a' f st => a' = a ∧ Done g a κ j f st) 𝒜 := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨K, hK⟩ := some_honest hO.1.1 hO.2.1.1
  obtain ⟨ok, calm⟩ := job_calm (G := Listing.on (Y := Y) (Y.named κ)) hd.2 hK hL hy hB msg
  set j : Job (Listing.on (Y := Y) (Y.named κ)) := ⟨d.key, d.kept, G.f, K, K, 0, msg⟩
  refine ⟨j, ok, rfl, fun a g₀ s σ₀ h1 h2 => ?_⟩
  choose bits hbits using fun e : Party G × Lot G =>
    small e.2 _ (aim_small (G := Listing.on (Y := Y) (Y.named κ)) (j.K 0) h1 h2 e).1 (aim_small (G := Listing.on (Y := Y) (Y.named κ)) (j.K 0) h1 h2 e).2
  let g : Fixed G X := fun | .draw e σ => (bits e.2, (g₀ (.draw e σ)).2) | z => g₀ z
  obtain ⟨e, c⟩ := calm (seen g (Y.named κ)) κ s h1 h2 fun e => hbits e
  have sure := signs G Y X κ hO g a j σ₀ ok (well _) (calmIsQuiet (Listing.on (Y := Y) (Y.named κ)) (seen g (Y.named κ)) a κ j hb hR c)
  exact ⟨g, fun z hz => by cases z <;> first | rfl | exact absurd rfl (hz _ _), e, sure,
    odds_pos g a fun e he => ⟨(sure e he).1, rfl, (sure e he).2⟩⟩
end RangeKeys.Lists.Run
