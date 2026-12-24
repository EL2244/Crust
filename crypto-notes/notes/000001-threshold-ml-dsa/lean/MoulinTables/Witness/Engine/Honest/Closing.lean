import MoulinTables.Witness.Engine.Honest.Plan
import MoulinTables.Witness.Wire.Signs

/-! # The steps after the batch can sign on messages -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Clerk MoulinTables.Honest
open MoulinCores (Valid commitment)
open MoulinCores.Wire.Witness.Run (Joint)
variable {p : Profile} {R : Rings p} {C C' S : Finset p.Party} {Q r : ℕ} {ε : ℝ} {H : Bytes → Out} {key : Key} {msg : Bytes} {α : Type}

/-! ## The moves -/
theorem only_serve {X X' σ : Type} {Y : X → Type} {Y' : X' → Type} {P : X → Prop} {P' : X' → Prop} {k : (x : X) → σ → Prog X' Y' (Y x × σ)}
    (hk : ∀ x s, P x → Only P' (k x s)) {A : Prog X Y α} (hA : Only P A) (s : σ) : Only P' (A.serve k s) := by
  induction A generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (hA b hb) s
  | ask x f ih => exact only_bind (hk x s hA.1) fun o => ih _ (hA.2 _) _
theorem clerk_after {e} {x : Bytes ⊕ Call p} (hx : MoulinTables.Honest.Late x ∨ (∃ a s, x = .inr (.commit a s)) ∨ ∃ j a w, x = .inr (.take j a w)) (T : Tally R) :
    Only After (clerk C C' Q e x T) := by
  have m (T : Tally R) (v z x r) : Only After (mirror C C' Q T v z x r) := only_map _ (only_via (fun y => by
    rcases y with y | y
    · exact only_call trivial
    · cases y <;> first | trivial | exact only_map _ (only_call trivial)) _)
  rcases hx with hx | ⟨a, s, rfl⟩ | ⟨j, a, w, rfl⟩
  · rcases x with x | x
    · exact only_map _ (only_call trivial)
    · cases x <;> first | exact hx.elim | skip
      · exact only_bind (only_call trivial) fun _ => m ..
      · exact only_bind (only_call trivial) fun _ => m ..
      · exact only_bind (only_call trivial) fun _ => only_bind (m ..) fun _ => trivial
      · rw [clerk]; split
        · exact only_bind (only_bind (only_each fun _ => only_call trivial) fun _ => only_bind (only_each fun _ => only_call trivial) fun _ => trivial) fun _ => m ..
        · exact m ..
      · rw [clerk]; split_ifs <;> first | exact m .. | exact only_bind (only_call trivial) fun _ => m ..
  · exact only_bind (only_mapM (fun _ => only_map _ (only_call trivial)) _) fun _ => m ..
  · exact only_bind (only_call trivial) fun _ => m ..
theorem closing_after {n} (k : Public) (B : Book p) : Only After (closing n R C' Q r S k msg B) := by
  refine only_bind (only_serve (P := fun x => MoulinTables.Honest.Late x ∨ (∃ a s, x = .inr (.commit a s)) ∨ ∃ j a w, x = .inr (.take j a w))
    (fun _ T h => clerk_after h T) ?_ _) fun _ => only_map _ (only_serve (fun _ T h => clerk_after (.inl h) T) (serve_late ..) _)
  refine only_bind (only_call (.inr (.inl ⟨_, _, rfl⟩))) fun _ => only_bind (only_forM (fun _ => ?_) _) fun _ => only_pure _
  exact only_bind (only_call (.inr (.inr ⟨_, _, _, rfl⟩))) fun _ => only_pure _

/-! ## The ideal steps -/
theorem steered_ideal {G : Guide p} {A : Adversary p α} {B : Book p} {V : Vault p} (e : Ext G V) {x}
    (h : x ∈ (lawWith (host H key C C' Q G (Vault.answer key)) A (B, V)).support) : x ∈ (lawWith (idealHost H key C C' Q) A (B, V)).support := by
  have : ((x.1, x.2.1), x.2.2) ∈ (lawWith (beside H key) (A.serve (parties C C' Q) B) V).support :=
    mem_guided.2 ⟨G, e, by rw [lawWith_serve, PMF.mem_support_map_iff]; exact ⟨x, h, rfl⟩⟩
  rw [lawWith_serve, PMF.mem_support_map_iff] at this
  obtain ⟨y, hy, e⟩ := this
  obtain rfl : y = x := by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1.1 (Prod.ext e.1.2 e.2)
  exact hy
/-- The marks after the batch. -/
def held (y : Item) : Option Mark := if y = .attempt 0 then some .waits else if y = .kit 0 ∨ y = .coin 0 then some .free else none
/-- The value `w*` of the sums `s`. -/
def taken (p : Profile) (r : ℕ) (k : Public) (s : Sums) : Moulin.Digits := committed r k.1.2 s.1 (List.replicate (p.T₂ - 1) 0 ++ [s.2])
theorem opening_run {w} {sp : Split p} {k : Public} (hQ : 1 ≤ Q) (hs : sp.Sums ∅ 0) : Tri w ∅ C' Q (Level ∅ k held 0 Set.univ ∅ 0) (opening 0 sp r k)
    ((some <$> call (Ask.commit 0 ∅ sp)) >>= fun o => pure () >>= fun _ => pure (o.getD 0, taken p r k (o.getD 0)))
    fun o => Level ∅ k (update held (.attempt 0) (some .free)) (update 0 0 o.2) Set.univ (insert 0 ∅) 1 := by
  refine (Tri.commit (Set.mem_univ _) (Set.notMem_empty _) hQ hs).bind fun o => Tri.bind ?_ fun _ => .pure fun _ h => h
  have := Tri.take (w := w) (C := ∅) (C' := C') (Q := Q) (k := k) (m := held) (t := 0) (made := Set.univ) (done := insert 0 ∅) (n := 1) (a := 0)
    (x := taken p r k (o.getD 0)) (Set.mem_insert ..) (if_pos rfl)
  rwa [sdiff_empty] at this

/-- A list with one position whose verdict passes signs at the quiet point. -/
theorem list_signs (hp : p.Ok) (hS : S ⊆ p.preparers) (hT : #S = p.T) (rk : p.rank = Moulin.ranked) (hr : 11 ≤ r) (h₂ : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) {B : Book p} {V : Vault p} {s : Sums}
    (hs : s = quiet key.1.2 (V.nonces 0).mask) (none' : V.shifts = fun _ => none)
    (hB : Level ∅ key.pub (update held (.attempt 0) (some .free)) (update 0 0 (taken p r key.pub s)) Set.univ (insert 0 ∅) 1 B)
    (pass : V.Passes key ⟨0, taken p r key.pub s, 0⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ x ∈ (lawWith (idealHost H key ∅ C' Q) (serveList ∅ key.pub [s] ⟨S, msg, 0, [⟨0, taken p r key.pub s, 0⟩]⟩ [1]) (B, V)).support,
      ∃ σ ∈ x.1.bind (·.sig), Valid H key.pub.pk msg σ ∧ msg ∈ x.2.1.signed := by
  let G : Guide p := fun _ => still
  let x₀ : Position := ⟨0, taken p r key.pub s, 0⟩
  let l : Listing p := ⟨S, msg, 0, [x₀]⟩
  have ready : Ready key l ∅ B := by
    refine ⟨hB.key, ⟨hS, hT, by simp [l], by simp [l], by simp [l, Listing.items]⟩, honest_signers hp (by simp) ⟨hS, hT⟩, fun j hj => ?_,
      fun j v hv => by simp [hB.called j] at hv⟩
    obtain ⟨a, b⟩ := hB.mark j (sdiff_subset_sdiff hS subset_rfl hj)
    simp [a, b, l, x₀, held, Listing.items]
  obtain ⟨x, hx⟩ := (lawWith (host H key ∅ C' Q G (Vault.answer key)) (serveList ∅ key.pub [s] l [1]) (B, V)).support_nonempty
  obtain ⟨sg, sv⟩ := serve_run (V := V) ready [s] [1] rfl x hx
  have len : (List.replicate (p.T₂ - 1) (0 : Vec 6 Fq) ++ [s.2]).length ≤ 25 := by
    have := hp.sizes.2.2.2
    simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
  have sum : (List.replicate (p.T₂ - 1) (0 : Vec 6 Fq) ++ [s.2]).sum = (quiet key.1.2 (V.nonces x₀.attempt).mask).2 := by simp [hs, x₀]
  have w : x₀.commit = committed r key.1.2 (quiet key.1.2 (V.nonces x₀.attempt).mask).1 (List.replicate (p.T₂ - 1) 0 ++ [s.2]) := by
    rw [← hs]; rfl
  have rank : firstRank (chalAt H key l x₀ still) = some 0 := quiet_rank rk hr len sum w hc
  have val : Valid H key.pub.pk msg (sigAt H key V l x₀ still 0 s) := by
    have := completes p H key V l x₀ still 0 _ _ _ sum w (quiet_formed rk hr len sum w h1 h2)
    rwa [← hs] at this
  have ch : Chosen H key G V l 0 x₀ 0 := ⟨rfl, rank⟩
  have ps : PassAt H key G V l 0 := ch.pass.2 (by rw [show plusAt G V l 0 = still from rfl, quiet_chal rk hr len sum w]; exact pass)
  refine ⟨x, steered_ideal (fun _ _ e => by simp [none'] at e) hx, ?_⟩
  rcases sv with ⟨i, hi, -, b⟩ | ⟨-, t⟩ | ⟨i, done, y, j, a, -, -, lt, le, -, -, -, e⟩
  · obtain rfl : i = 0 := by simpa [l] using hi
    simp [pickAt, ch.1, firstAdmitted_eq, ch.2] at b
  · exact absurd ps (t 0 (by simp [l])).1
  · obtain rfl : i = 0 := by simp [l] at le; omega
    obtain rfl : x₀ = y := Option.some.inj a.1
    obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans rank)
    exact ⟨_, by rw [e]; exact if_pos val, val, sg⟩

/-- From secrets with zero masks whose verdict passes. -/
theorem closes_at (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers)
    (hS : S ⊆ p.preparers) (hT : #S = p.T) (hQ : 1 ≤ Q) (rk : p.rank = Moulin.ranked) (hr : 11 ≤ r) (h₂ : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) {g : (z : Wire.Table R) → z.Val} (wide : ∀ B, Wide ∅ C' g B)
    (V : Vault p) (zero : ∀ a, (V.nonces a).mask = 0) (none' : V.shifts = fun _ => none)
    (pass : ∀ w, V.Passes key ⟨0, w, 0⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ e ∈ (lawWith (wire H g key ∅ C' Q) (closing 0 R C' Q r S key.pub msg (filled 0 p key.pub)) ({ book := filled 0 p key.pub }, V)).support,
      ∃ σ ∈ e.1, Valid H key.pub.pk msg σ ∧ msg ∈ e.2.1.book.signed := by
  let sp := Named.split (R := R) C' {} 0
  let v : Choices p := ⟨0, 0, S, S, [], [], 0, 0, Named.split (R := R) C' {}, 0, fun _ => []⟩
  have hw : Wired (R := R) ∅ C' ε v key := ⟨hR, empty_subset _, hf, fun a => ⟨(pan a).1, (pan a).2, rfl⟩, h1⟩
  have lev : Level ∅ key.pub held 0 Set.univ ∅ 0 (filled 0 p key.pub) :=
    ⟨rfl, fun j hj => ⟨funext fun _ => if_pos (mem_sdiff.1 hj).1, rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨law, post⟩ := opening_run (w := beside H key) (C' := C') (r := r) hQ (split_sums hp hR (empty_subset _) hf {} 0) _ V lev
  obtain ⟨s, ms, qs⟩ := commit_quiet hp (C := ∅) (by simp) key 0 sp V 0
  replace qs : s = quiet key.1.2 (V.nonces 0).mask := by
    rw [← qs, show (modq (0 : Pair).1, modq (0 : Pair).2) = (0 : Sums) from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), add_zero]
  have one : ((s, taken p r key.pub s), V) ∈ ((lawWith (idealHost H key ∅ C' Q) (opening 0 sp r key.pub) (filled 0 p key.pub, V)).map fun r => (r.1, r.2.2)).support := by
    rw [idealHost, law]
    exact mem_lawWith_seq.2 ⟨(some s, V), mem_lawWith_map.2 ⟨(s, V), by rw [lawWith_call]; exact ms, rfl⟩, mem_lawWith_pure.2 rfl⟩
  obtain ⟨⟨o, B, V'⟩, hx, ex⟩ := (PMF.mem_support_map_iff ..).1 one
  obtain ⟨rfl, rfl⟩ : o = (s, taken p r key.pub s) ∧ V' = V := Prod.mk.inj ex
  have sound : (filled 0 p key.pub).Sound ∅ C' := (Book.Sound.first hp (empty_subset _) hf.le).fades
    ⟨rfl, rfl, subset_rfl, fun _ _ _ => ⟨notMem_empty _, trivial⟩, fun j a e => by simp only [filled] at e; split_ifs at e <;> simp_all, nofun, nofun, nofun, nofun⟩
  have first : Stocked key ∅ C' key.pub (fun _ => True) (filled 0 p key.pub, V') (({ book := filled 0 p key.pub } : Tally R), { book := filled 0 p key.pub }, V') :=
    ⟨⟨rfl, ⟨rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ _ _ => Iff.rfl, fun _ h => (Option.some.inj h).symm⟩, rfl, sound, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      rfl, fun _ _ => trivial⟩
  have both : Both H g key ∅ C' Q (opening 0 sp r key.pub) _ _ fun _ => Stocked key ∅ C' key.pub fun _ => True :=
    (first.commit hp hw 0 fun j hj => (lev.mark j hj).1 ▸ if_pos rfl).bind fun _ _ _ i =>
      (Both.forM (Inv := fun l s t => (∀ j ∈ l, j ∈ p.preparers \ ∅) ∧ Stocked key ∅ C' key.pub (fun _ => True) s t) _
        (fun j l s t ⟨u, i⟩ => (i.take (u j (by simp)) 0 _).bind fun _ _ _ i => .pure ⟨fun x hx => u x (by simp [hx]), i⟩)
        ⟨fun j hj => by simpa using hj, i⟩).bind fun _ _ _ i => .pure i.2
  obtain ⟨⟨o', t⟩, ht, eo, st⟩ := joint_left both hx
  obtain ⟨y, hy, σ, hσ, val, sg⟩ := list_signs (C' := C') (Q := Q) hp hS hT rk hr h₂ h1 h2 hc qs none' (post _ hx) (pass _)
  have tame (a) : size (centred (s.1 + (V'.nonces a).mask)) < 2 ^ 20 - 196 := by
    have := Rate.size_offset 0
    rw [qs, zero, zero, show (quiet key.1.2 0).1 + 0 = -offset 0 by simp [quiet], size_neg]
    omega
  obtain ⟨z, hz, end'⟩ := joint_left (late_joint (g := g) (e := fun _ => s.1) (fun x hx => by
    cases x <;> first | exact hx.elim | skip
    exacts [fun s t i _ => alike_plus _ _ _ s t i, fun s t i _ => alike_list hp hR (empty_subset _) hf _ _ s t i,
      fun s t i _ => alike_step hp hR (empty_subset _) hf _ _ _ _ _ s t i, alike_ask hp hR (empty_subset _) hf h1 tame _,
      fun s t i _ => alike_reclaim _ _ _ s t i]) (serve_late ..) (st.1.tied st.2.1)) hy
  obtain ⟨ez, tz⟩ := end'.resolve_right fun x => x.1 (wide _)
  have served {β : Type} (e) (A : Adversary p β) (T s) : lawWith (wire H g key ∅ C' Q) (A.serve (clerk ∅ C' Q e) T) s =
      (lawWith (clerkHost H g key ∅ C' Q e) A (T, s)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
  dsimp only at eo
  subst eo
  refine ⟨(z.1.bind (·.sig), z.2.2), mem_lawWith_seq.2 ⟨((_, t.1), t.2), by rw [served]; exact (PMF.mem_support_map_iff ..).2 ⟨_, ht, rfl⟩,
    mem_lawWith_map.2 ⟨((z.1, z.2.1), z.2.2), by rw [served]; exact (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩, rfl⟩⟩, σ, ez ▸ hσ, val, tz.twin.signed ▸ sg⟩

theorem closes (hv : Verdict) (hk : KnownErrors) (hs : Shifts) : Closes := by
  intro p R C' S Q r ε H key msg hp hR hf pan hS hT hQ rk hr h₂ h1 h2 test hc
  refine ⟨closing_after .., ?_⟩
  have fit := fit_sampleInBall _ hc
  obtain ⟨g, wide⟩ := wide_met (C := ∅) hR (empty_subset _) hf
  have mn := nonce_reaches key 0 0 ({} : Vault p)
  obtain ⟨e, κ, mem, pass⟩ := kit_reaches hv hk hp key fit (hs _ _ h1 h2 test fit) (calm key 0) rfl rfl 0 0
    ⟨update ({} : Vault p).nonces 0 (calm key 0), ({} : Vault p).kits, ({} : Vault p).coins, ({} : Vault p).shifts⟩ True
  refine ⟨g, _, _, mn, mem, closes_at hp hR hf pan hS hT hQ rk hr h₂ h1 h2 hc wide _ (fun a => ?_) rfl fun w => ?_⟩
  · dsimp only; rw [update_apply]; split_ifs <;> rfl
  · replace pass := pass.2 trivial
    unfold Vault.Passes
    dsimp only
    rwa [update_self, update_self]

end MoulinTables.Run.Honest
