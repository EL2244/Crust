import MoulinTables.Witness.Engine.Honest

/-! # The name of a batch: the coordinator returns it, and the steps after the batch can sign under each name -/
noncomputable section
namespace MoulinTables.Run.Honest.Named
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Clerk MoulinTables.Honest
open MoulinCores (Valid commitment)
open MoulinCores.Wire.Witness.Run (Joint)
variable {p : Profile} {R : Rings p} {C C' S : Finset p.Party} {Q r : ℕ} {ε : ℝ} {H : Bytes → Out} {key : Key} {msg : Bytes} {α : Type} {n : Name}

def heldAt (n : Name) (y : Item) : Option Mark := if y = .attempt n then some .waits else if y = .kit n ∨ y = .coin n then some .free else none
theorem opening_at {w} {sp : Split p} {k : Public} (hQ : 1 ≤ Q) (hs : sp.Sums ∅ n) : Tri w ∅ C' Q (MoulinTables.Honest.Level ∅ k (heldAt n) 0 Set.univ ∅ 0) (opening n sp r k)
    ((some <$> call (Ask.commit n ∅ sp)) >>= fun o => pure () >>= fun _ => pure (o.getD 0, taken p r k (o.getD 0)))
    fun o => MoulinTables.Honest.Level ∅ k (update (heldAt n) (.attempt n) (some .free)) (update 0 n o.2) Set.univ (insert n ∅) 1 := by
  refine (Tri.commit (Set.mem_univ _) (Set.notMem_empty _) hQ hs).bind fun o => Tri.bind ?_ fun _ => .pure fun _ h => h
  have := Tri.take (w := w) (C := ∅) (C' := C') (Q := Q) (k := k) (m := heldAt n) (t := 0) (made := Set.univ) (done := insert n ∅) (n := 1) (a := n)
    (x := taken p r k (o.getD 0)) (Set.mem_insert ..) (if_pos rfl)
  rwa [sdiff_empty] at this

theorem list_at (hp : p.Ok) (hS : S ⊆ p.preparers) (hT : #S = p.T) (rk : p.rank = Moulin.ranked) (hr : 11 ≤ r) (h₂ : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) {B : Book p} {V : Vault p} {s : Sums}
    (hs : s = quiet key.1.2 (V.nonces n).mask) (none' : V.shifts = fun _ => none)
    (hB : MoulinTables.Honest.Level ∅ key.pub (update (heldAt n) (.attempt n) (some .free)) (update 0 n (taken p r key.pub s)) Set.univ (insert n ∅) 1 B)
    (pass : V.Passes key ⟨n, taken p r key.pub s, n⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ x ∈ (lawWith (idealHost H key ∅ C' Q) (serveList ∅ key.pub (List.replicate (n + 1) s) ⟨S, msg, n, [⟨n, taken p r key.pub s, n⟩]⟩ [1]) (B, V)).support,
      ∃ σ ∈ x.1.bind (·.sig), Valid H key.pub.pk msg σ ∧ msg ∈ x.2.1.signed := by
  let G : Guide p := fun _ => still
  let x₀ : Position := ⟨n, taken p r key.pub s, n⟩
  let l : Listing p := ⟨S, msg, n, [x₀]⟩
  have ready : Ready key l ∅ B := by
    refine ⟨hB.key, ⟨hS, hT, by simp [l], by simp [l], by simp [l, Listing.items]⟩, honest_signers hp (by simp) ⟨hS, hT⟩, fun j hj => ?_,
      fun j v hv => by simp [hB.called j] at hv⟩
    obtain ⟨a, b⟩ := hB.mark j (sdiff_subset_sdiff hS subset_rfl hj)
    simp [a, b, l, x₀, heldAt, Listing.items]
  obtain ⟨x, hx⟩ := (lawWith (host H key ∅ C' Q G (Vault.answer key)) (serveList ∅ key.pub (List.replicate (n + 1) s) l [1]) (B, V)).support_nonempty
  obtain ⟨sg, sv⟩ := serve_run (V := V) ready (List.replicate (n + 1) s) [1] rfl x hx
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
  have get : (List.replicate (n + 1) s).getD x₀.attempt 0 = s := List.getD_replicate _ (Nat.lt_succ_self n)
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
    rw [get] at e
    exact ⟨_, by rw [e]; exact if_pos val, val, sg⟩

/-- On the messages of `Wire/Game` the steps after the batch can sign under each name. -/
theorem closes_at_name (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers)
    (hS : S ⊆ p.preparers) (hT : #S = p.T) (hQ : 1 ≤ Q) (rk : p.rank = Moulin.ranked) (hr : 11 ≤ r) (h₂ : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) {g : (z : Wire.Table R) → z.Val} (wide : ∀ B, Wide ∅ C' g B)
    (V : Vault p) (zero : ∀ a, (V.nonces a).mask = 0) (none' : V.shifts = fun _ => none)
    (pass : ∀ w, V.Passes key ⟨n, w, n⟩ (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ e ∈ (lawWith (wire H g key ∅ C' Q) (closing n R C' Q r S key.pub msg (filled n p key.pub)) ({ book := filled n p key.pub }, V)).support,
      ∃ σ ∈ e.1, Valid H key.pub.pk msg σ ∧ msg ∈ e.2.1.book.signed := by
  let sp := Named.split (R := R) C' {} n
  let v : Choices p := ⟨0, 0, S, S, [], [], 0, 0, Named.split (R := R) C' {}, 0, fun _ => []⟩
  have hw : Wired (R := R) ∅ C' ε v key := ⟨hR, empty_subset _, hf, fun a => ⟨(pan a).1, (pan a).2, rfl⟩, h1⟩
  have lev : MoulinTables.Honest.Level ∅ key.pub (heldAt n) 0 Set.univ ∅ 0 (filled n p key.pub) :=
    ⟨rfl, fun j hj => ⟨funext fun _ => if_pos (mem_sdiff.1 hj).1, rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨law, post⟩ := opening_at (w := beside H key) (C' := C') (r := r) hQ (Wire.Witness.split_sums hp hR (empty_subset _) hf {} n) _ V lev
  obtain ⟨s, ms, qs⟩ := commit_quiet hp (C := ∅) (by simp) key n sp V 0
  replace qs : s = quiet key.1.2 (V.nonces n).mask := by
    rw [← qs, show (modq (0 : Pair).1, modq (0 : Pair).2) = (0 : Sums) from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), add_zero]
  have one : ((s, taken p r key.pub s), V) ∈ ((lawWith (idealHost H key ∅ C' Q) (opening n sp r key.pub) (filled n p key.pub, V)).map fun r => (r.1, r.2.2)).support := by
    rw [idealHost, law]
    exact mem_lawWith_seq.2 ⟨(some s, V), mem_lawWith_map.2 ⟨(s, V), by rw [lawWith_call]; exact ms, rfl⟩, mem_lawWith_pure.2 rfl⟩
  obtain ⟨⟨o, B, V'⟩, hx, ex⟩ := (PMF.mem_support_map_iff ..).1 one
  obtain ⟨rfl, rfl⟩ : o = (s, taken p r key.pub s) ∧ V' = V := Prod.mk.inj ex
  have sound : (filled n p key.pub).Sound ∅ C' := (Book.Sound.first hp (empty_subset _) hf.le).fades
    ⟨rfl, rfl, subset_rfl, fun _ _ _ => ⟨notMem_empty _, trivial⟩, fun j a e => by simp only [filled] at e; split_ifs at e <;> simp_all, nofun, nofun, nofun, nofun⟩
  have first : Stocked key ∅ C' key.pub (fun _ => True) (filled n p key.pub, V') (({ book := filled n p key.pub } : Tally R), { book := filled n p key.pub }, V') :=
    ⟨⟨rfl, ⟨rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ _ _ => Iff.rfl, fun _ h => (Option.some.inj h).symm⟩, rfl, sound, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      rfl, fun _ _ => trivial⟩
  have both : Both H g key ∅ C' Q (opening n sp r key.pub) _ _ fun _ => Stocked key ∅ C' key.pub fun _ => True :=
    (first.commit hp hw n fun j hj => (lev.mark j hj).1 ▸ if_pos rfl).bind fun _ _ _ i =>
      (Both.forM (Inv := fun l s t => (∀ j ∈ l, j ∈ p.preparers \ ∅) ∧ Stocked key ∅ C' key.pub (fun _ => True) s t) _
        (fun j l s t ⟨u, i⟩ => (i.take (u j (by simp)) n _).bind fun _ _ _ i => .pure ⟨fun x hx => u x (by simp [hx]), i⟩)
        ⟨fun j hj => by simpa using hj, i⟩).bind fun _ _ _ i => .pure i.2
  obtain ⟨⟨o', t⟩, ht, eo, st⟩ := joint_left both hx
  obtain ⟨y, hy, σ, hσ, val, sg⟩ := list_at (C' := C') (Q := Q) hp hS hT rk hr h₂ h1 h2 hc qs none' (post _ hx) (pass _)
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

/-- The claim `Closes` at each name. -/
theorem closes_each (n : Name) (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers)
    (hS : S ⊆ p.preparers) (hT : #S = p.T) (hQ : 1 ≤ Q) (rk : p.rank = Moulin.ranked) (hr : 11 ≤ r) (h₂ : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (test : KeyTest key.2) (hc : Admitted (sampleInBall (H (commitment H key.pub.pk msg 0)))) :
    ∃ (g : (z : Wire.Table R) → z.Val) (a k : _), a ∈ (Vault.answer key (.nonce n 0) ({} : Vault p)).support ∧ k ∈ (Vault.answer key (.kit n 0) a.2).support ∧
      ∃ e ∈ (lawWith (wire H g key ∅ C' Q) (closing n R C' Q r S key.pub msg (filled n p key.pub)) ({ book := filled n p key.pub }, k.2)).support,
        ∃ σ ∈ e.1, Valid H key.pub.pk msg σ ∧ msg ∈ e.2.1.book.signed := by
  have fit := fit_sampleInBall _ hc
  obtain ⟨g, wide⟩ := wide_met (C := ∅) hR (empty_subset _) hf
  have mn := nonce_reaches key n 0 ({} : Vault p)
  obtain ⟨e, κ, mem, pass⟩ := kit_reaches (verdict coinTail knownErrors) knownErrors hp key fit (shifts _ _ h1 h2 test fit) (calm key 0) rfl rfl n 0
    ⟨update ({} : Vault p).nonces n (calm key 0), ({} : Vault p).kits, ({} : Vault p).coins, ({} : Vault p).shifts⟩ True
  refine ⟨g, _, _, mn, mem, closes_at_name hp hR hf pan hS hT hQ rk hr h₂ h1 h2 hc wide _ (fun a => ?_) rfl fun w => ?_⟩
  · dsimp only; rw [update_apply]; split_ifs <;> rfl
  · replace pass := pass.2 trivial
    unfold Vault.Passes
    dsimp only
    rwa [update_self, update_self]

section
open SeedEngine SeedEngine.Setting Frame
variable {F : Frame p}
/-- The name that the coordinator returns is the name of the items that each preparer holds, under each digest. -/
theorem returned_held {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (k N : ℕ) (ε : ℝ) (H g hash) (key : Key) (υ) (d : F.Dg) (t) (a : F.Index) (J : Joined X k ε) (ha : a.val = 0)
    (ht : KeyTest key.2) : ∀ e ∈ (lawWith (stepOn N H g (F.runPorts ∅ C') (MoulinCores.Run.Honest.host X.profile matching hash) key υ) (prepare X d) ({}, start t)).support,
      ∃ n, e.1 = some (key.pub, n) ∧ ∀ j, e.2.1.desk.book.mark j = (filled n p key.pub).mark j := by
  intro e he
  obtain ⟨n, en, salt, -, -, rfl, -, -, -, desk, -⟩ := meet_prepare (all := true) programGood J.frame J.rules ht d t ha e he
  exact ⟨_, en, fun j => by rw [desk]; rfl⟩

end

end MoulinTables.Run.Honest.Named
