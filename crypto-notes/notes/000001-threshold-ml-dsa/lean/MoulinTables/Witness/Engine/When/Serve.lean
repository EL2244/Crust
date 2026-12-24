import MoulinTables.Witness.Engine.When.Plan
import MoulinTables.Witness.Engine.Honest.Closing

/-! # The steps after the batch serve the list, on messages -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Clerk MoulinTables.Honest
open MoulinCores (Valid commitment)
open MoulinCores.Wire.Witness.Run (Joint)
open Run.Honest (filled After only_serve clerk_after steered_ideal)
variable {p : Profile} {R : Rings p} {C' S : Finset p.Party} {Q r : ℕ} {ε : ℝ} {H : Bytes → Out} {key : Key} {msg : Bytes} {n : Name}
  {g : (z : Wire.Table R) → z.Val} {V : Vault p} {terms : List (Vec 6 Fq)}

theorem ending_after (k : Public) : Only After (ending terms n R C' Q r S k msg) := by
  refine only_bind (only_serve (P := fun x => MoulinTables.Honest.Late x ∨ (∃ a s, x = .inr (.commit a s)) ∨ ∃ j a w, x = .inr (.take j a w))
    (fun _ T h => clerk_after h T) ?_ _) fun _ => only_map _ (only_serve (fun _ T h => clerk_after (.inl h) T) (serve_late ..) _)
  refine only_bind (only_call (.inr (.inl ⟨_, _, rfl⟩))) fun _ => only_bind (only_forM (fun _ => ?_) _) fun _ => only_pure _
  exact only_bind (only_call (.inr (.inr ⟨_, _, _, rfl⟩))) fun _ => only_pure _
/-- The marks after the batch. -/
def held (n : Name) (y : Item) : Option Mark := if y = .attempt n then some .waits else if y = .kit n ∨ y = .coin n then some .free else none
/-- The book after Commit. -/
abbrev Committed (n : Name) (k : Public) (w : Moulin.Digits) (B : Book p) : Prop :=
  Level ∅ k (update (held n) (.attempt n) (some .free)) (update 0 n w) Set.univ (insert n ∅) 1 B
theorem opening_run {w} {sp : Split p} {k : Public} (hQ : 1 ≤ Q) (hs : sp.Sums ∅ n) : Tri w ∅ C' Q (Level ∅ k (held n) 0 Set.univ ∅ 0) (starting terms n sp r k)
    ((some <$> call (Ask.commit n ∅ sp)) >>= fun o => pure () >>= fun _ => pure (o.getD 0, commitOf terms r k (o.getD 0))) fun o => Committed n k o.2 := by
  refine (Tri.commit (Set.mem_univ _) (Set.notMem_empty _) hQ hs).bind fun o => Tri.bind ?_ fun _ => .pure fun _ h => h
  have := Tri.take (w := w) (C := ∅) (C' := C') (Q := Q) (k := k) (m := held n) (t := 0) (made := Set.univ) (done := insert n ∅) (n := 1) (a := n)
    (x := commitOf terms r k (o.getD 0)) (Set.mem_insert ..) (if_pos rfl)
  rwa [sdiff_empty] at this
theorem level_filled : Level ∅ key.pub (held n) 0 Set.univ ∅ 0 (filled n p key.pub) :=
  ⟨rfl, fun j hj => ⟨funext fun _ => if_pos (mem_sdiff.1 hj).1, rfl⟩, rfl, rfl, rfl, fun _ => rfl⟩
theorem ready (hp : p.Ok) (hS : S ⊆ p.preparers ∧ #S = p.T) {w} {B : Book p} (hB : Committed n key.pub w B) : Ready key (listAt n S msg w) ∅ B := by
  refine ⟨hB.key, ⟨hS.1, hS.2, by simp [listAt], by simp [listAt], by simp [listAt, Listing.items]⟩, honest_signers hp (by simp) hS, fun j hj => ?_,
    fun j v hv => by simp [hB.called j] at hv⟩
  obtain ⟨a, b⟩ := hB.mark j (sdiff_subset_sdiff hS.1 subset_rfl hj)
  simp [a, b, listAt, held, Listing.items]
theorem both_opening (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers)
    (h1 : size key.2.1 ≤ 4) : Both H g key ∅ C' Q (starting terms n (Named.split (R := R) C' {} n) r key.pub) (filled n p key.pub, V)
      ({ book := filled n p key.pub }, { book := filled n p key.pub }, V) fun _ => Stocked key ∅ C' key.pub fun _ => True := by
  let v : Choices p := ⟨0, 0, ∅, ∅, [], [], 0, 0, Named.split (R := R) C' {}, 0, fun _ => []⟩
  have hw : Wired (R := R) ∅ C' ε v key := ⟨hR, empty_subset _, hf, fun a => ⟨(pan a).1, (pan a).2, rfl⟩, h1⟩
  have sound : (filled n p key.pub).Sound ∅ C' := (Book.Sound.first hp (empty_subset _) hf.le).fades
    ⟨rfl, rfl, subset_rfl, fun _ _ _ => ⟨notMem_empty _, trivial⟩, fun j a e => by simp only [filled] at e; split_ifs at e <;> simp_all, nofun, nofun, nofun, nofun⟩
  have first : Stocked key ∅ C' key.pub (fun _ => True) (filled n p key.pub, V) (({ book := filled n p key.pub } : Tally R), { book := filled n p key.pub }, V) :=
    ⟨⟨rfl, ⟨rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ _ _ => Iff.rfl, fun _ h => (Option.some.inj h).symm⟩, rfl, sound, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      rfl, fun _ _ => trivial⟩
  exact (first.commit hp hw n fun j hj => ((level_filled (n := n)).mark j hj).1 ▸ if_pos rfl).bind fun _ _ _ i =>
    (Both.forM (Inv := fun l s t => (∀ j ∈ l, j ∈ p.preparers \ ∅) ∧ Stocked key ∅ C' key.pub (fun _ => True) s t) _
      (fun j l s t ⟨u, i⟩ => (i.take (u j (by simp)) n _).bind fun _ _ _ i => .pure ⟨fun x hx => u x (by simp [hx]), i⟩)
      ⟨fun j hj => by simpa using hj, i⟩).bind fun _ _ _ i => .pure i.2
theorem joint_list (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (h1 : size key.2.1 ≤ 4) (zero : ∀ a, a ≠ n → (V.nonces a).mask = 0) {e : Vec 5 Fq}
    (tame : size (centred (e + (V.nonces n).mask)) < 2 ^ 20 - 196) {k sums l plan s t} (i : Wire.Witness.Tied H g key ∅ C' V s t) :
    Joint (fun r r' => (r.1 = r'.1 ∧ Wire.Witness.Tied H g key ∅ C' V r.2 r'.2) ∨ (¬ Wide ∅ C' g r.2.1 ∧ ¬ Wide ∅ C' g r'.2.2.1.book))
      (lawWith (idealHost H key ∅ C' Q) (serveList ∅ k sums l plan) s)
      (lawWith (clerkHost H g key ∅ C' Q fun a => if a = n then e else 0) (serveList ∅ k sums l plan) t) := by
  have all (a) : size (centred ((if a = n then e else 0) + (V.nonces a).mask)) < 2 ^ 20 - 196 := by
    split_ifs with c
    · exact c ▸ tame
    · rw [zero a c, add_zero, show centred (0 : Vec 5 Fq) = 0 from funext fun _ => by simp [centred]]
      simp [size]
  refine late_joint (fun x hx => ?_) (serve_late ..) i
  cases x <;> first | exact hx.elim | skip
  exacts [fun s t i _ => alike_plus _ _ _ s t i, fun s t i _ => alike_list hp hR (empty_subset _) hf _ _ s t i,
    fun s t i _ => alike_step hp hR (empty_subset _) hf _ _ _ _ _ s t i, alike_ask hp hR (empty_subset _) hf h1 all _,
    fun s t i _ => alike_reclaim _ _ _ s t i]
theorem served {β : Type} (e) (A : Adversary p β) (T s) : lawWith (wire H g key ∅ C' Q) (A.serve (clerk ∅ C' Q e) T) s =
    (lawWith (clerkHost H g key ∅ C' Q e) A (T, s)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
/-- What a steered run of the list tells. -/
theorem told {G : Guide p} {B : Book p} {l : Listing p} {sums} (rd : Ready key l ∅ B) (one : l.positions.length = 1) (none' : V.shifts = fun _ => none) {x}
    (hx : x ∈ (lawWith (host H key ∅ C' Q G (Vault.answer key)) (serveList ∅ key.pub sums l [1]) (B, V)).support) :
    Ext G x.2.2 ∧ Tidy x.2.2 ∧ l.msg ∈ x.2.1.signed ∧ Told H key G x.2.2 x.2.2 l sums x.1 := by
  obtain ⟨⟨sg, sv⟩, kp⟩ := ((serve_run (V := V) rd sums [1] (by simp [one])).and (.late (serve_late ..) _)) x hx
  exact ⟨kp.ext fun _ _ e => by simp [none'] at e, kp.tidy fun _ _ _ e => by simp [none'] at e, sg, (sv.later (.refl _)).move kp.nonces kp.kits kp.coins⟩
theorem form (len : terms.length + 1 = p.T₂) (s : Sums) : ∀ x ∈ (listAt n S msg (commitOf terms r key.pub s)).positions, ∃ d : List (Vec 6 Fq), d.length = p.T₂ ∧
    d.sum = ((List.replicate (n + 1) s).getD x.attempt 0).2 ∧ x.commit = committed r key.1.2 ((List.replicate (n + 1) s).getD x.attempt 0).1 d := by
  intro x hx
  obtain rfl : x = ⟨n, commitOf terms r key.pub s, n⟩ := by simpa [listAt] using hx
  have : (List.replicate (n + 1) s).getD n 0 = s := by simp [List.getD]
  exact ⟨terms ++ [s.2 - terms.sum], by simp [len], by simp [this], by rw [this]; rfl⟩

theorem opening_end (hQ : 1 ≤ Q) {sp : Split p} (hs : sp.Sums ∅ n) {x}
    (hx : x ∈ (lawWith (idealHost H key ∅ C' Q) (starting terms n sp r key.pub) (filled n p key.pub, V)).support) :
    x.1.2 = commitOf terms r key.pub x.1.1 ∧ x.2.2 = V ∧ Committed n key.pub x.1.2 x.2.1 := by
  obtain ⟨law, post⟩ := opening_run (w := beside H key) (C' := C') (r := r) hQ hs _ V level_filled
  have m : (x.1, x.2.2) ∈ ((lawWith (idealHost H key ∅ C' Q) (starting terms n sp r key.pub) (filled n p key.pub, V)).map
    fun r => (r.1, r.2.2)).support := (PMF.mem_support_map_iff ..).2 ⟨_, hx, rfl⟩
  rw [idealHost, law] at m
  obtain ⟨y, hy, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  rw [lawWith_call] at hz
  have eV : z.2 = V := by
    simp only [beside, Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz; rfl
  obtain ⟨a, b⟩ := Prod.mk.inj (mem_lawWith_pure.1 m)
  exact ⟨by rw [a], b.trans eV, post _ hx⟩
theorem ideal_told {B : Book p} {l : Listing p} {sums} (rd : Ready key l ∅ B) (one : l.positions.length = 1) (none' : V.shifts = fun _ => none) {c}
    (hc : c ∈ (lawWith (idealHost H key ∅ C' Q) (serveList ∅ key.pub sums l [1]) (B, V)).support) :
    ∃ G, Ext G c.2.2 ∧ l.msg ∈ c.2.1.signed ∧ Told H key G c.2.2 c.2.2 l sums c.1 := by
  have : ((c.1, c.2.1), c.2.2) ∈ (lawWith (beside H key) ((serveList ∅ key.pub sums l [1]).serve (parties ∅ C' Q) B) V).support := by
    rw [lawWith_serve]; exact (PMF.mem_support_map_iff ..).2 ⟨c, hc, rfl⟩
  obtain ⟨G, -, this⟩ := mem_guided.1 this
  rw [lawWith_serve] at this
  obtain ⟨c', hc', e'⟩ := (PMF.mem_support_map_iff ..).1 this
  obtain rfl : c' = c := by
    simp only [Prod.mk.injEq] at e'
    exact Prod.ext e'.1.1 (Prod.ext e'.1.2 e'.2)
  obtain ⟨ex, -, sg, tl⟩ := told rd one none' hc'
  exact ⟨G, ex, sg, tl⟩

theorem serving : Serving := by
  intro p R C' S Q r ε H g key msg n V terms hp hR hf pan hS hQ h1 zero none' len e he tame wide
  obtain ⟨x, hx, he⟩ := mem_lawWith_seq.1 he
  rw [served] at hx
  obtain ⟨⟨⟨s, w⟩, t⟩, ht, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨⟨o', B, V'⟩, hu, eo, st⟩ := (both_opening (H := H) (g := g) (Q := Q) (r := r) (n := n) (V := V) (terms := terms) hp hR hf pan h1).right ht
  obtain ⟨ew, eV, tk⟩ := opening_end hQ (split_sums hp hR (empty_subset _) hf {} n) hu
  dsimp only at eo st he ew eV tk
  subst eo eV
  dsimp only at ew tk
  subst ew
  obtain ⟨a, ha, ee⟩ := mem_lawWith_map.1 he
  rw [served] at ha
  obtain ⟨b, hb, ea⟩ := (PMF.mem_support_map_iff ..).1 ha
  have e₁ : e.1 = ((s, commitOf terms r key.pub s), b.1) := by rw [← ee, ← ea]
  have e₂ : e.2 = b.2.2 := by rw [← ee, ← ea]
  rw [e₁] at tame
  rw [e₂] at wide
  obtain ⟨c, hc, end'⟩ := (joint_list (Q := Q) hp hR hf h1 zero tame (st.1.tied st.2.1)).right hb
  obtain ⟨ec, tc⟩ := end'.resolve_right fun x => x.2 wide
  obtain ⟨G, ex, sg, tl⟩ := ideal_told (ready (msg := msg) hp hS tk) rfl none' hc
  have := tl.serves (B := b.2.2.1.book) ex (tc.twin.signed ▸ sg) (form (r := r) len s)
  rw [e₁, e₂]
  dsimp only
  rw [← ec, tc.vault, ← tc.secrets]
  refine ⟨this, fun all no => ?_⟩
  rcases tl with h | ⟨h, -⟩ | ⟨i, done, x, j, a, b, -, lt, dr, -⟩
  · exact absurd h (not_bad ex all)
  · exact h
  · obtain rfl : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 a.1).1
      simpa [listAt] using this
    exact absurd (a.pass.1 b) (no x _ j ((picked_iff ex).2 ⟨(dr 0 lt).1, rfl, a⟩))

/-- The sums that the run returns have the distribution of the ideal Commit on the true nonce. -/
theorem commit_law (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers)
    (hQ : 1 ≤ Q) (h1 : size key.2.1 ≤ 4) :
    (lawWith (wire H g key ∅ C' Q) (ending terms n R C' Q r S key.pub msg) ({ book := filled n p key.pub }, V)).map (·.1.1.1) =
      (Vault.answer key (.commit n ∅ (Named.split (R := R) C' {} n)) V).map (·.1) := by
  obtain ⟨μ, a, b, c⟩ := both_opening (H := H) (g := g) (Q := Q) (r := r) (n := n) (V := V) (terms := terms) hp hR hf pan h1
  obtain ⟨law, -⟩ := opening_run (w := MoulinTables.Honest.beside H key) (C' := C') (r := r) (terms := terms) hQ (split_sums hp hR (empty_subset _) hf {} n) _ V level_filled
  have s1 : (lawWith (wire H g key ∅ C' Q) (ending terms n R C' Q r S key.pub msg) ({ book := filled n p key.pub }, V)).map (·.1.1.1) =
      (μ.map Prod.snd).map (·.1.1) := by
    rw [b, ending, lawWith_seq, served, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
    congr 1; funext x
    simp only [comp_apply]
    rw [lawWith_map, PMF.map_comp]; exact PMF.map_const _ x.1.1
  have s2 : (μ.map Prod.snd).map (·.1.1) = (μ.map Prod.fst).map (·.1.1) := by
    rw [PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    exact bind_congr_support _ fun x hx => by simp only [comp_apply, (c x hx).1]
  have s3 := congrArg (PMF.map (·.1.1)) law
  rw [PMF.map_comp] at s3
  rw [s1, s2, a, idealHost]
  refine s3.trans ?_
  rw [lawWith_seq, lawWith_map, lawWith_call, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1; funext x
  simp only [comp_apply, pure_bind, lawWith_pure, PMF.pure_map, Option.getD_some]

end MoulinTables.Run.When
