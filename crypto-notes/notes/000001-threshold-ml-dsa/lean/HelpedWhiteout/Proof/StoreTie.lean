import HelpedWhiteout.Proof.StoreBase
/-! # The relation between late sums and hints found ahead, and the calls that lend, commit and look -/
noncomputable section
namespace HelpedWhiteout.Sessions.Store
open Common Common.Hop Classical Finset Function
variable {G : Setting} (g : (z : Pt G) → Pt.Ans z) (A : Mat) (s : Pair)

/-- All honest signers of the batch have bound the request. -/
def Full (L : Log G) (β : Shape G) (rq : Request G) : Prop := (β.S \ G.C).Nonempty ∧ ∀ i ∈ β.S \ G.C, (i, β, rq) ∈ L.bound
/-- All honest signers have answered at the place. -/
def Closed (L : Log G) (π : Place) : Prop :=
  ∃ β ∈ L.shapes, β.rid = π.1 ∧ ∀ j ∈ β.S \ G.C, ∃ t, L.token (π.1, π.2, j) = some t ∧ t.spent
/-- The signer has answered under the request. -/
def Done (L : Log G) (j : Party G) (rq : Request G) : Prop := ∃ t, L.token (rq.rid, rq.k, j) = some t ∧ t.bound = some rq ∧ t.spent
def highAt (pad : Label G → Pad G.b) (β : Shape G) (rq : Request G) : Vec 6 (ZMod 16) :=
  w1Of A β.S rq fun j => if j ∈ G.C then padAt g (rq.rid, rq.k, j) (rq.L j) else pad (rq.rid, rq.k, j)
def ctAt (pad : Label G → Pad G.b) (β : Shape G) (rq : Request G) : Bytes := take 48 (hAt g (rq.rest.1 ++ w1Encode (highAt g A pad β rq)))
/-- An Answer passed on the request with this digest: it saw the listed digests, and found the point of the last binder. -/
def Passed (L : Log G) (seen : List (Label G × Dig)) (pad : Label G → Pad G.b) (rq : Request G) (ct : Bytes) : Prop :=
  (∃ β ∈ L.shapes, β.rid = rq.rid ∧ ∀ j ∈ β.S \ G.C, ((rq.rid, rq.k, j), rq.L j) ∈ seen) ∧ ∀ β, Full L β rq → ct = ctAt g A pad β rq
def hintAt (ct : Bytes) (y : Pair) : Challenge × Share G :=
  (clip (G := G) (sampleInBall (hAt g ct)), modp (Flurry.scale₂ (clip (G := G) (sampleInBall (hAt g ct))) s + y).1)
structure Tie (L : Log G) (K : Mid G) (K' : Kept G) (Y : Place → Pair) : Prop where
  alive : ¬ K.lost
  cells : K.cells = K'.cells
  clean : ∀ x sd, x.2.2 ∈ G.C → K.cells (x, sd) = none
  shut : ∀ x t, L.token x = some t → t.bound = none → K.shut x = some t.sent.1 ∧ (x, t.sent.1) ∉ K.seen
  known : ∀ x t, L.token x = some t → t.bound ≠ none → K.known x = some (t.sent.1, K'.pad x)
  sum : ∀ π, Y π = K.sum π ∨ ∃ β rq, Full L β rq ∧ (rq.rid, rq.k) = π
  shown : ∀ π, Closed L π ∨ K.shown π = K'.shown π ∧ ∀ j rq ct, (π, j, rq, ct) ∈ K.said → (j, rq) ∈ K'.said
  back : ∀ j rq, (j, rq) ∈ K'.said → ∃ ct, ((rq.rid, rq.k), j, rq, ct) ∈ K.said
  said : ∀ π j rq ct, (π, j, rq, ct) ∈ K.said → Done L j rq ∧ Passed g A L K.seen K'.pad rq ct
  charged : ∀ e ∈ L.charged, ∃ ct, Passed g A L K.seen K'.pad e.1 ct ∧ e.2 = sampleInBall (hAt g ct)
  hinted : ∀ rq, K'.hint rq ≠ none → ∃ β, Full L β rq
  hint : ∀ β rq, Full L β rq → K'.hint rq = some (hintAt g s (ctAt g A K'.pad β rq) (K.sum (rq.rid, rq.k)))
  set : ∀ y, K'.set y ≠ none → ∃ β rq, Full L β rq ∧ y = rq.rest.1 ++ w1Encode (highAt g A K'.pad β rq)
theorem Tie.empty : Tie g A s .empty .empty .empty 0 := by
  have n (β : Shape G) (rq) : ¬ Full .empty β rq := fun ⟨⟨j, m⟩, h⟩ => by simpa [Log.empty] using h j m
  constructor <;> simp [Log.empty, Mid.empty, Kept.empty] <;> exact fun β rq f => (n β rq f).elim

/-! ## Facts on the record -/
variable {g A s} {L L' : Log G} {K : Mid G} {K' : Kept G} {Y : Place → Pair} {β : Shape G} {rq : Request G} {i : Party G} {k : ℕ}
theorem Full.shape (h : L.Inv) (f : Full L β rq) : β ∈ L.shapes ∧ β.rid = rq.rid ∧ ∀ j ∈ (β.M \ β.S) \ G.C, (rq.rid, rq.k, j) ∈ L.lent := by
  obtain ⟨j, m⟩ := f.1
  obtain ⟨a, b, -, -, c⟩ := h.bound.2 j β rq (f.2 j m)
  exact ⟨a, b, c⟩
theorem Full.eq (h : L.Inv) {β' : Shape G} (f : Full L β' rq) (c : L.Fits β) (e : β.rid = rq.rid) : β' = β :=
  c.2.2.2 β' (f.shape h).1 ((f.shape h).2.1.trans e.symm)
theorem Full.token (h : L.Inv) (f : Full L β rq) {j} (m : j ∈ β.S \ G.C) :
    ∃ t, L.token (rq.rid, rq.k, j) = some t ∧ t.bound = some rq ∧ t.sent.1 = rq.L j := by
  obtain ⟨-, -, -, ⟨t, a, b⟩, -⟩ := h.bound.2 j β rq (f.2 j m)
  obtain ⟨_, -, -, -, -, -, c⟩ := h.token _ t a
  exact ⟨t, a, b, (c rq b).2.1⟩
/-- The owner of a token signs in the batch of its name. -/
theorem signs (h : L.Inv) (c : L.Fits β) {t} (e : L.token (β.rid, k, i) = some t) :
    β ∈ L.shapes ∧ i ∈ β.S \ G.C ∧ ∀ rq, t.bound = some rq → (rq.rid, rq.k) = (β.rid, k) ∧ (i, β, rq) ∈ L.bound := by
  obtain ⟨b, a1, a2, a3, -, -, a4⟩ := h.token _ t e
  obtain rfl := c.2.2.2 b a1 a2
  refine ⟨a1, a3, fun rq m => ⟨?_, (a4 rq m).2.2⟩⟩
  have := (a4 rq m).1
  simp only [Prod.mk.injEq, and_true] at this ⊢
  exact ⟨this.1.symm, this.2.symm⟩
/-- Batches stay named, and spent tokens stay as they are. -/
def Later (L L' : Log G) : Prop := (∀ β ∈ L.shapes, β ∈ L'.shapes) ∧ ∀ x t, L.token x = some t → t.spent → L'.token x = some t
theorem Closed.later {π} (c : Closed L π) (l : Later L L') : Closed L' π := by
  obtain ⟨b, a1, a2, a3⟩ := c
  exact ⟨b, l.1 b a1, a2, fun j m => (a3 j m).imp fun t e => ⟨l.2 _ t e.1 e.2, e.2⟩⟩
theorem Done.later (c : Done L i rq) (l : Later L L') : Done L' i rq := c.imp fun t e => ⟨l.2 _ t e.1 e.2.2, e.2⟩
theorem Passed.later {seen seen' pad ct} (p : Passed g A L seen pad rq ct) (l : Later L L') (e : L'.bound = L.bound)
    (m : ∀ x ∈ seen, x ∈ seen') : Passed g A L' seen' pad rq ct := by
  obtain ⟨⟨b, a1, a2, a3⟩, a4⟩ := p
  exact ⟨⟨b, l.1 b a1, a2, fun j h => m _ (a3 j h)⟩, fun β f => a4 β ⟨f.1, e ▸ f.2⟩⟩
theorem later_put {x t} (c : ∀ u, L.token x = some u → ¬ u.spent) (e : L'.token = update L.token x (some t))
    (m : ∀ β ∈ L.shapes, β ∈ L'.shapes) : Later L L' :=
  ⟨m, fun y u a b => by rw [e, update_of_ne fun z : y = x => c u (z ▸ a) b, a]⟩

/-! ## Lending, committing and looking -/
theorem Tie.lend (h : L.Inv) (T : Tie g A s L K K' Y) {j} (c : L.Fits β ∧ j ∈ (β.M \ β.S) \ G.C ∧ (β.rid, k, j) ∉ L.lent)
    (y : Pair) (δ : Share G) (ow ea) : Tie g A s { L with shapes := β :: L.shapes, lent := (β.rid, k, j) :: L.lent }
      { K with owed := ow, shown := update K.shown (β.rid, k) (K.shown (β.rid, k) + δ), sum := update K.sum (β.rid, k) (K.sum (β.rid, k) + y) }
      { K' with early := ea, shown := update K'.shown (β.rid, k) (K'.shown (β.rid, k) + δ) } (update Y (β.rid, k) (Y (β.rid, k) + y)) := by
  have l : Later L { L with shapes := β :: L.shapes, lent := (β.rid, k, j) :: L.lent } := ⟨fun _ => List.mem_cons_of_mem _, fun _ _ a _ => a⟩
  refine { T with sum := fun π => ?_, shown := fun π => ?_, said := fun π i rq ct m => ?_, charged := fun e m => ?_, hint := fun b rq f => ?_ }
  · refine (T.sum π).imp_left fun e => ?_
    by_cases z : π = (β.rid, k)
    · subst z; simp only [update_self, e]
    · simp only [update_of_ne z, e]
  · refine (T.shown π).imp (·.later l) (And.imp_left fun e => ?_)
    by_cases z : π = (β.rid, k)
    · subst z; simp only [update_self, e]
    · simp only [update_of_ne z, e]
  · exact ⟨(T.said π i rq ct m).1, (T.said π i rq ct m).2.later l rfl fun _ => id⟩
  · exact (T.charged e m).imp fun ct p => ⟨p.1.later l rfl fun _ => id, p.2⟩
  · have f' : Full L b rq := f
    have n : (rq.rid, rq.k) ≠ (β.rid, k) := fun z => by
      obtain ⟨z1, z2⟩ := Prod.mk.inj z
      obtain rfl := f'.eq h c.1 z1.symm
      exact c.2.2 (z1 ▸ z2 ▸ (f'.shape h).2.2 j c.2.1)
    exact (T.hint b rq f').trans (by simp only [update_of_ne n])
theorem Tie.commit (T : Tie g A s L K K' Y) {x} (c : L.token x = none) (v : Dig × Pad G.b) (a : ¬ (K.lost ∨ (x, v.1) ∈ K.seen)) :
    Tie g A s { L.put x ⟨v, none, false⟩ with shapes := β :: L.shapes }
      { K with shut := update K.shut x (some v.1), lost := K.lost ∨ (x, v.1) ∈ K.seen } K' Y := by
  have l : Later L { L.put x ⟨v, none, false⟩ with shapes := β :: L.shapes } :=
    later_put (fun u e => by rw [c] at e; cases e) rfl fun _ => List.mem_cons_of_mem _
  refine { T with
    alive := a, shut := fun y t e b => ?_, known := fun y t e b => ?_, shown := fun π => (T.shown π).imp_left (·.later l)
    said := fun π i rq ct m => ?_, charged := fun e m => ?_ }
  · by_cases z : y = x
    · subst z
      simp only [Log.put, update_self, Option.some.injEq] at e; subst e
      exact ⟨update_self .., fun m => a (.inr m)⟩
    · simp only [Log.put, update_of_ne z] at e ⊢; exact T.shut y t e b
  · by_cases z : y = x
    · subst z
      simp only [Log.put, update_self, Option.some.injEq] at e; subst e
      exact (b rfl).elim
    · simp only [Log.put, update_of_ne z] at e; exact T.known y t e b
  · exact ⟨(T.said π i rq ct m).1.later l, (T.said π i rq ct m).2.later l rfl fun _ => id⟩
  · exact (T.charged e m).imp fun ct p => ⟨p.1.later l rfl fun _ => id, p.2⟩
section Look
variable {sd : Party G → Seed} {seen : List (Label G × Dig)} {l : Prop}
  (hs : ∀ e, e ∈ seen ↔ e ∈ K.seen ∨ ∃ j ∈ β.S, e = ((rq.rid, rq.k, j), (comAt g K.cells (rq.rid, rq.k, j) (sd j)).1))
  (hl : l ↔ K.lost ∨ ∃ j ∈ β.S, Hit K (rq.rid, rq.k, j) (comAt g K.cells (rq.rid, rq.k, j) (sd j))) (a : ¬ l)
include hs hl a
theorem Tie.look (T : Tie g A s L K K' Y) : Tie g A s L { K with seen := seen, lost := l } K' Y := by
  have l : Later L L := ⟨fun _ => id, fun _ _ a _ => a⟩
  refine { T with alive := a, shut := fun y t e b => ⟨(T.shut y t e b).1, fun m => ?_⟩, said := fun π i rq ct m => ?_, charged := fun e m => ?_ }
  · rcases (hs _).1 m with m | ⟨j, m, z⟩
    · exact (T.shut y t e b).2 m
    · obtain ⟨z1, z2⟩ := Prod.mk.inj z
      exact a (hl.2 (.inr ⟨j, m, .inl (by rw [← z2, ← z1]; exact (T.shut y t e b).1)⟩))
  · exact ⟨(T.said π i rq ct m).1, (T.said π i rq ct m).2.later l rfl fun x m => (hs x).2 (.inl m)⟩
  · exact (T.charged e m).imp fun ct p => ⟨p.1.later l rfl fun x m => (hs x).2 (.inl m), p.2⟩
theorem Tie.passed (h : L.Inv) (T : Tie g A s L K K' Y) (m : β ∈ L.shapes) (r : β.rid = rq.rid) {ct c}
    (e : challengeAt A (hAt g) (comAt g K.cells) β.S rq sd = some (ct, c)) :
    Passed g A L seen K'.pad rq ct ∧ c = sampleInBall (hAt g ct) := by
  unfold challengeAt at e
  split_ifs at e with p
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨⟨⟨β, m, r, fun j z => (hs _).2 (.inr ⟨j, (mem_sdiff.1 z).1, by rw [p j (mem_sdiff.1 z).1]⟩)⟩, fun b f => ?_⟩, e1 ▸ e2.symm⟩
  obtain rfl := f.eq h (h.shapes β m) r
  rw [← e1, ctAt, highAt, w1Of_congr A fun j z => ?_]
  split_ifs with c
  · rw [comAt_none g (T.clean _ _ c), p j z]
  · obtain ⟨t, a1, a2, a3⟩ := f.token h (mem_sdiff.2 ⟨z, c⟩)
    by_contra n
    exact a (hl.2 (.inr ⟨j, z, .inr ⟨_, T.known _ t a1 (by simp [a2]), a3.trans (p j z).symm, Ne.symm n⟩⟩))
end Look
end HelpedWhiteout.Sessions.Store
