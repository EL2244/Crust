import Gyre.Records.Proof.TypedTail
/-! # Tools for the test: parcels, keys and objections -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem wires_at {pub} {c : Core p π} {G} (W : Wf pub mat Γ H E c G) {sid i e w j} (h : c.wires sid i e = some w) (hj : j ∉ p.C) (hi : j ≠ i) :
    w j = c.wire sid i e j := by
  by_cases hc : i ∈ p.C
  · have h' := h
    simp only [Core.wires, hc, if_true, Option.map_eq_some_iff] at h'
    obtain ⟨⟨k, w'⟩, hf, rfl⟩ := h'
    obtain rfl : k = (sid, i, e) := by simpa using List.find?_some hf
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hf)
    rw [(W.entry n _ _ _ _ hn).2.2.2]
    simp [hj, hi]
  · simp only [Core.wires, hc, if_false] at h
    split_ifs at h
    exact (congrFun (Option.some.inj h) j).symm.trans (if_neg hi)
theorem wires_self {c : Core p π} {sid i e w} (h : c.wires sid i e = some w) (hi : i ∉ p.C) : w i = none := by
  simp only [Core.wires, hi, if_false] at h
  split_ifs at h
  exact (congrFun (Option.some.inj h) i).symm.trans (if_pos rfl)
/-- A parcel as the game below reads it. -/
def asWire (B : Batch p π) (r : ℕ) (i l : Party p) (a : Parcel π) : Wire p π.bare := ⟨(l, i) ∈ B.objections, a.ct, a.c, a.kappa, embed r a.item⟩
theorem calm_signed {o} (c sid h σ) : Calm o (signed (p := p) (π := π) enc c sid h σ) := .map _ (.each fun _ => .elim trivial fun _ => calm_signedBy ..)
/-- After the check of signatures, each header is logged with a signature that passes. -/
theorem signed_post (F : Fine Γ z z' enc enc₀) (hr : Good z.public mat Γ H E g r) {c sid} {h : Party p → Option (Head p)} {σ r'}
    (e : ev mat Γ H E g z b (signed enc c sid h σ) r = (True, r')) (nb : ¬ r'.2.bad) :
    ∀ i, ∀ k ∈ h i, ∃ v, Logged r' (.head sid (num c.com i) (k.lines c.com)) v ∧ ∃ a, holds z b c i (enc (.header, v)) a := by
  rw [signed, ev_map] at e
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
  intro i
  exact ev_each_post (mat := mat) (g := g) (z := z) b F.keeps
    (f := fun i => (h i).elim (pure True) fun k => signedBy enc c i .header (.head sid (num c.com i) (k.lines c.com)) (σ i)) (I := fun _ => True)
    (P := fun i q r => q → ∀ k ∈ h i, ∃ v, Logged r (.head sid (num c.com i) (k.lines c.com)) v ∧ ∃ a, holds z b c i (enc (.header, v)) a)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ q L a k hk => (q a k hk).imp fun _ q => ⟨q.1.mono L, q.2⟩)
    (fun i r hr _ nb q k hk => by
      rw [Option.mem_def.1 hk, Option.elim_some, ev_signedBy] at nb q ⊢
      exact ⟨_, hash_logged F hr _ nb, q.imp fun _ q => q.2⟩) hr trivial nb i (of_eq_true e₁ i)
theorem calm_gamma {o} (sid i e) : Calm o (gamma (p := p) (π := π) sid i e) := (calm_hash _).bind fun _ => calm_ask
theorem calm_opened {o} (c j n B D h w) : Calm o (opened (p := p) (π := π) c j n B D h w) :=
  Calm.bind (.each fun _ => calm_hash _) fun _ => Calm.bind (.each fun _ => .ite (.elim (.pure _) fun _ => calm_gamma ..) (.pure _)) fun _ => trivial
/-- After the public part of a test that passes, each header has parcels, among them the member's own, and its challenge is that of the table below. -/
theorem opened_post (F : Fine Γ z z' enc enc₀) (hr : Good z.public mat Γ H E g r) {j B} {a : Below p π} {D} {h : Party p → Option (Head p)}
    {w γ r'} (hj : j ∉ p.C)
    (hb : r.1.listing B.sid = some (a, B.objections)) (hl : ∀ i, (a.2 i).isSome = (listed B.M i).isSome)
    (hh : ∀ i ∉ p.C, ∀ k ∈ h i, (∀ e, a.1.com.f < e.val → k.sums e = 0) → (r.1.wires B.sid i k.digests).isSome)
    (e : ev mat Γ H E g z b (opened a.1.com j a.rows B D h w) r = ((True, γ), r')) (nb : ¬ r'.2.bad) :
    (j ∈ D ∧ a.1.com.T ≤ #D ∧ ∀ i, (h i).elim (i ∉ D ∧ w i = none) fun k => i ∈ D ∧ (a.2 i).isSome ∧ ((w i).isSome ∨ i = j) ∧
      (∀ e, a.1.com.f < e.val → k.sums e = 0) ∧ k.digests.length = (roll a.1.com a.2).length) ∧
    ∀ i, ∀ k ∈ h i, ∃ u, r'.1.wires B.sid i k.digests = some u ∧ γ i = g.1 (.deal a i u) ∧ u j = (w i).map (asWire B a.rows i j) := by
  unfold opened at e
  simp only [ev_bind, ev_pure] at e
  obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
  obtain ⟨e₂, rfl⟩ := Prod.mk.inj e₁
  have ok := of_eq_true e₂
  clear e e₁ e₂
  obtain ⟨cok, -, sub⟩ := batch_ok hr.wf (listing_batch hb)
  have form : ∀ i, ∀ k ∈ h i, i ∈ a.1.com.members ∧ ∀ e, a.1.com.f < e.val → k.sums e = 0 := fun i k hk => by
    have := ok.2.2.2 i
    rw [Option.mem_def.1 hk] at this
    exact ⟨sub i ((hl i).trans this.2.1), this.2.2.1⟩
  have P₁ := ev_each_post (mat := mat) (g := g) (z := z) b F.keeps (f := fun i => hash (.parcel (w i))) (I := fun _ => True)
    (P := fun i e r => Logged r (.parcel (w i)) e) (fun _ _ _ _ => trivial) (fun _ _ _ _ q L => q.mono L)
    (fun i r hr _ nb => hash_logged F hr _ nb) hr trivial
  obtain ⟨L₁, g₁⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps (each p.N fun i => hash (.parcel (w i))) (r := r)
  generalize ev mat Γ H E g z b (each p.N fun i => hash (.parcel (w i))) r = u₁ at *
  obtain ⟨L₂, g₂⟩ := ev_good (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b F.keeps
    (each p.N fun i => if a.1.com.Ok ∧ i ∈ a.1.com.members then (h i).elim (pure 0) fun k => gamma B.sid (num a.1.com i) k.digests else pure 0)
    (r := u₁.2)
  have n₁ := fun q => nb (L₂.bad q)
  have P₂ := ev_each_post (mat := mat) (g := g) (z := z) b F.keeps
    (f := fun i => if a.1.com.Ok ∧ i ∈ a.1.com.members then (h i).elim (pure 0) fun k => gamma B.sid (num a.1.com i) k.digests else pure 0)
    (I := fun r => r.1.batch B.sid = some a ∧ ∀ i ∉ p.C, ∀ k ∈ h i, (r.1.wires B.sid i k.digests).isSome)
    (P := fun i γ r => ∀ k ∈ h i, ∃ u, r.1.wires B.sid i k.digests = some u ∧ γ = g.1 (.deal a i u))
    (fun _ _ q L => ⟨L.grows.batch q.1, fun i hi k hk => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (q.2 i hi k hk); rw [L.grows.wires hu]; rfl⟩)
    (fun _ _ _ _ q L k hk => (q k hk).imp fun _ q => ⟨L.grows.wires q.1, q.2⟩)
    (fun i r hr q nb k hk => by
      rw [if_pos ⟨cok, (form i k hk).1⟩, Option.mem_def.1 hk, Option.elim_some, gamma, ev_bind, ev_hash, ev_quiet,
        next_plain (by exact id)] at nb ⊢
      have L := after_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) F.keeps r (.hash (.gamma B.sid (num a.1.com i) k.digests)) 0
        (g.2 (.hash (.gamma B.sid (num a.1.com i) k.digests)))
      obtain ⟨s₁, s₂⟩ := (gamma_step F.keeps hr B.sid (num a.1.com i) k.digests nb).2 a i (L.grows.batch q.1) (member_of cok (form i k hk).1)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (by
        by_cases hi : i ∈ p.C
        · exact s₁ hi
        · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (q.2 i hi k hk); exact Option.isSome_iff_exists.2 ⟨u, L.grows.wires hu⟩)
      exact ⟨u, hu, s₂ u hu⟩)
    (g₁ hr n₁) ⟨L₁.grows.batch (listing_batch hb), fun i hi k hk => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hh i hi k hk (form i k hk).2); rw [L₁.grows.wires hu]; rfl⟩ nb
  have jl : (a.2 j).isSome := by
    have := ok.2.2.2 j
    rcases e : h j with _ | k <;> rw [e] at this
    exacts [absurd ok.1 this.1, (hl j).trans this.2.1]
  refine ⟨⟨ok.1, ok.2.1, fun i => ?_⟩, fun i k hk => ?_⟩
  · have := ok.2.2.2 i
    cases hi : h i <;> rw [hi] at this
    exacts [this, ⟨this.1, (hl i).trans this.2.1, this.2.2.2.2.symm.imp (fun ⟨_, q, _⟩ => by rw [q]; rfl) id, this.2.2.1,
      roll_congr hl ▸ this.2.2.2.1⟩]
  · obtain ⟨u, hu, e⟩ := P₂ i k hk
    refine ⟨u, hu, e, ?_⟩
    by_cases ij : i = j
    · subst ij; rw [wires_self hu hj, ok.2.2.1]; rfl
    have := ok.2.2.2 i
    rw [Option.mem_def.1 hk] at this
    obtain ⟨v, hv, q₁, q₂⟩ := this.2.2.2.2.resolve_left ij
    have good := g₂ (g₁ hr n₁) nb
    have pv := get_parcel good ((P₁ n₁ i).mono L₂)
    rw [wires_at good.wf hu hj (Ne.symm ij), Option.mem_def.1 hv]
    rw [Option.mem_def.1 hv] at pv
    simp only [Core.wire, (L₁.trans L₂).grows.listing hb, roll_congr hl, q₂, Core.parcel, pv, seeded_same hl, q₁, jl, Option.bind_eq_bind,
      Option.bind_some, and_self, if_true]
    rfl
theorem calm_unmask (x : Proc p π) (B i w a) : Calm true (unmask x B i w a) := by
  unfold unmask; dsimp only
  generalize decide ((x.party, i) ∈ B.objections ∨ (i ∈ x.objected ∧ a.isSome = true)) = sp
  cases sp
  · exact ⟨rfl, fun _ => ⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩⟩
  · exact ⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩
theorem calm_unmaskR (x : Records.Proc p π.bare) (sid i w a) : Calm true (Records.unmask x sid i w a) := by
  unfold Records.unmask; dsimp only
  split_ifs <;> first | exact (calm_askR _).bind fun _ => (calm_askR _).bind fun _ => trivial |
    exact ⟨rfl, fun _ => (calm_askR _).bind fun _ => (calm_askR _).bind fun _ => trivial⟩
/-- The key that a member unmasks. -/
def opensTo (g : Tables p π) (z : Seeds p.N π) (dk : π.kem.DK) (j : Party p) (sl : Slot π) (a : Below p π) (i : Party p) (κ : Digest)
    (spare : Bool) (e : π.kem.CT × Key) : Option Key :=
  let K := if spare then π.opens dk e.1 else peek z .empty (.decaps sl e.1)
  let k : Key := e.2 - g.1 (.mask spare K e.1 a i j κ)
  if g.1 (.kappa k a i j) = κ then some k else none
def unmasked (g : Tables p π) (z : Seeds p.N π) (x : Proc p π) (a : Below p π) (i : Party p) (w : Wire p π.bare)
    (o : Option (π.kem.CT × Key)) : Option Key :=
  opensTo g z x.spare.2 x.party x.slot a i w.kappa (w.spare ∨ (i ∈ x.objected ∧ o.isSome))
    (if i ∈ x.objected then o.getD (w.ct, w.c) else (w.ct, w.c))
theorem ev_unmask {x : Proc p π} {B a i} (hp : r.1.pair B.sid (x.num i) (x.num x.party) = some (a, i, x.party)) (n w o) :
    ev mat Γ H E g z b (unmask x B i w o) r = (unmasked g z x a i (asWire B n i x.party w) o, r) := by
  have e₁ := fun f K ct κ => (ev_quiet (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b
    (x := .mask f K ct B.sid (x.num i) (x.num x.party) κ)).trans (congrArg (·, r) (val_mask hp f K ct κ))
  have e₂ := fun k => (ev_quiet (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) (z := z) b
    (x := .kappa k B.sid (x.num i) (x.num x.party))).trans (congrArg (·, r) (val_kappa hp k))
  have key : ∀ (sp : Bool) (e : π.kem.CT × Key), ev mat Γ H E g z b (do
      let K ← if sp then pure (π.opens x.spare.2 e.1) else use (.decaps x.slot e.1)
      let k : Key := e.2 - (← ask (.mask sp K e.1 B.sid (x.num i) (x.num x.party) w.kappa))
      pure (if (← ask (.kappa k B.sid (x.num i) (x.num x.party))) = w.kappa then some k else none)) r =
      (opensTo g z x.spare.2 x.party x.slot a i w.kappa sp e, r) := by
    intro sp e
    cases sp
    · simp only [Bool.false_eq_true, if_false]
      erw [ev_bind, ev_use, ev_bind, e₁, ev_bind, e₂]; rfl
    · simp only [if_true, pure_bind]
      erw [ev_bind, e₁, ev_bind, e₂]; rfl
  refine (key _ _).trans ?_
  simp only [unmasked, asWire, decide_eq_true_eq]; rfl
theorem evR_unmask {σ ap n x y f} (T : Twins g z σ ap r n x y f) (a i w o) : evR g z b₀ (Records.unmask y a i w o) = unmasked g z x a i w o := by
  have key : ∀ (sp : Bool) (e : π.bare.kem.CT × Key), evR g z b₀ (do
      let K ← if sp then pure (π.bare.opens y.spare.2 e.1) else Records.use (.decaps y.slot e.1)
      let k : Key := e.2 - (← Records.ask (.mask sp K e.1 a i y.party w.kappa))
      pure (if (← Records.ask (.kappa k a i y.party)) = w.kappa then some k else none)) = opensTo g z y.spare.2 y.party y.slot a i w.kappa sp e := by
    intro sp e; cases sp <;> rfl
  unfold unmasked
  rw [← T.same.2.2.2.2.1, ← T.same.1, ← T.party.1, ← T.party.2]
  exact key _ _
/-- A party draws once for a purpose, so two entries of one party and purpose lie in one slot. -/
theorem slot_once {σ : Drawn p π} (h : σ.Pairwise fun x y => ¬ (x.1 = y.1 ∧ x.2.1 = y.2.1)) {a a' : ℕ} {l u o o' k k'}
    (e : σ[a]? = some (l, u, o, k)) (e' : σ[a']? = some (l, u, o', k')) : a = a' := by
  obtain ⟨h₁, e⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨h₂, e'⟩ := List.getElem?_eq_some_iff.1 e'
  rcases lt_trichotomy a a' with q | q | q
  · exact absurd ⟨by rw [e, e'], by rw [e, e']⟩ (List.pairwise_iff_getElem.1 h a a' h₁ h₂ q)
  · exact q
  · exact absurd ⟨by rw [e, e'], by rw [e, e']⟩ (List.pairwise_iff_getElem.1 h a' a h₂ h₁ q)
/-- An honest member unmasks the key of an honest dealer, since the parcel was made for its own slot. -/
theorem unmasked_fair {pub} {σ : Drawn p π} {c : Core p π} {G} (W : Wf pub mat Γ H E c G) (once : σ.Pairwise fun x y => ¬ (x.1 = y.1 ∧ x.2.1 = y.2.1))
    {x : Proc p π} {a : Below p π} {i u w o o' ek} (hs : σ[x.slot.val]? = some (x.party, x.duty.purpose, o', ek))
    (hu : c.purpose x.duty.purpose = some a.1.purpose) (hj : x.party ∉ p.C) (ho : i ∉ x.objected) (h : Fairly g z σ c a i u)
    (hw : u x.party = some w) : unmasked g z x a i w o ≠ none := by
  obtain ⟨h₁, t, sl, k, ⟨v, o₁, e₁, e₂⟩, h₂, h₃, h₄⟩ := h _ hj w hw
  obtain rfl : v = x.duty.purpose := W.inj _ _ (.purpose a.1.purpose) trivial (purpose_get.1 e₂) (purpose_get.1 hu)
  obtain rfl : sl = x.slot := Fin.ext (slot_once once e₁ hs)
  have hk : (uniformKey True z x.slot (z.link t x.slot).1).isSome := by
    simp only [uniformKey, Option.isSome_map, List.find?_isSome]
    exact ⟨t, List.mem_finRange t, by simp⟩
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 hk
  rw [hK, Option.getD_some] at h₄
  have e : peek z .empty (.decaps x.slot w.ct) = K := by
    have : uniformKey True z x.slot w.ct = some K := h₂ ▸ hK
    show Option.getD _ _ = K
    rw [this]; rfl
  unfold unmasked
  rw [if_neg ho, decide_eq_false (by simp [h₁, ho])]
  show (if g.1 (.kappa (w.c - g.1 (.mask false (peek z .empty (.decaps x.slot w.ct)) w.ct a i x.party w.kappa)) a i x.party) = w.kappa
    then _ else none) ≠ none
  rw [e, if_pos (by rw [sub_eq_of_eq_add h₄]; exact h₃.symm)]
  simp

/-! ## A loop of signatures -/
def added (j : Party p) : (n : ℕ) → (Fin n → Prop) → (Fin n → Bytes) → List (Party p × Bytes) → List (Party p × Bytes)
  | 0, _, _, l => l
  | n + 1, q, m, l => added j n (fun i => q i.succ) (fun i => m i.succ) (if q 0 then (j, m 0) :: l else l)
theorem mem_added {j : Party p} {n q m l y} : y ∈ added j n q m l ↔ y ∈ l ∨ ∃ i, q i ∧ y = (j, m i) := by
  induction n generalizing l with
  | zero => simp [added]
  | succ n ih => rw [added, ih, Fin.exists_fin_succ]; split_ifs with h <;> simp [h, or_comm, or_assoc, or_left_comm]
theorem lawR_signs {j} (hj : j ∉ p.C) (n) (q : Fin n → Prop) [DecidablePred q] (m) :
    lawR g z (each n fun i => if q i then Records.use (.sign j (m i)) else pure none) b₀ =
    .pure (fun i => if q i then some () else none, { b₀ with signed := added j n q m b₀.signed }) := by
  induction n generalizing b₀ with
  | zero => exact congrArg (fun a => PMF.pure (a, b₀)) (funext fun i => i.elim0)
  | succ n ih =>
    rw [each_succ, lawR, lawWith_seq, added]
    have e : ∀ a, a = (if q 0 then some () else none) → (Fin.cons a fun i : Fin n => if q i.succ then some () else none) =
      fun i : Fin (n + 1) => if q i then some () else none := fun a ha => ha ▸ Fin.cons_self_tail fun i => if q i then some () else none
    split_ifs with h
    · rw [← lawR, lawR_sign hj, PMF.pure_bind, lawWith_seq, ← lawR, ih, PMF.pure_bind]
      exact congrArg (fun a => PMF.pure (a, _)) (e (some ()) (if_pos h).symm)
    · refine (PMF.pure_bind _ _).trans ?_
      rw [lawWith_seq, ← lawR, ih, PMF.pure_bind]
      exact congrArg (fun a => PMF.pure (a, _)) (e none (if_neg h).symm)
/-- Both sides sign the same objections, each against a key that is no honest party's. -/
theorem objections_bind (F : Fine Γ z z' enc enc₀) {ek : π.kem.EK} {j} (hj : j ∉ p.C) {n} (ι : Fin n → Option π.sig.PK) (q : Fin n → Prop)
    [DecidablePred q] (hq : ∀ i, q i → ∀ l ∉ p.C, ι i ≠ some (z.public l)) {b r d} (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀)
    {f : (Fin n → Option π.sig.Sig) → Code p π (α × State p π)} {f' : (Fin n → Option π.sig.Sig) → Ex p π α}
    (next : ∀ σ b' r' d', Later r r' → Rel mat Γ H E g z enc enc₀ s (b', r') d' t b₀ → d'.faces = d.faces →
      Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f σ) (b', r')) (law2 Γ H E g z enc₀ (f' σ) d' (t, b₀))) :
    let c := each n fun i => if q i then signOn enc j .objection (.objection ek (ι i)) else pure none
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (c >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E c >>= f') d (t, b₀)) := by
  induction n generalizing b r d with
  | zero => exact next _ b r d (.refl _) h rfl
  | succ n ih =>
    simp only [each_succ, own_bind, LawfulMonad.bind_assoc]
    have rest := fun σ₀ {b r' d'} (L : Later r r') (e : d'.faces = d.faces) (h' : Rel mat Γ H E g z enc enc₀ s (b, r') d' t b₀) =>
      ih (fun i => ι i.succ) (fun i => q i.succ) (fun i => hq i.succ) h' (f := fun v => f (Fin.cons σ₀ v)) (f' := fun v => f' (Fin.cons σ₀ v))
        fun σ b' r'' d'' L' h'' e' => next _ b' r'' d'' (L.trans L') h'' (e'.trans e)
    split_ifs with h0
    · simp only [signOn, own_bind, LawfulMonad.bind_assoc]
      refine public_bind F h (calm_hash _) fun v r' d' e nb L h' hf => ?_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [law1, lawWith_seq, ← law1, law1_sign hj, PMF.bind_map, law2_bind, law2_sign F hj, PMF.bind_map]
      refine ((Coupled.refl _).bind fun σ _ e => ?_).mono (fun _ _ q => q) (one_mul 1).le (add_zero 0).le
      subst e
      exact rest σ L hf (h'.rebook (h'.books.sign (fun _ q => q) ⟨ek, ι 0, hash_logged F h.good _ nb, hq 0 h0⟩))
    · exact rest none (.refl _) rfl h
end Gyre.Records.Typed
