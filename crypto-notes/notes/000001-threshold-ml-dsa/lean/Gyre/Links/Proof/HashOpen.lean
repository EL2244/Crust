import Gyre.Links.Proof.HashTail
/-! # Tools for the test: parcels, keys and objections -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

variable {s : State p π} {b : Book p.N π} {r : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}

theorem wires_at {c : Core p π} {G} (W : Wf c G) {sid i e w j} (h : c.wires sid i e = some w) (hj : j ∉ p.C) : w j = (e j).bind c.wire := by
  by_cases hi : i ∈ p.C
  · have h' := h
    simp only [Core.wires, hi, if_true, Option.map_eq_some_iff] at h'
    obtain ⟨⟨k, w'⟩, hf, rfl⟩ := h'
    obtain rfl : k = (sid, i, e) := by simpa using List.find?_some hf
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hf)
    rw [(W.entry n _ _ _ _ hn).2.2.2]
    simp [hj, show j ≠ i from fun e => hj (e ▸ hi)]
  · simp only [Core.wires, hi, if_false] at h
    split_ifs at h
    exact (congrFun (Option.some.inj h) j).symm
theorem sight_some (c : Core p π) (sid) {i} (hi : i ∈ p.C) (e) : ((c.sight sid i e).wires sid i e).isSome := by
  unfold Core.sight
  split_ifs with h
  · simp [Core.wires, hi, List.find?_append]
  · simpa [hi, Option.isSome_iff_ne_none] using h
theorem calm_signed {o} (sid h σ) : Calm o (signed (p := p) enc sid h σ) := .map _ (.each fun _ => .elim trivial fun _ => calm_signedBy ..)
theorem ev_signed (sid h σ) : ev g z b (signed enc sid h σ) r =
    (∀ i, ∀ k ∈ h i, ∃ a ∈ σ i, peek z b (.verify i (enc (.head sid k)) a), r) := by
  unfold signed
  rw [ev_map, ev_each b (v := fun i => ∀ k ∈ h i, ∃ a ∈ σ i, peek z b (.verify i (enc (.head sid k)) a)) fun i => ?_]
  cases h i <;> simp [ev_signedBy]
theorem calm_opened {o} (j sid M D h w) : Calm o (opened (p := p) (π := π) j sid M D h w) := by
  refine Calm.bind (.each fun _ => .elim (.pure _) fun _ => .map _ (calm_hash _)) fun _ => ?_
  exact Calm.bind (.each fun _ => .elim (.pure _) fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩) fun _ => trivial
/-- After the public part of a test that passes, each header has parcels, among them the member's own, and its challenge is that of the table below. -/
theorem opened_post (hK : Keeps) (hr : Good g r) {j sid a M D} {h : Party p → Option (Head p)} {w} (hj : j ∉ p.C) (hb : r.1.batch sid = some a)
    (hh : ∀ i ∉ p.C, ∀ k ∈ h i, (r.1.wires sid i k.digests).isSome) (nb : ¬ (ev g z b (opened j sid M D h w) r).2.2.bad)
    (ok : (ev g z b (opened j sid M D h w) r).1.1) :
    (j ∈ D ∧ p.T ≤ #D ∧ ∀ i, (h i).elim (i ∉ D ∧ w i = none) fun _ => i ∈ D ∧ (M i).isSome ∧ (w i).isSome) ∧
    ∀ i, ∀ k ∈ h i, ∃ u, (ev g z b (opened j sid M D h w) r).2.1.wires sid i k.digests = some u ∧
      (ev g z b (opened j sid M D h w) r).1.2 i = g.1 (.deal a i u) ∧ u j = w i := by
  unfold opened at nb ok ⊢
  simp only [ev_bind, ev_pure] at nb ok ⊢
  have P₁ := ev_each_post (g := g) (z := z) b hK (f := fun i => (w i).elim (pure none) fun a => some <$> hash (.parcel a))
    (I := fun _ => True) (P := fun i e r => ∀ a ∈ w i, e.bind r.1.wire = some a) (fun _ _ _ _ _ => trivial)
    (fun i e _ _ q G _ a ha => by
      obtain ⟨e', he, q⟩ := Option.bind_eq_some_iff.1 (q a ha); rw [he]; exact G.wire q)
    (fun i r hr _ nb a ha => by rw [Option.mem_def.1 ha] at nb ⊢; exact hash_parcel hK hr a nb) hr trivial
  obtain ⟨G₁, -, -, g₁⟩ := ev_good (g := g) (z := z) b hK (each p.N fun i => (w i).elim (pure none) fun a => some <$> hash (.parcel a)) (r := r)
  generalize ev g z b (each p.N fun i => (w i).elim (pure none) fun a => some <$> hash (.parcel a)) r = u₁ at *
  obtain ⟨G₂, -, b₂, g₂⟩ := ev_good (g := g) (z := z) b hK (each p.N fun i => (h i).elim (pure 0) fun k => ask (.deal sid i k.digests)) (r := u₁.2)
  have n₁ := fun q => nb (b₂ q)
  have P₂ := ev_each_post (g := g) (z := z) b hK (f := fun i => (h i).elim (pure 0) fun k => ask (.deal sid i k.digests))
    (I := fun r => r.1.batch sid = some a ∧ ∀ i ∉ p.C, ∀ k ∈ h i, (r.1.wires sid i k.digests).isSome)
    (P := fun i γ r => ∀ k ∈ h i, ∃ u, r.1.wires sid i k.digests = some u ∧ γ = g.1 (.deal a i u))
    (fun _ _ q G _ => ⟨G.batch q.1, fun i hi k hk => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (q.2 i hi k hk); rw [G.wires hu]; rfl⟩)
    (fun _ _ _ _ q G _ k hk => (q k hk).imp fun _ q => ⟨G.wires q.1, q.2⟩)
    (fun i r _ q _ k hk => by
      rw [Option.mem_def.1 hk, Option.elim_some, ev_ask]
      have G := next_grows (g := g) hK r (.deal sid i k.digests)
      have : ((r.next g (.deal sid i k.digests)).1.wires sid i k.digests).isSome := by
        by_cases hi : i ∈ p.C
        · exact sight_some r.1 sid hi _
        · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (q.2 i hi k hk); rw [G.wires hu]; rfl
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 this
      exact ⟨u, hu, val_deal (G.batch q.1) hu⟩)
    (g₁ hr n₁) ⟨G₁.batch hb, fun i hi k hk => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hh i hi k hk); rw [G₁.wires hu]; rfl⟩ nb
  refine ⟨⟨ok.1, ok.2.1, fun i => ?_⟩, fun i k hk => ?_⟩
  · have := ok.2.2 i
    cases hi : h i <;> rw [hi] at this
    exacts [this, ⟨this.1, this.2.1, this.2.2.1⟩]
  · obtain ⟨u, hu, e⟩ := P₂ i k hk
    have := ok.2.2 i
    rw [Option.mem_def.1 hk] at this
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this.2.2.1
    obtain ⟨e', he, q⟩ := Option.bind_eq_some_iff.1 (P₁ n₁ i v hv)
    exact ⟨u, hu, e, by rw [wires_at (g₂ (g₁ hr n₁) nb).wf hu hj, ← this.2.2.2, he, hv]; exact G₂.wire q⟩
theorem calm_unmask (x : Proc p π) (sid i w a) : Calm true (unmask x sid i w a) := by
  unfold unmask; dsimp only
  generalize decide (w.spare = true ∨ (i ∈ x.objected ∧ a.isSome = true)) = sp
  cases sp
  · exact ⟨rfl, fun _ => ⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩⟩
  · exact ⟨by intros _ _ _ _; simp, fun _ => ⟨by intros _ _ _ _; simp, fun _ => trivial⟩⟩
theorem calm_unmaskR (x : Links.Proc p π.bare) (sid i w a) : Calm true (Links.unmask x sid i w a) := by
  unfold Links.unmask; dsimp only
  split_ifs <;> first | exact (calm_askR _).bind fun _ => (calm_askR _).bind fun _ => trivial |
    exact ⟨rfl, fun _ => (calm_askR _).bind fun _ => (calm_askR _).bind fun _ => trivial⟩
/-- The key that a member unmasks. -/
def opensTo (g : Tables p π) (z : Seeds p.N π) (dk : π.kem.DK) (j : Party p) (a : Batch p π.bare) (i : Party p) (κ : Digest)
    (spare : Bool) (e : π.kem.CT × Key) : Option Key :=
  let K := if spare then π.opens dk e.1 else peek z .empty (.decaps j e.1)
  let k : Key := e.2 - g.1 (.mask spare K e.1 a i j κ)
  if g.1 (.kappa k a i j) = κ then some k else none
def unmasked (g : Tables p π) (z : Seeds p.N π) (x : Proc p π) (a : Batch p π.bare) (i : Party p) (w : Parcel p π)
    (o : Option (π.kem.CT × Key)) : Option Key :=
  opensTo g z x.spare.2 x.party a i w.kappa (w.spare ∨ (i ∈ x.objected ∧ o.isSome))
    (if i ∈ x.objected then o.getD (w.ct, w.c) else (w.ct, w.c))
theorem ev_unmask {x : Proc p π} {sid a} (hs : r.1.entries.length < 2 ^ 300) (hb : r.1.batch sid = some a) (i w o) :
    ev g z b (unmask x sid i w o) r = (unmasked g z x a i w o, r) := by
  have e₁ := fun f K ct κ => (ev_quiet (g := g) (z := z) b hs (x := .mask f K ct sid i x.party κ) rfl).trans
    (congrArg (·, r) (val_mask hb f K ct i x.party κ))
  have e₂ := fun k => (ev_quiet (g := g) (z := z) b hs (x := .kappa k sid i x.party) rfl).trans (congrArg (·, r) (val_kappa hb k i x.party))
  unfold unmask unmasked opensTo; dsimp only
  generalize (if i ∈ x.objected then o.getD (w.ct, w.c) else (w.ct, w.c) : π.kem.CT × Key) = e
  generalize decide (w.spare = true ∨ (i ∈ x.objected ∧ o.isSome = true)) = sp
  cases sp
  · simp only [Bool.false_eq_true, if_false]
    erw [ev_bind, ev_use, ev_bind, e₁, ev_bind, e₂]; rfl
  · simp only [if_true, pure_bind]
    erw [ev_bind, e₁, ev_bind, e₂]; rfl
theorem evR_unmask {c n x y f} (T : Twins g c n x y f) (a i w o) : evR g z b₀ (Links.unmask y a i w o) = unmasked g z x a i w o := by
  have key : ∀ (sp : Bool) (e : π.bare.kem.CT × Key), evR g z b₀ (do
      let K ← if sp then pure (π.bare.opens y.spare.2 e.1) else Links.use (.decaps y.party e.1)
      let k : Key := e.2 - (← Links.ask (.mask sp K e.1 a i y.party w.kappa))
      pure (if (← Links.ask (.kappa k a i y.party)) = w.kappa then some k else none)) = opensTo g z y.spare.2 y.party a i w.kappa sp e := by
    intro sp e; cases sp <;> rfl
  unfold unmasked
  rw [← T.same.2.2.2.1, ← T.same.1, ← T.party]
  exact key _ _
theorem unmasked_fair {x : Proc p π} {a i u w o} (hi : i ∉ p.C) (hj : x.party ∉ p.C) (ho : i ∉ x.objected) (h : Fair g z a i u)
    (hw : u x.party = some w) : unmasked g z x a i w o ≠ none := by
  obtain ⟨h₁, h₂, k, h₃, h₄⟩ := h _ hj w hw
  have hk : (uniformKey p.C True z x.party (z.link i x.party).1).isSome := by
    simp only [uniformKey, Option.isSome_map, List.find?_isSome]
    exact ⟨i, List.mem_finRange i, by simp [hi]⟩
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 hk
  rw [hK, Option.getD_some] at h₄
  have e : peek z .empty (.decaps x.party w.ct) = K := by
    have : uniformKey p.C True z x.party w.ct = some K := h₂ ▸ hK
    exact (if_neg hj).trans (by rw [this]; rfl)
  unfold unmasked
  rw [if_neg ho, decide_eq_false (by simp [h₁, ho])]
  show (if g.1 (.kappa (w.c - g.1 (.mask false (peek z .empty (.decaps x.party w.ct)) w.ct a i x.party w.kappa)) a i x.party) = w.kappa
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
def signs (z : Seeds p.N π) (j : Party p) (n : ℕ) (q : Fin n → Prop) [DecidablePred q] (m : Fin n → Bytes) : PMF (Fin n → Option π.sig.Sig) :=
  each n fun i => if q i then signLaw z j (m i) else pure none
theorem law1_signs {j} (hj : j ∉ p.C) (n q) [DecidablePred q] (m) : law1 g z (each n fun i => if q i then use (.sign j (m i)) else pure none) (b, r) =
    (signs z j n q m).map fun σ => (σ, { b with signed := added j n q m b.signed }, r) := by
  induction n generalizing b with
  | zero => exact Eq.symm ((PMF.pure_map _ Fin.elim0).trans rfl)
  | succ n ih =>
    rw [each_succ, law1, lawWith_seq, signs, each_succ, added]
    split_ifs
    · rw [← law1, law1_sign hj, PMF.bind_map]
      simp only [bind, PMF.map_bind, Function.comp_def]
      refine congrArg _ (funext fun σ => (lawWith_seq _ _ _ _).trans ?_)
      rw [← law1, ih, PMF.bind_map]; simp only [pure, PMF.pure_map]; rfl
    · refine (PMF.pure_bind _ _).trans ((lawWith_seq _ _ _ _).trans ?_)
      rw [← law1, ih, PMF.bind_map]; simp only [bind, pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
theorem own_bind (c : Code p π α) (f : α → Code p π β) : own z' (c >>= f) = own z' c >>= fun a => own z' (f a) :=
  funext fun _ => Prog.serve_bind _ _ _ _
theorem law2_signs (F : Fine z z' enc enc₀) {j} (hj : j ∉ p.C) (n q) [DecidablePred q] (m w) :
    law2 g z enc₀ Γ H E (own z' (each n fun i => if q i then use (.sign j (m i)) else pure none)) d w =
    (signs z j n q m).map fun σ => ((σ, { d with book := { d.book with signed := added j n q m d.book.signed } }), w) := by
  induction n generalizing d with
  | zero => exact Eq.symm ((PMF.pure_map _ Fin.elim0).trans rfl)
  | succ n ih =>
    rw [each_succ, own_bind, law2_bind, signs, each_succ, added]
    split_ifs
    · rw [law2_sign F hj, PMF.bind_map]
      simp only [bind, PMF.map_bind, Function.comp_def]
      refine congrArg _ (funext fun σ => (congrArg (law2 g z enc₀ Γ H E · _ w) (own_bind _ _)).trans ((law2_bind _ _ _ _).trans ?_))
      rw [ih, PMF.bind_map]; simp only [pure, PMF.pure_map]; rfl
    · refine (PMF.pure_bind _ _).trans ((congrArg (law2 g z enc₀ Γ H E · _ w) (own_bind _ _)).trans ((law2_bind _ _ _ _).trans ?_))
      rw [ih, PMF.bind_map]; simp only [bind, pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
theorem lawR_signs {j} (hj : j ∉ p.C) (n) (q : Fin n → Prop) [DecidablePred q] (m) :
    lawR g z (each n fun i => if q i then Links.use (.sign j (m i)) else pure none) b₀ =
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
end Gyre.Links.Hashed
