import Gyre.Links.Proof.HashDealTools
import Gyre.Links.Proof.HashTail
/-! # The move deal -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
variable {s : State p π} {b : Book p.N π} {r : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}

section Data
variable (g) (a : Batch p π.bare) (j : Party p) (M : Hellos p π) (fl : Party p → Bool) (L : Party p → Option (π.kem.CT × Key))
  (k : Party p → Key)
def dκ (l : Party p) : Digest := g.1 (.kappa (k l) a j l)
def dS (l : Party p) : Rows p Fq := trim a.rows (g.1 (.stream (k l) a j l))
def dC : Rows p (Poly p) := fun t => through a.2 j (dS g a j k · t)
def dW : Wires p π.bare := fun l => ((M l).bind fun _ => L l).map fun e =>
  ⟨fl l, e.1, k l + g.1 (.mask (fl l) e.2 e.1 a j l (dκ g a j k l)), dκ g a j k l, fun t => (dC g a j k t).at l - dS g a j k l t⟩
def dH : Links.Head p π.bare := ⟨dW g a j M fl L k, (header a.rows (dC g a j k) (g.1 (.deal a j (dW g a j M fl L k)))).sigma,
  g.1 (.deal a j (dW g a j M fl L k))⟩
def dF : List Key := (List.finRange p.N).filterMap fun l => ((M l).bind fun _ => L l).bind fun e => if fl l then some e.2 else none
def Sized : Prop := p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧ ∀ l, (M l).isSome → (L l).isSome
end Data
theorem lawR_seq {c : Links.Code p π.bare α} (h : Calm false c) (f : α → Links.Code p π.bare β) (u) :
    lawR g z (c >>= f) u = lawR g z (f (evR g z u c)) u := by rw [lawR, lawWith_seq, ← lawR, lawR_calm h, PMF.pure_bind]
theorem lawR_seq' {c : Links.Code p π.bare α} {f : α → Links.Code p π.bare β} {u} (a : α) (h : Calm false c) (e : evR g z u c = a) :
    lawR g z (c >>= f) u = lawR g z (f a) u := e ▸ lawR_seq h f u
theorem law1_seq' {c : Code p π α} {f : α → Code p π β} {b r} (a : α) (r') (h : Calm false c) (e : ev g z b c r = (a, r')) :
    law1 g z (c >>= f) (b, r) = law1 g z (f a) (b, r') := by rw [law1, lawWith_seq, ← law1, law1_calm h, PMF.pure_bind, e]
theorem law1_seq {c : Code p π α} (h : Calm false c) (f : α → Code p π β) (b r) :
    law1 g z (c >>= f) (b, r) = law1 g z (f (ev g z b c r).1) (b, (ev g z b c r).2) := by
  rw [law1, lawWith_seq, ← law1, law1_calm h, PMF.pure_bind]
theorem real_deal {n} {y : Links.Proc p π.bare} {M : Hellos p π} {M₀ sp} {fl : Party p → Bool} {ob₀ : Sigs p π.bare} (hj : y.party ∉ p.C)
    (hm : y.members = none) (hn : M₀ y.party = some n) (hl : ∀ i, (M₀ i).isSome = (M i).isSome)
    (hh : ∀ i, ∀ m ∈ M₀ i, peek (lower z) b₀ (.verify i (enc₀ (.hello m y.job (sp i))) ()))
    (ho : ∀ l, ((ob₀ l).isSome ∧ peek (lower z) b₀ (.verify l (enc₀ (.objection y.party)) ())) ↔ fl l) :
    lawR g z (Links.deal enc₀ n y M₀ sp (fun _ => some ()) ob₀) b₀ =
      (lawR g z (each p.N fun l => if fl l then some <$> closed (π.bare.kem.encaps (sp l)) else Links.use (.link y.party l)) b₀).bind fun L =>
        if Sized M L.1 then (unif (Party p → Key)).bind fun k =>
          let h := dH g (y.job, M₀) y.party M fl L.1 k
          .pure (({ head := some h, sigs := fun _ => some () },
            { y with members := some (M₀, sp), out := k, own := some h, fresh := dF M fl L.1 }),
            { L.2 with signed := (y.party, enc₀ (.head (y.job, M₀) h)) :: L.2.signed })
        else .pure (({}, y), L.2) := by
  unfold Links.deal Links.checkList
  simp only [bind_assoc]
  rw [lawR_seq (.each fun _ => .elim (.pure _) fun _ => calm_signedByR ..), lawR_seq (.each fun _ => calm_signedByR ..)]
  simp only [evR_each, evR_signedBy, ho]
  rw [lawR, lawWith_seq]
  refine congrArg _ (funext fun L => ?_)
  have hok : ∀ i, evR g z b₀ ((M₀ i).elim (pure True) fun m => Links.signedBy enc₀ i (.hello m y.job (sp i)) (some ())) := fun i => by
    cases hi : M₀ i with
    | none => trivial
    | some m => exact hh i m hi
  simp only [pure_bind, hm, hn, hl, hok, true_and, implies_true]
  by_cases hs : Sized M L.1
  · rw [if_pos hs]; rw [if_pos (by exact hs)]
    dsimp only
    rw [lawWith_sample_seq]
    refine congrArg _ (funext fun k => ?_)
    refine (lawR_seq' (dκ g (y.job, M₀) y.party k) (.each fun _ => calm_askR _) (evR_each _ _)).trans ?_
    refine (lawR_seq' (dS g (y.job, M₀) y.party k) (.each fun _ => .map _ (calm_askR _)) (evR_each _ _)).trans ?_
    unfold Links.publish
    refine (lawR_seq' (dW g (y.job, M₀) y.party M fl L.1 k) (.each fun _ => .elim (.pure _) fun _ => .map _ (.map _ (calm_askR _)))
      ((evR_each _ _).trans (funext fun l => ?_))).trans ?_
    · have := hl l
      unfold dW
      cases h₀ : M₀ l <;> cases h₁ : M l <;> simp only [h₀, h₁, Option.isSome_none, Option.isSome_some, reduceCtorEq] at this <;>
        cases L.1 l <;> simp only [Bool.decide_eq_true] <;> rfl
    refine (lawR_seq' (g.1 (.deal (y.job, M₀) y.party (dW g (y.job, M₀) y.party M fl L.1 k))) (calm_askR _) rfl).trans ?_
    refine (lawWith_seq _ _ _ _).trans ?_
    rw [← lawR, lawR_sign hj, PMF.pure_bind]
    have hf : (List.finRange p.N).filterMap (fun l => ((M₀ l).bind fun _ => (L.1 l).map (decide (fl l = true), ·)).bind
        fun e => if e.1 then some e.2.2 else none) = dF M fl L.1 := by
      unfold dF; congr 1; funext l
      have := hl l
      cases h₀ : M₀ l <;> cases h₁ : M l <;> simp only [h₀, h₁, Option.isSome_none, Option.isSome_some, reduceCtorEq] at this <;>
        cases L.1 l <;> simp only [Bool.decide_eq_true] <;> rfl
    rw [← hf]; rfl
  · rw [if_neg hs]; rw [if_neg (by exact hs)]; rfl
def parcels (w : Wires p π.bare) : Code p π (Digests p) := each p.N fun l => (w l).elim (pure none) fun a => some <$> hash (.parcel a)
theorem calm_parcels {o} (w : Wires p π.bare) : Calm o (parcels w) := .each fun _ => .elim (.pure _) fun _ => .map _ (calm_hash _)
def lastH (enc : Text p π → Bytes) (x : Proc p π) (M : Hellos p π) (sid : Digest) (k : Party p → Key) (w : Wires p π.bare) (h : Head p)
    (fresh : List Key) : Code p π (Sent p π × Proc p π) := do
  let σ ← use (.sign x.party (enc (.head sid h)))
  pure ({ head := some (h, w), sigs := fun _ => σ }, { x with batch := some (sid, M), out := k, own := some (h, w), fresh })
theorem hashed_deal {x : Proc p π} {M ha o a}
    (hv : (ev g z b (vetted enc x.job M ha o) r).1) (hx : x.batch = none) (hM : M x.party = some (x.nonce, x.spare.1)) {sid r₁}
    (hs : sid = g.2 (.hash (.list x.job M {y | (o y.1 y.2).isSome}))) (hr : r₁ = r.next g (.hash (.list x.job M {y | (o y.1 y.2).isSome})))
    (hb : r₁.1.batch sid = some a) (short : r₁.1.entries.length < 2 ^ 300) (hj : r₁.1.job x.job = some a.1)
    (hl : ∀ i, (a.2 i).isSome = (M i).isSome) :
    ∃ (f : Party p → Code p π (Option (π.kem.CT × Key))) (K : (Party p → Option (π.kem.CT × Key)) → Code p π (Sent p π × Proc p π)),
      law1 g z (deal enc x M ha o) (b, r) = law1 g z (each p.N f >>= K) (b, r₁) ∧
      (∀ l, f l = ((M l).bind fun m => (o l x.party).map fun _ => m).elim (use (.link x.party l)) fun m =>
        some <$> closed (π.kem.encaps m.2)) ∧
      ∀ L b', law1 g z (K L) (b', r₁) = if Sized M L then (unif (Party p → Key)).bind fun k =>
          let w := dW g a x.party M (fun l => (o l x.party).isSome) L k
          let e := ev g z b' (parcels w) r₁
          law1 g z (lastH enc x M sid k w ⟨e.1, (header a.rows (dC g a x.party k)
            (val g (e.2.1.before (.deal sid x.party e.1)) (.deal sid x.party e.1))).sigma⟩ (dF M (fun l => (o l x.party).isSome) L))
            (b', e.2.next g (.deal sid x.party e.1))
        else .pure (({}, x), b', r₁) := by
  refine ⟨?f, ?K, ?h₁, fun l => ?h₃, fun L b' => ?h₂⟩
  case h₁ =>
    unfold deal
    refine (law1_seq' _ r (calm_vetted ..) (Prod.ext rfl (ev_vetted ..).1)).trans ?_
    rw [if_neg (not_not.2 ⟨hx, hM, hv⟩)]
    exact law1_seq' sid r₁ (calm_hash _) (by rw [hs, hr]; rfl)
  case h₃ => cases M l <;> cases o l x.party <;> rfl
  case h₂ =>
    dsimp only
    by_cases hz : Sized M L
    · rw [if_pos hz, if_neg (by exact not_not.2 hz)]
      refine (lawWith_sample_seq _ _ _ _).trans (congrArg _ (funext fun k => ?_))
      refine (law1_seq' (dκ g a x.party k) r₁ (.each fun _ => calm_ask) (ev_each _ fun l => ?_)).trans ?_
      · rw [ev_quiet _ short rfl, val_kappa hb]; rfl
      refine (law1_seq' (dS g a x.party k) r₁ (.each fun _ => .map _ calm_ask) (ev_each _ fun l => ?_)).trans ?_
      · rw [ev_map, ev_quiet _ short rfl, val_stream hb, ← rows_eq hj hl]; rfl
      have hc : (fun t => through (listed M) x.party (dS g a x.party k · t)) = dC g a x.party k := by
        funext t; simp only [dC, through, seeded_eq hl]
      refine (law1_seq' (dW g a x.party M (fun l => (o l x.party).isSome) L k) r₁
        (.each fun _ => .elim (.pure _) fun _ => .map _ (.map _ calm_ask)) (ev_each _ fun l => ?_)).trans ?_
      · unfold dW
        cases (M l).bind fun _ => L l with
        | none => rfl
        | some e =>
          simp only [Option.elim_some, masked, ev_map, ev_quiet _ short (x := .mask ..) rfl, val_mask hb, ← hc]; rfl
      refine (law1_seq (calm_parcels _) _ _ _).trans ?_
      refine (law1_seq calm_ask _ _ _).trans ?_
      rw [ev_ask, hc, ← rows_eq hj hl]; rfl
    · rw [if_neg hz, if_pos (by exact hz)]; rfl
theorem parcels_post (hK : Keeps) (h : Good g r) (w : Wires p π.bare) (nb : ¬ (ev g z b (parcels w) r).2.2.bad) {sid j} (hj : j ∉ p.C) :
    (ev g z b (parcels w) r).2.1.wires sid j (ev g z b (parcels w) r).1 = some w := by
  have P := ev_each_post (g := g) (z := z) b hK (f := fun l => (w l).elim (pure none) fun a => some <$> hash (.parcel a))
    (P := fun l (e : Option Digest) r => e.bind r.1.wire = w l ∧ ∀ a ∈ e, (r.1.wire a).isSome) (I := fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun l e r r' k G _ => by
      cases e with
      | none => exact ⟨k.1, fun _ h => by cases h⟩
      | some a =>
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (k.2 a rfl)
        exact ⟨(G.wire hu).trans (hu.symm.trans k.1), fun _ h => by cases h; rw [G.wire hu]; rfl⟩)
    (fun l r hr _ nb => by
      cases hw : w l with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some a =>
        rw [hw] at nb
        have := hash_parcel hK hr a nb
        exact ⟨this, fun _ h => by cases h; exact Option.isSome_iff_exists.2 ⟨a, this⟩⟩) h trivial nb
  unfold Core.wires
  rw [if_neg hj, if_pos (by exact fun l => (P l).2)]
  exact congrArg some (funext fun l => (P l).1)
theorem next_deal (r : Rec p π) {sid j e} (hj : j ∉ p.C) : r.1.before (.deal sid j e) = r.1 ∧ (r.next g (.deal sid j e)).1 = r.1 := by
  have : r.1.before (.deal sid j e) = r.1 := by simp [Core.before, Core.sight, hj]
  exact ⟨this, by simp [Rec.next, Core.after, In.digest, this]⟩
theorem law1_state {γ : Type} (φ : β → γ) (c : Code p π (α × β)) (u) :
    PMF.map (fun r => ((r.1.1, φ r.1.2), r.2)) (law1 g z c u) = law1 g z ((fun y => (y.1, φ y.2)) <$> c) u := by
  rw [law1, law1, lawWith_map]
theorem mirrors_deal (F : Fine z z' enc enc₀) (n M ha o) : Mirrors g z z' enc enc₀ Γ H E (.deal n M ha o) := by
  rintro s ⟨b, r⟩ d t b₀ h
  have stay : Coupled (Alike g z enc enc₀) 1 0 (PMF.pure ((({} : Sent p π), s), b, r)) (PMF.pure ((({} : Sent p π), d), t, b₀)) :=
    Coupled.pure (.inr ⟨rfl, h⟩)
  unfold mimic
  rw [law2_bind, law2_get, PMF.pure_bind]
  rcases hx : s.procs[n]? with _ | x
  · have hf : d.faces[n]? = none := by simpa [h.length.2] using hx
    simp only [drive, Move.proc, hx, hf]; exact stay
  obtain ⟨y, f, hy, hf, T⟩ := h.procs _ _ hx
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := T.face
  obtain ⟨fp, fj, fh, fb, fo, fV⟩ := f
  dsimp only at f₁ f₂ f₃ f₄ f₅
  subst f₁ f₂ f₃ f₄ f₅
  have hc : ({ d with core := r.1 } : Desk p π) = d := by cases d; cases h.core; rfl
  simp only [drive, Move.proc, hx, hf]
  rw [law2_bind, law2_own F (calm_vetted ..) h.books h.core, PMF.pure_bind, (ev_vetted ..).1, hc]
  dsimp only
  by_cases hv : x.batch = none ∧ M x.party = some (x.nonce, x.spare.1) ∧ (ev g z b (vetted enc x.job M ha o) r).1
  swap
  · rw [if_pos hv, law1, lawWith_map, ← law1]
    unfold deal
    rw [law1_seq' _ r (calm_vetted ..) (Prod.ext rfl (ev_vetted ..).1), if_pos hv]
    refine (PMF.pure_map _ _).symm ▸ ?_
    dsimp only
    rw [set_same hx]; exact stay
  obtain ⟨hb, hM, hv'⟩ := hv
  have V := (ev_vetted ..).2 hv'
  rw [if_neg (not_not.2 ⟨hb, hM, hv'⟩), law2_bind, law2_hash F h.books h.core, PMF.pure_bind, law2_bind, law2_get, PMF.pure_bind]
  dsimp only
  generalize hO : ({y | (o y.1 y.2).isSome} : Finset (Party p × Party p)) = O
  by_cases nb : (r.next g (.hash (.list x.job M O))).2.bad
  · unfold deal
    rw [map_bind, law1_seq' _ r (calm_vetted ..) (Prod.ext rfl (ev_vetted ..).1), if_neg (not_not.2 ⟨hb, hM, hv'⟩), map_bind, hO,
      law1_seq (calm_hash _)]
    exact coupled_bad F.keeps _ nb _ fun _ _ k => .inl k
  obtain ⟨M₀, e₁, e₂, e₃, e₄⟩ := hash_list F h.good h.books T.job V hM T.nonce T.honest O (by simp [← hO]) nb
  have h₁ := h.ev F.keeps (calm_hash (o := false) (.list x.job M O)) nb
  simp only [ev_hash] at h₁
  have G₁ := next_grows (g := g) F.keeps r (.hash (.list x.job M O))
  obtain ⟨lf, K, k₁, k₂, k₃⟩ := hashed_deal (a := (y.job, M₀)) hv' hb hM (by rw [hO]) (by rw [hO]) e₁ h₁.short (G₁.job T.job) e₂
  generalize r.next g (.hash (.list x.job M O)) = r₁ at *
  generalize g.2 (.hash (.list x.job M O)) = sid at *
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆⟩ := T.idle hb
  have hob : ∀ l, (o l x.party).isSome → peek (lower z) b₀ (.verify l (enc₀ (.objection x.party)) ()) ∧ (M l).isSome ∧ l ∈ p.C := by
    intro l hl
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨a₁, a₂, -⟩ := V.2 l _ σ hσ
    have hC : l ∈ p.C := by_contra fun hC => T.honest (h.books.honest F.inj hC a₁).1
    exact ⟨h.books.passes a₁ fun k => absurd hC k, a₂, hC⟩
  have hR := real_deal (g := g) (z := z) (enc₀ := enc₀) (b₀ := b₀) (n := n) (y := y) (M := M) (M₀ := M₀)
    (sp := fun i => ((M i).getD (x.nonce, x.spare.1)).2) (fl := fun l => (o l x.party).isSome)
    (ob₀ := fun l => (o l x.party).map fun _ => ()) (T.party ▸ T.honest) i₁ (T.party ▸ e₃) e₂
    (fun i m hm => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((e₂ i).symm.trans (Option.isSome_iff_exists.2 ⟨m, hm⟩))
      obtain ⟨σ, hσ⟩ := V.1 i u hu
      refine h.books.passes hσ fun hi => ?_
      simpa only [hu, Option.getD_some] using e₄ i hi u hu m hm)
    (fun l => by
      rw [T.party]
      have e : ((o l x.party).map fun _ => (() : π.bare.sig.Sig)).isSome = (o l x.party).isSome := Option.isSome_map
      exact ⟨fun k => e ▸ k.1, fun k => ⟨e ▸ k, (hob l k).1⟩⟩)
  simp only [e₁]
  rw [law2_bind, law2_move]
  simp only [Links.drive, Links.Move.proc, hy]
  rw [lawR, lawWith_map, ← lawR, hR, law1, lawWith_map, ← law1, k₁, law1, lawWith_seq]
  simp only [PMF.map_bind, PMF.bind_bind]
  have hL := each_coupled (g := g) (z := z) (f := lf)
    (f₀ := fun l => if (o l x.party).isSome then some <$> closed (π.bare.kem.encaps ((M l).getD (x.nonce, x.spare.1)).2)
      else Links.use (.link y.party l))
    (P := fun l e => l ∉ p.C → e = some ((z.link x.party l).1, (uniformKey p.C True z l (z.link x.party l).1).getD (z.link x.party l).2))
    (I := Linked b b₀ r₁) (fun l u u₀ hI => by
      rw [k₂ l]
      by_cases hl : (o l x.party).isSome
      · obtain ⟨-, a₂, a₃⟩ := hob l hl
        obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hl
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 a₂
        split_ifs
        rw [hσ, hm]
        exact encaps_coupled m.2 (P := fun e => l ∉ p.C → e = _) (fun _ k => absurd a₃ k) hI
      · split_ifs
        rw [Option.not_isSome_iff_eq_none.1 hl, T.party]
        have : ((M l).bind fun m => (none : Option π.sig.Sig).map fun _ => m) = none := by cases M l <;> rfl
        rw [this]
        exact link_coupled h.books.below T.honest l hI) (u := (b, r₁)) (u₀ := b₀) ⟨rfl, rfl, rfl, rfl, rfl, h.books.links⟩
  refine (hL.bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ k => k) (by simp) (by simp)
  rintro ⟨L, b', r'⟩ ⟨L₀, b₀'⟩ ⟨(rfl : L = L₀), hP, l₁, l₂, (rfl : r' = r₁), l₄, l₅, l₆⟩
  dsimp only at l₁ l₂ l₄ l₅ l₆ hP ⊢
  have B' : Books g z enc enc₀ r'.1 b' d.book b₀' :=
    ⟨h.books.enrolled.trans l₁.symm, h.books.signed.trans l₂.symm, l₆, fun i => by rw [l₄, l₁]; exact h.books.below i,
      fun u hu => by rw [l₅]; exact h₁.books.texts u (l₂ ▸ hu)⟩
  have h₂ := h₁.rebook B'
  rw [← law1, k₃]
  by_cases hz : Sized M L
  swap
  · rw [if_neg hz, if_neg hz]
    simp only [PMF.pure_map, PMF.pure_bind, set_same hx, set_same hy]
    exact Coupled.pure (.inr ⟨rfl, h₂⟩)
  rw [if_pos hz, if_pos hz]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.pure_map, PMF.pure_bind]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ k => k) (by simp) (by simp)
  rintro k _ rfl
  rw [T.party]
  generalize hw : dW g (y.job, M₀) x.party M (fun l => (o l x.party).isSome) L k = w
  have hH : dH g (y.job, M₀) x.party M (fun l => (o l x.party).isSome) L k =
      ⟨w, (header (Links.Batch.rows (y.job, M₀)) (dC g (y.job, M₀) x.party k) (g.1 (.deal (y.job, M₀) x.party w))).sigma,
        g.1 (.deal (y.job, M₀) x.party w)⟩ := by rw [← hw]; rfl
  rw [hH, law1_state fun y : Proc p π => ({ s with procs := s.procs.set n y } : State p π)]
  dsimp only
  by_cases nb₃ : ((ev g z b' (parcels w) r').2.next g (.deal sid x.party (ev g z b' (parcels w) r').1)).2.bad
  · exact coupled_bad F.keeps _ nb₃ _ fun _ _ k => .inl k
  have nb₂ := fun k => nb₃ (next_bad F.keeps _ _ k)
  have h₃ := h₂.ev F.keeps (calm_parcels (o := false) w) nb₂
  have G₂ := (ev_good (g := g) (z := z) b' F.keeps (parcels w) (r := r')).1
  have hW := parcels_post (z := z) (b := b') F.keeps h₂.good w nb₂ (sid := sid) T.honest
  have h₄ := h₃.ev F.keeps (calm_ask (o := false) (x := .deal sid x.party (ev g z b' (parcels w) r').1)) nb₃
  rw [ev_ask] at h₄
  rw [law2_bind, show (each p.N fun l => (w l).elim (pure none) fun a => some <$> hash (.parcel a)) = parcels w from rfl,
    law2_own F (r := r') (calm_parcels w) (by exact B') rfl, PMF.pure_bind, law2_bind, law2_sign F T.honest,
    (next_deal (g := g) _ T.honest).1, val_deal (G₂.batch e₁) hW]
  have hcore := (next_deal (g := g) (ev g z b' (parcels w) r').2 (sid := sid) (e := (ev g z b' (parcels w) r').1) T.honest).2
  generalize (ev g z b' (parcels w) r').2.next g (.deal sid x.party (ev g z b' (parcels w) r').1) = r₃ at *
  generalize ev g z b' (parcels w) r' = e at *
  unfold lastH
  dsimp only
  rw [map_bind, law1, lawWith_seq, ← law1, law1_sign T.honest, PMF.bind_map, PMF.bind_map]
  refine ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ k => k) (by simp) (by simp)
  rintro σ _ rfl
  refine Coupled.pure (.inr ⟨rfl, ?_⟩)
  dsimp only at h₄ ⊢
  rw [← hcore] at hW G₂ ⊢
  have G := G₁.trans G₂
  have fair : Fair g z (y.job, M₀) x.party w := fun l hl a ha' => by
    rw [← hw] at ha'
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ha'
    obtain ⟨m, -, hu⟩ := Option.bind_eq_some_iff.1 hu
    have hfl : (o l x.party).isSome = false := by
      cases hq : (o l x.party).isSome
      · rfl
      · exact absurd (hob l hq).2.2 hl
    rw [hP l hl] at hu; cases hu
    exact ⟨hfl, rfl, k l, rfl, by dsimp only; rw [hfl]⟩
  refine (h₄.rebook (h₄.books.sign (i := x.party) (m := .head sid ⟨e.1, _⟩) ⟨_, w, G₂.batch e₁, hW, fair, List.mem_cons_self⟩)).set hx ?_
  refine ⟨T.honest, rfl, G.job T.job, G.get _ _ T.nonce, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨T.same.1, rfl, rfl, T.same.2.2.2⟩, T.objected, fun k => by simp at k, fun sid' M' k => ?_⟩
  cases k
  refine ⟨(y.job, M₀), G₂.batch e₁, rfl, ⟨_, rfl, fun i m hm => by rw [Option.mem_def.1 hm]; rfl⟩, e₂, ⟨_, w, rfl, rfl, hW, fun l hl => ?_⟩,
    .inl ⟨i₃, i₄⟩, by dsimp only; rw [i₅, i₆]; exact .nil⟩
  rw [← hw] at hl
  unfold dW at hl
  cases hm : M l with
  | none => rw [hm] at hl; cases hl
  | some _ => rfl
end Gyre.Links.Hashed
