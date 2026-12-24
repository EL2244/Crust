import Gyre.Records.Proof.TypedOpen
import Gyre.Records.Proof.TypedAlgebra
/-! # The move test -/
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

theorem get_first (h : Good z.public mat Γ H E g r) {sid L rest} {a : Below p π} {hd : Party p → Option (Head p)} {m γ e}
    (hb : r.1.parse sid L rest = some (a, hd, m))
    (hw : ∀ i, ∀ k ∈ hd i, ∃ u, r.1.wires sid i k.digests = some u ∧ γ i = g.1 (.deal a i u))
    (hv : ∀ i, ∀ k ∈ hd i, values a.1.com a.2 i (coefficients a.1.com a.2 i k.sums) = k.sums)
    (hm : ∀ l ∈ a.1.name, ∃ v ∈ m, r.1.get v = some (.matrix (mat l.bare.key.1 l.bare.key.2)))
    (l : Logged r (.first sid L rest) e) : r.1.script e = some (a, ⟨setOf a.1.com L, r.1.heads sid a hd γ, []⟩) := by
  obtain ⟨n, γ', q⟩ := l.get h
  have h₁ : (r.1.sized n).parse sid L rest = some (a, hd, m) := (parse_congr rfl L rest).trans hb
  simp only [Core.meaning, h₁, Option.bind_eq_bind, Option.bind_some] at q
  rw [if_pos ⟨fun i k hk => ⟨by obtain ⟨u, hu, -⟩ := hw i k hk; exact Option.isSome_iff_exists.2 ⟨u, hu⟩, hv i k hk⟩, hm⟩] at q
  have e' := script_get.2 q
  rw [e']
  congr 3
  funext i
  show r.1.heads sid a hd (γ' ∘ num a.1.com) i = _
  unfold Core.heads
  rcases hi : hd i with _ | k
  · rfl
  · obtain ⟨u, hu, q'⟩ := hw i k hi
    have := h.gam _ _ _ e' i ⟨u, coefficients a.1.com a.2 i k.sums, γ' (num a.1.com i)⟩ (by
      show r.1.heads sid a hd (γ' ∘ num a.1.com) i = _
      simp [Core.heads, hi, hu])
    simp only [Option.bind_some, hu, Option.map_some, q']
    exact congrArg (fun x => some (Records.Head.mk u _ x)) this
theorem heads_mono {c c' : Core p π} (G : Grows c c') {sid a γ} {hd : Party p → Option (Head p)}
    (hw : ∀ i, ∀ k ∈ hd i, (c.wires sid i k.digests).isSome) : c'.heads sid a hd γ = c.heads sid a hd γ := by
  funext i
  unfold Core.heads
  rcases hi : hd i with _ | k
  · rfl
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hw i k hi); simp only [Option.bind_some, hu, G.wires hu]
theorem Twins.tested {σ ap n x y f} (T : Twins g z σ ap r n x y f) {ob : Finset (Party p)} (ho : ∀ i ∈ ob, i ∈ p.C) {ks : Party p → Option Key}
    (hk : ∀ l, (ks l).isSome → l ∈ x.duty.who.com.members) (pts hl) :
    Twins g z σ ap r n { x with objected := ob, keys := ks, points := pts, halted := hl }
      { y with objected := ob, keys := ks, points := pts, halted := hl } f :=
  ⟨T.1, T.2, T.duty, T.member, T.nonce, T.face, ⟨T.same.1, T.same.2.1, T.same.2.2.1, T.same.2.2.2.1, rfl, rfl, rfl, rfl⟩, ho, T.approved, T.idle,
    fun B h => (T.joined B h).imp fun _ J => ⟨J.listing, J.job, J.members, J.listed, J.within, J.own, J.seen, J.said⟩, T.seated, hk⟩
theorem lawR_step {o} {c : Records.Code p π.bare β} {f : β → Records.Code p π.bare α} {x} (hc : Calm o c) (h : lawR g z (f (evR g z b₀ c)) b₀ = x) :
    lawR g z (c >>= f) b₀ = x := by rw [lawR, lawWith_seq, ← lawR, lawR_calm hc, PMF.pure_bind]; exact h
/-- The test below, once its public checks pass. -/
theorem lawR_test {y : Records.Proc p π.bare} {a D hs an} {w : Wires p π.bare} {K : Party p → Option Key} {L : Finset (Party p)}
    (hj : y.party ∉ p.C) {ek} (hek : y.job.record.keys y.party = ek) (hw : ∀ i, (hs i).bind (·.wires y.party) = w i)
    (sg : ∀ i, ∀ k ∈ hs i, peek (lower z) b₀ (.verify i (enc₀ (.head a k)) ()) ∧ k.gamma = g.1 (.deal a i k.wires))
    (ok : y.party ∈ D ∧ y.job.com.T ≤ #D ∧ hs y.party = y.own ∧ ∀ i,
      if (hs i).isSome then i ∈ D ∧ (a.2 i).isSome ∧ ((w i).isSome ∨ i = y.party) ∧ ∀ k ∈ hs i, y.job.com.cut k.sigma = k.sigma else i ∉ D)
    (hK : ∀ i, K i = (w i).bind fun u => evR g z b₀ (Records.unmask y a i u (an i)))
    (hL : ∀ i, i ∈ L ↔ K i = none ∧ ∃ u ∈ w i, ¬ u.spare ∧ ¬ (i ∈ y.objected ∧ (an i).isSome)) {pts : Party p → Rows p Fq}
    (hp : ∀ i, pts i = match K i, w i with
      | some k, some u => spread a.rows (g.1 (.stream k a i y.party)) + u.item | _, _ => if i = y.party then y.mine else 0) :
    lawR g z (Records.test enc₀ y a D hs (fun _ => some ()) an) b₀ = if L.Nonempty then
      .pure (({ sigs := fun i => if i ∈ L then some () else none }, { y with objected := y.objected ∪ L }),
        { b₀ with signed := added y.party p.N (· ∈ L) (fun i => enc₀ (.objection ek i)) b₀.signed })
    else .pure (({}, if ∀ i ∈ D, ((K i).isSome ∨ i = y.party) ∧ ∀ k ∈ hs i, ∑ e, y.job.com.point y.party ^ e.val • k.sigma e = total k.gamma (pts i)
      then { y with keys := K, points := pts, script := some ⟨D, hs, []⟩ } else { y with keys := K, halted := true }), b₀) := by
  subst hek
  unfold Records.test
  simp only [hw]
  refine lawR_step (o := false) (.each fun _ => .elim (.pure _) fun _ => calm_signedByR ..) ?_
  rw [if_neg (by
      rintro ⟨i, hi⟩; refine hi ?_
      rw [evR_each]; dsimp only
      rcases e : hs i with _ | k
      · trivial
      · exact (evR_signedBy (g := g) i _ (some ())).mpr ⟨rfl, (sg i k e).1⟩)]
  refine lawR_step (o := false) (.each fun _ => .elim (.pure _) fun _ => ⟨trivial, fun _ => trivial⟩) ?_
  rw [if_neg (by
      rintro ⟨i, hi⟩; refine hi ?_
      rw [evR_each]; dsimp only
      rcases e : hs i with _ | k
      exacts [trivial, (sg i k e).2]), if_neg (not_not.2 ok)]
  refine lawR_step (o := true) (.each fun _ => .elim (.pure _) fun _ => calm_unmaskR ..) ?_
  have eK : evR g z b₀ (each p.N fun i => (w i).elim (pure none) fun u => Records.unmask y a i u (an i)) = K := by
    rw [evR_each]; funext i; rw [hK]; cases w i <;> rfl
  have key : ∀ inst, @Finset.filter (Party p) (fun i => K i = none ∧ ∃ u ∈ w i, ¬ u.spare ∧ ¬ (i ∈ y.objected ∧ (an i).isSome)) inst univ = L :=
    fun _ => Finset.ext fun i => by rw [hL, mem_filter]; simp only [mem_univ, true_and]
  simp only [eK, key]
  by_cases late : L.Nonempty
  · rw [if_pos late, if_pos late, lawR, lawWith_seq, ← lawR]
    erw [lawR_signs hj p.N (· ∈ L) fun i => enc₀ (.objection (y.job.record.keys y.party) i)]
    exact PMF.pure_bind _ _
  · rw [if_neg late, if_neg late, lawR, lawWith_seq, ← lawR, lawR_calm (o := false) (.each fun i => by split; exacts [.map _ (calm_askR _), .pure _]),
      PMF.pure_bind]
    generalize hg : evR g z b₀ (each p.N _) = pts'
    obtain rfl : pts = pts' := by
      rw [← hg, evR_each]; funext i; rw [hp]; rcases K i with _ | k <;> rcases w i with _ | u <;> rfl
    exact congrArg (fun v => PMF.pure ((_, v), b₀)) (if_congr Iff.rfl rfl rfl)
theorem lawR_halt (y : Records.Proc p π.bare) (a) : lawR g z (Records.test enc₀ y a ∅ (fun _ => none) (fun _ => none) fun _ => none) b₀ =
    .pure (({}, { y with halted := true }), b₀) := by
  unfold Records.test
  simp only [Option.elim_none, each_pure, pure_bind, not_true, exists_false, if_false, notMem_empty, false_and, not_false_eq_true, if_true]
  rfl
theorem law1_map (φ : β → α) (c : Code p π β) (u) : law1 mat Γ H E g z (φ <$> c) u = law1 mat Γ H E g z (c >>= fun a => pure (φ a)) u := rfl
end Gyre.Records.Typed
