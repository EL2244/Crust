import Gyre.Keyed.Quantum.Proof.SplitShape
import Gyre.Keyed.Proof.SplitLate
import Gyre.Keyed.Proof.SplitRoute
/-! # The real parties with open sources of nonces and keys -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Function Prog Finset
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β X : Type} {Y : X → Type}

/-- The dealing after its checks, in the order of `Typed.deal`. -/
def dealRest (enc : Use × Digest → Bytes) (x : Proc p π) (M : Hellos p π) (objections : Party p → Sigs p π) (sid : Digest) (k : Pair p) :
    Code p π (Sent p π × Proc p π) := do
  let j := x.party; let r := rows x.job M
  let links ← each p.N fun l => match M l, objections l j with
    | some m, some _ => pure (some (π.wrap m.2 (k.2 l)))
    | _, _ => use (.link j l)
  let κ ← each p.N fun l => ask (.kappa (k.1 l) sid j l)
  let s ← each p.N fun l => spread r <$> ask (.stream (k.1 l) sid j l)
  let q : Rows p (Poly p) := fun t => through (listed M) j (s · t)
  let w ← each p.N fun l => (((M l).filter fun _ => l ≠ j).bind fun _ => links l).elim (pure none) fun e =>
    (fun m => some (⟨e.1, m, κ l, if l ∈ seeded (listed M) j then [] else flat r fun t => (q t).at l - s l t⟩ : Parcel π)) <$>
      masked (objections l j).isSome e sid j l (κ l) (k.1 l)
  let d ← (roll (listed M)).mapM fun l => hash (.parcel (w l))
  let h : Head p := ⟨d, values (listed M) j (header r q (← gamma sid j d)).sigma⟩
  let σ ← signOn enc j .header (.head sid j h)
  pure ({ head := some (h, w), sigs := fun _ => σ },
    { x with batch := some ⟨sid, M, {y | (objections y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w), mine := fun t => (q t).at j })
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
section
variable (rd : (x : In p π) → Prog X Y x.Out) (non : ℕ → Party p → Digest → π.kem.EK → Prog X Y Digest) (key : State p π → Address p → Prog X Y (Pair p))
def hand : (x : Service p.N π ⊕ In p π) → Book p.N π × Log p π → Prog X Y (Two Service.Reply In.Out x × Book p.N π × Log p π)
  | .inl x, s => (fun y => (y.1, y.2, s.2)) <$> service p.C True True z x s.1
  | .inr (.hash x), s => (fun d => (d, s.1, (x, d) :: s.2)) <$> rd (.hash x)
  | .inr (.nonce n i t e), s => (·, s) <$> non n i t e
  | .inr x, s => (·, s) <$> rd x
def moveG (mv : Move p π) (u : Real p π) : Prog X Y (Sent p π × Real p π) :=
  match mv, u.1.record, u.1.procs[mv.proc]? with
  | .deal n M a o, some c, some x => (checkList enc c x M a o).serve (hand z rd non) u.2 >>= fun r => r.1.elim (pure ({}, u.1, r.2)) fun sid =>
      key u.1 (sid, x.party) >>= fun k => (fun y => (y.1.1, { u.1 with procs := u.1.procs.set n y.1.2 }, y.2)) <$>
        (dealRest enc x M o sid k).serve (hand z rd non) r.2
  | mv, _, _ => (fun y => (y.1.1, y.1.2, y.2)) <$> (drive enc mat Γ H E z.public mv u.1).serve (hand z rd non) u.2
def hostOpen : (x : In p π ⊕ Move p π) → Real p π → Prog X Y (Two In.Out (fun _ => Sent p π) x × Real p π)
  | .inl (.nonce ..), u => pure (0, u)
  | .inl x, u => (·, u) <$> rd x
  | .inr mv, u => moveG z enc mat Γ H E rd non key mv u
theorem moveG_deal {n M a o c x} {u : Real p π} (hr : u.1.record = some c) (hx : u.1.procs[n]? = some x) :
    moveG z enc mat Γ H E rd non key (.deal n M a o) u =
      (checkList enc c x M a o).serve (hand z rd non) u.2 >>= fun r => r.1.elim (pure ({}, u.1, r.2)) fun sid =>
      key u.1 (sid, x.party) >>= fun k => (fun y => (y.1.1, { u.1 with procs := u.1.procs.set n y.1.2 }, y.2)) <$>
        (dealRest enc x M o sid k).serve (hand z rd non) r.2 := by simp only [moveG, Move.proc, hr, hx]
theorem moveG_other {mv} {u : Real p π} (hd : ∀ n M a o, mv = .deal n M a o → u.1.record = none ∨ u.1.procs[n]? = none) :
    moveG z enc mat Γ H E rd non key mv u = (fun y => (y.1.1, y.1.2, y.2)) <$> (drive enc mat Γ H E z.public mv u.1).serve (hand z rd non) u.2 := by
  unfold moveG
  split
  · rename_i hr hx
    rcases hd _ _ _ _ rfl with h | h
    exacts [by simp [h] at hr, by simp [Move.proc, h] at hx]
  · rfl
theorem deal_cases (mv : Move p π) (s : State p π) : (∃ n M a o c x, mv = .deal n M a o ∧ s.record = some c ∧ s.procs[n]? = some x) ∨
    ∀ n M a o, mv = .deal n M a o → s.record = none ∨ s.procs[n]? = none := by
  by_contra! h
  obtain ⟨h, n, M, a, o, e, hr, hx⟩ := h
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hr
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hx
  exact h n M a o c x e hc hx
def linked (b : Book p.N π) (i l : Party p) : Option (π.kem.CT × Key) := if i ∈ p.C then none else linkOf z b i l
theorem hand_link (i l : Party p) (s) : (use (.link i l)).serve (hand z rd non) s = pure (linked z s.1 i l, s) := by
  simp only [use, serve_call, hand, service, serveWith, linked, linkOf]
  split_ifs <;> rfl
theorem serve_each_pure {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog X Y (R x × σ)) {n} {f : Fin n → Prog Q R α} {v : Fin n → α} (s : σ)
    (e : ∀ i, (f i).serve h s = pure (v i, s)) : (each n f).serve h s = pure (v, s) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, serve_seq, e, pure_bind, serve_seq, ih fun i => e i.succ, pure_bind, serve_pure]
    exact congrArg (fun a : Fin (n + 1) → α => (pure (a, s) : Prog X Y _)) (Fin.cons_self_tail v)
theorem via_hand {X' : Type} {Y' : X' → Type} (f : (x : X) → Prog X' Y' (Y x)) (c : Code p π α) (s) :
    (c.serve (hand z rd non) s).via f = c.serve (hand z (fun x => (rd x).via f) fun n i t e => (non n i t e).via f) s := by
  rw [via_serve]; congr 1; funext x s
  rcases x with x | x
  · simp only [hand, via_map, via_service]
  · cases x <;> simp only [hand, via_map]
theorem via_hostOpen {X' : Type} {Y' : X' → Type} (f : (x : X) → Prog X' Y' (Y x)) (x u) : (hostOpen z enc mat Γ H E rd non key x u).via f =
    hostOpen z enc mat Γ H E (fun x => (rd x).via f) (fun n i t e => (non n i t e).via f) (fun s a => (key s a).via f) x u := by
  rcases x with x | mv
  · cases x <;> simp only [hostOpen, via_map, via_pure]
  · rcases deal_cases mv u.1 with ⟨n, M, a, o, c, x, rfl, hr, hx⟩ | hd
    · simp only [hostOpen, moveG_deal _ _ _ _ _ _ _ _ _ hr hx, via_bind, via_hand]
      congr 1; funext r
      cases r.1 <;> simp only [Option.elim, via_pure, via_bind, via_map, via_hand]
    · simp only [hostOpen, moveG_other _ _ _ _ _ _ _ _ _ hd, via_map, via_hand]
end
theorem within_hand (c : Code p π α) (b l) : within z c b l = (fun y => ((y.1, y.2.2), y.2.1)) <$>
    c.serve (hand z call fun n i t e => call (In.nonce n i t e)) (b, l) := by
  induction c using Prog.induction_do generalizing b l with
  | hp a => rfl
  | hs β q k ih => exact congrArg (Prog.draw q) (funext fun a => ih a b l)
  | hc x k ih =>
    rcases x with x | x
    · simp only [within, logged] at ih ⊢
      simp only [serve_seq, serve_call, use, serve_map, bind_map_left, hand, _root_.map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
    · cases x <;> exact congrArg (Prog.ask _) (funext fun a => ih a b _)
theorem real_same (x u) : (realHost z enc mat Γ H E x u).Same
    (hostOpen z enc mat Γ H E call (fun n i t e => call (In.nonce n i t e)) (fun _ _ => sample (unif _)) x u) := by
  rcases x with x | mv
  · cases x <;> exact .refl _
  simp only [realHost, within_hand, Functor.map_map, hostOpen]
  rcases deal_cases mv u.1 with ⟨n, M, a, o, c, x, rfl, hr, hx⟩ | hd
  swap; · rw [moveG_other _ _ _ _ _ _ _ _ _ hd]
  have set : ({ u.1 with procs := u.1.procs.set n x } : State p π) = u.1 := by
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    rw [List.set_getElem_self]
  rw [moveG_deal _ _ _ _ _ _ _ _ _ hr hx]
  simp only [drive, Move.proc, hr, hx, deal, checkList, serve_map, Functor.map_map, serve_seq, _root_.map_bind, LawfulMonad.bind_assoc]
  refine .right _ fun v => ?_
  simp only [serve_ite]
  split
  · exact .of_eq (by simp only [serve_pure, map_pure, pure_bind, Option.elim]; rw [← hr, set])
  simp only [serve_seq, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind, serve_pure]
  refine .right _ fun sid => ?_
  have lk (k : Pair p) := serve_each_pure (hand z (call (R := In.Out)) fun n i t e => call (In.nonce n i t e)) (f := fun l => match M l, o l x.party with
      | some m, some _ => pure (some (π.wrap m.2 (k.2 l))) | _, _ => use (.link x.party l)) (v := fun l => match M l, o l x.party with
      | some m, some _ => some (π.wrap m.2 (k.2 l)) | _, _ => linked z sid.2.1 x.party l) sid.2 fun l => by split; exacts [rfl, hand_link ..]
  rw [serve_each_pure _ _ fun l => hand_link z _ _ x.party l sid.2]
  simp only [serve_sample, bind_map_left, pure_bind, serve_ite]
  by_cases ok : p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧ ∀ l, (M l).isSome → (o l x.party).isSome ∨ (linked z sid.2.1 x.party l).isSome
  · rw [if_pos ok]
    refine .right _ fun k => .of_eq ?_
    erw [lk k]
    rw [pure_bind, if_neg (not_not.2 ⟨ok.1, ok.2.1, fun l hl => by
      dsimp only
      split
      · rfl
      · rename_i h; exact (ok.2.2 l hl).resolve_left fun ho => h _ _ (Option.eq_some_of_isSome hl) (Option.eq_some_of_isSome ho)⟩)]
    symm
    rw [dealRest, serve_seq]
    erw [lk k]
    rw [pure_bind]
  · rw [if_neg ok]
    refine .trans (.right _ fun k => .of_eq ?_) (.sample_const _ _)
    erw [lk k]
    rw [pure_bind, if_pos fun h => ok ⟨h.1, h.2.1, fun l hl => by
      have := h.2.2 l hl
      dsimp only at this
      split at this
      · rename_i e; exact .inl (by simp [e])
      · exact .inr this⟩]
    simp only [serve_pure, map_pure, Option.elim]; rw [← hr, set]
end Gyre.Keyed.Typed.Lifted
