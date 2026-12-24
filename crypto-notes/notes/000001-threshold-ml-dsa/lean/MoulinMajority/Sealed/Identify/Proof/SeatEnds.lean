import MoulinMajority.Sealed.Identify.Proof.SeatWalk
/-! # The ends of the two programs -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open Split (Trace)
/-- The cheaters' side of the coordinator's calls, with salts from the table s. -/
def cheatAt (B : Cheaters D) {n : ℕ} (s : Salts n) : (x : Threshold.Move (layered D) ⊕ Held G × Seen G V) → B.σ × Asked →
    Prog (Threshold.Move (layered D)) Threshold.Move.Reply (Common.Two Threshold.Move.Reply (fun _ => Answer G) x × B.σ × Asked)
  | .inl x, u => .ask x fun y => .ret (y, u)
  | .inr x, u => B.act x u.1 >>= fun y =>
      pure (x.2.salt.elim (y.1, y.2, u.2) fun v => ({ y.1 with salt := s.at v.h.no v.h.rid }, y.2, (v.h.no, v.h.rid) :: u.2))
/-- The points read are those of the trace, and each salt is the value of the table. -/
def Read' {n : ℕ} (s : Salts n) (Q : Asked) (L : Trace G) : Prop := Q = L.map (fun x => (x.1.h.no, x.1.h.rid)) ∧ ∀ x ∈ L, x.2 = s.at x.1.h.no x.1.h.rid
theorem Wc.sound {o : Table G} (B : Cheaters D) {n : ℕ} (s : Salts n) {p : Code D α} {Q : α → St D → Trace G → Prop} {L} (h : Wc o p z L Q) (σ : B.σ × Asked)
    (r₀ : Read' s σ.2 L) : ∀ r ∈ (fixed o ((p.serve (cheatAt B s) σ).serve (model D).answer z.1)).support, ∃ tr L', Read' s r.1.2.2 L' ∧ Q r.1.1 (r.2, tr) L' := by
  induction p generalizing z σ L with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨z.2, L, r₀, h⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) σ r₀ r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [cheatAt, Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, fixed_answer, PMF.pure_bind] at hy
      cases (PMF.mem_support_pure_iff ..).1 hy
      exact ih _ (z := (does o x z).2) h σ r₀ r hr
    · rw [cheatAt, serve_then, Hop.fixed_bind] at hy
      obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have f := free_of_calls (B.apart x σ.1) u hu
      cases (PMF.mem_support_pure_iff ..).1 hy
      have k' := h (x.2.salt.elim (u.1.1, u.1.2, σ.2) fun v => ({ u.1.1 with salt := s.at v.h.no v.h.rid }, u.1.2, (v.h.no, v.h.rid) :: σ.2)).1 _ f
      refine ih _ (z := noted x (u.2, z.2)) k' _ ?_ r hr
      cases x.2.salt with
      | none => exact r₀
      | some v => exact ⟨congrArg (_ :: ·) r₀.1, fun y hy => (List.mem_cons.1 hy).elim (fun e => by rw [e]; rfl) (r₀.2 y)⟩
theorem salted_eq (B : Cheaters D) (n) (s : Salts n) (y : Start D) : B.salted dec n s y =
    (fun u => ((((u.1.1.1, u.1.1.2.1.1, u.1.1.2.1.2, u.1.2.missed), u.1.1.2.2), u.1.2.read), u.2.2)) <$> ((whole' dec y.1.1 n).run {}).serve (cheatAt B s) (B.first y, []) := by
  unfold Cheaters.salted
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x <;> rfl
theorem ends_kept (hG : G.Ok) (reads : Reads D dec) (B : Cheaters D) (n) (o : Table G) : ∀ y ∈ (fixed o ((model D).play G.corrupt (B.kept dec n))).support,
    ∃ (w : World D) (tr : _) (L : Split.Trace G), w.o = o ∧ Base w (y.2, tr) ∧ ((∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨
      (∀ e ∈ y.1.1.2, Right w (y.2, tr) e) ∧ Seated w (y.2, tr) L n y.1.1.2) := fun y hy => by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨w, r, rfl, e₁, e₂, kept, -, -⟩ := setup_ends hs
  dsimp only at e₁ e₂ hy
  subst e₁ e₂
  have b₀ : Base w (first' w) := ⟨rfl, fun i => by simp [first', Log.Corrupt], fun _ => rfl, kept⟩
  rw [kept_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  obtain ⟨tr, L, b, q⟩ := Wp.sound B (whole_seated hG reads n b₀).forget _ u hu
  refine ⟨w, tr, L, rfl, b, q.imp_left fun ⟨x, a, c⟩ => ⟨x, a, ?_⟩⟩
  rw [show (fun i => (u.2.state i).1.2.1) = w.keys from funext fun i => by rw [b.st i]; rfl]; exact c
theorem ends_salted (hG : G.Ok) (reads : Reads D dec) (B : Cheaters D) (n) (s : Salts n) (o : Table G) :
    ∀ y ∈ (fixed o ((model D).play G.corrupt (B.salted dec n s))).support, ∃ (w : World D) (tr : _) (L : Split.Trace G), w.o = o ∧ Base w (y.2, tr) ∧
      y.1.2 = L.map (fun x => (x.1.h.no, x.1.h.rid)) ∧ (∀ x ∈ L, x.2 = s.at x.1.h.no x.1.h.rid) ∧
      ((∃ x ∈ y.1.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨ (∀ e ∈ y.1.1.1.2, Right w (y.2, tr) e) ∧ Seated w (y.2, tr) L n y.1.1.1.2) := fun y hy => by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨w, r, rfl, e₁, e₂, kept, -, -⟩ := setup_ends hs
  dsimp only at e₁ e₂ hy
  subst e₁ e₂
  have b₀ : Base w (first' w) := ⟨rfl, fun i => by simp [first', Log.Corrupt], fun _ => rfl, kept⟩
  rw [salted_eq, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, serve_then, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  obtain ⟨tr, L, rd, b, q⟩ := Wc.sound B s (whole_seated hG reads n b₀) (B.first _, []) ⟨rfl, nofun⟩ u hu
  refine ⟨w, tr, L, rfl, b, rd.1, rd.2, q.imp_left fun ⟨x, a, c⟩ => ⟨x, a, ?_⟩⟩
  rw [show (fun i => (u.2.state i).1.2.1) = w.keys from funext fun i => by rw [b.st i]; rfl]; exact c
end MoulinMajority.Sealed.Identify.Sure
