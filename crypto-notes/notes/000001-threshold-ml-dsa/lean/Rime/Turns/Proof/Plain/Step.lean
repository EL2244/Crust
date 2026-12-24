import Rime.Turns.Proof.Late.Pass
import Rime.Turns.Proof.Plain.Left
/-! # Rime in turns: one request under the layer plain -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {q : Bool} {tl : Tl ρ W T form q} {t : Lo ρ W} {ts : Si ρ W T}
  {L : Place ρ → Link ρ W T} {a : Above ρ W T} {d : DS ρ W} {g : Group (setting ρ W)} {k : Fin ρ.n → Key} {C' : PieceSet (setting ρ W)}
  {i : Fin ρ.n} {l : ℕ × ℕ} {E} {S : Sh ρ W T}
theorem xor_zero {n : ℕ} (x : B n) : xor x 0 = x := funext fun _ => Fin.ext (by simp [xor])
def PlainPost (t : Lo ρ W) (ts : Si ρ W T) (L : Place ρ → Link ρ W T) (a : Above ρ W T) (d : DS ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) {Y : Type}
    (r : Option Y × Link ρ W T × List (Note (setting ρ W))) (y : ((Option Y × List (Note (setting ρ W))) × Above ρ W T) × DS ρ W × Sh ρ W T) : Prop :=
  y.1.1 = (r.1, r.2.2) ∧ Base t ts (update L (i, l) r.2.1) (y.1.2.logged i r.2.2 a) y.2.1 ∧ Still d y.2.1 ∧
    y.1.2.waiting = a.waiting ∧ y.1.2.early = a.early
theorem Passes.post {Y : Type} {r y} (h : Passes t ts L a d S i l (Y := Y) r y) : PlainPost t ts L a d i l r y :=
  ⟨h.reply, h.base, h.still, by rw [h.same], by rw [h.same]⟩
theorem Cpl.imp {α β : Type} {μ : PMF α} {μ' : PMF β} {J J' : α → β → Prop} (h : Cpl μ μ' J) (i : ∀ a b, J a b → J' a b) : Cpl μ μ' J' :=
  fun F F' le => h F F' fun a b j => le a b (i a b j)
theorem given_eq {b : Held ρ W T} {ak : Fin ρ.n → Key} :
    b.given ak = fullAt ts b ↔ ∀ p : ↥((fullAt ts b).S.1 \ (fullAt ts b).Wk.1), ak p = (fullAt ts b).keys p := by
  simp only [Held.given, fullAt, Gate.fill, Gate.mk.injEq, heq_eq_eq, true_and]
  exact funext_iff
theorem step_tags {s : Link ρ W T} {u salt c Q} (o : s.base.other = some ((u, salt), some c)) (hS : s.S = some Q) (A room sd ak) :
    step .tags g A room (.sign u sd ak) s = derived g A Q c >>= fun x => if ∀ p : ↥(x.S.1 \ x.Wk.1), ak p = x.keys p then
      rime g A room (.sign u sd) s else pure (none, { s with base := { s.base with other := none } }, []) := by
  obtain ⟨⟨of, _⟩, us, _⟩ := s
  cases o; cases hS; exact if_pos rfl
theorem cpl_sign (h : Base t ts L a d) (hg : d.group = some g) (hs : d.shares i = some (E, k)) {b} (m : (a.slots (i, l)).held = some b)
    (n : (i, l) ∉ a.waiting.map (·.1)) (free room sd) :
    Cpl ((rimeAt t g ⟨i, d.ks i, E⟩ k room (.sign b.u sd) (L (i, l)).base).map fun r => (r.1, { L (i, l) with base := r.2.1 }, r.2.2))
      (lawWith (semR C' t ts) ((·, a.put i l none) <$> below (.request i l free (.sign b.u sd))) (d, S)) fun r y =>
        y.1.1 = (r.1, r.2.2) ∧ y.1.2 = a.put i l none ∧ y.2.2 = S ∧ y.2.1 = d.after (i, l) r.2.1.base r.2.2 ∧
        (r.2.2 = [] ∨ ∃ pts, r.2.2 = [.answer b.x.ssid pts]) ∧
        Base t ts (update L (i, l) r.2.1) ((a.put i l none).logged i r.2.2 a) (d.after (i, l) r.2.1.base r.2.2) := by
  refine (congrArg (Cpl _ · _) ((lawWith_map _ _ _).trans
    (congrArg _ (run_request (C' := C') (t := t) (ts := ts) (u := (d, S)) hg hs l free (.sign b.u sd))))).mpr ?_
  rw [← h.live m n, rime_sign_room _ _ _ _ _ room, PMF.map_comp]
  refine Cpl.maps _ fun r hr => ?_
  obtain ⟨x, y⟩ := h.sign (a' := (a.put i l none).logged i r.2.2 a) m n hr ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  exact ⟨rfl, rfl, rfl, rfl, x, y⟩
theorem plain_step (P : Pulled tl t ts) (h : Base t ts L a d) (hw : a.waiting = []) (hg : d.group = some g) (hs : d.shares i = some (E, k))
    (free x) : Cpl (fixed (asksL k tl i) (step form g ⟨i, d.ks i, E⟩ (roomAt a.log g.gid free) x (L (i, l))))
      (lawWith (semR C' t ts) (plainStep form g i l free k a x) (d, S)) (PlainPost t ts L a d i l) := by
  have hi : i ∉ W.C := h.honest i (by simp [hs])
  have rim := left_rime P g ⟨i, d.ks i, E⟩ k (roomAt a.log g.gid free)
  cases x with
  | offer => rw [step, rim]; exact (cpl_offer h hg hs free).imp fun _ _ => Passes.post
  | commit u salt =>
    refine (congrArg (Cpl · _ _) ?_).mpr ((cpl_commit h hg hs free u salt).imp fun _ _ => Passes.post)
    rw [step]
    split_ifs
    · rfl
    · rw [fixed_map, rim, PMF.map_comp]; rfl
  | approve Wk ctx M =>
    rw [step, plainStep]
    split_ifs with c
    · rw [fixed_bind, left_digest P, PMF.pure_bind, fixed_bind]
      erw [show fixed (asksL k tl i) (H (.approval g.gid (muAt t g (format ctx M)))) = .pure (apAt t ts g (format ctx M)) from
        congrArg PMF.pure (P.ap ..)]
      rw [PMF.pure_bind, fixed_bind, left_approve P ⟨i, d.ks i, E⟩ k Wk _ c.1, PMF.pure_bind, fixed_pure, law_then_map (run_approval ..)]
      refine Cpl.pure ⟨rfl, ?_, rfl, rfl, rfl⟩
      rw [update_eq_self]
      exact h.note i (ns := [approved (format ctx M)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl (by simp [approved])
    · exact Cpl.pure (Passes.idle (S := S) h).post
  | reveal u Q Wk cms sum ctx M =>
    rw [step, plainStep]
    by_cases sub : Wk.1 ⊆ Q.1
    swap
    · rw [if_neg sub, law_then (binding_out Q Wk sub ..)]; exact Cpl.pure (Passes.idle (S := S) h).post
    rw [if_pos sub, fixed_bind, rim]
    rcases reveal_cases (C' := C') (S := S) (l := l) h hg hs free u Q Wk cms sum ctx M sub with ⟨er, eo⟩ | ⟨er, eo, n⟩ | ⟨salt, cm, er, eo, G, m, o, r⟩
    all_goals rw [er, PMF.pure_map, PMF.pure_bind, law_then eo]
    · exact Cpl.pure (Passes.idle (S := S) h).post
    · exact Cpl.pure (Passes.drop (S := S) h (.inl n)).post
    · have dv : fixed (asksL k tl i) (derived g ⟨i, d.ks i, E⟩ Q (heldAt t ts g i k u Q Wk cms sum ctx M).session) = _ :=
        left_derived P g ⟨i, d.ks i, E⟩ k hi G
      obtain ⟨o', r', B⟩ := h.opens (a' := (a.put i l (some _)).logged i [_] a) (x := (i, l)) ⟨hg, E, hs⟩ G m o r ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
      dsimp only
      rw [law_then (run_opened (x := (i, l)) ⟨hg, E, hs⟩ G o' r' S)]
      cases form
      · rw [if_pos rfl, if_pos rfl, fixed_bind, fixed_bind, dv, PMF.pure_bind,
          law_then ((law_then (run_filled _) _).trans (run_gate _))]
        erw [show ∀ x, fixed (asksL k tl i) (H (.gate x)) = .pure (ts (.gate x)) from fun x => congrArg PMF.pure (P.gate x)]
        rw [PMF.pure_bind]
        exact Cpl.pure ⟨rfl, B, rfl, rfl, rfl⟩
      · rw [if_neg (by simp), if_neg (by simp)]
        exact Cpl.pure ⟨rfl, B, rfl, rfl, rfl⟩
  | sign u sd ak =>
    have idle (e : ∀ salt c, (L (i, l)).base.other ≠ some ((u, salt), some c)) :
        fixed (asksL k tl i) (step form g ⟨i, d.ks i, E⟩ (roomAt a.log g.gid free) (.sign u sd ak) (L (i, l))) = .pure (none, L (i, l), []) := by
      have z := (rim (.sign u sd) (L (i, l))).trans (by rw [rime_sign_none _ _ _ _ _ e, PMF.pure_map])
      generalize L (i, l) = s at e z ⊢
      obtain ⟨⟨of, _ | ⟨y, _ | c⟩⟩, us, _ | Q⟩ := s <;> cases form <;> try exact z
      exact congrArg _ (if_neg fun q : y.1 = u => e y.2 c (by rw [← q]))
    rw [plainStep]
    rcases m : (a.slots (i, l)).held with _ | b
    · rw [idle fun _ _ => held_none h m _ _]; exact Cpl.pure (Passes.idle (S := S) h).post
    obtain ⟨-, g', k', salt, st, G, o, hS, -⟩ := (h.slot _).held b m
    obtain ⟨rfl, rfl⟩ := st.eq ⟨hg, E, hs⟩
    dsimp only
    by_cases e : b.u = u
    swap
    · rw [if_neg e, idle fun _ _ z => e (by rw [o] at z; cases z; rfl)]; exact Cpl.pure (Passes.idle (S := S) h).post
    subst e
    have go := (cpl_sign (C' := C') (S := S) h hg hs m (by simp [hw]) free (roomAt a.log g.gid free) sd).imp
      (J' := PlainPost t ts L a d i l) fun r y ⟨e₁, e₂, _, e₄, _, B⟩ => ⟨e₁, e₂ ▸ e₄ ▸ B, e₄ ▸ still_after .., e₂ ▸ rfl, e₂ ▸ rfl⟩
    rw [if_pos rfl]
    cases form
    · rw [if_neg (by simp), pure_bind, if_pos rfl]
      exact (congrArg (Cpl · _ _) (rim (.sign b.u sd) _)).mpr go
    · rw [if_pos rfl, law_then (law_then_map (run_filled b) _), step_tags o hS, fixed_bind, left_derived P g ⟨i, d.ks i, E⟩ k hi G, PMF.pure_bind]
      by_cases c : b.given ak = fullAt ts b
      · rw [if_pos (given_eq.1 c), if_pos (by simpa using c), rim]; exact go
      · rw [if_neg (mt given_eq.2 c), if_neg (by simpa using c)]
        exact Cpl.pure (Passes.drop (S := S) h (.inr (by simp [m]))).post
end Rime.Turns
