import MoulinUnaided.Proof.First.Facts
import MoulinUnaided.Proof.Pick
/-! # The steps of a party that draw nothing stay in step -/
noncomputable section
namespace MoulinUnaided.Middle
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Core (Secrets)
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {u : Secrets} {b : Prep} {i n sid : ℕ} {m : Machine} {B : Board rounds} {t : Task}
  (P : PrepFacts bad u b) (F : BoardFacts b B) (M : Facts g b i m)

theorem listing_up {c N} (e : b.named sid = some (t, N)) (r : t.receivers = some c) (f : Fetched) (sd) :
    listing (g (.weights (label sid) sd)) (lift bad u t sid i f).dealt.2 =
      listing (g (.weights (label sid) sd)) f.dealt.2 + truthList g bad u b sid sd i := by
  rw [lift, raise_dealt, dealt_tot r, Prod.snd_add, listing_add, listing_smul, truthList, e]
  simp only [Option.bind_some, r, Option.elim]
theorem send_keying (k : t.Keying) (φ : KeyingShare →+ Val) (me : Fetched) (c : Val) {L : List In} (l : L ≠ [])
    (h : ∀ x, truthOn g bad u b ⟨sid, t, none, L⟩ x = φ ((u.keying sid).total u.s)) :
    φ (lift bad u t sid i me).keying + c = (φ me.keying + c) + gap g bad u b ⟨sid, t, none, L⟩ i (φ me.keying + c) := by
  rw [hom_up, gap_later (.inr l), h, tot_keying k, add_right_comm]
theorem commit_keying (k : t.Keying) (φ : KeyingShare →+ Moulin.F) (me : Fetched) {L : List In}
    (h : truthCheck g u ⟨sid, t, none, L⟩ = φ ((u.keying sid).total u.s)) :
    φ (lift bad u t sid i me).keying = φ me.keying + gapCheck g bad u ⟨sid, t, none, L⟩ i := by
  rw [hom_up, gapCheck, h, tot_keying k]

include P F M in
theorem det_keying (p : Part b i m sid t) (k : t.Keying) (L : List In) :
    Det g Q bad u b i ((upMachine bad u b i m).keying i n sid t L) (m.keying i n sid t L) B := by
  have next : Facts g b i (m.set n (Run.keying sid t L)) := M.set fun x e => by cases e; exact ⟨p, k⟩
  have live (L) := p.live P none L nofun
  obtain ⟨N, hN⟩ := p.2.1
  unfold Machine.keying; dsimp only; rw [p.got]
  split
  · exact .send (first_keying (P.fit _ _ _ hN) k p.2.2.2 _) (.quiet (F.send (live _) _) next)
  · refine .send ?_ (.quiet (F.send (live _) _) next)
    have := send_keying (g := g) (b := b) (bad := bad) (u := u) (i := i) (sid := sid) k KeyingShare.seedHom (m.got sid false) 0
      (L := [.sums ‹_› ‹_› ‹_›]) nofun fun _ => rfl
    rw [add_zero, add_zero] at this; exact this
  · exact .commit (commit_keying k (KeyingShare.seedCheckHom _ _ _) _ rfl) (.quiet (F.commit (live _) _) next)
  · exact .release F M fun _ F' => .quiet F' next
  · refine .passes P F M fun B' F' => .ora (.ora (.send (send_keying k (KeyingShare.openedHom _ _ _) _ _ nofun fun _ => rfl) ?_))
    refine ⟨_, _, rfl, ?_, F'.send (live _) _, next⟩
    cases t with
    | keygen c => exact congrArg (fun y => PMF.pure (((some (sid, _, y), []), _), _)) (listing_up hN rfl _ _)
    | reshare => rfl
    | batch => rfl
  · exact .ora (.ora (.commit (commit_keying k (KeyingShare.openedCheckHom _ _ _ _ _ _) _ rfl) (.quiet (F.commit (live _) _) next)))
  · split
    · exact .passes P F M fun B' F' => .ora (.ite (fun _ => .notes F' (M.store p.1 ⟨_, _, hN, rfl⟩) _) (.quiet F' M))
    · exact .passes P F M fun B' F' => .quiet F' (M.set (n := n) (r := none) nofun)
  · exact .quiet F M
include P F M in
theorem det_batch {o h} (p : Part b i m sid t) (e : ∃ S k, t = .batch o h S k) (L : List In) :
    Det g Q bad u b i ((upMachine bad u b i m).batch i n sid t o h L) (m.batch i n sid t o h L) B := by
  have next : Facts g b i (m.set n (Run.batch sid t o h L)) := M.set fun x e' => by cases e'; exact ⟨p, e⟩
  have live (L) := p.live P none L nofun
  obtain ⟨N, hN⟩ := p.2.1; obtain ⟨S, k, e'⟩ := id e
  obtain ⟨f, d⟩ := Option.isSome_iff_exists.1 (P.fetched _ _ _ p.1)
  obtain ⟨t', N', hN', -, y⟩ := P.drawn _ _ d
  cases hN.symm.trans hN'
  unfold Machine.batch; dsimp only; rw [p.got, M.got _ _ _ p.1 d]
  split
  · exact .ora (.send (first_batch e' (P.fit _ _ _ hN) (p.2.2.2 o (e' ▸ rfl)) d (y _ _ _ _ e')) (.quiet (F.send (live _) _) next))
  · exact .commit (check_batch _ e' _ _) (.quiet (F.commit (live _) _) next)
  · exact .release F M fun _ F' => .quiet F' next
  · exact .passes P F M fun _ F' => .quiet F' ((M.set (n := n) (r := none) nofun).load ⟨p, e⟩)
  · exact .quiet F M
include P F M in
theorem det_online (hon : ¬ bad i) {a msg c} (L : List In) (pk : Picked g b m sid a msg c L.tail) :
    Det g Q bad u b i ((upMachine bad u b i m).online i n sid a msg c L) (m.online i n sid a msg c L) B := by
  unfold Machine.online
  show Det g Q bad u b i ((m.loaded sid).elim _ _) _ B
  cases hl : m.loaded sid with
  | none => exact .quiet F M
  | some l =>
    obtain ⟨p, S, k, e⟩ := M.loaded _ _ hl
    obtain ⟨N, hN⟩ := p.2.1
    obtain ⟨f, d⟩ := Option.isSome_iff_exists.1 (P.fetched _ _ _ p.1)
    obtain ⟨t', N', hN', -, y⟩ := P.drawn _ _ d
    cases hN.symm.trans hN'
    have got := M.got _ _ _ p.1 d
    have live (L) := p.live P (some (a, msg)) L fun _ => by rw [e]; rfl
    have sz : l.task.size = k := by rw [e]; rfl
    have key : l.task.key = l.hold.key := by rw [e]; rfl
    have next {c'} (h : Picked g b m sid a msg c' L) : Facts g b i (m.set n (Run.online sid a msg c' L)) :=
      M.set fun x e' => by cases e'; exact ⟨p.1, h⟩
    have ch {W c' L'} (h : pickAt g l.task.key msg (unpack W + pubDigits l.task.size (g (.expandA l.task.key.1))
        ((m.got sid false).pub a)) = some c') (e' : i = l.task.lead bad) :
        challenge g bad b ⟨sid, l.task, some (a, msg), L'⟩ a msg W = c'.c := by
      rw [challenge, lead_eq (p := ⟨sid, l.task, some (a, msg), L'⟩) d, ← e', ← got, h]; rfl
    refine .ora ?_
    have gt := p.got (bad := bad) (u := u)
    generalize (upMachine bad u b i m).got sid false = me' at gt ⊢
    generalize l.task.size = k' at sz ⊢
    subst gt; obtain rfl := sz.symm
    dsimp only
    split
    · exact .follow (.send (gap_W _ e _ _ _) (.notes (BoardFacts.send (B := (B.act bad i (.follow l.run)).2) ⟨F.sent, F.vowed, F.counted⟩ (live _) _) (next nofun) _))
    · rename_i W
      refine .step (law_digest (fun _ _ => rfl) ..) (law_digest (fun _ _ => rfl) ..) ?_
      have pub : ((lift bad u l.task sid i (m.got sid false)).attempt (l.task.first i) k (g (.expandA l.hold.key.1)) a).pub =
          ((m.got sid false).attempt (l.task.first i) k (g (.expandA l.hold.key.1)) a).pub :=
        congrArg (fun y : Slot → _ => pubDigits k _ (y a)) (raise_pub ..)
      have test : ((lift bad u l.task sid i (m.got sid false)).attempt (l.task.first i) k (g (.expandA l.hold.key.1)) a).test =
          ((m.got sid false).attempt (l.task.first i) k (g (.expandA l.hold.key.1)) a).test +
            if i = l.task.lead bad then ((u.batch sid).tries a).test k.row (u.batch sid).M.1 else 0 := by
        split_ifs with h
        · rw [h]; exact (attempt_lead _ e _ _ a).2.1
        · rw [attempt_rest _ h, add_zero]
      simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind, pub, test]
      refine .step (law_pick (fun _ _ => rfl) ..) (law_pick (fun _ _ => rfl) ..) ?_
      generalize hp : Hop.eval g (pick _ _ _ _) = r
      have pk' : pickAt g l.task.key msg (unpack W + pubDigits l.task.size (g (.expandA l.task.key.1)) ((m.got sid false).pub a)) = r := by
        rw [pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_bind, Hop.eval_call, key, show l.task.size = k by rw [e]; rfl]
        exact hp
      cases r with
      | none => exact .quiet F (M.set (r := none) nofun)
      | some c' =>
        refine .send ?_ (.quiet (F.send (live _) _) (next fun x e' W' e'' t' N' h => ?_))
        · refine Eq.trans (congrArg Field.v.of ?_) (gap_v e W c'.c _ _ (ch pk'))
          split_ifs <;> simp only [Pi.add_apply, mul_add, sum_add_distrib, add_zero, Pi.zero_apply]
          ring
        · cases e'; cases e''; cases hN.symm.trans h; exact pk'
    · have := pk _ rfl _ rfl _ _ hN
      exact .send (gap_masked _ e _ _ _ _ _ (ch this)) (.quiet (F.send (live _) _) (next pk))
    · have := pk _ rfl _ rfl _ _ hN
      rw [got]
      exact .send (gap_z e (P.fit _ _ _ hN) (p.2.2.2 _ (by rw [e]; rfl)) d p.2.2.1 hon (y _ _ _ _ e a) _ _ _ _ _ (ch this))
        (.quiet (F.send (live _) _) (M.set (r := none) nofun))
    · exact .quiet F M
theorem noDraw_pickOf {Z : Type} {V : Z → Type} {hash : Bytes → Prog Z V Out} (n : ∀ y, NoDraw (hash y)) (A mu w) :
    NoDraw (pick hash A mu w) :=
  Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_map _ (n _)) fun _ =>
    Hop.noDraw_bind (Hop.noDraw_each fun _ => Hop.noDraw_map _ (n _)) fun _ => Hop.noDraw_pure _
theorem plain_hash (y) : (ora (.hash y)).Calls (!isOra ·) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem noDraw_hash (y) : NoDraw (ora (.hash y)) := fun _ => trivial
theorem noDraw_digest (pk mu) : NoDraw (digest (ora <| .hash ·) pk mu) := fun _ _ => trivial
theorem noDraw_assemble (pk mu p W y y' Z) : NoDraw (assemble (ora <| .hash ·) pk mu p W y y' Z) := fun _ _ _ _ => trivial
theorem plain_assemble (pk mu p W y y' Z) : (assemble (ora <| .hash ·) pk mu p W y y' Z).Calls (!isOra ·) 0 :=
  Prog.Calls.bind (Prog.Calls.accepts plain_hash _ _ _ _) fun _ => Prog.Calls.pure _ 0
include F M in
attribute [local irreducible] pick assemble digest NoDraw in
theorem det_gather (key msg k pub W Z) :
    Det g Q bad u b i ((upMachine bad u b i m).gather n key msg k pub W Z) (m.gather n key msg k pub W Z) B := by
  unfold Machine.gather
  refine .ora ?_
  refine .plain (noDraw_digest _ _) (Prog.Calls.digest plain_hash _ _) fun mu => ?_
  refine .plain (noDraw_pickOf (hash := (ora <| .hash ·)) noDraw_hash _ _ _)
    (calls_pick plain_hash _ _ _) fun r => ?_
  cases r with
  | none => exact .quiet F M
  | some p => exact .plain (noDraw_assemble _ _ _ _ _ _ _) (plain_assemble _ _ _ _ _ _ _) fun _ => .notes F (M.set (r := none) nofun) _
end MoulinUnaided.Middle
