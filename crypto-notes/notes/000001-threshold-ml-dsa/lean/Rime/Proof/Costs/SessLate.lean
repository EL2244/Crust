import Rime.Proof.Costs.Plan
import Rime.Proof.Costs.Sess
import Rime.Proof.Lists.Shape
open Rime.Sess
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Sess
variable {ℓ : Line} {W : World ℓ.n} {α : Type} (C' : PieceSet (setting ℓ W))
abbrev front (ℓ : Line) (W : World ℓ.n) : (Tries.Call ℓ ⊕ Lists.Call (Digests ℓ)) ⊕ Sess.Own ℓ W → Bool :=
  Sum.elim (Sum.elim Tries.Call.isOra fun _ => true) fun _ => true
abbrev whole (ℓ : Line) (W : World ℓ.n) : Tries.Call ℓ ⊕ Sess.Own ℓ W ⊕ Lists.Cell (Digests ℓ) → Bool := every Tries.Call.isOra
abbrev under (ℓ : Line) (W : World ℓ.n) := (Lists.back ℓ W).inner (Own.Ans (W := W))
theorem calls_under {p : Prog _ (Lists.Front ℓ W) α} {n : ℕ} (h : Law.Calls (front ℓ W) p n) (t) :
    Law.Calls (whole ℓ W) (p.serve (under ℓ W) t) (2 * n) := by
  refine Lists.calls_serve (fun y t => ?_) h t
  rcases y with (x | y) | z
  · exact ⟨Nat.le_mul_of_pos_left _ two_pos, fun _ => trivial⟩
  · exact Lists.calls_far (fun _ => rfl) (Lists.calls_late _ _ true y t)
  · exact ⟨Nat.le_mul_of_pos_left _ two_pos, fun _ => trivial⟩
theorem leaves_under {P : α → Prop} {p : Prog _ (Lists.Front ℓ W) α} (h : Leaves P p) (t) : Leaves (P ·.1) (p.serve (under ℓ W) t) :=
  leaves_mono (Lists.leaves_serve (I := fun _ => True) (fun _ _ _ => Hop.leaves_true _) h trivial) fun _ e => e.1
theorem late_settles (g a room x) (s : Sess.Link ℓ W) (j K t) (hw : Law.Calls (front ℓ W) (Lists.step C' g a room x s j K) (work ℓ)) :
    Settles (whole ℓ W) room 1 (3 * work ℓ) (rankOf s.other) ((Lists.step C' g a room x s j K).serve (under ℓ W) t)
      (rankOf ·.1.1.1.1.2.1.other) (·.1.1.1.1.2.2) := by
  have hw := Law.calls_mono (calls_under hw t) (show _ ≤ 3 * work ℓ by omega)
  have other (hx : x ≠ .offer ∧ ∀ u salt S, x ≠ .commit u salt S)
      (e : Lists.step C' g a room x s j = (·, j) <$> Lists.lift (Sess.step caller C' g a room x s)) :
      Settles (whole ℓ W) room 1 (3 * work ℓ) (rankOf s.other) ((Lists.step C' g a room x s j K).serve (under ℓ W) t)
        (rankOf ·.1.1.1.1.2.1.other) (·.1.1.1.1.2.2) := by
    rcases use_kinds C' caller g a room x s hx with u | ⟨u, l⟩
    · rw [e, u]; exact settles_idle_here trivial ⟨rfl, rfl⟩
    · suffices z : Leaves (fun y => Busy room (rankOf s.other) (offers y.1.1.1.2.2) (commits y.1.1.1.2.2) (rankOf y.1.1.1.2.1.other))
          (Lists.step C' g a room x s j K) from settles_busy_here hw (leaves_under z t) (.inr u)
      rw [e]; exact leaves_fmap (Lists.post_lift l K trivial)
  obtain ⟨so, st⟩ := s
  cases x with
  | offer =>
    by_cases h : so = none ∧ room.offer
    · have z : Post (fun _ => True) (Lists.step C' g a room .offer ⟨so, st⟩ j) fun r _ =>
          r.1.1.2.2 = [Note.offer] ∧ rankOf r.1.1.2.1.other = rankOf st :=
        Post.ite (fun _ => Post.bind (Lists.post_any _ _) fun _ => Post.pure fun _ _ => ⟨rfl, rfl⟩) fun e => absurd h e
      refine settles_offer_here ?_ (leaves_under (z K trivial) t) h.2
      simp only [Lists.step, run_ite, if_pos h]
      show Law.Calls _ (right (Prog.via _ (Lists.late _ _ .make t)) >>= _) 1
      simp only [Lists.late]; split
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    · rw [show Lists.step C' g a room .offer ⟨so, st⟩ j = pure (((none, ⟨so, st⟩, []), false), j) from if_neg h]
      exact settles_idle_here trivial ⟨rfl, rfl⟩
  | commit u salt S =>
    rcases so with _ | o
    · exact settles_idle_here trivial ⟨rfl, rfl⟩
    by_cases e : o.u = u ∧ a.i ∈ S.1 ∧ room.offer ∧ room.commit
    · suffices l : Post (fun _ => True) (Lists.step C' g a room (.commit u salt S) ⟨some o, st⟩ j) fun r _ =>
          Busy room (rankOf st) (offers r.1.1.2.2) (commits r.1.1.2.2) (rankOf r.1.1.2.1.other) from
        settles_busy_here hw (leaves_under (l K trivial) t) (.inl e.2.2.2)
      refine Post.ite (fun _ => Post.bind (Lists.post_any _ _) fun _ => Post.bind (Lists.post_any _ _) fun r => ?_) fun h => absurd e h
      rcases r with _ | k
      · exact Post.pure fun _ _ => .inl ⟨e.2.2.1, e.2.2.2, rfl, .inr ⟨rfl, rfl⟩⟩
      · exact Post.bind (Lists.post_any _ _) fun _ => Post.pure fun _ _ => .inl ⟨e.2.2.1, e.2.2.2, rfl, .inl ⟨rfl, le_rfl⟩⟩
    · rw [show Lists.step C' g a room (.commit u salt S) ⟨some o, st⟩ j = pure (((none, ⟨some o, st⟩, []), false), j) from if_neg e]
      exact settles_idle_here trivial ⟨rfl, rfl⟩
  | reveal => exact other ⟨nofun, nofun⟩ rfl
  | sign => exact other ⟨nofun, nofun⟩ rfl
theorem late_free : Free (Lists.toTriesLate C') Dealt.Call.isOra (every Tries.Call.isOra) (W.qOff + 3 * (3 * work ℓ) * W.qC) := by
  refine ⟨fun s => Few rank s.1.1.links, fun s => purse (G := setting ℓ W) 1 (3 * work ℓ) rank s.1.1.log s.1.1.links, fun i => ?_,
    fun x ⟨⟨s, n⟩, t⟩ m hx h => ?_, fun _ _ _ => trivial⟩
  · exact fun _ _ => ⟨(few_start rfl).1,
      (purse_start (G := setting ℓ W) (b := 1) (rank := rank) (v := ⟨none, none⟩) rfl).le.trans (by rw [Nat.one_mul])⟩
  refine Law.spends_map.2 (?_ : Law.Spends (whole ℓ W) ((Lists.answer C' x (s, n)).serve (under ℓ W) t)
    (purse (G := setting ℓ W) 1 (3 * work ℓ) rank s.log s.links + m) fun y r => Few rank y.1.2.1.links ∧
      purse (G := setting ℓ W) 1 (3 * work ℓ) rank y.1.2.1.log y.1.2.1.links + m ≤ r)
  by_cases hr : ∀ i l f y, x ≠ .request i l f y
  · have e : Lists.answer C' x (s, n) = (fun r => (r.1, r.2, n)) <$> (Sess.answer caller C' x s).via Lists.embed := by
      cases x <;> first | rfl | exact absurd rfl (hr _ _ _ _)
    have q := quiet C' x hx hr s
    rw [e]
    refine spends_kept (calls_under (n := 0) (Law.calls_map.2 (Lists.calls_embed (side := true) (fun _ _ => rfl) (fun _ _ => rfl) q.1)) t)
      (leaves_under (P := fun r => r.2.1.log = s.log ∧ r.2.1.links = s.links) (leaves_fmap (Lists.leaves_via _ q.2)) t) fun y r a l => ?_
    rw [a.1, a.2]; exact ⟨h, l⟩
  · simp only [ne_eq, not_forall, not_not] at hr; obtain ⟨i, l, f, y, rfl⟩ := hr
    have hw := Lists.calls_answer C' (c := front ℓ W) (side := true) (b := 1) (e := 0) (d := 1) (w := work ℓ) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => le_rfl) (fun x hx => (congrArg Bool.toNat (Bool.eq_false_iff.2 hx)).le) (fun _ => .inl le_rfl)
      (by unfold work; simp; omega) (by unfold work; simp; omega) (by unfold work; simp; omega) (by simp) _ hx (s, n)
    simp only [Lists.answer] at hw ⊢
    split
    · rename_i g E e₁ e₂
      simp only [e₁, e₂] at hw
      erw [serve_map]
      exact Law.spends_map.2 ((settle (G := setting ℓ W) (log := s.log) (gid := g.gid) (free := f) (k := (i, l)) (i := i) h m
        (late_settles C' g ⟨i, s.ks i, E⟩ _ y _ _ s.kept t (Law.calls_map.1 hw))).imp fun y r e => by dsimp only; convert e)
    · exact ⟨h, le_rfl⟩
theorem triesFree : TriesFree := fun _ _ C' => ⟨early_free C', late_free C'⟩
end Rime.Costs
