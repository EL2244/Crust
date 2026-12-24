import Common.Tools.Prog
import Rime.Proof.OpenSessions.Game
open Common
noncomputable section
namespace Rime.Sess.Box
open Classical Finset Function Shared.Games Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q : Type} {R : Q → Type} (m : Sim ℓ W R) (C' : PieceSet (setting ℓ W)) {s : State ℓ W}
theorem answer_deal {x} (img) (hs : s.star = some (some x)) (hi : s.img = none) : answer m C' (.deal img) s =
    (fun t => (some t, { s with img := some (update img C' t) })) <$> m.deal s.A x.2 (∑ C ∈ univ.erase C', img C) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := s; cases hs; cases hi; rfl
theorem answer_deal_none (img) (h : ∀ x, s.star = some (some x) → s.img ≠ none) : answer m C' (.deal img) s = pure (none, s) := by
  obtain ⟨_, _, _, _, _ | _ | x, _ | _, _, _, _, _, _, _⟩ := s <;> first | rfl | exact absurd rfl (h x rfl)
def Open (s : State ℓ W) (img : PieceSet (setting ℓ W) → Vec 6 Fq) (i : Parties ℓ) (E : PieceSet (setting ℓ W) → Pair) : Prop :=
  (∀ C ∈ held (G := setting ℓ W) i, C ≠ C' → Common.image s.A (E C) = img C) ∧
    ∀ S : Set ℓ W, i ∈ S.1 → ¬ Hidden C' i S → (setting ℓ W).check i S.1 (shareOf E i S)
def loaded (s : State ℓ W) (i : Parties ℓ) (E : PieceSet (setting ℓ W) → Pair) (ok : List (Set ℓ W × Bool)) : Bool × State ℓ W :=
  let s := { s with kept := { s.kept with rows := s.kept.rows ++ (ok.filter Prod.snd).map fun y : Set ℓ W × Bool => (i, y.1) } }
  if ok.all Prod.snd then (true, { s with shares := update s.shares i (some E) }) else (false, { s with lost := true })
def withStar (i : Parties ℓ) (E : PieceSet (setting ℓ W) → Pair) (x : Pair) := if i ∈ C'.1 then E else update E C' x
theorem answer_load {x img} (i E k) (hs : s.star = some (some x)) (hi : s.img = some img) : answer m C' (.load i E k) s =
    if Honest (G := setting ℓ W) i ∧ s.shares i = none then
      if Open C' s img i (withStar C' i E x.2) then loaded s i (withStar C' i E x.2) <$> (hiddenSets C' i).mapM fun S =>
        (S, ·) <$> m.check #(S.1.filter (· < i)) x.2 (restOf C' (withStar C' i E x.2) i S)
      else pure (false, { s with lost := true })
    else pure (false, s) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := s; cases hs; cases hi
  exact if_congr Iff.rfl (if_congr Iff.rfl rfl rfl) rfl
theorem answer_load_none (i E k) (h : ∀ x, s.star = some (some x) → s.img = none) : answer m C' (.load i E k) s = pure (false, s) := by
  obtain ⟨_, _, _, _, _ | _ | x, _ | _, _, _, _, _, _, _⟩ := s <;> first | rfl | exact absurd (h x rfl) nofun
def named (s : State ℓ W) (img : PieceSet (setting ℓ W) → Vec 6 Fq) (gid : Dig) (vs : Parties ℓ → Option W.identity.VK) : State ℓ W :=
  if s.group = none ∧ ∀ i, Honest (G := setting ℓ W) i → (s.shares i).isSome then
    { s with group := some ⟨gid, s.rho, s.A, img, fun j => if Honest (G := setting ℓ W) j then some (s.vs j) else vs j⟩ } else s
theorem answer_name (gid vs) : answer m C' (.name gid vs) s = pure ((), s.img.elim s fun img => named s img gid vs) := by
  obtain ⟨_, _, _, _, _, _ | _, _, _, _, _, _, _⟩ := s <;> rfl
def roomOf (s : State ℓ W) (G : Group (setting ℓ W)) (free : Bool) : Room :=
  let r := room (G := setting ℓ W) (s.log.map (G.gid, ·)) G.gid; { r with offer := free && r.offer }
theorem answer_request {G E} (i l free x) (hg : s.group = some G) (he : s.shares i = some E) :
    answer m C' (.request i l free x) s = (fun r => ((r.1.1.1, r.1.1.2.2), { s with
      links := update s.links (i, l) r.1.1.2.1, log := r.1.1.2.2.map (i, ·) ++ s.log, lost := s.lost || r.1.2, kept := r.2 })) <$>
      step m C' G ⟨i, s.ks i, E⟩ (roomOf s G free) x (s.links (i, l)) s.kept := by
  unfold answer; simp only [hg, he]; rfl
theorem answer_request_none (i l free x) (h : s.group = none ∨ s.shares i = none) :
    answer m C' (.request i l free x) s = pure ((none, []), s) := by
  unfold answer; rcases h with h | h
  · simp only [h]
  · simp only [h]; cases s.group <;> rfl
end Rime.Sess.Box
