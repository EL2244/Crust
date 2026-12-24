import MoulinHelped.Sealed.OnBytes.Proof.CorePaired
/-! # Two parties on one transcript end with one ready batch, also under their own keys and shares -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

variable {t : Task G} {g : Fix G} {K K' : Keys G} {recs recs' : Shares G} {x x' : Sown G}
theorem abreast_two (ad : Admits x.i (mine recs x.i) t) (ad' : Admits x'.i (mine recs' x'.i) t) (H : Hist G) : ∀ H' : Hist G, H.map (·.1) = H'.map (·.1) →
    Abreast (batchAt D g K recs t x H).2 (batchAt D g K' recs' t x' H').2 := by
  obtain ⟨ok, ⟨S, key, n, bt⟩, mem, sh⟩ := admits_iff.1 ad
  obtain ⟨-, -, mem', sh'⟩ := admits_iff.1 ad'
  induction H with
  | nil =>
    intro H' e
    obtain rfl : H' = [] := List.map_eq_nil_iff.1 e.symm
    have e : batchAt D g K recs t x [] = _ := (eval_begin (m := {})).trans (if_pos ⟨rfl, ok, ⟨S, key, n, bt⟩, mem, sh⟩)
    have e' : batchAt D g K' recs' t x' [] = _ := (eval_begin (m := {})).trans (if_pos ⟨rfl, ok, ⟨S, key, n, bt⟩, mem', sh'⟩)
    have pr : Paired (second t x.i) (second t x'.i) := (Paired.send (paired_party (i := x.i) (j := x'.i) ⟨S, key, n, bt⟩)).2 {} 0 0
    rw [e, e']
    refine ⟨fun _ _ a u a' u' k w k' w' s v s' v' => ?_, nofun⟩
    cases u; cases u'
    generalize second t x.i = p at pr w v; generalize second t x'.i = p' at pr w' v'
    cases p <;> cases w; cases p' <;> cases w'; cases v; cases v'; exact pr
  | cons e H ih =>
    rintro (_ | ⟨⟨r', h'⟩, H'⟩) eq
    · cases eq
    obtain ⟨r, h⟩ := e
    obtain ⟨rfl, eq'⟩ : r = r' ∧ H.map Prod.fst = H'.map Prod.fst := List.cons.inj eq
    clear eq; have eq := eq'
    have len : H'.length = H.length := by simpa using (congrArg List.length eq).symm
    by_cases q : r.request.1 ≠ []
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_pos q]; exact ⟨fun _ _ => nofun, nofun⟩
    have st := (stage_at (D := D) (g := g) (K := K) ad H).2
    have st' := (stage_at (D := D) (g := g) (K := K') ad' H').2
    have ih := ih H' eq
    have rest {K : Keys G} {recs : Shares G} {x : Sown G} {H h} (u : InReady t H (batchAt D g K recs t x H) ∨ InDead (batchAt D g K recs t x H)) :
        batchAt D g K recs t x ((r, h) :: H) = ((.quiet, 0), (batchAt D g K recs t x H).2) := by
      rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q, calm, rests u]
    have short {K : Keys G} {recs : Shares G} {x : Sown G} {H} (ad : Admits x.i (mine recs x.i) t) (u : InEarly g K t x H (batchAt D g K recs t x H) ∨ InLoad t x H (batchAt D g K recs t x H)) :
        H.length < lockAt t + 2 := Sent.short (D := D) (g := g) (K := K) ad (by
      obtain ⟨-, -, _, _, _, -, -, -, -, u, -⟩ | ⟨-, -, -, _, _, _, -, -, -, -, -, u, -⟩ := u <;> exact ⟨_, u⟩)
    rcases st' with st' | st' | st' | st'
    rotate_right
    · rw [rest (.inr st')]; exact (Abreast.dead st' _).2
    all_goals rcases st with st | st | st | st
    any_goals (rw [rest (.inr st)]; exact (Abreast.dead st _).1)
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q, show batchAt D g K' recs' t x' ((r, h') :: H') = _ from if_neg q]
      generalize batchAt D g K recs t x H = y at ih st; generalize batchAt D g K' recs' t x' H' = y' at ih st'
      obtain ⟨-, p₀, a, s, k, ba, tr, w, hd, -, -, -⟩ := st
      obtain ⟨-, p₀', a', s', k', ba', tr', w', hd', -, -, -⟩ := st'
      have pr := (Paired.send (ih.1 p₀ p₀' a ba a' ba' k w k' w' _ hd _ hd')).2 r (h false) (h' false)
      simp only [calm, eval_reply, ba, ba', if_neg q, p₀, p₀', if_true, eval_before]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · exact ⟨fun _ _ _ v _ _ _ w => (by cases v; cases w), fun c v => by cases p₀.symm.trans v⟩
      rcases took_cases w' hd' r h' (fun _ _ => true) with ⟨z, u', -⟩ | u' <;> rw [u']
      · exact ⟨fun _ _ _ _ _ v _ _ _ w => (by cases v; cases w), fun _ _ c v => by cases p₀'.symm.trans v⟩
      dsimp only at pr ⊢
      generalize k r _ = p at pr; generalize k' r _ = p' at pr
      let b := tookEarly x.i (coinsAt g t x H r) a r h; let b' := tookEarly x'.i (coinsAt g t x' H' r) a' r h'
      have tb : b'.transcript = b.transcript := by simp only [b, b', tookEarly, tr, tr', eq]
      cases p with
      | ask z => exact z.elim
      | fail => exact ⟨fun _ _ _ v _ _ _ w => (by cases v; cases w), fun c v => by cases p₀.symm.trans v⟩
      | send s₁ k₁ =>
        refine ⟨fun _ n' _ v _ v' _ w₁ _ w₁' _ z _ z' => ?_, fun c v => by cases p₀.symm.trans v⟩
        obtain u₁ | ⟨_, _, rfl, -⟩ := id pr
        · cases p' <;> cases u₁
          cases v'; cases w₁'
        · cases v; cases v'; cases w₁; cases w₁'; cases z; cases z'; exact pr
      | done z =>
        obtain u₁ | rfl := pr
        · cases p' <;> cases u₁
          exact ⟨fun _ _ _ _ _ v _ _ _ w => (by cases v; cases w), fun _ _ c v => by cases p₀'.symm.trans v⟩
        obtain ⟨S', n', af⟩ : ∃ S' n', t.afterCommit = .batch S' key n' := by subst bt; rcases n with ⟨_, _ | _, _⟩ <;> exact ⟨_, _, rfl⟩
        have af₁ : b.transcript.afterCommit.task = .batch S' key n' := by rw [Transcript.after_t, ← af]; simp only [b, tookEarly, tr]
        simp only [onEarly]
        rw [commit_batch af₁, commit_batch (a := b') (tb ▸ af₁), loading, loading, tb]
        refine ⟨fun u => (by simp at u), fun c v c' v' => ?_⟩
        cases v; cases v'
        exact abreast_next (paired_loading _ _ _).asked rfl rfl rfl rfl
    · have := st.1; have := st'.1; omega
    · have := st.1; have := st'.1; omega
    · have := st.1; have := st'.1; omega
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q, show batchAt D g K' recs' t x' ((r, h') :: H') = _ from if_neg q]
      generalize batchAt D g K recs t x H = y at ih st; generalize batchAt D g K' recs' t x' H' = y' at ih st'
      obtain ⟨-, -, bs, c, s, k, p₀, -, res, w, hd, -⟩ := st
      obtain ⟨-, -, bs', c', s', k', p₀', -, res', w', hd', -⟩ := st'
      obtain ⟨a, ba⟩ := Option.isSome_iff_exists.1 bs
      obtain ⟨a', ba'⟩ := Option.isSome_iff_exists.1 bs'
      have pr := ((Paired.send ((ih.2 c p₀ c' p₀').1 k w k' w' _ hd _ hd')).2 r (h false) (h' false)).asked (o := ora g)
      simp only [calm, eval_reply, ba, ba', if_neg q, p₀, p₀', eval_after]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · refine ⟨fun u => (by simp at u), fun _ v _ _ => ?_⟩
        cases v; exact ⟨nofun, fun p v => by rw [show (tookLate c r).result = none from res] at v; cases v⟩
      rcases took_cases w' hd' r h' (fun _ _ => true) with ⟨z, u', -⟩ | u' <;> rw [u']
      · refine ⟨fun u => (by simp at u), fun _ _ _ v => ?_⟩
        cases v; exact ⟨fun _ _ => nofun, fun _ _ p v => by rw [show (tookLate c' r).result = none from res'] at v; cases v⟩
      refine ⟨fun u => (by simp at u), fun _ v _ v' => ?_⟩
      cases v; cases v'
      exact abreast_next (c := tookLate c r) (c' := tookLate c' r) pr rfl rfl res res'
    · have := st.1; have := short ad' (.inr st'); omega
    · have := st'.1; have := short ad (.inl st); omega
    · have := st'.1; have := short ad (.inr st); omega
    · rw [rest (.inl st), rest (.inl st')]; exact ih
end MoulinHelped.Sealed.OnBytes.Core
