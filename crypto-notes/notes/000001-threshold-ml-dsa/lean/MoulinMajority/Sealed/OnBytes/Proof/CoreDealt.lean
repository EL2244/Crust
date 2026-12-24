import MoulinMajority.Sealed.OnBytes.Proof.CoreDeal
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ} {t : Task G} {x : Sown G}

namespace Both
theorem Inv.root_task (h : w.Inv m) (A : Apart w.s.seen) {j v H t' root} (a : w.At j t x v H) (e : w.B.roots.lookup x.rid = some (t', root)) : t' = t := by
  obtain ⟨⟨n, u⟩, -⟩ := h.runs.roots _ _ _ e
  obtain ⟨n', -, u', -⟩ := a.2.2.2.named
  exact (Hashed.rid.inj (A.eq u u')).1
/-- The first process under an identifier starts the runs of the game. -/
theorem Inv.rooted (hG : G.Ok) (h : w.Inv (m + 1)) (A : Apart w.s.seen) (a : w.At i t x x.th []) : ∃ roots z root, roots.lookup x.rid = some (t, root) ∧
    (w.richer roots w.B.dealt w.B.base w.B.said z w.u.sown).Inv m ∧ ∀ (b : Books D) (c : Proc G), b.roots = w.B.roots → c.rid = x.rid → c.t = t →
      acts w.g (dealing i c) b (w.z, w.u) = acts w.g (replying i c) { b with roots := roots } (z, w.u) := by
  rcases e : w.B.roots.lookup x.rid with _ | ⟨t', root⟩
  swap
  · cases h.root_task A a e
    refine ⟨_, w.z, root, e, h.mono (Nat.le_succ m), fun b c e₁ e₂ _ => ?_⟩
    rw [dealing_eq, acts_then _ (acts_get ..), if_neg (by rw [e₁, e₂, e]; simp), ← e₁]
  obtain ⟨rfl, hi, ad, td⟩ := id a
  have rm := h.static.room
  obtain ⟨res, new, same, gd, len, ld, at', all⟩ := game_start (g := w.g) (u := w.u) hG h.static.good ad.1 (Admits.batched ad)
    ⟨by rw [Nat.mul_succ] at rm; omega, by omega⟩
  dsimp only at ld
  let root : Root G := fun j => (res.lookup j).getD (.inr 0)
  have rt {j c} (u : root j = .inl c) : res.lookup j = some (.inl c) := by
    rcases v : res.lookup j with _ | y <;> simp only [root, v, Option.getD] at u
    · cases u
    · rw [u]
  have gr : Grows w.B.roots ((x.rid, t, root) :: w.B.roots) := .cons fun _ v => by rw [e] at v; cases v
  have split {rid y} (v : ((x.rid, t, root) :: w.B.roots).lookup rid = some y) : rid = x.rid ∧ y = (t, root) ∨ rid ≠ x.rid ∧ w.B.roots.lookup rid = some y := by
    by_cases c : rid = x.rid
    · subst c; rw [lookup_at] at v; cases v; exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨c, (lookup_ne c).symm.trans v⟩
  refine ⟨_, ({ w.z.1 with runs := w.z.1.runs ++ new }, w.z.2), root, lookup_at, h.more A gr (.refl _) (.refl _) (.refl _) rfl (List.Subset.refl _) gd
    (by simp only [List.length_append]; rw [Nat.mul_succ] at rm; omega) h.static.sown (fun _ _ _ => .inl) (fun c p r₁ sp k _ mi => ?_) (fun _ _ _ => .inl) h.runs.dealt
    (fun rid t' root' v => ?_) fun rid t₁ r₁ j rid' t₂ r₂ j' c v v' u u' => ?_, fun b c e₁ e₂ e₃ => ?_⟩
  · refine ⟨?_, fun s a ha => let ⟨a', ha', rest⟩ := mi.2 s a ha; ⟨a', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha').1).trans ha', rest⟩⟩
    replace mi := mi.1
    unfold Mirror at mi ⊢; split at mi
    · obtain ⟨l, a', ha, rest⟩ := mi
      exact ⟨l, a', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha, rest⟩
    all_goals exact mi
  · rcases split v with ⟨rfl, u⟩ | ⟨-, u⟩
    · cases u
      obtain ⟨n, -, nr, -⟩ := td.named
      obtain ⟨c, hc⟩ := all x.i (mem_sdiff.2 ⟨ad.2.2.1, hi⟩) (share_kept h.static.keep ad)
      refine ⟨⟨n, nr⟩, ad.1, Admits.batched ad, fun j c u => (List.getElem?_eq_some_iff.1 (at' j c (rt u)).2).1, fun j mj sh => ?_, fun T u => ?_⟩
      · obtain ⟨c, u⟩ := all j mj sh; exact ⟨c, by simp [root, u], fun _ => (at' j c u).2⟩
      · exact ((h.static.good.base.tables _ (lookup_mem u) x.i c (by simp [sidOf, ad.2.2.1, root, hc])).not_ge (at' _ _ hc).1).elim
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.runs.roots _ _ _ u
    refine ⟨a₁, a₂, a₃, fun j c u => (a₄ j c u).trans_le (by simp), fun j mj sh => ?_, a₆⟩
    obtain ⟨c, u₁, u₂⟩ := a₅ j mj sh
    exact ⟨c, u₁, fun n => (List.getElem?_append_left (a₄ j c u₁)).trans (u₂ n)⟩
  · rcases split v with ⟨rfl, y⟩ | ⟨-, y⟩ <;> rcases split v' with ⟨rfl, y'⟩ | ⟨-, y'⟩
    · cases y; cases y'
      have := (at' _ _ (rt u)).2.symm.trans (at' _ _ (rt u')).2
      exact ⟨rfl, congrArg (·.party) (Option.some.inj this)⟩
    · cases y; exact (((h.runs.roots _ _ _ y').2.2.2.1 _ _ u').not_ge (at' _ _ (rt u)).1).elim
    · cases y'; exact (((h.runs.roots _ _ _ y).2.2.2.1 _ _ u).not_ge (at' _ _ (rt u')).1).elim
    · exact h.runs.once _ _ _ _ _ _ _ _ _ y y' u u'
  · rw [dealing_eq, acts_then _ (acts_get ..), if_pos (by rw [e₁, e₂, e]; rfl), e₃, acts_then _ (acts_lifts _ _ same), acts_then _ (acts_modify ..), e₁, e₂]
/-- The first process of a party under an identifier gives its run the reply to round 1. -/
theorem Inv.replied (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : Apart w.s.seen) (a : w.At i t x x.th []) {root} (rt : w.B.roots.lookup x.rid = some (t, root)) :
    ∃ dealt base z, dealt.lookup (x.rid, i) = some (w.msg t x []) ∧ (w.richer w.B.roots dealt base w.B.said z w.u.sown).Inv m ∧
      ∀ (b : Books D) (c : Proc G), b.roots = w.B.roots → b.dealt = w.B.dealt → b.base = w.B.base → b.shown = w.B.shown → c.sown i = x →
        acts w.g (replying i c) b (w.z, w.u) = acts w.g (binding i c b) { b with dealt := dealt, base := base } (z, w.u) := by
  obtain ⟨rfl, hi, ad, td⟩ := id a
  rcases e : w.B.dealt.lookup (x.rid, x.i) with _ | y
  swap
  · obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (by rw [e]; rfl))
    obtain ⟨t', root', x', v, H, a₁, -, a₃, a₄, a₅, -⟩ := h.runs.base _ _ _ eq
    cases rt.symm.trans a₁
    refine ⟨_, _, w.z, by rw [a₅, msg, msg, msgAt, msgAt, batch_nil ad a₃.1 a₄], h, fun b c e₁ e₂ e₃ _ e₅ => ?_⟩
    have r : c.rid = x.rid := by rw [← e₅]; rfl
    cases b; dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃
    rw [replying, acts_then _ (acts_get ..), r]; simp only [rt, e, Option.getD_some]
  obtain ⟨-, -, -, below, fr, tb⟩ := h.runs.roots _ _ _ rt
  obtain ⟨no, rn, fr⟩ := fr x.i (mem_sdiff.2 ⟨ad.2.2.1, hi⟩) (share_kept h.static.keep ad)
  obtain ⟨z, mv, moved, z₂, tb', tabs, mi⟩ := game_first (D := D) (K := w.K) (u := w.u) (rounds := x.i ∈ t.rounders) hG sd h.static.good h.static.keep ad hi rn below (fr e) tb
  have nb : w.B.base.lookup (x.rid, x.i) = none := Option.not_isSome_iff_eq_none.1 fun u => by have := (h.runs.dealt _).2 u; rw [e] at this; cases this
  have known {t' x'} (k : w.Known t' x') (e₁ : x'.i = x.i) (e₂ : x'.rid = x.rid) : False := by have := k.1; rw [e₁, e₂, e] at this; cases this
  have other {rid t' root' j} (u : w.B.roots.lookup rid = some (t', root')) {c} (v : root' j = .inl c) (n : (rid, j) ≠ (x.rid, x.i)) : some c ≠ some no := fun y => by
    cases y; obtain ⟨rfl, rfl⟩ := h.runs.once _ _ _ _ _ _ _ _ _ u rt v rn; exact n rfl
  have rm := h.static.room
  refine ⟨((x.rid, x.i), w.msg t x []) :: w.B.dealt, ((x.rid, x.i), ⟨no, x.i ∈ t.rounders, none, false, none⟩) :: w.B.base, z, lookup_at,
    h.more A (.refl _) (.cons fun _ u => by rw [e] at u; cases u) (.refl _) (.refl _) z₂ moved.tags moved.good
      (by have := moved.len; have := moved.leads; rw [z₂]; omega) h.static.sown (fun _ _ _ => .inl) (fun c q r₁ sp k eq mi => ?_) (fun rid j q eq => ?_) (fun c => ?_)
      (fun rid t' root' u => ?_) h.runs.once, fun b c e₁ e₂ e₃ e₄ e₅ => ?_⟩
  · obtain ⟨_, _, _, _, _, a₁, a₂, -⟩ := h.runs.base c.1 c.2 q eq
    exact mi.moved moved (other a₁ a₂ fun u => by rw [show c = (x.rid, x.i) from u, nb] at eq; cases eq) nofun
  · by_cases c : (rid, j) = (x.rid, x.i)
    swap; · exact .inl ((lookup_ne c).symm.trans eq)
    cases c; rw [lookup_at] at eq; cases eq
    refine .inr ⟨rfl, t, root, x, x.th, [], rt, rn, a, rfl, lookup_at, fun _ => ⟨.inl rfl, sent_nil ad, fun v' t' x' H' a' e' ne mj wh => ?_,
      fun v₀ t' x' th' H' c ts msg b n e' => known (h.known A b.1 b.2.2.2.2.2.2 (h.begun_said n)) b.1.1 e', mi.twin rfl⟩⟩
    obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 (wh x.i (mem_sdiff.2 ⟨mj, hi⟩))
    obtain ⟨t₀, x₀, r₀, H₀, b₁, -, b₃, -⟩ := h.records.view _ _ _ u
    obtain ⟨-, rfl, -⟩ := At.same A b₁ a'
    exact (known b₃ b₁.1 e').elim
  · by_cases u : c = (x.rid, x.i)
    · subst u; simp
    · rw [lookup_ne u, lookup_ne u]; exact h.runs.dealt c
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.runs.roots _ _ _ u
    refine ⟨a₁, a₂, a₃, moved.len ▸ a₄, fun j mj sh => ?_, ?_⟩
    · obtain ⟨c, u₁, u₂⟩ := a₅ j mj (z₂ ▸ sh)
      refine ⟨c, u₁, fun n => ?_⟩
      have ne : (rid, j) ≠ (x.rid, x.i) := fun y => by rw [y, lookup_at] at n; cases n
      rw [lookup_ne ne] at n
      exact (moved.early _ (other u u₁ ne)).trans (u₂ n)
    · by_cases c : rid = x.rid
      · subst c; cases rt.symm.trans u; exact tb'
      · intro T v; rw [Option.mem_def, tabs _ fun y => c (congrArg (·.2.2) y)] at v; exact a₆ T v
  · have r : c.rid = x.rid := by rw [← e₅]; rfl
    have sh : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = w.K.1 (pairOf i j) := fun i j u => by rw [← h.static.shown i j u, Books.key, Books.key, e₄]
    rw [replying, acts_then _ (acts_get ..), r, e₁, rt, e₂, e]
    simp only [Option.getD_some, rn, e₅]
    refine (acts_then _ (acts_lift _ (rights_each (v := fun j => if j ∈ G.corrupt then some (streams w.g w.K x.i x.rid j) else none) fun j => ?_))).trans
      ((acts_then _ (acts_lift _ mv)).trans ((acts_then _ (acts_modify ..)).trans (by rw [e₂, e₃, ← e₁]; rfl)))
    split_ifs with u
    · exact (rights_then _ (rights_openKey hi sh u)).trans ((rights_then _ (rights_cell ..)).trans (rights_then _ (rights_cell ..)))
    · rfl
end Both
end MoulinMajority.Sealed.OnBytes.Core
