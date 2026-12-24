import RobustTables.Proof.Sound.Stays
import RobustTables.Proof.After.Values

/-! # Progress: the moves of honest signers in a dispute -/
noncomputable section
namespace RobustTables.Sound.Dispute
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats}

variable (C g) in
/-- The sketches of an honest signer. -/
def sketches (d : X.Dispute) (j l : p.Party) : X.Both :=
  if l ∈ d.view.list.signers.erase j then sketch d (g.late (.weights d)) (g.pairPads C j d.view l) (g.masks d s(j, l)) else 0
/-- The record after the answer of `j`. -/
def answer (W : X.Held) (j : p.Party) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both) : X.Held := { W with
  desk := { W.desk with book := W.desk.book.leave j d.view.list.coin fun _ => False }
  answered := update W.answered j (update (W.answered j) d.view.list.coin (some (d, ψ))), told := update W.told j (insert (.row d mine ψ) (W.told j)) }

theorem plays_dispute {F : X.Front} {W : X.Held} {V : Vault p} {d : X.Dispute} {j : p.Party} {n : ℕ} {ch : p.Party → Chain X.R} {a t}
    (seen : W.seen j d.view.list.coin = some ⟨d.view, d.chals, n⟩) (holds : (j, d.view.list.coin) ∈ W.holds) (new : W.answered j d.view.list.coin = none)
    (le : d.height ≤ n) (last : d.height = 0 ∨
      ch j = (W.desk.setting []).chain C' (bodyView d.view (d.height - 1)) (g.secrets d.view.list) (.ofNat 16 (d.height - 1)) j)
    (h : Plays C C' Q key g ((Round.dispute d.view.list.coin d.height d.dl ch).honest j) (F, W, V) a t) :
    a = some (sketches C g d j) ∧
      t = (F, answer W j d (below d.height (padded C C' key g W.desk V d.view d.chals j)) (sketches C g d j), V) := by
  obtain ⟨r, h1, e⟩ := path_map.1 h
  clear h; subst e
  obtain ⟨F', W', V'⟩ := t
  obtain ⟨e, h⟩ := (plays_late (by simp) (by simp)).1 h1
  clear h1; obtain rfl : F' = F := e
  have c : (j, d.view.list.coin) ∈ W.holds ∧ W.answered j d.view.list.coin = none ∧ d.height ≤ n := ⟨holds, new, le⟩
  simp only [step, seen, Option.elim_some, if_pos c, mem_fixed_bind, mem_secrets, exists_eq_left] at h
  rw [After.chain_chals W.desk [] d.chals] at last
  rw [if_pos last] at h
  simp only [mem_fixed_bind, mem_weights, mem_masksOf, mem_pairPads, exists_eq_left, mem_fixed_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem plays_sign {F : X.Front} {W : X.Held} {V : Vault p} {d : X.Dispute} {ψ : p.Party → p.Party → X.Both} {j : p.Party} {other : p.Party → p.Party} {a t}
    (done : W.answered j d.view.list.coin = some (d, ψ j)) (holds : (j, d.view.list.coin) ∈ W.holds) (mem : other j ∈ d.view.list.signers.erase j)
    (zero : True' C' key g (F, W, V) j (.inr (.row d (d.dl j) (ψ j)))) (told : .row d (d.dl j) (ψ j) ∈ W.told j)
    (h : Plays C C' Q key g ((Round.sign d ψ other).honest j) (F, W, V) a t) :
    a ≠ none ∧ t = (F, { W with signed := insert (j, other j, d, ψ j (other j)) W.signed }, V) := by
  obtain ⟨r₀, s, h0, h'⟩ := path_bind.1 h
  obtain ⟨rfl, hr⟩ := plays_judge h0
  obtain ⟨r, ⟨F', W', V'⟩, h1, rfl, rfl⟩ := path_bind.1 h'
  clear h h'
  obtain ⟨e, h⟩ := (plays_late (by simp) (by simp)).1 h1
  clear h1; obtain rfl : F' = F := e
  simp only [step, done, Option.elim_some, if_pos (And.intro holds mem), mem_fixed_pure, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨by rw [if_pos ⟨hr.2 ⟨zero, .inr told⟩, trivial⟩]; nofun, rfl⟩

variable {u u' : Both' Z}
theorem runs_pair {j l : p.Party} {d : X.Dispute} {ψ ψ' : X.Both} {r}
    (c : j ≠ l ∧ ψ ≠ ψ' ∧ (j ∈ C ∨ (j, l, d, ψ) ∈ u.2.2.1.signed) ∧ (l ∈ C ∨ (l, j, d, ψ') ∈ u.2.2.1.signed))
    (h : Runs C C' Q key g Z (order (.pair j l d ψ ψ')) u r u') :
    r = some (g.masks d s(j, l)) ∧ Quiet g Z (u.1, u.2.1, { u.2.2.1 with opened := insert s(j, l) u.2.2.1.opened }, u.2.2.2) u' := by
  obtain ⟨N, F, W, V⟩ := u
  obtain ⟨a, ⟨F', W', V'⟩, h1, h2⟩ := path_bind.1 (runs_order.1 h).1
  obtain ⟨b, s, h3, e, e'⟩ := path_bind.1 h2
  obtain ⟨e₁, h₁⟩ := (plays_late (by simp) (by simp)).1 h1
  clear h h1 h2; obtain rfl : F' = F := e₁
  simp only [step, if_pos c, mem_fixed_map, mem_masksOf, exists_eq_left, Prod.mk.injEq] at h₁
  obtain ⟨rfl, rfl, rfl⟩ := h₁
  exact ⟨(Prod.mk.inj e).1, by rw [show u' = (b.2, s) from Prod.ext (Prod.mk.inj e).2 e']; exact tell_quiet h3⟩

theorem runs_pads {y : Label p} {e : Sym2 p.Party} {r} (c : e ∈ u.2.2.1.opened) (h : Runs C C' Q key g Z (order (.pads y e)) u r u') :
    u' = u ∧ r = some (g.pads C y e) := by
  obtain ⟨N, F, W, V⟩ := u
  obtain ⟨N', F', W', V'⟩ := u'
  obtain ⟨a, h1, e⟩ := path_map.1 (runs_order.1 h).1
  clear h; obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  obtain rfl : N' = N := e'
  obtain ⟨e', h⟩ := (plays_late (by simp) (by simp)).1 h1
  clear h1; obtain rfl : F' = F := e'
  simp only [step, if_pos c, mem_fixed_map, mem_padsAt, exists_eq_left, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The pads that (D3) shows are those of both ends. -/
theorem runs_pairPads {v : View p} {j l : p.Party} {π} (c : s(j, l) ∈ u.2.2.1.opened)
    (h : Runs C C' Q key g Z (List.sum <$> (trail v).mapM fun y => (fun m : Option (y.Msg X.R) => spread y (y.gather j fun _ => m.getD 0)) <$>
      order (.pads y s(j, l))) u π u') : u' = u ∧ π = g.pairPads C j v l := by
  obtain ⟨L, h1, rfl⟩ := path_map.1 h
  have := path_mapM (I := fun _ t => t = u) (P := fun y x => x = spread y (y.gather j fun _ => g.pads C y s(j, l))) (fun y _ s a t e hp => by
    subst e
    obtain ⟨m, hq, rfl⟩ := path_map.1 hp
    obtain ⟨rfl, rfl⟩ := runs_pads c hq
    exact ⟨rfl, rfl⟩) h1 rfl
  exact ⟨this.1, congrArg _ (forall₂_eq_map.1 this.2)⟩
theorem pairPads_swap (v : View p) (j l : p.Party) : g.pairPads C l v j = g.pairPads C j v l := by
  have := After.gathered_party l v j fun y _ => g.pads C y s(j, l)
  rw [Fixed.pairPads, Sym2.eq_swap]
  exact this

/-- An answer in a dispute leaves the rest alone. -/
theorem beside_answer (N : X.Net Z.σ) (F : X.Front) (W : X.Held) (V : Vault p) (j : p.Party) (d : X.Dispute) (mine ψ) :
    Beside Z d.view.list (N, F, W, V) (N, F, answer W j d mine ψ, V) where
  front := rfl
  vault := ⟨_, rfl, fun _ _ h => h⟩
  fixed := rfl
  roots := rfl
  named := rfl
  key := rfl
  made := rfl
  committed := rfl
  tries := rfl
  took := rfl
  free i y _ h := by
    show update W.desk.book.mark j _ i y = _
    by_cases e : i = j
    · subst e
      have h : W.desk.book.mark i y = some .free := h
      rw [update_self, if_neg (by simp [Book.In, h]), h]
    · rw [update_of_ne e]; exact h
  answered i n hn := by
    show update W.answered j _ i n = _
    by_cases e : i = j
    · subst e; rw [update_self, update_of_ne hn]
    · rw [update_of_ne e]
/-- A change of signed sketches or opened pairs leaves the rest alone. -/
theorem beside_signed (l : Listing p) (N : X.Net Z.σ) (F : X.Front) (W : X.Held) (V : Vault p) (a b) :
    Beside Z l (N, F, W, V) (N, F, { W with signed := a, opened := b }, V) :=
  ⟨rfl, ⟨_, rfl, fun _ _ h => h⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ _ => rfl⟩

end RobustTables.Sound.Dispute
