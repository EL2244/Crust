import Rime.Estimates.Repair.Proof.MoveMacMade
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β γ δ : Type} [M : Caps]

section
omit M
variable {g' : (z : Spot G) → Spot.Ans z} {W : β → Prop} {Rl : α → β → Prop}
theorem twinG_side {z : Spot G} {f : Spot.Ans z → Mid T α} {f' : Spot.Ans z → Mid T β}
    (h : TwinG g' W Rl (f (g' z)) (f' (g' z))) : TwinG g' W Rl (side z >>= f) (side z >>= f') := .left z (.right z h)
theorem twinG_pure_bind {a b : γ} {f : γ → Mid T α} {f' : γ → Mid T β} (h : TwinG g' W Rl (f a) (f' b)) :
    TwinG g' W Rl (pure a >>= f) (pure b >>= f') := h
theorem twinG_bind_bind {p : Mid T γ} {f : γ → Mid T δ} {k : δ → Mid T α} {f' : γ → Mid T δ} {k' : δ → Mid T β}
    (h : TwinG g' W Rl (p >>= fun a => f a >>= k) (p >>= fun a => f' a >>= k')) :
    TwinG g' W Rl ((p >>= f) >>= k) ((p >>= f') >>= k') := by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact h
theorem twinG_elim {o : Option γ} {a : Mid T α} {a' : Mid T β} {f : γ → Mid T α} {f' : γ → Mid T β}
    (h : TwinG g' W Rl a a') (h' : ∀ v, TwinG g' W Rl (f v) (f' v)) : TwinG g' W Rl (o.elim a f) (o.elim a' f') := by
  cases o
  · exact h
  · exact h' _
theorem twinG_map {p : Mid T γ} {p' : Mid T δ} {f : γ → α} {f' : δ → β}
    (h : TwinG g' (fun b => W (f' b)) (fun a b => Rl (f a) (f' b)) p p') : TwinG g' W Rl (f <$> p) (f' <$> p') :=
  h.map (fun _ w => w) fun _ _ r => r
theorem twinG_pure {a : α} {b : β} (r : Rl a b) : TwinG g' W Rl (pure a : Mid T α) (pure b) := .ret r
theorem twinG_then {p : Mid T γ} {f : γ → Mid T α} {f' : γ → Mid T β} (h' : ∀ a, TwinG g' W Rl (f a) (f' a)) :
    TwinG g' W Rl (p >>= f) (p >>= f') := TwinG.then h'
end

def Good (g : Tab3 T) (o : Over G) : Prop := Rec g o.made ∧ Apart o.made
omit M in
def SettledAfter (g : Tab3 T) (x : Call T) (o : Over G) (gh : Ghost) (b : x.Reply × Over G) : Prop := Settled g b.2 (gh.next x o b.2)
omit M in
def InStep (g : Tab3 T) (x : Call T) (o : Over G) (gh : Ghost) (a b : x.Reply × Over G) : Prop :=
  (a = b ∧ Good g b.2) ∨ SettledAfter g x o gh b
omit M in
theorem inStep_same {g : Tab3 T} {x : Call T} {o : Over G} {gh : Ghost} (hg : Good g o) {a : x.Reply × Over G}
    (h : a.2.made = o.made) : InStep g x o gh a a := .inl ⟨rfl, by unfold Good; rw [h]; exact hg⟩
omit M in
theorem same_of_input {g : Tab3 T} {m : List Made} (hr : Rec g m) {e z : Made} (he : macAt g e.input = e.mac)
    (hz : z ∈ m) (hi : z.input = e.input) : z = e := by
  have hm : z.mac = e.mac := (hr z hz).symm.trans (by rw [hi]; exact he)
  obtain ⟨a1, a2, a3, a4, a5⟩ := z; obtain ⟨b1, b2, b3, b4, b5⟩ := e
  simp only [Made.input, Made.mac, Prod.mk.injEq] at hi hm ⊢
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hm⟩
omit M in
theorem inStep_shut {g : Tab3 T} {x : Call T} {o : Over G} {gh : Ghost} (hg : Good g o) {e : Made}
    (he : macAt g e.input = e.mac) {a b : x.Reply × Over G} (ha : a.2.made = e :: o.made)
    (hab : a = (b.1, { b.2 with lost := a.2.lost }))
    (hl : b.2.lost = (a.2.lost || decide (∃ z ∈ o.made, z.1 = e.1 ∧ z.2.2.2.2 = e.2.2.2.2 ∧ z ≠ e))) :
    InStep g x o gh a b := by
  have hb : b.2.made = e :: o.made := by rw [← ha, hab]
  have same (nc : ¬ ∃ z ∈ o.made, z.1 = e.1 ∧ z.2.2.2.2 = e.2.2.2.2 ∧ z ≠ e) : a = b := by
    have hl' : b.2.lost = a.2.lost := by rw [hl]; simp [nc]
    rw [hab, ← hl']
  have hrec : Rec g b.2.made := by
    rw [hb]; intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [he, hg.1 y hy]
  by_cases hi : e.input ∈ o.made.map Made.input
  · obtain ⟨y, hy, hyi⟩ := List.mem_map.1 hi
    have ye : y = e := same_of_input hg.1 he hy hyi
    subst ye
    refine .inl ⟨same fun ⟨z, hz, _, hzm, hne⟩ => hne (same_of_input hg.1 he hz (hg.2 z hz y hy hzm)), hrec, ?_⟩
    rw [hb]; intro z hz z' hz' h
    exact hg.2 z (by rcases List.mem_cons.1 hz with rfl | hz <;> assumption) z'
      (by rcases List.mem_cons.1 hz' with rfl | hz' <;> assumption) h
  · by_cases hm : e.mac ∈ o.made.map Made.mac
    · right; left
      simp only [Ghost.next, hit, hb, Bool.or_eq_true, decide_eq_true_eq]
      exact .inr ⟨trivial, hi, .inl hm⟩
    · refine .inl ⟨same fun ⟨z, hz, _, hzm, _⟩ => hm (List.mem_map.2 ⟨z, hz, hzm⟩), hrec, ?_⟩
      rw [hb]; intro z hz z' hz' h
      rcases List.mem_cons.1 hz with h1 | h1 <;> rcases List.mem_cons.1 hz' with h2 | h2
      · rw [h1, h2]
      · exact (hm (List.mem_map.2 ⟨z', h2, by rw [← h1]; exact h.symm⟩)).elim
      · exact (hm (List.mem_map.2 ⟨z, h1, by rw [← h2]; exact h⟩)).elim
      · exact hg.2 z h1 z' h2 h
omit M in
theorem offers_56 : (offers (T := T) 5 : Over G → ℕ → Dig → Party G → G.W.kem.DK → Party G × Parcel G → Mid T (List (Still.Offer G))) =
    offers 6 := by
  funext s k gid q dk b
  simp only [offers, streamOf, Nat.reduceLeDiff, true_and, ↓reduceIte]
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem twin_take (g : Tab3 T) (k r q l) (o : Over G) (gh : Ghost) (hg : Good g o) :
    TwinG (gs g) (SettledAfter g (.take k r q l) o gh) (InStep g (.take k r q l) o gh) (act 5 (.take k r q l) o)
      (act 6 (.take k r q l) o) := by
  unfold act; dsimp only
  simp only [checked, cover', shut, labour, give, offers_56, streamOf, plain, Over.join, Nat.reduceLeDiff,
    Nat.reduceEqDiff, true_and, false_and, decide_false, Bool.or_false, ↓reduceIte]
  repeat' first
    | (with_reducible apply twinG_side)
    | (with_reducible apply twinG_pure_bind; try dsimp only)
    | (with_reducible apply twinG_bind_bind)
    | (with_reducible apply twinG_ite <;> intro)
    | (with_reducible apply twinG_elim)
    | (with_reducible apply twinG_map)
    | (with_reducible apply twinG_then; intro)
    | (split)
    | (with_reducible apply twinG_pure)
    | (exact inStep_same hg rfl)
    | (exact inStep_shut hg rfl rfl rfl (by simp))
    | (intro)
end Rime.Estimates.Repair.Moves.MacHop
