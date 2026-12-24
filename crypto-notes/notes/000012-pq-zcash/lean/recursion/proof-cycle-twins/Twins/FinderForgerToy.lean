import Twins.FinderSetup
import Twins.ToyFourTwinsHistory
import Twins.ToyFourTwinsRuns
import Mathlib.Data.Fintype.Perm
/-! Instances of supply_light, authority_light, supply_setup: finder and forger read words off the rows. -/
open Classical
namespace LazyTwins.Joint
open Sys
variable {K : Type} [Fintype K] [Inhabited K] {a : Par K} {U : HTy} {Q : ℕ}
noncomputable def words (l : List (Row (T K))) : List K := l.map fun r => (dc r.W : Tb K).2.1
theorem rows (h : a.ln) (nf : ¬ a.fd) {B us l} (g : (S a).Graph B us l) : ∀ u ∈ us, ∃ y ∈ words l, a.F y = u.root := by
  suffices ∀ r ∈ l, ∃ y ∈ words l, a.F y = r.root from fun u m => let ⟨r, n, i⟩ := g.2 u m; i.2.2 ▸ this r n
  replace g := g.1
  induction l with
  | nil => nofun
  | cons r l ih =>
    have ih := fun n m => (ih g.2.2 n m).imp fun y (x : y ∈ words l ∧ a.F y = n.root) => And.intro (List.mem_cons_of_mem (dc r.W : Tb K).2.1 x.1) x.2
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    have x : run _ (if _ then _ else _) = _ := g.1.2.2.2.2
    rw [if_neg fun q => nf q.1] at x
    unfold ap at x
    split at x
    · rw [if_pos h] at x; exact ⟨_, List.mem_cons_self, Option.some.inj x⟩
    · rename_i e
      obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
      obtain ⟨r', m', i⟩ := g.2.1 c m
      exact Option.some.inj x ▸ i.2.2 ▸ ih r' m'
    · cases x
/-- an accepted root z gives the finder a preimage of z under the code F -/
theorem closed_supply_light (cm F) (z : K) (G : K → K × K) (A : K × K → P (T K) (Node (T K))) (l : ∀ τ, Len (A τ) Q) :
    let c := fun τ => (⟨cm, True, F, (G · = τ), False⟩ : Par K)
    (avg fun τ => prr (A τ) [] fun u E => (∀ v ∈ [u], (S (c τ)).AccBoth (b (c τ)) E v) ∧ u.root = z) ≤
      kapLt (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 0 0 Q +
      Fintype.card K / Fintype.card (K × K) + avg fun τ => prr (A τ) [] fun u E => Break F z (words ((S (c τ)).gr E Q [u])) := by
  intro c
  have := supply_light (U := ⟨Unit, Unit, Unit, Unit, Unit⟩) (Hs := []) (Q := Q) G (fun _ w => (dc w : Tb K).2.1) le_rfl nofun
    (fun _ => .ret ()) (fun τ _ => S (c τ)) (fun τ _ => b (c τ)) (fun τ _ => ⟨light trivial id, rare⟩) (fun τ _ => A τ)
    (fun τ _ _ x => by
      cases x
      exact ⟨nofun, fun _ _ r E y D s _ => (List.countP_le_length.trans s.length_le).trans (by simpa using l τ _ _ _ y)⟩)
    (fun u => [u]) (·.root = z) F z (id : K → K) z (fun _ l _ => words l) (fun _ _ _ => [])
    fun τ _ B u l _ g _ n _ e => let ⟨y, m, w⟩ := rows (a := c τ) trivial id g u List.mem_cons_self; n ⟨y, m, .inl (w.trans e)⟩
  have e : ∀ τ, prr (A τ) [] (fun _ _ => Break (id : K → K) z []) = 0 := fun τ =>
    le_antisymm (prr_le_pr.trans (pr_zero fun _ _ _ => by simp [Break]).le) prr_nonneg
  simpa only [ex, pr_zero fun _ _ _ => not_not.2 keys, e, avg_const, add_zero, List.length_nil] using this
/-- a device signs r by a preimage under the public F; an accepted root that was not asked for gives a forgery -/
theorem closed_authority_light {Γ : Type} (cm) (G : K → K × K) (A : K × K → (K → K) → Game (T K).C K K K Γ) (bl : Γ → List (Node (T K)))
    (l : ∀ τ F (s : K → K), Len (T := T K) ((A τ F).play (fun s r => .ret (s r, s)) s []) Q) :
    let c := fun τ F => (⟨cm, True, F, (G · = τ), False⟩ : Par K)
    let su := fun s : Equiv.Perm K => (.ret (s.symm, s) : P (T K) ((K → K) × (K → K)))
    let dv := fun (s : K → K) r => (.ret (s r, s) : P (T K) (K × (K → K)))
    (avg fun τ => game su dv (A τ) fun F x E => (∀ u ∈ bl x.1, (S (c τ F)).AccBoth (b (c τ F)) E u) ∧ ∃ u ∈ bl x.1, u.root ∉ x.2.map (·.1)) ≤
      kapLt (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 0 0 Q +
      Fintype.card K / Fintype.card (K × K) + avg fun τ => game su dv (fun F => (A τ F).forger
        (fun γ _ W => words ((S (c τ F)).gr W Q (bl γ))) [] []) fun F x _ => ∃ y ∈ x.1, F y ∉ x.2.map (·.1) := by
  intro c su dv
  have := authority_light (U := ⟨Unit, Unit, Unit, Unit, Unit⟩) (Hs := []) (Q := Q) G (fun _ w => (dc w : Tb K).2.1) le_rfl nofun
    (fun _ => su) (fun s r => (s r, s)) (fun τ F => S (c τ F)) (fun τ F => b (c τ F)) (fun _ => []) (fun τ _ => ⟨light trivial id, rare⟩) A
    (fun τ _ _ _ x => by
      cases x
      exact ⟨rfl, nofun, fun _ r E y D s _ => (List.countP_le_length.trans s.length_le).trans (by simpa using l τ _ _ _ _ _ y)⟩)
    bl (fun _ x => ∃ u ∈ bl x.1, u.root ∉ x.2.map (·.1)) (fun _ _ _ _ => False) (fun _ _ _ _ => False) (fun _ _ l => words l)
    (fun F x => ∃ y ∈ x.1, F y ∉ x.2.map (·.1))
    fun τ F B x l _ g _ _ _ ⟨u, m, n⟩ => let ⟨y, m, w⟩ := rows (a := c τ F) trivial id g u m; ⟨y, m, (show F y = _ from w) ▸ n⟩
  refine this.trans (add_le_add le_rfl (avg_mono fun τ => ?_))
  rw [game_zero su dv (A τ) fun _ _ _ => id]
  simp [setup, su, dv, ex, keys]
end LazyTwins.Joint
namespace LazyTwins.JointHistory
open Sys
variable {K : Type} [Fintype K] [Inhabited K] {a : Par K} {Q : ℕ}
theorem called (h : ¬ a.ln) {B l} (g : (S a).Lk B l) : ∀ r ∈ l, ∃ c, (S a).isApp c ∧ B c = some r.root := by
  induction l with
  | nil => nofun
  | cons r l ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih g.2.2⟩
    have x : run _ (ap a _ r.id _) = _ := g.1.2.2.2.2
    unfold ap at x
    split at x
    · rw [if_neg h, run_call] at x
      obtain ⟨v, y, x⟩ := Option.bind_eq_some_iff.1 x
      exact ⟨_, ⟨h, rfl⟩, Option.some.inj x ▸ y⟩
    · rename_i e
      obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
      obtain ⟨r', m', i⟩ := g.2.1 c m
      exact Option.some.inj x ▸ i.2.2 ▸ ih g.2.2 r' m'
    · cases x
/-- full twins: an accepted root is the value of a logged ledger call, so it is not 0; no machine term is left -/
theorem closed_supply_full (h : ¬ a.ln) (A : P (T K) (Node (T K))) (l : Len A Q) :
    prr A [] (fun u E => (∀ v ∈ [u], ((S a).plus [H a]).AccBoth (b a) E v) ∧ u.root = default) ≤
      kapRows (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 Q + Q * (1 / Fintype.card K) +
      (1 : ℕ) * (Q * (1 / Fintype.card K) + Q ^ 2 * (1 / Fintype.card K) / 2) := by
  have := supply_setup (Q := Q) (m := 1) (su := (.ret () : P (T K) Unit)) (Sig := fun _ => S a)
    ⟨fun _ _ x => by cases x; exact nofun, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ (fun _ => [H a]) (by positivity) (fun _ => b a)
    (fun _ => ⟨sound, fun _ m => by cases List.mem_singleton.1 m; exact ⟨soundH, fun n => (n rfl).elim⟩, rare, rfl, rareH,
      fun c i => Option.eq_none_iff_forall_ne_some.2 fun e x => by
        have y := cell_parse x
        have n := i.2
        rcases e with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> first | (cases y; cases n) | cases y | (obtain ⟨-, y⟩ := Option.ite_none_right_eq_some.1 y; cases y; cases n)⟩)
    (fun _ => A) (fun _ _ x _ => by
      cases x
      exact ⟨fun _ _ => nofun, fun r E y D s _ => (List.countP_le_length.trans s.length_le).trans (by simpa using l _ _ _ y)⟩)
    (fun u => [u]) (fun u _ => u.root = default) (id : K → K) default (id : K → K) default (fun _ _ _ => []) (fun _ _ _ => [])
    fun _ B u l _ _ g _ c _ _ e => let ⟨r, n, i⟩ := g.2 u List.mem_cons_self; let ⟨x, y, z⟩ := called h g.1 r n
      (c x _ y z).1 (i.2.2.trans e)
  have e : prr A [] (fun _ _ => Break (id : K → K) default []) = 0 :=
    le_antisymm (prr_le_pr.trans (pr_zero fun _ _ _ => by simp [Break]).le) prr_nonneg
  simpa only [ex, pr_zero fun _ _ _ => not_not.2 keys, e, add_zero] using this
end LazyTwins.JointHistory
