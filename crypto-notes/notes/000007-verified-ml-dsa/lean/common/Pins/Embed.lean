import Pins.Textbook
import Pins.Game
/-! A win in the textbook game is a win in the game on calls. -/
namespace MlDsa.Pins
open Skel Skel.Dist Signer Classical Orc Textbook
open Problems (bytesOf Y)
variable {X : Type} {run : X → Exec} {x : X} {quick : Bool}

theorem said_see (l : Events) : said (.seen (l.map outside)) = (reply l).1 := by
  induction l with
  | nil => rfl
  | cons e l ih => cases e <;> first | rfl | exact ih
/-- The replies are those of the algorithms. -/
def Replies (run : X → Exec) (x : X) (quick : Bool) : Prop := ∀ O (ξ : Seed), ∃ r l, Gives O (Fips.keyGen (bytesOf ξ)) r ∧
  Gives O (run x .keygen [[], [], [], bytesOf ξ]) l ∧ reply l = r.getD ([], []) ∧ ((reply l).1 ≠ [] →
    ∀ (M : Octets) (rnd : Seed), M.length ≤ 2 ^ 31 → ∃ r' l', Gives O (Fips.sign (reply l).2 M.nat (bytesOf rnd)) r' ∧
      Gives O (run x (.sign quick false) [[], M.nat, (reply l).2, bytesOf rnd]) l' ∧ (reply l').1 = r'.getD [])
attribute [local irreducible] Fips.verify Fips.sign Fips.keyGen MlDsa.hash

theorem wins_le (hv : ∀ pk M σ, NoCoin (Fips.verify pk M σ)) (hn : ∀ O M σ, Gives O (Fips.verify [] M σ) (some false))
    (h : Replies run x quick) (strong : Bool) (A : Adv) (hA : ∀ pk, (A pk).Budget long 0) :
    Textbook.succ strong A ≤ Signer.succ run strong (plays x quick A) := by
  refine lazy_le_of_under Problems.PF.univ_ne _ _ [] ind ind fun O _ => ?_
  rw [game, plays, Prog.via, bind_assoc', step, under_coin, Prog.bind, under_coin]
  refine E_mono _ fun ξ => ?_
  obtain ⟨r, l, a, b, c, d⟩ := h O ξ
  have pos : ∀ T : Orc Bool, 0 ≤ (under O T).E ind := fun T => E_nonneg _ ind_nonneg
  show (under O (Prog.bind _ _)).E _ ≤ _
  rw [under_bind, gives_under a, under_bind, gives_under (b.map _)]
  match r, c with
  | none, _ => exact Rat.le_trans (le_of_eq' (under_ret ..)) (pos _)
  | some (pk, sk), c =>
    rw [c] at d
    dsimp only [Option.getD_some] at c d ⊢
    simp only [Bind.bind, Pure.pure, Prog.map]
    rw [said_see, c]
    have hA := hA pk
    generalize A pk = T at hA
    by_cases e : pk = []
    · subst e
      refine Rat.le_trans ?_ (pos _)
      rw [under_bind]
      refine E_le_const _ Rat.le_refl fun z _ => le_of_eq' ?_
      rw [under_bind, gives_under (hn O _ _), under_ret]; simp
    generalize hw : World.mk _ _ _ _ _ = w
    have k : w.keys[0]? = some (pk, sk) := by rw [← hw]; rfl
    have ex : w.exposed = [] := by rw [← hw]
    have lg : w.log = ([] : List (Bytes × Bytes)).map fun e => (0, false, e) := by rw [← hw]; rfl
    generalize ([] : List (Bytes × Bytes)) = L at lg
    clear hw
    induction T generalizing w L with
    | ret o =>
      obtain ⟨v, g⟩ := (hv pk o.1.nat o.2.nat).gives O
      have p : (w.keys.getD 0 ([], [])).1 = pk := by rw [List.getD_eq_getElem?_getD, k]; rfl
      have z := verdict O strong 0 o.1 o.2 w _ _ v (Lang.hash_gives ..) (Lang.hash_gives ..) (p ▸ g)
      refine Rat.le_trans ?_ (le_of_eq' (gives_under z _).symm)
      rw [Prog.via, Prog.bind, under_bind, gives_under g, under_ret]
      by_cases y : v = some true ∧ ∀ e ∈ L, e.1 = o.1.nat → strong ∧ e.2 ≠ o.2.nat
      · rw [decide_eq_true y, decide_eq_true (.inr ⟨by rw [y.1]; nofun, by rw [ex]; nofun, fun s m => by
          rw [lg] at m
          rcases m with m | m
          · obtain ⟨⟨_, _⟩, i, j⟩ := List.mem_map.1 m; cases j; exact y.2 _ i rfl
          · obtain ⟨_, i, j⟩ := List.mem_map.1 m; cases j⟩)]
      · rw [decide_eq_false y]; exact ind_nonneg _
    | coin D f ih =>
      simp only [Prog.via, Prog.map, Prog.bind, under_coin]
      exact E_mono_supp fun b s => ih b (hA b s) w k ex L lg
    | ask q f ih =>
      have go := fun a => ih a ((hA.2 a).mono (Nat.sub_le ..))
      match q with
      | .inl p => 
        simp only [Prog.via, Prog.map, Prog.bind, answer, step, under_ask]
        exact go _ w k ex L lg
      | .inr (M, rnd) =>
        have hM : M.length ≤ 2 ^ 31 := byContradiction fun n => by have := hA.1; rw [long, Sum.elim_inr, if_neg n] at this; omega
        obtain ⟨r', l', a', b', c'⟩ := d e M rnd hM
        have s := (commands O (run x) w).2.2.1 0 quick false M rnd pk sk l' k e b'
        simp only [Prog.via, Prog.map, Prog.bind, answer, bind_assoc']
        rw [under_bind, gives_under a', under_bind O (step ..), gives_under s]
        have := go (.inr (r'.getD [])) ⟨w.seeds, w.keys, (0, false, M.nat, (reply l').1) :: w.log, w.exposed, w.fault || decide (.fault ∈ l')⟩ k ex
          ((M.nat, r'.getD []) :: L) (by rw [lg, c']; rfl)
        simp only [said_see, c'] at this ⊢
        exact this

theorem plays_budget (c : Cmd × X → Nat) (c' : XQ ⊕ Octets × Seed → Nat) (A : Adv) (n : Nat) (hA : ∀ pk, (A pk).Budget c' n)
    (h1 : ∀ p, c (.xof p, x) ≤ c' (.inl p)) (h2 : ∀ M r, c (.sign 0 quick false M r, x) ≤ c' (.inr (M, r))) :
    (plays x quick A).Budget c (c (.make, x) + n) := by
  refine ⟨Nat.le_add_right .., fun a => ?_⟩
  rw [Nat.add_sub_cancel_left]
  dsimp only
  replace hA := hA (said a)
  generalize A (said a) = T at hA
  induction T generalizing n with
  | ret => trivial
  | coin D f ih => exact fun b s => ih b n (hA b s)
  | ask q f ih =>
    match q with
    | .inl p =>
      refine ⟨Nat.le_trans (h1 p) hA.1, fun a => ?_⟩
      cases a with
      | y y => exact (ih _ _ (hA.2 _)).mono (by have := h1 p; omega)
      | seen => exact nofun
    | .inr (M, r) => exact ⟨Nat.le_trans (h2 M r) hA.1, fun a => (ih _ _ (hA.2 _)).mono (by have := h2 M r; omega)⟩
end MlDsa.Pins
