import Rime.Mldsa87.Proof.BoxJoinMix
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {α β : Type} (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
def coinCell (c : At W) : Sp W := .inr (.coins (none, c))
def cellGet (c : At W) : SP W Cn (Coins ρ) := inner (.coins (none, c))
def Own (z : Sp W) : Prop := ∃ c, z = coinCell c
def free (s : Front ρ W (Wait ρ W)) : Set (Sp W) := {z | ∃ c, z = coinCell c ∧ s.x.plan c = none}
variable {own : Sp W → Prop} {P : α → Set (Sp W) → Prop} {S : Set (Sp W)}
theorem Clear.turns_of {p : SP W Cn α} (c : Clear own p) (l : Leaves (fun a => P a S) p) :
    Kit.Turns (spLaw W Cn) own P S p p := by
  induction p with
  | ret a => exact .ret l
  | draw q k ih => exact .draw fun b => ih b (c b) (l b)
  | ask z k ih => exact .ask c.1 fun v => ih v (c.2 v) (l v)
theorem leaves_via {Z' : Type} {V' : Z' → Type} {Q : α → Prop} {r : (z : Z') → SP W Cn (V' z)} {p : Prog Z' V' α}
    (l : Leaves Q p) : Leaves Q (p.via r) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask z k ih => exact leaves_bind (leaves_true _) fun v _ => ih v (l v)
theorem route_clear (z : Deep ρ W) : Clear (Own (W := W)) (route (Cn := Cn) z) := by
  cases z with
  | f y => exact ⟨(fun ⟨c, e⟩ => by cases e), fun _ => trivial⟩
  | gm h => exact ⟨(fun ⟨c, e⟩ => by cases e), fun _ => trivial⟩
  | entry tk mu => exact ⟨(fun ⟨c, e⟩ => by cases e), fun _ => ⟨(fun ⟨c, e⟩ => by cases e), fun _ => trivial⟩⟩
  | offsets tk mu => exact ⟨(fun ⟨c, e⟩ => by cases e), fun _ => trivial⟩
theorem leaves_mono {Q Q' : α → Prop} (h : ∀ a, Q a → Q' a) {p : SP W Cn α} (l : Leaves Q p) : Leaves Q' p := by
  induction p with
  | ret a => exact h a l
  | draw q k ih => exact fun b => ih b (l b)
  | ask z k ih => exact fun v => ih v (l v)
theorem clear_route (p : D ρ W α) : Clear (Own (W := W)) (p.via (route (Cn := Cn))) := clear_via route_clear p
theorem clear_sample (q : PMF β) {k : β → SP W Cn α} (h : ∀ b, Clear own (k b)) : Clear own (sample q >>= k) := h
theorem leaves_waiting (x : Call ρ W) (s : Front ρ W (Wait ρ W)) (hx : ∀ n tk mu, x ≠ .ask n tk mu) (get : At W → SP W Cn (Coins ρ)) :
    Clear (Own (W := W)) (waiting C' O get x s) ∧ Leaves (fun r => free r.2 ⊆ free s) (waiting C' O get x s) := by
  cases x with
  | commit i S =>
    simp only [waiting]; split
    · refine ⟨clear_sample _ fun b => ?_, fun b => ?_⟩ <;> cases b
      exacts [fun _ => trivial, trivial, leaves_map _ fun _ => subset_rfl, subset_rfl]
    · exact ⟨trivial, subset_rfl⟩
  | askOff n ct c =>
    simp only [waiting]; split
    · refine ⟨clear_sample _ fun b => ?_, fun b => ?_⟩ <;> cases b
      exacts [fun _ => trivial, trivial, leaves_map _ fun _ => subset_rfl, subset_rfl]
    · exact ⟨trivial, subset_rfl⟩
  | ask n tk mu => exact (hx n tk mu rfl).elim
  | _ =>
    refine ⟨clear_route _, ?_⟩
    rw [show waiting C' O get _ s = (common C' _ s).via route from rfl, show common C' _ s = _ from common_put C' _ (put s ()) s.x,
      Common.via_map]
    exact leaves_map _ fun _ => subset_rfl
theorem coinCell_inj : Injective (coinCell (W := W)) := fun c c' e => by
  simp only [coinCell, Sum.inr.injEq, Ideal.Cell.coins.injEq, Prod.mk.injEq, true_and] at e; exact e
theorem free_new (s : Front ρ W (Wait ρ W)) (c : At W) (q : Open ρ) (b : Book ρ W) :
    free { s with book := b, x := { s.x with plan := update s.x.plan c (some q) } } ⊆ free s \ {coinCell c} := by
  rintro z ⟨c', rfl, e⟩
  have ne : c' ≠ c := fun h => by subst h; simp at e
  exact ⟨⟨c', rfl, by simpa [update_of_ne ne] using e⟩, fun h => ne (coinCell_inj h)⟩
theorem free_keep (s : Front ρ W (Wait ρ W)) (c : At W) (q q₀ : Open ρ) (h : s.x.plan c = some q₀) (b : Book ρ W) :
    free { s with book := b, x := { s.x with plan := update s.x.plan c (some q) } } ⊆ free s := by
  rintro z ⟨c', rfl, e⟩
  have ne : c' ≠ c := fun h' => by subst h'; simp at e
  exact ⟨c', rfl, by simpa [update_of_ne ne] using e⟩
theorem late_turns (s : Front ρ W (Wait ρ W)) (n tk : Fin W.qC) (mu : Dig) (i : Fin ρ.n) (a : Slot ρ W) (u : Mixes ρ)
    (x : Fin ρ.K → Bytes) (p : Fin ρ.K → Option Pick) :
    Kit.Turns (spLaw W Cn) Own (fun r S => True ∧ free r.2 ⊆ S) (free s) (late O (fun _ => sample (unif _)) s n tk mu i a u x p)
      (late O cellGet s n tk mu i a u x p) := by
  unfold late
  split_ifs with full
  · rcases e : s.x.plan (tk, mu) with _ | q
    · simp only [Option.elim]
      exact Kit.Turns.cell (z := coinCell (tk, mu)) ⟨(tk, mu), rfl⟩ ⟨(tk, mu), rfl, e⟩ fun b => .draw fun z => .ret ⟨trivial, free_new ..⟩
    · simp only [Option.elim]
      exact .draw fun z => .ret ⟨trivial, free_keep s _ _ q e _⟩
  · exact .draw fun f => .ret ⟨trivial, subset_rfl⟩
theorem draws_waits (G : Given) (B : Caller ρ W) :
    (waits C' O fun _ => sample (unif _)).chance B = (waits C' O (cellGet (Cn := Cn))).chance B := by
  refine G.kit.draws _ _ _ _ _ _ _ (spLaw W Cn) _ _ _ _ _ _ Own free (fun _ => True) B
    ⟨_, fun _ => rfl, Clear.turns_of (clear_route _) (leaves_via ?_)⟩ (fun x s _ => ⟨_, fun _ => rfl, ?_⟩)
    fun a s _ => ⟨_, fun _ => rfl, Clear.turns_of (clear_route _) (leaves_true _)⟩
  · exact fun _ _ _ => ⟨trivial, Set.subset_univ _⟩
  by_cases hx : ∃ n tk mu, x = .ask n tk mu
  · obtain ⟨n, tk, mu, rfl⟩ := hx
    dsimp only [waiting]
    split
    · refine (clear_route _).step fun r => ?_
      rcases r with _ | u
      · exact .ret ⟨trivial, subset_rfl⟩
      refine .draw fun b => ?_
      cases b
      · exact (clear_route _).step fun p => late_turns O s n tk mu _ _ u p.1 p.2
      · exact .ret ⟨trivial, subset_rfl⟩
    · exact .ret ⟨trivial, subset_rfl⟩
  · push_neg at hx
    have := leaves_waiting C' O x s hx (fun _ => sample (unif _))
    have e : waiting C' O (fun _ => sample (unif _)) x s = waiting C' O cellGet x s := by
      cases x <;> first | rfl | exact (hx _ _ _ rfl).elim
    rw [← e]
    exact this.1.turns_of (leaves_mono (fun r h => ⟨trivial, h⟩) this.2)
end Rime.Mldsa87.Box.Join
