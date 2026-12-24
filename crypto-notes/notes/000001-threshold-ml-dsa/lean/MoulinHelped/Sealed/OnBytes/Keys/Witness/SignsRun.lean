import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsLap
import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresRun
/-! # The network makes the machines sign -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel Before request)
variable {S : Plot} {U : Sequel}

/-- The share of each party. -/
abbrev Plot.v (S : Plot) (j : Sit) : Vals := curve 1 S.c (Tri.point j)
theorem told_bids (o) (l : List (Sit × Bid)) (c : Board) : told o (l.map fun x => (x.1, .inr x.2)) c = after o l c := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, told_cons, ih, after_cons]
/-- The moves of both runs, at each of some tables. -/
theorem runs_len (ok : S.Ok) (ok' : U.Ok S.key S.v) {ι : Type} {o : ι → (z : Octet Tri) → Octet.Ans Tri z}
    (tb : ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ S.g S.T U.T ∧ (∀ i, Calm γ S.T i (a i)) ∧
      ∀ (c : Board) i x, Clear c → May S.key c i x → let y := eval (a i) ((c.state i).1.2.step i W (orderBy S.key x))
        ∃ u, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i (((0, 0), y.2), u), c.shared⟩
          eval (o m) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c') :
    ∃ l : List (Sit × (Command (types Tri Unit) ⊕ Bid)), l.length ≤ 96 + 3 * 25 + #(∅ : Finset Sit) ∧ (∀ x ∈ l, (∃ n < 32, x.2 = .inr (bid S n x.1)) ∨ ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧ ∀ m, Runs S.key S.v U 25 ∅ (told (o m) l start) := by
  obtain ⟨l₀, n₀, s₀, h₀⟩ := stands_len ok tb 32 le_rfl
  have lv (j) : lvl 32 ∅ j = 32 := lvl_out (notMem_empty j)
  refine all_rounds (N := 25) (P := fun n D => ∃ l : List (Sit × (Command (types Tri Unit) ⊕ Bid)), l.length ≤ 96 + 3 * n + #D ∧ (∀ x ∈ l, (∃ n < 32, x.2 = .inr (bid S n x.1)) ∨ ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧ ∀ m, Runs S.key S.v U n D (told (o m) l start))
    (fun n hn D j hj ⟨l, ln, s, h⟩ => ⟨l ++ [(j, moveAt S.key U n j)], (by rw [List.length_append, List.length_singleton, card_insert_of_notMem hj]; omega), fun x u => (List.mem_append.1 u).elim (s x) fun u => .inr ⟨n, hn, by rw [List.mem_singleton.1 u]⟩, fun m => ?_⟩)
    (fun n _ ⟨l, ln, s, h⟩ => ⟨l, (by have c : #(univ : Finset Sit) = 3 := (by decide); rw [c] at ln; rw [card_empty]; omega), s, fun m => (h m).next⟩) ⟨l₀.map fun x => (x.1, .inr x.2), (by rw [List.length_map]; rw [card_empty] at n₀ ⊢; omega), fun x u => ?_, fun m => ?_⟩ 25 le_rfl
  · obtain ⟨γ, a, V, q, st⟩ := tb m
    have h := h m
    rw [told_snoc]
    generalize told (o m) l start = c at h ⊢
    obtain ⟨u, e, cl⟩ := st c j (moveAt S.key U n j) h.clear (h.may hj)
    have dk := h.desk j; rw [lvl_out hj] at dk
    obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := moves ok' ok.home (ok.table ▸ V) (q j) hn dk
    dsimp only
    rw [e]
    exact h.step hj cl d₁ d₂ d₃ d₄ d₅
  · obtain ⟨y, w, rfl⟩ := List.mem_map.1 u
    obtain ⟨n, a, b⟩ := s₀ y w
    exact .inl ⟨n, a, congrArg Sum.inr b⟩
  · rw [told_bids]
    have h := h₀ m
    refine runs_start h.clear (fun j => ?_) h.marks (fun j => (h.line j).1) (h.stored ⟨s0, lv _⟩)
    obtain ⟨a, -, b, -, c⟩ := h.desk j
    rw [lv] at c
    exact ⟨a, b, (if_neg (by omega)).mp c⟩
theorem runs_at (ok : S.Ok) (ok' : U.Ok S.key S.v) {ι : Type} {o : ι → (z : Octet Tri) → Octet.Ans Tri z}
    (tb : ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ S.g S.T U.T ∧ (∀ i, Calm γ S.T i (a i)) ∧
      ∀ (c : Board) i x, Clear c → May S.key c i x → let y := eval (a i) ((c.state i).1.2.step i W (orderBy S.key x))
        ∃ u, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i (((0, 0), y.2), u), c.shared⟩
          eval (o m) (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c') :
    ∃ l, (∀ x ∈ l, (∃ n < 32, x.2 = .inr (bid S n x.1)) ∨ ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧ ∀ m, Runs S.key S.v U 25 ∅ (told (o m) l start) :=
  let ⟨l, _, a, b⟩ := runs_len ok ok' tb; ⟨l, a, b⟩
theorem signs : Signs := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T U.T S.key
  obtain ⟨l, ln, -, h⟩ := runs_len ok ok' (o := tableAt S.g f e) fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩
  refine ⟨Tri, site, kem, S.g, f, e, l, S.key, [], one, Run.Later.signature S.key, trio_ok, kem_sized, MoulinHelped.ByteMove.Wit.plain_fail, trio_on0, rfl, rfl, tri_fits, ln, fun m => ?_⟩
  obtain ⟨_, a, -, -, mem, -⟩ := tb m
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := (h m).ends ok' ok.home
  refine ⟨_, mem _, e₁, e₂, e₃, e₄, e₅, ok.table ▸ e₇, ok.table ▸ Run.Later.valid S.key [], [0], ?_⟩
  show fixed _ (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
  rw [Hop.via_bind, Hop.fixed_bind, Common.via_via, fixed_through _ S.g _ fun _ => rfl]
  have valid : fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Ora.a S.key.rho))) [0] (Run.Later.signature S.key)) = .pure True := ok.table ▸ Run.Later.valid S.key [0]
  erw [valid]
  rw [PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨trivial, e₃, e₆, e₁, e₂⟩)
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
