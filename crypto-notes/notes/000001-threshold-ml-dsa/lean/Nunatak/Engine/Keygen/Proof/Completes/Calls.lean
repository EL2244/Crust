import Nunatak.Engine.Keygen.Proof.Completes.Run
/-! # What an honest party computes

A party that holds the name of the run, its two pair keys and the bodies of the rounds so far computes the values of the
honest run in each of its subroutines. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Honest
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type}

/-- The body of round `r` from role `a` has been taken: all bodies of the rounds before `n`, and those of round `n` from the
roles in `J`. -/
def Upto (n : ℕ) (J : List Role) (r : ℕ) (a : Role) : Prop := r < n ∨ (r = n ∧ a ∈ J)

/-- The state of the party in role `b` holds the name of the run, the party's two pair keys, and the bodies that it has
taken. -/
structure Knows (w : Setup G κ Yb) (st : PState G κ) (b : Role) (n : ℕ) (J : List Role) : Prop where
  me : st.me = w.roles b
  roles : st.roles = w.roles
  sid : st.sid = w.sid
  keys : ∀ p, p ≠ w.roles b → st.keys p = w.key p
  got : ∀ r a x, Upto n J r a → w.body r a b = some x → st.got r (w.roles a) = some x

theorem three_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
theorem not_zero {a : Fin 3} (h : a ≠ 0) : a = 1 ∨ a = 2 := by revert a; decide
theorem not_one {a : Fin 3} (h : a ≠ 1) : a = 0 ∨ a = 2 := by revert a; decide
theorem not_two {a : Fin 3} (h : a ≠ 2) : a = 0 ∨ a = 1 := by revert a; decide

namespace Setup
variable (w : Setup G κ Yb)
theorem body201 : w.body 2 0 1 = some (.digests (w.pf 0).2) := by simp [body]
theorem body202 : w.body 2 0 2 = some (.dealt w.o₂ (w.pf 0).1) := by simp [body]
theorem body210 : w.body 2 1 0 = some (.digests (w.pf 1).2) := by simp [body]
theorem body212 : w.body 2 1 2 = some (.signer (w.δ 1) w.d₁ (w.pf 1).1) := by simp [body]
theorem body302 : w.body 3 0 2 = some (.final (w.fin₁ 1)) := by simp [body]
theorem body312 : w.body 3 1 2 = some (.final (w.fin₁ 0)) := by simp [body]
theorem body320 : w.body 3 2 0 = some (.digestsFinal (w.pf 2).2 (w.fin₂ 1)) := by simp [body]
theorem body321 : w.body 3 2 1 = some (.signerFinal (w.δ 2) w.d₂ (w.pf 2).1 (w.fin₂ 0)) := by simp [body]
theorem body401 : w.body 4 0 1 = some (.final (w.fin₁ 2)) := by simp [body]
theorem body410 : w.body 4 1 0 = some (.final (w.fin₂ 2)) := by simp [body]
end Setup

namespace Knows
variable {w : Setup G κ Yb} {st : PState G κ} {a b : Role} {n r : ℕ} {J : List Role} {i : Party} {x : Body G}

theorem keep (k : Knows w st b n J) (hx : w.body n a b = some x) : Knows w (st.keep n (w.roles a) x) b n (a :: J) := by
  refine ⟨k.me, k.roles, k.sid, k.keys, fun r a' y hu hy => ?_⟩
  by_cases e : r = n ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := e
    simp only [PState.keep, update_self]; rw [← hx, hy]
  · have hu' : Upto n J r a' := by
      rcases hu with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, by simpa [show a' ≠ a from fun e' => e ⟨h, e'⟩] using h'⟩
    rw [← k.got r a' y hu' hy]
    simp only [PState.keep]
    by_cases hr : r = n
    · subst hr
      rw [update_self, update_of_ne (w.roles.injective.ne fun e' => e ⟨rfl, e'⟩)]
    · rw [update_of_ne hr]

theorem next (k : Knows w st b n J) (h : ∀ a, (w.body n a b).isSome → a ∈ J) : Knows w st b (n + 1) [] := by
  refine ⟨k.me, k.roles, k.sid, k.keys, fun r a y hu hy => k.got r a y ?_ hy⟩
  rcases hu with hu | ⟨-, hu⟩
  · by_cases e : r = n
    · subst e; exact .inr ⟨rfl, h a (by simp [hy])⟩
    · exact .inl (by omega)
  · simp at hu

theorem staged (k : Knows w st b n J) (s : ℕ) : Knows w { st with stage := s } b n J :=
  ⟨k.me, k.roles, k.sid, k.keys, k.got⟩

theorem role (k : Knows w st b n J) : st.role = b := by simp [PState.role, k.me, k.roles]

/-! ## Records and bodies -/

theorem valuesAt (k : Knows w st b n J) {p : Party} (hp : p ≠ w.roles b) :
    ev (w.ans i) (st.valuesAt p) = some (w.recAt p) := by
  rw [PState.valuesAt, k.keys p hp, k.sid]; rfl

theorem values (k : Knows w st b n J) {K : Piece} (hK : K.rev ≠ b) : ev (w.ans i) (st.values K) = some (w.vals K) := by
  rw [PState.values, PState.lacker, k.roles]; exact k.valuesAt (w.roles.injective.ne hK)

theorem body (k : Knows w st b n J) (hu : Upto n J r a) (hx : w.body r a b = some x) :
    ev (w.ans i) (st.body r (w.roles a)) = some x := by
  rw [PState.body, k.got r a x hu hx]; rfl

theorem digits (k : Knows w st b n J) {K : Piece} (hK : K.rev ≠ b) :
    ev (w.ans i) (st.digits K) = some (w.vals K).digit := by
  rw [PState.digits, ev_bind, k.values hK]; rfl

theorem dealtOne (k : Knows w st b n J) (hb : 2 ≠ b) : ev (w.ans i) st.dealtOne = some (w.vals 0).dealt := by
  rw [PState.dealtOne, ev_bind, k.values (K := 0) hb]; rfl

theorem seedPiece (k : Knows w st b n J) {K : Piece} (hK : K.rev ≠ b) :
    ev (w.ans i) (st.seedPiece K) = some (w.vals K).piece := by
  rw [PState.seedPiece, ev_bind, k.values hK]; rfl

theorem held (k : Knows w st b n J) {K : Piece} (hK : K.rev ≠ b) (o : Dealt) :
    ev (w.ans i) (st.held K o) = some (w.g (.digest (w.vals K).held (.held o))) := by
  rw [PState.held, ev_bind, k.values hK]; rfl

theorem dealtTwoAtD (k : Knows w st 0 n J) : ev (w.ans i) st.dealtTwoAtD = some w.o₂ := by
  simp only [PState.dealtTwoAtD, ev_bind, k.digits (K := 0) (by decide), k.digits (K := 1) (by decide),
    k.dealtOne (by decide), Option.bind_some, ev_pure, Setup.o₂]

theorem dealtTwoAtE₂ (k : Knows w st 2 n J) (hu : Upto n J 2 0) : ev (w.ans i) st.dealtTwoAtE₂ = some w.o₂ := by
  rw [PState.dealtTwoAtE₂, k.roles, ev_bind, k.body hu w.body202]; rfl

theorem dOneAtE₂ (k : Knows w st 2 n J) (hu : Upto n J 2 1) : ev (w.ans i) st.dOneAtE₂ = some w.d₁ := by
  rw [PState.dOneAtE₂, k.roles, ev_bind, k.body hu w.body212]; rfl

theorem dTwoAtE₁ (k : Knows w st 1 n J) (hu : Upto n J 3 2) : ev (w.ans i) st.dTwoAtE₁ = some w.d₂ := by
  rw [PState.dTwoAtE₁, k.roles, ev_bind,
    k.body hu w.body321]; rfl

theorem dOneAtE₁ (k : Knows w st 1 n J) : ev (w.ans i) st.dOneAtE₁ = some w.d₁ := by
  simp only [PState.dOneAtE₁, ev_bind, k.digits (K := 2) (by decide), k.seedPiece (K := 0) (by decide),
    k.dealtOne (by decide), Option.bind_some, ev_pure, Setup.d₁]

theorem dTwoAtE₂ (k : Knows w st 2 n J) (hu : Upto n J 2 0) : ev (w.ans i) st.dTwoAtE₂ = some w.d₂ := by
  simp only [PState.dTwoAtE₂, ev_bind, k.digits (K := 2) (by decide), k.seedPiece (K := 1) (by decide),
    k.dealtTwoAtE₂ hu, Option.bind_some, ev_pure, Setup.d₂]

theorem pieceCAt (k : Knows w st b n J) (hb : b ≠ 0) (hn : 4 ≤ n) : ev (w.ans i) st.pieceCAt = some w.sC := by
  obtain rfl | rfl := not_zero hb
  · simp only [PState.pieceCAt, k.role, if_true, ev_bind, k.digits (K := 2) (by decide), k.dOneAtE₁,
      k.dTwoAtE₁ (.inl (by omega)), Option.bind_some, ev_pure, Setup.sC]
  · rw [PState.pieceCAt, k.role, if_neg (by decide)]
    simp only [ev_bind, k.digits (K := 2) (by decide), k.dOneAtE₂ (.inl (by omega)),
      k.dTwoAtE₂ (.inl (by omega)), Option.bind_some, ev_pure, Setup.sC]

theorem piece (k : Knows w st b n J) (hn : 4 ≤ n) {p : Party} (hp : p ≠ w.roles b) :
    ev (w.ans i) (st.piece p) = some (w.pieceAt p) := by
  have hp' : w.roles.symm p ≠ b := fun e => hp (by rw [← e, Equiv.apply_symm_apply])
  rw [PState.piece, PState.letter, k.roles, Setup.pieceAt]
  split_ifs with h
  · refine k.pieceCAt ?_ hn
    rintro rfl
    exact hp' (Fin.rev_injective h)
  · exact k.seedPiece (by rwa [Fin.rev_rev])

/-! ## The proofs -/

theorem saltOf (k : Knows w st b n J) {p : Fin 3} (hp : (PState.secondPair p).rev ≠ b) :
    ev (w.ans i) (st.saltOf p (w.δ p)) = some (w.salt p) := by
  rw [PState.saltOf, ev_bind, k.values hp, Option.bind_some, Setup.salt]
  split_ifs <;> rfl

theorem streamOf (k : Knows w st b n J) {p : Fin 3} (hp : (PState.firstPair p).rev ≠ b) :
    ev (w.ans i) (st.streamOf p) = some (w.stream p) := by
  rw [PState.streamOf, ev_bind, k.values hp]; rfl

theorem pvOf (k : Knows w st b n J) {p : Fin 3} (hp : (PState.secondPair p).rev ≠ b) :
    ev (w.ans i) (st.pvOf p) = some (w.pv p) := by
  rw [PState.pvOf, ev_bind, k.values hp]; rfl

theorem prove (k : Knows w st b n J) :
    ev (w.ans i) (st.prove b (w.tabU b) (w.tabL₁ b) (w.tabV b) (w.tabL₂ b) (w.δ b) (w.stmt b)) = some (w.pf b) := by
  have h : ∀ p : Fin 3, (PState.firstPair p).rev ≠ p ∧ (PState.secondPair p).rev ≠ p := by decide
  rw [ev_prove (k.saltOf (h b).2) (k.streamOf (h b).1) (k.pvOf (h b).2), k.sid]
  rfl

theorem final₁ (k : Knows w st b n J) {p : Fin 3} (hp : (PState.firstPair p).rev ≠ b) :
    ev (w.ans i) (st.final₁ p (w.tabU p) (w.tabL₁ p) (w.pf p).2) = some (w.fin₁ p) := by
  rw [ev_final₁ _ (k.streamOf hp), k.sid]; rfl

theorem digestsOf (k : Knows w st b n J) {p : Fin 3} (hp : (PState.secondPair p).rev ≠ b) :
    ev (w.ans i) (st.digestsOf p (w.δ p) (w.stmt p) (w.pf p).1) = some (w.pf p).2 := by
  rw [ev_digestsOf _ (k.saltOf hp), k.sid, ← w.digests_pf]; rfl

theorem final₂ (k : Knows w st b n J) {p : Fin 3} (hp : (PState.secondPair p).rev ≠ b) :
    ev (w.ans i) (st.final₂ p (w.tabV p) (w.tabL₂ p) (w.δ p) (w.stmt p) (w.pf p).1) = some (w.fin₂ p) := by
  rw [ev_final₂ _ (k.saltOf hp) (k.pvOf hp), k.sid, Setup.fin₂, ← w.digests_pf]; rfl

theorem delta (k : Knows w st b n J) (ha : a ≠ 0) (h₂ : b = 2 → a = 2 → Upto n J 2 0)
    (h : b ≠ 0 → b ≠ a → Upto n J (if a = 1 then 2 else 3) a) : ev (w.ans i) (st.delta a) = some (w.δ a) := by
  rw [PState.delta, k.role, k.roles]
  obtain rfl | rfl := not_zero ha
  · obtain rfl | rfl | rfl := three_cases b
    · rw [if_pos (by decide), if_pos rfl, ev_bind, k.dealtOne (by decide)]; exact k.held (by decide) _
    · rw [if_pos (by decide), if_pos rfl, ev_bind, k.dealtOne (by decide)]; exact k.held (by decide) _
    · rw [if_neg (by decide), ev_bind,
        k.body (h (by decide) (by decide)) w.body212]; rfl
  · obtain rfl | rfl | rfl := three_cases b
    · rw [if_pos (by decide), if_neg (by decide)]
      simp only [if_true, ev_bind, k.dealtTwoAtD, Option.bind_some]; exact k.held (by decide) _
    · rw [if_neg (by decide), ev_bind, k.body (h (by decide) (by decide))
        w.body321]; rfl
    · rw [if_pos (by decide), if_neg (by decide)]
      simp only [show (2 : Role) ≠ 0 by decide, if_false, ev_bind, k.dealtTwoAtE₂ (h₂ rfl rfl), Option.bind_some]
      exact k.held (by decide) _

theorem dealerFinal₁ (k : Knows w st 0 n J) (hn : 3 ≤ n) : ev (w.ans i) st.dealerFinal₁ = some (w.fin₁ 1) := by
  rw [PState.dealerFinal₁, k.roles, ev_bind, k.body (.inl (by omega)) w.body210]
  simp only [Option.bind_some, ev_bind, k.dealtOne (by decide), k.seedPiece (K := 0) (by decide)]
  exact k.final₁ (p := 1) (by decide)

theorem dealerFinal₂ (k : Knows w st 0 n J) (hn : 4 ≤ n) : ev (w.ans i) st.dealerFinal₂ = some (w.fin₁ 2) := by
  rw [PState.dealerFinal₂, k.roles, ev_bind,
    k.body (.inl (by omega)) w.body320]
  simp only [Option.bind_some, ev_bind, k.dealtTwoAtD, k.seedPiece (K := 1) (by decide)]
  exact k.final₁ (p := 2) (by decide)

theorem firstFinal₀ (k : Knows w st 1 n J) (hn : 3 ≤ n) : ev (w.ans i) st.firstFinal₀ = some (w.fin₁ 0) := by
  rw [PState.firstFinal₀, k.roles, ev_bind, k.body (.inl (by omega)) w.body201]
  simp only [Option.bind_some, ev_bind, k.dealtOne (by decide), k.digits (K := 0) (by decide)]
  exact k.final₁ (p := 0) (by decide)

theorem firstFinal₂ (k : Knows w st 1 n J) (hn : 4 ≤ n) : ev (w.ans i) st.firstFinal₂ = some (w.fin₂ 2) := by
  rw [PState.firstFinal₂, k.roles, ev_bind,
    k.body (.inl (by omega)) w.body321]
  simp only [Option.bind_some, ev_bind, k.digits (K := 2) (by decide)]
  exact k.final₂ (p := 2) (by decide)

theorem secondFinal₀ (k : Knows w st 2 n J) (hn : 3 ≤ n) : ev (w.ans i) st.secondFinal₀ = some (w.fin₂ 0) := by
  rw [PState.secondFinal₀, k.roles, ev_bind,
    k.body (.inl (by omega)) w.body202]
  simp only [Option.bind_some, ev_bind, k.digits (K := 1) (by decide)]
  exact k.final₂ (p := 0) (by decide)

theorem secondFinal₁ (k : Knows w st 2 n J) (hn : 3 ≤ n) : ev (w.ans i) st.secondFinal₁ = some (w.fin₂ 1) := by
  rw [PState.secondFinal₁, k.roles, ev_bind,
    k.body (.inl (by omega)) w.body212]
  simp only [Option.bind_some, ev_bind, k.digits (K := 2) (by decide)]
  exact k.final₂ (p := 1) (by decide)

theorem myDigests (k : Knows w st b n J) {p : Fin 3} (hp : p ≠ b) (hn : (if p = 2 then 3 else 2) < n) :
    ev (w.ans i) (st.myDigests p) = some (w.pf p).2 := by
  obtain rfl | rfl | rfl := three_cases p
  · obtain rfl | rfl := not_zero hp.symm
    · simp only [PState.myDigests, k.role, k.roles, if_true, ev_bind]
      rw [k.body (r := 2) (.inl hn) w.body201]; rfl
    · simp only [PState.myDigests, k.role, k.roles, show (2 : Role) ≠ 1 by decide, if_false, ev_bind]
      rw [k.body (r := 2) (.inl hn) w.body202]
      exact k.digestsOf (p := 0) (by decide)
  · obtain rfl | rfl := not_one hp.symm
    · simp only [PState.myDigests, k.role, k.roles, if_true, ev_bind]
      rw [k.body (r := 2) (.inl hn) w.body210]; rfl
    · simp only [PState.myDigests, k.role, k.roles, show (2 : Role) ≠ 0 by decide, if_false, ev_bind]
      rw [k.body (r := 2) (.inl hn) w.body212]
      exact k.digestsOf (p := 1) (by decide)
  · obtain rfl | rfl := not_two hp.symm
    · simp only [PState.myDigests, k.role, k.roles, if_true, ev_bind]
      rw [k.body (r := 3) (.inl hn) w.body320]; rfl
    · simp only [PState.myDigests, k.role, k.roles, show (1 : Role) ≠ 0 by decide, if_false, ev_bind]
      rw [k.body (r := 3) (.inl hn) w.body321]
      exact k.digestsOf (p := 2) (by decide)

end Knows
end Nunatak.Engine.Keygen.Honest
