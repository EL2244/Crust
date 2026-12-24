import Refine.Nunatak.Proof.Keygen.HonestProof
/-! # The values of an honest run, and what a party computes of them -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine

section
variable {H : Hashes} {own : Bytes}
@[simp] theorem run_digest (k x) : run H own (α := Str64) (ask (.digest k x)) = some (oracle H (.digest k x)) := rfl
@[simp] theorem run_macRho (k x) : run H own (α := Rho) (ask (.macRho k x)) = some (oracle H (.macRho k x)) := rfl
@[simp] theorem run_macT (k x) : run H own (α := Str32) (ask (.macT k x)) = some (oracle H (.macT k x)) := rfl
end
/-- The roles, the name and the pair keys of a run. -/
structure Session where (ρ : Roles) (sid : Str64) (key : Party → Str32)
namespace Session
variable (H : Hashes) (W : Session)
def recAt (p : Party) : KRec field := record H (W.key p) W.sid
def R (K : Piece) : KRec field := W.recAt H (W.ρ (lacking K))
def o₂ : Dealt := dealtTwo (W.R H 0).digit (W.R H 1).digit (W.R H 0).dealt
def d₁ : ModPair := dOf (W.R H 0).dealt (W.R H 2).digit (W.R H 0).piece
def d₂ : ModPair := dOf (W.o₂ H) (W.R H 2).digit (W.R H 1).piece
def δ (a : Role) : Str64 := if a = 1 then oracle H (.digest (W.R H 0).held (.held (W.R H 0).dealt))
  else oracle H (.digest (W.R H 1).held (.held (W.o₂ H)))
def u : Fin 3 → ℕ → Fq := ![u₀ (W.R H 0).digit, uOf (W.R H 0).dealt, uOf (W.o₂ H)]
def l₁ : Fin 3 → ℕ → Fq := ![negDealt (W.R H 0).dealt, negPiece (W.R H 0).piece, negPiece (W.R H 1).piece]
def v : Fin 3 → ℕ → Fq := ![v₀ (W.R H 1).digit, vOf (W.R H 2).digit, vOf (W.R H 2).digit]
def l₂ : Fin 3 → ℕ → Fq := ![negDealt (W.o₂ H), negPiece (W.d₁ H), negPiece (W.d₂ H)]
def stmt : Fin 3 → Dealt ⊕ ModPair := ![.inl (W.o₂ H), .inr (W.d₁ H), .inr (W.d₂ H)]
def δp : Fin 3 → Str64 := ![0, W.δ H 1, W.δ H 2]
def salt (p : Fin 3) : Str32 := saltAt H ((W.R H (PState.secondPair p)).salt p) p (W.δp H p)
def tape (p : Fin 3) : Tape field := (W.R H (PState.firstPair p)).proof p
def pv (p : Fin 3) : field.E := (W.R H (PState.secondPair p)).proof p 0
def lv (p : Fin 3) : Levels field :=
  proved H (W.salt H p) (W.tape H p) (W.pv H p) W.sid p (W.u H p) (W.l₁ H p) (W.v H p) (W.l₂ H p) (W.stmt H p)
def g (p : Fin 3) : Fin 6 → Str64 := digestsAt H (W.salt H p) W.sid p (W.stmt H p) (W.lv H p)
def f₁ (p : Fin 3) : Final field := let c := coinsAt H W.sid (W.g H p)
  (Check.pair₁ field.φ field.nodes (shape p) (W.u H p) (W.l₁ H p) c.1 (seq (W.tape H p)) c.2, c.2 4)
def f₂ (p : Fin 3) : Final field := let c := coinsAt H W.sid (W.g H p)
  (Check.pair₂ field.φ field.nodes (shape p) (W.v H p) (W.l₂ H p) c.1 (fun i => seq (W.lv H p i)) (W.pv H p) c.2, c.2 4)
theorem passes (p : Fin 3) : Passes (W.f₁ H p) (W.f₂ H p) := by
  refine proved_pass H _ _ _ _ p _ _ _ _ _ ?_
  fin_cases p
  exacts [holds_dealer _ _ _, holds_signer (by decide) _ _ _, holds_signer (by decide) _ _ _]
theorem fit (p : Fin 3) : LevelsFit p (W.lv H p) := proved_fit H _ _ _ _ p _ _ _ _ _
def pieceAt : Role → ModPair := ![pieceC (W.d₁ H) (W.d₂ H) (W.R H 2).digit, (W.R H 1).piece, (W.R H 0).piece]
def piece (p : Party) : ModPair := W.pieceAt H (W.ρ.symm p)
def rho : Rho := xor (xor (W.recAt H 0).rho (W.recAt H 1).rho) (W.recAt H 2).rho
def tp (p : Party) : Vec 6 Fq := tOf (expandA (W.rho H)) (W.piece H p)
def t : Vec 6 Fq := W.tp H 0 + W.tp H 1 + W.tp H 2
def rhoOp (i j : Party) : Rho := if i = j + 1 then (W.recAt H j).rho
  else oracle H (.macRho ((W.recAt H (j + 1)).opening (PState.openIdx j 0)) (W.recAt H j).rho)
def tOp (i j : Party) : Vec 6 Fq ⊕ Str32 := if i = j + 1 then .inl (W.tp H j)
  else .inr (oracle H (.macT ((W.recAt H (j + 1)).opening (PState.openIdx j 1)) (W.tp H j)))
def echo (i j : Party) : Str64 :=
  oracle H (.digest ((W.recAt H (third i j)).echo i) (.echo W.sid (W.rho H) (W.t H) (W.piece H (third i j))))
def hash (j : Party) : Str64 := oracle H (.digest (W.recAt H j).hashSalt (.pieceHash (W.piece H j)))
/-- The body from the party in role a to the one in role b in round r. -/
def body (r : ℕ) (a b : Role) : Option (Body field) :=
  let (i, j) := (W.ρ a, W.ρ b)
  if a = b then none else match r with
  | 2 => if a = 2 then none else if b ≠ 2 then some (.digests (W.g H a)) else if a = 0 then some (.dealt (W.o₂ H) (W.lv H 0))
      else some (.signer (W.δ H 1) (W.d₁ H) (W.lv H 1))
  | 3 => if a = 2 then (if b = 0 then some (.digestsFinal (W.g H 2) (W.f₂ H 1))
        else some (.signerFinal (W.δ H 2) (W.d₂ H) (W.lv H 2) (W.f₂ H 0)))
      else if b = 2 then some (.final (W.f₁ H (if a = 0 then 1 else 0))) else none
  | 4 => if a = 2 ∨ b = 2 then none else some (.final (if a = 0 then W.f₁ H 2 else W.f₂ H 2))
  | 5 => if a = 0 then none else some (.rho (W.rhoOp H i j))
  | 6 => if a = 0 then some (.rhoT (W.rhoOp H i j) (W.tOp H i j)) else none
  | 7 => if a = 0 then none else some (.t (W.tOp H i j))
  | 8 => some (.echo (W.echo H i j) (W.hash H j))
  | _ => none
def heads (r : ℕ) (a b : Role) : Heads := (if a = 0 then none else some (W.δ H a), (finalOf r a b).map (W.g H))
/-- The messages of the party in role a in round r. -/
def box (r : ℕ) (a : Role) : Outbox field (kem H) := fun j =>
  (W.body H r a (W.ρ.symm j)).map (.body (W.heads H r a (W.ρ.symm j)))
/-- The party in role b holds the run's name and keys, and the bodies of the rounds before k. -/
structure Knows (b : Role) (k : ℕ) (st : State H) : Prop where
  roles : st.roles = W.ρ
  me : st.me = W.ρ b
  sid : st.sid = W.sid
  keys : ∀ p ≠ st.me, st.keys p = W.key p
  got : ∀ r < k, ∀ a, ∀ x ∈ W.body H r a b, st.got r (W.ρ a) = some x

variable {H W} {b : Role} {k : ℕ} {st : State H} {own : Bytes}
theorem Knows.mono (h : W.Knows H b k st) {k'} (l : k' ≤ k) : W.Knows H b k' st :=
  ⟨h.roles, h.me, h.sid, h.keys, fun r hr => h.got r (by omega)⟩
theorem Knows.keep (h : W.Knows H b k st) (j x) : W.Knows H b k (st.keep k j x) :=
  ⟨h.roles, h.me, h.sid, h.keys, fun r hr a y hy => by
    simp only [PState.keep, update_of_ne (show r ≠ k by omega)]; exact h.got r hr a y hy⟩
theorem Knows.stage (h : W.Knows H b k st) (s o) : W.Knows H b k { st with stage := s, kept := o } :=
  ⟨h.roles, h.me, h.sid, h.keys, h.got⟩
theorem Knows.succ (h : W.Knows H b k st) (n : ∀ a, ∀ x ∈ W.body H k a b, st.got k (W.ρ a) = some x) : W.Knows H b (k + 1) st :=
  ⟨h.roles, h.me, h.sid, h.keys, fun r hr => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with e | rfl
    exacts [h.got r e, n]⟩
variable (h : W.Knows H b k st)
include h
theorem Knows.role : st.role = b := by simp [PState.role, h.roles, h.me]
theorem Knows.valuesAt {p} (e : p ≠ W.ρ b) : record H (st.keys p) st.sid = W.recAt H p := by
  rw [h.keys p (h.me ▸ e), h.sid]; rfl
theorem Knows.values {K : Piece} (e : lacking K ≠ b) : record H (st.keys (st.lacker K)) st.sid = W.R H K := by
  rw [PState.lacker, h.roles]; exact h.valuesAt (W.ρ.injective.ne e)
theorem Knows.gotAt {r a x} (l : r < k) (e : W.body H r a b = some x) : st.got r (st.roles a) = some x :=
  h.roles ▸ h.got r l a x e
theorem Knows.digits {K : Piece} (e : lacking K ≠ b) : run H own (st.digits K) = some (W.R H K).digit := by
  simp [PState.digits, h.values e]
theorem Knows.seedPiece {K : Piece} (e : lacking K ≠ b) : run H own (st.seedPiece K) = some (W.R H K).piece := by
  simp [PState.seedPiece, h.values e]
theorem Knows.dealtOne (e : b ≠ 2) : run H own st.dealtOne = some (W.R H 0).dealt := by
  simp [PState.dealtOne, h.values (K := 0) e.symm]
theorem Knows.held {K : Piece} (e : lacking K ≠ b) (o) : run H own (st.held K o) = some (oracle H (.digest (W.R H K).held (.held o))) := by
  simp [PState.held, h.values e]
theorem Knows.saltOf {p} (e : lacking (PState.secondPair p) ≠ b) : run H own (st.saltOf p (W.δp H p)) = some (W.salt H p) := by
  rw [run_saltOf, h.values e]; rfl
theorem Knows.streamOf {p} (e : lacking (PState.firstPair p) ≠ b) : run H own (st.streamOf p) = some (W.tape H p) := by
  rw [run_streamOf, h.values e]; rfl
theorem Knows.pvOf {p} (e : lacking (PState.secondPair p) ≠ b) : run H own (st.pvOf p) = some (W.pv H p) := by
  rw [run_pvOf, h.values e]; rfl
theorem Knows.prove : run H own (st.prove b (W.u H b) (W.l₁ H b) (W.v H b) (W.l₂ H b) (W.δp H b) (W.stmt H b)) =
    some (W.lv H b, W.g H b) :=
  run_prove H _ _ _ _ _ _ _ _ _ _ h.sid (h.saltOf ((by decide : ∀ b : Role, lacking (PState.secondPair b) ≠ b) b))
    (h.streamOf ((by decide : ∀ b : Role, lacking (PState.firstPair b) ≠ b) b))
    (h.pvOf ((by decide : ∀ b : Role, lacking (PState.secondPair b) ≠ b) b))
theorem Knows.final₁ {p} (e : lacking (PState.firstPair p) ≠ b) :
    run H own (st.final₁ p (W.u H p) (W.l₁ H p) (W.g H p)) = some (W.f₁ H p) := by
  rw [run_final₁ (h.streamOf e), h.sid]; rfl
theorem Knows.digestsOf {p} (e : lacking (PState.secondPair p) ≠ b) :
    run H own (st.digestsOf p (W.δp H p) (W.stmt H p) (W.lv H p)) = some (W.g H p) := by
  rw [run_digestsOf (h.saltOf e), h.sid]; rfl
theorem Knows.final₂ {p} (e : lacking (PState.secondPair p) ≠ b) :
    run H own (st.final₂ p (W.v H p) (W.l₂ H p) (W.δp H p) (W.stmt H p) (W.lv H p)) = some (W.f₂ H p) := by
  rw [run_final₂ (h.saltOf e) (h.pvOf e), h.sid]; rfl
omit h
theorem Knows.dealtTwoAtD (h : W.Knows H 0 k st) : run H own st.dealtTwoAtD = some (W.o₂ H) := by
  simp [PState.dealtTwoAtD, h.digits (K := 0) (by decide), h.digits (K := 1) (by decide), h.dealtOne (by decide), o₂]
theorem Knows.dealtTwoAtE₂ (h : W.Knows H 2 k st) (l : 2 < k) : run H own st.dealtTwoAtE₂ = some (W.o₂ H) := by
  simp [PState.dealtTwoAtE₂, h.gotAt (a := 0) l rfl]
theorem Knows.dealerFinal₁ (h : W.Knows H 0 k st) (l : 2 < k) : run H own st.dealerFinal₁ = some (W.f₁ H 1) := by
  simp only [PState.dealerFinal₁, run_bind, run_body, h.gotAt (a := 1) l rfl, Option.bind_some, h.dealtOne (by decide),
    h.seedPiece (K := 0) (by decide)]
  exact h.final₁ (p := 1) (by decide)
theorem Knows.dealerFinal₂ (h : W.Knows H 0 k st) (l : 3 < k) : run H own st.dealerFinal₂ = some (W.f₁ H 2) := by
  simp only [PState.dealerFinal₂, run_bind, run_body, h.gotAt (a := 2) l rfl, Option.bind_some, h.dealtTwoAtD,
    h.seedPiece (K := 1) (by decide)]
  exact h.final₁ (p := 2) (by decide)
theorem Knows.firstFinal₀ (h : W.Knows H 1 k st) (l : 2 < k) : run H own st.firstFinal₀ = some (W.f₁ H 0) := by
  simp only [PState.firstFinal₀, run_bind, run_body, h.gotAt (a := 0) l rfl, Option.bind_some, h.dealtOne (by decide),
    h.digits (K := 0) (by decide)]
  exact h.final₁ (p := 0) (by decide)
theorem Knows.firstFinal₂ (h : W.Knows H 1 k st) (l : 3 < k) : run H own st.firstFinal₂ = some (W.f₂ H 2) := by
  simp only [PState.firstFinal₂, run_bind, run_body, h.gotAt (a := 2) l rfl, Option.bind_some, h.digits (K := 2) (by decide)]
  exact h.final₂ (p := 2) (by decide)
theorem Knows.secondFinal₀ (h : W.Knows H 2 k st) (l : 2 < k) : run H own st.secondFinal₀ = some (W.f₂ H 0) := by
  simp only [PState.secondFinal₀, run_bind, run_body, h.gotAt (a := 0) l rfl, Option.bind_some, h.digits (K := 1) (by decide)]
  exact h.final₂ (p := 0) (by decide)
theorem Knows.secondFinal₁ (h : W.Knows H 2 k st) (l : 2 < k) : run H own st.secondFinal₁ = some (W.f₂ H 1) := by
  simp only [PState.secondFinal₁, run_bind, run_body, h.gotAt (a := 1) l rfl, Option.bind_some, h.digits (K := 2) (by decide)]
  exact h.final₂ (p := 1) (by decide)
/-- The digest of the dealing of a signer a, which the other signer reads at the head of a's first body. -/
theorem Knows.delta (h : W.Knows H b k st) {a : Role} (ha : a ≠ 0) (own₂ : a = 2 → b = 2 → 2 < k)
    (head : b ≠ 0 → b ≠ a → ∀ x ∈ W.body H (a.val + 1) a b, st.got (a.val + 1) (W.ρ a) = some x) :
    run H own (st.delta a) = some (W.δ H a) := by
  unfold PState.delta
  rw [h.role, h.roles]
  fin_cases a <;> fin_cases b <;> simp only [Fin.reduceFinMk] at * <;> first
    | exact absurd rfl ha
    | simp [δ, h.dealtOne (by decide), h.held (K := 0) (by decide)]; done
    | simp [δ, h.dealtTwoAtD, h.held (K := 1) (by decide)]; done
    | simp [δ, h.dealtTwoAtE₂ (own₂ trivial trivial), h.held (K := 1) (by decide)]; done
    | simp [show st.got _ _ = _ from head (by decide) (by decide) _ rfl, Body.head]
theorem Knows.myDigests (h : W.Knows H b k st) {p : Fin 3} (e : p ≠ b) (l : (if p = 2 then 3 else 2) < k) :
    run H own (st.myDigests p) = some (W.g H p) := by
  unfold PState.myDigests
  rw [h.role]
  rcases three_cases p with rfl | rfl | rfl <;> rcases three_cases b with rfl | rfl | rfl
  · exact absurd rfl e
  · simp [h.gotAt (r := 2) (a := 0) l rfl]
  · simp only [h.gotAt (r := 2) (a := 0) l rfl, run_bind, run_body, Option.bind_some, Fin.reduceEq, if_false]
    exact h.digestsOf (p := 0) (by decide)
  · simp [h.gotAt (r := 2) (a := 1) l rfl]
  · exact absurd rfl e
  · simp only [h.gotAt (r := 2) (a := 1) l rfl, run_bind, run_body, Option.bind_some, Fin.reduceEq, if_false]
    exact h.digestsOf (p := 1) (by decide)
  · simp [h.gotAt (r := 3) (a := 2) l rfl]
  · simp only [h.gotAt (r := 3) (a := 2) l rfl, run_bind, run_body, Option.bind_some, Fin.reduceEq, if_false]
    exact h.digestsOf (p := 2) (by decide)
  · exact absurd rfl e
theorem finalOf_some {r : ℕ} {a b : Role} {p} (e : finalOf r a b = some p) (d : a ≠ b) :
    p ≠ a ∧ p ≠ b ∧ (if p = 2 then 3 else 2) < r := by
  unfold finalOf at e
  split_ifs at e with x y z <;> cases e
  · exact ⟨x.2.1.symm, x.2.2.symm, by simp [x.1]⟩
  · obtain ⟨rfl, y⟩ := y; revert a b; decide
  · exact ⟨z.2.1.symm, z.2.2.symm, by simp [z.1]⟩
theorem body_some {r a x} (e : W.body H r a b = some x) : a ≠ b ∧ 2 ≤ r ∧ (a = 2 → 3 ≤ r) := by
  unfold body at e
  dsimp only at e
  split at e
  · cases e
  · refine ⟨‹_›, ?_⟩
    split at e <;> first | omega | skip
    · refine ⟨le_rfl, fun x => ?_⟩; rw [if_pos x] at e; cases e
    · cases e
theorem Knows.from (h : W.Knows H b k st) {a x} (e : W.body H k a b = some x) (got : st.got k (W.ρ a) = some x) :
    (a ≠ 0 → run H own (st.delta a) = some (W.δ H a)) ∧
    ∀ p, finalOf k a b = some p → run H own (st.myDigests p) = some (W.g H p) := by
  obtain ⟨d, two, three⟩ := body_some e
  refine ⟨fun z => h.delta z (fun x y => absurd (x.trans y.symm) d) fun _ _ y hy => ?_,
    fun p x => h.myDigests (finalOf_some x d).2.1 (finalOf_some x d).2.2⟩
  by_cases w : a.val + 1 = k
  · subst w; rw [got, ← e]; exact hy
  · refine h.got _ ?_ a y hy
    rcases three_cases a with rfl | rfl | rfl
    · exact absurd rfl z
    · simp at w ⊢; omega
    · have := three rfl; simp at w ⊢; omega
theorem Knows.headsFrom (h : W.Knows H b k st) {a x} (e : W.body H k a b = some x) (got : st.got k (W.ρ a) = some x) :
    run H own (headsFrom st k (W.ρ a)) = some (W.heads H k a b) := by
  obtain ⟨dl, ch⟩ := h.from (own := own) e got
  unfold Keygen.headsFrom heads
  simp only [h.roles, Equiv.symm_apply_apply, h.role]
  by_cases z : a = 0 <;> cases o : finalOf k a b
  · simp [z]
  · simp [z, ch _ o]
  · simp [z, dl z]
  · simp [z, dl z, ch _ o]
theorem Knows.headsTo (h : W.Knows H b k st) {c x} (e : W.body H k b c = some x) :
    run H own (st.headsTo k (W.ρ c)) = some (W.heads H k b c) := by
  obtain ⟨d, two, three⟩ := body_some e
  have dl (z : b ≠ 0) := h.delta (own := own) z (fun x _ => three x) fun _ x => absurd rfl x
  have ch (p) (x : finalOf k b c = some p) := h.myDigests (own := own) (finalOf_some x d).1 (finalOf_some x d).2.2
  unfold PState.headsTo heads
  simp only [h.roles, Equiv.symm_apply_apply, h.role]
  by_cases z : b = 0 <;> cases o : finalOf k b c
  · simp [z]
  · simp [z, ch _ o]
  · simp [z, dl z]
  · simp [z, dl z, ch _ o]
theorem body_fit {r a x} (e : W.body H r a b = some x) : ∀ lv, x.levels = some lv → LevelsFit lv.1 lv.2 := by
  unfold body at e
  dsimp only at e
  repeat' split at e
  all_goals first
    | cases e; done
    | cases e; rintro _ ⟨⟩; done
    | cases e; rintro _ ⟨⟩; exact W.fit H _
theorem Knows.take (h : W.Knows H b k st) {a x} (e : W.body H k a b = some x) {ib : Outbox field (kem H)}
    (i : ib (W.ρ a) = some (.body (W.heads H k a b) x)) : run H own (st.take k (W.ρ a) ib) = some (x, st.keep k (W.ρ a) x) := by
  have h' := h.keep (W.ρ a) x
  obtain ⟨dl, ch⟩ := h'.from (own := own) e (by simp [PState.keep])
  unfold PState.take
  simp only [i, run_bind, run_need, if_pos (body_fit e), Option.bind_some, h.roles, Equiv.symm_apply_apply, h.role, heads]
  by_cases z : a = 0 <;> cases o : finalOf k a b
  · simp [z]
  · simp only [if_pos z]; simp [ch _ o]
  · simp [z, dl z]
  · simp [z, dl z, ch _ o]
theorem Knows.sendWith (h : W.Knows H b k st) (ms : List (Party × Body field))
    (e : ∀ j, W.body H k b (W.ρ.symm j) = (ms.find? (·.1 = j)).map (·.2))
    (all : ∀ m ∈ ms, W.body H k b (W.ρ.symm m.1) = some m.2) : run H own (st.sendWith k ms) = some (W.box H k b) := by
  have m : run H own (ms.mapM fun m => do pure (m.1, Msg.body (κ := kem H) (← st.headsTo k m.1) m.2)) =
      some (ms.map fun m => (m.1, .body (W.heads H k b (W.ρ.symm m.1)) m.2)) := by
    clear e
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have := h.headsTo (own := own) (all m (by simp))
      rw [Equiv.apply_symm_apply] at this
      rw [run_mapM_cons, ih fun y hy => all y (by simp [hy]), run_bind, this]; rfl
  unfold PState.sendWith
  rw [run_bind, m]
  refine congrArg some (funext fun j => ?_)
  rw [box, e, List.find?_map]
  cases o : ms.find? (·.1 = j) with
  | none => erw [o]; rfl
  | some y => erw [o]; obtain rfl : y.1 = j := by simpa using List.find?_some o
              rfl

end Session
end Refine.Nunatak.Keygen.Honest
