import KeyMoves.Proof.Plain

/-! # The steps of the places read no stream of the signer -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {α β : Type} {S : Pos T → Prop}

/-- The program asks positions in `S` only. -/
def Only (S : Pos T → Prop) : Tab T α → Prop
  | .ret _ => True
  | .draw _ k => ∀ x, Only S (k x)
  | .ask z k => S z ∧ ∀ v, Only S (k v)
theorem Only.bind {p : Tab T α} {f : α → Tab T β} (hp : Only S p) (hf : ∀ a, Only S (f a)) : Only S (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact fun v => ih v (hp v)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem Only.tabVal {p : Tab T α} (hp : Only S p) {t t'} (h : ∀ z, S z → t' z = t z) : tabVal t' p = tabVal t p := by
  induction p with
  | ret a => rfl
  | draw p k ih => rfl
  | ask z k ih => simp only [KeyMoves.tabVal, h z hp.1]; exact ih _ (hp.2 _)
/-- The labels of the signer. -/
def Word.signer : Word T → Bool
  | .seed _ _ (.other _) | .link _ _ _ (.other _) => true
  | _ => false
/-- The code reads under no label of the signer. -/
def Inner (D : Design T) (c : Code T α) : Prop := Only (fun z => ∃ w, z.2 = D.H w ∧ w.signer = false) c.run
variable {D : Design T}
theorem Inner.val {c : Code T α} (hc : Inner D c) {t t'} (h : ∀ o w, w.signer = false → t' (o, D.H w) = t (o, D.H w)) : val t' c = val t c := by
  unfold KeyMoves.val; rw [Only.tabVal hc]; rintro ⟨o, _⟩ ⟨w, rfl, e⟩; exact h o w e

namespace Inner
theorem pure (a : α) : Inner D (pure a : Code T α) := trivial
theorem failure : Inner D (failure : Code T α) := trivial
theorem bind {c : Code T α} {f : α → Code T β} (hc : Inner D c) (hf : ∀ a, Inner D (f a)) : Inner D (c >>= f) := by
  unfold Inner; rw [run_bind]; exact Only.bind hc fun | none => trivial | some a => hf a
theorem map (f : α → β) {c : Code T α} (hc : Inner D c) : Inner D (f <$> c) := by
  rw [← bind_pure_comp]; exact hc.bind fun _ => pure _
theorem guard (p : Prop) [Decidable p] : Inner D (guard p : Code T Unit) := by
  unfold _root_.guard; split <;> trivial
theorem some? (x : Option α) : Inner D (some? x : Code T α) := trivial
theorem read (k : Key T) {w : Word T} (h : w.signer = false) : Inner D (read D k w) := ⟨⟨w, rfl, h⟩, fun _ => trivial⟩
theorem orElse {c d : Code T α} (hc : Inner D c) (hd : Inner D d) : Inner D (c <|> d) := by
  unfold Inner; rw [run_orElse]; exact Only.bind hc fun | none => hd | some _ => trivial
theorem mapM {X : Type} (l : List X) {g : X → Code T α} (h : ∀ x, Inner D (g x)) : Inner D (l.mapM g) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
variable {M : Type} [AddCommGroup M] (s : Setup T) (st : State T)
theorem drawn [Module T.A M] (R su y j) {use} (part : Val T → M) (h : ∀ U, (Word.seed su U use).signer = false) : Inner D (s.drawn D R su y j use part) :=
  (mapM _ fun U => (read _ (h U)).map _).map _
theorem padding (su P j) {use} (part : Val T → M) (h : ∀ a b, (Word.link su a b use).signer = false) : Inner D (s.padding D su P j use part) :=
  (mapM _ fun _ => (read _ (h _ _)).map _).map _
end Inner

/-- The acts that may read under a label of the signer. -/
def Act.outer : Act T → Bool
  | .look .. | .piece .. | .stream .. | .link .. => true
  | _ => false
theorem inner_member (st : State T) (p) : Inner D (st.member D p) :=
  ((Inner.guard _).bind fun _ => .some? _).bind fun _ => (Inner.some? _).bind fun _ => .pure _
theorem inner_admitted (st : State T) (p su) : Inner D (st.admitted D p su) :=
  ((Inner.guard _).bind fun _ => .some? _).bind fun _ => (Inner.some? _).bind fun _ => (Inner.guard _).bind fun _ => .pure _
theorem inner_seed (st : State T) (p su U) : Inner D (st.seed D p su U) := (inner_admitted st p su).bind fun _ => (Inner.guard _).bind fun _ => .pure _
set_option maxHeartbeats 1000000 in
theorem inner_step (C : Picks T) (k : ℕ → T.V) (st : State T) {x : Act T} (hx : x.outer = false) : Inner D (step D C k x st) := by
  cases x <;> simp only [Act.outer, reduceCtorEq] at hx <;>
    simp only [step, enter, bear, keepFirst, badPoint, publish, takeGenesis, invite, hear, openCoins, takeTask, disclose, complain, send, roots, accept,
      KeyMoves.admit, dropSetup, deal, KeyMoves.bind, openCoin, combine, commit, openShare, echoShare, passOffset, confirm, store, ask, answer, file, mend, testCell, bare,
      vouch, holdBare, drawSalt, sendTerm, sendVerdict, testVerdict, holdPadded, grow, see, erase, restart, lose, State.seat, State.member, State.run,
      State.rowsRun, State.setupRun, State.admitted, dealt, Run.pads, State.keepRow, State.hold, State.barePoint, State.seed]
  all_goals repeat' first
    | with_reducible first
      | apply Inner.pure | apply Inner.bind | apply Inner.guard | apply Inner.some? | apply Inner.failure | apply Inner.map | apply Inner.orElse
      | apply Inner.mapM | apply Inner.read | apply Inner.drawn | apply Inner.padding | intro _
    | exact rfl
    | split

end KeyMoves
