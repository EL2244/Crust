import Ogive.Proof.Pairs.DeadLogic
import Ogive.Proof.Pairs.BaseMap
/-! # Steps that both runs make alike -/
noncomputable section
namespace Ogive.Pairs.Sym.Flat
open Classical Function Common Common.Hop
open Ogive.Front (Shadow Inner)
variable {slots : Bool} {Γ : Setting} {α : Type} {K : Host slots Γ}
def _root_.Ogive.Pairs.Sym.Node.origin : Node → Node | .next c .. => c.origin | c => c
/-- The names that a flat run keeps. -/
def openOnly (sym : ℕ → Option (Hash ⊕ Node)) (n : ℕ) : Option (Hash ⊕ Node) := (sym n).filter (·.isLeft)
def _root_.Ogive.Pairs.Sym.After.flat (y : After slots Γ) : After slots Γ := { y with node := y.node.map Node.origin, sym := openOnly y.sym, gone := fun _ => none }
/-- Names stand only at places that are covered, and a dead place is not kept. -/
structure Tame (c : Chain) (U : ℕ → Prop) (sym : ℕ → Option (Hash ⊕ Node)) (gone : ℕ → Option Kept) : Prop where
  below : ∀ n, (sym n).isSome ∨ (c.kept n).isSome → U n
  gone : ∀ n, (gone n).isSome → ∃ e, sym n = some (.inr e)
  dead : ∀ n e, sym n = some (.inr e) → c.kept n = none
def _root_.Ogive.Pairs.Sym.After.Ok (y : After slots Γ) : Prop := match y.chain with
  | none => (∀ n, y.sym n = none) ∧ ∀ n, y.gone n = none | some c => Tame c (· < c.done) y.sym y.gone
def Ghost (k : Keeper slots Γ) : Prop := ∀ d l, k.lists d = some l → l.more.Ok
def Like (b : Prop) (k k' : Keeper slots Γ) : Prop := k' = k.map After.flat ∧ (b → Ghost k)
abbrev Alike (b : Prop) (r r' : α × Keeper slots Γ) : Prop := r.1 = r'.1 ∧ Like b r.2 r'.2
variable {b : Prop} {k k' : Keeper slots Γ}
theorem Like.setPool (h : Like b k k') (pid P) : Like b (k.setPool pid P) (k'.setPool pid P) :=
  ⟨by rw [h.1, Keeper.map_setPool], fun c d l e => h.2 c d l (by dsimp only [Keeper.setPool] at e; exact e)⟩
theorem Like.setBlock (h : Like b k k') (x y) : Like b (k.setBlock x y) (k'.setBlock x y) :=
  ⟨by rw [h.1, Keeper.map_setBlock], fun c d l e => h.2 c d l (by dsimp only [Keeper.setBlock] at e; exact e)⟩
theorem Like.release (h : Like b k k') (x) : Like b (k.release x) (k'.release x) :=
  ⟨by rw [h.1, Keeper.map_release], fun c d l e => h.2 c d l (by dsimp only [Keeper.release] at e; exact e)⟩
theorem Like.drop (h : Like b k k') (pid) : Like b (k.drop pid) (k'.drop pid) :=
  ⟨by rw [h.1, Keeper.map_drop], fun c d l e => h.2 c d l (Option.filter_eq_some_iff.1 e).1⟩
theorem Like.keep (h : Like b k k') (pid P) : Like b (k.keep pid P) (k'.keep pid P) :=
  ⟨by rw [h.1, Keeper.map_keep], fun c d l e => h.2 c d l (by simp only [Keeper.keep] at e; split_ifs at e <;> exact e)⟩
theorem Like.setList (h : Like b k k') (d) {l} (ok : b → ∀ x ∈ l, (x : Listed _).more.Ok) : Like b (k.setList d l) (k'.setList d (l.map (Listed.map After.flat))) :=
  ⟨by rw [h.1, Keeper.map_setList], fun c d' l' e => by
    dsimp only [Keeper.setList] at e; rw [update_apply] at e; split_ifs at e
    exacts [ok c l' e, h.2 c d' l' e]⟩
theorem Like.shut (h : Like b k k') (d) : Like b (k.setList d none) (k'.setList d none) := h.setList d fun _ _ e => nomatch e
/-- The lists after a step stood before. -/
def Fewer (k k₁ : Keeper slots Γ) : Prop := ∀ d l, k₁.lists d = some l → k.lists d = some l
theorem sim_run {p q : Pairs.Code slots Γ (α × Keeper slots Γ)} (h : Like b k k') (e : q = onKeeper After.flat <$> p) (f : Leaves (fun r => Fewer k r.2) p) :
    Sim K (run p) (run q) (Alike b) := by
  rw [e, run_map]
  exact Sim.map_right ((Sim.run' f).mono fun r _ ⟨e, f⟩ => e ▸ ⟨rfl, rfl, fun c d l m => h.2 c d l (f d l m)⟩)
variable (A : Mat) (t : Vec 6 Fq) (rest : Pair) (i : Γ.Party) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (w a N : ℕ)
theorem fewer_commit : Leaves (fun r => Fewer k r.2) (Ogive.commit A i k pid a N) := Post.prog.mono (commit_commits A i k pid a N) fun r h d l e => by
  rcases h with ⟨-, h⟩ | ⟨P, -, -, ⟨-, h⟩ | ⟨-, h | h⟩⟩ <;> rw [h] at e
  · exact e
  · simpa only [Keeper.act, Keeper.setPool, Keeper.setBlock] using e
  · simpa only [Keeper.act, Keeper.setPool] using e
  · simpa only [Keeper.act, Keeper.setPool] using (Option.filter_eq_some_iff.1 e).1
theorem fewer_commitA : Leaves (fun r => Fewer k r.2) (commitA A i pid k a N) := by
  refine Post.prog.bind (fewer_commit A i pid a N) fun ⟨r, k'⟩ h => ?_
  dsimp only; split
  · exact Post.skip fun _ => Post.skip fun _ => Post.prog.pure h
  · exact h
theorem fewer_open (cm sum) : Leaves (fun r => Fewer k r.2) (Ogive.open i k pid a N cm sum) :=
  Post.prog.mono (open_opens i k pid a N cm sum) fun r h d l e => by
    rcases h with ⟨-, h⟩ | ⟨-, -, ct, -, h⟩ <;> rw [h] at e <;> simpa only [Keeper.act, Keeper.setBlock] using e
theorem fewer_take (sd) : Leaves (fun r => Fewer k r.2) (takeBlock k pid a N sd) := by
  have s {x y} : Fewer k (k.setBlock x y) := fun d l e => by dsimp only [Keeper.setBlock] at e; exact e
  refine Post.orElse (L := .prog) s <| Post.need fun P p => ?_
  split
  · exact Post.skip fun _ => Post.skip fun _ => (Post.prog.option).pure fun d l e => s d l (by dsimp only [Keeper.release] at e; exact e)
  · exact Post.fail
theorem fewer_callA (d₁ n value) : Leaves (fun r => Fewer k r.2) (callA A rest k d₁ n value) := by
  have s : Fewer k (k.setList d₁ none) := fun d l e => by
    simp only [Keeper.setList, update_apply] at e; split_ifs at e; exact e
  exact Post.orElse (L := .prog) s <| Post.skip fun _ => Post.skip fun _ => Post.skip fun _ => Post.skip fun _ => Post.skip fun _ =>
    (Post.prog.option).pure fun d l e => s d l (by dsimp only [Keeper.release] at e; exact e)

/-! ## Code that reads no keeper -/
theorem sim_seated : Sim K (seated i pid S p) (seated i pid S p) fun _ _ => S p = i ∧ (Front.InB i ↔ groupOf p = hidden Γ) :=
  (Sim.check _).bind fun _ _ h => (Sim.mark _).mono fun _ _ _ => h
theorem sim_via (u : Under) : Sim K (via pid S p x u) (via pid S p x u) Eq :=
  .ite (fun _ => .run _) fun _ => (Sim.op _).same fun _ => .ite (fun _ => (Sim.mark _).same fun _ => .op _) fun _ => .op _
theorem sim_pairOf (u : Under) : Sim K (pairOf pid S u) (pairOf pid S u) Eq := (Sim.op _).same fun _ => (Sim.op _).same fun _ => .pure rfl
theorem sim_pieceOf (d : Hash) : Sim K (pieceOf pid S d) (pieceOf pid S d) Eq :=
  (Sim.op _).same fun _ => (Sim.op _).same fun _ => (sim_pairOf ..).same fun _ => .pure rfl
theorem sim_discard {p q : Code slots Γ α} (h : Sim K p q Eq) : Sim K (discard p) (discard q) Eq := Sim.map (h.mono fun _ _ _ => rfl)
theorem Near.found {t t' : Shadow (.pairs slots) Γ} (h : Near t t') : Found i pid t' a N = Found i pid t a N := by
  obtain ⟨X, rfl, e⟩ := h; funext cm pad; simp only [Found, e]
theorem Near.strings {t t' : Shadow (.pairs slots) Γ} (h : Near t t') : strings pid S t' a N = strings pid S t a N := by
  funext cm l; simp only [Sym.strings, h.found]; obtain ⟨X, rfl, -⟩ := h; rfl
theorem sim_complete (cm sum) : Sim K (complete A pid S a N cm sum) (complete A pid S a N cm sum) Eq := by
  refine Sim.get.bind fun t t' n => ?_
  simp only [n.strings, n.found]
  obtain ⟨X, rfl, e⟩ := n
  simp only [e]
  refine (Sim.check' _).same fun _ => (sim_discard (.each fun _ => (Sim.op _).same fun _ => .check' _)).same fun _ =>
    (sim_discard (.each fun _ => .ite (fun _ => ?_) fun _ => .pure rfl)).same fun _ => (Sim.op _).same fun _ =>
    (sim_discard (.each fun _ => (Sim.op _).same fun _ => .ite (fun _ => .mark _) fun _ => .pure rfl)).same fun _ =>
    .ite (fun _ => .modify fun _ _ ⟨X, e, h⟩ => ⟨X, by rw [e], h⟩) fun _ => .pure rfl
  exact (Sim.op _).same fun _ => (Sim.check' _).same fun _ => (Sim.modify fun _ _ ⟨X, e, h⟩ => ⟨X, by rw [e], h⟩).same fun _ =>
    (Sim.op _).same fun _ => .mark _
theorem sim_place (d₁ mu κ) (l : List Attempt) (n : ℕ) : Sim K (place A t rest pid S d₁ mu κ l n) (place A t rest pid S d₁ mu κ l n) Eq := by
  induction l generalizing n with
  | nil => exact .pure rfl
  | cons y l ih =>
    refine Sim.get.bind fun t t' ⟨X, e, _⟩ => ?_
    subst e
    refine (Sim.check' _).same fun _ => (Sim.mark _).same fun _ => (Sim.op _).same fun _ => (Sim.op _).same fun _ => Sim.same ?_ fun _ =>
      Sim.same ?_ fun _ => (Sim.mark _).same fun _ => Sim.same ?_ fun _ => .ite (fun _ => .pure rfl) fun _ => .map ((ih _).mono fun _ _ e => by rw [e])
    exacts [.elim (.pure rfl) fun _ _ => .run _, .elim (.pure rfl) fun _ _ => .op _,
      .elim (.pure rfl) fun _ _ => .map ((Sim.run _).mono fun _ _ e => by rw [e])]
theorem sim_opening (d₁) (l : Listed (After slots Γ)) : Sim K (opening A t rest pid S d₁ l) (opening A t rest pid S d₁ (l.map After.flat)) Eq :=
  (Sim.run _).same fun _ => (Sim.mark _).same fun _ => (sim_place ..).same fun _ => (Sim.op _).same fun _ => (Sim.mark _).same fun _ => .pure rfl
theorem sim_bodiesA (l : List Place) (m used out c) : Sim K (bodiesA A rest pid S p x w l m used out c) (bodiesA A rest pid S p x w l m used out c) Eq := by
  induction l generalizing m used out c with
  | nil => exact .pure rfl
  | cons y l ih =>
    exact (Sim.run _).same fun _ => (Sim.mark _).same fun _ => (Sim.run _).same fun _ => (sim_via ..).same fun _ => (Sim.run _).same fun _ =>
      (Sim.run _).same fun _ => (Sim.run _).same fun _ => ih ..
theorem sim_enterA (d₁ c coin) : Sim.Opt K (enterA pid S p x d₁ c coin) (enterA pid S p x d₁ c coin) Eq := by
  rcases c with _ | c <;> rcases coin with _ | coin
  · exact Sim.ofail
  · exact Sim.osame (Sim.olift (.run _)) fun _ => Sim.obind (Sim.otest _) fun _ _ _ => Sim.olift <| (Sim.run _).same fun _ => (Sim.mark _).same fun _ =>
      (Sim.mark _).same fun _ => (Sim.run _).same fun _ => (sim_via ..).same fun _ => (Sim.run _).same fun _ => .pure rfl
  · exact Sim.opure rfl
  · exact Sim.ofail
theorem sim_response (y c) : Sim K (response S y c) (response S y c) Eq := (Sim.mark _).same fun _ => (Sim.mark _).same fun _ => .op _
theorem sim_passed (c y full) : Sim K (passed A rest pid S p x c y full) (passed A rest pid S p x c y full) Eq :=
  (Sim.map ((Sim.run _).mono fun _ _ e => e ▸ rfl)).same fun _ => (Sim.mark _).same fun _ => (Sim.mark _).same fun _ =>
    .ite (fun _ => (sim_pairOf ..).same fun _ => (Sim.run _).same fun _ => (Sim.run _).same fun _ => .pure rfl) fun _ =>
      .ite (fun _ => (Sim.op _).same fun _ => (sim_pairOf ..).same fun _ => (Sim.run _).same fun _ => .pure rfl) fun _ =>
        (Sim.pure rfl).same fun _ => (sim_pairOf ..).same fun _ => (Sim.run _).same fun _ => .pure rfl
theorem sim_fillOf (d n) : Sim K (fillOf pid S p x w d n) (fillOf pid S p x w d n) Eq :=
  .ite (fun _ => .pure rfl) fun _ => .map ((Sim.op _).mono fun _ _ e => e ▸ rfl)
theorem sim_refuse {β : Type} (e : Test slots Γ) {R : α → β → Prop} : Sim.Opt K (refuse e) (refuse e) R :=
  Sim.osame (Sim.olift ((Sim.op _).same fun _ => .check' _)) fun _ => Sim.ofail

/-! ## Blocks -/
theorem sim_commitB (h : Like b k k') : Sim K (commitB i pid k a N) (commitB i pid k' a N) (Alike b) := by
  have e : k'.pools = k.pools := h.1 ▸ rfl
  unfold commitB; rw [e]
  refine .elim (.pure ⟨rfl, h⟩) fun P _ => (sim_seated ..).bind fun _ _ _ => (Sim.run _).same fun _ => (Sim.mark _).same fun _ => (Sim.op _).same fun _ =>
    (Sim.op _).same fun _ => .elim (.pure ⟨rfl, h.setPool ..⟩) fun _ _ => Sim.same ?_ fun _ =>
    .ite (fun _ => .pure ⟨rfl, (h.setPool ..).drop _⟩) fun _ => Sim.same ?_ fun _ =>
    (Sim.op _).same fun _ => .pure ⟨rfl, (h.setPool ..).setBlock ..⟩
  exacts [.each fun _ => .ite (fun _ => .op _) fun _ => .pure rfl, .modify fun _ _ ⟨X, e, h⟩ => ⟨X, by rw [e], h⟩]
theorem sim_openB (h : Like b k k') (cm sum) : Sim K (openB A i pid k a N cm sum) (openB A i pid k' a N cm sum) (Alike b) := by
  have e : k'.pools = k.pools := h.1 ▸ rfl
  have e' : k'.blocks = k.blocks := h.1 ▸ rfl
  unfold openB; rw [e, e']
  refine .orElse (h.setBlock ..) <| Sim.obind (Sim.oneed' _) fun P _ ⟨e, _⟩ => e ▸ Sim.obind (Sim.olift Sim.get) fun t t' ⟨X, e, _⟩ => ?_
  subst e
  refine Sim.obind (Sim.otest _) fun _ _ _ => Sim.olift <| (sim_seated ..).bind fun _ _ _ => (Sim.run _).same fun _ =>
    (Sim.modify fun _ _ ⟨X, e, h⟩ => ⟨X, by rw [e], h⟩).same fun _ => Sim.get.bind fun t t' ⟨X, e, _⟩ => ?_
  subst e
  exact .ite (fun _ => (sim_complete ..).same fun _ => (Sim.mark _).same fun _ => (Sim.op _).same fun _ => (Sim.op _).same fun _ =>
    .pure ⟨rfl, h.setBlock ..⟩) fun _ => (Sim.mark _).same fun _ => (Sim.op _).same fun _ => (Sim.op _).same fun _ => .pure ⟨rfl, h.setBlock ..⟩
theorem sim_linked (h : Like b k k') (y) {p q : Code slots Γ (Option α × Keeper slots Γ)} (s : Sim K p q (Alike b)) :
    Sim K (linked pid k a y p) (linked pid k' a y q) (Alike b) := by
  have e : k'.pools = k.pools := h.1 ▸ rfl
  unfold linked; rw [e]
  refine .elim (.pure ⟨rfl, h.setBlock ..⟩) fun P _ => .map (s.mono fun r r' c => ⟨c.1, ?_⟩)
  rw [← c.1]; dsimp only; split_ifs
  exacts [c.2.setPool .., c.2]
end Ogive.Pairs.Sym.Flat
