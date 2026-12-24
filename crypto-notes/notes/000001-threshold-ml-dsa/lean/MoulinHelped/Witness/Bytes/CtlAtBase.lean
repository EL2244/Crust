import MoulinHelped.Witness.Bytes.Spec
import MoulinHelped.Witness.OnBytes.MachKit
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora)
open MoulinHelped.ByteMove.Run (Tri kit)

def caOra (z : Ora) : z.Ans := (Ora.law z).support_nonempty.some
def caFun : (f : Fun) → f.Ans | .hash _ => fun _ => 0 | .g .. => fun _ => 0 | .prf .. => fun _ => 0
def caFirst (j : Party Tri) : Bytes := List.replicate (if j.val < 3 then 64 + 8 * 192 else 64) 0
def caReply (h : Calls Tri) (c : ℕ) : Option Bytes :=
  if (∃ y : Bytes, (⟨.inr (.abort c), (some y : Option Bytes)⟩ : Σ x : Call Tri, Reply x) ∈ h) ∨ c ∈ (logOf kit h).dead
  then none else some []
def caResp : Responder Tri := fun h x => match x with
  | .inl _ => some ()
  | .inr (.ora z) => caOra z
  | .inr (.fn f) => caFun f
  | .inr (.start j _) => some (caFirst j)
  | .inr (.reply c _ _) => caReply h c
  | .inr (.committee ..) | .inr (.outside ..) | .inr (.abort _) | .inr (.sign ..) | .inr (.hedge ..) | .inr (.refused ..) => some []

theorem ca_ends : Ends kit caResp := by
  intro h c a b
  show caReply h c = none ↔ _
  unfold caReply
  split_ifs with hc <;> simp [hc]

def caS0 : Party Tri := ⟨0, by decide⟩
def caS1 : Party Tri := ⟨1, by decide⟩
def caS2 : Party Tri := ⟨2, by decide⟩
def caAct (M : Finset (Party Tri)) : ByteBlame.CorruptReply Tri := ⟨fun _ => [], M, ⟨0, 0, 0, 0, 0⟩, [], [], 0, none, false, textSearch, ∅, false, 0⟩
theorem ca_chosen (M : Finset (Party Tri)) : chosenSigners (caAct M).key.committee [caS0, caS1, caS2] (caAct M).signers = {1, 2, 3} := by
  have h : ¬ ((caAct M).signers ⊆ [caS0, caS1, caS2].toFinset ∧ #(caAct M).signers = Tri.threshold (caAct M).key.committee) := by
    simp only [caAct, Finset.card_empty, and_iff_right (Finset.empty_subset _)]; decide
  rw [chosenSigners, if_neg h]
  rfl
def caAim : Aim := .inl (.shareModQ 0 0)
def caRule : CombinedAdversary Tri := fun _ =>
  .ask (.inr (caAct ∅)) fun _ => .ask (.inr (caAct ∅)) fun _ =>
  .ask (.inl (.inl (.restart caS0))) fun _ => .ask (.inr (caAct ∅)) fun _ =>
  .ask (.inr (caAct {caS1, caS2})) fun _ => .ret caAim

section frame
variable {G : Setup} (k : Kit G) (rule : Bool) {α β ε : Type}
def caUpd (s : Log G) (x : ByteMove G) (y : x.Reply) : Log G :=
  { s.after k (.inr x) y with
    cut := if rule then s.cut ∪ univ.filter fun j => ∃ c ∈ s.dead, Holds [c] x ∧ s.parties[c]? = some j else s.cut
    odd := s.odd || decide (Rare x y) }

theorem ca_sbind {γ δ : Type} (P : ByteBlame.Coordinator G δ) (q : δ → ByteBlame.Coordinator G γ) (m : ByteBlame.CoordRuns G) :
    (P >>= q) m = (P m).bind (fun r => q r.1 r.2) := rfl

section progs
variable {Q : Type} {Rq : Q → Type} {σ τ : Type}
theorem ca_map_ask (f : σ → τ) (x : Q) (g : Rq x → Prog Q Rq σ) : f <$> Prog.ask x g = .ask x fun y => f <$> g y := rfl
theorem ca_map_ret (f : σ → τ) (b : σ) : f <$> (Prog.ret b : Prog Q Rq σ) = .ret (f b) := rfl
theorem ca_bind_ask (x : Q) (g : Rq x → Prog Q Rq σ) (f : σ → Prog Q Rq τ) : (Prog.ask x g).bind f = .ask x fun y => (g y).bind f := rfl
theorem ca_bind_ret (b : σ) (f : σ → Prog Q Rq τ) : (Prog.ret b : Prog Q Rq σ).bind f = f b := rfl
end progs
theorem ca_ans_ask {R : Responder G} {γ : Type} (x : Call G) (f : Reply x → Prog (Call G) Reply γ) (h : Calls G) (a : γ) :
    Answered R (.ask x f) h a = Answered R (f (R h x)) (h ++ [⟨x, R h x⟩]) a := rfl
theorem ca_up_move (F : CoordinatorProg G β → Log G → Prog (Call G) Reply α) (x : ByteMove G)
    (g : x.Reply → CoordinatorProg G β) (s : Log G) :
    upToC k rule F (.ask (.inl x) g) s = .ask (.inr x) fun y => upToC k rule F (g y) (caUpd k rule s x y) := rfl
theorem ca_up_count (F : CoordinatorProg G β → Log G → Prog (Call G) Reply α) (g : ℕ → CoordinatorProg G β) (s : Log G) :
    upToC k rule F (.ask (.inr none) g) s = upToC k rule F (g s.parties.length) s := rfl
end frame

def caBranch (a : ByteBlame.CorruptReply Tri) (K n : ℕ) (p : Selector Tri) (x : ByteBlame.CorruptReply Tri) (i : Party Tri) (S : List (Party Tri)) :
    ByteBlame.Coordinator Tri (Selector Tri × List (List (Party Tri) × Finding Tri) × List Bytes) := do
  let (y, signed, r) ← ByteBlame.batch a (i :: S) i ⟨if p.failed then 4 else K, 0, 0, chosenSigners a.key.committee (i :: S) x.signers⟩ n
  let p := if signed then { p with failed := false } else p
  let (p', l, r') ← ByteBlame.lifetime a K n (y.elim p (p.note a.key.committee (i :: S)))
  pure (p', (y.map (i :: S, ·)).toList ++ l, r ++ r')
def caLife (a : ByteBlame.CorruptReply Tri) (K n : ℕ) (p : Selector Tri) (x : ByteBlame.CorruptReply Tri) :
    ByteBlame.Coordinator Tri (Selector Tri × List (List (Party Tri) × Finding Tri) × List Bytes) :=
  match p.pick a.key.committee x.search with
  | (p, some (i :: S)) => caBranch a K n p x i S
  | _ => pure (p, [], [])
theorem ca_life (a : ByteBlame.CorruptReply Tri) (K n : ℕ) (p : Selector Tri) :
    ByteBlame.lifetime a K (n + 1) p = ByteBlame.askCorrupt {} >>= caLife a K n p := by
  rw [ByteBlame.lifetime]
  congr 1
  funext x
  unfold caLife
  rcases Selector.pick a.key.committee p x.search with ⟨q, _ | _ | ⟨i, S⟩⟩
  · rfl
  · rfl
  · have w : q.widen a.key.committee (i :: S) = (i :: S, 0, 0) := by simp [Selector.widen, Tri, Witness.trio]
    dsimp only
    rw [w]
    dsimp only
    simp only [ite_self]
    unfold caBranch
    dsimp only

theorem ca_on : Tri.members 0 = univ := by rw [ByteMove.Run.tri_on]; rfl
theorem ca_least : Tri.minBatch 0 = 3 := rfl
theorem ca_spare' : (↑Tri.n - 3 : ℤ) = 0 := rfl
theorem ca_cover : textSearch.cover ([] : List (Finset (Party Tri))) 0 = some ∅ := by
  rcases h : textSearch.cover ([] : List (Finset (Party Tri))) 0 with _ | U
  · have := (textSearch.least [] _).2 h ∅ (fun e he => by simp at he)
    rw [card_empty, Nat.cast_zero] at this
    exact absurd this (lt_irrefl 0)
  · have := ((textSearch.least [] _).1 U h).2
    have : #U = 0 := by omega
    rw [card_eq_zero.1 this]
theorem ca_sort : (univ : Finset (Party Tri)).sort (· ≤ ·) = [caS0, caS1, caS2] := Fin.sort_univ 3
theorem ca_pick : ∃ M, ({} : Selector Tri).pick 0 textSearch = ({ matched := M, allowed := [caS0, caS1, caS2] }, some [caS0, caS1, caS2]) := by
  have : (({} : Selector Tri).pick 0 textSearch).2 = some [caS0, caS1, caS2] ∧
      ∃ M, (({} : Selector Tri).pick 0 textSearch).1 = { matched := M, allowed := [caS0, caS1, caS2] } := by
    simp [Selector.pick, leave, among, apart, Option.filter, ca_on, ca_spare', ca_cover, ca_sort, ca_least]
  obtain ⟨h2, M, h1⟩ := this
  exact ⟨M, Prod.ext h1 h2⟩

theorem ca_life_pick (a x : ByteBlame.CorruptReply Tri) (K n : ℕ) (ha : a.key.committee = 0) (hx : x.search = textSearch) :
    ∃ M, caLife a K n {} x = caBranch a K n { matched := M, allowed := [caS0, caS1, caS2] } x caS0 [caS1, caS2] := by
  obtain ⟨M, hM⟩ := ca_pick
  exact ⟨M, by unfold caLife; rw [ha, hx, hM]⟩

def caHubMap (y : (KeyInfo × Selector Tri × List (List (Party Tri) × Finding Tri) × List Bytes) × ByteBlame.CoordRuns Tri) :
    Account Tri × List ℕ := (((y.1.1, y.1.2.1, y.1.2.2.1, y.2.2), y.1.2.2.2), y.2.1)
def caK (a : ByteBlame.CorruptReply Tri) : ℕ := if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4
theorem ca_hub : coordinator (G := Tri) 1 = .ask (.inr (some (([], ∅), {}))) fun a =>
    caHubMap <$> ((ByteBlame.lifetime a (caK a) 1 {} >>= fun r => pure (a.key, r)) ([], ∅)) := rfl

abbrev caUp (a : ByteBlame.CorruptReply Tri) (s : Log Tri) : ByteBlame.CorruptReply Tri := { a with mute := a.mute ∪ s.cut }
theorem ca_two_eq (rule refuse : Bool) (a₀ a₁ : ByteBlame.CorruptReply Tri) (g : Option (Question Tri) → Prog (Play Tri) Play.Reply Aim) :
    meetC kit rule refuse (.ask (.inr a₀) fun _ => .ask (.inr a₁) g) (coordinator 1) {} =
      upToC kit rule (fun h s => meetC kit rule refuse (g (asked h)) h s)
        (caHubMap <$> ((caLife (caUp a₀ {}) (caK (caUp a₀ {})) 0 {} (caUp a₁ {}) >>= fun r => pure ((caUp a₀ {}).key, r)) ([], ∅))) {} := by
  rw [ca_hub]
  simp only [ca_life]
  rfl
end MoulinHelped.OnBytes.Witness
