import Block.Lists.Proof.Marked
import Moulin.Proof.Gauss.Core.SisKeep
import Moulin.Proof.Gauss.Core.BuiltLeaf
/-! # The signer's steps read no coin but at a block, and a kept key stays -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Function BlockSigner
open IdealSigner (Oracle Output Fresh)
open Common.Hop (fixed_map on_le avg_le_avg)
open Shared.Gauss.Core (leaves_ite leaves_any' support_fixed)
attribute [local irreducible] BlockSigner.pick digest
variable (F : Form) (D : KeySet) (R : Rule) (C : Caps)

def wc (u : Whole) (cs : List (Name × Signs)) : Whole := (u.1, { u.2.1 with coins := cs }, u.2.2)
theorem answer_coins (s) (x : BlockSigner.Call) (σ : State) (cs) (a : ∀ no, x ≠ .coin no)
    (b : ∀ no f v, x = .block no f v → cs.lookup no = σ.coins.lookup no) :
    answer D R C s x { σ with coins := cs } = (fun y => (y.1, { y.2 with coins := cs })) <$> answer D R C s x σ := by
  have e1 (n) : State.Starts { σ with coins := cs } C n = σ.Starts C n := rfl
  have e2 (no) : State.Makes { σ with coins := cs } D C no = σ.Makes D C no := rfl
  have e3 (no j) : State.attempt { σ with coins := cs } no j = σ.attempt no j := rfl
  rcases x with z | _ | _ | _ | _ | _ | ⟨no, f, v⟩ | ⟨no, j, _⟩ | ⟨no, j, _⟩ | ⟨no, j⟩ <;> simp only [answer, e1, e2, e3]
  · rfl
  · split_ifs <;> rfl
  · split <;> rfl
  · split <;> rfl
  · split <;> rfl
  · exact (a _ rfl).elim
  · rw [b _ _ _ rfl]
    rcases σ.coins.lookup no with _ | p
    · rfl
    · dsimp only; split_ifs <;> rfl
  · generalize σ.attempt no j = τ
    obtain ⟨_, _, _ | ⟨pk, t⟩, _, _, _, _⟩ := σ <;> rcases τ with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩ <;> try rfl
    dsimp only; split_ifs
    · simp only [_root_.map_bind, map_pure]; rfl
    · rfl
  · rcases σ.attempt no j with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩ <;> rfl
  · rcases σ.attempt no j with _ | ⟨_, _, _, _, _, _, _ | _ | ⟨_ | _, _, _⟩ | _⟩ <;> try rfl
    dsimp only; split_ifs <;> rfl
theorem sig_coins (h) (x : BlockSigner.Call) (u : Whole) (cs) (a : ∀ no, x ≠ .coin no)
    (b : ∀ no f v, x = .block no f v → cs.lookup no = u.2.1.coins.lookup no) :
    sig D C R h x (wc u cs) = (sig D C R h x u).map fun r => (r.1, wc r.2 cs) := by
  rw [sig, sig, PMF.map_comp]
  exact (congrArg (fun p => (fixed h p).map _) (answer_coins D R C u.1 x u.2.1 cs a b)).trans (by rw [fixed_map, PMF.map_comp]; rfl)
theorem make_mid (g : Table) (w k x f a u W Φ) : mean (fixed g (mid D C R w (.make k x f a) (u, W))) Φ = mean (fixed g (peek W x)) fun p =>
    mean (sig D C R (fun z => g (.inl z)) (.block (nameOf k x) f a) (wc u [(nameOf k x, p)])) fun r => Φ (r.1, r.2, W) := by
  simp only [mid, Hop.fixed_bind, mean_bind, fixed_map, mean_map]
  exact congrArg _ (funext fun p => congrArg (mean · _) (fixed_signer ..))
def Keyed (τ : Toss) (σ : State) : Prop := τ.kept → σ.key.isSome ∧ σ.published
theorem answer_keyed (s) (x : BlockSigner.Call) {τ σ} (h : Keyed τ σ) : Leaves (fun y => Keyed (noted τ x y.1) y.2) (answer D R C s x σ) := by
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [answer]
  · exact fun _ => h
  · exact leaves_ite (fun _ _ => h) fun _ => h
  · split; exacts [fun _ => h, h]
  · split; exacts [fun _ _ => h, h]
  · split
    · rename_i p
      refine fun _ _ k => k.elim (fun k => by rw [(h k).2] at p; cases p) fun ⟨y, e, k⟩ => ?_
      cases e; exact ⟨by dsimp only; rw [if_pos k]; rfl, rfl⟩
    · exact fun k => h (k.elim id fun ⟨_, e, _⟩ => nomatch e)
  · exact leaves_ite (fun _ _ => h) fun _ => h
  · split; exacts [leaves_ite (fun _ _ _ => h) fun _ => h, h]
  · split
    · refine leaves_ite (fun _ => leaves_any' _ fun _ => ?_) fun _ => h
      exact leaves_any' _ fun _ => h
    · exact h
  · split <;> exact h
  · split
    · split_ifs <;> exact h
    · exact h
theorem sig_keyed (g) (x : BlockSigner.Call) {τ} {u : Whole} (h : Keyed τ u.2.1) :
    ∀ r ∈ (sig D C R g x u).support, Keyed (noted τ x r.1) r.2.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact support_fixed g (answer_keyed D R C u.1 x h) y hy
theorem sig_coin (g) (no) (u : Whole) (h : u.2.1.Draws D C no) :
    sig D C R g (.coin no) u = (unif Signs).map fun p => (some p, wc u (u.2.1.coins ++ [(no, p)])) := by
  rw [sig, answer, if_pos h]; exact PMF.map_comp ..
def booked (x : BlockSigner.Call) (u : Whole) : Prog Oracle Oracle.Answer (x.Reply × Whole) :=
  (fun y => (y.1, u.1, y.2, u.2.2.note y.2.log.head? x y.1)) <$> answer D R C u.1 x u.2.1
def begin : Prog Oracle Oracle.Answer (Unit × Whole) := (fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key
theorem booked_le (new) (B : BlockSigner.Adversary) :
    (Game.on Oracle.law begin (booked D R C) (judged F new)).chance B ≤ (F.game D R C new).chance B := by
  cases F
  swap; · exact le_rfl
  refine on_le Oracle.law (fun _ (u : Whole) (σ : Pair × State) => σ = (u.1, u.2.1)) (fun g Φ Φ' H => ?_) (fun g x u _ Φ Φ' r H => ?_)
    (fun g o u _ r => r ▸ le_rfl) B
  · rw [begin, fixed_key, fixed_key]; exact mean_mono _ fun s _ => H _ _ _ rfl
  · subst r
    simp only [booked, fixed_map, Hop.avg_eq_mean, mean_map]
    exact mean_mono _ fun y _ => H _ _ _ rfl
theorem nameOf_inj {k k' x x'} (h : nameOf k x = nameOf k' x') : k = k' ∧ x = x' := by
  obtain ⟨a, b⟩ := Prod.mk.inj h
  obtain ⟨c, d⟩ := Nat.pair_eq_pair.1 a
  exact ⟨b, Prod.ext c (ZMod.val_injective _ d)⟩
end BlockLists
