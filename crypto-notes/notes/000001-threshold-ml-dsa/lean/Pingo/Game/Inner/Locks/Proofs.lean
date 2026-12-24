import Pingo.Game.Inner.Locks.Frame
import Pingo.Game.Inner.Locks.Zero
import Pingo.Game.Inner.Ledger.Legal

/-! # Pingo: the proof of an honest signer has the check value zero

In stage 9 a proof is sent only if its entries meet all equations. `Proofs` ties the ledger to the values and vectors that the state
holds, and it is kept by each allowed call. -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

section Defs
variable (C : Finset (Party Γ)) (part : Parts Γ) (l : Ledger Γ) (s : St Γ)
/-- The masked `κ` is that of the part. -/
def Masked (pid : Dig) (n j : Place Γ) (κ : Fin 128 → ℤ) : Prop := ∃ L, l.layout pid = some L ∧
  κ = fun t => (part (L.S j) (L.team n)).kappa t + value (without j (piecesAt (s.at C L) L (.kappa pid n (L.S j) t)))
/-- The state holds true values behind the masked entries. -/
def Backs (ct : Dig) (j : Place Γ) (k : Serial) (z : Salt × (Leaf → ℤ) × (Later → ℤ)) : Prop :=
  ∃ pid b L w c o val, l.place ct = some (pid, b, L) ∧ l.twist pid b k j = some w ∧ l.scored pid b k j = some (c, o) ∧
    s.vals ct j = some (publicOf c w o, val) ∧ Holds Γ.row (publicOf c w o) val ∧ val.kappa = (part (L.S j) (L.team b)).kappa ∧
    let r := masks j (masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)
    val.sums = r.sums ∧ (val.masked r).leaf = z.2.1 ∧ (val.masked r).later = z.2.2
/-- The pairs of a folding follow these values. -/
def Folds (ct : Dig) (j : Place Γ) : Prop := (l.weighed ct j = none → l.folded ct j = []) ∧ ∀ w a, l.weighed ct j = some (w, a) →
  ∃ pid b L k z y val, l.place ct = some (pid, b, L) ∧ l.proved ct j = some (k, z) ∧ s.vals ct j = some (y, val) ∧
    let μ := foldMask (s.at C L) L ct k j; let g := claim (Γ := Γ) y (val.map Int.cast) (μ none) w
    a = Folding.sent (2 ^ 8) g.X g.Y (levels μ 0) ∧ Follows g (levels μ) (l.folded ct j) (s.vecs ct j)
structure Proofs : Prop where
  kappa : ∀ pid n j κ, ⟨.kappa pid n j, κ⟩ ∈ l → Masked C part l s pid n j κ
  proved : ∀ ct j k z, l.proved ct j = some (k, z) → Backs C part l s ct j k z
  folds : ∀ ct j, Folds C l s ct j
end Defs

variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s s' : St Γ} {x : Inner Γ} {a : x.Ans}
  {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}
theorem Proofs.nil (s : St Γ) : Proofs C part [] s := ⟨nofun, nofun, fun _ _ => ⟨fun _ => rfl, nofun⟩⟩

theorem Proofs.zero (h : Proofs C part l s) {pid b L ct k j c} {y : Item Γ} (e : l.place ct = some (pid, b, L))
    (own : l.Own pid b ct k j y) (hp : y.p = j) (hn : y.name = ⟨pid, b, L.S j, ct, k, c⟩) : y.delta (s.at C L) L = 0 := by
  obtain ⟨⟨w, o, tw, sc, pub⟩, ka, pr, we, fo⟩ := own
  obtain ⟨L₁, e₁, hκ⟩ := h.kappa _ _ _ _ (Ledger.got_mem ka)
  cases e₁.symm.trans (Ledger.place_layout e)
  obtain ⟨_, _, _, w', c', o', val, e₂, tw', sc', va, ho, vk, vs, vl, vr⟩ := h.proved _ _ _ _ pr
  cases e.symm.trans e₂; cases tw.symm.trans tw'; cases sc.symm.trans sc'
  obtain ⟨_, _, _, k', z, P, val', e₃, pr', va', first, fol⟩ := (h.folds ct j).2 _ _ we
  cases e.symm.trans e₃; cases pr.symm.trans pr'; cases va.symm.trans va'
  rw [← pub] at ho first fol
  have m : masksAt (s.at C L) L y.name y.p = masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j := by rw [hn, hp]; rfl
  have f : ∀ m, value (without y.p (foldsAt (s.at C L) L y.name m)) = foldMask (s.at C L) L ct k j m := fun m => by
    rw [hn, hp]; rfl
  have sent : (⟨y.κ, y.π.leaf, y.π.later⟩ : Sent) = val.masked (masks j (masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)) := by
    refine Sent.ext ?_ vl.symm vr.symm
    rw [hκ, team_turnOf, ← vk]; rfl
  have vals : y.values (s.at C L) L = val := by rw [Item.values, m, sent, hp, undone _ _ _ _ val vs]
  rw [fo] at fol
  simp only [Item.delta, Item.check, vals, f]
  exact fol.zero (claim_holds ho _ _) first y.coins.γ

theorem Proofs.step (h : Proofs C part l s) (u : l.Allows C T pick x) (e : s'.at C = s.at C)
    (hv : ∀ ct j, l.proved ct j ≠ none → s'.vals ct j = s.vals ct j)
    (hk : ∀ pid n j κ, (⟨.kappa pid n j, κ⟩ : Σ x : Inner Γ, x.Ans) = ⟨x, a⟩ → Masked C part l s pid n j κ)
    (hp : ∀ ct j, Ledger.proved (⟨x, a⟩ :: l) ct j = l.proved ct j ∨
      ∀ k z, Ledger.proved (⟨x, a⟩ :: l) ct j = some (k, z) → Backs C part l s' ct j k z)
    (hw : ∀ ct j, (Ledger.weighed (⟨x, a⟩ :: l) ct j = l.weighed ct j ∧ Ledger.folded (⟨x, a⟩ :: l) ct j = l.folded ct j ∧
      s'.vecs ct j = s.vecs ct j) ∨ Folds C (⟨x, a⟩ :: l) s' ct j) : Proofs C part (⟨x, a⟩ :: l) s' := by
  refine ⟨fun pid n j κ m => ?_, fun ct j k z m => ?_, fun ct j => (hw ct j).elim (fun ⟨p, q, r⟩ => ?_) id⟩
  · obtain ⟨L, p, q⟩ := (List.mem_cons.1 m).elim (hk _ _ _ _) (h.kappa _ _ _ _)
    exact ⟨L, u.layout p, e ▸ q⟩
  · have : Backs C part l s' ct j k z := (hp ct j).elim (fun p => by
      rw [p] at m
      obtain ⟨pid, b, L, w, c, o, val, p₁, p₂, p₃, p₄, p₅⟩ := h.proved _ _ _ _ m
      exact ⟨pid, b, L, w, c, o, val, p₁, p₂, p₃, (hv ct j (by simp [m])).trans p₄, e ▸ p₅⟩) fun p => p k z m
    obtain ⟨pid, b, L, w, c, o, val, p₁, p₂, p₃, p₄⟩ := this
    exact ⟨pid, b, L, w, c, o, val, u.place p₁, u.twist p₂, u.scored p₃, p₄⟩
  · refine ⟨fun n => q.trans ((h.folds ct j).1 (p ▸ n)), fun w a' n => ?_⟩
    obtain ⟨pid, b, L, k, z, y, val, p₁, p₂, p₃, p₄⟩ := (h.folds ct j).2 w a' (p ▸ n)
    exact ⟨pid, b, L, k, z, y, val, u.place p₁, u.proved p₂, (hv ct j (by simp [p₂])).trans p₃, by rwa [e, q, r]⟩

theorem Proofs.keeps_prove (h : Proofs C part l s) {ct k j} (u : l.Allows C T pick (.prove ct k j)) :
    Ends (fun r => Proofs C part (⟨.prove ct k j, r.1⟩ :: l) r.2) (proves C key part 9 l ct k j s) := by
  have np : l.proved ct j = none := Ledger.proved_eq_none.2 fun k v m => u.1 k ⟨_, m⟩
  have nothing : ∀ s' : St Γ, s'.at C = s.at C → s'.vals = s.vals → s'.vecs = s.vecs → Proofs C part (⟨.prove ct k j, none⟩ :: l) s' :=
    fun s' a b c => h.step u a (fun _ _ _ => by rw [b]) nofun (fun _ _ => .inl rfl) fun _ _ => .inl ⟨rfl, rfl, by rw [c]⟩
  simp only [proves, Nat.reduceLT, if_false, if_true]
  refine .elim (fun _ => nothing _ rfl rfl rfl) fun ⟨pid, b, L, a, w, c, o⟩ e => .seq _ fun salt => .seq _ fun ⟨x, ϱ⟩ => .pure ?_
  obtain ⟨pl, tw, sc⟩ : l.place ct = some (pid, b, L) ∧ l.twist pid b k j = some w ∧ l.scored pid b k j = some (c, o) := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨_, _, _⟩, p₁, _, -, _, p₂, _, p₃, rfl, rfl, rfl, -, rfl, rfl⟩ := e
    exact ⟨p₁, p₂, p₃⟩
  dsimp only
  generalize hz : Squares.Secrets.entries _ _ _ = z
  split_ifs with q
  · exact nothing _ rfl rfl rfl
  obtain ⟨val, rfl, ho, -⟩ := not_not.1 (mt (And.intro (by norm_num)) q)
  dsimp only [Option.elim]
  split_ifs with len
  swap
  · exact nothing _ rfl rfl rfl
  have fill : val.kappa = (part (L.S j) (L.team b)).kappa ∧
      val.sums = (masks j (masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)).sums := by
    rw [Squares.Secrets.entries] at hz
    split_ifs at hz
    cases hz
    exact ⟨rfl, rfl⟩
  refine h.step u rfl (fun c' j' n => if_neg fun q => ?_) nofun (fun c' j' => ?_) fun _ _ => .inl ⟨rfl, rfl, rfl⟩
  · cases q; exact n np
  by_cases q : (ct, j) = (c', j')
  · cases q
    refine .inr fun k' z m => ?_
    rw [Ledger.proved_hit, if_pos rfl] at m
    cases m
    exact ⟨pid, b, L, w, c, o, val, pl, tw, sc, if_pos rfl, ho, fill.1, fill.2, rfl, rfl⟩
  · exact .inl (Ledger.proved_other q)

theorem Proofs.keeps_weights (h : Proofs C part l s) {ct j w} (u : l.Allows C T pick (.weights ct j w)) :
    Ends (fun r => Proofs C part (⟨.weights ct j w, r.1⟩ :: l) r.2) (base C key part l (.weights ct j w) s) := by
  obtain ⟨⟨k, z⟩, pr⟩ := Option.ne_none_iff_exists'.1 u.1
  obtain ⟨pid, b, L, w', c, o, val, pl, -, -, va, -⟩ := h.proved _ _ _ _ pr
  simp only [base, truth, layoutFor, pl, pr, va, Option.map_some, Option.elim_some, Option.bind_some, Option.bind_eq_bind,
    Option.pure_def]
  refine .map (.pure (h.step u rfl (fun _ _ _ => rfl) nofun (fun _ _ => .inl rfl) fun c' j' => ?_))
  by_cases q : (ct, j) = (c', j')
  · cases q
    refine .inr ⟨fun n => by simp at n, fun w' a n => ?_⟩
    rw [Ledger.weighed_hit, if_pos rfl] at n
    cases n
    refine ⟨pid, b, L, k, z, _, val, u.place pl, u.proved pr, va, rfl, ?_⟩
    rw [Ledger.folded_skip _ _ (by simp), (h.folds ct j).1 u.2]
    dsimp only
    rw [if_pos rfl]
    exact .nil _ _
  · exact .inl ⟨by rw [Ledger.weighed_hit, if_neg q], rfl, if_neg (Ne.symm q)⟩

theorem Proofs.keeps_coin (h : Proofs C part l s) {ct j v} (u : l.Allows C T pick (.coin ct j v)) :
    Ends (fun r => Proofs C part (⟨.coin ct j v, r.1⟩ :: l) r.2) (base C key part l (.coin ct j v) s) := by
  obtain ⟨⟨w, a⟩, we⟩ := Option.ne_none_iff_exists'.1 u.1
  obtain ⟨pid, b, L, k, z, y, val, pl, pr, va, first, fol⟩ := (h.folds ct j).2 _ _ we
  simp only [base, truth, layoutFor, pl, pr, Option.map_some, Option.elim_some, Option.bind_some]
  refine .map (.pure (h.step u rfl (fun _ _ _ => rfl) nofun (fun _ _ => .inl rfl) fun c' j' => ?_))
  by_cases q : (ct, j) = (c', j')
  · cases q
    refine .inr ⟨fun n => (u.1 n).elim, fun w' a' n => ?_⟩
    cases we.symm.trans n
    refine ⟨pid, b, L, k, z, y, val, u.place pl, u.proved pr, va, first, ?_⟩
    rw [Ledger.folded_hit, if_pos rfl]
    dsimp only
    rw [if_pos rfl]
    exact fol.snoc v
  · exact .inl ⟨rfl, by rw [Ledger.folded_hit, if_neg q], if_neg (Ne.symm q)⟩

theorem Proofs.keeps (h : Proofs C part l s) (u : l.Allows C T pick x) :
    Ends (fun r => Proofs C part (⟨x, r.1⟩ :: l) r.2) (stage C key part 9 l x s) := by
  have f := frame C key part l x s
  cases x
  case prove => exact h.keeps_prove (key := key) u
  case weights => exact h.keeps_weights u
  case coin => exact h.keeps_coin u
  case kappa pid n j =>
    obtain ⟨L, e, -⟩ := u.2
    simp only [stage, base, truth, Nat.reduceLT, if_true, layoutFor, Option.mem_def.1 e, Option.elim_some]
    refine .map (.pure (h.step u rfl (fun _ _ _ => rfl) (fun _ _ _ _ q => ?_) (fun _ _ => .inl rfl) fun _ _ => .inl ⟨rfl, rfl, rfl⟩))
    cases q; exact ⟨L, e, rfl⟩
  all_goals
    exact f.mono fun r f => h.step u (f.at C) (fun _ _ _ => by rw [f.vals nofun]) nofun (fun _ _ => .inl rfl) fun _ _ =>
      .inl ⟨rfl, rfl, by rw [f.vecs nofun nofun]⟩
end Pingo.Game.Locks
