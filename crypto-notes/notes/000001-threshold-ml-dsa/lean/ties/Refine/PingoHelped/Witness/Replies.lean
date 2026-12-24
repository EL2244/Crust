import Refine.PingoHelped.Witness.Chain
import Refine.PingoHelped.Proof.Steps
import Refine.Pingo.Witness.Replies
/-! # The premises on a signer can be met, and its calls reply up to the last one -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)

theorem admits {Γ : Family} {K : Signer Γ} {V n : ℕ} (h : V < 2 ^ n) (hn : ∀ i < n, if K.free then i < Γ.row.N else i ∈ K.signers)
    (c : ((List.range 64).filter V.testBit).length = K.approvers) : K.Admits V :=
  ⟨fun i hi => hn i (by
    by_contra k
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi; cases hi), c⟩

/-- The premise on the key and the premises on the calls outside hold together, on a key that names its active set, and the steps reply
on one line of requests at a helper and at an approver. -/
theorem together (hw : Words64) : ∃ (_ : glaze_helped.Ext) (Γ : Family) (key : glaze_helped.key.Key) (K : Signer Γ) (O : Outside) (live : _),
    IsKey key K ∧ Meets key O live ∧ K.named ∧ ∀ a seed, Line K O a (.replicate 64 0) seed := by
  let _ := calls
  obtain ⟨key, σ, h, s, -, -, -, -, -, idle⟩ := exists_key (Γ := triangle) hw triangle_row (fun _ => rfl) (.refl (Fin 5)) (4 : Fin 5) false 3
    (by norm_num) .Triangle nofun sides public₁ (.new _)
  obtain ⟨O, live, m⟩ := meets_idle hw h s idle
  obtain ⟨e₀, out, e, r, dg, a1, a2, a3, a4, a5⟩ := passes hw h.parts m.toMeetsRest.toMeetsEngine
  generalize hK : signer (Γ := triangle) (.refl (Fin 5)) (4 : Fin 5) σ false 3 = K at h
  have k0 : K.signers = List.range 5 := by
    subst hK; exact List.filter_eq_self.2 fun i hi => decide_eq_true ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ : K.kid = .replicate 64 0 ∧ K.active = [0, 1, 2] ∧ K.j.val = 4 ∧ K.party K.j = 4 ∧ K.named ∧ K.online ∧
      K.free = false ∧ K.approvers = 3 := by subst hK; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have first (l) (h : label l ≠ []) (p k) (hk : 0 + k ≤ 136) : read (stream cshake l p) 0 k = le k (block l p) := by
    rw [read_block l h p 0 k hk, pow_zero, Nat.div_one]
  have p : pidOf K (.replicate 64 0) = le 64 pid₁ := by
    rw [pidOf, Signer.request, k0, k1, k2, k3, poolName, Glaze.digest, first _ (by decide) _ _ (by norm_num),
      first _ (by decide) _ _ (by norm_num), pid₁, show 32 * 4 = 128 from rfl, show 32 * (triangle.row.T - 1 - 4) = 0 from rfl,
      show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  have off : ¬ K.Active 0 K.j := by
    rintro ⟨⟨a, ha⟩, e⟩
    have ha : a < 3 := ha
    have : (K.turn 0 % 5 + a) % 5 = K.j.val := congrArg Fin.val e
    rw [Signer.turn, Nat.zero_mod, k3] at this; omega
  refine ⟨calls, triangle, key, K, O, live, h, m, k5, fun a => line h.group.row.1 off (p ▸ a1) a2 a3 a4 a5 k6 a (if a then 19 else 7)
    (by split <;> norm_num) ⟨admits (n := 5) (by split <;> norm_num) (fun i hi => ?_) ?_, ?_⟩⟩
  · rw [k7, k0]; simpa using hi
  · rw [k8]; cases a <;> decide
  · rw [k4]; cases a <;> decide

theorem gave {α : Type} {R : α → Bytes → Prop} {x : Result (core.result.Result α Abort × glaze_helped.session.Pool)} {m y s}
    {St : glaze_helped.session.Pool → Stage → Prop} (h : Runs x m fun r y => Res R r.1 y.1 ∧ St r.2 y.2) (e : m = some (.ok y, s)) :
    ∃ v p, x = ok (.Ok v, p) ∧ R v y ∧ St p s := by
  subst e
  obtain ⟨⟨r, p⟩, e, h1, h2⟩ := spec_imp_exists h
  cases r with
  | Ok v => exact ⟨v, p, e, h1, h2⟩
  | Err _ => exact h1.elim

/-- An approval of the empty message for the description, key, set and party of a key. -/
def approval (k : glaze_helped.key.Key) : glaze_helped.session.Approval := ⟨k.group.val.did, k.group.val.kid, k.set, k.order.val[k.place.val]!, .new _, .new _⟩
theorem approval_for {Γ : Family} {k} {K : Signer Γ} (h : IsKey k K) :
    K.For (bytes (approval k).kid.val) (nats (approval k).set.val) (approval k).party.val := by
  obtain ⟨l, g⟩ := get_of_map h.set.2.2.1
  have := K.j.isLt
  refine ⟨h.group.names.1, h.set.1, ?_⟩
  show (k.order.val[k.place.val]!).val = _
  rw [h.set.2.2.2, getElem!_pos _ _ (by omega)]
  exact g K.j _

/-- Under these premises the calls Name, Start, Coins in each round of the engine, Roots, Toss, Ready and Reveal of the code, at a
helper and at an approver, reply in turn on some requests, and then Answer, with a reply that is not empty, if the rotations of this
pool end and are not void. -/
theorem replies (hw : Words64) : ∃ (_ : glaze_helped.Ext) (Γ : Family) (key : alloc.sync.Arc glaze_helped.key.Key) (K : Signer Γ) (O : Outside) (live : _),
    IsKey key.val K ∧ Meets key.val O live ∧ K.named ∧ ∃ fresh, ∀ (approves : Bool) seed,
      ∃ (r₀ r₁ r₂ r₃ r₄ r₅ : Slice U8) (a : glaze_helped.session.Approval) (p₀ p₁ p p₂ p₃ p₄ p₅ : glaze_helped.session.Pool) (y₀ y₁ y₂ y₃ y₅ : alloc.vec.Vec U8),
        glaze_helped.session.Pool.name key r₀ ⟨1#usize, 1#usize⟩ fresh = ok (.Ok (p₀, y₀)) ∧ glaze_helped.session.Pool.start p₀ r₁ = ok (.Ok y₁, p₁) ∧
        Relation.ReflTransGen (fun a b => ∃ x y, glaze_helped.session.Pool.coins a x = ok (.Ok y, b)) p₁ p ∧
        glaze_helped.session.Pool.roots p r₂ seed = ok (.Ok y₂, p₂) ∧ glaze_helped.session.Pool.toss p₂ r₃ = ok (.Ok y₃, p₃) ∧
        glaze_helped.session.Pool.ready p₃ r₄ = ok (.Ok (), p₄) ∧
        (if approves then glaze_helped.session.Pool.approve p₄ r₅ a else glaze_helped.session.Pool.help p₄ r₅) = ok (.Ok y₅, p₅) ∧
        ∃ x y, p₅.stage = .Ready x y ∧ (Turns K.toSigner O (bytes y.tr.val) →
          ∃ r₆ y₆ p₆, glaze_helped.session.Pool.answer p₅ r₆ = ok (.Ok y₆, p₆) ∧ y₆.val ≠ []) := by
  obtain ⟨X, Γ, key, K, O, live, hk, hm, hn, h⟩ := together hw
  obtain ⟨fresh, hf⟩ : ∃ fresh : Std.Array U8 64#usize, bytes fresh.val = .replicate 64 0 :=
    ⟨zeros _, by rw [zeros, Array.repeat_val, bytes, List.map_replicate]; rfl⟩
  refine ⟨X, Γ, ⟨key⟩, K, O, live, hk, hm, hn, fresh, fun a seed => ?_⟩
  have C : Ctx key { K with blocks := 1, size := 1 } O live := ⟨Pingo.laws hw, hw, ⟨⟨hk.group.row, hk.group.plan, hk.group.engine, hk.group.names⟩,
    hk.set, hk.seeds, hk.pairs, hk.turns⟩,
    ⟨hm.toMeetsRest, hm.fix, hm.latent, hm.nonce⟩, Nat.one_pos, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨r₀, r₁, r₂, r₃, r₄, r₅, y₀, y₁, y₂, y₃, y₄, y₅, t, s₀, s₁, s, s₂, s₃, s₄, s₅, len, e₀, e₁, e, e₂, e₃, e₄, e₅, u, tr, m, rfl, last⟩ :=
    hf ▸ h a (bytes seed.val)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at len
  obtain ⟨l₀, l₁, l₂, l₃, l₄, l₅⟩ := len
  obtain ⟨x₀, rfl⟩ := slice_of _ l₀; obtain ⟨x₁, rfl⟩ := slice_of _ l₁; obtain ⟨x₂, rfl⟩ := slice_of _ l₂
  obtain ⟨x₃, rfl⟩ := slice_of _ l₃; obtain ⟨x₄, rfl⟩ := slice_of _ l₄; obtain ⟨x₅, rfl⟩ := slice_of _ l₅
  have a₀ := name_step (Pingo.laws hw) hw ⟨key⟩ hk O live x₀ ⟨1#usize, 1#usize⟩ fresh
  rw [show (K.opens ((1#usize).val, (1#usize).val) (bytes fresh.val) (bytes x₀.val)).run = _ from e₀] at a₀
  obtain ⟨r, c₀, q₀⟩ := spec_imp_exists a₀
  rcases r with ⟨p₀, v₀⟩ | _
  swap
  · exact q₀.elim
  obtain ⟨v₁, p₁, c₁, -, q₁⟩ := gave (start_step C q₀.2.2 x₁) e₁
  obtain ⟨p, c, q⟩ : ∃ p, Relation.ReflTransGen (fun a b => ∃ x y, glaze_helped.session.Pool.coins a x = ok (.Ok y, b)) p₁ p ∧
      Stands { K with blocks := 1, size := 1 } O live key p s := by
    clear e₂
    induction e with
    | refl => exact ⟨p₁, .refl, q₁⟩
    | tail _ g ih =>
      obtain ⟨a, c, q⟩ := ih
      obtain ⟨r, y, l, g⟩ := g
      obtain ⟨x, rfl⟩ := slice_of _ l
      obtain ⟨v, b, c', -, q'⟩ := gave (coins_step C q x) g
      exact ⟨b, c.tail ⟨x, v, c'⟩, q'⟩
  obtain ⟨v₂, p₂, c₂, -, q₂⟩ := gave (roots_step C q x₂ seed) e₂
  obtain ⟨v₃, p₃, c₃, -, q₃⟩ := gave (toss_step C q₂ x₃) e₃
  obtain ⟨_, p₄, c₄, -, q₄⟩ := gave (ready_step C q₃ x₄) e₄
  obtain ⟨v₅, p₅, c₅, q₅⟩ : ∃ v p, (if a then glaze_helped.session.Pool.approve p₄ x₅ (approval key) else glaze_helped.session.Pool.help p₄ x₅) =
      ok (.Ok v, p) ∧ Stands { K with blocks := 1, size := 1 } O live key p (.ready u tr m) := by
    cases a
    · obtain ⟨v, p, c, -, q⟩ := gave (help_step C q₄ x₅) e₅
      exact ⟨v, p, c, q⟩
    · obtain ⟨v, p, c, -, q⟩ := gave (approve_step C q₄ x₅ (approval key)) (by
        rw [Refine.Pingo.described, if_pos (show bytes (approval key).did.val = bytes key.group.val.did.val from rfl), Signer.approve,
          if_pos (approval_for C.isKey)]; exact e₅)
      exact ⟨v, p, c, q⟩
  refine ⟨x₀, x₁, x₂, x₃, x₄, x₅, approval key, p₀, p₁, p, p₂, p₃, p₄, p₅, v₀, v₁, v₂, v₃, v₅, c₀, c₁, c, c₂, c₃, c₄, c₅, ?_⟩
  have g := q₅.2.2
  generalize p₅.stage = σ at g
  cases σ <;> first | exact g.elim | skip
  refine ⟨_, _, rfl, fun ht => ?_⟩
  obtain ⟨r₆, y₆, s₆, l₆, e₆, ne⟩ := last (g.2.1 ▸ ht)
  obtain ⟨x₆, rfl⟩ := slice_of _ l₆
  obtain ⟨v₆, p₆, c₆, b₆, -⟩ := gave (answer_step C q₅ x₆) e₆
  exact ⟨x₆, v₆, p₆, c₆, fun e => ne (by rw [← b₆, e]; rfl)⟩

end Refine.PingoHelped.Witness
