import Refine.Pingo.Witness.Chain
import Refine.Pingo.Proof.Steps
/-! # The premises on a signer can be met, and its calls reply up to the last one -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Witness

/-- The premise on the key and the premises on the calls outside hold together, and the steps reply on one line of requests. -/
theorem together (hw : Words64) : ∃ (_ : Ext) (Γ : Family) (key : key.Key) (K : Signer Γ) (O : Outside) (live : _),
    IsKey key K ∧ Meets key K O live ∧ ∀ seed, Line K O (.replicate 64 0) seed := by
  obtain ⟨key', K, h', idle, none, k1, k2, k3⟩ := exists_key hw
  obtain ⟨x, T, ρ, -, hρ⟩ := exists_fit hw key' h'.row.1 key'.group.val.public.tr
  have h := key_fit h' x T
  obtain ⟨c, hc⟩ := exists_core hw h
  have m := meets hw _ K h.row.1 hc hρ ⟨0, 0, 0, 0⟩ rows₀ fun t ht => nomatch none _ ht
  obtain ⟨e₀, out, e, r, dg, a1, a2, a3, a4, a5⟩ := passes hw h (@MeetsRest.toMeetsEngine world _ _ _ (@Meets.toMeetsRest _ world _ _ _ _ m))
  have first (l) (h : label l ≠ []) (p k) (hk : 0 + k ≤ 136) : read (stream cshake l p) 0 k = le k (block l p) := by
    rw [read_block l h p 0 k hk, pow_zero, Nat.div_one]
  have p : pidOf K (.replicate 64 0) = le 64 pid₀ := by
    rw [pidOf, k1, k2, k3, poolName, Glaze.digest, first _ (by decide) _ _ (by norm_num), first _ (by decide) _ _ (by norm_num), pid₀,
      show 32 * 4 = 128 from rfl, show 32 * (family.row.T - 1 - 4) = 0 from rfl]
  exact ⟨world, family, _, K, _, c.live, h, m, line h.row.1 idle (p ▸ a1) a2 a3 a4 a5⟩

theorem slice_of (b : Bytes) (h : b.length < 2 ^ 32) : ∃ s : Slice U8, bytes s.val = b :=
  ⟨.from (unbytes b) (by have := usize_big; rw [unbytes_length]; omega), by simp⟩
theorem gave_ok {α : Type} {R : α → Bytes → Prop} {x : Result (core.result.Result α Abort × session.Pool)} {m y s}
    {St : session.Pool → Stage → Prop} (h : Runs x m fun r y => Res R r.1 y.1 ∧ St r.2 y.2) (e : m = some (.ok y, s)) :
    ∃ v p, x = ok (.Ok v, p) ∧ R v y ∧ St p s := by
  subst e
  obtain ⟨⟨r, p⟩, e, h1, h2⟩ := spec_imp_exists h
  cases r with
  | Ok v => exact ⟨v, p, e, h1, h2⟩
  | Err _ => exact h1.elim

/-- An approval of the empty message for the description, key, set and party of a key. -/
def ownApproval (k : key.Key) : session.Approval := ⟨k.group.val.did, k.group.val.kid, k.set, k.set.val[k.place.val]!, .new _, .new _⟩
theorem ownApproval_for [Ext] {Γ : Family} {k} {K : Signer Γ} (h : IsKey k K) :
    K.For (bytes (ownApproval k).kid.val) (nats (ownApproval k).set.val) (ownApproval k).party.val := ⟨h.names.1, h.set.1, own_party h⟩

/-- Under these premises the calls Name, Start, Coins in each round of the engine, Roots, Toss, Ready and Reveal of the code reply in
turn on some requests, and then Answer, with a reply that is not empty, if the rotations of this pool end and are not void. -/
theorem replies (hw : Words64) : ∃ (_ : Ext) (Γ : Family) (key : alloc.sync.Arc key.Key) (K : Signer Γ) (O : Outside) (live : _),
    IsKey key.val K ∧ Meets key.val K O live ∧ ∃ fresh, ∀ seed,
      ∃ (r₀ r₁ r₂ r₃ r₄ r₅ : Slice U8) (a : session.Approval) (p₀ p₁ p p₂ p₃ p₄ p₅ : session.Pool) (y₀ y₁ y₂ y₃ y₅ : alloc.vec.Vec U8),
        session.Pool.name key r₀ ⟨1#usize, 1#usize⟩ fresh = ok (.Ok (p₀, y₀)) ∧ session.Pool.start p₀ r₁ = ok (.Ok y₁, p₁) ∧
        Relation.ReflTransGen (fun a b => ∃ x y, session.Pool.coins a x = ok (.Ok y, b)) p₁ p ∧
        session.Pool.roots p r₂ seed = ok (.Ok y₂, p₂) ∧ session.Pool.toss p₂ r₃ = ok (.Ok y₃, p₃) ∧
        session.Pool.ready p₃ r₄ = ok (.Ok (), p₄) ∧ session.Pool.reveal_for p₄ r₅ a = ok (.Ok y₅, p₅) ∧
        ∃ x y, p₅.stage = .Ready x y ∧ (Turns K O (bytes y.tr.val) →
          ∃ r₆ y₆ p₆, session.Pool.answer p₅ r₆ = ok (.Ok y₆, p₆) ∧ y₆.val ≠ []) := by
  obtain ⟨X, Γ, key, K, O, live, hk, hm, h⟩ := together hw
  obtain ⟨fresh, hf⟩ : ∃ fresh : Std.Array U8 64#usize, bytes fresh.val = .replicate 64 0 :=
    ⟨zeros _, by rw [zeros, Array.repeat_val, bytes, List.map_replicate]; rfl⟩
  refine ⟨X, Γ, ⟨key⟩, K, O, live, hk, hm, fresh, fun seed => ?_⟩
  have C : Ctx key { K with blocks := 1, size := 1 } O live := ⟨Pingo.laws hw, hw, ⟨hk.row, hk.names, hk.set, hk.seeds, hk.pairs, hk.turns⟩,
    ⟨hm.toMeetsRest, hm.fix, hm.latent, hm.nonce⟩, Nat.one_pos, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨r₀, r₁, r₂, r₃, r₄, r₅, y₀, y₁, y₂, y₃, y₄, y₅, t, s₀, s₁, s, s₂, s₃, s₄, s₅, len, e₀, e₁, e, e₂, e₃, e₄, e₅, u, tr, m, rfl, last⟩ :=
    hf ▸ h (bytes seed.val)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at len
  obtain ⟨l₀, l₁, l₂, l₃, l₄, l₅⟩ := len
  obtain ⟨x₀, rfl⟩ := slice_of _ l₀; obtain ⟨x₁, rfl⟩ := slice_of _ l₁; obtain ⟨x₂, rfl⟩ := slice_of _ l₂
  obtain ⟨x₃, rfl⟩ := slice_of _ l₃; obtain ⟨x₄, rfl⟩ := slice_of _ l₄; obtain ⟨x₅, rfl⟩ := slice_of _ l₅
  have a₀ := name_step (Pingo.laws hw) hw ⟨key⟩ hk O live x₀ ⟨1#usize, 1#usize⟩ fresh
  rw [show (opens K ((1#usize).val, (1#usize).val) (bytes fresh.val) (bytes x₀.val)).run = _ from e₀] at a₀
  obtain ⟨r, c₀, q₀⟩ := spec_imp_exists a₀
  rcases r with ⟨p₀, v₀⟩ | _
  swap
  · exact q₀.elim
  obtain ⟨v₁, p₁, c₁, -, q₁⟩ := gave_ok (start_step C q₀.2.2 x₁) e₁
  obtain ⟨p, c, q⟩ : ∃ p, Relation.ReflTransGen (fun a b => ∃ x y, session.Pool.coins a x = ok (.Ok y, b)) p₁ p ∧
      Stands { K with blocks := 1, size := 1 } O live key p s := by
    clear e₂
    induction e with
    | refl => exact ⟨p₁, .refl, q₁⟩
    | tail _ g ih =>
      obtain ⟨a, c, q⟩ := ih
      obtain ⟨r, y, l, g⟩ := g
      obtain ⟨x, rfl⟩ := slice_of _ l
      obtain ⟨v, b, c', -, q'⟩ := gave_ok (coins_step C q x) g
      exact ⟨b, c.tail ⟨x, v, c'⟩, q'⟩
  obtain ⟨v₂, p₂, c₂, -, q₂⟩ := gave_ok (roots_step C q x₂ seed) e₂
  obtain ⟨v₃, p₃, c₃, -, q₃⟩ := gave_ok (toss_step C q₂ x₃) e₃
  obtain ⟨_, p₄, c₄, -, q₄⟩ := gave_ok (ready_step C q₃ x₄) e₄
  obtain ⟨v₅, p₅, c₅, -, q₅⟩ := gave_ok (revealFor_step C q₄ x₅ (ownApproval key)) (by
    rw [described, if_pos (show bytes (ownApproval key).did.val = bytes key.group.val.did.val from rfl), Signer.revealFor,
      if_pos (ownApproval_for C.isKey)]; exact e₅)
  refine ⟨x₀, x₁, x₂, x₃, x₄, x₅, ownApproval key, p₀, p₁, p, p₂, p₃, p₄, p₅, v₀, v₁, v₂, v₃, v₅, c₀, c₁, c, c₂, c₃, c₄, c₅, ?_⟩
  have g := q₅.2.2
  generalize p₅.stage = σ at g
  cases σ <;> first | exact g.elim | skip
  refine ⟨_, _, rfl, fun ht => ?_⟩
  obtain ⟨r₆, y₆, s₆, l₆, e₆, ne⟩ := last (g.2.1 ▸ ht)
  obtain ⟨x₆, rfl⟩ := slice_of _ l₆
  obtain ⟨v₆, p₆, c₆, b₆, -⟩ := gave_ok (answer_step C q₅ x₆) e₆
  exact ⟨x₆, v₆, p₆, c₆, fun e => ne (by rw [← b₆, e]; rfl)⟩

end Witness

end Refine.Pingo
