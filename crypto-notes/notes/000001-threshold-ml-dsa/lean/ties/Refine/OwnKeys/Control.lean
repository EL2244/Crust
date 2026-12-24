import Refine.OwnKeys.Proof.Game
import Refine.OwnKeys.Witness
/-! # Controls for the game on bytes

Its premise can be met, the challenge is answered, verdicts accept sealed messages, and the game is won against a KEM
whose ciphertext shows its key. -/
noncomputable section
namespace Refine.OwnKeys.OnBytes
open Aeneas Aeneas.Std Result Rust Classical Finset Common Seed.OwnKeys own_key_timelock
variable {N : ℕ}

/-- The outside calls of Refine.OwnKeys.Witness, with the two hash functions of z. -/
@[reducible] def outside (hN : N ≤ 128) (k : MlKem) (H : Oracles N) (z : Secrets N) : Ext := {calls hN k H with
  hash_secret := fun d l M fresh => ok (words (z.secret ((d, l), M, fresh)))
  hash_release := fun root c i => atParty i fun j => z.release (root, c, j)}
theorem computes (hN : N ≤ 128) (k : MlKem) (cx : Long) (H : Oracles N) (z : Secrets N) :
    Computes k cx (outside hN k H z) H z :=
  let r := runs hN k H cx
  ⟨⟨r.keygen, r.key, r.encaps, r.decaps, r.announce, r.seed, r.mask, r.wrap, r.expand⟩,
    fun _ _ _ _ _ => ⟨_, rfl, holds_words _⟩, fun _ _ _ _ h => atParty_eq h _⟩

/-- Once a run has fixed salt, table and challenge, the challenge is answered. -/
theorem answered (hN : N ≤ 128) {k cx X H z} (hX : Computes k cx X H z) (β) (xs : List (Call N)) (l M₀ M₁)
    (h1 : (st xs).salt.isSome) (h2 : (st xs).table.isSome) (h3 : (st xs).held.isSome) :
    (@answer N hN cx X β H z (st xs) (.challenge l M₀ M₁) : Option Bytes).isSome := by
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 h3
  show ((sealedB hN cx X z β (st xs)).map (·.2)).isSome
  rw [sealed_eq hN β _ (z.secret (h.1, msgOf β h, z.fresh)) hX (inv_st xs) (fun _ => rfl)
    (by intro h' e; rw [hh] at e; cases e; rfl)]
  have vi := view_isSome (s := st xs) (own := ownOf k H (fun j => z.release (z.root j, cx, j)) (st xs))
  rw [h1, h2] at vi
  obtain ⟨tb, hv⟩ := Option.isSome_iff_exists.1 vi
  simp [sealedM, hv, hh]

theorem share_get {Ω Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype Y] [Nonempty Y] (get : Ω → Y) (set : Ω → Y → Ω)
    (gs : ∀ ω y, get (set ω y) = y) (ss : ∀ ω y, set (set ω y) (get ω) = ω) (E : Y → Prop) :
    Seed.share (fun ω => E (get ω)) = Seed.share E := by
  have e : #((univ.filter fun ω => E (get ω)) ×ˢ (univ : Finset Y)) = #((univ : Finset Ω) ×ˢ univ.filter E) :=
    card_nbij' (fun z => (set z.1 z.2, get z.1)) (fun z => (set z.1 z.2, get z.1)) (fun z h => by simpa using h)
      (fun z h => by simpa [gs] using h) (fun z _ => by simp [gs, ss]) fun z _ => by simp [gs, ss]
  rw [card_product, card_product, card_univ, card_univ] at e
  rw [Seed.share, Seed.share, div_eq_div_iff (by positivity) (by positivity), mul_comm _ (Fintype.card Ω : ℝ)]
  exact_mod_cast e
/-- Over random oracles, for a salt, releases and a secret fixed ahead of them, decapsulation fails on one of the N pairs of a key and
coins with chance at most N times the failure rate: 2^-167.8 at N = 128 and the rate 2^-174.8 of FIPS 203 (not proved here). -/
theorem right_rate (k : MlKem) (salt : Word) (r : Fin N → Word) (σ : Value) :
    Seed.share (fun H : Oracles N => ¬ Right k H salt r σ) ≤ N * k.fails := by
  obtain ⟨E, hE, e⟩ : ∃ E : Long × Word → Prop, k.fails = Seed.share E ∧
      ∀ H, ¬ Right k H salt r σ → ∃ j, E (H.seed (salt, j, r j), (H.expand σ).2 j) :=
    ⟨_, rfl, fun H h => not_forall.1 h⟩
  have one : ∀ j, Seed.share (fun H : Oracles N => E (H.seed (salt, j, r j), (H.expand σ).2 j)) = Seed.share E := fun j =>
    share_get (fun H : Oracles N => (H.seed (salt, j, r j), (H.expand σ).2 j))
      (fun H y => ⟨H.announce, Function.update H.seed (salt, j, r j) y.1,
        Function.update H.expand σ ((H.expand σ).1, Function.update (H.expand σ).2 j y.2), H.mask, H.wrap⟩)
      (fun _ _ => by simp) (fun _ _ => by simp) E
  rw [hE, show (N : ℝ) * Seed.share E = ∑ _j : Fin N, Seed.share E by simp, ← sum_congr rfl fun j _ => one j]
  simp only [Seed.share, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (card_le_card fun H h => ?_) card_biUnion_le
  simp only [mem_filter, mem_biUnion, mem_univ, true_and] at h ⊢
  exact e H h

/-- With nobody opened and salt zero, the reader that holds the true release accepts some bytes for each message, if decapsulation is
right on the party's key and the coins of this message under some fresh bytes. -/
theorem verdict_accepts {k cx X H} {z : Secrets 1} (hX : Computes k cx X H z)
    (β) (l : Place) (hl : Short l.2) (M : Word) (rd) (fresh : Long)
    (hk : Right k H 0 (fun j => z.release (z.root j, cx, j)) (z.secret (l, M, fresh))) :
    ∃ x, @answer 1 (by decide) cx X β H z ⟨∅, some (0, ∅), some (fun _ => .own, 1), none⟩
      (.verdict l x univ (fun _ => none) rd) = some (.Accept M) := by
  let s : State 1 := ⟨∅, some (0, ∅), some (fun _ => .own, 1), none⟩
  have hs : Inv s := ⟨by rintro _ ⟨⟩; simp, by rintro _ ⟨⟩⟩
  let r : Fin 1 → Word := fun j => z.release (z.root j, cx, j)
  obtain ⟨tb, hv⟩ : ∃ tb, s.view (ownOf k H r s) = some tb := ⟨_, rfl⟩
  obtain ⟨g, e⟩ := view_good (by decide) cx hs hv l.1
  obtain ⟨a, ha, ha'⟩ := hX.secret l.1 l.2 M fresh hl
  obtain ⟨out, ho, -⟩ := WP.spec_imp_exists
    (seal_refines k H (codeTable (by decide) cx tb l.1) l.2 M fresh _ _ g hX.toRuns hl ha ha')
  have htb : tb = ⟨0, fun j => some (ownOf k H r s j), 1⟩ := (Option.some.inj hv).symm
  have h2 := opens_right (given := given (by decide) fun j : Fin 1 => some (r j)) (d := rd) (r := r) g hX.toRuns hl ha ha' ho
    (funext fun j => by rw [Subsingleton.elim j 0]; simp [releases, given]) (by
      rw [show (codeTable (by decide) cx tb l.1).t.val = (model 1 (codeTable (by decide) cx tb l.1)).t from rfl, e]
      subst htb
      exact card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, rfl⟩⟩) (by subst htb; exact hk)
  refine ⟨out.deref, ?_⟩
  show (if ¬ Short l.2 ∨ sealedB (by decide) cx X z β s = some (l, bytes out.deref.val) then none else
    (s.view (ownB cx X z s)).bind fun tb => returned («open» (codeTable (by decide) cx tb l.1) l.2
      (given (by decide) fun j => if j ∈ (univ : Finset (Fin 1)) ∧ s.Owns j then some (relB X z j cx) else none)
      out.deref rd)) = _
  rw [if_neg (by rintro (h | h); exacts [h hl, by simp [sealedB, s] at h]), ownB_eq (by decide) hX (r := r) (fun _ => rfl),
    hv, Option.bind_some, show (fun j => if j ∈ (univ : Finset (Fin 1)) ∧ s.Owns j then some (relB X z j cx) else none) =
      fun j => some (r j) from funext fun j => by rw [if_pos ⟨mem_univ _, _, rfl, rfl⟩, relB_eq (by decide) hX], h2,
    returned_ok]

/-- The ciphertext is f of the key, and g undoes f. -/
def clear (f : Word → Key) (g : Key → Word) : MlKem := ⟨fun _ => default, fun _ m => (f m, m), fun _ c => g c⟩
/-- The bytes of a message with one slot. -/
def single (y : (Key × Value × Word) × Word × Long) : Option Bytes := some (encode ((fun _ => some y.1, y.2) : Message 1))
theorem single_inj : Function.Injective single := by
  have : Ext := by constructor <;> intros <;> exact .fail .panic
  intro y y' h
  simp only [single, encode, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Option.some.injEq, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [slot_length, slot_length])
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp)
  exact Prod.ext (slot_inj h1) (Prod.ext (Aeneas.Std.Array.ext _ _ (bytes_inj.1 h3)) (Aeneas.Std.Array.ext _ _ (bytes_inj.1 h4)))
/-- Read the key off the ciphertext, unwrap the share and unmask the message. -/
def unwrap (g : Key → Word) (l : Place) (M : Word) (y : (Key × Value × Word) × Word × Long) : Adversary 1 :=
  .ask (.wrap ((l, y.2), 0, y.1.1, g y.1.1)) fun p => .ask (.mask (l, y.1.2.1 - p.1)) fun m => .ret (decide (y.2.1 - m.1 = M))
/-- One party, threshold 1, nobody opened: ask for the challenge, parse it and unwrap it. -/
def thief (g : Key → Word) (l : Place) (M : Word) : Adversary 1 :=
  .ask (.keys 0) fun _ => .ask (.fix (fun _ => .own) 1) fun _ => .ask (.challenge l 0 M) fun z =>
    unwrap g l M (single.invFun z)

theorem thief_guess {f g} (hg : ∀ m, g (f m) = m) (cx : Long) {l : Place} (hl : Short l.2) {M : Word} (hM : M ≠ 0) (β : Bool) :
    guess (by decide) cx (outside (by decide) (clear f g)) (thief g l M) β = if β then 1 else 0 := by
  have run : ∀ d : Oracles 1 × Secrets 1, (lawWith (fun u s => .pure (@answer 1 (by decide) cx
      (outside (by decide) (clear f g) d.1 d.2) β d.1 d.2 (u.step s) u, u.step s)) (thief g l M) {}).map (fun r => r.1 = true) = .pure (β = true) := by
    rintro ⟨H, z⟩
    let s : State 1 := ⟨∅, some (0, ∅), some (fun _ => .own, 1), some (l, 0, M)⟩
    have e : (Call.challenge l 0 M).step ((Call.fix (fun _ => .own) 1).step ((Call.keys 0).step {})) = s :=
      (if_pos hl).trans (by simp [s, Call.step, Seed.OwnKeys.Call.step, Few])
    have hs : Inv s := e ▸ inv_step _ (inv_step _ (inv_step _ inv_start))
    obtain ⟨σ, hσ⟩ : ∃ σ, z.secret (l, msgOf β (l, 0, M), z.fresh) = σ := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : Fin 1 → Word, ∀ j, z.release (z.root j, cx, j) = r j := ⟨_, fun _ => rfl⟩
    let p := H.mask (l, σ)
    let c := (H.expand σ).2 0
    let w := H.wrap ((l, msgOf β (l, 0, M) + p.1, p.2), 0, f c, c)
    have a : @answer 1 (by decide) cx (outside (by decide) (clear f g) H z) β H z s (.challenge l 0 M) =
        single ((f c, σ + w.1, w.2), msgOf β (l, 0, M) + p.1, p.2) := by
      show (sealedB _ cx _ z β s).map (·.2) = _
      rw [sealed_eq _ β r σ (computes _ _ cx H z) hs hr (by rintro _ ⟨⟩; exact hσ)]
      refine congrArg (fun b => some (encode b)) (Prod.ext (funext fun j => ?_) rfl)
      rw [Subsingleton.elim j 0]
      simp [sealWith, clear, poly, w, c, p]
    simp only [thief, lawWith, PMF.pure_bind]
    rw [e, a, Function.leftInverse_invFun single_inj]
    simp only [unwrap, lawWith, PMF.pure_bind, PMF.pure_map]
    congr 1
    show (decide (msgOf β (l, 0, M) + p.1 - (H.mask (l, σ + w.1 -
      (H.wrap ((l, msgOf β (l, 0, M) + p.1, p.2), 0, f c, g (f c))).1)).1 = M) = true) = _
    rw [hg]
    cases β <;> simp [w, p, hM.symm]
  unfold guess Seed.chance
  simp only [run, PMF.bind_const]
  cases β <;> simp

theorem never {T : Type} [Fintype T] {E : T → Prop} (h : ∀ t, ¬ E t) : Seed.share E = 0 := by simp [Seed.share, h]
/-- With two calls of the oracles the thief tells the worlds apart for sure, against a KEM that never fails. So the
term of IND-CCA carries the bound of Hidden. -/
theorem game_won (cx : Long) : ∃ (k : MlKem) (𝒜 : Adversary 1), k.fails = 0 ∧
    𝒜.Calls (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .secret _ | .release _ | .verdict ..) 2 ∧
    guess (by decide) cx (outside (by decide) k) 𝒜 true - guess (by decide) cx (outside (by decide) k) 𝒜 false = 1 := by
  obtain ⟨f⟩ : Nonempty (Word ↪ Key) := Function.Embedding.nonempty_of_card_le (by
    rw [card_array, card_array]; exact Nat.pow_le_pow_right (by decide) (show 32 ≤ 1568 by decide))
  have hg := Function.leftInverse_invFun f.injective
  obtain ⟨M, hM⟩ : ∃ M : Word, M ≠ 0 := ⟨Array.repeat 32#usize 1#u8, by decide⟩
  let l : Place := (default, .from [] (by simp))
  refine ⟨clear f (Function.invFun f), thief (Function.invFun f) l M, never fun _ h => h (hg _),
    ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => by simp [unwrap, Prog.Calls]⟩⟩⟩, ?_⟩
  rw [thief_guess hg cx (by simp [l, Short]) hM, thief_guess hg cx (by simp [l, Short]) hM]; simp
end Refine.OwnKeys.OnBytes
