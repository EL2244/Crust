import Refine.Flat.Proof.Game.Shown
import Refine.Flat203.Proof.Game.RegCells
/-! # Registration and then the check, under one hash -/
noncomputable section
namespace Refine.Registration
open Classical Common Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.MessageClaim Refine.Flat
open Aggregate.Registered (Coins In Claim Pairs frame checked keyed register)
open Aggregate.Flat3 (Val cv)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (wordsOf cut)
open Refine.Aggregate (bytesOf le bytesOf_cons le_length sum_ofLe ofLe_le le_succ)

theorem wordsOf_bytesOf : ∀ ws : List Word, wordsOf (bytesOf ws) = ws
  | [] => by rw [Refine.Aggregate.bytesOf_nil, wordsOf, chunks8]; rfl
  | w :: ws => by
    have ih := wordsOf_bytesOf ws
    have e : bytesOf (w :: ws) = Fin.ofNat 256 w.val :: (le 7 (w.val / 256) ++ bytesOf ws) := by rw [bytesOf_cons, le_succ]; rfl
    rw [wordsOf, e, chunks8, ← e, bytesOf_cons, List.take_left' (le_length 8 _), List.drop_left' (le_length 8 _), List.map_cons,
      ← wordsOf, ih, leWord, sum_ofLe, ofLe_le]
    congr 1
    refine Fin.ext ?_
    have := w.isLt
    show w.val % 256 ^ 8 % 2 ^ 64 = w.val
    omega

theorem accepts_ask {C V : Type} {G : C → V} {x : C} {k : V → Prog C (fun _ => V) Prop} (h : Accepts G (k (G x))) :
    Accepts G (.ask x k) := h
theorem accepts_bind {C V α : Type} {G : C → V} {a : α} {f : α → Prog C (fun _ => V) Prop} (hf : Accepts G (f a)) :
    ∀ {p : Prog C (fun _ => V) α}, Accepts G ((· = a) <$> p) → Accepts G (p.bind f)
  | .ret _, h => by
    have h : _ = a := h
    rw [h]; exact hf
  | .draw _ k, h => fun b => accepts_bind hf (p := k b) (h b)
  | .ask x k, h => accepts_bind hf (p := k (G x)) h

variable {E : Type} [Field E] [Algebra K E] [Fintype E] {c : Coins E} [Fact (c.hw ≤ 8)]
  {G : In c → Val} {T : Addr → Stream} {keys : List Bytes} {cb cb' : List Word} {message o : Bytes}

theorem outcome_accepted {id header : Bytes} (h : outcome c message o G id header = .accepted) :
    Accepts G (checked c (fun j => (wordsOf id).getD j 0) ((claimOf [] (wordsOf header) message o).1.seen (wordsOf header))
      (wordsOf header, (claimOf [] (wordsOf header) message o).2)) := by
  unfold outcome at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  exact h6

/-- The registered rows read the pairs at the addresses of the list alone. -/
theorem listed_congr {x : Claim} {P P' : Pairs} (hx : x.keys = keys) (h : ∀ pk ∈ keys, P (addr pk) = P' (addr pk)) :
    x.listed P = (listOf keys).listed P' := by
  subst hx
  have e (i) (hi : i < x.keys.length) : P (addr (x.key i)) = P' (addr (x.key i)) :=
    h _ (by rw [Claim.key, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  have p (i) : x.Present P i ↔ (listOf x.keys).Present P' i := and_congr_right fun hi => by rw [e i hi]; rfl
  unfold Claim.listed
  congr 1
  · funext i a u
    simp only [p]
    rfl
  · funext b i t
    exact if_ctx_congr Iff.rfl (fun hi => by rw [e i hi]; rfl) fun _ => rfl

theorem verify_eq (x : Claim) (P : Pairs) (π) (hl : Listable x.keys) : Aggregate.Registered.verify c (P, x) π =
    .ask (none, .keys x.hashes) fun nm => (keyed c 0 (cv nm) (register (F := frame c) ((x.listed P).leaf x.n) 23 0)).bind fun rg =>
      .ask (none, .keys (cut (1 :: x.header (List.ofFn (cv nm) ++ List.ofFn rg)))) fun id => checked c (cv id) (x.seen π.1) π :=
  if_pos ⟨hl.2.1, fun pk hk => ⟨(hl.2.2 pk hk).1, _, (hl.2.2 pk hk).2⟩⟩

set_option linter.constructorNameAsVariable false in
theorem accepts_of {x : Claim} {P : Pairs} {π} (hl : Listable x.keys) (hr : Registers c G T x.keys cb)
    (hP : ∀ pk ∈ x.keys, P (addr pk) = pairsOf T (addr pk))
    (h : Accepts G (checked c (fun j => (wordsOf (idOf c G cb)).getD j 0) (x.seen π.1) π)) :
    Accepts G (Aggregate.Registered.verify c (P, x) π) := by
  obtain ⟨root, hroot, e₀⟩ := hr
  have e (v : Fin 8 → Word) : (fun j : Fin 8 => (List.ofFn v).getD j 0) = v := funext fun j => by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [idOf, wordsOf_bytesOf, e, e₀] at h
  have e₁ : x.hashes = (listOf x.keys).hashes := rfl
  have e₂ : x.n = (listOf x.keys).n := rfl
  have e₃ : x.header = (listOf x.keys).header := rfl
  rw [verify_eq x P π hl, listed_congr rfl hP, e₁, e₂, e₃]
  generalize register (F := frame c) (((listOf x.keys).listed (pairsOf T)).leaf (listOf x.keys).n) 23 0 = q at hroot ⊢
  refine accepts_ask ?_
  refine accepts_bind (a := root) ?_ hroot
  exact accepts_ask h

theorem accepts_verify {P : Pairs} (hl : Listable keys) (hr : Registers c G T keys cb)
    (hP : ∀ pk ∈ keys, P (addr pk) = pairsOf T (addr pk))
    (h : Accepts G (checked c (fun j => (wordsOf (idOf c G cb)).getD j 0) ((claimOf [] cb' message o).1.seen cb')
      (cb', (claimOf [] cb' message o).2))) :
    Accepts G (Aggregate.Registered.verify c (P, (claimOf keys cb' message o).1) (cb', (claimOf keys cb' message o).2)) := by
  have e₁ : (claimOf [] cb' message o).1.seen cb' = (claimOf keys cb' message o).1.seen cb' := rfl
  have e₂ : (claimOf [] cb' message o).2 = (claimOf keys cb' message o).2 := rfl
  rw [e₁, e₂] at h
  exact accepts_of (x := (claimOf keys cb' message o).1) (π := (cb', _)) hl hr hP h

theorem only_keys (x : Claim) (P : Pairs) : ∀ pk ∈ x.keys, x.only P (addr pk) = P (addr pk) := fun _ h =>
  if_pos (List.mem_map.2 ⟨_, List.mem_append_left _ h, rfl⟩)
theorem places_le (h : keys.length ≤ 2 ^ 14) : (claimOf keys cb message o).1.places.length ≤ 32768 := by
  have : keysIn cb ≤ 2 ^ 14 := by unfold keysIn; split <;> omega
  have := card_signers (keysIn cb) o
  simp only [Claim.places, claimOf, List.length_map, List.length_append, length_sort]
  omega

end Refine.Registration
