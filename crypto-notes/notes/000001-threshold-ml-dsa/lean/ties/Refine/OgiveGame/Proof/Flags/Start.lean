import Refine.OgiveGame.Proof.Flags.Walk
import Refine.OgiveGame.Proof.Picks
/-! # The coin, the first chain value, flags and parts of responses -/
noncomputable section
namespace Refine.Ogive.Play.Flags
open Classical Common Function Finset
open Common.Hop (eval eval_bind eval_pure eval_map eval_optionBind eval_optionPure)
open Rust (le)
open Fips204 (part)
open _root_.Ogive (Bits Hash Key Resp pack20 eval_stream eval_halves eval_halfOf eval_test eval_up halves stream)
open _root_.Ogive.Pairs (groupOf seat taken partOf coinOf tested both)
variable {slots : Bool} {Y : Pairs.Setup slots}

theorem place_at (S : Ogive.Pairs.Seats slots Y.Γ) (k : Fin 4) {j : ℕ} (h : j = k.val) :
    (List.ofFn fun l => (S l).val + 1)[j]! = (S k).val + 1 := by
  subst h; exact places_get (f := .pairs slots) S k
theorem seats_of : ∀ p : Fin 4, 2 * (p.val / 2) = (seat (groupOf p) 0).val ∧ 2 * (p.val / 2) + 1 = (seat (groupOf p) 1).val ∧
    2 - 2 * (p.val / 2) = (seat (groupOf p + 1) 0).val ∧ 3 - 2 * (p.val / 2) = (seat (groupOf p + 1) 1).val ∧
    16 * (2 * (p.val / 2)) = 32 * (groupOf p).val := by decide
theorem halves_two (g : Y.Tables) (pid) (S : Ogive.Pairs.Seats slots Y.Γ) (d) (e : Fin 2) :
    eval g (halves pid S d e) = eval g (_root_.Ogive.halfOf pid S d e (seat e 0)) + eval g (_root_.Ogive.halfOf pid S d e (seat e 1)) := by
  have k (u : Fin 4 → Key) (c : Fin 4 → Prop) [DecidablePred c] (hc : ∀ l, c l ↔ l.val / 2 = e.val) :
      ∑ l, (if c l then u l else 0) = u (seat e 0) + u (seat e 1) := by
    simp only [hc]
    revert e
    exact Fin.forall_fin_two.2 ⟨fun _ => by simp [Fin.sum_univ_four, seat], fun _ => by simp [Fin.sum_univ_four, seat]⟩
  rw [eval_halves]
  exact k _ _ fun _ => Iff.rfl
section
variable (g : Y.Tables) (pid : Hash) (S : Ogive.Pairs.Seats slots Y.Γ)
theorem eval_begin (c : Fin 2) (e : Hash) : eval g (Ogive.Pairs.begin pid S c e) = g (.inr (.inl (.begin e (S.group c)
    (eval g (stream pid S c (.mate e (S (seat c 0)))), eval g (stream pid S c (.mate e (S (seat c 1)))))
    (g (.inr (.inl (.start (eval g (Ogive.Pairs.link pid S (seat (c + 1) 0))) e))),
      g (.inr (.inl (.start (eval g (Ogive.Pairs.link pid S (seat (c + 1) 1))) e))))))) := by
  simp only [Ogive.Pairs.begin, both, eval_bind, eval_pure]; rfl
theorem eval_enter (p : Fin 4) (z : Key) (d : Hash) (coin : Fin 2 → Key) :
    eval g (Ogive.Pairs.enter pid S p z d none (some coin)).run = let e : Hash := g (.inr (.inl (.opened d coin)))
      if coin (groupOf p) = eval g (coinOf pid S d (groupOf p)) then some (some (eval g (stream pid S (groupOf p) (.mate e (S p))),
        g (.inr (.inl (.start (eval g (taken pid S p z)) e)))), ⟨coin, e, eval g (Ogive.Pairs.begin pid S (groupOf p) e), 0, fun _ => none⟩)
      else none := by
  simp only [Ogive.Pairs.enter, eval_optionBind, eval_up, eval_test, Option.bind_some, eval_bind, eval_pure]
  split <;> rfl
end
variable (W : World Y) {i : Y.Party} {φ : Fns} {n : ℕ} (R : Reads φ n W.g) {x : Pool} {pid : Hash} {P : Held Y} (hP : PoolIs W i x pid P)
include hP in
theorem link_zero : x.links[0]! = link (W.g (.inr (.inr (.pool (P.S.group (groupOf P.p)) pid)))) pid (P.S.group (groupOf P.p)) := by
  rw [hP.links]; rfl
include R hP in
/-- (L4) and the first chain value. -/
theorem open_chain (z : Key) {l : Listing} {d : Hash} (hd : l.d1 = bits d) (coin : Fin 2 → Key) :
    let far (b : Fin 2) := bits (eval W.g (Ogive.Pairs.link pid P.S (seat (groupOf P.p + 1) b)))
    match eval W.g (Ogive.Pairs.enter pid P.S P.p z d none (some coin)).run with
    | none => ∃ w, openChain φ (Y.group W.a W.t) x (bits (eval W.g (taken pid P.S P.p z))) l (joined coin) = .error w
    | some (head, c) => c.coin = coin ∧ c.done = 0 ∧ (c.kept = fun _ => none) ∧
        openChain φ (Y.group W.a W.t) x (bits (eval W.g (taken pid P.S P.p z))) l (joined coin) =
          .ok ({ l with coin := joined coin, opened := bits c.d, chain := ⟨bits c.ch, [far 0, far 1], l.chain.places⟩ },
            head.elim [] fun h => bits h.1 ++ bits h.2) := by
  intro far
  obtain ⟨s1, s2, s3, s4, s5⟩ := seats_of P.p
  obtain ⟨-, -, pl, hp, here⟩ := hP.set
  subst here
  have str (u) : Streams φ n x.links[0]! u (eval W.g (stream pid P.S (groupOf P.p) u)) := by
    rw [link_zero W hP, eval_stream]; exact R.1 (.stream _ pid _ u)
  have lk (b : Fin 2) : x.links[0]!.H φ "link" [le 2 (P.S (seat (groupOf P.p + 1) b) + 1)] 32 = far b := by
    have := str (.link (P.S (seat (groupOf P.p + 1) b)))
    simp only [far, Ogive.Pairs.link, (by decide : ∀ c b : Fin 2, groupOf (seat (c + 1) b) + 1 = c)]
    exact this
  have hf (b : Fin 2) : half φ x.links[0]! (bits d) (P.S (seat (groupOf P.p) b) + 1) = bits (eval W.g (_root_.Ogive.halfOf pid P.S d (groupOf P.p) (seat (groupOf P.p) b))) :=
    str (.half d _)
  have ac (k : Key) : across φ (Y.group W.a W.t).τ.form (bits k) (bits d) = bits (W.g (.inr (.inl (.across k d))) : Key) := R.1 (.across k d)
  have op : withCoin φ (Y.group W.a W.t) (bits d) (joined coin) = bits (W.g (.inr (.inl (.opened d coin))) : Hash) := R.1 (.opened d coin)
  rw [eval_enter]
  dsimp only
  generalize (W.g (.inr (.inl (.opened d coin))) : Hash) = e at op ⊢
  have mt (j : Y.Party) : x.links[0]!.H φ "mate" [bits e, le 2 (j + 1)] 32 = bits (eval W.g (stream pid P.S (groupOf P.p) (.mate e j)) : Key) :=
    str (.mate e j)
  have st (k : Key) : chainStart φ (Y.group W.a W.t) (bits k) (bits e) = bits (W.g (.inr (.inl (.start k e))) : Key) := R.1 (.start k e)
  have co : eval W.g (coinOf pid P.S d (groupOf P.p)) = eval W.g (halves pid P.S d (groupOf P.p)) +
      W.g (.inr (.inl (.across (eval W.g (Ogive.Pairs.link pid P.S (seat (groupOf P.p + 1) 0))) d))) +
      W.g (.inr (.inl (.across (eval W.g (Ogive.Pairs.link pid P.S (seat (groupOf P.p + 1) 1))) d))) := by
    simp only [coinOf, both, eval_bind, eval_pure, Ogive.eval_H]
  simp only [openChain, hp, pl, place_at P.S _ s1, place_at P.S _ s2, place_at P.S _ s3, place_at P.S _ s4, s5, hd, lk, hf, far,
    List.getElem!_cons_zero, List.getElem!_cons_succ, ac, xor_bits, part_joined coin (k := 32) rfl, op, mt, st, hP.names.2.1, ← setOf_pair W.fit.small, ← halves_two, ← co]
  by_cases c : coin (groupOf P.p) = eval W.g (coinOf pid P.S d (groupOf P.p))
  · rw [if_pos c, need, if_pos (by rw [c])]
    refine ⟨rfl, rfl, rfl, ?_⟩
    have bg (a b c d : Key) : chainBegin φ (Y.group W.a W.t).τ.form (bits e) (setOf {P.S (seat (groupOf P.p) 0), P.S (seat (groupOf P.p) 1)})
        (bits a ++ bits b ++ bits c ++ bits d) = bits (W.g (.inr (.inl (.begin e (P.S.group (groupOf P.p)) (a, b) (c, d)))) : Hash) := by
      rw [← group_pairs]; exact R.1 (.begin e _ (a, b) (c, d))
    rw [eval_begin, bg]
    rfl
  · rw [if_neg c, need, if_neg fun k => c (bits_injective k).symm]
    exact ⟨_, rfl⟩
theorem respond_part (y s : Pair) (c) (p : Fin 4) :
    part (respond y (AllLive.shift c (Rime.scaled s)) 1) (640 * (p.val % 2)) 640 = vals (partOf p (y.1 + scale c s.1)) := by
  have l : (respond y (AllLive.shift c (Rime.scaled s)) 1).length = 1280 := (respond_shape ..).1
  refine eq_vals (part_length _ (by omega)) fun k => ?_
  have lt : 640 * (p.val % 2) + k.val < 5 * 256 := by omega
  have e : (⟨640 * (p.val % 2) + k, lt⟩ : Fin (5 * 256)) = ⟨k + if decide (p.val % 2 = 1) = true then 640 else 0, by split <;> omega⟩ :=
    Fin.ext (by dsimp only; split <;> simp_all <;> omega)
  rw [getElem!_def, Fips204.part, List.getElem?_take_of_lt k.2, List.getElem?_drop, respond, List.getElem?_ofFn, dif_pos lt, e]
  refine Int.natCast_inj.1 ?_
  rw [partOf, _root_.Ogive.half, ZMod.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), one_mul]
  rfl
end Refine.Ogive.Play.Flags
