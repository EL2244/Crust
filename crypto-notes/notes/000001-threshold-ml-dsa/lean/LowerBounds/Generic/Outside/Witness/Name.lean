import LowerBounds.Generic.Outside.Witness.Control
/-! # Control: the name under a voucher must fix the ciphertext

An honest evaluator answers on the data of any key. If data with another ciphertext have the same name, its voucher on them
passes at a light signer of this key, which then decrypts the evaluation on a ciphertext of the coordinator's choice. No
signer or evaluator is corrupt. The bound of `TrueBytes` pays for this run by its term for collisions, so the control shows
that this term must cover ciphertexts. It shows that untrue vectors pass, and no forgery. -/
noncomputable section
namespace LowerBounds.Generic.Outside.Witness
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G TagInput)
open Full (mark)

variable {S : Signer} {K : Type} {ρ : Params S K} {E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m} (Λ : Form ρ E)
/-- A coordinator that asks the evaluator `e` on the data of the key with the ciphertext `c` in place of its own, and hands
the output and the voucher to signer `i`. -/
def swapper (C : Finset (Fin ρ.N)) (bad : Finset Member) (e : Member) (i : Fin ρ.N) (msg : Bytes) (c : E.Ct)
    (out : Bytes × S.Γ.Sig) : Λ.Forger := ⟨C, bad, fun v =>
  let d : Λ.Fixed := ⟨v.1.1, v.1.2.1, c, v.2.1, Λ.rest⟩
  call (R := Form.Request.Ans) (.evaluate e d (S.rep d.pk msg)) >>= fun w =>
  call (R := Form.Request.Ans) (.sign i msg (Λ.truth d (S.rep d.pk msg)) fun e' => if e' = e then w (Λ.party i) else none) >>=
    fun _ => pure out⟩

variable [Fintype K] [Nonempty K]
/-- If all ciphertexts have one digest, an honest light signer takes the evaluation on another ciphertext `c`, on the voucher
of an honest server, for sure. -/
theorem swapped (C bad e i msg c out) (h1 : Λ.outside = {e}) (h2 : Λ.n₁ = 1) (h3 : Λ.n₂ = 0) (he : e ∉ bad) (hi : i ∉ C)
    (hl : i ∈ Λ.light) (hs : Serves Λ e (Λ.party i)) (hc : ∀ c', Λ.hash (.ct c') = Λ.hash (.ct c))
    (hd : ∀ pk mu pub x, ∀ ct ∈ (E.enc pub x).support, E.eval pk mu pub c ≠ E.eval pk mu pub ct) :
    Λ.chance (swapper Λ C bad e i msg c out) Λ.Untrue = 1 := by
  refine pr_one _ _ fun r hr => ?_
  have hm : e ∈ Λ.members := by simp [Form.members, h1]
  rw [Form.run_eq, law_bind, law_sample, PMF.mem_support_bind_iff] at hr
  obtain ⟨k, hk, hr⟩ := hr
  rw [law_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, hu, hr⟩ := hr
  have hne : ∀ pk mu, E.eval pk mu u.2.1 c ≠ E.eval pk mu u.2.1 u.2.2.1 := by
    simp only [Form.setUp, law_bind, law_sample, law_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hu
    obtain ⟨_, -, _, -, _, -, ct, h, _, -, rfl⟩ := hu
    exact fun pk mu => hd pk mu _ _ ct h
  have ok (s) : Λ.Ok k (Λ.party i) s fun e' => if e' = e then Λ.plain k (.vouch e s) (Λ.party i) else none := by
    obtain ⟨w, w1, w2⟩ := hs k hk s
    refine ⟨?_, by simp [h3]⟩
    rw [h2, h1]
    refine card_pos.2 ⟨e, mem_filter.2 ⟨mem_singleton_self _, ?_⟩⟩
    simp only [Form.okAt, if_pos hm, if_true, Form.plain, w1]
    exact w2
  simp only [Form.after, swapper, Common.serve_seq, Common.serve_call, Form.replies, mem_sdiff, hm, he, hi, hl, not_false_iff,
    and_self, if_true, if_false, Form.passes_plain, prog_map_eq, prog_pure_bind, Form.shown, Vouchers.shown,
    Form.string, Form.named, hc, ok,
    prog_bind_assoc, serve_pure, law_bind, law_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨p, -, b, -, rfl⟩ := hr
  exact ⟨_, List.mem_singleton_self _, hne _ _⟩

namespace Name
open Control (p1 i0 j0)
/-- A toy whose evaluation gives the vector 0 on the dealt ciphertext, and on the other one the vector 1, whose partial
decryption is the share. -/
def e2 : FHE (mark.Γ.SK × Unit) mark.Γ.PK p1.m where
  n := 1
  P := 2
  Pub := Unit
  Ct := Bool
  keygen := PMF.pure ((), fun _ => 1)
  enc := fun _ _ => PMF.pure false
  eval := fun _ _ _ c _ _ => if c then 1 else 0
def l0 : Fin e2.n := (0 : Fin 1)
/-- A hash that gives all ciphertexts one digest and has no other collision. -/
def blind : Hashed p1 e2 Unit → Bytes
  | .ct _ => [0]
  | .data _ _ _ a b => 1 :: List.replicate (Encodable.encode (a, b)) 0
  | .vectors v => 2 :: List.replicate (v j0 l0).val 0
theorem blind_inj (x y : Hashed p1 e2 Unit) (h : blind x = blind y) : x = y ∨ ∃ c c', x = .ct c ∧ y = .ct c' := by
  rcases x with c | ⟨_, _, _, a, b⟩ | v <;> rcases y with c' | ⟨_, _, _, a', b'⟩ | v' <;> simp only [blind, List.cons.injEq] at h
  all_goals first | exact absurd h.1 (by decide) | skip
  · exact .inr ⟨c, c', rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Encodable.encode_injective (List.replicate_left_injective _ h.2))
    exact .inl rfl
  · have := ZMod.val_injective 2 (List.replicate_left_injective _ h.2)
    refine .inl (congrArg _ (funext fun j => funext fun l => ?_))
    rwa [Subsingleton.elim (α := Fin 1) j j0, Subsingleton.elim (α := Fin 1) l l0]
end Name

/-- **Control.** One honest server, one honest light signer and tags under any function. The hash has no collision but on
ciphertexts. (V) holds with nobody corrupt, and the signer takes untrue vectors for sure. -/
theorem needs_name (tag : Key → TagInput Vouched → Key) :
    let Λ := tagForm Control.p1 Name.e2 (by decide) tag {128} ∅ Name.blind 1 0 univ
    let A := swapper Λ ∅ ∅ 128 Control.i0 [] true ([], false)
    (∀ x y, Λ.hash x = Λ.hash y → x = y ∨ ∃ c c', x = .ct c ∧ y = .ct c') ∧ A.corrupt = ∅ ∧ A.bad = ∅ ∧ Λ.Premise A ∧
      Λ.chance A Λ.Untrue = 1 := by
  intro Λ A
  refine ⟨Name.blind_inj, rfl, rfl, .inl (by rw [show Λ.outside ∩ A.bad = ∅ from inter_empty _]; exact zero_lt_one), ?_⟩
  refine swapped Λ ∅ ∅ 128 Control.i0 [] true ([], false) rfl rfl rfl (notMem_empty _) (notMem_empty _) (mem_univ _)
    (tags_serve _ tag _ _ Name.blind 1 0 univ 128 Control.i0 (mem_union_left _ (mem_singleton_self _)) (by decide))
    (fun _ => rfl) fun _ _ _ _ ct h e => ?_
  obtain rfl : ct = false := (PMF.mem_support_pure_iff _ _).1 h
  exact absurd (congrFun (congrFun e Control.j0) Name.l0) (show ¬ ((1 : ZMod 2) = 0) by decide)
/-- **Control.** If the hash has no collision but on data that differ in the entries alone, the term for collisions is 0 for each forger. So keys at
unlisted numbers, which `D` does not read, cost nothing. -/
theorem skips_entries (A : Λ.Forger) (h : ∀ x y, Λ.hash x = Λ.hash y → x = y ∨
    ∃ pk pub e e' rest digest, x = .data pk pub e rest digest ∧ y = .data pk pub e' rest digest) : Λ.clash A = 0 := by
  rw [Form.clash_run]
  refine le_antisymm ((Env.pr_mono_map (B := fun _ => False) Env.closed (Λ.run A) ?_).trans_eq ?_) ENNReal.toReal_nonneg
  · rintro r - ⟨ne, e⟩
    cases hf : (Λ.listed r ×ˢ Λ.listed r).find? fun p => p.1.Apart ρ E p.2 ∧ Λ.hash p.1 = Λ.hash p.2 with
    | none => rw [hf] at ne; exact ne rfl
    | some p =>
      rw [hf] at ne e
      obtain same | ⟨_, _, _, _, _, _, a, b⟩ := h _ _ e
      · exact ne same
      · have found := List.find?_some hf
        have := (of_decide_eq_true found).1
        rw [show p.1 = _ from a, show p.2 = _ from b] at this
        exact this rfl
  · unfold Env.Pr
    rw [Env.law_map, show (fun _ => False) = const _ False from rfl, PMF.map_const]; simp

end LowerBounds.Generic.Outside.Witness
