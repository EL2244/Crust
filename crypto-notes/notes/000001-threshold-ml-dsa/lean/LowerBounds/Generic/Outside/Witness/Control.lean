import LowerBounds.Generic.Outside.Witness.Play
import LowerBounds.Generic.Witness.Full
/-! # Control: without (V) the bound is false

One honest light signer, one listed evaluator, which is corrupt, and tags under any function. The evaluator vouches for a
vector that reads the share, and the answer shows the key. The toy verifier accepts the bit 1, which the forger outputs if it
has seen the key. -/
noncomputable section
namespace LowerBounds.Generic.Outside.Control
open Classical Finset Function Common LowerBounds.Exact Witness
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G TagInput)
open Full (mark)
attribute [local irreducible] each

def p1 : Params mark Unit := ⟨1, 1, 1, 0, fun _ _ => false, fun _ _ => (), ((), ())⟩
def e1 : FHE (mark.Γ.SK × Unit) mark.Γ.PK p1.m where
  n := 1
  P := 2
  Pub := Unit
  Ct := Unit
  keygen := PMF.pure ((), fun _ => 1)
  enc := fun _ _ => PMF.pure ()
  eval := fun _ _ _ _ _ _ => 0
def i0 : Fin p1.N := (0 : Fin 1)
def j0 : Fin p1.m := (0 : Fin 1)
def l0 : Fin e1.n := (0 : Fin 1)
/-- A hash with no collision. -/
def apart : Hashed p1 e1 Unit → Bytes
  | .ct _ => [0]
  | .data _ _ _ a b => 1 :: List.replicate (Encodable.encode (a, b)) 0
  | .vectors v => 2 :: List.replicate (v j0 l0).val 0
theorem apart_inj : Injective apart := by
  rintro (_ | ⟨_, _, _, a, b⟩ | v) (_ | ⟨_, _, _, a', b'⟩ | v') h <;> simp only [apart, List.cons.injEq] at h
  all_goals first | exact absurd h.1 (by decide) | skip
  · rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Encodable.encode_injective (List.replicate_left_injective _ h.2))
    rfl
  · have := ZMod.val_injective 2 (List.replicate_left_injective _ h.2)
    refine congrArg _ (funext fun j => funext fun l => ?_)
    rwa [Subsingleton.elim (α := Fin 1) j j0, Subsingleton.elim (α := Fin 1) l l0]
variable (tag : Key → TagInput Vouched → Key)
def form : Form p1 e1 := tagForm p1 e1 (by decide) tag {128} ∅ apart 1 0 univ
def ones : Vectors p1 e1 := fun _ _ => 1
def text : Vouched := (form tag).string ⟨(), (), (), (), []⟩ [] ones
def saw (r : Option (Fin p1.m → ZMod e1.P)) : Bool := decide (r = some fun _ => 1)
def words (v : (form tag).W.Shown) : Member → Option Key := fun e => (v.2.1 e).map fun own : Party → Key => tag (own 0) (e, 0, text tag)
/-- The forger forms the tag of its evaluator on the false vector, and forges on another message. -/
def thief : (form tag).Forger := ⟨∅, {128}, fun v =>
  call (R := Form.Request.Ans) (.sign i0 [] ones (words tag v.2)) >>= fun r => pure ([0], saw r)⟩

theorem reply {Q : Type} {R : Q → Type} (k) (part) (w n) : (form tag).replies (Q := Q) (R := R) (thief tag)
    (fun c => pure ((form tag).plain k c)) part ⟨(), (), (), (), []⟩ (.sign i0 [] ones w) n =
    if (form tag).Ok k 0 (text tag) w then
      (fun p => (some p, { n with signed := [] :: n.signed, took := ([], ones) :: n.took })) <$> part i0 [] ones
    else pure (none, n) := by
  simp only [Form.replies, Form.passes_plain, prog_pure_bind]
  rw [if_neg (show i0 ∉ (thief tag).corrupt from notMem_empty _), if_pos (show i0 ∈ (form tag).light from mem_univ _)]
  rfl
theorem wins : (form tag).chance (thief tag) (·.won) = 1 := by
  refine pr_one _ _ fun r hr => ?_
  rw [Form.run_eq, law_bind, law_sample, PMF.mem_support_bind_iff] at hr
  obtain ⟨k, hk, hr⟩ := hr
  obtain ⟨ks, rfl⟩ := dealt_tags _ _ k hk
  rw [law_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, hu, hr⟩ := hr
  have hs : u.2.2.2 i0 = fun _ => 1 := by
    simp only [Form.setUp, law_bind, law_sample, law_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hu
    obtain ⟨_, -, _, -, pd, h1, _, -, sh, h2, rfl⟩ := hu
    obtain rfl : pd = ((), fun _ => 1) := (PMF.mem_support_pure_iff _ _).1 h1
    obtain ⟨c, rfl⟩ := mem_deal p1 e1 h2
    funext l
    exact (congrArg _ (Finset.sum_of_isEmpty (ι := Fin 0) _)).trans (add_zero _)
  have ok : (form tag).Ok ((), fun e i => ks (number e i), fun i e => ks (number e i)) 0 (text tag)
      (words tag ((form tag).shown (thief tag) ((), fun e i => ks (number e i), fun i e => ks (number e i)))) := by
    refine ⟨card_pos.2 ⟨128, mem_filter.2 ⟨mem_singleton_self _, ?_⟩⟩, Nat.zero_le _⟩
    have m : (128 : Member) ∈ ({128} : Finset Member) ∪ ∅ := by decide
    unfold Form.okAt
    rw [if_pos (show (128 : Member) ∈ (form tag).members from m), words, Form.shown, Vouchers.shown]
    dsimp only
    rw [if_pos (show (128 : Member) ∈ (thief tag).bad from mem_singleton_self _)]
    exact ⟨⟨m, by decide, by decide⟩, rfl⟩
  rw [Form.after] at hr
  erw [Common.serve_seq, Common.serve_call, reply, if_pos ok] at hr
  simp only [partialOn, via_same, prog_map_eq, prog_bind_assoc, prog_pure_bind, serve_pure, law_bind, law_sample, law_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, hs] at hr
  obtain ⟨e, -, b, hb, rfl⟩ := hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ((law_pure _) ▸ hb)
  refine ⟨decide_eq_true (congrArg some (funext fun ν => ?_)), by simp⟩
  have : (e ν).val = 0 := Nat.lt_one_iff.1 (e ν).isLt
  rw [this]
  show (∑ _l : Fin 1, (1 : ZMod 2) * 1) + (((Nat.factorial 1 : ℤ) * (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) : ℤ) : ZMod 2) = 1
  simp

section Ends
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
theorem ends_bind {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem ends_any (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem ends_via {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ends_bind (ends_any (g x)) fun r _ => ih r (h r)
theorem ends_serve {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact ends_bind (ends_any (g x s)) fun r _ => ih r.1 (h r.1) r.2
theorem never {p : Game Prop} (h : Leaves Not p) : Env.closed.Pr p = 0 := pr_zero p fun a ha => by
  rw [law_eq, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves h _ r hr
end Ends

def lifted : Generic.Forger p1 e1 := pad p1 e1 ((form tag).lift (thief tag)) ∅
theorem lifted_corrupt : (lifted tag).corrupt = ∅ := union_empty _
theorem lifted_run (v) : (lifted tag).run v = .draw (form tag).dealt fun k =>
    if (form tag).Ok k 0 (text tag) (words tag ((form tag).shown (thief tag) k)) then
      .ask (i0, []) fun p => .ret ([0], saw (some p)) else .ret ([0], saw none) := by
  refine congrArg (Prog.draw _) (funext fun k => ?_)
  show Prog.via _ (Prod.fst <$> Prog.bind ((form tag).replies (thief tag) (fun c => pure ((form tag).plain k c))
    (fun i msg _ => call (R := fun _ => Fin p1.m → ZMod e1.P) (i, msg)) ⟨(), (), (), (), []⟩
    (.sign i0 [] ones (words tag ((form tag).shown (thief tag) k))) ⟨[], [], [], []⟩) _) = _
  erw [reply]
  split
  · exact congrArg (Prog.bind · _) (if_neg (by simp))
  · rfl
/-- Under simulated answers the forger never sees the key. -/
theorem blind (pk) : Leaves (fun r => r.1.2 = false) (simulation p1 e1 (lifted tag) pk) := by
  intro kp ct shC
  show Leaves _ (simulationWith p1 e1 (lifted tag) pk kp.1 ct shC)
  unfold simulationWith
  rw [lifted_run, lifted_corrupt]
  intro k
  show Leaves _ (Prog.serve _ (ite _ _ _) _ >>= _)
  split
  · simp only [Prog.serve, simAnswer, notMem_empty, if_false]
    intro sg e
    refine decide_eq_false fun h => ?_
    have h' := congrFun (Option.some.inj h) (0 : Fin 1)
    have z : (e (0 : Fin 1)).val = 0 := Nat.lt_one_iff.1 (e (0 : Fin 1)).isLt
    have hb : (p1.Bsm : ℤ) = 0 := rfl
    simp [z, hb] at h'
    exact absurd h' (show ¬ ((0 : ZMod 2) = 1) by decide)
  · exact rfl
theorem no_terms : mark.Γ.euf .closed (toSigner p1 e1 (lifted tag)) + loss p1 e1 0 1 (lifted tag) ≤ 0 := by
  have s1 : Leaves (fun r : Bytes × Bool => r.2 = false) (toSigner p1 e1 (lifted tag) ()) :=
    ends_bind (P := fun r : (Bytes × Bool) × List Bytes => r.1.2 = false) (ends_via (blind tag ()) _) fun _ h => h
  have h1 : mark.Γ.euf .closed (toSigner p1 e1 (lifted tag)) = 0 :=
    never (p := (toSigner p1 e1 (lifted tag) ()).serve (mark.Γ.oracle ()) [] >>= fun r =>
      pure (r.1.2 = true ∧ r.1.1 ∉ r.2.map Prod.fst))
      (ends_bind (ends_serve s1 _ _) fun r h w => Bool.false_ne_true (h.symm.trans w.1))
  have h2 : e1.cpa (toCpaA p1 e1) (toCpaD p1 e1 (lifted tag)) = 0 := sub_self _
  have s3 : Leaves Not (toPrf p1 e1 (lifted tag)) :=
    ends_bind (P := fun r : (Bytes × Bool) × List Bytes => r.1.2 = false) (ends_via (blind tag ()) _)
      fun r h w => Bool.false_ne_true (h.symm.trans w.1)
  have h3 : prf Env.closed (fun k x => pure (p1.prf k x)) (toPrf p1 e1 (lifted tag)) ≤ 0 :=
    sub_nonpos.2 ((never (ends_bind (ends_any (sample (unif Unit))) fun _ _ => ends_via s3 _)).trans_le (Env.pr_nonneg _ _))
  simp only [loss, h1, h2]
  simpa using h3
theorem premises : mark.Hedged ∧ Premises p1 e1 0 1 (lifted tag) := by
  refine ⟨fun _ _ _ => (law_pure _).trans (PMF.map_const _ _).symm, fun _ _ _ _ _ _ _ _ _ j => ⟨0, le_rfl, ?_⟩,
    Nat.prime_two, by decide, by rw [lifted_corrupt]; rfl, fun v => ?_⟩
  · show (∑ l : Fin 1, (0 : ZMod 2) * _) = (if false = true then _ else 0) + (((Nat.factorial 1 ^ 2 : ℕ) * (0 : ℤ) : ℤ) : ZMod 2)
    simp
    exact zero_mul _
  · rw [lifted_run]
    intro k
    dsimp only
    split
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]

theorem no_pairs (pair : Member → Party → Prop) (bad C X) (h : ∀ e i, pair e i → e ∈ bad) : tagTerms tag pair bad C X = 0 :=
  sum_eq_zero fun n hn => by
    obtain ⟨e, i, -, hp, hb, -⟩ := (mem_filter.1 hn).2
    exact absurd (h e i hp) hb
/-- **Control.** With (V) struck out, the bound of `WithTags` on forgery is false, under each function for tags, at counts that
fit the lists. -/
theorem needs_V (tag : Key → TagInput Vouched → Key) : ¬ ∀ (S : Signer) (K : Type) [Fintype K] [Nonempty K] (ρ : Params S K)
    (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) small (outside inside : Finset Member) hash n₁ n₂ light,
    let Λ := tagForm ρ E small tag outside inside hash n₁ n₂ light
    let pair (e : Member) (i : Party) := e ∈ outside ∪ inside ∧ i.val < ρ.N ∧ e ≠ member i
    n₁ ≤ #outside → n₂ ≤ #inside → 1 ≤ n₁ + n₂ →
    ∀ (A : Λ.Forger) Q' Qe Qj, Λ.Bounded A Q' Qe Qj → ∀ (B' Q : ℕ) (D : Finset (Fin ρ.N)), let B := pad ρ E (Λ.lift A) D
      S.Hedged → Premises ρ E B' Q B → Λ.chance A (·.won) ≤ S.Γ.euf .closed (toSigner ρ E B) + loss ρ E B' Q B +
        (Λ.clash A + tagTerms tag pair A.bad A.held (Λ.toVouchers A) + (#Λ.members * Q' + Qj) / 2 ^ 256) := by
  intro h
  have := h mark Unit p1 e1 (by decide) {128} ∅ apart 1 0 univ (by decide) le_rfl le_rfl (thief tag) 1 0 0
    (fun v => ⟨⟨Bool.toNat_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩) 0 1 ∅
    (premises tag).1 (premises tag).2
  have h0 : (form tag).clash (thief tag) = 0 :=
    never (ends_bind (ends_any ((form tag).toCollision (thief tag))) fun p _ w => w.1 (apart_inj w.2))
  let pair (e : Member) (i : Party) := e ∈ ({128} : Finset Member) ∪ ∅ ∧ i.val < p1.N ∧ e ≠ member i
  have h1 : tagTerms tag pair (thief tag).bad (thief tag).held ((form tag).toVouchers (thief tag)) = 0 :=
    no_pairs tag pair (thief tag).bad _ _ fun e i hp => (mem_union.1 hp.1).resolve_right (notMem_empty _)
  have h2 : #(form tag).members = 1 := (by decide : #(({128} : Finset Member) ∪ ∅) = 1)
  have h3 := no_terms tag
  change (form tag).chance (thief tag) (·.won) ≤ mark.Γ.euf .closed (toSigner p1 e1 (lifted tag)) + loss p1 e1 0 1 (lifted tag) +
    ((form tag).clash (thief tag) + tagTerms tag pair (thief tag).bad (thief tag).held ((form tag).toVouchers (thief tag)) +
      ((#(form tag).members : ℕ) * ((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) / 2 ^ 256) at this
  rw [h0, h1, h2, wins] at this
  have : (1 : ℝ) ≤ 1 / 2 ^ 256 := by push_cast at this; linarith
  norm_num at this

end LowerBounds.Generic.Outside.Control
