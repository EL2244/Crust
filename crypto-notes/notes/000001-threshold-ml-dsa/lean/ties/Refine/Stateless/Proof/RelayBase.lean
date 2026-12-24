import Refine.Stateless.Proof.RelayDefs
import Refine.Stateless.Proof.Readings
import Common.Tools.Ring
/-! # Tags by linearity, and the listed attempts -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf)
open Refine.Nunatak (H)
open nunatak_stateless (Abort)

variable {a : Rho × Mat} {s : Pair} {J : Party} {n : Named} {Z : Seals} {key : Party → KeyPiece} {F : Pieces}
  {κ : Party → Party → TagKey}

/-! ## Linearity -/

theorem polys_sum {ι : Type} (I : Finset ι) (x : ι → Vec 5 Fq) (y : ι → Vec 6 Fq) :
    ∑ i ∈ I, polys (x i) (y i) = polys (∑ i ∈ I, x i) (∑ i ∈ I, y i) := by
  funext p k; cases p <;> simp [polys, Finset.sum_apply]
theorem polys_smul (z : Fq) (x : Vec 5 Fq) (y : Vec 6 Fq) : z • polys x y = polys (z • x) (z • y) := by
  funext p k; cases p <;> simp [polys]
theorem scale_intSmul {n : ℕ} (z : ℤ) (c : Fin 256 → ℤ) (v : Vec n Fq) : scale (z • c) v = (z : Fq) • scale c v := by
  funext i; simp only [scale, ringMul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_sum]
  exact sum_congr rfl fun e _ => by split_ifs <;> ring
theorem scale_sum_single {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n Fq) :
    ∑ k, (c k : Fq) • scale (Pi.single k 1) v = scale c v := by
  have hc : c = ∑ k, c k • (Pi.single k 1 : Fin 256 → ℤ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hc]
  induction (univ : Finset (Fin 256)) using Finset.induction_on with
  | empty => simp [zero_scale]
  | insert a I ha ih => rw [sum_insert ha, sum_insert ha, add_scale, ih, scale_intSmul]
theorem keyPart_sum (c : Fin 256 → ℤ) (s : KeyPiece) : ∑ k, (c k : Fq) • keyPart (Pi.single k 1) s = keyPart c s := by
  have h1 := scale_sum_single c s.1
  have h2 := scale_sum_single c s.2
  funext p j
  rw [Finset.sum_apply, Finset.sum_apply]
  cases p with
  | inl p =>
    simp only [keyPart, polys, Pi.smul_apply, smul_eq_mul]
    rw [← h1, Finset.sum_apply, nsmul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
  | inr p =>
    simp only [keyPart, polys, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    rw [← h2, Finset.sum_apply, nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
theorem applyChi_add (κ : TagKey) (p : Poly) (v w : Fin 256 → Fq) :
    applyChi κ p (v + w) = applyChi κ p v + applyChi κ p w := by
  funext r; simp [applyChi, mul_add, sum_add_distrib]
theorem applyChi_sum (κ : TagKey) (p : Poly) (c : Fin 256 → Fq) (v : Fin 256 → Fin 256 → Fq) :
    ∑ k, c k • applyChi κ p (v k) = applyChi κ p (∑ k, c k • v k) := by
  funext r; simp only [applyChi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
/-- The prover's tag, from the item tags and the key tags, is the tag that the verifier expects on the response. -/
theorem prove_eq (κ : TagKey) (l : Dig) (i : Item) (c : Fin 256 → ℤ) (ξ : Polys) (s : KeyPiece) (ps : List Poly)
    (hps : ps.Nodup) :
    (ps.map fun r => itemTags κ l i ξ r + ∑ k, (c k : Fq) • keyTags κ s r k).sum =
      expectedTag κ l i c ps.toFinset (ξ + keyPart c s) := by
  rw [expectedTag, List.sum_toFinset _ hps]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  have : ∑ k, (c k : Fq) • keyTags κ s r k = applyChi κ r (keyPart c s r) + ∑ k, (c k : Fq) • κ.2.1 r k := by
    have e1 : ∑ k, (c k : Fq) • keyTags κ s r k =
        ∑ k, (c k : Fq) • applyChi κ r (keyPart (Pi.single k 1) s r) + ∑ k, (c k : Fq) • κ.2.1 r k := by
      rw [← Finset.sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [keyTags, smul_add]
    have e2 : keyPart c s r = ∑ k, (c k : Fq) • keyPart (Pi.single k 1) s r := by
      rw [← keyPart_sum c s, Finset.sum_apply]; rfl
    rw [e1, applyChi_sum, e2]
  rw [this, itemTags, Pi.add_apply, applyChi_add]; abel

theorem expectedTag_congr {κ : TagKey} {l : Dig} {i : Item} {c : Fin 256 → ℤ} {ps : Finset Poly} {v w : Polys}
    (h : ∀ r ∈ ps, v r = w r) : expectedTag κ l i c ps v = expectedTag κ l i c ps w :=
  sum_congr rfl fun r hr => by rw [h r hr]
theorem claimBytes_congr {ps : List Poly} {v w : Polys} {τ : Tag} (h : ∀ r ∈ ps, v r = w r) :
    claimBytes ps v τ = claimBytes ps w τ := by
  unfold claimBytes
  suffices e : (ps.flatMap fun r => bitPack 23 fun k => (v r k).val) = ps.flatMap fun r => bitPack 23 fun k => (w r k).val from
    congrArg (· ++ Refine.Nunatak.tagBytes τ) e
  induction ps with
  | nil => simp only [List.flatMap_nil]
  | cons r l ih =>
    have e1 := h r (List.mem_cons_self ..)
    have e2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, e1, e2]

theorem keyPart_sum' {ι : Type} (I : Finset ι) (c : Fin 256 → ℤ) (k : ι → KeyPiece) :
    ∑ j ∈ I, keyPart c (k j) = keyPart c (∑ j ∈ I, k j) := by
  funext r x
  rw [Finset.sum_apply, Finset.sum_apply]
  cases r with
  | inl r =>
    simp only [keyPart, polys, Prod.fst_sum, scale_sum, Finset.sum_apply, Pi.smul_apply, ← Finset.smul_sum]
  | inr r =>
    simp only [keyPart, polys, Prod.snd_sum, scale_sum, Finset.sum_apply, Pi.neg_apply, Pi.smul_apply,
      ← Finset.smul_sum, Finset.sum_neg_distrib]
/-- The total is the shift and the four parts. -/
theorem total_eq (T : Truth s J n key F κ) (mu : Bytes) (i : Item) :
    (truthAt a s key F κ mu).total i = polys 0 (fun k => ((shiftOf a.2 ((truthAt a s key F κ mu).g i.1) k).val : Fq)) +
      ∑ j, (truthAt a s key F κ mu).part j i := by
  simp only [truthAt, trueValues, partOf, Finset.sum_add_distrib]
  rw [keyPart_sum', T.keySum]
  funext r x
  cases r with
  | inl r =>
    simp only [polys, Pi.add_apply, Finset.sum_apply, itemPart, keyPart, trueView, viewOf, Pi.zero_apply, zero_add,
      nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  | inr r =>
    simp only [polys, Pi.add_apply, Finset.sum_apply, itemPart, keyPart, trueView, viewOf, Pi.neg_apply,
      nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
    ring

theorem part_eq (p : Passed) (W j : Party) (i : Item) :
    (settingAt a s J key F κ p W).part j i = (truthAt a s key F κ (muAt a (image a.2 s) p.s)).part j i := rfl
/-- What an honest evaluator finds from a claim is what the model's W finds. -/
theorem seen_eq (T : Truth s J n key F κ) (p : Passed) (W : Party) (i : Item) (cl : Claim) :
    (settingAt a s J key F κ p W).seen i cl = seen (truthAt a s key F κ (muAt a (image a.2 s) p.s)) W i cl := by
  have ht := total_eq (a := a) T (muAt a (image a.2 s) p.s) i
  funext r x
  simp only [Setting.seen, Setting.own, seen]
  rw [ht, ← Finset.add_sum_erase _ _ (Finset.mem_univ W)]
  simp only [part_eq, Pi.add_apply]
  simp only [settingAt, Pi.sub_apply, Pi.add_apply]
  abel

/-! ## The model's replies -/

section Respond
variable (H' : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J' : Party) (V : Bytes → Values)
  (held : Bytes → Party → Item → Poly → Tag) (S : Session) (b : Book)
theorem respond_step6 : respond H' A pk t J' V held (.step6 S) b =
    (if S ∈ b.passed ∧ S.E₂ ≠ J' then some (send6 (V (muOf H' pk S.msg)) S) else none, b) := rfl
theorem respond_check (W : Party) (l : List (Item × Claim)) : respond H' A pk t J' V held (.check S W l) b =
    (if S ∈ b.passed ∧ (W = S.E₁ ∨ W = S.E₂) ∧ W ≠ J' then some (okCount (V (muOf H' pk S.msg)) S W l) else none, b) := rfl
theorem respond_step7 (m6 : Claims) : respond H' A pk t J' V held (.step7 S m6) b =
    let v := V (muOf H' pk S.msg)
    let m6 := if S.E₂ = J' then m6 else send6 v S
    if S ∈ b.passed ∧ S.E₁ ≠ J' ∧ Takes6 v S m6 then
      (some (send7 H' pk t v S m6), b.give S.E₁ (S.label H' pk) (facts7 H' pk t v S m6))
    else (none, b) := rfl
theorem respond_step8 (m7 : Claims) : respond H' A pk t J' V held (.step8 S m7) b =
    let v := V (muOf H' pk S.msg)
    let m7 := if S.E₁ = J' then m7 else send7 H' pk t v S (send6 v S)
    if S ∈ b.passed ∧ S.E₂ ≠ J' ∧ Takes7 H' pk t v S m7 then
      (some (send8 v S m7), b.give S.E₂ (S.label H' pk) (Sessions.facts8 v S m7))
    else (none, b) := rfl
theorem respond_step9 (m6 : Claims) (m8 : Finals) : respond H' A pk t J' V held (.step9 S m6 m8) b =
    let v := V (muOf H' pk S.msg)
    let m6 := if S.E₂ = J' then m6 else send6 v S
    let m8 := if S.E₂ = J' then m8 else send8 v S (send7 H' pk t v S m6)
    if S ∈ b.passed ∧ S.E₁ ≠ J' ∧ Takes6 v S m6 ∧ Takes8 H' pk t v S m6 m8 ∧ Sound9 H' A pk t v S m6 m8 then
      (some (send9 H' A pk t v S m6 m8), b.give S.E₁ (S.label H' pk) (facts9 H' pk t v S m6 m8))
    else (none, b) := rfl
end Respond

theorem sem_bookHost_ask (a : Rho × Mat) (s : Pair) (J : Party) (key : Party → KeyPiece) (F : Pieces)
    (κ : Party → Party → TagKey) (x : Ask) (N : Notes) (b : Book) :
    sem (bookHost a s J key F κ) (ask x) N b =
      pure ((.ok (respond H a.2 (.of a (image a.2 s)) (image a.2 s) J (truthAt a s key F κ) (heldAt a J F κ) x b).1, N),
        (respond H a.2 (.of a (image a.2 s)) (image a.2 s) J (truthAt a s key F κ) (heldAt a J F κ) x b).2) := rfl

/-! ## The listed attempts -/

theorem other_E₁ {s : Listing} : s.model.other s.model.E₁ = s.model.E₂ := by simp [Session.other]
theorem other_E₂ {s : Listing} (h : s.Valid) : s.model.other s.model.E₂ = s.model.E₁ := by
  unfold Session.other; rw [if_neg]; intro e
  obtain ⟨-, h1, h2, -, -, h12, -⟩ := h
  exact h12 (by simpa [Listing.model, Fin.ext_iff, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using e.symm)

/-! ## Step 6 -/


/-- An honest prover writes the claim on piece W with the tag that the setting of the prover shows. -/
theorem written_eq (T : Truth s J n key F κ) {p : Passed} {N : Notes} {b : Book} (G : Good a s key F κ p N b) {P : Party}
    (hP : P ≠ J) {i : Item} (hi : i ∈ p.s.listed) {ps : List Poly}
    (hps : ps.Nodup) (v : Polys) (hv : ∀ r ∈ ps, v r = (settingAt a s J key F κ p P).part (p.s.model.other P) i r) :
    written a (image a.2 s) J n p P (p.s.model.other P) i ps v = (settingAt a s J key F κ p P).shows i ps := by
  set L := settingAt a s J key F κ p P
  have hc : chalAt a (image a.2 s) p i = L.c i := by
    simp only [chalAt, L, Setting.c, settingAt, Setting.mu, muAt, G.w1 i hi]
  have hv' : ∀ r ∈ ps.toFinset, v r = L.part L.other i r := fun r hr => hv r (List.mem_toFinset.mp hr)
  rw [written, Setting.shows, claimBytes_congr hv, ← T.tagsNamed P _ hP, hc, expectedTag_congr hv']
  set o := p.s.model.other P
  set l := label (muAt a (image a.2 s) p.s)
  set ξ := itemPart a.2 ((F l i.1).1 o) ((F l i.1).2 i.2 o)
  set e := if p.s.model.D = J then (ps.map fun r => p.err P (maskAt i r) r).sum else 0
  have key : (ps.map fun r => L.dealt i r + ∑ k, (L.c i k : Fq) • L.U r k).sum =
      expectedTag (κ P o) l i (L.c i) ps.toFinset (ξ + keyPart (L.c i) (key o)) + e := by
    have h1 : ∀ r ∈ ps, L.dealt i r + ∑ k, (L.c i k : Fq) • L.U r k =
        (itemTags (κ P o) l i ξ r + ∑ k, (L.c i k : Fq) • keyTags (κ P o) (key o) r k) +
          (if p.s.model.D = J then p.err P (maskAt i r) r else 0) := fun r _ => by
      show itemTags (κ P o) l i ξ r + _ + ∑ k, (L.c i k : Fq) • keyTags (κ P o) (key o) r k = _
      abel
    rw [List.map_congr_left h1, List.sum_map_add, prove_eq _ _ _ _ _ _ _ hps]
    congr 1
    simp only [e]; split_ifs <;> simp
  rw [key]; rfl

/-- Step 6 of the honest E₂, as the relay writes the model's message. -/
theorem bytes6_send6 (T : Truth s J n key F κ) {p : Passed} {N : Notes} {b : Book} (G : Good a s key F κ p N b)
    (h : p.s.model.E₂ ≠ J) : bytes6 a (image a.2 s) J n p (send6 (truthAt a s key F κ (muAt a (image a.2 s) p.s)) p.s.model) =
      (settingAt a s J key F κ p p.s.model.E₂).step6 := by
  unfold bytes6 Setting.step6
  refine List.flatMap_congr fun i hi => ?_
  have hl := (lists_iff G.valid.1).2 hi
  simp only [send6, hl, if_true, Option.elim]
  rw [← other_E₂ G.valid.1]
  refine written_eq T G h hi (by decide) _ fun r hr => ?_
  have : r ∈ lowPolys := by
    simp only [lows, List.mem_map, List.mem_finRange, true_and] at hr
    obtain ⟨x, rfl⟩ := hr; simp [lowPolys]
  simp only [claimOf, this, if_true]; rfl

/-! ## The judge -/

/-- The value that the relay's judge tests a corrupt sender's claim on. -/
def foundAt (N : Notes) (p : Passed) (W : Party) (shown : Claims) (e : Entry) : Polys :=
  polys 0 (fun j => ((shiftOf a.2 (N.g (muAt a (image a.2 s) p.s, e.i.1)) j).val : Fq)) + e.claim.val +
    ∑ j ∈ univ.erase W, if j = J then (shown e.i).elim 0 (·.val)
      else partOf a.2 n.key n.pieces (muAt a (image a.2 s) p.s) (chalAt a (image a.2 s) p e.i) j e.i
/-- The relay's loop over entries from place m, with the count k of leading tags that hold. -/
def loopRes (test : Entry → Option Abort) : List Entry → ℕ → ℕ → Option Abort
  | [], _, _ => none
  | e :: l, m, k => if k ≤ m then some .Tag else (test e).or (loopRes test l (m + 1) k)
theorem loopRes_eq (test : Entry → Option Abort) (P : Entry → Prop) [DecidablePred P] (l : List Entry) (m : ℕ) :
    loopRes test l m (m + (l.takeWhile fun e => decide (P e)).length) =
      l.findSome? fun e => if P e then test e else some .Tag := by
  induction l generalizing m with
  | nil => rfl
  | cons e l ih =>
    by_cases h : P e
    · simp only [List.takeWhile_cons, h, decide_true, List.length_cons, loopRes, List.findSome?_cons, if_true]
      rw [if_neg (show ¬ (m + ((l.takeWhile fun e => decide (P e)).length + 1) ≤ m) by omega),
        show m + ((l.takeWhile fun e => decide (P e)).length + 1) = m + 1 + (l.takeWhile fun e => decide (P e)).length by omega, ih]
      cases test e <;> rfl
    · simp [h, loopRes]
theorem sem_loop (h : (x : Ask) → Book → world.Prog (x.Reply × Book)) (test : Entry → Option Abort) (k : ℕ)
    (f : Entry × ℕ → Run PUnit)
    (hf : ∀ x N b, sem h (f x) N b = pure ((if k ≤ x.2 then .error (some .Tag) else
      match test x.1 with | none => .ok () | some e => .error (some e), N), b))
    (l : List Entry) (m : ℕ) (N : Notes) (b : Book) :
    sem h ((l.zipIdx m).forM f) N b =
    pure ((match loopRes test l m k with | none => .ok () | some e => .error (some e), N), b) := by
  induction l generalizing m with
  | nil => rfl
  | cons e l ih =>
    rw [List.zipIdx_cons, sem_forM_cons, sem_bind, hf]
    by_cases hk : k ≤ m
    · simp [hk, loopRes]
    · cases hte : test e with
      | none => simp only [hk, hte, loopRes, if_false, Option.none_or, pure_bind]; exact ih (m + 1)
      | some x => simp [hk, hte, loopRes]

theorem okCount_listed {V : Values} {S : Session} {W : Party} (es : List Entry) (hl : ∀ e ∈ es, S.Lists e.i) :
    okCount V S W (es.map fun e => (e.i, e.claim)) =
      (es.takeWhile fun e => decide (V.ok (S.other W) W e.i e.claim)).length := by
  unfold okCount
  induction es with
  | nil => rfl
  | cons e l ih =>
    have h1 := hl e (List.mem_cons_self ..)
    have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    by_cases h : V.ok (S.other W) W e.i e.claim
    · simp only [List.map_cons, List.takeWhile_cons, h1, h, and_self, decide_true, if_true, List.length_cons, h2]
    · simp only [List.map_cons, List.takeWhile_cons, h1, h, and_false, decide_false, Bool.false_eq_true, if_false,
        List.length_nil]

theorem takeWhile_congr' {α : Type} {p q : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = q x) :
    l.takeWhile p = l.takeWhile q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.takeWhile_cons, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
theorem findSome?_congr' {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.findSome?_cons, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
theorem sem_body (h : (x : Ask) → Book → world.Prog (x.Reply × Book)) (k j : ℕ) (c : Prop) [Decidable c]
    (o : Option Abort) (fin : Prop) [Decidable fin] (N : Notes) (b : Book) :
    sem h (if k ≤ j then (throw (some Abort.Tag) >>= fun (_ : PUnit) =>
        if c then (o.elim (pure ()) (fun x => throw (some x)) >>= fun (_ : PUnit) => if fin then pure () else pure ())
        else if fin then pure () else pure ())
      else if c then (o.elim (pure ()) (fun x => throw (some x)) >>= fun (_ : PUnit) => if fin then pure () else pure ())
        else if fin then pure () else pure () : Run PUnit) N b =
    pure ((if k ≤ j then .error (some .Tag) else match (if c then o else none) with
      | none => .ok () | some e => .error (some e), N), b) := by
  by_cases hk : k ≤ j
  · simp only [hk, if_true, sem_bind, sem_throw]; rfl
  · simp only [hk, if_false]
    by_cases hc : c
    · cases o <;> by_cases hf : fin <;> simp [hc, hf]
    · by_cases hf : fin <;> simp [hc, hf]

/-- The relay's judge with nothing left to test after a release: the first refusal of the reading, as the evaluator finds it. -/
theorem judge_plain {p : Passed} {N : Notes} {b : Book} (G : Good a s key F κ p N b) {W : Party}
    (hW : W ≠ J) (hWe : W = p.s.model.E₁ ∨ W = p.s.model.E₂) (r : Reading) (shown : Claims)
    (hl : ∀ e ∈ r.1, e.i ∈ p.s.listed)
    (htest : ∀ e ∈ r.1, (settingAt a s J key F κ p W).Holds e →
      (if p.s.model.other W = J then
        e.claims (image a.2 s) (chalAt a (image a.2 s) p e.i) (p.w1 e.i) (foundAt (a := a) (s := s) (J := J) (n := n) N p W shown e)
      else none) = (settingAt a s J key F κ p W).tests e) :
    semB a s J key F κ (judge a (image a.2 s) J n p W r shown fun _ => pure ()) N b =
      pure ((match (settingAt a s J key F κ p W).refusal r with | none => .ok () | some e => .error (some e), N), b) := by
  set L := settingAt a s J key F κ p W
  set test : Entry → Option Abort := fun e => if p.s.model.other W = J then
    e.claims (image a.2 s) (chalAt a (image a.2 s) p e.i) (p.w1 e.i) (foundAt (a := a) (s := s) (J := J) (n := n) N p W shown e)
    else none
  have hok : ∀ e ∈ r.1, (truthAt a s key F κ (muOf H (PK.of a (image a.2 s)) p.s.model.msg)).ok (p.s.model.other W) W e.i e.claim ↔
      L.Holds e := fun e he => by
    simp only [trueValues, L, Setting.Holds, settingAt, Setting.c, Setting.mu, muAt]; rfl
  have hk := okCount_listed (V := truthAt a s key F κ (muOf H (PK.of a (image a.2 s)) p.s.model.msg)) (S := p.s.model) (W := W)
    r.1 fun e he => (lists_iff G.valid.1).2 (hl e he)
  have hloop := loopRes_eq test L.Holds r.1 0
  have hS := G.passed
  unfold judge
  simp only [sem_bind, sem_need, sem_get]
  rw [sem_bookHost_ask, respond_check, if_pos (And.intro hS (And.intro hWe hW))]
  simp only [pure_bind]
  rw [sem_loop _ test _ _ ?hf]
  case hf =>
    rintro ⟨e, j⟩ N' b'
    exact sem_body ..
  have hlen : okCount (truthAt a s key F κ (muOf H (PK.of a (image a.2 s)) p.s.model.msg)) p.s.model W
      (List.map (fun e => (e.i, e.claim)) r.1) = 0 + (r.1.takeWhile fun e => decide (L.Holds e)).length := by
    rw [hk, Nat.zero_add]
    exact congrArg List.length (takeWhile_congr' fun e he => by simp only [hok e he])
  have hfind : r.1.findSome? (fun e => if L.Holds e then test e else some .Tag) =
      r.1.findSome? (fun e => if L.Holds e then L.tests e else some .Tag) :=
    findSome?_congr' fun e he => by
      by_cases hh : L.Holds e
      · simp only [hh, if_true]; exact htest e he hh
      · simp only [hh, if_false]
  rw [hlen, hloop, hfind]
  simp only [Setting.refusal]
  cases hf : r.1.findSome? (fun e => if L.Holds e then L.tests e else some .Tag) with
  | some x => simp only [pure_bind, Option.some_or]
  | none =>
    simp only [pure_bind, Option.none_or]
    cases r.2 <;> rfl

end Refine.Stateless.Code
