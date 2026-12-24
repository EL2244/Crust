import Aggregate.Flat.Proof.DigestComplete
import Aggregate.Flat.Proof.Hashed.LiveFlat
open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Inner.FrontProof Aggregate.Iop.WordReading

/-! # Survival run by run for the ring rounds with a digest, and the flat form with a digest -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Hashed
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.BoolProof Aggregate.Flat Aggregate.Flat.Boolean Aggregate.Flat.DigestRing
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

/-- The chance of a run whose nonce has the grinding value `g`, if it has one. -/
def gpass : Option ℕ → ℚ
  | none => 1
  | some a => Iop.pass a

theorem sv_drawn {T C : Type} [Fintype C] [Nonempty C] {R : T → Prop} {k : C → Prot T} {ks : List ℚ} {g : Option ℕ}
    (hg : ∀ a ∈ g, a % 64 ≤ 56) (h : ∀ c, SurvBy R ks (k c)) : SurvBy R (gpass g :: ks) (drawn g C k) := by
  cases g with
  | none => exact sv_draw le_rfl h
  | some a => exact sv_ground (hg a rfl) h

namespace SealRing
variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}
  {g : Option ℕ}

theorem both_sv (rA : Function.Surjective A.read) (rB : Function.Surjective B.read) (hg : ∀ a ∈ g, a % 64 ≤ 56)
    {step Tr Tr'} (h : Keeps step Tr) (h' : Keeps (fun _ => after) Tr') : ∀ k q q',
    SurvBy (fun o => o.1.1 = Tr 0 o.1.2 ∧ o.2.1 = Tr' 0 o.2.2) (List.replicate k (gpass g))
      (bothRounds A B g step (List.range k).reverse ((Tr k q, q), Tr' k q', q'))
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | k + 1, q, q' => by
    rw [List.range_succ, List.reverse_append]
    obtain ⟨m₁, m₂, e⟩ := h k q
    obtain ⟨n₁, n₂, e'⟩ := h' k q'
    obtain ⟨a₁, rfl⟩ := rA m₁
    obtain ⟨a₂, rfl⟩ := rA m₂
    obtain ⟨b₁, rfl⟩ := rB n₁
    obtain ⟨b₂, rfl⟩ := rB n₂
    refine sv_send ((a₁, a₂), b₁, b₂) (sv_drawn hg fun x => ?_)
    have := both_sv rA rB hg h h' k (Function.update q k (A.draw x.1)) (Function.update q' k (B.draw x.2))
    rw [← e, ← e'] at this
    exact this
theorem digits_sv (rB : Function.Surjective B.read) {Tr} (h : Keeps (fun _ => after) Tr) : ∀ k q,
    SurvBy (fun o => o.1 = Tr 0 o.2) (List.replicate k 1) (digitRounds B (List.range k).reverse (Tr k q, q))
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, q => by
    rw [List.range_succ, List.reverse_append]
    obtain ⟨n₁, n₂, e⟩ := h k q
    obtain ⟨b₁, rfl⟩ := rB n₁
    obtain ⟨b₂, rfl⟩ := rB n₂
    refine sv_send (b₁, b₂) (sv_draw le_rfl fun x => ?_)
    have := digits_sv rB h k (Function.update q k (B.draw x))
    rw [← e] at this
    exact this

variable {S : Digested} {z : ℕ → ℕ → W}

theorem rounds_sv2 (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (rA : Function.Surjective A.read)
    (rB : Function.Surjective B.read) (hS : S.Ok) (hg : ∀ a ∈ g, a % 64 ≤ 56) (h0 : ∀ j i, rows A S z j i = 0) (ho : S.Opens z)
    (t r : ℕ → F) (ρ : G) : SurvBy (fun o => S.Summed A B o z)
      (List.replicate S.n (gpass g) ++ (List.replicate 8 (gpass g) ++ (List.replicate 4 1 ++ []))) (S.rounds A B g t r ρ) := by
  obtain ⟨-, h4, hn, hs⟩ := sizes hS
  have hΦ : FrontProof.Deg 2 fun xs => cube (last A S z r xs) 8 0 := FrontProof.Deg.sum _ fun u _ => deg_last_xs A S z r _
  have first := both_sv rA rB hg (keeps_slots hΦ t)
    (keeps_plain (deg_onPlaces (n := S.n) (T := S.factor B ρ) (T' := digits G S z))) S.n 0 0
  have s₁ : cube (fun q => both S.n t q * cube (last A S z r q) 8 0) S.n 0 = 0 := sum_eq_zero fun j hj => by
    beta_reduce
    rw [last_bool A S z r hs (mem_range.1 hj)]
    simp [h0]
  have s₂ := start_eq B S z hS.2.2 ρ
  rw [sum_eq_zero (s := range 4096) (f := fun v => (_ + _) * ρ ^ v) fun v hv => by
    rw [sub_eq_zero.2 (show _ + (err S z 0 v : ZMod p) = conv S z 0 v from ho 0 v (mem_range.1 hv)),
      sub_eq_zero.2 (show _ + (err S z 1 v : ZMod p) = conv S z 1 v from ho 1 v (mem_range.1 hv))]
    simp, sub_eq_zero] at s₂
  beta_reduce at first
  rw [s₁, ← s₂] at first
  refine sv_bind (fun a ha => ?_) first
  rw [cube_zero, cube_zero, both, prod_range_zero, one_mul] at ha
  rw [ha.1, ha.2]
  refine sv_bind (fun b hb => ?_) (both_sv rA rB hg (keeps_plain (deg_last_xu A S z r a.1.2))
    (keeps_plain (deg_onDigits (n := S.n) (T := S.factor B ρ) (T' := digits G S z) a.2.2)) 8 0 0)
  rw [cube_zero, cube_zero] at hb
  rw [hb.2]
  refine sv_bind (ks' := []) (fun c hc => ?_) (digits_sv rB (keeps_plain ((deg_yg (n := S.n) (T := S.factor B ρ) a.2.2 b.2.2).mul
    (deg_yg (n := S.n) (T := digits G S z) a.2.2 b.2.2))) 4 0)
  let o : Sums F G := ⟨0, S.weight A r a.1.2 b.1.2, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩
  let v : Fin (2 ^ S.r) → Fin (A.d + B.d) → Word := fun y t => ⟨_, sums_lt (z := z) hA hB hS o y t⟩
  have hv : S.Summed A B ⟨fun y t => (point (point v y) t).val, S.weight A r a.1.2 b.1.2, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩ z :=
    fun y hy t ht => by
      simp only [point, dif_pos hy, dif_pos ht, v]
      rfl
  have l := summed_left hA h4 hn hv
  have l' := summed_right hB h4 hn hv
  dsimp only at l l'
  refine sv_send v (sv_check ?_ (sv_check ?_ (sv_ret hv)))
  · rw [l, hb.1, last]; ring
  · rw [l', hc, cube_zero]; rfl

/-- **The ring rounds with a digest,** run by run, for any two fields and nonces. -/
theorem ring_sv (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (rA : Function.Surjective A.read) (rB : Function.Surjective B.read)
    (hS : S.Ok) {g₁ g₂ : ℕ} (h₁ : g₁ % 64 ≤ 56) (h₂ : g₂ % 64 ≤ 56) (hg : ∀ a ∈ g, a % 64 ≤ 56)
    (hr : ∀ j < S.s, S.Ring j (z j)) (hsp : ∀ j, S.s ≤ j → Spare (z j)) (ho : S.Opens z) :
    SurvBy (fun o => S.Summed A B o z) (Iop.pass g₁ :: Iop.pass g₂ ::
      (List.replicate S.n (gpass g) ++ (List.replicate 8 (gpass g) ++ (List.replicate 4 1 ++ [])))) (S.ringTwo A B g₁ g₂ g) ∧
    SurvBy (fun o => S.Summed A B o z) (Iop.pass g₁ ::
      (List.replicate S.n (gpass g) ++ (List.replicate 8 (gpass g) ++ (List.replicate 4 1 ++ []))))
      (S.ringOne A B g₁ g) := by
  have h := rounds_sv2 hA hB rA rB hS hg (fun j i => (lt_or_ge j S.s).elim (fun hj => rows_zero hj (hr j hj) i)
    fun hj => spare_rows hj (hsp j hj) i) ho
  exact ⟨sv_ground h₁ fun _ => sv_ground h₂ fun _ => h _ _ _, sv_ground h₁ fun _ => h _ _ _⟩

end SealRing

/-! ## The flat form with a digest at 142 bits -/

section
open Aggregate.Flat.Live Aggregate.Flat.Link Aggregate.Iop.Inner.Trees Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Fields (K E2 E4 lam)
variable {S : Digested}
open Aggregate.Iop.Inner.Link Aggregate.Flat.Link in
theorem digestLink_sv (h : S.Ok) {o : Sums Flat.F G} {z : ℕ → ℕ → W} (ho : S.Summed six Flat.four o z) :
    SurvBy (fun l : Link E2 => OnBlock S.n l z) (Iop.pass 18 :: List.replicate (WordReading.rounds S.linkSteps - 1) (Iop.pass 16 * (63 / 64))) (S.link o) := by
  have hp := digest_pub h
  obtain ⟨h4, -⟩ := Flat.Link.sizes hp
  have hr := WordReading.follows_rounds (follows_digestLink h o)
  refine sv_ground (by norm_num) fun d => ?_
  rw [← List.map_replicate]
  refine sv_grind (by norm_num) (sv_of_nd (by norm_num) ?_ (rounds_grind (by norm_num) (rounds_ground (by norm_num) hr d)))
  let power (f : ℕ → ℕ) : E4 := ∏ t : Fin 10, d.1 t ^ f t
  let H₁ (l : ℕ) : E4 := ∏ t ∈ range 6, point d.1 t ^ S.power six Flat.four o l t
  let H₂ (l : ℕ) : E4 := ∏ t ∈ range 4, point d.1 (6 + t) ^ S.power six Flat.four o l (6 + t)
  have hH : (fun l => H₁ l * H₂ l) = fun l => power (S.power six Flat.four o l) := funext fun l => prod_ten _ _
  have := layers_pass (nr := S.r) (T := nibbles (S.data z) fun l => power (S.power six Flat.four o l)) (by omega)
    (layers (S.wide + 4)) 0 (join S.r (fun y => power (o.V y)) (point d.2.1), d.2.2, point d.2.1) ?_
  · rw [layers_sum, zero_add] at this
    refine nd_bind (fun c hc => ?_) this
    have hb := bottomWith_passes (nr := S.r) (w := S.wide) (tail := digestTail S.wide H₁ H₂) (by omega) (by unfold Pub.wide; omega) (S.data z)
      (fun l => H₁ l * H₂ l) (fun q _ hk => digestTail_passes H₁ H₂ q hk) c (by rwa [hH])
    refine nd_bind (R := Bits S.r S.wide (S.data z)) (fun b hb hn => ?_) hb
    exact doomed_ret.1 hn (onBlock_of_bits hp hb)
  · refine (join_eq _ _ _).trans (sum_congr rfl fun i hi => ?_)
    rw [pow_zero, sum_range_one, show ∀ p : ℕ → E4, eqv 0 p 0 = 1 from fun _ => prod_range_zero _, mul_one]
    exact congrArg _ ((prod_congr rfl fun (t : Fin 10) _ => congrArg (d.1 t ^ ·) (ho i (mem_range.1 hi) t t.2)).trans
      (digest_root_eq o z d.1 i).symm)

theorem digestFront_sv (h : S.Ok) {T : ℕ → K} (hT : S.Honest T) :
    SurvBy (fun o => ∑ y ∈ range (2 ^ (S.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) (S.grinds.map odds) S.front := by
  have hp := digest_pub h
  have hn : 6 ≤ S.n := by have := hp.1; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this; omega
  have e : S.grinds.map odds = (Iop.pass 8 :: Iop.pass 8 :: (List.replicate S.n (gpass (some 6)) ++ (List.replicate 8 (gpass (some 6)) ++
      (List.replicate 4 1 ++ [])))) ++ ((Iop.pass 18 :: List.replicate (WordReading.rounds S.linkSteps - 1) (Iop.pass 16 * (63 / 64))) ++
      (([Iop.pass 18, Iop.pass 19, Iop.pass 21] ++ List.replicate (WordReading.rounds S.booleanSteps - 3) (Iop.pass 16 * (63 / 64))) ++
      [Iop.pass (powG 6)])) := by
    simp only [Digested.grinds, List.map_append, List.map_cons, List.map_replicate, List.map_nil, odds, gpass, List.replicate_add,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil, show powG 6 = 17 by decide,
      show List.replicate 4 (1 : ℚ) = [1, 1, 1, 1] from rfl]
    norm_num [Iop.pass, eighths]
  rw [e]
  refine sv_bind (fun o ho => sv_bind (fun l hl => sv_bind (fun c hc => Boolean.switch_sv S.toPub hn T c hc)
    (Boolean.boolean_sv S.toPub (slotOf S.n T) hp.2.2 (fun i j hj => if_neg (not_lt.2 hj)) l hl (fun j _ => ?_) fun cs cw => ?_))
    (digestLink_sv h ho)) (SealRing.ring_sv six_ok four_ok readF_surj four_surj h
      (by norm_num) (by norm_num) (fun _ e => by cases e; norm_num) (fun j hj => (hT.1.1 j hj).2.2) hT.2.1 hT.1.2).1
  · by_cases hj : j < S.s
    · rw [inSlot_eq S.toPub hj]; exact (hT.1.1 j hj).1
    · rw [show S.bool8.inSlot j = Slot.Each.remap circuit (fun _ _ => 0) fun _ => 0 by simp [Bool8.inSlot, Pub.bool8, hj]]
      exact spare_ok (hT.2.1 j (not_lt.1 hj))
  · refine (onMu_iff S.toPub hp.2.2 _ cs cw).2 (sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun j _ =>
      mul_eq_zero_of_right _ ?_))
    have hi : i < 16 := mem_range.1 hi
    unfold gap
    by_cases hj : j < S.s
    · rw [if_pos hj]
      by_cases h8 : i < 8
      · rw [(hT.1.1 j hj).2.1 ⟨i, h8⟩, point, dif_pos h8, CharTwo.add_self_eq_zero]
      · rw [show 8176 + i = 8184 + (i - 8) by omega, hT.2.2 j hj _ (by omega), point, dif_neg h8]
        exact CharTwo.add_self_eq_zero _
    · rw [if_neg hj, hT.2.1 j (not_lt.1 hj) _ (by omega)]
      simp [Fields.word]

end

/-- **The runs of the flat form with a digest.** As `FlatRuns`, for valid signatures and their digest. -/
def DigestRuns : Prop := Honestly fun T x => ∀ y ∈ (withDigest T).systems.lookup x.byte.val, ∀ l ∈ y.2.2.head?, ∃ W f,
  (x.data T y).Holds W ∧ Honest cm (y.1 + 13) l W f ∧
  (∀ r t, (x.slots + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ t → f r t = 0) ∧
  SurvBy (fun _ => True) (honestCheck (2 ^ 128) 5 (kind y) ((x.data T y).grinds.map odds))
    (outerCheck 5 Reader.cm (kind y) (x.data T y).front fun r t => algebraMap K E2 (f r t))

open Aggregate.Reader Aggregate.Iop.Fields Aggregate.Flat.Live in
theorem digestRuns : DigestRuns := Flat.slots.mono fun T x ⟨hx, z, h1, h2, h3, h4, h5⟩ y hy l hl => by
  have hm := mem_of_lookup (l := (withDigest T).systems) hy
  obtain ⟨⟨n6, k6⟩, gq⟩ := (by decide +kernel : ∀ x ∈ (withDigest 0).systems,
    (6 ≤ x.2.1 ∧ (x.2.2.2.head?.map Lv.k = some 6)) ∧ ∀ l ∈ x.2.2.2, (1 / 2 ^ 25 : ℚ) < Iop.pass l.gq) _ ((digest_twin T 0).1 ▸ hm)
  replace n6 : 6 ≤ y.1 := n6
  have k6 : l.k = 6 := by simpa [Option.mem_def.1 hl] using k6
  have ok := (digest_ok (T := T) hx hy).1
  have e : slotOf y.1 (Live.tableOf y.1 z) = z := funext₂ fun j i => by
    rw [slot_tableOf n6]
    split_ifs
    exacts [rfl, (h2 j i (by omega)).symm]
  have holds : (x.data T y).Holds (Live.tableOf y.1 z) := by
    refine ⟨fun j hj => ?_, ?_⟩
    · show circuit.check (slotOf y.1 _ j) ∧ (x.toClaim.data y).Mu j (slotOf y.1 _ j) ∧ (x.toClaim.data y).Ring j (slotOf y.1 _ j)
      rw [e]; exact ⟨(h1 j hj).1, (h1 j hj).2 y⟩
    · show (x.data T y).Opens (slotOf y.1 _)
      rw [e]; exact h5 y
  have zero : ∀ i, x.slots ≤ 2 ^ (y.1 - 6) * (i / 2 ^ (y.1 + 7)) → Live.tableOf y.1 z i = 0 := fun i hi => by
    rw [Live.tableOf, h4 _ (by omega)]
    simp [Fields.word]
  have p : 0 < 2 ^ (y.1 - 6) := by positivity
  have n7 : y.1 + 13 - l.k = y.1 + 7 := by omega
  have honest : Honest Fields.cm (y.1 + 13) l (Live.tableOf y.1 z) fun r t =>
      enc (y.1 + 7) (fun j => Live.tableOf y.1 z (t * 2 ^ (y.1 + 7) + j)) (Fields.cm r) := by
    refine ⟨fun i hi => zero i (le_trans ok.2.2 ?_), fun _ _ _ _ => by rw [n7]⟩
    calc (2 : ℕ) ^ y.1 = 2 ^ (y.1 - 6) * 2 ^ 6 := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [← pow_add, add_comm, add_assoc]))
  refine ⟨_, _, holds, honest, fun r t ht => sum_eq_zero fun j hj => ?_, ?_⟩
  · beta_reduce
    rw [zero _ ?_, zero_mul]
    rw [mul_comm t, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (mem_range.1 hj), add_zero]
    have := Nat.lt_mul_div_succ (x.slots + 2 ^ (y.1 - 6) - 1) p
    have := Nat.mul_le_mul_left (2 ^ (y.1 - 6)) ht
    rw [Nat.mul_succ] at *
    omega
  · obtain ⟨rest, hr⟩ : ∃ rest, y.2.2 = l :: rest := List.head?_eq_some_iff.1 hl
    have := open_each_complete K E2 5 (1 / 2 ^ 142) Fields.cm (kind y) l rest _ _ _ _ hr
      (by rw [fintypeCard_E2]; exact ((digest_numbers T).2 _ hm).2.2.2) honest (digestFront_sv ok ⟨holds,
      fun j hj => by show Spare (slotOf y.1 _ j); rw [e]; exact h3 j hj,
      fun j _ i _ => by show slotOf y.1 _ j _ = 0; rw [e]; exact h2 j _ (by omega)⟩)
    rwa [fintypeCard_E2] at this

end Aggregate.Hashed
