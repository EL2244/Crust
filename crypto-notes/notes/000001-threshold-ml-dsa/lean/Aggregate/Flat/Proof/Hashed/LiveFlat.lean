import Aggregate.Flat.Proof.Fill.Join
import Aggregate.Flat.Proof.Hashed.Live
open Aggregate.Flat.DigestRing Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Inner.FrontProof Aggregate.Iop.WordReading

/-! # Survival run by run for the flat form with no digest -/

noncomputable section
namespace Aggregate.Hashed
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof Aggregate.Flat Aggregate.Flat.Boolean Aggregate.Flat.Live
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E2 E4 lam)
open Fips204 (real ml65 expandA pkDecode verifyInternal)

variable {S : Type} {R : S → Prop}

theorem passes_zero {g : ℕ} (hg : g / 64 < 8) : passes g ((0 : Word) : ℕ) := by
  refine ⟨by simp, ?_⟩
  simp only [Fin.val_zero, Nat.zero_div, Nat.zero_mod]
  unfold eighths
  interval_cases h : g / 64 <;> simp

theorem rounds_ground {C : Type} [Fintype C] [Nonempty C] {g : ℕ} (hg : g / 64 < 8) {k : C → Prot S} {m : ℕ}
    (h : Iop.Rounds (ground g C k) m) (c : C) : Iop.Rounds (k c) (m - 1) := by
  have : Iop.Rounds (check (passes g ((0 : Word) : ℕ)) (k c)) (m - 1) := h.2 (0, c)
  rwa [check, if_pos (passes_zero hg)] at this

theorem rounds_grind {g : ℕ} (hg : g / 64 < 8) : ∀ {p : Prot S} {m : ℕ}, Iop.Rounds (grind g p) m → Iop.Rounds p m
  | .done none, _, _ => trivial
  | .done (some _), _, h => h
  | .send _ _, _, h => fun x => rounds_grind hg (h x)
  | .chal _ _ _, _, h => ⟨h.1, fun c => by
      have : Iop.Rounds (check (passes g ((0 : Word) : ℕ)) (grind g (_ : Prot S))) _ := h.2 (0, c)
      rw [check, if_pos (passes_zero hg)] at this
      exact rounds_grind hg this⟩

/-! ## The ring rounds -/

theorem rounds_sv {step Tr} (h : Keeps (R := Flat.F) step Tr) :
    ∀ k p, SurvBy (fun o => o.1 = Tr 0 o.2) (List.replicate k (Iop.pass 6)) (ringRounds step (List.range k).reverse (Tr k p, p))
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, p => by
    rw [List.range_succ, List.reverse_append]
    obtain ⟨m₁, m₂, e⟩ := h k p
    obtain ⟨w₁, rfl⟩ := readF_surj m₁
    obtain ⟨w₂, rfl⟩ := readF_surj m₂
    refine sv_send (w₁, w₂) (sv_ground (by norm_num) fun x => ?_)
    have := rounds_sv h k (Function.update p k (drawF x))
    rw [← e] at this
    exact this

variable {P : Pub}
open Aggregate.Flat.DigestRing in
theorem ring_sv (h : P.Ok) {z : ℕ → ℕ → W} (h0 : ∀ j i, rows six P.bare z j i = 0) :
    SurvBy (fun o => P.Summed o z) ([Iop.pass 8, Iop.pass 8] ++ (List.replicate P.n (Iop.pass 6) ++ (List.replicate 8 (Iop.pass 6) ++ [])))
      P.ring := by
  have hr : 4 ≤ P.r ∧ P.r ≤ P.n + 4 := by have := Link.sizes h; omega
  refine sv_ground (by norm_num) fun tf => sv_ground (by norm_num) fun ρ => ?_
  set t := point (drawF ∘ tf)
  set r := point (drawF ∘ ρ)
  have hG : FrontProof.Deg 2 fun xs => cube (last six P.bare z r xs) 8 0 := FrontProof.Deg.sum _ fun u _ => deg_last_xs six P.bare z r _
  have h1 := rounds_sv (keeps_slots hG t) P.n 0
  have start : cube (fun p => both P.n t p * cube (last six P.bare z r p) 8 0) P.n 0 = 0 := sum_eq_zero fun j hj => by
    beta_reduce
    rw [show cube _ 8 0 = _ from last_bool six P.bare z r h.2.2 (mem_range.1 hj)]
    simp [h0]
  beta_reduce at h1
  rw [start] at h1
  show SurvBy _ (List.replicate P.n (Iop.pass 6) ++ (List.replicate 8 (Iop.pass 6) ++ [])) _
  refine sv_bind (fun a ha => ?_) h1
  rw [cube_zero, both, prod_range_zero, one_mul] at ha
  rw [ha]
  refine sv_bind (ks' := []) (fun b hb => ?_) (rounds_sv (keeps_plain (deg_last_xu six P.bare z r a.2)) 8 0)
  let o : Rows := ⟨0, P.weight r a.2 b.2, a.2, b.2⟩
  let v : Fin (2 ^ P.r) → Fin 6 → Word := fun y t => ⟨Link.sums P o z y t, Live.sums_lt h o z y t⟩
  have hs : P.Summed ⟨fun y t => (point (point v y) t).val, P.weight r a.2 b.2, a.2, b.2⟩ z := fun y hy t ht => by
    simp only [point, dif_pos hy, dif_pos ht, v]
    rfl
  refine sv_send v (sv_check ?_ (sv_ret hs))
  have := P.summed hr.1 hr.2 hs
  dsimp only at this
  rw [this, hb, cube_zero]
  show _ = ∑ m ∈ range 12, P.weight r a.2 b.2 m * segExt P.bare z m a.2 b.2 -
    524091 * (∑ j ∈ range P.s, eqR P.n a.2 j) * ∑ m ∈ range 5, P.weight r a.2 b.2 m +
    (∑ j ∈ range P.s, eqR P.n a.2 j) * ∑ k ∈ range 6, P.weight r a.2 b.2 (6 + k) + _ - _
  ring

/-! ## The link, the Boolean half and the switch -/

open Aggregate.Iop.Inner.Link Aggregate.Flat.Link in
theorem link_sv (h : P.Ok) {o : Rows} {z : ℕ → ℕ → W} (ho : P.Summed o z) :
    SurvBy (fun l : Link E2 => OnBlock P.n l z) (Iop.pass 18 :: List.replicate (WordReading.rounds P.linkSteps - 1) (Iop.pass 16 * (63 / 64))) (P.link o) := by
  obtain ⟨h4, -⟩ := Flat.Link.sizes h
  have hr := WordReading.follows_rounds (follows_link h o)
  refine sv_ground (by norm_num) fun d => ?_
  rw [← List.map_replicate]
  refine sv_grind (by norm_num) (sv_of_nd (by norm_num) ?_ (rounds_grind (by norm_num) (rounds_ground (by norm_num) hr d)))
  have := layers_pass (nr := P.r) (T := nibbles (P.data z) fun l => ∏ t : Fin 6, d.1 t ^ P.power o l t) (by omega)
    (layers (P.wide + 4)) 0 (join P.r (fun y => ∏ t : Fin 6, d.1 t ^ o.V y t) (point d.2.1), d.2.2, point d.2.1) ?_
  · rw [layers_sum, zero_add] at this
    refine nd_bind (fun c hc => ?_) this
    have hb := bottom_passes (by omega) (by unfold Pub.wide; omega) (P.data z) _ c hc
    refine nd_bind (R := Bits P.r P.wide (P.data z)) (fun b hb hn => ?_) hb
    exact doomed_ret.1 hn (onBlock_of_bits h hb)
  · refine (join_eq _ _ _).trans (sum_congr rfl fun i hi => ?_)
    rw [pow_zero, sum_range_one, show ∀ p : ℕ → E4, eqv 0 p 0 = 1 from fun _ => prod_range_zero _, mul_one]
    exact congrArg _ ((prod_congr rfl fun (t : Fin 6) _ => congrArg (d.1 t ^ ·) (ho i (mem_range.1 hi) t t.2)).trans (root_eq o z d.1 i).symm)

namespace Boolean
variable (P : Pub) (Z : ℕ → ℕ → W)
theorem boolean_sv (hs : P.s ≤ 2 ^ P.n) (hZ : ∀ i j, 2 ^ 13 ≤ j → Z i j = 0) (l₀ : Link E2) (c₀ : OnBlock P.n l₀ Z)
    (hc : ∀ j < 2 ^ P.n, (P.bool8.inSlot j).check (Z j)) (c₁ : ∀ cs cw : ℕ → E2, OnBlock P.n (P.onMu cs cw) Z) :
    SurvBy (True' P Z) ([Iop.pass 18, Iop.pass 19, Iop.pass 21] ++ List.replicate (WordReading.rounds P.booleanSteps - 3) (Iop.pass 16 * (63 / 64)))
      (P.boolean l₀) := by
  have hr := WordReading.follows_rounds (follows_boolean P l₀)
  have close := Boolean.closing_passes P Z hZ hs
  unfold Pub.boolean at hr ⊢
  dsimp only at hr ⊢
  set B := P.bool8
  set n := P.n
  refine sv_ground (by norm_num) fun c => ?_
  have hr := rounds_ground (by norm_num) hr c
  have c₁ := c₁ (point c.1) (point c.2)
  set l₁ := P.onMu (point c.1) (point c.2)
  rw [onBlock_iff] at c₀ c₁
  refine sv_ground (by norm_num) fun r => ?_
  have hr := rounds_ground (by norm_num) hr r
  obtain ⟨gs, hgs⟩ := Zero.skip_true (bool8_ok P) hc (point r)
  refine sv_send gs (sv_ground (by norm_num) fun zu => ?_)
  have hr := rounds_grind (by norm_num) (rounds_ground (by norm_num) (hr gs) zu)
  rw [show WordReading.rounds P.booleanSteps - 3 = WordReading.rounds P.booleanSteps - 1 - 1 - 1 by omega, ← List.map_replicate]
  refine sv_grind (by norm_num) (sv_of_nd (by norm_num) ?_ hr)
  refine Zero.middle_passes half0 half1
    (qh_ok n Z ![zu.2 0, zu.2 1, 0] l₀.pl l₁.pl 0 (Bool8.linkWeight 10 l₀) (Bool8.linkWeight 10 l₁) 0) (hgs _) ?_
    (fun zo => ![mT n Z (Bool8.linkWeight 10 l₀) zo, mT n Z (Bool8.linkWeight 10 l₁) zo]) (fun zo => ?_)
    fun _ _ _ => close _ _ _ _ _ _ _
  · rw [qh_total, c₀, c₁]
    show _ = zu.2 0 * _ + zu.2 1 * _ + 0 * _
    rw [zero_mul, add_zero]
  · show zu.2 0 * _ * _ + zu.2 1 * _ * _ + 0 * _ * _ = _
    rw [zero_mul, zero_mul, add_zero]
    rfl

theorem switch_sv (hn : 6 ≤ P.n) (T : ℕ → K) (c : (ℕ → E2) × (ℕ → E2) × E2)
    (h : zh P.n (slotOf P.n T) c.1 c.2.1 = c.2.2) : SurvBy
      (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) [Iop.pass (powG 6)] (P.switch c) := by
  let S : Sys K E2 E4 := ⟨⟨P.n + 13, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, Fields.β, []⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin 64 → E2, Slices Fields.β (P.n + 13) T
      (cat (P.n - 6) c.1 (cat 13 c.2.1 (drop (P.n - 6) c.1))) s := by
    unfold Slices
    exact ⟨fun z => _, fun _ => Eq.refl _⟩
  have key := (front_switch K E2 E4 S T _ s).1 hs
  exact sv_send s (sv_check ((slices_zh P hn T _ _ hs).trans h) (sv_ground (by decide) fun δ => sv_ret (key (pt0 δ)).symm))

end Boolean

/-! ## All rounds -/

/-- The chance of each run of the flat form's rounds before the opening: a nonce's, and 63/64 of it for the other runs
of the link and the Boolean half. -/
def odds (g : ℕ) : ℚ := if g = 16 then Iop.pass g * (63 / 64) else Iop.pass g

theorem front_sv (h : P.Ok) {T : ℕ → K} (hT : P.Honest T) :
    SurvBy (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) (P.grinds.map odds) P.front := by
  have e : P.grinds.map odds = ([Iop.pass 8, Iop.pass 8] ++ (List.replicate P.n (Iop.pass 6) ++ (List.replicate 8 (Iop.pass 6) ++ []))) ++
      ((Iop.pass 18 :: List.replicate (WordReading.rounds P.linkSteps - 1) (Iop.pass 16 * (63 / 64))) ++
      (([Iop.pass 18, Iop.pass 19, Iop.pass 21] ++ List.replicate (WordReading.rounds P.booleanSteps - 3) (Iop.pass 16 * (63 / 64))) ++
      [Iop.pass (powG 6)])) := by
    simp only [Pub.grinds, List.map_append, List.map_cons, List.map_replicate, List.map_nil, odds, List.replicate_add,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil, show powG 6 = 17 by decide]
    norm_num
  rw [e]
  refine sv_bind (fun o ho => sv_bind (fun l hl => sv_bind (fun c hc => Boolean.switch_sv P (by
      have := h.1; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this; omega) T c hc)
    (Boolean.boolean_sv P (slotOf P.n T) h.2.2 (fun i j hj => ?_) l hl (fun j _ => ?_) fun cs cw => ?_))
    (link_sv h ho)) (ring_sv h fun j i => (lt_or_ge j P.s).elim
      (fun hj => rows_zero (S := P.bare) hj (hT.1 j hj).2.2 i)
      fun hj => spare_rows (S := P.bare) hj (fun k _ => hT.2.1 j hj k) i)
  · exact if_neg (not_lt.2 hj)
  · by_cases hj : j < P.s
    · rw [inSlot_eq P hj]; exact (hT.1 j hj).1
    · rw [show slotOf P.n T j = fun _ => 0 from funext (hT.2.1 j (not_lt.1 hj)),
        show P.bool8.inSlot j = Rounds.Circ.Slot.Each.remap circuit (fun _ _ => 0) fun _ => 0 by simp [Bool8.inSlot, Pub.bool8, hj]]
      exact zero_slot _
  · refine (onMu_iff P h.2.2 _ cs cw).2 (sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun j _ =>
      mul_eq_zero_of_right _ ?_))
    have hi : i < 16 := mem_range.1 hi
    unfold gap
    by_cases hj : j < P.s
    · rw [if_pos hj]
      by_cases h8 : i < 8
      · rw [(hT.1 j hj).2.1 ⟨i, h8⟩, point, dif_pos h8, CharTwo.add_self_eq_zero]
      · rw [show 8176 + i = 8184 + (i - 8) by omega, hT.2.2 j hj _ (by omega), point, dif_neg h8]
        exact CharTwo.add_self_eq_zero _
    · rw [if_neg hj, hT.2.1 j (not_lt.1 hj)]
      simp [Fields.word]

/-- **The runs of the flat form with no digest.** For valid signatures some table is a witness, its codeword is zero on
the columns that are not sent, and some prover passes each run of the check with at least its honest chance:
`odds` before the opening, and the honest chances of the outer opening after it. A commitment is its whole word. -/
def FlatRuns : Prop := ∀ x : Flat.Claim, x.Sized → x.Signed → ∀ y ∈ systems.lookup x.byte.val, ∀ l ∈ y.2.2.head?, ∃ T f,
  (x.data y).Holds T ∧ Honest cm (y.1 + 13) l T f ∧
  (∀ r t, (#x.signers + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ t → f r t = 0) ∧
  SurvBy (fun _ => True) (honestCheck (2 ^ 128) 5 (kind y) ((x.data y).grinds.map odds))
    (outerCheck 5 Reader.cm (kind y) (x.data y).front fun r t => algebraMap K E2 (f r t))

open Aggregate.Reader in
theorem flatRuns : FlatRuns := by
  intro x hx hs y hy l hl
  have hm := mem_of_lookup hy
  obtain ⟨⟨n6, k6⟩, gq⟩ := nonces _ hm
  replace n6 : 6 ≤ y.1 := n6
  have k6 : l.k = 6 := by simpa [Option.mem_def.1 hl] using k6
  have ok := (pub_ok hx hy).1
  have one : ∀ j, ∃ z, j < #x.signers → circuit.check z ∧ (x.data y).Mu j z ∧ (x.data y).Ring j z ∧
      ∀ i, 8184 ≤ i → z i = 0 := fun j => by
    by_cases hj : j < #x.signers
    · obtain ⟨b, hb, hv⟩ := hs.choose_spec _ (index_nth hj).2
      obtain ⟨z, a, b, c, d, -⟩ := Proof.fills y _ (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) j _ _ b
        hj hb hv fun _ => rfl
      exact ⟨z, fun _ => ⟨a, b, c, d⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose z hz using one
  let T := Live.tableOf y.1 fun j => if j < #x.signers then z j else 0
  have e : ∀ j < #x.signers, slotOf y.1 T j = z j := fun j hj => funext fun i => by
    rw [slot_tableOf n6, if_pos hj]
    split_ifs with h
    exacts [rfl, ((hz j hj).2.2.2 i (by omega)).symm]
  have holds : (x.data y).Holds T := fun j hj => by
    show circuit.check (slotOf y.1 T j) ∧ (x.data y).Mu j (slotOf y.1 T j) ∧ (x.data y).Ring j (slotOf y.1 T j)
    rw [e j hj]; exact ⟨(hz j hj).1, (hz j hj).2.1, (hz j hj).2.2.1⟩
  have zero : ∀ i, #x.signers ≤ 2 ^ (y.1 - 6) * (i / 2 ^ (y.1 + 7)) → T i = 0 := fun i hi => by
    simp only [T, Live.tableOf, if_neg (show ¬ i % 2 ^ (y.1 - 6) + 2 ^ (y.1 - 6) * (i / 2 ^ (y.1 + 7)) < #x.signers by omega)]
    simp [Fields.word]
  have p : 0 < 2 ^ (y.1 - 6) := by positivity
  have n7 : y.1 + 13 - l.k = y.1 + 7 := by omega
  have honest : Honest Fields.cm (y.1 + 13) l T fun r t =>
      enc (y.1 + 7) (fun j => T (t * 2 ^ (y.1 + 7) + j)) (Fields.cm r) := by
    refine ⟨fun i hi => zero i (ok.2.2.trans ?_), fun _ _ _ _ => by rw [n7]⟩
    calc (2 : ℕ) ^ y.1 = 2 ^ (y.1 - 6) * 2 ^ 6 := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [← pow_add, add_comm, add_assoc]))
  refine ⟨T, _, holds, honest, fun r t ht => sum_eq_zero fun j hj => ?_, ?_⟩
  · beta_reduce
    rw [zero _ ?_, zero_mul]
    rw [mul_comm t, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (mem_range.1 hj), add_zero]
    have := Nat.lt_mul_div_succ (#x.signers + 2 ^ (y.1 - 6) - 1) p
    have := Nat.mul_le_mul_left (2 ^ (y.1 - 6)) ht
    rw [Nat.mul_succ] at *
    omega
  · obtain ⟨rest, hr⟩ : ∃ rest, y.2.2 = l :: rest := List.head?_eq_some_iff.1 hl
    have := open_each_complete K E2 5 (1 / 2 ^ 142) Fields.cm (kind y) l rest _ _ T _ hr
      (by rw [fintypeCard_E2]; exact (plain_numbers.2 _ hm).2.2.2) honest (front_sv ok ⟨holds, fun j hj i => by
        show slotOf y.1 T j i = 0
        rw [slot_tableOf n6, if_neg (show ¬ j < #x.signers from not_lt.2 hj)]; simp,
      fun j hj i _ => by show slotOf y.1 T j _ = 0; rw [e j hj]; exact (hz j hj).2.2.2 _ (by omega)⟩)
    rwa [fintypeCard_E2] at this

end Aggregate.Hashed
