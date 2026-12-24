import Potluck.Tight.Defs
/-! Splitting off the last hash, and the shape of the cards. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable {C : Ctx} {d : Nat} {α : Type}

theorem Basic.mem_strings {n} {b : Bits} : b ∈ strings n ↔ b.length ≤ n := by
  induction n generalizing b with
  | zero => simp [strings]
  | succ n ih =>
    cases b with
    | nil => simp [strings]
    | cons x b => cases x <;> simp [strings, ih]

theorem mem_pts23 {n q} : q ∈ pts23 n ↔ q.tag = .H23 ∧ q.inp.length ≤ n := by
  simp only [pts23, List.mem_map, Basic.mem_strings]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ ⟨rfl, h⟩, fun ⟨e, h⟩ => ⟨q.inp, h, by rw [← e]⟩⟩

theorem Late.and {P Q : Nat → Prop} (h : Late P) (k : Late Q) : Late fun n => P n ∧ Q n :=
  let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨a + b, fun n _ => ⟨h n (by omega), k n (by omega)⟩⟩

theorem Late.all {p : Prog C.O α} {P : Nat → α → Prop} (h : All (fun a => Late (P · a)) p) : Late fun n => All (P n) p := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact exists_bound fun i => ih i (h i)
  | query q k ih => exact exists_bound (β := C.Ans) fun i => ih i (h i)

theorem Basic.late_mono {P Q : Nat → Prop} (h : Late P) (k : ∀ n, P n → Q n) : Late Q :=
  let ⟨a, h⟩ := h; ⟨a, fun n e => k n (h n e)⟩

theorem Basic.late_large {m} (p : QProg (RO m) m d Bool) : Late fun n => ∀ L, Covers L n → probQROM p = E0 L (acc p) :=
  let ⟨a, h⟩ := probQROM_large p; ⟨a, fun _ e L c => h L (c.mono e)⟩

theorem val23_eq (p : QProg C.O C.P.M d Bool) : Late fun n => ∀ H0, val23 C H0 p = Es (pts23 n) (acc p) H0 := by
  obtain ⟨D, -, -, hD, -⟩ := exists_list p p 0
  obtain ⟨N, hN⟩ := length_bound D
  refine ⟨N, fun n hn H0 => ?_⟩
  let ov (q : Query) : Option C.Ans := if q.tag = .H23 then none else some (H0 q)
  obtain ⟨L, -, hL, w, -⟩ := exists_list (overwrite C ov p) p n
  have dep : ∀ G G' : Fn C.P.M, (∀ q ∈ D, G q = G' q) → acc p G = acc p G' := fun _ _ h => runK_within hD h _ _
  have mem : ∀ q ∈ D, q.tag = .H23 → q ∈ pts23 n := fun q h e => mem_pts23.2 ⟨e, by have := hN q h; omega⟩
  refine (probQROM_eq w).trans ?_
  simp only [Sim.run_overwrite, E0]
  rw [Es_eq_of_free (V := (· ∉ pts23 n)) (L' := pts23 n) (f := fun H => acc p (ovr ov H)) (fun H H' h => dep _ _ fun q hq => by
      by_cases e : q.tag = .H23
      · simpa [ovr, ov, e] using h q (not_not_intro (mem q hq e))
      · simp [ovr, ov, e])
    (fun q h => have h := Classical.not_not.1 h; ⟨fun _ => h, fun _ => hL q (mem_pts23.1 h).2⟩),
    ← Es_ovr fun q h => ite_eq_left (mem_pts23.1 h).1]
  exact Es_base dep _ fun q hq h => by simp [ovr, mt (mem q hq) h]

/-- A classical prefix that does not read the last hash. -/
theorem split23 {P : Prog C.O α} (hP : P.AtMost (fun q : Query => q.tag = .H23) 0) (f : α → QProg C.O C.P.M d Bool) :
    Late fun n => ∀ L, Covers L n → probQROM ((QProg.ofProg P).bind f) = E0 L fun H0 => P.ev H0 fun a => val23 C H0 (f a) := by
  refine Basic.late_mono ((Basic.late_large ((QProg.ofProg P).bind f)).and
    (Late.all (all_of_forall (fun a => val23_eq (f a)) P))) fun n ⟨h, k⟩ L c => ?_
  rw [h L c, E0, ← Es_tower (S := pts23 n) fun q e => c q (mem_pts23.1 e).2]
  refine Es_congr fun H0 => ?_
  rw [ev_congr_on k fun a e => e H0, ← Es_ev]
  exact Es_congr_on fun H s => (Sim.run_first ..).trans
    (ev_agree hP (fun q e => s q fun h => by simp [(mem_pts23.1 h).1] at e) _)

namespace Basic
open Ctx (hasTag tg)

theorem back (p : Prog C.O α) : (p.lift (treeRO C)).lift C.treeReal = p := Sim.lift_back (S := C.O) (fun _ => rfl) p

theorem partner_lift (ans) : (partner C (S := C.TreeSig) ans).lift C.treeReal = partner C ans := by
  unfold partner
  generalize 2 ^ 32 = n
  split
  · induction n with
    | zero => rfl
    | succ n ih => simp only [second, lift_bind, lift_bits]; congr 1; funext y; split; rfl; exact ih
  · rfl

def chosenR (k : C.Key) (pk : PK C.P) (ch1 : C.Ans) (ans : List C.Ans) (off : C.TreeOut → C.TreeOut)
    (dec : Vector C.K 7 → Vector C.K 7) : Prog C.O (Card C) :=
  (C.label pk).bind fun lbl => Prog.bind (α := C.TreeOut) (C.treeReal (.tree lbl (openingOf C ans))) fun o =>
    (early C ch1 (treeDraft C k pk lbl (openingOf C ans) (off o))).bind fun r => .pure ⟨fixed C (r.1, ans), r.2, some (dec r.1.a)⟩

theorem chosen_lift (k pk ch1 ans off dec) : (chosen C k pk ch1 ans off dec).lift C.treeReal = chosenR k pk ch1 ans off dec := by
  simp only [chosen, chosenR, lift_bind, back, lift_pure, lift_ask (S := C.TreeSig) C.treeReal (.tree _ _)]

theorem lift_ite {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (c : Prop) [Decidable c] (p q : Prog S α) :
    (if c then p else q).lift g = if c then p.lift g else q.lift g := by split <;> rfl

theorem card_lift (w l dc k pk) : (card C w l dc k pk).lift C.treeReal = (bits C.P.M).bind fun ch1 => (bits l).bind fun coin =>
    if coin = 0 then (C.sampleUntil (2 ^ 32)).bind fun ans =>
      if dc then (partner C ans).bind fun δ' => (bits _).bind fun x =>
        chosenR k pk ch1 ans (addOffset C (silent C ch1 (openingOf C ans ^^^ δ') x))
          (decoyOf C (openingOf C ans ^^^ δ') (silent C ch1 (openingOf C ans ^^^ δ') x))
      else chosenR k pk ch1 ans id id
    else (early C ch1 (C.freshPresig k pk)).bind fun r => .pure ⟨session C w r.1, r.2, none⟩ := by
  unfold card
  generalize 2 ^ 32 = n
  simp only [lift_bind, lift_bits, lift_ite, Ctx.sampleUntil_lift, partner_lift, chosen_lift, back, lift_pure]

theorem skip {S : Sig} {β : Type} {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h p)

theorem early_first (ch1) (p : Prog C.O α) : All (fun r => ∀ e ∈ r.2, e.1.tag = .H21) (early C ch1 p) := by
  refine all_simulate (I := fun tb : Cache C.P.M => ∀ e ∈ tb, e.1.tag = .H21) (fun (q : Query) s h => ?_) p (by simp)
  split
  · exact List.forall_mem_cons.2 ⟨‹_›, h⟩
  · exact fun _ => h

abbrev Avoids (p : Prog C.O α) : Prop := p.AtMost (hasTag .H23) 0

theorem seq {β : Type} {p : Prog C.O α} {f : α → Prog C.O β} (h : Avoids p) (k : ∀ a, Avoids (f a)) : Avoids (p.bind f) :=
  Prog.AtMost.bind (n := 0) (m := 0) h k

theorem early_avoids (ch1) {p : Prog C.O α} (h : Avoids p) : Avoids (early C ch1 p) := by
  refine atMost_simulate₂ (c₁ := 1) (c₂ := 0) (fun (q : Query) s => ?_) h h _
  split
  · trivial
  · exact ((atMost_ask (S := C.O) q).map _).mono (Nat.le_add_right ..)

theorem fresh_avoids (k : C.Key) (pk) : Avoids (C.freshPresig k pk) :=
  (Count.fresh_count .H23 k pk).mono (by simp [Count.costPre, tg])

theorem hash_avoids {t} (h : t ≠ .H23) (i n) : Avoids (C.hash t i n) := (Ctx.atMost_hash ..).mono (by simp [tg, h])
theorem uhash_avoids (iv) : Avoids (C.uhash iv) := (Ctx.atMost_uhash _).mono (by simp [tg])

theorem chosen_avoids (k : C.Key) (pk ch1 ans off dec) : Avoids (chosenR k pk ch1 ans off dec) := by
  refine seq (hash_avoids (by decide) _ _) fun lbl => seq ?_ fun o => seq (early_avoids _ ?_) fun _ => trivial
  · simp only [Ctx.treeReal, bind_eq, pure_eq]
    exact seq (atMost_bits _ _) fun _ => seq (atMost_bits _ _) fun _ => seq (hash_avoids (by decide) _ _) fun _ =>
      seq (uhash_avoids _) fun _ => trivial
  · simp only [treeDraft, bind_eq, pure_eq]
    refine seq (hash_avoids (by decide) _ _) fun _ => seq (uhash_avoids _) fun _ =>
      seq ((Ctx.atMost_hashComs _).mono (by simp [tg])) fun _ => seq ?_ fun _ =>
      seq (hash_avoids (by decide) _ _) fun _ => seq (hash_avoids (by decide) _ _) fun _ => trivial
    exact atMost_mapList (n := 0) fun _ _ => seq (hash_avoids (by decide) _ _) fun _ => seq (hash_avoids (by decide) _ _) fun _ => trivial

theorem partner_avoids (ans) : Avoids (C := C) (partner C ans) := by
  unfold partner
  generalize 2 ^ 32 = n
  split
  · induction n with
    | zero => trivial
    | succ n ih => exact seq (atMost_bits _ _) fun y => by split; trivial; exact ih
  · trivial

theorem card_avoids (w l dc k pk) : Avoids ((card C w l dc k pk).lift C.treeReal) := by
  rw [card_lift]
  generalize 2 ^ 32 = n
  refine seq (atMost_bits _ _) fun _ => seq (atMost_bits _ _) fun _ => ?_
  split
  · refine seq (sample_noQ _ _) fun _ => ?_
    split
    · exact seq (partner_avoids _) fun _ => seq (atMost_bits _ _) fun _ => chosen_avoids _ _ _ _ _ _
    · exact chosen_avoids _ _ _ _ _ _
  · exact seq (early_avoids _ (fresh_avoids _ _)) fun _ => trivial

/-- A key, `qp` sessions that do not read the last hash, and then a quantum program. -/
theorem split_draws {P : C.Key × PK C.P → Prog C.O α} (hP : ∀ kp, Avoids (P kp)) (qp) (f : C.Key × PK C.P → List α → QProg C.O C.P.M d Bool) :
    Late fun n => ∀ L, Covers L n →
      probQROM ((QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (vec (P kp) qp)).bind fun v => f kp v.toList) =
      E0 L fun H0 => (C.keyGen (S := C.O)).ev H0 fun kp => draws H0 (P kp) qp fun l => val23 C H0 (f kp l) := by
  have := split23 (P := C.keyGen.bind fun kp => (vec (P kp) qp).bind fun v => .pure (kp, v.toList))
    (seq (Ctx.atMost_keyGen _ _) fun kp => seq (atMost_vec (hP kp) qp) fun _ => trivial) fun r => f r.1 r.2
  simp only [QProg.ofProg_bind, QProg.bind_assoc, ev_bind, ev_pure] at this
  simp only [← ev_vec_draws]
  exact this

end Basic
open Basic

theorem card_ok (w l dc k pk) : All Card.OK ((card C w l dc k pk).lift C.treeReal) := by
  have h : ∀ ch1 ans off dec, All Card.OK (chosenR k pk ch1 ans off dec) := fun _ _ _ _ =>
    skip fun _ => skip fun _ => (early_first _ _).bind fun _ e => ⟨e, .inr ⟨_, rfl⟩⟩
  rw [card_lift]
  generalize 2 ^ 32 = n
  refine skip fun _ => skip fun _ => ?_
  split
  · refine skip fun _ => ?_
    split
    · exact skip fun _ => skip fun _ => h _ _ _ _
    · exact h _ _ _ _
  · exact (early_first _ _).bind fun _ e => ⟨e, .inl ⟨rfl, _, _, rfl⟩⟩

theorem real_eq (A : Family C d) (qp w l dc od) : Late fun n => ∀ L, Covers L n → real C A qp w l dc od = E0 L fun H0 =>
    (C.keyGen (S := C.O)).ev H0 fun kp => draws H0 ((card C w l dc kp.1 kp.2).lift C.treeReal) qp fun cs =>
      val23 C H0 (runAt C od A kp.1 kp.2 cs) := by
  simp only [real, testing, QProg.lift_bind, QProg.lift_ofProg, Ctx.keyGen_lift, Sim.lift_vecs,
    Sim.qlift_back (S := C.O) (g := treeRO C) (h := C.treeReal) fun _ => rfl]
  exact split_draws (fun kp => card_avoids w l dc kp.1 kp.2) qp fun kp => runAt C od A kp.1 kp.2

end Faest.Tight
