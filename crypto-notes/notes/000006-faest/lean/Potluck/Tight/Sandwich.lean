import Potluck.Tight.Basic
import Potluck.Tight.SandwichSteps
/-! What the one-qubit tests measure. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Sandwich
variable {n : Nat} {H0 : Fn C.P.M} {od : Bool}

/-- The state of the test whose two branches are in the states `u` and `v`. -/
def two (u v : QState d) : QState (d + d) := fun w => if qubit w then 4 / 5 * v (rest w) else 3 / 5 * u (rest w)

theorem eq_two {ψ : QState (d + d)} {u v} (h0 : half false ψ = fun w => 3 / 5 * u w) (h1 : half true ψ = fun w => 4 / 5 * v w) :
    ψ = two u v := funext fun w => by
  rw [two]; conv => lhs; rw [← join_rest w]
  cases qubit w
  · exact congrFun h0 _
  · exact congrFun h1 _

theorem half_two (u v : QState d) : (half false (two u v) = fun w => 3 / 5 * u w) ∧ half true (two u v) = fun w => 4 / 5 * v w := by
  constructor <;> funext w <;> simp [half, two]

theorem mem_pending {cs : List (Card C)} {used c} : c ∈ pending C cs used ↔ ∃ j, cs[j]? = some c ∧ j ∉ used := by
  simp [pending, List.mem_zipIdx_iff_getElem?]

theorem both_block {c : Card C} {q} (h : c.both q = true) : ∃ a, block C c.ses.pub.ch2 a q = true := by
  simp only [Card.both, Card.has, Bool.or_eq_true, Option.any_eq_true] at h
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact ⟨_, h⟩

theorem off_block {P : List (Card C)} {ch2 a q} (h : ∀ c ∈ P, ch2 ≠ c.ses.pub.ch2) (b : block C ch2 a q = true) : Off P q :=
  fun c hc => Bool.eq_false_iff.2 fun e => (both_block e).elim fun _ k => h c hc (block_inj b k).1

theorem inv_sweep {P : List (Card C)} (h : (P.map (·.ses.pub.ch2)).Nodup) : Inv n H0 od P (fun _ (u v : QState d) => 144 / 625 * dist2 u v)
    (P.foldr (inspect C n H0 (·.has od)) fun _ => 0) (P.foldr (inspect C n H0 Card.both) fun _ => 0) := by
  induction P with
  | nil => exact inv_nil
  | cons c P ih =>
    have ⟨a, b⟩ := List.nodup_cons.1 h
    exact (ih b).visit (fun _ => Iff.rfl) fun q e => (both_block e).elim fun _ =>
      off_block fun x hx k => a (List.mem_map.2 ⟨x, hx, k.symm⟩)

theorem fin_off {P : List (Card C)} {c : Card C} (ok : c.OK) (h : ∀ x ∈ P, c.ses.pub.ch2 ≠ x.ses.pub.ch2) (mu) :
    (c.ses.fin mu).AtMost (fun q : Query => P.any (·.both q)) 0 := by
  rcases ok.ses with ⟨-, w, p, e⟩ | ⟨t, e⟩ <;> rw [e] at h ⊢
  · exact (session_avoids w p mu fun i => List.any_eq_false.2 fun x hx => by
      rw [off_block (ch2 := p.pub.ch2) h (block_pt _ _ _ _) x hx]; decide).1
  · trivial

theorem inv_watch {Γ : Tabs C → Fn C.P.M} (hΓ : ∀ P e t q, Γ t (divert C od P e q) = tab n H0 od P e t q) (pk) {cs : List (Card C)}
    (ok : ∀ c ∈ cs, c.OK) (nd : (cs.map (·.ses.pub.ch2)).Nodup) {p : QProg C.PreSig C.P.M d α} (hp : p.Unitary) (s : Live C) :
    Inv n H0 od (pending C cs s.used) (fun t u v => (watch C od pk cs p s).run (Γ t) (two u v) b2r)
      (firstHit C n H0 (·.has od) pk cs p s) (firstHit C n H0 Card.both pk cs p s) := by
  have one : ∀ x : Rat, x = 1 * lsum [()] fun _ => x := fun x => by simp [Rat.add_zero]
  have pair : ∀ f : Bool → Rat, f true + f false = 1 * lsum [true, false] f := fun f => by simp [Rat.add_zero]
  induction p generalizing s with
  | pure a =>
    have sub : (pending C cs s.used).Sublist cs := by
      simpa [pending] using (List.filter_sublist (l := cs.zipIdx) (p := (·.2 ∉ s.used))).map (·.1)
    exact (inv_sweep (nd.sublist (sub.map _))).congr fun t u v =>
      run_probe (fun _ => false) (Γ t) (.pure true) _ u v (half_two u v).1 (half_two u v).2
  | unif k f ih => exact inv_avg fun i => ih i (hp i) s
  | gate U hU k ih =>
    refine inv_step [()] (c := 1) (by decide) (fun _ _ => applyGate U) (fun _ => ih hp.2 s) (fun _ _ a u v => ?_)
      (fun _ u => (hp.1 u).symm.trans (one _)) (fun t u v => Eq.trans ?_ (one _)) (fun _ => one _) fun _ => one _
    · exact (applyGate_add U (fun w => a * u w) v).trans (by rw [applyGate_smul]; rfl)
    · rw [← eq_two (ψ := applyGate (onRest U) (two u v)) (u := applyGate U u) (v := applyGate U v)
        (by rw [half_onRest, (half_two u v).1, applyGate_smul]) (by rw [half_onRest, (half_two u v).2, applyGate_smul])]; rfl
  | measure b k ih =>
    refine inv_step [true, false] (c := 1) (by decide) (fun r _ => cut b r) (fun r => ih r (hp r) s) (fun r _ a u v => ?_)
      (fun _ u => ?_) (fun t u v => ?_) (fun _ => ?_) fun _ => ?_
    · exact (cut_add b r (fun w => a * u w) v).trans (by rw [cut_smul]; rfl)
    · rw [← pair, qnorm_cut]
    · have : ∀ r, two (cut b r u) (cut b r v) = cut (fun w => b (rest w)) r (two u v) := fun r => funext fun w => by
        by_cases e : b (rest w) = r <;> simp [two, cut, e]
      rw [← pair, this, this]; rfl
    all_goals rw [← pair]; rfl
  | qquery x put hk k ih =>
    refine inv_step [()] (c := 1) (by decide) (fun _ H => answer (seen s H) x put) (fun _ => ih hp s) (fun _ _ _ _ _ => rfl)
      (fun H u => (qnorm_put hk (seen s H) u).symm.trans (one _)) (fun t u v => Eq.trans ?_ (one _)) (fun _ => one _) fun _ => one _
    refine congrArg (fun ψ => (watch C od pk cs k s).run (Γ t) ψ b2r) (funext fun w => ?_)
    simp only [two, qubit_join, rest_join, hΓ]
    cases qubit w <;> rfl
  | query q k ih =>
    cases q with
    | sign a b => exact ih _ (hp _) s
    | pre => exact ih _ (hp _) { s with count := s.count + 1 }
    | ro x =>
      have fh : ∀ cnt, firstHit C n H0 cnt pk cs (.query (.ro x) k) s = fun ψ =>
        pev ((askOver C (s.prog.lookup ·) x).bind fun a => .pure (a, s)) ψ fun r => firstHit C n H0 cnt pk cs (k r.1) r.2 := fun _ => rfl
      rw [fh, fh]; clear fh
      cases e : s.prog.lookup x with
      | some a =>
        simp only [askOver, watch, e, Option.getD_some, ite_true]
        exact ih a (hp a) s
      | none =>
        simp only [askOver, watch, e, Option.getD_none, ite_true, Bool.false_eq_true, ite_false]
        refine (inv_read x fun y => ih y (hp y) s).congr fun t u v => ?_
        have c1 : cut qubit true (two u v) = two (fun _ => 0) v := funext fun w => by cases h : qubit w <;> simp [cut, two, h]
        have c0 : cut qubit false (two u v) = two u fun _ => 0 := funext fun w => by cases h : qubit w <;> simp [cut, two, h]
        simp only [QProg.run, QProg.runK, hΓ]
        split
        · rfl
        · rw [← c1, ← c0]; rfl
    | fin j msg =>
      have run : ∀ t u v, (watch C od pk cs (.query (.fin j msg) k) s).run (Γ t) (two u v) b2r =
          (oracles C pk (cs.map (·.ses)) (.fin j msg) s).ev (tab n H0 od [] false t) fun r =>
            (watch C od pk cs (k r.1) r.2).run (Γ t) (two u v) b2r := fun t u v =>
        (runK_ofProg_bind ..).trans (ev_lift (H := Γ t) (H' := tab n H0 od [] false t) (g := fun x => ask (S := C.O) (prefixed false false x))
          (fun q f => congrArg f (hΓ [] false t q)) _ _)
      refine Inv.congr ?_ run
      clear run
      show Inv _ _ _ _ _ (fun ψ => firstHit C n H0 _ pk cs _ s ψ) fun ψ => firstHit C n H0 _ pk cs _ s ψ
      by_cases h : j < s.count ∧ j ∉ s.used
      case neg => simp only [firstHit, visit, oracles, ite_eq_right h, Option.bind_none]; exact ih _ (hp _) s
      cases e : cs[j]? <;> simp only [firstHit, visit, oracles, ite_eq_left h, Option.bind_some, List.getElem?_map, e, Option.map_none, Option.map_some]
      · exact ih _ (hp _) s
      rename_i c
      have ne : ∀ x ∈ pending C cs (j :: s.used), c.ses.pub.ch2 ≠ x.ses.pub.ch2 := fun x hx k => by
        obtain ⟨i, hi, u⟩ := mem_pending.1 hx
        have := (List.Nodup.getElem?_inj (i := j) (j := i) (by simpa using (List.getElem?_eq_some_iff.1 e).1) nd).1 (by simp [e, hi, k])
        exact u (this ▸ .head _)
      refine Inv.visit (P := pending C cs (j :: s.used)) (inv_prog ?_ ?_) (fun x => ?_) fun q b => (both_block b).elim fun _ => off_block ne
      · refine Prog.AtMost.bind (n := 0) (m := 0) (Prog.AtMost.map ((atMost_ask (S := C.O) _).mono (Nat.le_of_eq (ite_eq_right fun b => ?_))) _)
          fun mu => (fin_off (ok c (List.mem_of_getElem? e)) ne mu).map _
        obtain ⟨x, -, b⟩ := List.any_eq_true.1 b
        exact (both_block b).elim fun _ b => nomatch block_tag b
      · exact all_bind.2 (all_of_forall (fun mu => all_bind.2 (all_of_forall (fun (r : Option (Signature C.P) × Cache C.P.M) =>
          ih _ (hp _) { s with used := j :: s.used, signed := (msg, r.1) :: s.signed, prog := r.2 ++ s.prog }) _)) _)
      · simp only [List.mem_cons, mem_pending]; clear ih ne hΓ one pair ok nd; grind

/-! ### The three tables inside the test's oracle -/

def strip (x : Query) : Query := if x.tag = .H23 then ⟨.H23, x.inp.drop 2⟩ else x

theorem strip_prefixed (b c q) : strip (prefixed b c q) = q := by
  obtain ⟨t, i⟩ := q; by_cases h : t = .H23 <;> simp [strip, prefixed, h]

theorem prefixed_mem {b c q} : prefixed b c q ∈ pts23 (n + 2) ↔ q ∈ pts23 n := by
  by_cases h : q.tag = .H23 <;> simp [mem_pts23, prefixed, h]

def store (n : Nat) (b c : Bool) (X G : Fn C.P.M) : Fn C.P.M := fun x => if x ∈ (pts23 n).map (prefixed b c) then X (strip x) else G x

theorem store_prefixed (b c b' c') (X G : Fn C.P.M) (q) :
    store n b c X G (prefixed b' c' q) = if q ∈ pts23 n ∧ b = b' ∧ c = c' then X q else G (prefixed b' c' q) := by
  have : prefixed b' c' q ∈ (pts23 n).map (prefixed b c) ↔ q ∈ pts23 n ∧ b = b' ∧ c = c' := by
    refine ⟨fun h => ?_, fun ⟨h, e, f⟩ => e ▸ f ▸ List.mem_map_of_mem h⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 h
    obtain rfl : x = q := by simpa only [strip_prefixed] using congrArg strip e
    exact ⟨hx, by simpa [prefixed, (mem_pts23.1 hx).1] using e⟩
  simp only [store, this, strip_prefixed]

theorem Es_store (b c) (H0) (f : Fn C.P.M → Rat) (B) :
    Es (pts23 (n + 2)) f B = Es (pts23 (n + 2)) (fun G => Es (pts23 n) (fun X => f (store n b c X G)) H0) B := by
  rw [← Es_tower (S := (pts23 n).map (prefixed b c)) (fun x h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h; exact prefixed_mem.2 hq) f]
  exact Es_congr fun G => Es_copy (W := fun X => store n b c X G) (fun _ _ e => by simpa only [strip_prefixed] using congrArg strip e)
    (fun _ h => h) (fun X q h => by simp [store_prefixed, h]) (fun X x h => ite_eq_right h) f H0

theorem watch_between (pk) {cs : List (Card C)} (ok : ∀ c ∈ cs, c.OK) (nd : (cs.map (·.ses.pub.ch2)).Nodup)
    {p : QProg C.PreSig C.P.M d α} (hp : p.Unitary) (s : Live C) :
    let v := Es (pts23 (n + 2)) (acc (.gate reflect reflect_short (watch C od pk cs p s))) fun x => H0 (strip x)
    288 / 625 * firstHit C n H0 (·.has od) pk cs p s (fun _ => qinit d) ≤ v ∧
      v ≤ 288 / 625 * firstHit C n H0 Card.both pk cs p s fun _ => qinit d := by
  have between : ∀ {L} {f : Fn C.P.M → Rat} {B a b}, (∀ G, Same L B G → a ≤ f G ∧ f G ≤ b) → a ≤ Es L f B ∧ Es L f B ≤ b := fun h =>
    ⟨by simpa only [Es_const] using Es_mono_on fun G s => (h G s).1, Es_le_on fun G s => (h G s).2⟩
  have start : acc (.gate reflect reflect_short (watch C od pk cs p s)) = fun G => (watch C od pk cs p s).run G (two (qinit d) (qinit d)) b2r := by
    rw [← eq_two (ψ := applyGate reflect (qinit (d + d))) (u := qinit d) (v := qinit d)]
    · rfl
    all_goals funext w; simp [half, reflect_join, qinit_join] <;> grind
  dsimp only
  rw [start, Es_store true true H0, Es_store true false H0, Es_store false false H0]
  refine between fun G sm => ?_
  have I := inv_watch (n := n) (H0 := H0) (od := od)
    (Γ := fun t => store n true true t.2.2 (store n true false t.2.1 (store n false false t.1 G))) (fun P e t q => by
      unfold divert tab
      generalize P.any (·.has od q) = x; generalize P.any (·.has (!od) q) = y
      by_cases h : q ∈ pts23 n
      · cases x <;> cases y <;> cases e <;> simp [store_prefixed, h]
      · cases x <;> simp [store_prefixed, h, sm _ (mt prefixed_mem.1 h), strip_prefixed]) pk ok nd hp s
  have a := I.lower fun _ => qinit d
  have b := I.upper fun _ => qinit d
  simp only [form, E3, overlap, pnorm, Es_add, Es_mul_left, Es_const] at a b
  have ar : ∀ {A B N R : Rat}, A + (1 / 2 * (N + N) + -625 / 288 * R) ≤ N → N ≤ B + (1 / 2 * (N + N) + -625 / 288 * R) →
      288 / 625 * A ≤ R ∧ R ≤ 288 / 625 * B := by clear a b I start between; intros; grind
  exact ar a b

end Sandwich

theorem sandwich {A : C.QPreForger} {pk} (hA : (A.run pk).Unitary) {cs : List (Card C)} (hc : ∀ c ∈ cs, c.OK) (od : Bool) (H0) :
    Late fun n => 288 / 625 * hit C n H0 (·.has od) A pk cs ≤ val23 C H0 (runOn C od A pk cs) ∧
      val23 C H0 (runOn C od A pk cs) ≤ 288 / 625 * hit C n H0 Card.both A pk cs := by
  obtain ⟨n0, h⟩ := val23_eq (runOn C od A pk cs)
  refine ⟨n0, fun n hn => ?_⟩
  have e : val23 C H0 (runOn C od A pk cs) = val23 C (fun x => H0 (Sandwich.strip x)) (runOn C od A pk cs) :=
    congrArg (fun ov => probQROM (overwrite C ov (runOn C od A pk cs))) (funext fun q => by
      by_cases t : q.tag = .H23 <;> simp [Sandwich.strip, t])
  dsimp only
  rw [e, h (n + 2) (by omega)]
  unfold hit runOn
  split <;> rename_i cl
  · rw [Es_congr (f := acc (.pure false)) (g := fun _ => 0) fun _ => Rat.zero_mul _]; simp
  · refine Sandwich.watch_between pk hc ?_ hA _
    simp [clash] at cl; exact cl.2

end Faest.Tight
