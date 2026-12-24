import Potluck.Single.Defs
import Faest.Proof.SimBadBody
/-! The simulated signer that samples `a₁ … a₆` only when it finishes a presignature. -/
namespace Faest.Single.Flags
open Prog SimBad
variable {C : Ctx} {α β : Type}

def is23 (q : Query) : Bool := q.tag = .H23
abbrev No23 (p : Prog C.O α) : Prop := p.AtMost (S := C.O) is23 0

/-- Nothing about `H₂³` has changed. -/
structure Same (st st' : C.St) : Prop where
  prog : st'.prog = st.prog
  bad : st'.bad = st.bad
  log : ∀ q ∈ st'.log, q.tag = .H23 → q ∈ st.log

theorem Same.refl (st : C.St) : Same st st := ⟨rfl, rfl, fun _ h _ => h⟩
theorem Same.trans {a b c : C.St} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨h'.prog.trans h.prog, h'.bad.trans h.bad, fun q hq ht => h.log q (h'.log q hq ht) ht⟩
theorem Same.cons (st : C.St) {q : Query} (hq : q.tag ≠ .H23) : Same st { st with log := q :: st.log } :=
  ⟨rfl, rfl, fun _ hx ht => (List.mem_cons.1 hx).resolve_left fun e => hq (e ▸ ht)⟩

theorem all_any {S : Sig} {P : β → Prop} {p : Prog S α} {k : α → Prog S β} (h : ∀ a, All P (k a)) :
    All P (p.bind k) := all_bind.2 (all_of_forall h p)

theorem logged_cases (q : Query) (st : C.St) :
    All (fun r => r.2 = st ∨ r.2 = { st with log := q :: st.log }) (C.logged (ask (S := C.O)) q st) := by
  unfold Ctx.logged; split
  · exact .inl rfl
  · exact all_any fun _ => .inr rfl

theorem no23_query {q : Query} {k : C.Ans → Prog C.O α} (h : No23 (.query (S := C.O) q k)) :
    q.tag ≠ .H23 ∧ ∀ a, No23 (k a) := by
  unfold No23 AtMost at h
  cases hq : is23 q <;> simp [hq] at h
  exact ⟨by simpa [is23] using hq, h⟩

theorem all_same {p : Prog C.O α} (hp : No23 p) (st : C.St) :
    All (fun r => Same st r.2) (C.run (ask (S := C.O)) p st) := by
  induction p generalizing st with
  | pure a => exact Same.refl _
  | unif n k ih => exact fun i => ih i (hp i) st
  | query q k ih =>
    obtain ⟨hq, hk⟩ := no23_query hp
    rw [run_query]
    refine (logged_cases q st).bind fun r hr => (ih r.1 (hk _) r.2).mono fun x hx => Same.trans ?_ hx
    rcases hr with e | e <;> rw [e]
    · exact Same.refl _
    · exact Same.cons st hq

def Only23 (st : C.St) : Prop := ∀ e ∈ st.prog, e.1.tag = .H23
theorem Only23.same {st st' : C.St} (h : Only23 st) (hs : Same st st') : Only23 st' :=
  fun e he => h e (hs.prog ▸ he)

theorem wp_run_eq {p : Prog C.O α} (hp : No23 p) {st : C.St} (h : Only23 st) (c) (g) :
    wp (C.run (ask (S := C.O)) p st) c (fun r => g (r.1.1, r.2)) = wp p c g := by
  induction p generalizing st c with
  | pure a => rfl
  | unif n k ih =>
    have : C.run (ask (S := C.O)) (.unif n k) st = .unif n fun i => C.run (ask (S := C.O)) (k i) st := rfl
    rw [this, wp_unif, wp_unif]; exact avg_congr fun i => ih i (hp i) h c
  | query q k ih =>
    obtain ⟨hq, hk⟩ := no23_query hp
    have : (Prog.query (S := C.O) q k) = (ask (S := C.O) q).bind k := rfl
    have hl : st.prog.lookup q = none := lookup_eq_none_iff'.2 fun a ha => hq (h _ ha)
    have e : C.logged (ask (S := C.O)) q st =
        (ask (S := C.O) q).bind fun a => .pure (a, { st with log := q :: st.log }) := by
      simp [Ctx.logged, hl]
    rw [run_query, e, wp_bind, wp_bind, this, wp_bind]
    congr 1; funext r
    exact ih r.1 (hk _) (st := { st with log := q :: st.log }) h r.2

/-- A draft without `a₁ … a₆`. -/
structure Part (C : Ctx) where
  pub : C.Pub
  a0 : Vector C.K 6 → C.K
  nodes : List C.Key

def Part.fill (x : Part C) (g : Vector C.K 6) : Draft C := ⟨x.pub, #v[x.a0 g] ++ g, x.nodes⟩

def gen {S : Sig} (C : Ctx) (n : Nat) : Prog S (Vector C.K n) :=
  vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) n

theorem wp_gen (n : Nat) (c : Cache C.P.M) (f) : wp (gen C n) c f = avg fun g => f (g, c) :=
  wUnif_gf.vec n c f
theorem expect_gen (n : Nat) (f) : (gen C n).expect f = avg f := by
  refine IsUnif.vec (fun f => ?_) n f
  rw [expect_bind, expect_bits]; exact Reg.gf_mk f
theorem run_gen (n : Nat) (st : C.St) :
    (gen (S := C.O) C n).simulate (S := C.O) (C.logged (ask (S := C.O))) st = (gen C n).bind fun g => .pure (g, st) :=
  simulate_vec rfl n

def head (C : Ctx) (pk : PK C.P) (lbl : C.Mu) (δ : C.Chal) (o : BitVec 128 × List C.Key) :
    Prog C.O (Part C × C.Masks) :=
  (vec (bits _) C.P.tau).bind fun coms => (vec (bits _) (C.P.tau - 1)).bind fun c =>
  (vec (bits _) 10).bind fun cmult => (C.hash .H4 (C.zH4 o.1 lbl) 128).bind fun iv =>
  (C.uhash iv).bind fun uh => (C.reconstruct iv uh δ coms o.2 c cmult).bind fun rc =>
  (C.hash .H21 (C.z1 lbl rc.com c cmult o.1) _).bind fun ch1 => (bits C.P.ell).bind fun d =>
  (gen C 4).bind fun ut => (C.hash .H22 (C.z2 ch1 ut (C.dTilde ch1 rc (C.delta δ) ut) d) _).bind fun ch2 =>
  .pure (⟨⟨o.1, C.openedComs δ coms (C.leaves uh iv (C.openedKeys iv δ o.2)), c, cmult, d, ut,
    C.dTilde ch1 rc (C.delta δ) ut, ch2⟩, C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ), o.2⟩,
    ⟨iv, rc.labels.map (· ^^^ d.setWidth _)⟩)

theorem simDraft_eq (pk lbl δ o) : simDraft C pk lbl δ o =
    (head C pk lbl δ o).bind fun x => (gen C 6).bind fun g => .pure (x.1.fill g, x.2) := by
  simp only [simDraft, head, gen, Part.fill, bind_eq, pure_eq, bind_assoc', pure_bind']

theorem no23_label (pk) : No23 (C.label pk) := zero_hash rfl _

theorem no23_head (pk lbl δ o) : No23 (head C pk lbl δ o) := by
  have hP : ∀ q, is23 q = true → loud q = true := fun q h => by simp_all [is23, loud]
  unfold head
  exact zero_bind (zero_vec (atMost_bits _ _) _) fun _ => zero_bind (zero_vec (atMost_bits _ _) _) fun _ =>
    zero_bind (zero_vec (atMost_bits _ _) _) fun _ => zero_bind (zero_hash rfl _) fun _ =>
    zero_bind (zero_uhash hP _) fun _ => zero_bind (zero_reconstruct hP _ _ _ _ _ _ _) fun _ =>
    zero_bind (zero_hash rfl _) fun _ => zero_bind (atMost_bits _ _) fun _ =>
    zero_bind (zero_vec ((atMost_bits _ _).map _) _) fun _ => zero_bind (zero_hash rfl _) fun _ => trivial

abbrev LTok (C : Ctx) := Part C × List C.Ans

def lazyAsk (q : Query) (s : SimSt C) : Prog C.O (C.Ans × SimSt C) :=
  (C.logged (ask (S := C.O)) q s.1).bind fun r => .pure (r.1, r.2, s.2)

def lazyPre (fuel : Nat) (pk : PK C.P) (s : SimSt C) : Prog C.O ((C.Pub × LTok C) × SimSt C) :=
  (C.sampleUntil fuel).bind fun ans => (C.run (ask (S := C.O)) (C.label pk) s.1).bind fun lbl =>
  (bits 128).bind fun p => (vec (bits C.P.lam) (C.revealed (openingOf C ans)).length).bind fun nodes =>
  (C.run (ask (S := C.O)) (head C pk lbl.1 (openingOf C ans) (p, nodes.toList)) lbl.2).bind fun r =>
  .pure ((r.1.1.pub, r.1.1, ans), r.2, r.1.2 :: s.2)

def lazyFin (t : LTok C) (mu : C.Mu) (s : SimSt C) :
    Prog C.O ((Vector C.K 7 × Option (Signature C.P)) × SimSt C) :=
  (gen C 6).bind fun g =>
    .pure (((t.1.fill g).a, sigOf C (t.1.fill g, t.2) mu), program C (t.1.fill g, t.2) mu s.1, s.2)

def lazySigner (fuel : Nat) (pk : PK C.P) : Handler (SignerSig C (LTok C)) C.O (SimSt C)
  | .ro q, s => lazyAsk q s
  | .pre, s => lazyPre fuel pk s
  | .fin t mu, s => lazyFin t mu s

theorem all_lazyAsk (q : Query) (s : SimSt C) :
    All (fun r => r.2 = s ∨ r.2 = ({ s.1 with log := q :: s.1.log }, s.2)) (lazyAsk q s) :=
  (logged_cases q s.1).bind fun _ hr =>
    hr.imp (fun e => congrArg (·, s.2) e) fun e => congrArg (·, s.2) e

theorem all_lazyPre (fuel pk) (s : SimSt C) :
    All (fun r => Same s.1 r.2.1 ∧ r.2.2.length = s.2.length + 1) (lazyPre fuel pk s) := by
  unfold lazyPre
  exact all_any fun _ => (all_same (no23_label pk) _).bind fun _ h => all_any fun _ => all_any fun _ =>
    (all_same (no23_head _ _ _ _) _).bind fun _ h' => ⟨h.trans h', rfl⟩

theorem all_lazyFin (t : LTok C) (mu) (s : SimSt C) :
    All (fun r => ∃ g, r.2 = (program C (t.1.fill g, t.2) mu s.1, s.2)) (lazyFin t mu s) := by
  unfold lazyFin
  exact all_any fun g => ⟨g, rfl⟩

theorem mem_program {t : Token C} {mu} {st : C.St} {e} (h : e ∈ (program C t mu st).prog) :
    (∃ ctr, e.1 = ⟨.H23, C.z3' t.1.pub.ch2 t.1.a.toList mu ctr⟩) ∨ e ∈ st.prog := by
  refine (List.mem_append.1 h).imp_left fun h => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
  exact ⟨_, rfl⟩

theorem div_pow_nonneg (a n : Nat) : (0 : Rat) ≤ (a : Rat) / 2 ^ n := by
  have := div_le_div_right' (c := 2 ^ n) (Rat.le_of_lt (Rat.pow_pos (by decide))) (Rat.natCast_nonneg (a := a))
  simpa [Rat.div_def] using this

theorem le_of_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

/-! ### The flag `bad` -/

/-- The field `a₁ … a₆` of an input of `H₂³`. -/
def field (C : Ctx) (l : Bits) : Bits := (l.drop (3 * C.P.lam + 64 + C.P.lam)).take (6 * C.P.lam)

theorem field_eq (ch2 : C.Ch2) (x : Part C) (g) (r : Bits) :
    field C (toBits ch2 ++ bitsK (x.fill g).a.toList ++ r) = bitsK g.toList := by
  have e0 : (x.fill g).a.toList = x.a0 g :: g.toList := Vector.toList_append (xs := #v[x.a0 g]) (ys := g)
  have e : toBits ch2 ++ bitsK (x.a0 g :: g.toList) ++ r =
      (toBits ch2 ++ toBits (x.a0 g).val) ++ (bitsK g.toList ++ r) := by
    simp only [bitsK, List.flatMap_cons, List.append_assoc]
  rw [e0, e, field, List.drop_left' (by simp), List.take_left' (by simp)]

def Covers (L : List Bits) (st : C.St) : Prop :=
  (∀ q ∈ st.log, q.tag = .H23 → field C q.inp ∈ L) ∧ ∀ e ∈ st.prog, field C e.1.inp ∈ L

theorem Covers.same {L} {st st' : C.St} (h : Covers L st) (hs : Same st st') : Covers L st' :=
  ⟨fun q hq ht => h.1 q (hs.log q hq ht) ht, fun e he => h.2 e (hs.prog ▸ he)⟩

theorem Covers.log {L} {st : C.St} (h : Covers L st) (q : Query) :
    Covers (field C q.inp :: L) { st with log := q :: st.log } := by
  refine ⟨fun x hx ht => ?_, fun e he => List.mem_cons_of_mem _ (h.2 e he)⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h.1 x hx ht)

theorem Covers.program {L} {st : C.St} (h : Covers L st) (x : Part C) (g ans mu) :
    Covers (bitsK g.toList :: L) (Single.program C (x.fill g, ans) mu st) := by
  refine ⟨fun q hq ht => List.mem_cons_of_mem _ (h.1 q hq ht), fun e he => ?_⟩
  rcases mem_program he with ⟨ctr, he⟩ | he
  · rw [he]; dsimp only
    rw [Ctx.z3', List.append_assoc _ (toBits mu), field_eq]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h.2 e he)

theorem Covers.bad {L} {st : C.St} (h : Covers L st) {x : Part C} {g ans mu}
    (hb : (Single.program C (x.fill g, ans) mu st).bad = true) : st.bad = true ∨ ∃ l ∈ L, bitsK g.toList = l := by
  simp only [Single.program, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.isPrefixOf_iff_prefix] at hb
  refine hb.imp_right fun ⟨q, hq, ht, r, hr⟩ => ⟨field C q.inp, ?_, by rw [← hr, field_eq]⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact h.1 q hq ht
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact h.2 e he

theorem avg_field (L : List Bits) {N : Nat} (hL : L.length ≤ N) :
    avg (fun g : Vector C.K 6 => ind (∃ l ∈ L, bitsK g.toList = l)) ≤ (N : Rat) / 2 ^ (6 * C.P.lam) := by
  refine Rat.le_trans (avg_ind_exists_le_mul L _ fun l _ => avg_ind_le_of_unique fun a b ha hb => ?_) ?_
  · have : C.z3 0 a.toList 0 = C.z3 0 b.toList 0 := by rw [Ctx.z3, Ctx.z3, ha, hb]
    exact Vector.toList_inj.1 (Ctx.z3_inj (by simp) this).2.1
  · rw [card_vector, card_gf, ← Nat.pow_mul, Nat.mul_comm]
    refine Rat.le_trans (le_of_eq' ?_)
      (div_le_div_right' (Rat.le_of_lt (Rat.pow_pos (by decide))) (Rat.natCast_le_natCast.2 hL))
    simp [Rat.natCast_pow, Rat.div_def]

def cls : Bool → SignerQ C (LTok C) → Bool
  | true => SignerQ.isFin
  | false => SignerQ.isRO .H23

theorem lazy_bad (fuel pk) {X : Prog (SignerSig C (LTok C)) α} {h n : Nat}
    (h1 : X.AtMost SignerQ.isFin n) (h2 : X.AtMost (SignerQ.isRO .H23) h) :
    wp (X.simulate (lazySigner fuel pk) ({}, [])) [] (fun r => ind (r.1.2.1.bad = true)) ≤
      (n : Rat) * (h + n) / 2 ^ (6 * C.P.lam) := by
  have keep {γ : Type} {p : Prog C.O (γ × SimSt C)} {s : SimSt C} (c)
      (hp : All (fun r => r.2.1.bad = s.1.bad) p) :
      wp p c (fun r => ind (r.1.2.1.bad = true)) ≤ ind (s.1.bad = true) + (0 + 0) := by
    rw [Rat.add_zero, Rat.add_zero, ← wp_const p c (ind (s.1.bad = true))]
    exact wp_mono_on (hp.simulate _ c) fun r hr => le_of_eq' (by rw [hr])
  have key := potential_wp (S := SignerSig C (LTok C)) (h := lazySigner fuel pk) [true] cls
    (fun _ => ((h + n : Nat) : Rat) / 2 ^ (6 * C.P.lam)) (fun _ => div_pow_nonneg _ _)
    (fun s _ m => ∃ L, Covers L s.1 ∧ L.length + m true + m false ≤ h + n) (fun s _ => ind (s.1.bad = true))
    (fun x s c m ⟨L, hL, hlen⟩ hm => by
      have d (i) : decBudget (S := SignerSig C (LTok C)) cls x m i ≤ m i := by unfold decBudget; split <;> omega
      have d1 := d true; have d2 := d false
      have d' (i) (hi : cls i x = true) : decBudget (S := SignerSig C (LTok C)) cls x m i + 1 = m i := by
        have := hm i hi; unfold decBudget; rw [ite_eq_left hi]; omega
      generalize decBudget (S := SignerSig C (LTok C)) cls x m = m' at *
      cases x with
      | ro x =>
        refine ((all_lazyAsk x s).simulate _ c).mono fun r hr => ?_
        rcases hr with e | e
        · exact ⟨L, by rw [e]; exact hL, by omega⟩
        by_cases ht : x.tag = .H23
        · have := d' false (decide_eq_true ht)
          exact ⟨field C x.inp :: L, by rw [e]; exact hL.log x, by rw [List.length_cons]; omega⟩
        · exact ⟨L, by rw [e]; exact hL.same (Same.cons _ ht), by omega⟩
      | pre => exact ((all_lazyPre fuel pk s).simulate _ c).mono fun r hr => ⟨L, hL.same hr.1, by omega⟩
      | fin t mu =>
        refine ((all_lazyFin t mu s).simulate _ c).mono fun r ⟨g, e⟩ => ?_
        have := d' true rfl
        exact ⟨bitsK g.toList :: L, by rw [e]; exact hL.program _ _ _ _, by rw [List.length_cons]; omega⟩)
    (fun x s c m ⟨L, hL, hlen⟩ _ => by
      cases x with
      | ro x => exact keep c ((all_lazyAsk x s).mono fun r hr => by rcases hr with e | e <;> rw [e])
      | pre => exact keep c ((all_lazyPre fuel pk s).mono fun r hr => hr.1.bad)
      | fin t mu =>
        show wp (lazyFin t mu s) c (fun r => ind (r.1.2.1.bad = true)) ≤
          ind (s.1.bad = true) + (((h + n : Nat) : Rat) / 2 ^ (6 * C.P.lam) + 0)
        rw [lazyFin, wp_bind, wp_gen, Rat.add_zero]
        simp only [wp_pure]
        refine Rat.le_trans (avg_mono fun g => ind_mono hL.bad) (Rat.le_trans (avg_ind_or_le _ _) ?_)
        rw [avg_const]
        exact Rat.add_le_add_left.2 (avg_field L (by omega)))
    (A := X) (n := fun i => bif i then n else h) (fun | true => h1 | false => h2) (s := ({}, [])) (c := [])
    ⟨[], ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, by simp; omega⟩
  refine Rat.le_trans key (le_of_eq' ?_)
  rw [ind_false (by simp)]
  simp only [lsum_cons, lsum_nil, Bool.cond_true, Rat.natCast_add, Rat.zero_add, Rat.add_zero, Rat.div_def, Rat.mul_assoc]

/-! ### Functions of the IVs and gate labels -/

/-- The expectation of `f` after `p` is at most that of `G` before it, over the completions of `H₄`. -/
structure Le (p : Prog C.O α) (f : α → (D4 C → C.Ans) → Rat) (G : (D4 C → C.Ans) → Rat) : Prop where
  le : ∀ c, wp p c (fun r => avgFun (enc4 C) r.2 (f r.1)) ≤ avgFun (enc4 C) c G

section
variable {f : β → (D4 C → C.Ans) → Rat} {G : (D4 C → C.Ans) → Rat}

theorem Le.bind {P : α → Prop} {p : Prog C.O α} {k : α → Prog C.O β} (hp : All P p)
    (h : ∀ a, P a → Le (k a) f G) : Le (p.bind k) f G := ⟨fun c => by
  rw [wp_bind, ← wp_avgFun_const enc4_inj p c G]
  exact wp_mono_on (hp.simulate _ c) fun r hr => (h r.1 hr).le r.2⟩

theorem Le.any {p : Prog C.O α} {k : α → Prog C.O β} (h : ∀ a, Le (k a) f G) : Le (p.bind k) f G :=
  Le.bind (all_of_forall (fun _ => trivial) p) fun a (_ : True) => h a

theorem Le.of_all {p : Prog C.O β} (h : All (fun a => f a = G) p) : Le p f G := ⟨fun c => by
  rw [← wp_avgFun_const enc4_inj p c G]
  exact wp_mono_on (h.simulate _ c) fun r hr => le_of_eq' (by rw [hr])⟩

theorem Le.bits {n : Nat} {k : BitVec n → Prog C.O β} (G' : BitVec n → (D4 C → C.Ans) → Rat)
    (hG : ∀ H, avg (fun d => G' d H) ≤ G H) (h : ∀ d, Le (k d) f (G' d)) : Le ((Prog.bits n).bind k) f G :=
  ⟨fun c => by
    rw [wp_bind, wp_bits]
    refine Rat.le_trans (avg_mono fun d => (h d).le c) ?_
    rw [← avgFun_avg_comm fun H d => G' d H]
    exact avgFun_mono fun H _ => hG H⟩

theorem Le.h4 {k : BitVec 128 → Prog C.O β} (B : BitVec 128 → (D4 C → C.Ans) → Rat) (p lbl)
    (h : ∀ iv, Le (k iv) f (B iv)) :
    Le ((C.hash .H4 (C.zH4 p lbl) 128).bind k) f fun H => B ((H (p, lbl)).setWidth 128) H := ⟨fun c => by
  rw [Ctx.hash, bind_assoc', wp_bind, ← wp_avgFun_const enc4_inj (ask (S := C.O) ⟨.H4, C.zH4 p lbl⟩) c]
  refine wp_mono_on (P := fun r => r.2.lookup (enc4 C (p, lbl)) = some r.1)
    (all_run_ask (fun _ h => h) fun _ _ => lookup_cons_self _ _ _) fun r hr => ?_
  exact Rat.le_trans ((h _).le r.2) (avgFun_mono fun H hH => le_of_eq' (by rw [hH _ _ hr]))⟩
end

theorem labels_reconstruct (iv uh δ coms nodes c cmult) :
    All (fun rc => rc.labels.length = C.P.nmult) (C.reconstruct iv uh δ coms nodes c cmult) := by
  unfold Ctx.reconstruct
  simp only [bind_eq, pure_eq]
  exact all_any fun _ => all_any fun _ => all_pure.2 (by simp [Ctx.labels])

theorem head_le (pk lbl δ o) (F : C.Masks → (D4 C → C.Ans) → Rat) (B : BitVec 128 → (D4 C → C.Ans) → Rat)
    (hB : ∀ H iv (l : List C.Key), l.length = C.P.nmult →
      avg (fun d : BitVec C.P.ell => F ⟨iv, l.map (· ^^^ d.setWidth _)⟩ H) ≤ B iv H) :
    Le (head C pk lbl δ o) (fun x => F x.2) fun H => B ((H (o.1, lbl)).setWidth 128) H := by
  unfold head
  refine Le.any fun _ => Le.any fun _ => Le.any fun _ => Le.h4 B _ _ fun iv => Le.any fun _ =>
    Le.bind (labels_reconstruct _ _ _ _ _ _ _) fun rc hl => Le.any fun _ =>
    Le.bits (fun d => F ⟨iv, rc.labels.map (· ^^^ d.setWidth _)⟩) (fun H => hB H iv _ hl) fun d =>
    Le.any fun _ => Le.any fun _ => Le.of_all (all_pure.2 rfl)

/-- A function of `H₄` and the recorded masks that grows by at most `ε` with each presignature. -/
theorem lazy_masks (fuel pk) {X : Prog (SignerSig C (LTok C)) α} {n : Nat} (hX : X.AtMost SignerQ.isPre n)
    (F : List C.Masks → (D4 C → C.Ans) → Rat) (B : List C.Masks → BitVec 128 → (D4 C → C.Ans) → Rat)
    {ε : Rat} (hε : 0 ≤ ε)
    (hB : ∀ ms H iv (l : List C.Key), l.length = C.P.nmult →
      avg (fun d : BitVec C.P.ell => F (⟨iv, l.map (· ^^^ d.setWidth _)⟩ :: ms) H) ≤ B ms iv H)
    (hF : ∀ ms lbl H, ms.length + 1 ≤ n → avg (fun p => B ms ((H (p, lbl)).setWidth 128) H) ≤ F ms H + ε) :
    wp (X.simulate (lazySigner fuel pk) ({}, [])) [] (fun r => avgFun (enc4 C) r.2 (F r.1.2.2)) ≤
      avgFun (enc4 C) [] (F []) + n * ε := by
  have keep {γ : Type} {p : Prog C.O (γ × SimSt C)} {s : SimSt C} (c) (hp : All (fun r => r.2.2 = s.2) p) :
      wp p c (fun r => avgFun (enc4 C) r.2 (F r.1.2.2)) ≤ avgFun (enc4 C) c (F s.2) + (0 + 0) := by
    rw [Rat.add_zero, Rat.add_zero]
    exact (Le.of_all (f := fun r : γ × SimSt C => F r.2.2) (hp.mono fun _ e => congrArg F e)).le c
  have step (s : SimSt C) (h : Only23 s.1) (hl : s.2.length + 1 ≤ n) :
      Le (lazyPre fuel pk s) (fun r => F r.2.2) fun H => F s.2 H + ε := by
    unfold lazyPre
    refine Le.any fun ans => Le.bind (all_same (no23_label pk) _) fun lbl hs =>
      Le.bits (fun p H => B s.2 ((H (p, lbl.1)).setWidth 128) H) (fun H => hF _ _ H hl) fun p =>
      Le.any fun nodes => ⟨fun c => ?_⟩
    have := (head_le pk lbl.1 (openingOf C ans) (p, nodes.toList) (fun m => F (m :: s.2)) (B s.2) (hB s.2)).le c
    rw [← wp_run_eq (no23_head _ _ _ _) (h.same hs)] at this
    rw [wp_bind]
    simpa only [wp_pure] using this
  have key := potential_wp (S := SignerSig C (LTok C)) (h := lazySigner fuel pk) [()] (fun _ => SignerQ.isPre)
    (fun _ => ε) (fun _ => hε) (fun s _ m => Only23 s.1 ∧ s.2.length + m () ≤ n)
    (fun s c => avgFun (enc4 C) c (F s.2))
    (fun x s c m hI hm => by
      cases x with
      | ro x =>
        refine ((all_lazyAsk x s).simulate _ c).mono fun r hr => ?_
        rcases hr with e | e <;> rw [e] <;> exact hI
      | pre =>
        refine ((all_lazyPre fuel pk s).simulate _ c).mono fun r hr => ⟨hI.1.same hr.1, ?_⟩
        have := hm () rfl; have := hI.2
        show r.1.2.2.length + (m () - 1) ≤ n
        rw [hr.2]; omega
      | fin t mu =>
        refine ((all_lazyFin t mu s).simulate _ c).mono fun r ⟨g, e⟩ => ?_
        rw [e]
        exact ⟨fun e he => (mem_program he).elim (fun ⟨_, h⟩ => by rw [h]) (hI.1 e), hI.2⟩)
    (fun x s c m hI hm => by
      cases x with
      | ro x => exact keep c ((all_lazyAsk x s).mono fun r hr => by rcases hr with e | e <;> rw [e])
      | fin t mu => exact keep c ((all_lazyFin t mu s).mono fun r ⟨_, e⟩ => by rw [e])
      | pre =>
        have := (step s hI.1 (by have := hm () rfl; have := hI.2; omega)).le c
        rw [avgFun_add, avgFun_const, ← Rat.add_zero ε] at this
        exact this)
    (A := X) (n := fun _ => n) (fun _ => hX) (s := ({}, [])) (c := [])
    ⟨fun _ h => (by cases h), by simp⟩
  simpa only [lsum_cons, lsum_nil, Rat.add_zero] using key

theorem lazy_collide (hP : Ctx.ParamsOK C.P) (fuel pk) {X : Prog (SignerSig C (LTok C)) α} {n : Nat}
    (hX : X.AtMost SignerQ.isPre n) :
    wp (X.simulate (lazySigner fuel pk) ({}, [])) [] (fun r => ind (collide C r.1.2.2 = true)) ≤ epsClash C n := by
  have h0 : (0 : Rat) ≤ C.P.lam / 2 ^ 128 * (C.P.nmult / 2 ^ C.P.lam) :=
    Rat.mul_nonneg (div_pow_nonneg _ _) (div_pow_nonneg _ _)
  have key := lazy_masks fuel pk hX (fun ms H => ind (Fat H ∨ collide C ms = true))
    (fun ms iv H => ind (Fat H ∨ collide C ms = true) +
      lsum ms fun m => ind (¬Fat H ∧ iv = m.iv) * (C.P.nmult / 2 ^ C.P.lam))
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) h0)
    (fun ms H iv l hl => by
      by_cases hf : Fat H
      · simp only [hf, true_or, not_true, false_and, ind_false not_false, Rat.zero_mul, lsum_zero, avg_const,
          Rat.add_zero, Rat.le_refl]
      · simp only [hf, false_or, not_false_eq_true, true_and, collide, Bool.or_eq_true, List.any_eq_true]
        refine Rat.le_trans (avg_ind_or_le _ _) ?_
        rw [avg_const, Rat.add_comm]
        exact Rat.add_le_add_left.2
          (Rat.le_trans (avg_ind_exists_le _ _) (lsum_mono fun m _ => avg_clash hP _ _ hl m)))
    (fun ms lbl H hl => by
      rw [avg_add, avg_const, avg_lsum]
      refine Rat.add_le_add_left.2 (Rat.le_trans (lsum_le_length_mul fun m _ => ?_)
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.le_of_succ_le hl)) h0))
      rw [avg_mul_right]
      exact Rat.mul_le_mul_of_nonneg_right (avg_iv H lbl m.iv) (div_pow_nonneg _ _))
  refine Rat.le_trans (wp_mono _ _ fun r => le_avgFun fun H _ => ind_mono Or.inr) (Rat.le_trans key ?_)
  have e : (n : Rat) * (n * (C.P.lam / 2 ^ 128 * (C.P.nmult / 2 ^ C.P.lam))) =
      (n : Rat) * n * C.P.nmult * C.P.lam / 2 ^ (C.P.lam + 128) := by
    rw [Lean.Grind.Semiring.pow_add (2 : Rat) C.P.lam 128]
    generalize (2 : Rat) ^ C.P.lam = a
    generalize (2 : Rat) ^ 128 = b
    simp only [Rat.div_def, Rat.inv_mul_rev]
    generalize a⁻¹ = a'
    generalize b⁻¹ = b'
    clear key h0
    grind
  rw [e, avgFun_nil, epsClash, Rat.add_comm]
  exact Rat.add_le_add_left.2 (Rat.le_trans
    (avg_mono fun H => ind_mono fun h => h.resolve_right Bool.false_ne_true) (avg_fat hP))

theorem lazy_pre_eq (pk : PK C.P) (s : SimSt C) (c) (f : ((C.Pub × Token C) × SimSt C) × _ → Rat) :
    wp (simSigner C (ask (S := C.O)) (fun lbl δ => C.sprAnswer (.new lbl δ)) (simDraft C pk) pk .pre s) c f =
      wp (lazyPre (2 ^ 32) pk s) c fun r => avg fun g =>
        f (((r.1.1.1, r.1.1.2.1.fill g, r.1.1.2.2), r.1.2), r.2) := by
  unfold simSigner lazyPre
  generalize 2 ^ 32 = fuel
  simp only [Ctx.sprAnswer, simDraft_eq, bind_eq, pure_eq, Ctx.run, simulate_bind, run_gen, simulate_pure,
    wp_bind, wp_pure, wp_gen, Part.fill]

end Faest.Single.Flags
