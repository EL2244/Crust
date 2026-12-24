import Faest.Proof.Events
import Faest.Proof.ProbSim
import Faest.Proof.ProbFun
import Faest.Proof.Bits
/-! Programs that never query `H₂¹, H₂², H₂³`, run against the logged oracle. -/
namespace Faest
open Prog
namespace SimBad
variable {C : Ctx} {α β : Type}

def loud (q : Query) : Bool := q.tag = .H21 || q.tag = .H22 || q.tag = .H23

abbrev Quiet (p : Prog C.O α) : Prop := p.AtMost (S := C.O) loud 0

/-- `st'` differs from `st` only by quiet log entries. -/
structure StSame (st st' : Ctx.St C) : Prop where
  prog : st'.prog = st.prog
  recs : st'.recs = st.recs
  bad : st'.bad = st.bad
  log : st'.log.filter loud = st.log.filter loud

def CSame {m : Nat} (c c' : Cache m) : Prop := c'.filter (fun e => loud e.1) = c.filter (fun e => loud e.1)

theorem StSame.refl (st : Ctx.St C) : StSame st st := ⟨rfl, rfl, rfl, rfl⟩
theorem StSame.trans {a b c : Ctx.St C} (h : StSame a b) (h' : StSame b c) : StSame a c :=
  ⟨h'.prog.trans h.prog, h'.recs.trans h.recs, h'.bad.trans h.bad, h'.log.trans h.log⟩
theorem CSame.trans {m : Nat} {a b c : Cache m} (h : CSame a b) (h' : CSame b c) : CSame a c :=
  Eq.trans h' h

def ProgLoud (st : Ctx.St C) : Prop := ∀ e ∈ st.prog, loud e.1 = true

theorem lookup_none {st : Ctx.St C} (h : ProgLoud st) {q : Query} (hq : loud q = false) :
    st.prog.lookup q = none :=
  lookup_eq_none_iff'.2 fun a ha => by have := h _ ha; simp [hq] at this

theorem logged_quiet {st : Ctx.St C} (h : ProgLoud st) {q : Query} (hq : loud q = false) :
    C.logged (ask (S := C.O)) q st =
      (ask (S := C.O) q).bind fun a => .pure (a, { st with log := q :: st.log }) := by
  simp [Ctx.logged, lookup_none h hq]

theorem run_query (q : Query) (k : C.Ans → Prog C.O α) (st : Ctx.St C) :
    C.run (ask (S := C.O)) (.query (S := C.O) q k) st =
      (C.logged (ask (S := C.O)) q st).bind fun r => C.run (ask (S := C.O)) (k r.1) r.2 := rfl

theorem quiet_query {q : Query} {k : C.Ans → Prog C.O α} (h : Quiet (.query (S := C.O) q k)) :
    loud q = false ∧ ∀ a, Quiet (k a) := by
  unfold Quiet AtMost at h
  cases hq : loud q <;> simp [hq] at h
  exact ⟨rfl, h⟩

theorem all_quiet {p : Prog C.O α} (hp : Quiet p) {st : Ctx.St C} (h : ProgLoud st) (c) :
    All (fun r => StSame st r.1.2 ∧ CSame c r.2) (run (C.run (ask (S := C.O)) p st) c) := by
  induction p generalizing st c with
  | pure a => exact ⟨StSame.refl _, rfl⟩
  | unif n k ih => exact fun i => ih i (hp i) h c
  | query q k ih =>
    obtain ⟨hq, hk⟩ := quiet_query hp
    rw [run_query, logged_quiet h hq, all_run_bind, all_run_bind]
    have hs : StSame st { st with log := q :: st.log } := ⟨rfl, rfl, rfl, by simp [hq]⟩
    refine all_run_ask (fun a _ => ?_) (fun _ a => ?_)
    · exact (ih a (hk a) (st := { st with log := q :: st.log }) h c).mono fun r hr => ⟨hs.trans hr.1, hr.2⟩
    · exact (ih a (hk a) (st := { st with log := q :: st.log }) h _).mono fun r hr =>
        ⟨hs.trans hr.1, CSame.trans (by simp [CSame, hq]) hr.2⟩

theorem wp_quiet_eq {p : Prog C.O α} (hp : Quiet p) {st : Ctx.St C} (h : ProgLoud st) (c) (g) :
    wp (C.run (ask (S := C.O)) p st) c (fun r => g (r.1.1, r.2)) = wp p c g := by
  induction p generalizing st c with
  | pure a => rfl
  | unif n k ih =>
    have : C.run (ask (S := C.O)) (.unif n k) st = .unif n fun i => C.run (ask (S := C.O)) (k i) st := rfl
    rw [this, wp_unif, wp_unif]; exact avg_congr fun i => ih i (hp i) h c
  | query q k ih =>
    obtain ⟨hq, hk⟩ := quiet_query hp
    have : (Prog.query (S := C.O) q k) = (ask (S := C.O) q).bind k := rfl
    rw [run_query, logged_quiet h hq, wp_bind, wp_bind, this, wp_bind]
    congr 1; funext r
    exact ih r.1 (hk _) (st := { st with log := q :: st.log }) h r.2

theorem wp_quiet_le {p : Prog C.O α} (hp : Quiet p) {st : Ctx.St C} (h : ProgLoud st) (c) {f g}
    (hfg : ∀ a st' c', StSame st st' → CSame c c' → f ((a, st'), c') ≤ g (a, c')) :
    wp (C.run (ask (S := C.O)) p st) c f ≤ wp p c g := by
  rw [← wp_quiet_eq hp h]
  exact wp_mono_on (all_quiet hp h c) fun r hr => hfg _ _ _ hr.1 hr.2

/-! ### Query counts of the scheme's subroutines -/

theorem atMost_hash (P : Query → Bool) (t : Tag) (inp : Bits) (n : Nat) :
    (C.hash t inp n).AtMost (S := C.O) P (if P ⟨t, inp⟩ then 1 else 0) :=
  (atMost_ask (S := C.O) (p := P) ⟨t, inp⟩).map _

theorem atMost_hash_tag (t t' : Tag) (inp : Bits) (n : Nat) :
    (C.hash t' inp n).AtMost (S := C.O) (fun q : Query => q.tag = t) (if t' = t then 1 else 0) := by
  simpa using atMost_hash (C := C) (fun q : Query => q.tag = t) t' inp n

variable {P : Query → Bool}

theorem zero_hash {t : Tag} {inp : Bits} (h : P ⟨t, inp⟩ = false) (n : Nat) :
    (C.hash t inp n).AtMost (S := C.O) P 0 := by simpa [h] using atMost_hash (C := C) P t inp n

theorem zero_bind {a : Prog C.O α} {f : α → Prog C.O β} (h : a.AtMost (S := C.O) P 0)
    (hf : ∀ x, (f x).AtMost (S := C.O) P 0) : (a.bind f).AtMost (S := C.O) P 0 := h.bind hf

theorem zero_mapList {f : α → Prog C.O β} {l : List α} (h : ∀ x, (f x).AtMost (S := C.O) P 0) :
    (mapList f l).AtMost (S := C.O) P 0 := by
  simpa using atMost_mapList (p := P) (S := C.O) (l := l) fun x _ => h x

theorem zero_vec {a : Prog C.O α} (h : a.AtMost (S := C.O) P 0) (m : Nat) :
    (vec a m).AtMost (S := C.O) P 0 := by simpa using atMost_vec (S := C.O) h m

theorem zero_uhash (hP : ∀ q, P q = true → loud q = true) (iv) : (C.uhash iv).AtMost (S := C.O) P 0 := by
  unfold Ctx.uhash; split
  · trivial
  · refine zero_hash ?_ _
    cases h : P _
    · rfl
    · simpa [loud] using hP _ h

theorem zero_reconstruct (hP : ∀ q, P q = true → loud q = true) (iv uh δ coms nodes c cmult) :
    (C.reconstruct iv uh δ coms nodes c cmult).AtMost (S := C.O) P 0 := by
  have h1 : ∀ inp, P ⟨.H1, inp⟩ = false := fun inp => by
    cases h : P _
    · rfl
    · simpa [loud] using hP _ h
  have h5 : ∀ inp, P ⟨.H5, inp⟩ = false := fun inp => by
    cases h : P _
    · rfl
    · simpa [loud] using hP _ h
  refine zero_bind (zero_bind (zero_mapList fun _ => zero_hash (h1 _) _) fun _ => zero_hash (h1 _) _) fun _ => ?_
  exact zero_bind (zero_mapList fun _ => zero_hash (h5 _) _) fun _ => trivial

theorem verify_atMost {t : Tag} (ht : t = .H21 ∨ t = .H22 ∨ t = .H23) (pk msg σ) :
    (C.verify pk msg σ).AtMost (S := C.O) (fun q : Query => q.tag = t) 1 := by
  have hP : ∀ q : Query, decide (q.tag = t) = true → loud q = true := by
    intro q h; rcases ht with rfl | rfl | rfl <;> simp_all [loud]
  have e : (1 : Nat) = 0 + 1 := rfl
  unfold Ctx.verify
  refine e ▸ AtMost.bind (zero_hash ?_ _) fun mu => e ▸ AtMost.bind (zero_hash ?_ _) fun iv => ?_
  · rcases ht with rfl | rfl | rfl <;> simp
  · rcases ht with rfl | rfl | rfl <;> simp
  dsimp only
  split
  · trivial
  refine e ▸ AtMost.bind (zero_uhash hP _) fun uh => ?_
  split
  · trivial
  refine e ▸ AtMost.bind (zero_reconstruct hP _ _ _ _ _ _ _) fun rc => ?_
  refine AtMost.mono (n := (if Tag.H21 = t then 1 else 0) + ((if Tag.H22 = t then 1 else 0) +
    (if Tag.H23 = t then 1 else 0))) (AtMost.bind (atMost_hash_tag t _ _ _) fun ch1 =>
      AtMost.bind (atMost_hash_tag t _ _ _) fun ch2 => AtMost.map (atMost_hash_tag t _ _ _) _) ?_
  rcases ht with rfl | rfl | rfl <;> simp

end SimBad
end Faest
