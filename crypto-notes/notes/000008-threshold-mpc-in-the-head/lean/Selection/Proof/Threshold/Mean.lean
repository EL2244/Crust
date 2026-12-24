import Selection.Proof.Threshold.Basic
/-! Means under the real PRF that do not depend on its keys. -/
namespace Selection.Thr
open Faest Protocol
open Faest.Prog hiding pure bind
variable {G : Protocol} {α β : Type} (F : G.S.Functions) (f : Prf G)

abbrev Keys (G : Protocol) := KeyName G → BitVec G.keyBits

def reply (K : Keys G) : (q : PrfQ G) → G.PrfSig.R q
  | .fn q => F q
  | .coins key x => f.coins (K key) x
  | .mask key x => f.mask (K key) x

/-- Under the keys `K`, every output satisfies `P`. -/
def Sure (K : Keys G) (P : α → Prop) : Prog G.PrfSig α → Prop
  | .pure a => P a
  | .unif _ k => ∀ i, Sure K P (k i)
  | .query q k => Sure K P (k (reply F f K q))

/-- `U` of the output has mean `c`, whatever keys were drawn before. -/
def Mean (U : α → Rat) (c : Rat) (p : Prog G.PrfSig α) : Prop :=
  ∀ ring, ex F (p.simulate (G.realPrf f) ring) (fun r => U r.1) = c

variable {F f} {K : Keys G} {P : α → Prop} {Q : β → Prop}

theorem sure_pure {a} : Sure F f K P (.pure a) ↔ P a := Iff.rfl
theorem sure_bind {p} {g : α → Prog G.PrfSig β} : Sure F f K Q (p.bind g) ↔ Sure F f K (fun a => Sure F f K Q (g a)) p := by
  induction p with
  | pure a => exact Iff.rfl
  | unif n k ih => exact forall_congr' ih
  | query q k ih => exact ih _
theorem sure_all {p} (h : ∀ a, P a) : Sure F f K P p := by
  induction p with
  | pure a => exact h a
  | unif n k ih => exact ih
  | query q k ih => exact ih _
theorem Sure.mono {P' : α → Prop} {p} (h : Sure F f K P p) (e : ∀ a, P a → P' a) : Sure F f K P' p := by
  induction p with
  | pure a => exact e a h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ h
theorem sure_call {p : Prog G.S.All α} (h : Deterministic p) : Sure F f K P (G.call p) ↔ P (val F p) := by
  induction p with
  | pure a => exact Iff.rfl
  | unif n k _ => exact False.elim h
  | query q k ih => exact ih (F q) (h _)
theorem sure_mu (hG : G.Valid) {msg} {P} : Sure F f K P (G.call (G.S.others (G.mu msg))) ↔ P (muOf F msg) :=
  sure_call (det_others (hG.mu_det _))
theorem sure_digest (hG : G.Valid) {pk msg} {P} : Sure F f K P (G.call (G.S.others (G.digest pk msg))) ↔ P (digestOf F pk msg) :=
  sure_call (det_others (hG.digest_det _ _))
theorem sure_challenge {pub a μ} {P} : Sure F f K P (G.call (G.S.challenge pub a μ)) ↔ P (challengeOf F pub a μ) :=
  sure_call (det_challenge ..)

def Agrees (K : Keys G) (ring : G.Keyring) : Prop := ∀ x w, ring.lookup x = some w → K x = w

theorem ex_key (key) (ring : G.Keyring) {U c}
    (h : ∀ r : BitVec G.keyBits × G.Keyring, (∀ K, Agrees K r.2 → Agrees K ring ∧ r.1 = K key) → U r = c) :
    ex F (Group.lazily (bits _) key ring) U = c := by
  rw [ex_lazily F (Faest.Thr.samples_bits _), once]
  split
  · next b e => exact h _ fun K hK => ⟨hK, (hK _ _ e).symm⟩
  · next e =>
    refine (avg_congr fun b => h _ fun K hK => ⟨fun y w hy => hK y w ?_, (hK _ _ List.lookup_cons_self).symm⟩).trans (avg_const _)
    rwa [lookup_cons, ite_eq_right fun q => by rw [q, e] at hy; cases hy]

theorem Mean.sure {U : β → Rat} {c p} {g : α → Prog G.PrfSig β} (h : ∀ K, Sure F f K (fun a => Mean F f U c (g a)) p) :
    Mean F f U c (p.bind g) := fun ring => by
  replace h (K) (_ : Agrees K ring) := h K
  induction p generalizing ring with
  | pure a => exact h (fun x => (ring.lookup x).getD 0) (fun _ _ e => by simp only [e, Option.getD_some]) ring
  | unif n k ih => rw [unif_bind, simulate_unif, ex_unif, avg_congr fun i => ih i ring fun K hK => h K hK i, avg_const]
  | query q k ih =>
    cases q with
    | fn q => exact ih (F q) ring h
    | _ key x =>
      simp only [query_bind, simulate_query, realPrf, bind_eq, pure_eq, ex_bind, ex_pure]
      exact ex_key key ring fun r hr => ih _ _ fun K hK => by
        rw [(hr K hK).2]; exact h K (hr K hK).1

theorem Mean.skip {U : β → Rat} {c} {p : Prog G.PrfSig α} {g : α → Prog G.PrfSig β} (h : ∀ a, Mean F f U c (g a)) : Mean F f U c (p.bind g) :=
  Mean.sure fun _ => sure_all h

theorem Mean.pure {U : α → Rat} (a) : Mean F f U (U a) (.pure a) := fun _ => rfl

theorem Mean.call {p : Prog G.S.All α} {g : α → Prog G.PrfSig β} {U c} (hg : ∀ a, Mean F f U (c a) (g a)) :
    Mean F f U (ex F p c) ((G.call p).bind g) := fun ring => by
  rw [simulate_bind, sim_call (passes_real f)]
  simp only [ex_bind, ex_pure]
  exact congrArg _ (funext fun a => hg a ring)

theorem Mean.ex_eq {U : α → Rat} {c p} (h : Mean F f U c p) : ex F (G.withPrf f p) U = c := by
  simp only [withPrf, bind_eq, pure_eq, ex_bind, ex_pure]; exact h []

/-- What holds under all keys holds on every run. -/
theorem ex_congr_sure {p} (h : ∀ K, Sure F f K P p) {U V : α → Rat} (e : ∀ a, P a → U a = V a) :
    ex F (G.withPrf f p) U = ex F (G.withPrf f p) V := by
  have z : ex F (G.withPrf f p) (fun a => U a - V a) = 0 := by
    have := Mean.sure (F := F) (f := f) (U := fun a => U a - V a) (c := 0) (p := p) (g := .pure) fun K =>
      (h K).mono fun a ha _ => by show U a - V a = 0; rw [e a ha, Rat.sub_self]
    rw [bind_pure'] at this
    exact this.ex_eq
  have := ex_add F (G.withPrf f p) (fun a => U a - V a) V
  rw [z, Rat.zero_add] at this
  rw [← this]
  exact congrArg _ (funext fun a => by grind)

theorem sure_simulate {S : Sig} {σ : Type} {h : Handler S G.PrfSig σ} {I : σ → Prop}
    (hI : ∀ q s, I s → Sure F f K (fun r => I r.2) (h q s)) (p : Prog S α) {s : σ} (hs : I s) :
    Sure F f K (fun r => I r.2) (p.simulate h s) := by
  induction p generalizing s with
  | pure a => exact hs
  | unif n k ih => exact fun i => ih i hs
  | query q k ih => rw [simulate_query, sure_bind]; exact (hI q s hs).mono fun r hr => ih r.1 hr

end Selection.Thr
