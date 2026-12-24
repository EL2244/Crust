import Consensus.Proof.Core
/-! From segments of finalized blocks to one chain, for any rules of voting. A segment runs from the header on which an
epoch opens to a finalized block. The rules of voting enter through four facts on segments alone. -/
namespace Consensus.Frame
open Common Finset Classical

variable (G : Setting)
/-- The first game's rules, with no rule on the three votes of consensus. -/
def Allowed₀ (log : Log) : Call → Prop
  | .vote i T j s g => Live log i ∧ T.Fits (S G) ∧ Holds log T j i ∧ ∀ k d, s = .attest k d → Rule G log T g s
  | c => Allowed G log c
def Sound₀ (L : Log) : Prop := ∀ c r early, (c, r) :: early <:+ L → Allowed₀ G early c
/-- A signature shown at time t that verifies under an honest key was asked of it before, unless the key had leaked. -/
def CleanAt (L t : Log) (k : KeyCall) : Prop := ∀ pk m sig, k = .shown pk m sig → G.verify pk m sig →
  ∀ i, (keys L)[i]? = some pk → ¬ Did t (.corrupt i) →
    (∃ T j s g, m = message (S G) T j s ∧ Did t (.vote i T j s g)) ∨ Did t (.other i m)

variable {G} {L s s' t : Log} {T : Term}

theorem cast_at (hS : Sound₀ G L) (hA : Apart G L) (ht : t <:+ L) (hT : InT G L T) {j : ℕ} {sub : Subject} {sig : Bytes}
    (hk : CleanAt G L t (.shown ((T.seats[j]?.map (·.key)).getD []) (message (S G) T j sub) sig))
    (hsig : Signs (S G) T j sub sig) {i : ℕ} (hi : Holds L T j i) (hni : ¬ Did t (.corrupt i)) :
    ∃ g, Did t (.vote i T j sub g) := by
  obtain ⟨m, hm, hv⟩ := hsig
  obtain ⟨m', hm', hkey⟩ := hi
  rw [hm] at hm'; cases hm'
  rcases hk m.key _ _ (by simp [hm]) hv i hkey hni with ⟨T', j', s', g, he, hd'⟩ | hd'
  · obtain ⟨r', t', hv'⟩ := did_iff.1 hd'
    obtain ⟨-, hT', ⟨m'', hm'', -⟩, -⟩ := hS _ _ _ (hv'.trans ht)
    obtain ⟨hdom, rfl, rfl⟩ := message_inj (S G) (Term.lt_of_get hT.1 hm) (Term.lt_of_get hT' hm'') he
    have hvL := (hv'.trans ht).subset List.mem_cons_self
    have := Term.eq_of_domain hA hT.1 hT' hT.2.1 hT.2.2
      (mem_hashed hvL (by simp [Call.inputs])) (mem_hashed hvL (by simp [Call.inputs])) hdom
    subst this
    exact ⟨g, hd'⟩
  · obtain ⟨r', t', hv'⟩ := did_iff.1 hd'
    exact absurd (message_shaped (S G) T j sub) (hS _ _ _ (hv'.trans ht)).2

/-- The members of a passing list: each of their honest keys that had not leaked cast the signed subject. -/
theorem cast_set (hS : Sound₀ G L) (hA : Apart G L) (hs : s <:+ L) (ht : t <:+ s) (hT : InT G L T) {sub : Subject}
    {cert : Cert} (hp : Passes (S G) T sub cert)
    (hk : ∀ x ∈ cert, CleanAt G L t (.shown ((T.seats[x.1]?.map (·.key)).getD []) (message (S G) T x.1 sub) x.2)) :
    ∃ A : Finset ℕ, A.card = cert.length ∧ (∀ j ∈ A, j < T.size) ∧
      ∀ j ∈ A, ∀ i, Holds L T j i → ¬ Did s (.corrupt i) → ∃ g, Did t (.vote i T j sub g) := by
  refine ⟨(cert.map Prod.fst).toFinset, ?_, ?_, ?_⟩
  · have hn : (cert.map Prod.fst).Nodup := (List.pairwise_map.2 hp.1).imp (fun h => ne_of_lt h)
    rw [List.toFinset_card_of_nodup hn, List.length_map]
  · intro j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    obtain ⟨m, hm, -⟩ := hp.2 x hx
    exact (List.getElem?_eq_some_iff.1 hm).1
  · intro j hj i hi hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact cast_at hS hA (ht.trans hs) hT (hk x hx) (hp.2 x hx) hi fun d => hn (d.mono ht)

theorem cleanAt_of_clean (hC : Clean G L) {c r} (hc : (c, r) :: t <:+ L) {k} (hk : k ∈ c.shows G) : CleanAt G L t k := by
  rintro pk m sig rfl hv i hi hn
  exact hC c r t hc pk m sig hk hv i hi hn

/-- Segments: in the state s of the run and the term T, from the header o to the finalized block x of the epoch e. -/
abbrev Segments := Log → Term → Header → ℕ → Header → Prop

variable (G L) (P : Segments) in
/-- The headers on the chain of a term: its turn, and each header on a segment that opens on a header of the chain. -/
inductive On (s : Log) (T : Term) : Header → Prop
  | root : On s T T.turn
  | step {o e x h} : On s T o → P s T o e x → TExt G L T o h → o ≠ h → TExt G L T h x → On s T h

variable (G L) in
structure Run (P : Segments) : Prop where
  len : 2 ≤ G.length
  sound : Sound₀ G L
  clean : Clean G L
  apart : Apart G L
  facts : ∀ {s T o e x}, P s T o e x → TExt G L T o x ∧ (o.height : ℕ) < x.height ∧ epochOf G.length x.height = e ∧
    epochOf G.length (o.height + 1) = e
  final : ∀ {s T o e x}, P s T o e x → ∃ p : Proposal, p.payload = (digest (S G) x).1 ∧ Carried L s T s (.finalize p)
  mono : ∀ {s s' T o e x}, s <:+ s' → P s T o e x → P s' T o e x
  cmp : ∀ {s T o o' e x x'}, s <:+ L → Few s T → InT G L T → P s T o e x → P s T o' e x' →
    TExt G L T x x' ∨ TExt G L T x' x
  path : ∀ {s t T p}, s <:+ L → Few s T → InT G L T → t <:+ s → (∀ y, Accepted t T y → On G L P s T y) →
    Carried L s T t (.finalize p) → ∃ o x, On G L P s T o ∧ P s T o p.epoch x ∧ p.payload = (digest (S G) x).1 ∧
      Hashed L x

variable {P : Segments}
theorem On.root_le {h : Header} (hh : On G L P s T h) : TExt G L T T.turn h := by
  induction hh with
  | root => exact .refl
  | step _ _ hoh _ _ ih => exact ih.trans hoh
theorem On.above {h : Header} (hh : On G L P s T h) : Above G L T.turn h := TExt.above hh.root_le
/-- The top of a segment has been hashed. -/
theorem Run.top_hashed (R : Run G L P) {o x : Header} {e : ℕ} (h : P s T o e x) : Hashed L x := by
  obtain ⟨a, b, -⟩ := R.facts h
  cases a with
  | refl => omega
  | tail _ l => exact l.2.2.2
/-- The parent of a header above the turn is on the chain. -/
theorem On.parent (hA : Apart G L) {x y : Header} (hx : On G L P s T x) (hne : x ≠ T.turn) (hy : Hashed L y)
    (hp : x.parent = digest (S G) y) : On G L P s T y := by
  cases hx with
  | root => exact absurd rfl hne
  | @step o e z _ ho hseg hox hne' hxz =>
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hox with e | ⟨w, how, hwx⟩
    · exact absurd e.symm hne'
    · have hwy : w = y := eq_of_digest hA hwx.2.2.1 hy (by rw [← hwx.1.1.2.1, hp])
      subst hwy
      by_cases hwo : o = w
      · subst hwo; exact ho
      · exact .step ho hseg how hwo (.head hwx hxz)

namespace Run
variable (R : Run G L P)
include R

theorem on_mono (hss : s <:+ s') {h : Header} (hh : On G L P s T h) : On G L P s' T h := by
  induction hh with
  | root => exact .root
  | step _ a b c d ih => exact .step ih (R.mono hss a) b c d

/-- An attestation that was cast on a header of the term's domain is on a header that was accepted before. -/
theorem attested (ht : t <:+ L) {i j : ℕ} {h : Header} {g : Grounds} (hh : Hashed L h)
    (hdom : h.domain = T.domain (S G)) (hv : Did t (.vote i T j (.attest h.height (digest (S G) h).1) g)) : Accepted t T h := by
  obtain ⟨r, t', hv'⟩ := did_iff.1 hv
  obtain ⟨-, -, -, hr⟩ := R.sound _ _ _ (hv'.trans ht)
  obtain ⟨hacc, -, hd'⟩ := hr _ _ rfl
  have hb : Hashed L g.block := mem_hashed ((hv'.trans ht).subset List.mem_cons_self) (by simp [Call.inputs])
  obtain rfl := eq_of_digest R.apart hb hh hd'.symm
  obtain ⟨w, d⟩ := hacc.resolve_right (not_not.2 hdom)
  exact ⟨w, d.mono (suffix_of_cons hv')⟩

theorem accept_facts {h : Header} {why : Reason} (hd' : Did L (.accept T h why)) : InT G L T ∧ Hashed L h := by
  obtain ⟨r, t, ht⟩ := did_iff.1 hd'
  have hm : (Call.accept T h why, r) ∈ L := ht.subset (by simp)
  exact ⟨⟨(R.sound _ _ _ ht).1, mem_hashed hm (by simp [Call.inputs]), mem_hashed hm (by simp [Call.inputs])⟩,
    mem_hashed hm (by simp [Call.inputs])⟩

/-- Every header accepted in the term by the state s lies on the term's chain, above its turn. -/
theorem accepted_on (hs : s <:+ L) (hF : Few s T) (hT : InT G L T) :
    ∀ t, t <:+ s → ∀ h, Accepted t T h → On G L P s T h ∧ h ≠ T.turn := by
  intro t
  induction t with
  | nil => intro _ h ⟨w, r, hr⟩; simp at hr
  | cons a t ih =>
  intro hts h hacc
  have hts' : t <:+ s := (List.suffix_cons _ _).trans hts
  have ih' := ih hts'
  obtain ⟨why, r, hr⟩ := hacc
  rcases List.mem_cons.1 hr with he | hr
  swap
  · exact ih' h ⟨why, r, hr⟩
  subst he
  have hc := hts.trans hs
  have hh : Hashed L h := (R.accept_facts ⟨r, hc.subset List.mem_cons_self⟩).2
  obtain ⟨-, -, hpass, hen⟩ := R.sound _ _ _ hc
  have set := fun l (hl : l ∈ why.lists G h) => cast_set R.sound R.apart hs hts' hT (hpass l hl)
    fun x hx => cleanAt_of_clean R.clean hc (shows_accept hl hx)
  cases why with
  | finalized k v u cert =>
    obtain ⟨A, hAc, hA1, hA2⟩ := set _ List.mem_cons_self
    obtain ⟨o, x, ho, hseg, hpay, hx⟩ := R.path hs hF hT hts' (fun y hy => (ih' y hy).1) ⟨A, hAc ▸ hen, hA1, hA2⟩
    obtain rfl : x = h := eq_of_digest R.apart hx hh hpay.symm
    obtain ⟨f1, f2, -⟩ := R.facts hseg
    have := TExt.height_le ho.root_le
    exact ⟨.step ho hseg f1 (by rintro rfl; omega) .refl, by rintro rfl; omega⟩
  | attested cert =>
    obtain ⟨A, hAc, hA1, hA2⟩ := set _ List.mem_cons_self
    obtain ⟨j, hj, i, hg⟩ := exists_good hF 0 A hA1 (by rw [hAc]; exact hen.1)
    obtain ⟨g, hv⟩ := hA2 j hj i (hg.1.mono hs) hg.2.1
    exact ih' _ (R.attested (hts'.trans hs) hh hen.2 hv)
  | below x =>
    obtain ⟨hx, hxp, hnt⟩ := hen
    exact ⟨(ih' x hx).1.parent R.apart (ih' x hx).2 hh hxp, fun e => hnt (e ▸ hT.1.1)⟩

theorem step_facts {o x h : Header} {e : ℕ} (hp : P s T o e x) (hoh : TExt G L T o h) (hne : o ≠ h)
    (hhx : TExt G L T h x) : epochOf G.length h.height = e ∧ (o.height : ℕ) < h.height ∧
      epochOf G.length (o.height + 1) = e := by
  obtain ⟨-, -, f3, f4⟩ := R.facts hp
  have h1 := TExt.height_lt hoh hne
  have e1 := epoch_mono (G := G) (show (o.height : ℕ) + 1 ≤ h.height by omega)
  have e2 := epoch_mono (G := G) (TExt.height_le hhx)
  exact ⟨by omega, h1, f4⟩

/-- Any two headers on the term's chain lie one under the other. -/
theorem on_cmp (hs : s <:+ L) (hF : Few s T) (hT : InT G L T) {h h' : Header} (hh : On G L P s T h)
    (hh' : On G L P s T h') : TExt G L T h h' ∨ TExt G L T h' h := by
  suffices ∀ n, ∀ h h', (h.height : ℕ) + h'.height = n → On G L P s T h → On G L P s T h' →
      TExt G L T h h' ∨ TExt G L T h' h from this _ h h' rfl hh hh'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h h' hn hh hh'
  cases hh with
  | root => exact Or.inl hh'.root_le
  | @step o e x _ ho hseg hoh hne hhx =>
  cases hh' with
  | root => exact Or.inr (On.step ho hseg hoh hne hhx).root_le
  | @step o' e' x' _ ho' hseg' hoh' hne' hhx' =>
  obtain ⟨e1, l1, o1⟩ := R.step_facts hseg hoh hne hhx
  obtain ⟨e2, l2, o2⟩ := R.step_facts hseg' hoh' hne' hhx'
  rcases lt_trichotomy e e' with he | rfl | he
  · have hle : (h.height : ℕ) ≤ o'.height := by
      by_contra hc; push Not at hc
      have := epoch_mono (G := G) (show (o'.height : ℕ) + 1 ≤ h.height by omega); omega
    rcases ih (h.height + o'.height) (by omega) h o' rfl (.step ho hseg hoh hne hhx) ho' with c | c
    · exact Or.inl (c.trans hoh')
    · rw [TExt.eq_of_height c hle] at hoh'; exact Or.inl hoh'
  · rcases R.cmp hs hF hT hseg hseg' with hxx | hxx
    · exact TExt.cmp_below R.apart (hhx.trans hxx) hhx'
    · exact TExt.cmp_below R.apart hhx (hhx'.trans hxx)
  · have hle : (h'.height : ℕ) ≤ o.height := by
      by_contra hc; push Not at hc
      have := epoch_mono (G := G) (show (o.height : ℕ) + 1 ≤ h'.height by omega); omega
    rcases ih (o.height + h'.height) (by omega) o h' rfl ho (.step ho' hseg' hoh' hne' hhx') with c | c
    · rw [TExt.eq_of_height c hle] at hoh; exact Or.inr hoh
    · exact Or.inr (c.trans hoh)

/-- The same for headers taken at two states of the run. -/
theorem on_cmp₂ (hs : s <:+ L) (hF : Few s T) (hs' : s' <:+ L) (hF' : Few s' T) (hT : InT G L T) {h h' : Header}
    (hh : On G L P s T h) (hh' : On G L P s' T h') : TExt G L T h h' ∨ TExt G L T h' h := by
  rcases List.suffix_or_suffix_of_suffix hs hs' with e | e
  · exact R.on_cmp hs' hF' hT (R.on_mono e hh) hh'
  · exact R.on_cmp hs hF hT hh (R.on_mono e hh')

/-- A turn on the term's chain, other than the term's own, is its top. -/
theorem on_top (hs : s <:+ L) (hF : Few s T) (hs' : s' <:+ L) (hF' : Few s' T) (hT : InT G L T) {z h : Header}
    (hz : On G L P s T z) (hzt : z ≠ T.turn) (hturn : z.IsTurn) (hh : On G L P s' T h) : TExt G L T h z := by
  rcases R.on_cmp₂ hs hF hs' hF' hT hz hh with c | c
  · rcases Relation.ReflTransGen.cases_head_iff.1 c with e | ⟨w, hzw, -⟩
    · rw [e]
    · rcases hzw.2.1 with e | e
      · exact absurd e hzt
      · exact absurd hturn e
  · exact c

end Run
end Consensus.Frame
