import Consensus.Proof.Path
/-! The chain of one term: every header accepted in a term with few faulty members lies on it. -/
namespace Consensus
open Common Finset Classical

variable (G : Setting) (L s : Log) (T : Term)

/-- The headers on the chain of the term: its turn, and each header on the path of a finalized proposal that opens on a
header of the chain. -/
inductive OnT : Header → Prop
  | root : OnT T.turn
  | step {o p x h} : OnT o → Carried L s T s (.finalize p) → Path G L s T o p x → TExt G L T o h → o ≠ h →
      TExt G L T h x → OnT h

variable {G L s T}

theorem TLink.height {y x : Header} (h : TLink G L T y x) : (x.height : ℕ) = y.height + 1 := h.1.1.1

theorem TExt.height_le {a b : Header} (h : TExt G L T a b) : (a.height : ℕ) ≤ b.height := by
  induction h with
  | refl => exact le_rfl
  | tail _ hl ih => have := hl.height; omega

theorem TExt.height_lt {a b : Header} (h : TExt G L T a b) (hne : a ≠ b) : (a.height : ℕ) < b.height := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with rfl | ⟨w, hw, hl⟩
  · exact absurd rfl hne
  · have := TExt.height_le hw; have := hl.height; omega

theorem TExt.eq_of_height {a b : Header} (h : TExt G L T a b) (he : (b.height : ℕ) ≤ a.height) : a = b := by
  by_contra hne; have := TExt.height_lt h hne; omega

section
variable (hA : Apart G L)
include hA

theorem TLink.parent_unique {w w' x : Header} (h : TLink G L T w x) (h' : TLink G L T w' x) : w = w' :=
  eq_of_digest hA h.2.2.1 h'.2.2.1 (by rw [← h.1.1.2.1, ← h'.1.1.2.1])

/-- Two headers under one header are one under the other. -/
theorem TExt.cmp_below {a b c : Header} (ha : TExt G L T a c) (hb : TExt G L T b c) :
    TExt G L T a b ∨ TExt G L T b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | @tail w c hw hl ih =>
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hb with rfl | ⟨w', hw', hl'⟩
    · exact Or.inl (hw.tail hl)
    · rw [TLink.parent_unique hA hl' hl] at hw'
      exact ih hw'
end

theorem OnT.root_le {h : Header} (hh : OnT G L s T h) : TExt G L T T.turn h := by
  induction hh with
  | root => exact .refl
  | step _ _ _ hoh _ _ ih => exact ih.trans hoh

theorem OnT.height_ge {h : Header} (hh : OnT G L s T h) : (T.turn.height : ℕ) ≤ h.height := TExt.height_le hh.root_le


section accept
variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hs : s <:+ L) (hF : Few s T) (hT : T.Fits (S G))
  (hL : 2 ≤ G.length)
include hS hC hA hs hF hT hL

omit hF hL in
/-- The members of a passing list, each of whose honest keys that had not leaked cast the signed subject. -/
theorem cast_set {c : Call} {r : Option Bytes} {t : Log} (hc : (c, r) :: t <:+ s) (h1 : hd T.turn ∈ c.inputs)
    (h2 : cd T.seats ∈ c.inputs) {sub : Subject} {cert : Cert} (hp : Passes (S G) T sub cert)
    (hsh : ∀ x ∈ cert, KeyCall.shown ((T.seats[x.1]?.map (·.key)).getD []) (message (S G) T x.1 sub) x.2 ∈ c.shows G) :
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
    exact cast_of_shown hS hC hA (hc.trans hs) hT h1 h2 (hsh x hx) (hp.2 x hx) hi
      (fun d => hn (d.mono (suffix_of_cons hc)))

/-- A notarized proposal has a path down to a header of the term's chain, as long as the headers accepted by then lie
on it. -/
theorem exists_path {t : Log} (ht : t <:+ s) (hacc : ∀ y, Accepted t T y → OnT G L s T y) :
    ∀ (v : ℕ) (p : Proposal), (p.view : ℕ) = v → Carried L s T t (.notarize p) →
      ∃ o x, Path G L s T o p x ∧ OnT G L s T o := by
  intro v
  induction v using Nat.strong_induction_on generalizing t with
  | _ v ih =>
  intro p hpv hc
  obtain ⟨j, i, g, hg, hv⟩ := one_good hF hT.2.2.1 p.epoch hc hs
  obtain ⟨r, t', hv', -, hl, hrule, hblk, hpar, -⟩ := vote_rule hS hC hA hs ht hv
  have ht' : t' <:+ t := (List.suffix_cons _ _).trans hv'
  have hcs : Carried L s T s (.notarize p) := hc.mono ht
  obtain ⟨hpay, hep, hlt, hnul, horig, hch⟩ := hrule
  have hN : Nulls L s T p := fun w h1 h2 => by
    have hm := hnul w h1 h2
    obtain ⟨l, hl', he⟩ := List.mem_map.1 hm
    exact (he ▸ hl l hl').mono (ht'.trans ht)
  have hlt' : (p.parent : ℕ) < p.view := hlt
  split_ifs at horig with h0
  · obtain ⟨hy, hop1, hop2⟩ := horig
    have hoy : OnT G L s T g.parent := by
      rcases hy with hy | ⟨hy, -⟩
      · rw [hy]; exact .root
      · exact hacc _ (let ⟨w, d⟩ := hy; ⟨w, d.mono ht'⟩)
    have hot : g.parent = T.turn ∨ ¬ g.parent.IsTurn := by
      rcases hy with hy | ⟨-, hy⟩
      · exact Or.inl hy
      · exact Or.inr hy
    rcases hch with hch | ⟨he, hlast⟩
    · exact ⟨g.parent, g.block, .first0 hcs (by simp [h0]) (by omega) hN ⟨hop1, hop2⟩ hot hch hpay hep hpar hblk, hoy⟩
    · exfalso
      rw [he] at hep hlast
      have := epoch_succ hL hlast
      omega
  · obtain ⟨u, hr⟩ := horig
    have h0' : 0 < (p.parent : ℕ) := by
      rcases Nat.eq_zero_or_pos p.parent with h | h
      · exact absurd (Fin.ext h) h0
      · exact h
    set q : Proposal := ⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩ with hq
    -- the parent is notarized at a time no later than t'
    have hnot : ∃ t'', t'' <:+ t' ∧ Carried L s T t'' (.notarize q) := by
      rcases hr with hr | hr
      · obtain ⟨l, hl', he⟩ := List.mem_map.1 hr
        exact ⟨t', List.suffix_refl _, he ▸ hl l hl'⟩
      · obtain ⟨l, hl', he⟩ := List.mem_map.1 hr
        have hf : Carried L s T t' (.finalize q) := he ▸ hl l hl'
        obtain ⟨j', i', g', hg', hv2⟩ := one_good hF hT.2.2.1 q.epoch hf hs
        obtain ⟨r', t'', hv2', -, hl2, hrule2, -⟩ := vote_rule hS hC hA hs (ht'.trans ht) hv2
        obtain ⟨l2, hl2', he2⟩ := List.mem_map.1 hrule2
        exact ⟨t'', (List.suffix_cons _ _).trans hv2', he2 ▸ hl2 l2 hl2'⟩
    obtain ⟨t'', ht'', hcq⟩ := hnot
    have htt : t'' <:+ t := ht''.trans ht'
    obtain ⟨o, y, hpy, hoy⟩ := ih q.view (by rw [← hpv, hq]; exact hlt') (htt.trans ht)
      (fun y hy => hacc y (let ⟨w, d⟩ := hy; ⟨w, d.mono htt⟩)) q rfl hcq
    have fy := hpy.facts hL
    have hye : y = g.parent := eq_of_digest hA fy.hx hpar fy.payload.symm
    subst hye
    rcases hch with hch | ⟨he, hlast⟩
    · exact ⟨o, g.block, .first (r := q) (y := g.parent) hcs h0' hlt' hN rfl rfl hpy hch hpay hep hblk, hoy⟩
    · rw [he] at hpay hep hlast
      exact ⟨o, g.parent, .again (r := q) hcs h0' hlt' hN rfl rfl hpy hlast hpay hep, hoy⟩

end accept

section accept2
variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hs : s <:+ L) (hF : Few s T) (hT : T.Fits (S G))
  (hL : 2 ≤ G.length)
include hS hC hA hs hF hT hL

/-- Every header accepted in the term by the state s lies on the term's chain, above its turn. -/
theorem accepted_on : ∀ t, t <:+ s → ∀ h, Accepted t T h → OnT G L s T h ∧ h ≠ T.turn := by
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
  have hc : (Call.accept T h why, r) :: t <:+ s := hts
  have hcL : (Call.accept T h why, r) ∈ L := (hc.trans hs).subset (by simp)
  have hh : Hashed L h := mem_hashed hcL (by simp [Call.inputs])
  obtain ⟨-, -, hpass, hen⟩ := hS _ _ _ (hc.trans hs)
  have hacc' : ∀ y, Accepted t T y → OnT G L s T y := fun y hy => (ih' y hy).1
  have above : ∀ {o p x}, OnT G L s T o → Path G L s T o p x → x ≠ T.turn := by
    intro o p x ho hp he
    have := (hp.facts hL).lt; have := ho.height_ge; rw [he] at *; omega
  cases why with
  | finalized e v u cert =>
    set p : Proposal := ⟨e, v, u, (digest (S G) h).1⟩ with hp
    have hl : (Subject.finalize p, cert) ∈ Reason.lists G h (.finalized e v u cert) := by simp [Reason.lists, hp]
    obtain ⟨A, hAc, hA1, hA2⟩ := cast_set hS hC hA hs hT hc (by simp [Call.inputs]) (by simp [Call.inputs])
      (hpass _ hl) (fun x hx => shows_accept hl hx)
    have hfin : Carried L s T t (.finalize p) := ⟨A, hAc ▸ hen, hA1, hA2⟩
    obtain ⟨j, i, g, hg, hv⟩ := one_good hF hT.2.2.1 p.epoch hfin hs
    obtain ⟨r', t', hv', -, hl2, hrule2, -⟩ := vote_rule hS hC hA hs hts' hv
    obtain ⟨l2, hl2', he2⟩ := List.mem_map.1 hrule2
    have ht'' : t' <:+ t := (List.suffix_cons _ _).trans hv'
    obtain ⟨o, x, hpx, ho⟩ := exists_path hS hC hA hs hF hT hL (ht''.trans hts')
      (fun y hy => hacc' y (let ⟨w, d⟩ := hy; ⟨w, d.mono ht''⟩)) _ p rfl (he2 ▸ hl2 l2 hl2')
    have fx := hpx.facts hL
    have hxh : x = h := eq_of_digest hA fx.hx hh (fx.payload.symm.trans (by simp [hp]))
    subst hxh
    exact ⟨.step ho (hfin.mono hts') hpx fx.ext (by intro e; have := fx.lt; rw [e] at this; omega) .refl, above ho hpx⟩
  | attested cert =>
    have hl : (Subject.attest h.height (digest (S G) h).1, cert) ∈ Reason.lists G h (.attested cert) := by
      simp [Reason.lists]
    obtain ⟨A, hAc, hA1, hA2⟩ := cast_set hS hC hA hs hT hc (by simp [Call.inputs]) (by simp [Call.inputs])
      (hpass _ hl) (fun x hx => shows_accept hl hx)
    obtain ⟨j, hj, i, hg⟩ := exists_good hF 0 A hA1 (by rw [hAc]; exact hen.1)
    obtain ⟨g, hv⟩ := hA2 j hj i (hg.1.mono hs) hg.2.1
    obtain ⟨r', t', hv', -, -, hrule2, hblk, -⟩ := vote_rule hS hC hA hs hts' hv
    obtain ⟨hacc2, -, hd⟩ := hrule2
    have hbh : g.block = h := eq_of_digest hA hblk hh (by rw [hd])
    subst hbh
    rcases hacc2 with hacc2 | hdom
    · exact ih' _ (let ⟨w, d⟩ := hacc2; ⟨w, d.mono ((List.suffix_cons _ _).trans hv')⟩)
    · exact absurd hen.2 hdom
  | below x =>
    obtain ⟨hx, hxp, hnt⟩ := hen
    obtain ⟨hox, hxt⟩ := ih' x hx
    have hturn : h ≠ T.turn := fun e => hnt (e ▸ hT.1)
    cases hox with
    | root => exact absurd rfl hxt
    | @step o p y _ ho hfin hpy hoh hne hhy =>
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hoh with e | ⟨w, how, hwx⟩
      · exact absurd e.symm hne
      · have hwh : w = h := eq_of_digest hA hwx.2.2.1 hh (by rw [← hwx.1.1.2.1, hxp])
        subst hwh
        refine ⟨?_, hturn⟩
        by_cases hwo : o = w
        · subst hwo; exact ho
        · exact .step ho hfin hpy how hwo (Relation.ReflTransGen.head hwx hhy)

omit hS hC hA hs hF hL in
/-- Along links inside the term, from the turn or a header of the term's domain, every header is the turn or has the
term's domain. -/
theorem TExt.domain {x y : Header} (hxy : TExt G L T x y) (hx : x = T.turn ∨ x.domain = T.domain (S G)) :
    y = T.turn ∨ y.domain = T.domain (S G) := by
  induction hxy with
  | refl => exact hx
  | @tail w z _ hl ih =>
    right
    have hd := hl.1.2.2
    rcases hl.2.1 with e | e
    · rw [hd, if_pos (e ▸ hT.1), e]; rfl
    · rw [hd, if_neg e]
      rcases ih with e' | e'
      · exact absurd (e' ▸ hT.1) e
      · exact e'

omit hS hC hA hs hF hL in
/-- Each header on the term's chain other than its turn has the term's domain. -/
theorem OnT.domain {h : Header} (hh : OnT G L s T h) : h = T.turn ∨ h.domain = T.domain (S G) := by
  induction hh with
  | root => exact Or.inl rfl
  | step _ _ _ hoh _ _ ih => exact TExt.domain hT hoh ih

/-- A header accepted in a term with few faulty members has the term's domain, though the game does not test it. -/
theorem accepted_domain {t : Log} (ht : t <:+ s) {h : Header} (hacc : Accepted t T h) : h.domain = T.domain (S G) := by
  obtain ⟨hon, hne⟩ := accepted_on hS hC hA hs hF hT hL t ht h hacc
  exact (OnT.domain hT hon).resolve_left hne

omit hL in
/-- A header accepted on a finalization in a term with few faulty members lies in the epoch that the finalization
names, though the game does not test it. -/
theorem finalized_epoch {t : Log} (ht : t <:+ s) {h : Header} {e v u : U64} {c : Cert}
    (hd : Did t (.accept T h (.finalized e v u c))) : epochOf G.length h.height = e := by
  obtain ⟨r, t0, h0⟩ := did_iff.1 hd
  have hc : (Call.accept T h (.finalized e v u c), r) :: t0 <:+ s := h0.trans ht
  have hcL : (Call.accept T h (.finalized e v u c), r) ∈ L := (hc.trans hs).subset (by simp)
  have hh : Hashed L h := mem_hashed hcL (by simp [Call.inputs])
  obtain ⟨-, -, hpass, hen⟩ := hS _ _ _ (hc.trans hs)
  have hl : (Subject.finalize ⟨e, v, u, (digest (S G) h).1⟩, c) ∈ Reason.lists G h (.finalized e v u c) := by
    simp [Reason.lists]
  obtain ⟨A, hAc, hA1, hA2⟩ := cast_set hS hC hA hs hT hc (by simp [Call.inputs]) (by simp [Call.inputs])
    (hpass _ hl) (fun x hx => shows_accept hl hx)
  obtain ⟨j, i, g, hg, hv⟩ := one_good hF hT.2.2.1 e ⟨A, hAc ▸ hen, hA1, hA2⟩ hs
  have ht0 : t0 <:+ s := (List.suffix_cons _ _).trans hc
  obtain ⟨r', t', hv', -, hl2, hrule2, -⟩ := vote_rule hS hC hA hs ht0 hv
  obtain ⟨l2, hl2', he2⟩ := List.mem_map.1 hrule2
  have hn : Carried L s T t' (.notarize ⟨e, v, u, (digest (S G) h).1⟩) := he2 ▸ hl2 l2 hl2'
  obtain ⟨j', i', g', hg', hv2⟩ := one_good hF hT.2.2.1 e hn hs
  have ht' : t' <:+ s := ((List.suffix_cons _ _).trans hv').trans ht0
  obtain ⟨r2, t2, hv3, -, -, hrule, hblk, -⟩ := vote_rule hS hC hA hs ht' hv2
  obtain ⟨hpay, hep, -⟩ := hrule
  have := eq_of_digest hA hblk hh hpay.symm
  rw [← this]
  exact hep

end accept2

section cmp
variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hs : s <:+ L) (hF : Few s T) (hT : T.Fits (S G))
  (hL : 2 ≤ G.length)
include hS hC hA hs hF hT hL

omit hS hC hA hs hF hT hL in
theorem epoch_mono {a b : ℕ} (h : a ≤ b) : epochOf G.length a ≤ epochOf G.length b := Nat.div_le_div_right h

omit hS hC hA hs hF hT in
theorem step_facts {o x h : Header} {q : Proposal} (hp : Path G L s T o q x) (hoh : TExt G L T o h) (hne : o ≠ h)
    (hhx : TExt G L T h x) : epochOf G.length h.height = q.epoch ∧ (o.height : ℕ) < h.height ∧
      epochOf G.length (o.height + 1) = q.epoch := by
  have fx := hp.facts hL
  have h1 := TExt.height_lt hoh hne
  have h2 := TExt.height_le hhx
  have e1 := epoch_mono (G := G) (show (o.height : ℕ) + 1 ≤ h.height by omega)
  have e2 := epoch_mono (G := G) h2
  have := fx.opens.1; have := fx.epoch
  exact ⟨by omega, h1, fx.opens.1⟩

/-- Any two headers on the term's chain lie one under the other. -/
theorem OnT.cmp {h h' : Header} (hh : OnT G L s T h) (hh' : OnT G L s T h') :
    TExt G L T h h' ∨ TExt G L T h' h := by
  suffices ∀ n, ∀ h h', (h.height : ℕ) + h'.height = n → OnT G L s T h → OnT G L s T h' →
      TExt G L T h h' ∨ TExt G L T h' h from this _ h h' rfl hh hh'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h h' hn hh hh'
  cases hh with
  | root => exact Or.inl hh'.root_le
  | @step o p x _ ho hfin hpx hoh hne hhx =>
  cases hh' with
  | root => exact Or.inr (OnT.step ho hfin hpx hoh hne hhx).root_le
  | @step o' p' x' _ ho' hfin' hpx' hoh' hne' hhx' =>
  obtain ⟨e1, l1, o1⟩ := step_facts hL hpx hoh hne hhx
  obtain ⟨e2, l2, o2⟩ := step_facts hL hpx' hoh' hne' hhx'
  rcases lt_trichotomy (p.epoch : ℕ) p'.epoch with he | he | he
  · have hle : (h.height : ℕ) ≤ o'.height := by
      by_contra hc; push Not at hc
      have := epoch_mono (G := G) (show (o'.height : ℕ) + 1 ≤ h.height by omega); omega
    rcases ih (h.height + o'.height) (by omega) h o' rfl (.step ho hfin hpx hoh hne hhx) ho' with c | c
    · exact Or.inl (c.trans hoh')
    · rw [TExt.eq_of_height c hle] at hoh'; exact Or.inl hoh'
  · have hpe : p.epoch = p'.epoch := Fin.ext he
    rcases le_total (p.view : ℕ) p'.view with hv | hv
    · have hxx := epoch_safe hS hC hA hs hF hT hL hfin hpx hpx' hpe.symm hv
      exact TExt.cmp_below hA (hhx.trans hxx) hhx'
    · have hxx := epoch_safe hS hC hA hs hF hT hL hfin' hpx' hpx hpe hv
      exact TExt.cmp_below hA hhx (hhx'.trans hxx)
  · have hle : (h'.height : ℕ) ≤ o.height := by
      by_contra hc; push Not at hc
      have := epoch_mono (G := G) (show (o.height : ℕ) + 1 ≤ h'.height by omega); omega
    rcases ih (o.height + h'.height) (by omega) o h' rfl ho (.step ho' hfin' hpx' hoh' hne' hhx') with c | c
    · rw [TExt.eq_of_height c hle] at hoh; exact Or.inr hoh
    · exact Or.inr (c.trans hoh)

/-- A turn on the term's chain, other than the term's own, is its top. -/
theorem OnT.top {z h : Header} (hz : OnT G L s T z) (hzt : z ≠ T.turn) (hturn : z.IsTurn) (hh : OnT G L s T h) :
    TExt G L T h z := by
  rcases hz.cmp hS hC hA hs hF hT hL hh with c | c
  · rcases Relation.ReflTransGen.cases_head_iff.1 c with e | ⟨w, hzw, -⟩
    · rw [e]
    · rcases hzw.2.1 with e | e
      · exact absurd e hzt
      · exact absurd hturn e
  · exact c

end cmp
end Consensus
