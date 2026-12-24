import Consensus.Proof.Safety
import Consensus.Forensic.Proof.Path
/-! The chain of a term that stands and shows no two lists on conflicting votes, after `Consensus.Proof.Accept`. -/
namespace Consensus.Forensic
open Common Finset Classical

/-- The turn of the term, and each header on the path of a finalized proposal that opens on a header of the chain. -/
inductive On (G : Setting) (L : Log) (T : Term) : Header → Prop
  | root : On G L T T.turn
  | step {o p x h} : On G L T o → Shown G L T L (.finalize p) → Path G L T o p x → TExt G L T o h → o ≠ h →
      TExt G L T h x → On G L T h

variable {G : Setting} {L : Log} {T : Term}

theorem On.root_le {h : Header} (hh : On G L T h) : TExt G L T T.turn h := by
  induction hh with
  | root => exact .refl
  | step _ _ _ hoh _ _ ih => exact ih.trans hoh

variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hF : Calm G L T) (hL : 2 ≤ G.length)
include hS hC hA hF hL

theorem exists_path {t : Log} (ht : t <:+ L) (hacc : ∀ y, Accepted t T y → On G L T y) :
    ∀ (v : ℕ) (p : Proposal), (p.view : ℕ) = v → Shown G L T t (.notarize p) → ∃ o x, Path G L T o p x ∧ On G L T o := by
  intro v
  induction v using Nat.strong_induction_on generalizing t with
  | _ v ih =>
  intro p hpv hc
  obtain ⟨j, i, g, hv, hi⟩ := one_honest hF hc
  obtain ⟨t', ht', hl, hrule, hblk, hpar⟩ := vote_shows hS hC hA ht hv hi
  have hcs : Shown G L T L (.notarize p) := hc.mono ht
  obtain ⟨hpay, hep, hlt, hnul, horig, hch⟩ := hrule
  have hN : Nulls G L T p := fun w h1 h2 => (hl _ (hnul w h1 h2)).mono (ht'.trans ht)
  have hlt' : (p.parent : ℕ) < p.view := hlt
  split_ifs at horig with h0
  · obtain ⟨hy, hop1, hop2⟩ := horig
    have hoy : On G L T g.parent := by
      rcases hy with hy | ⟨hy, -⟩
      · rw [hy]; exact .root
      · exact hacc _ (let ⟨w, d⟩ := hy; ⟨w, d.mono ht'⟩)
    rcases hch with hch | ⟨he, hlast⟩
    · exact ⟨g.parent, g.block, .first0 hcs (by simp [h0]) (by omega) hN ⟨hop1, hop2⟩ (hy.imp_right (·.2)) hch hpay hep
        hpar hblk, hoy⟩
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
    have hnot : ∃ t'', t'' <:+ t' ∧ Shown G L T t'' (.notarize q) := by
      rcases hr with hr | hr
      · exact ⟨t', List.suffix_rfl, hl _ hr⟩
      · obtain ⟨j', i', g', hv2, hi2⟩ := one_honest hF (hl _ hr)
        obtain ⟨t'', ht'', hl2, hrule2, -⟩ := vote_shows hS hC hA (ht'.trans ht) hv2 hi2
        exact ⟨t'', ht'', hl2 _ hrule2⟩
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

/-- Every header accepted in the term lies on the term's chain, above its turn. -/
theorem accepted_on : ∀ t, t <:+ L → ∀ h, Accepted t T h → On G L T h ∧ h ≠ T.turn := by
  intro t
  induction t with
  | nil => intro _ h ⟨w, r, hr⟩; simp at hr
  | cons a t ih =>
  intro hts h hacc
  have hts' : t <:+ L := (List.suffix_cons _ _).trans hts
  have ih' := ih hts'
  obtain ⟨why, r, hr⟩ := hacc
  rcases List.mem_cons.1 hr with he | hr
  swap
  · exact ih' h ⟨why, r, hr⟩
  subst he
  have hc : (Call.accept T h why, r) :: t <:+ L := hts
  have hcL : (Call.accept T h why, r) ∈ L := hc.subset (by simp)
  have hh : Hashed L h := mem_hashed hcL (by simp [Call.inputs])
  obtain ⟨hT, -, hpass, hen⟩ := hS _ _ _ hc
  have list : ∀ l ∈ why.lists G h, quorum T.size ≤ l.2.length → Shown G L T t l.1 := fun l hl hq =>
    ⟨carried_of_passes hS hC hA List.suffix_rfl hc hT (by simp [Call.inputs]) (by simp [Call.inputs]) (hpass l hl) hq
      (fun x hx => shows_accept hl hx), l.2, hpass l hl, hq, .inr ⟨h, why, ⟨r, hcL⟩, hl⟩⟩
  cases why with
  | finalized e v u cert =>
    set p : Proposal := ⟨e, v, u, (digest (S G) h).1⟩ with hp
    have hfin : Shown G L T t (.finalize p) := list (.finalize p, cert) (by simp [Reason.lists, hp]) hen
    obtain ⟨j, i, g, hv, hi⟩ := one_honest hF hfin
    obtain ⟨t', ht'', hl2, hrule2, -⟩ := vote_shows hS hC hA hts' hv hi
    obtain ⟨o, x, hpx, ho⟩ := exists_path hS hC hA hF hL (ht''.trans hts')
      (fun y hy => (ih' y (let ⟨w, d⟩ := hy; ⟨w, d.mono ht''⟩)).1) _ p rfl (hl2 _ hrule2)
    have fx := hpx.facts hL
    have hxh : x = h := eq_of_digest hA fx.hx hh (fx.payload.symm.trans (by simp [hp]))
    subst hxh
    refine ⟨.step ho (hfin.mono hts') hpx fx.ext (by intro e; have := fx.lt; rw [e] at this; omega) .refl, fun he => ?_⟩
    have := fx.lt; have := TExt.height_le ho.root_le; rw [he] at *; omega
  | attested cert =>
    have hat := list (.attest h.height (digest (S G) h).1, cert) (by simp [Reason.lists]) (hF.full h cert ⟨r, hcL⟩)
    obtain ⟨j, i, g, hv, hi⟩ := one_honest hF hat
    obtain ⟨t', ht'', -, ⟨hacc2, -, hd⟩, hblk, -⟩ := vote_shows hS hC hA hts' hv hi
    have hbh : g.block = h := eq_of_digest hA hblk hh (by rw [hd])
    subst hbh
    rcases hacc2 with hacc2 | hdom
    · exact ih' _ (let ⟨w, d⟩ := hacc2; ⟨w, d.mono ht''⟩)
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

omit hS hC hA hF in
theorem step_facts {o x h : Header} {q : Proposal} (hp : Path G L T o q x) (hoh : TExt G L T o h) (hne : o ≠ h)
    (hhx : TExt G L T h x) : epochOf G.length h.height = q.epoch ∧ (o.height : ℕ) < h.height ∧
      epochOf G.length (o.height + 1) = q.epoch := by
  have fx := hp.facts hL
  have h1 := TExt.height_lt hoh hne
  have h2 := TExt.height_le hhx
  have e1 := epoch_mono (G := G) (show (o.height : ℕ) + 1 ≤ h.height by omega)
  have e2 := epoch_mono (G := G) h2
  have := fx.opens.1; have := fx.epoch
  exact ⟨by omega, h1, fx.opens.1⟩

omit hS hC in
/-- Any two headers on the term's chain lie one under the other. -/
theorem On.cmp {h h' : Header} (hh : On G L T h) (hh' : On G L T h') : TExt G L T h h' ∨ TExt G L T h' h := by
  suffices ∀ n, ∀ h h', (h.height : ℕ) + h'.height = n → On G L T h → On G L T h' →
      TExt G L T h h' ∨ TExt G L T h' h from this _ h h' rfl hh hh'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h h' hn hh hh'
  cases hh with
  | root => exact Or.inl hh'.root_le
  | @step o p x _ ho hfin hpx hoh hne hhx =>
  cases hh' with
  | root => exact Or.inr (On.step ho hfin hpx hoh hne hhx).root_le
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
    · exact TExt.cmp_below hA (hhx.trans (epoch_safe hA hF hL hfin hpx hpx' hpe.symm hv)) hhx'
    · exact TExt.cmp_below hA hhx (hhx'.trans (epoch_safe hA hF hL hfin' hpx' hpx hpe hv))
  · have hle : (h'.height : ℕ) ≤ o.height := by
      by_contra hc; push Not at hc
      have := epoch_mono (G := G) (show (o.height : ℕ) + 1 ≤ h'.height by omega); omega
    rcases ih (o.height + h'.height) (by omega) o h' rfl ho (.step ho' hfin' hpx' hoh' hne' hhx') with c | c
    · rw [TExt.eq_of_height c hle] at hoh; exact Or.inr hoh
    · exact Or.inr (c.trans hoh)

omit hF in
/-- In a run with no forgery and no collision, a fork in a term that stands names N - 2f members. -/
theorem named (hs : Standing L T) (hf : Full L T) (hx : Split G L T) : Named G L T := by
  by_contra hn
  have hF : Calm G L T := ⟨hs, hf, fun e s c s' c' a b hc =>
    hn ⟨s, c, s', c', a, b, accountable_lists (S G) T e s s' c c' hc a.1 b.1 a.2.1 b.2.1⟩⟩
  obtain ⟨x, y, hx, hy, a, b⟩ := hx
  exact (On.cmp hA hF hL (accepted_on hS hC hA hF hL L List.suffix_rfl x hx).1
    (accepted_on hS hC hA hF hL L List.suffix_rfl y hy).1).elim (fun c => a c.above) fun c => b c.above

omit hS hC hA hF hL in
theorem safety_forensic : ForksName := fun G n A hL =>
  bound_of_core G n A _ fun _ hS hC hA ⟨_, a, b, c, d⟩ => d (named hS hC hA hL a b c)

end Consensus.Forensic
