import Consensus.Proof.Wide.Epoch
/-! Paths of notarized blocks in the wider game, and safety of a run with no forgery and no collision. -/
namespace Consensus.Wide
open Common Finset Classical _root_.Consensus.Frame

variable (M : Mode) (G : Setting) (L s : Log) (T : Term)
/-- Each view between the parent view and the view of p is covered by a nullification in its span. -/
def Covers (p : Proposal) : Prop := ∀ w : U64, p.parent < w → w < p.view →
  ∃ w' : U64, M.start T p.epoch w ≤ w' ∧ w' ≤ w ∧ Carried L s T s (.nullify p.epoch w')
/-- The proposal p is notarized with the block x, which stands by notarized blocks on the header o where its epoch
opens. -/
inductive Path (o : Header) : Proposal → Header → Prop
  | first {p x} : Carried L s T s (.notarize p) → p.parent = 0 → p.parent < p.view → Covers M L s T p →
      epochOf G.length (o.height + 1) = p.epoch → TLink G L T o x → p.payload = (digest (S G) x).1 → Path o p x
  | next {p r x y} : Carried L s T s (.notarize p) → p.parent < p.view → Covers M L s T p →
      r.epoch = p.epoch → r.view = p.parent → Path o r y → TLink G L T y x ∨ x = y → p.payload = (digest (S G) x).1 →
      epochOf G.length x.height = p.epoch → Path o p x

variable {M G L s T} {s' : Log} {o o' x x' : Header} {p p' : Proposal}
theorem Path.mono (h : s <:+ s') (hp : Path M G L s T o p x) : Path M G L s' T o p x := by
  have hc : ∀ {sub}, Carried L s T s sub → Carried L s' T s' sub := fun a => (a.mono_s h).mono h
  have hn : ∀ {q}, Covers M L s T q → Covers M L s' T q := fun a w h1 h2 =>
    let ⟨w', b, c, d⟩ := a w h1 h2; ⟨w', b, c, hc d⟩
  induction hp with
  | first a b c d e f g => exact .first (hc a) b c (hn d) e f g
  | next a b c d e _ f g h ih => exact .next (hc a) b (hn c) d e ih f g h

structure Facts (G : Setting) (L s : Log) (T : Term) (o : Header) (p : Proposal) (x : Header) : Prop where
  ext : TExt G L T o x
  lt : (o.height : ℕ) < x.height
  epoch : epochOf G.length x.height = p.epoch
  opens : epochOf G.length (o.height + 1) = p.epoch
  payload : p.payload = (digest (S G) x).1
  hashed : Hashed L x
  carried : Carried L s T s (.notarize p)
  view : p.parent < p.view
  turn : x.IsTurn → IsLast G.length x.height
theorem Path.facts (hp : Path M G L s T o p x) : Facts G L s T o p x := by
  induction hp with
  | first a b c d e f g =>
    have := f.height
    exact ⟨.single f, by omega, this ▸ e, e, g, f.2.2.2, a, c, f.1.1.2.2⟩
  | next a b c d e _ f g h ih =>
    rcases f with f | rfl
    · have := f.height
      have := ih.lt
      exact ⟨ih.ext.tail f, by omega, h, d ▸ ih.opens, g, f.2.2.2, a, b, f.1.1.2.2⟩
    · exact ⟨ih.ext, ih.lt, h, d ▸ ih.opens, g, ih.hashed, a, b, ih.turn⟩

variable {W : WLog}
namespace Snap
variable (R : Snap M G W s T)
include R

/-- The block of a finalized proposal lies under the block of each path of its epoch that reaches its view. -/
theorem epoch_safe (hf : Carried W.calls s T s (.finalize p)) (hp : Path M G W.calls s T o p x)
    (hp' : Path M G W.calls s T o' p' x') (he : p'.epoch = p.epoch) (hv : p.view ≤ p'.view) : TExt G W.calls T x x' := by
  have fx := hp.facts
  have same : ∀ {q z}, Facts G W.calls s T o' q z → q.epoch = p.epoch → p.view = q.view → TExt G W.calls T x z := by
    intro q z fz hqe hqv
    obtain rfl : p = q := by
      by_contra ne
      exact conflict_free R.hs R.few R.term.1 fx.carried fz.carried p.epoch ⟨rfl, hqe, hqv, ne⟩
    rw [eq_of_digest R.apart₀ fx.hashed fz.hashed (fx.payload.symm.trans fz.payload)]
  have skip : ∀ {q}, Covers M W.calls s T q → q.epoch = p.epoch → q.parent < p.view → p.view < q.view → False := by
    intro q hq hqe h1 h2
    obtain ⟨w, a, b, c⟩ := hq p.view h1 h2
    exact R.gate _ p rfl hf (hqe ▸ a) b (hqe ▸ c)
  induction hp' with
  | first a b c d e f g =>
    rcases hv.eq_or_lt with h | h
    · exact same (Path.first a b c d e f g).facts he h
    · exact (skip d he (b ▸ lt_of_le_of_lt (Fin.zero_le _) fx.view) h).elim
  | @next q r z y a b c d e hr f g k ih =>
    rcases hv.eq_or_lt with h | h
    · exact same (Path.next a b c d e hr f g k).facts he h
    · rcases lt_or_ge q.parent p.view with h' | h'
      · exact (skip c he h' h).elim
      · have := ih (d.trans he) (e ▸ h')
        rcases f with f | rfl
        · exact this.tail f
        · exact this

/-- A certified proposal has a path down to a header of the term's chain. -/
theorem exists_path {P : Segments} {e : WLog} (he : At W s e) (hacc : ∀ y, Accepted e.calls T y → On G W.calls P s T y) :
    ∀ (v : ℕ) (p : Proposal), (p.view : ℕ) = v → Sure s T e p →
      ∃ o x, On G W.calls P s T o ∧ Path M G W.calls s T o p x := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro p hv hp
  obtain ⟨i, j, g, e', vt, hpar⟩ := R.parent he hp
  have hlink := R.link he hp vt
  have a' := he.early vt.early
  have hN : Carried W.calls s T s (.notarize p) := let ⟨_, _, _, h⟩ := hp; (R.notarized_of_cert he h).mono he.2
  obtain ⟨hpay, hep, hlt, hcov, -, horig, -⟩ := vt.rule
  have hC : Covers M W.calls s T p := fun w h1 h2 =>
    let ⟨w', a, b, c⟩ := hcov w h1 h2; ⟨w', a, b, (vt.backed _ c).mono a'.2⟩
  by_cases h0 : p.parent = 0
  · rw [if_pos h0] at horig
    refine ⟨g.parent, g.block, ?_, .first hN h0 hlt hC horig.2.1
      ⟨hlink.resolve_right fun h => no_first_repeat R.len horig (h.1 ▸ hep) (h.1 ▸ h.2),
        horig.1.imp_right And.right, vt.parent, vt.block⟩ hpay⟩
    rcases horig.1 with h | ⟨⟨w, d⟩, -⟩
    · exact h ▸ .root
    · exact hacc _ ⟨w, d.mono (calls_suffix vt.early)⟩
  · obtain ⟨u, hr⟩ := hpar h0
    obtain ⟨o, y, ho, hy⟩ := ih _ (hv ▸ hlt) _ rfl hr
    have fy := hy.facts
    obtain rfl : y = g.parent := eq_of_digest R.apart₀ fy.hashed vt.parent fy.payload.symm
    refine ⟨o, g.block, ho, .next (r := ⟨_, _, u, _⟩) hN hlt hC rfl rfl hy
      (hlink.imp (fun h => ⟨h, .inr fun ht => ?_, vt.parent, vt.block⟩) And.left) hpay hep⟩
    have h1 := epoch_succ R.len (fy.turn ht)
    have h2 : (g.block.height : ℕ) = g.parent.height + 1 := h.1.1
    have h3 : epochOf G.length g.parent.height = p.epoch := fy.epoch
    rw [← h2] at h1
    omega

end Snap

/-- The paths of finalized proposals are segments. -/
theorem Run.frame (R : Run M G W) : Frame.Run G W.calls fun s T o e x => ∃ p : Proposal, (p.epoch : ℕ) = e ∧
    Carried W.calls s T s (.finalize p) ∧ Path M G W.calls s T o p x := by
  refine ⟨R.len, R.sound₀, R.clean₀, R.apart₀, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s T o e x ⟨p, rfl, -, hp⟩
    exact ⟨hp.facts.ext, hp.facts.lt, hp.facts.epoch, hp.facts.opens⟩
  · rintro s T o e x ⟨p, -, hf, hp⟩
    exact ⟨p, hp.facts.payload, hf⟩
  · rintro s s' T o e x h ⟨p, rfl, hf, hp⟩
    exact ⟨p, rfl, (hf.mono_s h).mono h, hp.mono h⟩
  · rintro s T o o' e x x' hs hF hT ⟨p, rfl, hf, hp⟩ ⟨p', he, hf', hp'⟩
    have S : Snap M G W s T := ⟨R, hs, hF, hT⟩
    rcases le_total p.view p'.view with h | h
    · exact .inl (S.epoch_safe hf hp hp' (Fin.ext he) h)
    · exact .inr (S.epoch_safe hf' hp' hp (Fin.ext he.symm) h)
  · intro s t T p hs hF hT ht hacc hf
    have S : Snap M G W s T := ⟨R, hs, hF, hT⟩
    obtain ⟨e, he, rfl⟩ := lift₀ (ht.trans hs)
    obtain ⟨o, x, ho, hp⟩ := S.exists_path ⟨he, ht⟩ hacc _ p rfl (S.sure_of_finalized ⟨he, ht⟩ hf)
    exact ⟨o, x, ho, ⟨p, rfl, hf.mono ht, hp⟩, hp.facts.payload, hp.facts.hashed⟩
/-- A run of the wider game with no forgery and no collision has no fork and frames nobody. -/
theorem Run.safe (R : Run M G W) : ¬ Forked G W.calls ∧ ¬ Framed W.calls := R.frame.safe

end Consensus.Wide
