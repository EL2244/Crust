import Refine.MoulinHelpedSealed.Inner.Frames
import Refine.MoulinHelpedSealed.Inner.Second
import Refine.MoulinHelpedSealed.Inner.Take
open Common MoulinMajority MoulinHelped
/-! # A reply past the first, before the commit point -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep
variable {G : Setup} {X : Tables} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H : Here G} {x : Cut G} {common tail : Bytes}
  {e : prepare.Early} {key : KeyInfo} {s s' : prepare.Prepare prepare.Either}

theorem test_shut (hc : ChannelIs .live early skew (bareCh ch) H) (hf : Flies .live H) (hw : Waits X .live (bareCh ch) H) (y : Slice U8) :
    channel.Channel.test (X := X.ext) ch y ⦃ r => Takes X .live H (unframe (bytes y.val)) (fun _ => True) r.1 ∧
      r.2 = { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } ⦄ := by
  obtain ⟨⟨r, c⟩, e, q⟩ := spec_imp_exists (transfer (test_bare (E := X.ext) ch y) (hc.test_spec hf hw y))
  rw [e]
  exact (spec_ok _).2 ⟨q.1, test_closes (E := X.ext) ch e⟩
/-- The reply as the code holds it, beside the one of an unsealed batch. -/
def Near (n : ℕ) (d0 d : wire.Landed) : Prop := if n = 1 then Wider d0 d else d = d0
theorem Less.shape {t : MoulinHelped.Task G} {n} (h : Less t n s s') : ∃ fs es, s' = { s with early := { s.early with ch := { s.early.ch with fields := fs, listed := es } } } := by
  unfold Less at h
  split at h
  · obtain ⟨_, _, fs, es, -, -, -, -, -, e⟩ := h; exact ⟨fs, es, e⟩
  · exact ⟨_, _, h⟩
theorem test_early (hl : Less H.l.task H.l.n s s') (hw : Waiting' X .live key (bare s').early H) (y : Slice U8) :
    channel.Channel.test (X := X.ext) s.early.ch y ⦃ r => let c := unframe (bytes y.val)
      r.2 = { s.early.ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } ∧ match H.testAt X c.1 c.2 with
        | .error (a, w) => ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
        | .ok x => ∃ d d0, r.1 = .Ok d ∧ LandedIs .live H.l d0 x c.1 ∧ Near H.l.n d0 d ⦄ := by
  by_cases n1 : H.l.n = 1
  · simp only [Near, if_pos n1]; exact test_second (n1 ▸ hl) hw n1 y
  · obtain rfl : s' = s := (if_neg n1).mp hl
    refine spec_mono (test_shut hw.ch hw.flies hw.waits y) fun r ⟨q, e⟩ => ⟨e, ?_⟩
    simp only [Takes] at q
    split at q <;> rename_i u <;> simp only [u]
    · obtain ⟨d, a, b, -⟩ := q; exact ⟨d, d, a, b, (if_neg n1).mpr rfl⟩
    · exact q
theorem early_shut (h : Waiting' X .live key e H) (n0 : H.l.n ≠ 0) (hp : H.l.parts = []) {p} (hx : H.l.cut common p = some x) {e' : prepare.Early}
    (h₁ : e'.task = e.task) (h₂ : e'.params = e.params) (h₃ : e'.seeds = e.seeds) (h₄ : e'.dithers.widths = e.dithers.widths)
    (hc : ChannelIs .live true 0 e'.ch (shutAfter X H [] x common tail)) (h1 : e'.dithers.session = e.dithers.session)
    (h2 : if H.l.n = 1 then bytes e'.dithers.salt.val = x.word ∧ x.word.length = 64 else e'.dithers.salt = e.dithers.salt)
    (h3 : if H.l.n = 2 then AuditIs e'.audit H.l.task (H.landingAt X x common).r else e'.audit = e.audit) :
    EarlyIs X .live e' (shutAfter X H [] x common tail) := by
  have es := shut_eq (X := X) (secret := []) (x := x) (common := common) (tail := tail) n0 hp H.l.digest
  rw [rehash_self] at es
  have nx : nextAt X .live H idle x common = H.afterAt X idle x common := if_neg (by simp)
  obtain ⟨a, ea⟩ := hashed_array (X := X) "view" [if H.l.n = 0 then H.ridAt X x else H.l.digest, common]
  have c0 : ChannelIs .live true 0 { e'.ch with view := a } (nextAt X .live H idle x common) := by
    rw [nx]; rw [es] at hc
    have dg : (H.afterAt X idle x common).l.digest = bytes a.val := by rw [(took_afterAt X H idle x common).link, ea]; rfl
    exact ChannelIs.rehash hc dg.symm
  have := early_next h hx idle (e' := { e' with ch := { e'.ch with view := a } }) h₁ h₂ h₃ h₄ c0 (by rw [if_neg n0]; exact h1) h2 h3
  rw [nx] at this
  refine ⟨?_, hc⟩
  rw [es]; exact EarlyBut.rehash this.toEarlyBut _ (c := e'.ch)
theorem land_shut (hl : Less H.l.task H.l.n s s') (h : Waiting' X .live key (bare s').early H) (n0 : H.l.n ≠ 0) (hp : H.l.parts = [])
    (hd : (show alloc.vec.Vec U8 from s.draw).val = []) (ht : s.early.ch.tail.val ≠ []) (y : Slice U8) :
    prepare.Prepare.land (X := X.ext) (either X) s y ⦃ z => let c := unframe (bytes y.val)
      z.2 = { s with early := z.2.early } ∧ match H.testAt X c.1 c.2 with
        | .error (a, w) => ∃ b, z.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
        | .ok x => if H.SpentAt X x then z.1 = .Err .Spent else ∃ d d0, z.1 = .Ok d ∧ LandedIs .live H.l d0 x c.1 ∧ Near H.l.n d0 d ∧
          EarlyIs X .live (bareEarly z.2.early) (shutAfter X H [] x c.1 (bytes s.early.ch.tail.val)) ⦄ := by
  obtain ⟨⟨r, c⟩, et, rfl, q⟩ := spec_imp_exists (test_early hl h y)
  obtain ⟨fs, es, rfl⟩ := hl.shape
  have S := h.ch.group.sound
  have hc : ChannelIs .live true 0 (bareCh s.early.ch) H := by
    have := h.ch.fields s.early.ch.fields s.early.ch.listed
    rwa [show keysStand .live H = true by simp [keysStand, n0]] at this
  have rd : s.early.ch.round.val = H.l.n + 1 := by have : s.early.ch.round.val + _ = _ := hc.round; have := h.early.1; omega
  have dr : alloc.vec.Vec.is_empty Global s.draw = ok true := by simp [alloc.vec.Vec.is_empty, hd]
  obtain ⟨f0, -, -, -, fw, -⟩ := rounds_facts h.batch H.l.n h.bound
  rw [← h.fields] at f0 fw
  dsimp only at q ⊢
  generalize unframe (bytes y.val) = w at q ⊢
  unfold prepare.Prepare.land
  rw [if_neg (by scalar_tac)]
  cases u : H.testAt X w.1 w.2 with
  | error a =>
    obtain ⟨a, v⟩ := a
    simp only [u] at q ⊢
    obtain ⟨b, rfl, q⟩ := q
    simp only [take_err et, Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, b, rfl, q⟩
  | ok x =>
    simp only [u] at q ⊢
    obtain ⟨d, d0, rfl, g1, nr⟩ := q
    have hx := Here.cut_of_test X H u
    have ln : d0.fields.val.length = H.l.fields.length := g1.count
    have := List.length_pos_of_ne_nil f0
    have al : d.common.all = d0.common.all := by unfold Near at nr; split at nr; exacts [nr.all_eq, nr ▸ rfl]
    obtain ⟨a, n, e1, en, c1⟩ := take_shut hc n0 (h.flies.ok.rounds f0) ht et (al ▸ g1.all_spec)
    replace c1 := c1 x []
    have lt : H.l.fields.length - 1 < 2 ^ 32 := by have := g1.ok.few; omega
    obtain ⟨i0, h0⟩ : ∃ i0 : Usize, i0.val = H.l.fields.length - 1 := ⟨Usize.ofNatCore (H.l.fields.length - 1) (by have := usize_big; scalar_tac), by simp⟩
    obtain ⟨last, el, -⟩ := spec_imp_exists (g1.at_spec (n := i0) (by omega))
    have wd : H.l.n = 1 ∨ H.l.n = 2 → bytes last.val = x.word ∧ x.word.length = 64 := fun c => by
      have := g1.word_spec (n := i0) (h0 ▸ fw c)
      rw [el, spec_ok] at this
      exact ⟨this.1, by rw [← this.1, bytes_length, this.2]⟩
    have pos : 0 < d.fields.val.length := by unfold Near at nr; split at nr; exacts [by rw [nr.length]; omega, by rw [nr]; omega]
    simp only [e1, Std.uncurry_apply_pair, try_ok, bind_tc_ok, Moulin.secret_deref, dr, if_true]
    step as ⟨i1, hi1⟩
    have el' : d.common.at i1 = ok last := by
      unfold Near at nr; split at nr
      · rw [nr.last_eq (i0 := i0) (by rw [hi1]; simp; omega) (by omega), el]
      · subst nr; rwa [show i1 = i0 from UScalar.eq_of_val_eq (by rw [hi1, h0]; simp [ln])]
    have ns : H.l.n ≠ 2 → ¬ H.SpentAt X x := fun c sp => c sp.1
    rw [el', bind_tc_ok, if_neg (by scalar_tac)]
    split
    · have n1 : H.l.n = 1 := by scalar_tac
      rw [to_vec_eq, bind_tc_ok]
      refine (spec_ok _).2 ⟨rfl, ?_⟩
      rw [if_neg (ns (by omega))]
      exact ⟨d, d0, rfl, g1, nr, early_shut h n0 hp hx rfl rfl rfl rfl c1 rfl (by rw [if_pos n1]; exact wd (.inl n1)) (by simp [n1]; rfl)⟩
    split
    · have n2 : H.l.n = 2 := by scalar_tac
      have tr : H.l.task.attempts ≠ 0 := by have := h.batch.attempts S; omega
      have au : X.gOf "audit" [bytes s.early.ch.session.val, bytes last.val] = H.auditAt X x := by
        rw [(wd (.inr n2)).1, show bytes s.early.ch.session.val = _ from hc.session n0, Here.auditAt, if_pos ⟨n2, tr⟩, Here.ridAt, if_neg n0]
      rw [← audit_bare (E := X.ext)]
      refine spec_bind (Audit.draw_spec' X S h.task s.early.ch.session last) fun o ho => ?_
      dsimp only at ho
      rw [au] at ho
      cases o with
      | none =>
        refine (spec_ok _).2 ⟨rfl, ?_⟩
        rw [if_pos ⟨n2, tr, fun sv => by rw [if_pos sv] at ho; simp at ho⟩]
      | some a =>
        simp only [Moulin.secret_deref, dr, bind_tc_ok, if_true]
        refine (spec_ok _).2 ⟨rfl, ?_⟩
        have sv : Served (H.auditAt X x) H.l.task.audits H.l.task.candidates 0 := by by_contra c; rw [if_neg c] at ho; cases ho
        rw [if_pos sv] at ho
        obtain ⟨a', ⟨⟩, ha⟩ := ho
        rw [if_neg fun sp => sp.2.2 sv]
        exact ⟨d, d0, rfl, g1, nr, early_shut h n0 hp hx rfl rfl rfl rfl c1 rfl (by simp [n2]; rfl) (by rw [if_pos n2]; exact ha _ rfl rfl)⟩
    · have n1 : H.l.n ≠ 1 := by scalar_tac
      have n2 : H.l.n ≠ 2 := by scalar_tac
      refine (spec_ok _).2 ⟨rfl, ?_⟩
      rw [if_neg (ns n2)]
      exact ⟨d, d0, rfl, g1, nr, early_shut h n0 hp hx rfl rfl rfl rfl c1 rfl (by simp [n1]; rfl) (by simp [n2]; rfl)⟩
end Refine.Helped.Shut
