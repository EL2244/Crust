import Refine.RimeOpen.Statement.Host
import Refine.Rime.Proof.Host
/-! # request_pair -/
noncomputable section
namespace Rime.Tie.OpenTie.Hosted
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} [rime.Ext]
theorem join (N : Host.Notes) {x y i} {S : Rime.SignerSet (OpenTie.G φ κ)} (F : Fair x y i S) (z a) (l : U16) (q b : Slice U8)
    (hz : Begun y i S z a) (hq : Room q.length) (h : b.val = [] ∨ l.val ≠ i.val + 1 ∨ a = true) :
    host.OpenSession.request_pair z y l q b ⦃ r z' => Spared r i ∧ ∃ a', Begun y i S z' a' ⦄ := by
  have inner : OpenSession.pair_request z y l q b ⦃ r => Spared r i ⦄ := by
    rcases h with h | h | h
    · exact (F.empty.2.2 l b h).2 z a q hz hq
    · exact (F.others l q b h).2 z a hz hq
    · subst h; exact (F.silent z (Slice.new _) hz).2.2.2 l q b hq
  obtain ⟨r, e, hr⟩ := spec_imp_exists inner
  refine spec_mono (N z y l q b r e) ?_
  rintro ⟨r', z'⟩ ⟨rfl, h'⟩
  refine ⟨hr, ?_⟩
  split at h'
  · obtain ⟨w, -, s⟩ := h'; exact ⟨_, hz.silent s⟩
  · subst h'; exact ⟨_, hz⟩
theorem beside (N : Host.Notes) {x y i} {S : Rime.SignerSet (OpenTie.G φ κ)} (F : Fair x y i S) (z w m) (l : U16) (q b : Slice U8)
    (hz : Seated x y i S z (.reveal w m)) (hb : bytes b.val = m) (hq : Room q.length) (hl : l.val = i.val + 1) :
    host.OpenSession.request_pair z y l q b ⦃ r z' => Spared r i ∧ Seated x y i S z' (.reveal w m) ⦄ := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (F.beside z w m l q b hz hb hq hl)
  refine spec_mono (N z y l q b r e) ?_
  rintro ⟨r', z'⟩ ⟨rfl, h'⟩
  refine ⟨hr, ?_⟩
  split at h'
  · obtain ⟨w, -, s⟩ := h'; exact hz.silent s
  · subst h'; exact hz
theorem noted (N : Host.Notes) {O : Oracles φ κ} {g J y} (Ju : Judges O g J y) (x t) (own : U16) (b c : Slice U8) (h : J x t)
    (r : Room b.length) (two : ℓ.t = 2) (st : t.step = 2) (j) (hj : j ∈ t.S.1) (ho : own.val = j.val + 1) (hc : c.val = []) :
    host.OpenSession.request_pair x y own b c ⦃ r x' => Refuses r .nobody ∧ J x' { t with quiet := t.quiet ∪ {j} } ⦄ := by
  obtain ⟨r₀, e₀, h₀⟩ := spec_imp_exists (Ju.pair x t own b c h r)
  rw [if_neg (by simp only [not_or]; exact ⟨by simp [two], by simp [st], fun a => a j hj ho⟩), if_pos (.inr hc)] at h₀
  obtain ⟨a, rfl, ha⟩ := h₀
  obtain rfl : a = .Nobody := by cases a <;> simp_all [why]
  refine spec_mono (N x y own b c _ e₀) fun ⟨r', z'⟩ ⟨a, d⟩ => ⟨⟨_, a, rfl⟩, ?_⟩
  rw [if_pos ⟨hc, rfl⟩] at d
  obtain ⟨q, hq, s⟩ := d
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (Ju.silent x t q h)
  obtain rfl : z = z' := Result.ok_injective (ez.symm.trans s)
  have : t.S.1.filter (fun k => q.val.testBit k.val) = {j} := by
    ext k
    rw [Finset.mem_filter, Finset.mem_singleton, hq, ho, Nat.add_sub_cancel, Nat.testBit_two_pow]
    exact ⟨fun a => (Fin.ext (of_decide_eq_true a.2)).symm, fun a => by subst a; exact ⟨hj, decide_eq_true rfl⟩⟩
  rwa [this] at hz
omit [rime.Ext] in
theorem requests : Requests := fun _ _ _ =>
  have N : Host.Notes := @Host.notes { mode := .plain }
  ⟨fun _ _ _ _ F z l q b hq => ⟨fun w m h e hl => beside N F z w m l q b h e hq hl, fun a h c => join N F z a l q b h hq c⟩,
    fun _ _ _ _ Ju x t own b c h r two st j hj ho hc => noted N Ju x t own b c h r two st j hj ho hc⟩
end Rime.Tie.OpenTie.Hosted
