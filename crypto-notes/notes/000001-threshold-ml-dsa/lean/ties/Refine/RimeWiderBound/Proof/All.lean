import Refine.RimeWiderBound.Proof.Lead
import Refine.RimeWiderBound.Proof.Run
import Refine.RimeWiderBound.Statement
import Refine.RimeWider.Proof.Bodies
import Refine.RimeWider.Proof.Ends
/-! # The claims together, the hashes and the signature -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)
open Ends

theorem Proof.refines : Refines := fun φ hX hB =>
  have N : NamedClaims φ (links φ) := namedClaims hX rfl rfl rfl rfl rfl rfl rfl rfl
  ⟨links φ, ⟨offered, listed, IsLead⟩,
    ⟨RimeWider.keyClaims hX rfl rfl, runClaims hX rfl rfl rfl, measuredClaims hX rfl rfl rfl rfl rfl, N⟩, keyClaims hX rfl rfl rfl rfl rfl,
    fun x a h => partyClaims hX hB rfl rfl rfl rfl h.toIsKeyed (RimeWider.partyClaims (R := links φ) hX rfl rfl rfl h).flag
      (fun _ _ _ k => k) (fun s => by simpa using Session.serves_eq h.toIsDrawn s) (N.signer x a h),
    fun Λ x a h => partyClaims hX hB rfl rfl rfl rfl h.toIsKeyed (Measured.flag_spec h hX)
      (fun _ _ _ k => by obtain ⟨_, -, k⟩ := bind_ok k; exact k) (fun s => by convert Measured.serves_eq h.toIsListed s) (N.limited Λ x a h),
    fun y g h => leadClaims hX hB h rfl (N.front y g h)⟩

section
variable {φ : Fns}
theorem offer_body (gid i k nm x) : InArray φ.standard (rime_wider_bound_hash.labels.bound.offer gid i k nm x) "offer"
    [bytes gid.val, le 2 i.val, bytes k.val, bytes nm.val, bytes x.val] := by
  unfold InArray rime_wider_bound_hash.labels.bound.offer
  simp only [lift, bind_tc_ok, rime_wider_bound_hash.wipe.Wiped.new, Body.full_mut]
  refine spec_bind (Body.start "offer" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.word2 _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  exact Body.fill h _ (by simp)
theorem token_body (gid i v S hds x) : InArray φ.standard (rime_wider_bound_hash.labels.bound.token gid i v S hds x) "bound-token"
    [bytes gid.val, le 2 i.val, bytes v.val, le 8 S.val, bytes hds.val, bytes x.val] := by
  unfold InArray rime_wider_bound_hash.labels.bound.token
  simp only [lift, bind_tc_ok, rime_wider_bound_hash.wipe.Wiped.new, Body.full_mut]
  refine spec_bind (Body.start "bound-token" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.word2 _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.word8 _)) fun _ h => ?_
  refine spec_bind (Body.more h _ rfl) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  exact Body.fill h _ (by simp)
theorem session_body (gid mu S ds sum hds) : InArray φ.standard (rime_wider_bound_hash.labels.bound.session gid mu S ds sum hds) "bound-session"
    [bytes gid.val, bytes mu.val, le 8 S.val, bytes ds.val, bytes sum.val, bytes hds.val] := by
  unfold InArray rime_wider_bound_hash.labels.bound.session
  simp only [lift, bind_tc_ok, rime_wider_bound_hash.wipe.Wiped.new, Body.full_mut]
  refine spec_bind (Body.start "bound-session" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.word8 _)) fun _ h => ?_
  refine spec_bind (Body.more h _ rfl) fun _ h => ?_
  refine spec_bind (Body.more h _ rfl) fun _ h => ?_
  refine spec_bind (Body.more h _ rfl) fun _ h => ?_
  exact Body.digest h
theorem gate_body (k ss j l) : InArray φ.standard (rime_wider_bound_hash.labels.bound.gate k ss j l) "gate"
    [bytes k.val, bytes ss.val, le 2 j.val, le 2 l.val] := by
  unfold InArray rime_wider_bound_hash.labels.bound.gate
  simp only [lift, bind_tc_ok, rime_wider_bound_hash.wipe.Wiped.new, Body.full_mut]
  refine spec_bind (Body.start "gate" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.word2 _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.word2 _)) fun _ h => ?_
  exact Body.fill h _ (by simp)
theorem cover_body (ss j l x) : InArray φ.standard (rime_wider_bound_hash.labels.bound.cover ss j l x) "cover"
    [bytes ss.val, le 2 j.val, le 2 l.val, bytes x.val] := by
  unfold InArray rime_wider_bound_hash.labels.bound.cover
  simp only [lift, bind_tc_ok, rime_wider_bound_hash.wipe.Wiped.new, Body.full_mut]
  refine spec_bind (Body.start "cover" _ (by decide) (by decide)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.whole _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.word2 _)) fun _ h => ?_
  refine spec_bind (Body.more h _ (Body.word2 _)) fun _ h => ?_
  refine spec_bind (Body.more h _ rfl) fun _ h => ?_
  exact Body.fill h _ (by simp)
end
theorem Proof.bodies : Bodies := fun X φ =>
  @Hashes.mk (Bound.bodies X) φ.standard offer_body token_body session_body gate_body cover_body

/-- A coordinator under the group g whose inner state, once it has one, keeps the message m. -/
def Keeps (φ : Fns) (g : Group) (n : Lead) (m : Bytes × Bytes) : Prop := n.ρ = g.ρ ∧ ∀ d ∈ n.d, Ends.Kept φ g d m
theorem inner_of {n : Lead} {d} (h : must .refused n.d = .ok d) : d ∈ n.d := by
  generalize n.d = o at h
  cases o <;> cases h
  rfl
theorem keeps {φ} {g : Group} {n : Lead} {m d} (h : n.ρ = g.ρ) (k : Ends.Kept φ g d m) {ss} : Keeps φ g { n with d := some d, ssid := ss } m :=
  ⟨h, fun _ c => by cases c; exact k⟩
theorem keeps_responded {φ g} {n : Lead} {m v b n'} (k : Keeps φ g n m) (e : n.responded φ g v = .ok (b, n')) :
    Keeps φ g n' m ∧ ∃ d w d', Ends.Kept φ g d m ∧ d.responded φ g w = .ok (b, d') := by
  obtain ⟨d, e0, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨w, -, e⟩ := bind_ok e
  obtain ⟨z, e1, e⟩ := bind_ok e
  cases e
  exact ⟨keeps k.1 (kept_responded (k.2 d (inner_of e0)) e1).1, d, w, _, k.2 d (inner_of e0), e1⟩
theorem keeps_held [rime_wider.Bound] {φ : Fns} {B : States} {y : group.Group} {g : Group} (D : LeadClaims φ B y g) {s m}
    (h : Held y s m) : ∃ n, B.lead s n ∧ Keeps φ g n m := by
  induction h with
  | offered e =>
    have step := holds_at (D.offered _ _ _) e
    obtain ⟨⟨n, _⟩, e, k⟩ := gives_ok step
    iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    exact ⟨_, k.1, rfl, nofun⟩
  | committed _ e ih =>
    obtain ⟨n, hn, k⟩ := ih
    obtain ⟨⟨_, n'⟩, e, hn'⟩ := gives_ok (holds_at ((D.steps _ n hn fun _ => k.1).2 _).1 e).1
    iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨d, e1, e⟩ := bind_ok e
    cases e
    exact ⟨_, hn'.2, keeps k.1 (kept_committed e1)⟩
  | idle _ e ih =>
    obtain ⟨n, hn, k⟩ := ih
    exact ⟨n, (holds_at ((D.steps _ n hn fun _ => k.1).2 _).1 e).2 _ rfl, k⟩
  | reveal _ e ih =>
    obtain ⟨n, hn, k⟩ := ih
    obtain ⟨⟨_, n'⟩, e, hn'⟩ := gives_ok (holds_at ((D.steps _ n hn fun _ => k.1).1 _ _) e).1
    obtain ⟨d, e0, e⟩ := bind_ok e
    obtain ⟨z, e1, e⟩ := bind_ok e
    cases e
    exact ⟨_, hn'.2, keeps k.1 (kept_reveal (k.2 d (inner_of e0)) e1)⟩
  | refused _ e ih =>
    obtain ⟨n, hn, k⟩ := ih
    exact ⟨n, (holds_at ((D.steps _ n hn fun _ => k.1).1 _ _) e).2 _ rfl, k⟩
  | revealed _ e ih =>
    obtain ⟨n, hn, k⟩ := ih
    have step := holds_at ((D.steps _ n hn fun _ => k.1).2 _).2.1 e
    obtain s | ⟨b, n', e, s⟩ := moves_next step
    · exact ⟨n, s, k⟩
    obtain ⟨d, e0, e⟩ := bind_ok e
    iterate 3 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨z, e1, e⟩ := bind_ok e
    cases e
    generalize ey : d.revealed φ g _ = y at e1
    cases y <;> cases e1
    exact ⟨_, s, keeps k.1 (kept_revealed (k.2 d (inner_of e0)) ey)⟩
  | flagged _ e ih =>
    obtain ⟨n, hn, k⟩ := ih
    have step := holds_at ((D.steps _ n hn fun _ => k.1).2 _).2.2.1 e
    obtain s | ⟨b, n', e, s⟩ := moves_next step
    · exact ⟨n, s, k⟩
    obtain ⟨d, e0, e⟩ := bind_ok e
    iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨z, e1, e⟩ := bind_ok e
    cases e
    exact ⟨_, s, keeps k.1 (kept_flagged (k.2 d (inner_of e0)) e1)⟩
  | responded _ e ih =>
    obtain ⟨n, hn, k⟩ := ih
    have step := holds_at ((D.steps _ n hn fun _ => k.1).2 _).2.2.2 e
    obtain s | ⟨b, n', e, s⟩ := moves_next step
    exacts [⟨n, s, k⟩, ⟨n', s, (keeps_responded k e).1⟩]
theorem source [rime_wider.Bound] {φ : Fns} {R : Links} (K : KeyClaims φ R) {y record row} (hF : Served φ (plain row))
    (h : Source y record row) : ∃ ρ g, Group.on φ ρ record = .ok g ∧ R.group y g := by
  cases h with
  | read e =>
    have step := holds_at (K.group _ hF) e
    obtain ⟨g, e, k⟩ := gives_ok step
    obtain ⟨ρ, -, e⟩ := bind_ok e
    exact ⟨ρ, g, e, k⟩
  | checked e =>
    have step := holds_at (K.check _ _ _ hF) e
    obtain ⟨g, e, k⟩ := gives_ok step
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    exact ⟨_, _, e, k⟩
theorem verifies_of (h : Refines) (hb : RimeWider.Bodies) (hb' : Bodies) : Verifies := by
  intro X φ hc hs record row y s m vs out s' hF h0 h1 h2
  let _ := Bound.bodies X
  obtain ⟨R, B, -, K, -, -, D⟩ := h φ.standard (hb X φ hc hs) (hb' X φ)
  obtain ⟨ρ, g, hg, hy⟩ := source K (fills_standard hs hF) h0
  obtain ⟨n, hn, k⟩ := keeps_held (D y g hy) h1
  obtain ⟨⟨b, n'⟩, e, hb, -⟩ := gives_ok (holds_at (((D y g hy).steps s n hn fun _ => k.1).2 vs).2.2.2 h2).1
  obtain ⟨-, d, w, d', k, e⟩ := keeps_responded k e
  obtain ⟨-, hm, made⟩ := kept_responded k e
  cases hb with | some same =>
  obtain ⟨p, hp, z, hz⟩ := made _ rfl
  obtain ⟨w, hw⟩ := (k.picks p hp).2
  have v := combine_verifies hg hm hw hz
  rw [Group.pk, (read_key hg).1, ← same] at v
  exact v
end Refine.RimeWider.Bound
