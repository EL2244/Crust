import Refine.RimeWider.Statement
import Refine.RimeWider.Proof.Desk.Tools
/-! # The calls of a host reach what the inner calls reach -/
namespace Refine.RimeWider.Heads
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Desks (try_ok try_err passed_on)

theorem bound {α β : Type} {x : Result α} {f : α → Result β} {b : β} (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp_all [bind_tc_ok]
theorem same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

variable [rime_wider.Ext] {g : group.Group} {s s' : named.Session} {vs : Values}
theorem committed_inner {S nm} (h : named.Session.committed g S nm vs = ok (.Ok s)) :
    ∃ vs', coordinator.Session.committed g S vs' = ok (.Ok s.inner) := by
  unfold named.Session.committed at h
  obtain ⟨_, -, h⟩ := bound h
  obtain ⟨_, -, h⟩ := bound h
  split at h
  swap; · cases same h
  obtain ⟨_, -, h⟩ := bound h
  obtain ⟨r, -, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  swap; · cases same h
  obtain ⟨r, e, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h <;> cases same h
  exact ⟨_, e⟩
theorem reveal_inner {ctx msg y} (h : s.reveal g ctx msg = ok (y, s')) : ∃ y', s.inner.reveal g ctx msg = ok (y', s'.inner) ∧
    (∀ o, y = .Ok o → ∃ o', y' = .Ok o') ∧ ∀ e, y = .Err e → y' = .Err e := by
  unfold named.Session.reveal at h
  obtain ⟨⟨r, x⟩, e, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  · iterate 3 obtain ⟨_, -, h⟩ := bound h
    cases same h
    exact ⟨_, e, fun _ _ => ⟨_, rfl⟩, nofun⟩
  · cases same h; exact ⟨_, e, nofun, fun _ k => by cases k; rfl⟩
theorem revealed_inner {y} (h : s.revealed g vs = ok (y, s')) : s' = s ∨ ∃ vs' y', s.inner.revealed g vs' = ok (y', s'.inner) := by
  unfold named.Session.revealed at h
  obtain ⟨r, -, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  swap; · cases same h; exact .inl rfl
  iterate 2 obtain ⟨_, -, h⟩ := bound h
  obtain ⟨r, -, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  swap; · cases same h; exact .inl rfl
  obtain ⟨⟨r, x⟩, e, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  · iterate 2 obtain ⟨_, -, h⟩ := bound h
    cases same h; exact .inr ⟨_, _, e⟩
  · cases same h; exact .inr ⟨_, _, e⟩
theorem flagged_inner {y} (h : s.flagged g vs = ok (y, s')) : s' = s ∨ ∃ vs' y', s.inner.flagged g vs' = ok (y', s'.inner) := by
  unfold named.Session.flagged at h
  obtain ⟨r, -, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  swap; · cases same h; exact .inl rfl
  iterate 2 obtain ⟨_, -, h⟩ := bound h
  obtain ⟨r, -, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  swap; · cases same h; exact .inl rfl
  obtain ⟨⟨r, x⟩, e, h⟩ := bound h
  rcases r with (_ | _) | _ <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  · cases same h; exact .inr ⟨_, _, e⟩
  · iterate 2 obtain ⟨_, -, h⟩ := bound h
    cases same h; exact .inr ⟨_, _, e⟩
  · cases same h; exact .inr ⟨_, _, e⟩
theorem responded_inner {y} (h : s.responded g vs = ok (y, s')) :
    (s' = s ∧ ∃ e, y = .Err e) ∨ ∃ vs', s.inner.responded g vs' = ok (y, s'.inner) := by
  unfold named.Session.responded at h
  obtain ⟨r, -, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  swap; · cases same h; exact .inl ⟨rfl, _, rfl⟩
  iterate 2 obtain ⟨_, -, h⟩ := bound h
  obtain ⟨r, -, h⟩ := bound h
  cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h
  swap; · cases same h; exact .inl ⟨rfl, _, rfl⟩
  obtain ⟨⟨r, x⟩, e, h⟩ := bound h
  cases same h; exact .inr ⟨_, e⟩
theorem on_reply_inner {u b y} (h : named.KeyGen.on_reply u b = ok (.Ok y)) :
    (∃ n, y = .Done n ∧ u.reply b = ok (.Ok n)) ∨ ∃ e, y = .Back u e := by
  unfold named.KeyGen.on_reply at h
  obtain ⟨r, -, h⟩ := bound h
  cases r
  · obtain ⟨r, e, h⟩ := bound h
    cases r <;> simp only [uncurry_apply_pair, try_ok, try_err, passed_on, bind_tc_ok] at h <;> cases same h
    exact .inl ⟨_, rfl, e⟩
  · cases same h; exact .inr ⟨_, rfl⟩
theorem on_reply_of {u : keygen.KeyGen} {b n} (h : u.reply b = ok (.Ok n)) : named.KeyGen.on_reply u b = ok (.Ok (.Done n)) := by
  have h' := h
  unfold keygen.KeyGen.reply at h'
  split at h'
  · cases same h'
  obtain ⟨r, e, h'⟩ := bound h'
  cases r
  · unfold named.KeyGen.on_reply keygen.KeyGen.fits
    simp only [e, h, try_ok, bind_tc_ok]
  · simp only [try_err, passed_on, bind_tc_ok] at h'; cases same h'
omit [rime_wider.Ext] in
theorem carries : Carries := by
  intro _
  refine ⟨fun u b n h => ?_, fun u b u' e h => ?_, fun g s m h => ?_, fun g s vs out s' h => ?_⟩
  · obtain ⟨_, ⟨⟩, e⟩ | ⟨_, ⟨⟩⟩ := on_reply_inner h; exact e
  · obtain ⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩⟩ := on_reply_inner h; rfl
  · induction h with
    | committed e => obtain ⟨_, e⟩ := committed_inner e; exact .committed e
    | reveal _ e ih => obtain ⟨_, e, k, -⟩ := reveal_inner e; obtain ⟨_, rfl⟩ := k _ rfl; exact .reveal ih e
    | refused _ e ih => obtain ⟨_, e, -, k⟩ := reveal_inner e; cases k _ rfl; exact .refused ih e
    | revealed _ e ih => obtain rfl | ⟨_, _, e⟩ := revealed_inner e; exacts [ih, .revealed ih e]
    | flagged _ e ih => obtain rfl | ⟨_, _, e⟩ := flagged_inner e; exacts [ih, .flagged ih e]
    | responded _ e ih => obtain ⟨rfl, -⟩ | ⟨_, e⟩ := responded_inner e; exacts [ih, .responded ih e]
  · obtain ⟨-, _, ⟨⟩⟩ | k := responded_inner h; exact k
omit [rime_wider.Ext] in
theorem host_verifies (h : Verifies) : HostVerifies := by
  intro X φ hX hs record rows g s m vs out s' sv src held e
  letI := bodies X
  obtain ⟨vs', e'⟩ := carries.2.2.2 g s vs _ s' e
  exact h X φ hX hs _ rows m _ sv ⟨g, s.inner, vs', out, s'.inner, src, carries.2.2.1 g s m held, e', rfl⟩
end Refine.RimeWider.Heads
