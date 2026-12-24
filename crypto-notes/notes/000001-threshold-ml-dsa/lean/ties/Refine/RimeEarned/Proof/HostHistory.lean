import Refine.RimeEarned.Statement.HostHistory
import Refine.RimeEarned.Proof.Host
import Refine.RimeEarned.Proof.HostBound
/-! # The rations bound the histories of the translated host -/
noncomputable section
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped Relation
open Fips204 (Bytes)
namespace Refine.RimeEarned
variable [rime_earned.Ext]
omit [rime_earned.Ext] in
theorem History.gave {α : Type} {r : Result α} {Q : α → Prop} {x} (h : r ⦃ Q ⦄) (e : r = ok x) : Q x := by rwa [e, spec_ok] at h
theorem History.tied {φ rowOf M} {H : host.Host → Host → Prop} (HC : ∀ y h, H y h → HostClaims φ M H y h)
    (Hn : ∀ machine label (l : host.Limits), host.Host.new machine label l
      ⦃ (H · (.new (bytes machine.val) (bytes label.val) ⟨l.accounts.val, l.sessions.val, l.files.val, l.bytes.val⟩)) ⦄)
    {y w} (h : History φ rowOf y w) :
    H y w.host ∧ ∃ machine process limits keyOf, ReflTransGen (Host.Call φ rowOf) (.new machine process limits keyOf) w := by
  induction h with
  | new machine label l keyOf y e => exact ⟨(History.gave (Hn machine label l) e :), _, _, _, _, .refl⟩
  | takeUp x a date r y' _ hx row tr len e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).takeUp x a date hx len) e).2, _, _, _, _, t.tail (.takeUp a _ row tr)⟩
  | «admit» account r y' _ len e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).admit account len) e).2, _, _, _, _, t.tail (.admit _)⟩
  | @grant y w account gid n r y' _ len e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    have s := History.gave ((HC _ _ k).grant account gid n len) e
    have c := Host.Call.grant (φ := φ) (rowOf := rowOf) (w := w) (bytes account.val) (bytes gid.val) n.val
    have g : Gives (· = ·) r (w.host.grant (bytes account.val) (bytes gid.val) n.val).1 := s.1
    refine ⟨s.2, _, _, _, _, t.tail ?_⟩
    generalize w.host.grant (bytes account.val) (bytes gid.val) n.val = z at c g ⊢
    rcases z with ⟨_ | _, z⟩ <;> cases r <;> first | exact c | exact g.elim
  | install account gid b r y' _ e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).install account gid b) e).2, _, _, _, _, t.tail (.install ..)⟩
  | approveMessage gid ctx msg y' _ len e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).approveMessage gid ctx msg len) e :), _, _, _, _, t.tail (.approveMessage ..)⟩
  | withdrawMessage gid ctx msg y' _ len e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).withdrawMessage gid ctx msg len) e :), _, _, _, _, t.tail (.withdrawMessage ..)⟩
  | approveSet gid set y' _ len e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).approveSet gid set len) e :), _, _, _, _, t.tail (.approveSet ..)⟩
  | withdrawSet gid set y' _ e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).withdrawSet gid set) e :), _, _, _, _, t.tail (.withdrawSet ..)⟩
  | expire account cm y' _ e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).expire account cm) e :), _, _, _, _, t.tail (.expire ..)⟩
  | sweep before y' _ e ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    exact ⟨(History.gave ((HC _ _ k).sweep before) e :), _, _, _, _, t.tail (.sweep _)⟩
  | request account fresh now b r y' h' _ len lb e eh ih =>
    obtain ⟨k, _, _, _, _, t⟩ := ih
    refine ⟨eh ▸ (History.gave ((HC _ _ k).request account fresh now b len lb) e).2, _, _, _, _, t.tail ?_⟩
    rw [Slice.length, ← bytes_length]
    exact .request _ _ _ _ h' eh
theorem rationed_calls : RationedCalls := fun φ C rowOf y w h => by
  obtain ⟨S, H, -, HC, Hn⟩ := hosts_all φ C
  obtain ⟨k, machine, process, limits, keyOf, t⟩ := h.tied HC Hn
  have c := HC _ _ k
  exact ⟨⟨_, _, _, _, t⟩, c.shows.2.1, c.shows.2.2, fun account fresh now b len lb =>
    spec_mono (c.request account fresh now b len lb) fun _ s => s.1, rationed_all.2 φ rowOf machine process limits keyOf w t⟩
end Refine.RimeEarned
