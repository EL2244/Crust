import MoulinHelped.Proof.Fast.CallLateBrief
import MoulinHelped.Proof.Fast.CallLateTake
import MoulinHelped.Proof.GateDoor
open MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Gate.Help.CallGate
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Road.Help.CallWire
open MoulinHelped.Fast.CallWire (ShortAt keepersL keepersL_old brief_moves brief_none short_first)
variable {G : Setup} {k : Kit G} {g : Fix'} {z : St G} {m : CoordRuns G} {l : Link G} {K : Party G → Party G → ℕ} {j : Party G}

variable (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
theorem door_brief {o : Party G → OutputShares} {c : Party G → ℕ} {pool : ReadyBatch} {ts : List ℕ} {msg : Bytes} (b : Batch l.task) (live : l.live = 0)
    (few : ∀ τ ∈ ts, τ < 32) (up : ts.Pairwise (· < ·)) (hts : ∀ τ ∈ ts, pool.image τ ≠ none)
    (rest : ∀ j ∈ l.task.parties \ G.corrupt, c j ∈ m.1 ∧ Primed l K j (o j) (c j) pool z) :
    Gives k g (gather (keepersL (shortLink g l ts msg)) {} true fun j => .sign (c j) (encode [l.sid, counted ts, msg, le 1 1])) m z
      fun y m' z' => Le m m' ∧ Good k g z' ∧ Grown g z z' ∧
        (∀ j ∈ l.task.parties \ G.corrupt, j ∉ l.task.signers → Primed l K j (o j) (c j) (pool.left ts) z') ∧
        ∃ said, Heard (keepersL (shortLink g l ts msg)).task true y.1 said m' ∧ ∀ j ∈ l.task.signers \ G.corrupt, ((said j).isSome → y.2 j ∈ m'.1) ∧
          (said j = none ∨ z.1.links.length ≤ y.2 j ∧ WentShort g (shortLink g l ts msg) K j (y.2 j) (fastSigning l.task j pool ts msg) (said j) z' ∧
            Primed l K j (o j) (c j) (pool.left ts) z') := by
  have bt : Batch (shortLink g l ts msg).task := b
  have hk {j} (hj : j ∈ (keepersL (shortLink g l ts msg)).task.parties \ G.corrupt) : j ∈ l.task.signers \ G.corrupt :=
    mem_sdiff.2 ⟨(keepersL_old bt).1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have hk' {j} (hj : j ∈ l.task.signers \ G.corrupt) : j ∈ (keepersL (shortLink g l ts msg)).task.parties \ G.corrupt :=
    mem_sdiff.2 ⟨(keepersL_old bt).2 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have ho {j} (hj : j ∈ l.task.signers \ G.corrupt) : j ∈ l.task.parties \ G.corrupt := mem_sdiff.2 ⟨l.task.keepers_old (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have : Nonempty (Link G) := ⟨l⟩
  choose! L hL using fun j (hj : j ∈ l.task.parties \ G.corrupt) => (rest j hj).2.link
  have apart := seats_apart (H := l.task.parties \ G.corrupt) (fun j hj => ⟨(hL j hj).1, (hL j hj).2⟩)
  refine (gather_rule (l := keepersL (shortLink g l ts msg)) (x := fun j => .sign (c j) (encode [l.sid, counted ts, msg, le 1 1]))
    F ok law hz true (fun j => [c j]) (fun _ => True) (fun j z => Primed l K j (o j) (c j) pool z)
    (fun j w e z' => w = none ∨ w.isSome ∧ z.1.links.length ≤ e ∧ WentShort g (shortLink g l ts msg) K j e (fastSigning l.task j pool ts msg) w z' ∧
      Primed l K j (o j) (c j) (pool.left ts) z')
    (fun j hj => ⟨fun e he => ?_, fun e he => by simpa [Holds, eq_comm] using he,
      fun j' hj' ne => apart j (ho (hk hj)) j' (ho (hk hj')) ne⟩)
    (fun j _ => primed_keeps) (fun j _ w e z₁ z₂ a a' sp h => ?_)
    (fun j hj z₁ w z₂ g₁ _ gr₁ _ _ pre mk => ⟨trivial, ?_⟩) (fun _ _ _ _ => .inl rfl) trivial fun j hj => (rest j (ho (hk hj))).2).mono
    fun y m' z' ⟨le, g', gr, sp, said, hd, hp⟩ => ⟨le, g', gr, fun j hj hn => ?_, said, hd, fun j hj =>
      ⟨(hp j (hk' hj)).2 rfl, (hp j (hk' hj)).1.elim (fun u => .inl u.1) fun u => u.imp id fun u => u.2⟩⟩
  · rw [List.mem_singleton.1 he]; exact ⟨(rest j (ho (hk hj))).1, (List.getElem?_eq_some_iff.1 (hL j (ho (hk hj))).1).1⟩
  · refine h.imp_right fun h => ⟨h.1, h.2.1, wentShort_keeps _ _ a a' (fun e' he' => sp e' ?_) h.2.2.1,
      primed_keeps _ _ a a' (fun e' he' => sp e' ?_) h.2.2.2⟩
    all_goals simp_all
  · have mk' {l' : Link G} (s3 : l'.sid = l.sid) : Makes k g (.sign (c j) (encode [l'.sid, counted ts, msg, le 1 1])) z₁ w z₂ := s3 ▸ mk
    rcases pre with ⟨q, hq, l', e, h1, _, s2, s3, _, s5, h3⟩ | ⟨-, o₀, l', e, h1, _, s2, s3, _, s5, h3⟩
    swap
    · rcases F.waved G k g ok law _ _ _ _ l' e ts msg true g₁ h1 (s2 ▸ b) s5 few up (mk' s3) with u | ⟨x, u1, -⟩
      · exact ⟨.inl u.1, fun _ s => by simp [u.1] at s⟩
      · obtain ⟨v, u1⟩ := (show ∃ v, Keep.Moves g (.fastSign e ts msg v) _ _ _ from u1)
        exact (h3.elim (brief_none · u1) fun v => brief_none v.2 u1).elim
    rcases F.waved G k g ok law _ _ _ _ l' e ts msg true g₁ h1 (s2 ▸ b) s5 few up (mk' s3) with u | ⟨x, u1, u2, u3, u4⟩
    · exact ⟨.inl u.1, fun _ s => by simp [u.1] at s⟩
    obtain ⟨v, u1⟩ := (show ∃ v, Keep.Moves g (.fastSign e ts msg v) _ _ _ from u1)
    obtain ⟨h2, h3⟩ := h3.resolve_left (brief_none · u1)
    obtain ⟨v1, -, v3⟩ := brief_moves h3 u1
    rw [Name.shortCovers _ _ _ _ _ _ _ hq hts] at v3
    obtain ⟨-, p, -, rfl⟩ := id u4
    refine ⟨.inr ⟨rfl, gr₁.links, ⟨_, _, _, ?_, u4, v3, fun f p' e' => ?_⟩, .inl ⟨_, hq.left ts, idle_of ⟨l', e, u3, h2, v1⟩⟩⟩, fun _ _ => by omega⟩
    · exact ⟨⟨h2.like.t, h2.like.parts, h2.like.rid, rfl, h2.like.nu, h2.like.audited, h2.like.n,
        h2.like.n, rfl, rfl⟩, h2.seat, h2.keys, rfl⟩
    · rw [short_first e']; exact live.symm
  · have h₀ : Primed l K j (o j) (c j) (pool.left ts) z :=
      (rest j hj).2.imp (fun ⟨q, hq, u⟩ => ⟨q, Name.Pool.Covers.of_left hq ts, u⟩) id
    refine primed_keeps _ _ hz gr (fun e he => ?_) h₀
    rw [List.mem_singleton.1 he]
    refine sp (c j) (rest j hj).1 fun j' hj' u => ?_
    have ne : j' ≠ j := fun e => hn (e ▸ (mem_sdiff.1 (hk hj')).1)
    exact apart j hj j' (ho (hk hj')) ne (c j') (List.mem_singleton_self _) (by simpa [Holds] using u)
end MoulinHelped.ByteBlame.Road.Gate.Help.CallGate
