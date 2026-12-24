import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFeedAfter
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreInner
import MoulinHelped.Sealed.OnBytes.Proof.CoreFeed
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinHelped.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne scriptOf script lockAt Heard' echoIn echoAt)
section
variable {g : Fix G} {K : Keys G}
theorem fd_batch (b : isBatch o.t) : runAt W g K o H = batchAt (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H) := by
  obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases b | exact (b rfl).elim
theorem fd_key (b : ¬ isBatch o.t) : runAt W g K o H = ((keyRun g o (streams g K o) H).1, (keyRun g o (streams g K o) H).2.1) := by
  obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases b | exact (b rfl).elim
theorem fd_wrote (b : ¬ isBatch o.t) : wrote g K o H = (keyRun g o (streams g K o) H).2.2 := by
  obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases b | exact (b rfl).elim
theorem fd_dry (b : isBatch o.t) : wrote g K o H = none := by
  obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases b | exact (b rfl).elim
theorem fd_goes (b : ¬ isBatch o.t) : Sent W g K o H ↔ Goes g o (streams g K o) H := by rw [Sent, fd_key b]; rfl
theorem fd_sent (b : isBatch o.t) : Sent W g K o H ↔ OnBytes.Core.Sent (formOf W) (narrow g) (keysOf g K o.x.i o.ring) o.recs o.t o.x (flat H) := by
  rw [Sent, fd_batch b]; rfl
theorem fd_admits (ok : o.t.Ok) (b : isBatch o.t) (u : o.x.i ∈ everyone o.t) : Admits o.x.i (mine o.recs o.x.i) o.t := by
  obtain ⟨t, x, κ, sh, su⟩ := o
  cases t with
  | batch S key K => exact ⟨ok, rfl, by simpa [everyone, Task.receivers] using u, by
      have : x.i ∈ (Task.batch S key K : Task G).parties := by simpa [everyone, Task.receivers] using u
      simp [share, State.share, mine, Origin.recs, keyIn, this]⟩
  | _ => cases b
theorem fd_fst : (flat H).map Prod.fst = H.map (·.1) := by simp [flat]
theorem fd_length : (flat H).length = H.length := List.length_map _
/-- The transcript and the stage follow from the task and the common parts. -/
theorem fd_script {o' H'} (ok : o.t.Ok) (u : o.x.i ∈ everyone o.t) (u' : o'.x.i ∈ everyone o'.t) (et : o'.t = o.t) (e : H'.map (·.1) = H.map (·.1))
    (s : Sent W g K o H) (s' : Sent W g K o' H') : scriptOf (runAt W g K o' H').2 = scriptOf (runAt W g K o H).2 ∧
      (((runAt W g K o' H').2.phases 0).isSome ↔ ((runAt W g K o H).2.phases 0).isSome) := by
  have len : H'.length = H.length := by simpa using congrArg List.length e
  by_cases b : isBatch o.t
  · have one {o : Origin G} {H} (ok : o.t.Ok) (b : isBatch o.t) (u : o.x.i ∈ everyone o.t) (s : Sent W g K o H) :
        scriptOf (runAt W g K o H).2 = some (script o.t (H.map (·.1))) ∧ (((runAt W g K o H).2.phases 0).isSome ↔ lockAt o.t < H.length + 1) := by
      have ad := fd_admits ok b u
      have s := (fd_sent b).1 s
      rw [fd_batch b, ← fd_fst, ← fd_length]
      refine ⟨?_, (s.stage ad).1⟩
      rcases s.cases ad with ⟨len, p, a, s, k, ba, tr, -⟩ | ⟨-, -, -, c, s, k, p, tr, -⟩
      · simp only [scriptOf, p, ba, tr, script, List.length_map, if_pos len]
      · simp only [scriptOf, p, tr]
    obtain ⟨p, q⟩ := one ok b u s
    obtain ⟨p', q'⟩ := one (et ▸ ok) (et ▸ b) u' s'
    rw [p, p', q, q', et, e, len]; exact ⟨rfl, .rfl⟩
  · have b' : ¬ isBatch o'.t := et ▸ b
    rw [fd_goes b] at s; rw [fd_goes b'] at s'
    rw [fd_key b, fd_key b']
    refine ⟨(key_script b ok u et (et ▸ u') e s s').1, ?_⟩
    rw [(s.stage b ok u).1, (s'.stage b' (et ▸ ok) u').1, et, len]
theorem mates_symm {t : Task G} (ok : t.Ok) {a b : Party G} (ha : a ∈ everyone t) (h : b ∈ mates a t) : a ∈ mates b t ∧ b ∈ (everyone t).erase a := by
  cases t with
  | batch => cases h
  | keygen ρ =>
    simp only [mates, everyone, Task.receivers, union_empty, mem_erase] at *
    exact ⟨⟨h.1.symm, ha⟩, h⟩
  | reshare S key ρ =>
    have dj (c : Party G) (p : c ∈ (Task.reshare S key ρ : Task G).parties) (q : c ∈ (Task.reshare S key ρ : Task G).receivers) : False :=
      ok.2.2.2.1 ((mem_filter.1 q).2.symm.trans (mem_filter.1 (ok.1 p)).2)
    simp only [mates] at h ⊢
    split_ifs at h with c
    · refine ⟨?_, h⟩
      split_ifs with c'
      exacts [mem_erase.2 ⟨(mem_erase.1 h).1.symm, ha⟩, c]
    · have ne : b ≠ a := fun e => c (e ▸ h)
      exact ⟨by rw [if_pos h]; exact mem_erase.2 ⟨ne.symm, ha⟩, mem_erase.2 ⟨ne, mem_union_right _ h⟩⟩
theorem pairOf_eq {a b c d : Party G} (h : pairOf a b = pairOf c d) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  simp only [pairOf, Prod.mk.injEq, min_def, max_def] at h
  split_ifs at h <;> simp_all
end
namespace Both
theorem At.seated (a : w.At j o v H) : Seated o := ⟨a.2.2.1, a.mem, a.1.symm ▸ a.2.1⟩
/-- The name of a new key holds the ciphertext that its holder sent. -/
theorem At.hint (a : w.At j o v H) (kb : ¬ isBatch o.t) {k} (hk : k ∉ G.corrupt) (mk : k ∈ mates j o.t) : w.s.Hint k j (o.ring k) o.x.rid := by
  obtain ⟨rfl, -, -, -, ⟨κ, -, t⟩, -⟩ := a.root
  generalize e : o.x.th = u at t
  generalize e' : ([] : Path G) = P at t
  cases t with
  | batch _ _ b => exact (kb (isBatch_iff.trans b)).elim
  | @key nonces list cts sent _ y _ b c d _ _ s r =>
    refine ⟨o.t, nonces, d, .inr ⟨_, by rw [r, ringAfter_mem mk hk]; rfl, o.x.s, b.1 ▸ c, W.keyIn (listing o.t y k) k, ?_⟩⟩
    have := s.2 k mk
    rw [b.2]
    unfold Handle.from; split_ifs <;> exact this
  | next => cases e'
theorem share_game (st : w.Stores) (a : w.At j o v H) (mp : j ∈ o.t.parties) (nk : ¬ o.t matches .keygen _) : w.z.2.share o.t j = some o.share := by
  obtain ⟨-, hj, ok, -, ⟨κ, hd, -⟩, -⟩ := a
  have go (key : KeyInfo) (e : keyIn o.t = some key) (mem : j ∈ G.members key.committee) :
      (w.z.2.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) = some o.share := by
    obtain ⟨z, mz, -⟩ := heldIn_mem hd mp e
    obtain ⟨p, q⟩ := st.game j hj _ mz
    obtain ⟨x, mx⟩ := p j (mem_sdiff.2 ⟨mem, hj⟩)
    rcases c : w.z.2.stored.find? fun y => y.1 = j ∧ y.2.1 = key with _ | y
    · exact absurd (by simp) (List.find?_eq_none.1 c _ mx)
    · obtain ⟨e₁, e₂⟩ : y.1 = j ∧ y.2.1 = key := by simpa using List.find?_some c
      rw [c]; exact congrArg some (q y.2.2 (by rw [← e₁, ← e₂]; exact List.mem_of_find?_eq_some c))
  obtain ⟨t, x, κ', sh, su⟩ := o
  cases t with
  | keygen => exact (nk rfl).elim
  | batch S key K => exact (if_pos mp).trans (go key rfl (ok.1 mp))
  | reshare S key ρ => exact (if_pos mp).trans (go key rfl (ok.1 mp))
/-- A party that gave its tags on v has an origin there. -/
theorem Half.met (h : w.Half m v i E) {u k κ} (mt : w.B.Met .view u k j κ) : ∃ o' e H', w.At k o' u (e :: H') ∧ w.Passed k o' (e :: H') ∧ o'.ring j = κ := by
  obtain ⟨f', e, r⟩ := mt
  obtain ⟨o', r', H', a', ps, -, -, -, -, fl, -⟩ := h.view u k f' e
  exact ⟨o', _, H', a', ps, fl.2.2 ▸ r⟩
/-- At depth 2 of a key run, all names of a party whose key is out are true. -/
theorem Half.sure (h : w.Half m v i E) {e} (a : w.At j o v [e]) (kb : ¬ isBatch o.t) (op : w.B.Out .view v (tagging o.t 2) j o.ring) :
    ∀ k ∉ G.corrupt, o.sure k = true := fun k hk => by
  by_contra n
  have fl := a.2.2.2.2.2 k
  rw [if_neg (by simp [kb, hk]), if_neg n, a.1] at fl
  obtain ⟨i', j', o', a', -, -, eq, no⟩ := h.names.offs _ fl.1
  obtain ⟨er, ep, eh⟩ : o.x.rid = o'.x.rid ∧ pairOf j k = pairOf i' j' ∧ o.ring k = o'.ring j' := by simpa using eq
  refine no h.apart.2 ?_
  rw [← er, ← eh]
  have et := (At.rid h.apart.1 a a' er).1
  obtain ⟨nonces, -, -, rec, -⟩ := a.named
  by_cases mk : k ∈ mates j o.t
  · rcases pairOf_eq ep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨sy, me⟩ := mates_symm a.2.2.1 a.2.2.2.1 mk
      obtain ⟨o₂, e₂, H₂, a₂, -, rg⟩ := h.met (op k (mem_sdiff.2 ⟨tagging_early kb (n := 2) (by omega) ▸ me, hk⟩))
      obtain ⟨t₂, r₂, -⟩ := At.across h.apart.1 a a₂
      rw [← rg, r₂]; exact a₂.hint (t₂ ▸ kb) a.2.1 (t₂ ▸ sy)
    · exact a.hint kb hk mk
  · rcases pairOf_eq ep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨o.t, nonces, rec, .inl mk⟩
    · exact ⟨o.t, nonces, rec, .inl fun c => mk (mates_symm a.2.2.1 (et ▸ a'.2.2.2.1) c).1⟩
theorem Half.all (h : w.Half m v i E) {k u} (a : w.At j o u H) (f : (w.B.failed.lookup (o.x.rid, k)).isSome) :
    (w.B.failed.lookup (o.x.rid, j)).isSome := by
  obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨o', a', bt, er, -, wh⟩ := h.failed _ _ _ e
  have et := (At.rid h.apart.1 a' a er).1
  have ev (o : Origin G) (b : isBatch o.t) : everyone o.t = o.t.parties := by
    obtain ⟨t, _⟩ := o
    cases t <;> first | exact union_empty _ | cases b
  obtain ⟨f', e', -⟩ := wh k (mem_sdiff.2 ⟨ev o' bt ▸ a'.2.2.2.1, a'.2.1⟩)
  obtain ⟨o'', v', H', a'', -, er', -, -, -, -, -, -, -, -, all⟩ := h.fail _ _ _ e'
  have et' := (At.rid h.apart.1 a'' a er').1
  rw [et'] at all
  rw [et] at wh
  exact all wh j (mem_sdiff.2 ⟨ev o (et ▸ bt) ▸ a.2.2.2.1, a.2.1⟩)
theorem Half.heard (h : w.Half m v i E) {e root v'} (a : w.At j o v' (e :: H)) (ps : w.Passed j o (e :: H))
    (sn₁ : ¬ isBatch o.t → w.Sent o (e :: H) ∧ w.B.Out .view v' (tagging o.t (H.length + 2)) j o.ring ∧ v' = v) (nf : w.B.failed.lookup (o.x.rid, j) = none)
    (rt : w.B.roots.lookup o.x.rid = some (o.t, root)) : Heard' w.z (firstOf root o.x.rid) (w.A o (gist o.t H)).2 o.x.i e.1 e.2.1 := by
  have A := h.apart.1
  obtain ⟨tu, -, -⟩ := a.tail
  obtain ⟨-, -, sn, -, p⟩ := ps e H rfl
  intro y my
  obtain ⟨p₁, p₂⟩ := p y ((sn.gist a.2.2.1 a.mem).2.2.2.2 ▸ my)
  rw [a.1]
  refine ⟨p₁, fun k mk hk => ?_⟩
  have md := p₂ k mk hk
  have sd := h.tags.said _ _ _ _ _ md
  rw [OnBytes.Core.back_said] at sd
  obtain ⟨b, s, eb⟩ : ∃ b, w.Spoke (before o (e :: H)) k b ∧ (if y.2.2.1 then e.2.1 false else e.1.list) k = b.entry j := by
    refine sd.elim id fun ⟨o', x, a', kb', gv, e0⟩ => ?_
    obtain ⟨et, -, -, -, len, -⟩ := At.across A tu a'
    have kb : ¬ isBatch o.t := et ▸ kb'
    obtain ⟨-, op, rfl⟩ := sn₁ kb
    have mk' : k ∈ (tagging o.t (H.length + 2)).erase j \ G.corrupt := by
      rw [tagging_early kb (by simp at len; omega), et]
      exact mem_sdiff.2 ⟨mem_erase.2 ⟨(mem_erase.1 mk).1, a'.2.2.2.1⟩, hk⟩
    obtain ⟨o₂, e₂, H₂, a₂, ps₂, -⟩ := h.met (op k mk')
    obtain ⟨-, -, -, -, -, bf⟩ := At.across A a a₂
    obtain ⟨-, -, -, op₂, -⟩ := ps₂ _ _ rfl
    have a₃ := a₂.tail.1
    rw [← bf] at op₂ a₃
    obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a' a₃
    obtain ⟨f', ef⟩ := Option.isSome_iff_exists.1 gv
    obtain ⟨o₄, r₄, H₄, a₄, -, -, sn₄, -, -, -, -, -, -, -, -, -, -, -, -, -, q, -⟩ := h.view _ k f' ef
    obtain ⟨rfl, eH⟩ := At.same A h.static.seen a' a₄
    have sn₅ := Core.Says.sent kb' sn₄
    rw [← eH] at q sn₅
    refine ⟨_, (q (op₂.resolve_left nofun).2 fun c => ?_).1, ?_⟩
    · have a₅ : w.At k o' v' [x] := by rw [← c.1]; exact a'
      have := (At.across A a a₅).2.2.2.2.1
      simp only [List.length_cons, List.length_nil] at this len; omega
    · rw [e0, Both.word, (word_key kb').1, msgAt, fd_key kb', (((fd_goes kb').1 sn₅).stage kb' a'.2.2.1 a'.mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl |>.2.1]; rfl
  rcases h.tags.true _ _ _ s with ⟨o', H', a', -, sn', eb', tg⟩ | ⟨v₀, o', th, H', _, ts, msg, X, bg, -, ld, -⟩
  swap; · exact (tu.ne_led A bg.hash ld).elim
  replace sn' : w.Sent o' H' := sn'.resolve_right fun rd => by
    have := (h.tags.echo _ _ _ _ _ md _ _ a').1; rw [echoAt, if_pos (by exact rd)] at this; cases this
  obtain ⟨et, er, -, eH, len, -⟩ := At.across A a' tu
  have dry : w.wrote o' H' = none := by
    by_cases bt : isBatch o'.t
    · exact fd_dry bt
    have kb : ¬ isBatch o.t := et ▸ bt
    have le := (((fd_goes kb).1 (sn₁ kb).1).stage kb a.2.2.1 a.mem).2.2.1
    refine Option.not_isSome_iff_eq_none.1 fun c => ?_
    rw [Both.wrote, fd_wrote bt, (((fd_goes bt).1 sn').stage bt a'.2.2.1 a'.mem).2.2.2.2.2.2.2.2.2.2.2.1, et, len] at c
    simp at le; omega
  obtain ⟨root', rt', tg⟩ := tg (Option.not_isSome_iff_eq_none.1 fun c => by
    have := h.all a (er ▸ c); rw [nf] at this; cases this) (h.tags.echo _ _ _ _ _ md _ _ a').1 dry
  rw [er, et] at rt'; rw [er] at tg
  cases rt.symm.trans rt'
  obtain ⟨s₁, s₂⟩ := fd_script (W := W) (g := w.g) (K := w.K) a.2.2.1 a.mem a'.mem et (by rw [et]; exact gist_commons eH)
    (sn.gist a.2.2.1 a.mem).1 (sn'.gist a'.2.2.1 a'.mem).1
  exact ⟨b, OnBytes.Core.tagAt.across tg s₁ s₂, eb.symm⟩
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
