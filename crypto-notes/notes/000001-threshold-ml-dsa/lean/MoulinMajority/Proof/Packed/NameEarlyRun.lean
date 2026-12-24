import MoulinMajority.Proof.Blame.EarlyTake
import MoulinMajority.Proof.Packed.CallStage
noncomputable section
namespace MoulinMajority.Packed.Name
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {m : CoordRuns G} {w : World G} {t : Task G} {h : RoundLog G} {l : List ((Party G → Message G) × View G)}
  {y : (Party G → Message G) × View G} {c : Party G → ℕ} {j : Party G}

theorem sentAt_entry (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) (o : PartyState G) (j : Party G) :
    ((sentAt t γ i n).body o).entry j = ((sentAt t γ i n).body o).entry i := by
  rcases Nat.lt_or_ge n 18 with h | h
  · interval_cases n <;> rfl
  · rw [sentAt_lock h]; rfl
theorem sentAt_echo_old (γ : ℕ → Broadcast G) {i : Party G} (hi : i ∈ t.parties) (n : ℕ) : (sentAt t γ i n).echo ⊆ t.parties := by
  rw [sentAt_echo]
  split_ifs
  · unfold echo; split_ifs <;> simp [hi]
  · exact empty_subset _
theorem gots_dropLast (e : h.rounds = l ++ [y]) : h.gots.dropLast = heardOf (l.map (·.2.broadcast)) := by
  simp [RoundLog.gots, heardOf, e]
theorem digest_reply (e : h.rounds = l ++ [y]) : (h.digest t).reply = Call.replyOf (l.map (·.2.broadcast)) := by
  funext n; simp [Transcript.reply, Call.replyOf, RoundLog.digest, e]

theorem waits_run (ok : Ok t) (hw : w.Sane Task.plan) (e : h.rounds = l ++ [y]) {c : ℕ} (h₀ : Waits t h c j m w) :
    ∃ a k, w.runs[c]? = some a ∧ a.party = j ∧ a.transcript = h.digest t ∧ l.length < 18 ∧ Goes t (h.digest t).reply l.length ∧
      a.wait = some k ∧ (t.plan.party t j).after h.gots.dropLast = .send (sentAt t (h.digest t).reply j (l.length + 1)) k ∧
      a.log.head? = some (sentAt t (h.digest t).reply j (l.length + 1), y.1 j) ∧ a.log.length = l.length + 1 ∧
      y.1 j = (sentAt t (h.digest t).reply j (l.length + 1)).body (w.own a) := by
  obtain ⟨-, a, ha, rfl, hd, hk, hl, -⟩ := h₀
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have f := hw.runs c a ha
  obtain ⟨s, hs⟩ := f.wait k hk
  have hs' := f.sent
  simp only [steps, hd, show (h.digest t).task = t from rfl] at hs hs'
  rw [(digest_gots e).1] at hs hs'
  have hs₀ := hs
  rw [gots_dropLast e] at hs₀
  obtain ⟨lt, go, rfl⟩ := Call.stage_fly stages ok hs₀
  rw [List.length_map] at lt go hs
  rw [digest_reply e]
  have a1 := congrArg List.getLast? hs'
  have a2 := congrArg List.getLast? hl
  rw [PartySteps.getLast_sent hs, List.getLast?_map, List.getLast?_reverse] at a1
  rw [e, List.getLast?_map, List.getLast?_map, List.getLast?_reverse, List.getLast?_concat] at a2
  obtain ⟨x, hx, x1⟩ := Option.map_eq_some_iff.1 a1
  rw [hx] at a2
  have x2 : x.2 = y.1 a.party := by simpa using a2
  have a3 := congrArg List.length hl
  have seen := hw.seen a (List.mem_of_getElem? ha) x (List.mem_of_mem_head? hx)
  refine ⟨a, k, ha, rfl, hd, lt, go, hk, hs, by rw [hx, ← x1, ← x2], by simpa [e] using a3, by rw [← x2, seen, x1]⟩

theorem tied_ready (ok : Ok t) (hw : w.Sane Task.plan) (e : h.rounds = l ++ [y]) (tied : Tied t h c m w) (i₀ : Party G) :
    TagsStand t h y c (sentAt t (h.digest t).reply i₀ (l.length + 1)).echo w := fun i hi => by
  obtain ⟨a, k, ha, rfl, hd, -, -, -, -, hl, len, hy⟩ := waits_run ok hw e (tied.runs i hi)
  refine ⟨(List.getElem?_eq_some_iff.1 ha).1, fun j => by rw [hy]; exact sentAt_entry .., fun he => ?_⟩
  refine (hw.tags _).2 ⟨a, List.mem_of_getElem? ha, l.length, (sentAt t (h.digest t).reply a.party (l.length + 1), y.1 a.party), ?_, ?_, ?_⟩
  · rw [← hl, List.head?_eq_getLast?_reverse, List.getLast?_eq_getElem?, List.length_reverse, len, Nat.add_sub_cancel]
  · rw [sentAt_echo] at he ⊢
    split_ifs at he ⊢
    · exact mem_echo a.party (mem_sdiff.1 hi).1
    · cases he
  · rw [hd, ← (digest_gots (t := t) e).2.1, upto_self]
theorem hears_tied (ok : Ok t) (hw : w.Sane Task.plan) (hb : t.Batch) (e : h.rounds = l ++ [y])
    (formed : Formed t { h with rounds := l } y)
    (nonces : l = [] → y.2.broadcast.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) (hj : j ∈ t.parties \ G.corrupt)
    (h₀ : Waits t h (c j) j m w) (ready : TagsStand t h y c (sentAt t (h.digest t).reply j (l.length + 1)).echo w) :
    w.hears (c j) y.2.broadcast (y.2.priv j) = some (.inr ((t.plan.party t j).after h.gots)) ∨
      ∃ i ∈ t.parties.erase j ∩ G.corrupt, w.hears (c j) y.2.broadcast (y.2.priv j) = some (.inl (.complaint i)) := by
  obtain ⟨a, k, ha, rfl, hd, lt, -, hk, hs, hl, len, hy⟩ := waits_run ok hw e h₀
  obtain ⟨act, f1, f2⟩ := formed.parts
  have list (i : Party G) (hi : i ∈ t.parties) : y.2.broadcast.list i = (y.1 i).entry i := by rw [f1]; simp [formReply, hi]
  have sub := sentAt_echo_old (t := t) (h.digest t).reply (mem_sdiff.1 hj).1 (l.length + 1)
  have first : ¬ (a.transcript.past.length = 0 ∧ ¬ (y.2.broadcast.nonces a.party = .inl (c a.party) ∧
      ∀ j i, y.2.broadcast.nonces j = .inl i → i < w.runs.length)) := fun ⟨h1, h2⟩ => h2 (by
    rw [hd, (digest_gots e).2.1, List.length_eq_zero_iff] at h1
    rw [nonces h1]
    refine ⟨if_pos hj, fun j i hi => ?_⟩
    dsimp only at hi
    split_ifs at hi with hj'
    cases hi
    exact (ready j hj').1)
  have apart (i : Party G) (hi : i ∉ G.corrupt) : ¬ w.KeysDiffer a i := by
    have none (b : PrepRun G) (hm : b ∈ w.runs) (ht : b.transcript.task = t) (i : Party G) (hi : i ∉ G.corrupt) : b.own.1.named i = none := by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
      by_contra hne
      have := (hw.runs n b hn).early.2.2.2 i hi hne
      obtain ⟨-, S, key, K, rfl⟩ := hb
      simp [ht, Task.receivers] at this
    rintro (h' | ⟨b, hb', h'⟩)
    · exact h' (none a (List.mem_of_getElem? ha) (by rw [hd]; rfl) i hi)
    · exact h' (none b (mate_spec hb').1 ((mate_task hb').trans (by rw [hd]; rfl)) _ (mem_sdiff.1 hj).2)
  have sp := Call.sentAt_spread (t := t) (γ := (h.digest t).reply) (i := a.party) (n := l.length + 1) (by omega)
  have := take_cases (tags := w.tags) (apart := fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) (r := y.2.broadcast) (p := y.2.priv a.party) hk hl
    (by rw [(f2 a.party).2]; exact filter_subset _ _) (by rw [sp]; exact list _ (mem_sdiff.1 hj).1) fun i hi hc => by
      have hi' := mem_sdiff.2 ⟨sub (mem_of_mem_erase hi), hc⟩
      refine ⟨fun h' => apart i hc h'.2, _, (ready i hi').2.2 (mem_of_mem_erase hi), rfl, hd.symm, ?_⟩
      rw [sp]; exact ((ready i hi').2.1 _).trans (list i (mem_sdiff.1 hi').1).symm
  simp only [World.hears, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rcases this with h' | ⟨i, hi, h'⟩
  · left
    rw [h', Option.bind_some, if_neg first, sp, (digest_gots (t := t) e).2.2.1, (digest_gots e).1, PartySteps.after_append, hs]
    exact congrArg _ (congrArg _ (PartySteps.after_nil _).symm)
  · refine .inr ⟨i, inter_subset_inter (erase_subset_erase _ sub) (Subset.refl _) hi, ?_⟩
    rw [h', Option.bind_some, if_neg first]
end MoulinMajority.Packed.Name
