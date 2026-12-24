import MoulinMajority.Proof.Blame.EarlyBase
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {m : CoordRuns G} {w w' : World G} {t : Task G} {h : RoundLog G} {l : List ((Party G → Message G) × View G)}
  {y : (Party G → Message G) × View G} {c : Party G → ℕ} {j : Party G} {σ : Stage G}

theorem Formed.congr {h h' : RoundLog G} (e : h.rounds = h'.rounds) (f : Formed t h y) : Formed t h' y := by
  obtain ⟨l, k, d⟩ := h; obtain ⟨l', k', d'⟩ := h'; cases e; exact f
theorem Formed.parts (f : Formed t h y) : ∃ a, y.2.broadcast = (formReply t false a y.1 y.2.broadcast).broadcast ∧ ∀ i,
    (y.2.priv i).named = ((formReply t false a y.1 y.2.broadcast).priv i).named ∧ (y.2.priv i).spoiled = ((formReply t false a y.1 y.2.broadcast).priv i).spoiled := by
  obtain ⟨a, h1, h2, -⟩ := f
  refine ⟨a, h1, fun i => ?_⟩
  rw [h2]
  by_cases hk : t.slots = 0 <;> simp [hk]
theorem Tied.formed_concat {h h' : RoundLog G}
    (hf : ∀ n x, h.rounds[n]? = .some x → Formed t { h with rounds := h.rounds.take n } x) (e : h'.rounds = h.rounds ++ [y])
    (f : Formed t h y) : ∀ n x, h'.rounds[n]? = .some x → Formed t { h' with rounds := h'.rounds.take n } x := by
  intro n x hx
  have hn : n < h.rounds.length + 1 := by simpa [e] using (List.getElem?_eq_some_iff.1 hx).1
  rw [e] at hx
  rcases Nat.lt_or_ge n h.rounds.length with hn' | hn'
  · rw [List.getElem?_append_left hn'] at hx
    exact (hf n x hx).congr (by simp [e, List.take_append_of_le_length hn'.le])
  · obtain rfl : n = h.rounds.length := by omega
    rw [List.getElem?_concat_length] at hx
    cases hx
    exact f.congr (by simp [e])

theorem sentAt_entry (P : Plan) (i : Party G) (n : ℕ) (σ : Stage G) (o : PartyState G) (j : Party G) :
    ((P.sentAt t i n σ).body o).entry j = ((P.sentAt t i n σ).body o).entry i := by
  cases σ <;> simp only [Plan.sentAt, listSent] <;> first | rfl | (split_ifs <;> rfl)
theorem sentAt_echo_old {P : Plan} {γ} (ok : t.Ok) (hn : t.receivers = ∅) (e : P.stage t γ = some (.inl σ)) (i : Party G) (n : ℕ) :
    (P.sentAt t i n σ).echo ⊆ t.parties := by
  cases σ with
  | lock echo κ => rw [Plan.sentAt, stage_lock_echo ok e, hn, union_empty]
  | _ => simp [Plan.sentAt, listSent]
theorem Task.Batch.new (hb : t.Batch) : t.receivers = ∅ := by obtain ⟨-, S, key, K, rfl⟩ := hb; rfl
theorem Task.Batch.tries (hb : t.Batch) : t.attempts ≠ 0 := by
  obtain ⟨ok, S, key, ⟨K, k, w⟩, rfl⟩ := hb
  have := ok.2.2.2.1
  change K ≠ 0
  omega

theorem digest_gots (e : h.rounds = l ++ [y]) : (h.digest t).gots = h.gots.dropLast ∧ (h.digest t).past.length = l.length ∧
    h.gots = (h.digest t).gots ++ [(y.2.broadcast, y.2.broadcast.list)] ∧ h.last = y.2 := by
  simp [RoundLog.digest, Transcript.gots, RoundLog.gots, RoundLog.last, e]
theorem upto_self (d : Transcript G) : d.upto d.past.length = d := by simp [Transcript.upto]
theorem Waits.run (hpk : t.slots = 0) (hw : w.Sane Task.plan) (e : h.rounds = l ++ [y]) {c : ℕ} (h₀ : Waits t h c j m w) :
    ∃ a σ k, w.runs[c]? = some a ∧ a.party = j ∧ a.transcript = h.digest t ∧ t.plan.stage t h.gots.dropLast = some (.inl σ) ∧
      a.wait = some k ∧ (t.plan.party t j).after h.gots.dropLast = .send (t.plan.sentAt t j (l.length + 1) σ) k ∧
      a.log.head? = some (t.plan.sentAt t j (l.length + 1) σ, y.1 j) ∧ a.log.length = l.length + 1 ∧
      y.1 j = (t.plan.sentAt t j (l.length + 1) σ).body (w.own a) := by
  obtain ⟨-, a, ha, rfl, hd, hk, hl, -⟩ := h₀
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have f := hw.runs c a ha
  obtain ⟨s, hs⟩ := f.wait k hk
  have hs' := f.sent
  simp only [steps, hd, show (h.digest t).task = t from rfl] at hs hs'
  rw [(digest_gots e).1] at hs hs'
  obtain ⟨σ, h1, h2⟩ := (member_fly hpk).1 ⟨k, hs⟩
  have len : h.gots.dropLast.length = l.length := by simp [RoundLog.gots, e]
  rw [len] at h2
  have a1 := congrArg List.getLast? hs'
  have a2 := congrArg List.getLast? hl
  rw [PartySteps.getLast_sent hs, List.getLast?_map, List.getLast?_reverse] at a1
  rw [e, List.getLast?_map, List.getLast?_map, List.getLast?_reverse, List.getLast?_concat] at a2
  obtain ⟨x, hx, x1⟩ := Option.map_eq_some_iff.1 a1
  rw [hx] at a2
  have x2 : x.2 = y.1 a.party := by simpa using a2
  have a3 := congrArg List.length hl
  have seen := hw.seen a (List.mem_of_getElem? ha) x (List.mem_of_mem_head? hx)
  subst h2
  refine ⟨a, σ, k, ha, rfl, hd, h1, hk, hs, by rw [hx, ← x1, ← x2], by simpa [e] using a3, by rw [← x2, seen, x1]⟩

def TagsStand (t : Task G) (h : RoundLog G) (y : (Party G → Message G) × View G) (c : Party G → ℕ) (echo : Finset (Party G)) (w : World G) : Prop :=
  ∀ i ∈ t.parties \ G.corrupt, c i < w.runs.length ∧ (∀ j, (y.1 i).entry j = (y.1 i).entry i) ∧
    (i ∈ echo → (i, h.digest t, (y.1 i).entry) ∈ w.tags)
theorem TagsStand.grows {echo} (h₀ : TagsStand t h y c echo w) (g : w.Grows w') : TagsStand t h y c echo w' := fun i hi => by
  obtain ⟨h1, h2, h3⟩ := h₀ i hi
  obtain ⟨b, hb, -⟩ := g.runs (c i) _ (List.getElem?_eq_getElem h1)
  exact ⟨(List.getElem?_eq_some_iff.1 hb).1, h2, fun e => g.tags.subset (h3 e)⟩
theorem tied_ready (hk : t.slots = 0) (hw : w.Sane Task.plan) (e : h.rounds = l ++ [y]) (tied : Tied t h c m w)
    (hσ : t.plan.stage t h.gots.dropLast = some (.inl σ)) (i₀ : Party G) :
    TagsStand t h y c (t.plan.sentAt t i₀ (l.length + 1) σ).echo w := fun i hi => by
  obtain ⟨a, σ', k, ha, rfl, hd, h1, -, -, hl, len, hy⟩ := (tied.runs i hi).run hk hw e
  cases hσ.symm.trans h1
  refine ⟨(List.getElem?_eq_some_iff.1 ha).1, fun j => by rw [hy]; exact sentAt_entry .., fun he => ?_⟩
  refine (hw.tags _).2 ⟨a, List.mem_of_getElem? ha, l.length, (t.plan.sentAt t a.party (l.length + 1) σ, y.1 a.party), ?_, ?_, ?_⟩
  · rw [← hl, List.head?_eq_getLast?_reverse, List.getLast?_eq_getElem?, List.length_reverse, len, Nat.add_sub_cancel]
  · rwa [(sentAt_echo a.party _ σ).1] at he
  · rw [hd, ← (digest_gots (t := t) e).2.1, upto_self]

theorem hears_tied (hk : t.slots = 0) (hw : w.Sane Task.plan) (hb : t.Batch) (e : h.rounds = l ++ [y])
    (formed : Formed t { h with rounds := l } y)
    (nonces : l = [] → y.2.broadcast.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) (hj : j ∈ t.parties \ G.corrupt)
    (h₀ : Waits t h (c j) j m w) (hσ : t.plan.stage t h.gots.dropLast = some (.inl σ))
    (ready : TagsStand t h y c (t.plan.sentAt t j (l.length + 1) σ).echo w) :
    w.hears (c j) y.2.broadcast (y.2.priv j) = some (.inr ((t.plan.party t j).after h.gots)) ∨
      ∃ i ∈ t.parties.erase j ∩ G.corrupt, w.hears (c j) y.2.broadcast (y.2.priv j) = some (.inl (.complaint i)) := by
  obtain ⟨a, σ', k, ha, rfl, hd, h1, hk', hs, hl, len, hy⟩ := h₀.run hk hw e
  cases hσ.symm.trans h1
  obtain ⟨act, f1, f2', -⟩ := formed
  have f2 : y.2.priv = (formReply t false act y.1 y.2.broadcast).priv := by rw [f2']; funext i; simp only [hk, if_true]
  have list (i : Party G) (hi : i ∈ t.parties) : y.2.broadcast.list i = (y.1 i).entry i := by rw [f1]; simp [formReply, hi]
  have sub := sentAt_echo_old hb.1 hb.new hσ a.party (l.length + 1)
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
  have sp := sentAt_spread (P := t.plan) (t := t) (i := a.party) (l.length + 1) σ
  have := take_cases (tags := w.tags) (apart := fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) (r := y.2.broadcast) (p := y.2.priv a.party) hk' hl
    (by rw [f2]; exact filter_subset _ _) (by rw [sp]; exact list _ (mem_sdiff.1 hj).1) fun i hi hc => by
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
end MoulinMajority
