import MoulinMajority.Sealed.Identify.Witness.SeatKeep
/-! # The batch up to its load, with what the processes keep -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map)
open MoulinMajority.Sealed.Seen hiding Round Early Late Ready Wave
open MoulinMajority.Sessions (types Mac share)
open MoulinMajority.Witness (L V D own' batchQ nextBody lq)
open Shared.Games Moulin.Proof
variable {G : Setup} {V' : Type} {F : Form G V'} {o : Tables G} {a : Answer G} {z : Request (types G V')} {σ : Bool} {c : Config (layered F)}
  {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G} {key : KeyInfo} {n₀ : ℕ} {T : MoulinMajority.Table G} {r : ℕ → Broadcast G} {N n : ℕ} {β₀ : Bind}
  {i : Party G} {pub : (types G V').Pub} {u : Party G → OutputShares} {q₀ : Party G → PostCommit G (Option ReadyBatch)}
theorem after_tail (t : Task G) (j : Party G) {l l' : List (Broadcast G)} (e : l.tail = l'.tail) (h : l ≠ []) (h' : l' ≠ []) : Witness.after t j l = Witness.after t j l' := by
  rcases l with _ | ⟨x, l⟩
  · exact (h rfl).elim
  rcases l' with _ | ⟨x', l'⟩
  · exact (h' rfl).elim
  cases e; rfl
/-- Each process has passed the commit point with its true state, on replies that give the outputs κ. -/
def Settled (t : Task G) (h : Party G → PartyState G) (κ : PrepResult G) (l : List (Broadcast G)) (c : Config (layered F)) : Prop :=
  ∃ d : Party G → Transcript G, (∀ j, (t.plan.party t j).after (d j).gots = .done κ) ∧ (∀ j, (d j).task = t ∧ (d j).past.reverse.tail = l.tail) ∧ Sure.Lasting.Firms (fun _ => 0) h d (c, [])
theorem commit_settled {x : Dig × (Party G → Word G)} (h : Fair F o K st dec key n₀ T r (n + 1)) (h0 : n ≠ 0) {κ : PrepResult G}
    (done : ∀ j, Witness.after (Seen.whole G key n₀) j (L (Seen.whole G key n₀) T none' r (n + 1)) = .done κ)
    (hu : ∀ j, u j = update (κ.out j (own' (Seen.whole G key n₀) T none' j) + Pi.single .pad (padOver j univ (own' (Seen.whole G key n₀) T none' j).streams .online)) .key
      ((share (st j).1 (Seen.whole G key n₀) j).getD 0)) (hq : ∀ j, q₀ j = batchQ (Seen.whole G key n₀) key (D (Seen.whole G key n₀) T none' r (n + 1)) κ.revealed j)
    (b : Before o K st dec key n₀ T r n pub c x) : ∃ x' c', ran o (relay F dec (Seen.whole G key n₀) false (r n) x) c = (x', c') ∧
      After o K st dec key n₀ u q₀ 0 (n + 1) pub c' x' ∧ Settled (Seen.whole G key n₀) (own' (Seen.whole G key n₀) T none') κ (L (Seen.whole G key n₀) T none' r (n + 1)) c' := by
  obtain ⟨x', c', e', af⟩ := commit_round (κ := fun _ => κ) h h0 done hu hq b
  refine ⟨x', c', e', af, ?_⟩
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => Witness.batchQ_fly (Seen.whole G key n₀) key (D (Seen.whole G key n₀) T none' r (n + 1)) κ.revealed j
  have e₀ (j) : lq (ora o) (Seen.whole G key n₀) univ u q₀ 0 j = .send (s j) (k j) := by simp only [lq, Witness.lateAt, hq, e]; rfl
  choose a' hi ht tl len ow ph z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.honest h.dith h.calm h.bare h0 (by omega) (sa i).2 th'
  have word (i th') : (a' i th').transcript.reply 4 = (D (Seen.whole G key n₀) T none' r (n + 1)).reply 4 := by
    have (l : List (Broadcast G)) : l.getD 3 {} = l.tail.getD 2 {} := by cases l <;> rfl
    simp only [Transcript.reply, D, List.reverse_reverse]; rw [this, this, tl]
  obtain ⟨th', w', c'', b', r', -, at'', st', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (Seen.bodyOf (lq (ora o) (Seen.whole G key n₀) univ u q₀ 0 i) (u i)))
    (y' := fun th' => tagsAt o K th' (fun j => Seen.echoOf (lq (ora o) (Seen.whole G key n₀) univ u q₀ 0 j)) fun j => Seen.bodyOf (lq (ora o) (Seen.whole G key n₀) univ u q₀ 0 j) (u j))
    (m := fun th' i => ⟨some (a' i th'), update (a i).memory.phases 0 (some ⟨i, (a' i th').transcript, u i, [(s i, (s i).body (u i))], some (k i), none⟩)⟩)
    (fun th' i => ((z i th').2 _ (done i)).trans (commit_step h.keyed (ht i th') (w := u i)
      (E := fun j => Seen.echoOf (lq (ora o) (Seen.whole G key n₀) univ u q₀ 0 j)) (b := fun j => Seen.bodyOf (lq (ora o) (Seen.whole G key n₀) univ u q₀ 0 j) (u j))
      (by rw [hu, ow]) (by rw [word]; exact e i) (by simp only [e₀, Seen.echoOf]) (by simp only [e₀, Seen.bodyOf])))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by
      have : Each Narrow (PartySteps.send (s i) (k i)) := e i ▸ Each.bind (h.load i _ _) fun _ => trivial
      simp only [e₀, Seen.bodyOf]; exact this.1 _⟩)
  obtain rfl : c' = c'' := congrArg Prod.snd (e'.symm.trans r')
  refine ⟨fun j => (a' j th').transcript, fun j => ?_, fun j => ⟨ht j th', tl j th'⟩, fun j => ⟨b' j, (at''.state j).2.2, ?_⟩⟩
  · refine Eq.trans (after_tail _ j (tl j th') (fun v => ?_) fun v => ?_) (done j)
    · have := congrArg List.length v; rw [List.length_reverse, len] at this; cases this
    · have := congrArg List.length v; rw [Witness.L_length] at this; cases this
  · rw [(st' j).2.1]; exact ⟨⟨_, rfl, ow j th', rfl⟩, by simp⟩
attribute [local irreducible] Goes Plan.engine
theorem early_settled (hm : a.mute = ∅) (f : Fair F o K st dec key n₀ T r (N + 1)) (J : Judge o key n₀ T r β₀) {κ : PrepResult G}
    (done : ∀ j, Witness.after (Seen.whole G key n₀) j (L (Seen.whole G key n₀) T none' r (N + 1)) = .done κ)
    (hu : ∀ j, u j = update (κ.out j (own' (Seen.whole G key n₀) T none' j) + Pi.single .pad (padOver j univ (own' (Seen.whole G key n₀) T none' j).streams .online)) .key
      ((share (st j).1 (Seen.whole G key n₀) j).getD 0)) (hq : ∀ j, q₀ j = batchQ (Seen.whole G key n₀) key (D (Seen.whole G key n₀) T none' r (N + 1)) κ.revealed j) :
    ∀ (k n : ℕ) {c' : Config (layered F)} {th w}, n + k = N → n ≠ 0 → Before o K st dec key n₀ T r n pub c' (th, w) →
      ∃ cN xf cf, After o K st dec key n₀ u q₀ 0 (N + 1) pub cf xf ∧ Settled (Seen.whole G key n₀) (own' (Seen.whole G key n₀) T none') κ (L (Seen.whole G key n₀) T none' r (N + 1)) cf ∧
      ∀ c (h : Record G) x H, h.th = th → Noted key n₀ T r β₀ n h → ran o (toAll F 0 x) c = (w, c') →
      (n = 1 → ∀ j, ∃ v, w j = .deal (Seen.bodies G key n₀ T r 1 j) ((places (Seen.whole G key n₀) j).map fun _ => β₀) v ∧ v.length = (partners (Seen.whole G key n₀) j).length) →
      ∃ res, (∃ h₂ x₂, res = .inr (κ, h₂, x₂) ∧ Noted key n₀ T r β₀ (N + 1) h₂ ∧ h₂.th = xf.1 ∧ ran o (toAll F 0 x₂) cN = (xf.2, cf)) ∧
        Ends o a z (early (fun _ _ _ m => some (dec m)) (Seen.whole G key n₀) key (fun _ => 0) (Witness.after (Seen.whole G key n₀) i (L (Seen.whole G key n₀) T none' r n)) h x) H σ c res σ cN
  | 0, n, c', th, w, e, h0, b => by
    obtain rfl : n = N := e
    obtain ⟨x', c'', e', af, se⟩ := commit_settled f h0 done hu hq b
    obtain ⟨s, k, fl, -⟩ := f.calm.fly n (by omega) i (mem_univ _)
    obtain ⟨-, _, _, -, ca⟩ := b
    refine ⟨c', x', c'', af, se, fun c h x H et nt run deal => ?_⟩
    subst et
    obtain ⟨x₂, r₂, go⟩ := early_step (a := a) (z := z) (H := H) (σ := σ) (σ' := σ) (cf := c') f.honest hm f.dith J h0 nt ca run deal fl e'
    rw [fl]
    exact go _ fun H' h' _ nt' t' => ⟨_, ⟨h', x₂, rfl, nt', t', r₂⟩, by rw [done, early]; exact .pure _⟩
  | k + 1, n, c', th, w, e, h0, b => by
    obtain ⟨x', c'', e', b'⟩ := before_step f h0 (by omega) b
    obtain ⟨s, k', fl, -⟩ := f.calm.fly n (by omega) i (mem_univ _)
    obtain ⟨-, _, _, -, ca⟩ := b
    obtain ⟨cN, xf, cf, af, se, ih⟩ := early_settled hm f J done hu hq k (n + 1) (th := x'.1) (w := x'.2) (by omega) (Nat.succ_ne_zero _) b'
    refine ⟨cN, xf, cf, af, se, fun c h x H et nt run deal => ?_⟩
    subst et
    obtain ⟨x₂, r₂, go⟩ := early_step (a := a) (z := z) (H := H) (σ := σ) (σ' := σ) (cf := cN) f.honest hm f.dith J h0 nt ca run deal fl e'
    rw [fl]
    exact go _ fun H' h' _ nt' t' => ih c' h' x₂ H' t' nt' r₂ fun u => absurd u (by omega)
end MoulinMajority.Sealed.Identify
