import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreOnlineBegin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j g : Party G} {t : Task G} {x : Sown G} {v₀ v v' th : Dig} {H : Hist G} {a : Phase G} {ts : List ℕ} {msg : Bytes}
  {X : List (Party G → Vals)} {e : Party G → Vals} {y : Message G}

theorem commons_cons {o s} (hd : (phaseAt D o t a ts msg X).2.log.head? = some s) : commons D o t a ts msg (e :: X) = (shape D (phaseAt D o t a ts msg X).2 s.1 e).1 :: commons D o t a ts msg X := by
  rw [commons, hd]; rfl
namespace Both
/-- The tags that i makes on y and v among the parties S. -/
def tagList (D : Form G V) (i : Party G) (v : Dig) (S : Face G) (y : Message G) : List (Party G × Party G × Dig × Tagged) :=
  if i ∈ S.echo then (List.finRange G.n).map fun j => (i, j, v, D.wire.said S i (y.entry j)) else []
/-- Party i has sent y on the hash v of the phase v₀, whose run in the game has taken the entries F. -/
def spoken' (w : Both D) (i : Party G) (v₀ v : Dig) (S : Face G) (y : Message G) (z : GameState G) (F : List (Party G → Vals)) : Both D := { w with
  s := { w.s with made := (tagList D i v S y).reverse ++ w.s.made }
  B := { w.B with said := ((v, i), y) :: w.B.said, made := tagList D i v S y ++ w.B.made }, z := z, fedX := update w.fedX (v₀, i) F }
/-- The entries e agree with the open messages of the honest signers on v. -/
def Took (w : Both D) (t : Task G) (i : Party G) (v : Dig) (X : List (Party G → Vals)) (e : Party G → Vals) : Prop :=
  e = only t.signers e ∧ (X = [] → e = 0) ∧ (X ≠ [] → ∀ k ∈ t.signers \ G.corrupt, ∃ y', w.Spoke v k y' ∧ e k = y'.entry i)
theorem Inv.say (h : w.Inv m) (A : Apart w.s.seen) (b : w.Began i v₀ t x th H a ts msg) {n root z F} {S : Face G} (hn : w.B.phases.lookup (v₀, i) = some n)
    (rt : w.B.roots.lookup x.rid = some (t, root)) (ld : Led w.s.seen v₀ v (w.C t a ts msg X)) (ld' : Led w.s.seen v₀ v' (w.C t a ts msg (e :: X)))
    (sy : (w.P t a ts msg (e :: X)).1.1 = .sent y) (tk : w.Took t i v X e) (hS : ∀ s ∈ (w.P t a ts msg (e :: X)).2.log.head?, s.1.echo = S.echo)
    (f₁ : w.fedX (v₀, i) <:+ F) (f₂ : e :: X <:+ F) (f₃ : ∀ X', X' <:+ F → X' <:+ w.fedX (v₀, i) ∨ X' = e :: X)
    (old : w.B.said.lookup (v', i) = none ∨ w.Spoke v' i y) (mv : Moved none (some n) w.z z) (e₁ : z.1 = w.z.1) (pl : Plain w.z z)
    (len : z.2.runs.length = w.z.2.runs.length) (lt : ∃ c ∈ z.2.runs[n]?, Late (firstReply root x.rid) (w.P t a ts msg F).2 c)
    (tag : i ∈ S.echo → (i, rooted (firstReply root x.rid) (w.P t a ts msg (e :: X)).2.transcript, y.entry) ∈ z.2.tags) :
    (w.spoken' i v₀ v' S y z F).Inv m := by
  obtain ⟨st, sl, rc, tg, ph, rn, pr⟩ := id h
  have o := b.2.2.2.2.2.2
  have bn : w.Begun v₀ i := by rw [Begun, hn]; rfl
  have now : (w.spoken' i v₀ v' S y z F).Spoke v' i y := List.lookup_cons_self
  have skip {c : Dig × Party G} (n : c ≠ (v', i)) : (w.spoken' i v₀ v' S y z F).B.said.lookup c = w.B.said.lookup c := by
    simp only [spoken', List.lookup_cons, beq_false_of_ne n]
  have up {u k y'} (s : w.Spoke u k y') : (w.spoken' i v₀ v' S y z F).Spoke u k y' := by
    by_cases c : (u, k) = (v', i)
    · cases c
      rcases old with n | n
      · cases n.symm.trans s
      · cases n.symm.trans s; exact now
    · exact (skip c).trans s
  have up' {c : Dig × Party G} (s : (w.B.said.lookup c).isSome) : ((w.spoken' i v₀ v' S y z F).B.said.lookup c).isSome :=
    let ⟨y', s⟩ := Option.isSome_iff_exists.1 s; Option.isSome_iff_exists.2 ⟨y', up (u := c.1) (k := c.2) s⟩
  have down {k u th' ts' m'} (o' : (.inl (.opening th' ts' m'), u) ∈ w.s.seen) (s : ((w.spoken' i v₀ v' S y z F).B.said.lookup (u, k)).isSome) :
      (w.B.said.lookup (u, k)).isSome := by
    refine (congrArg _ (skip fun c => ?_)).symm.trans s
    cases c
    have := congrArg List.length (Led.unique A o o' ld' .first).2.2.2.2
    rw [commons_length] at this; cases this
  have made : w.B.made ⊆ (w.spoken' i v₀ v' S y z F).B.made := List.subset_append_right ..
  have mem {k l u f} (c : (k, l, u, f) ∈ tagList D i v' S y) : k = i ∧ u = v' ∧ f = D.wire.said S i (y.entry l) ∧ i ∈ S.echo := by
    unfold tagList at c; split at c
    · obtain ⟨_, -, c⟩ := List.mem_map.1 c; cases c; exact ⟨rfl, rfl, rfl, ‹_›⟩
    · cases c
  have fed {c X'} (u : X' <:+ w.fedX c) : X' <:+ (w.spoken' i v₀ v' S y z F).fedX c := by
    by_cases k : c = (v₀, i)
    · subst k; simp only [spoken', update_self]; exact u.trans f₁
    · simp only [spoken', update_of_ne k]; exact u
  have pass {j t x v H} (u : w.Passed j t x v H) : (w.spoken' i v₀ v' S y z F).Passed j t x v H := fun e H' c =>
    let ⟨p₁, p₂, p₃, p₄⟩ := u e H' c; ⟨p₁, p₂, p₃, fun u c => ⟨(p₄ u c).1, fun y my => ⟨((p₄ u c).2 y my).1, fun k mk hk => made (((p₄ u c).2 y my).2 k mk hk)⟩⟩⟩
  have beg {j v₁ t x th H a ts msg} (u : w.Began j v₁ t x th H a ts msg) : (w.spoken' i v₀ v' S y z F).Began j v₁ t x th H a ts msg := ⟨u.1, pass u.2.1, u.2.2⟩
  have beg' {j v₁ t x th H a ts msg} (s : (w.B.said.lookup (v₁, j)).isSome) (u : (w.spoken' i v₀ v' S y z F).Began j v₁ t x th H a ts msg) :
      w.Began j v₁ t x th H a ts msg := by
    obtain ⟨t', x', H', a', b'⟩ := h.began_at A u.2.2.2.2.2.2 u.1.2.1 s
    obtain ⟨rfl, rfl, rfl⟩ := At.same A b'.1 u.1
    cases b'.2.2.2.2.1.symm.trans u.2.2.2.2.1
    exact b'
  have mir {c p sp mm r₁} (u : w.B.base.lookup c = some p) (mi : Twin w.z r₁ sp p mm) : Twin z r₁ sp p mm := mi.same e₁ fun k hk =>
    mv.late k (ph.loads _ _ _ u hk).1 fun e => (ph.loads _ _ _ u hk).2.1 _ (by cases e; exact hn)
  refine ⟨{ st with
      keep := mv.stored ▸ st.keep
      good := mv.good
      room := ?_
      signed := fun τ mτ S key k ts' m' past e ne' =>
        (pl.2 τ mτ).elim (fun u => st.signed τ u S key k ts' m' past e ne') fun u => (ne' (u ⟨S, key, k, by rw [e]⟩ _ (by rw [e]; rfl))).elim },
    { sl with }, { rc with view := fun u j f hj c => ?_ }, ⟨fun j k u f hj c => ?_, fun c mc => ?_, fun j k u f c => ?_, fun u j y' hj c => ?_, fun j k u f c => ?_,
      fun j t x u H a₁ a₂ a₃ k => List.mem_append_right _ (tg.given j t x u H a₁ a₂ a₃ k)⟩,
    ⟨fun j v₁ t x th H a ts msg b₁ s => ?_, fun v₁ j n' hj u => ?_, ph.apart, fun c p n u l => len ▸ ph.loads c p n u l, fun c n u => len ▸ ph.below c n u⟩,
    { rn with base := fun rid j p hj u => ?_, roots := fun rid t root u => ?_ }, fun j hj q => ?_⟩
  · have := st.room
    show z.1.runs.length + _ ≤ _ ∧ leads z.1 + _ ≤ _ ∧ spent z.2 + _ ≤ _
    have := pl.spent
    rw [e₁]; omega
  · obtain ⟨t, x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅⟩ := rc.view u j f hj c
    exact ⟨t, x, r, H, p₁, pass p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, fun c => ⟨up (q₅ c).1, fun c' k => made ((q₅ c).2 c' k)⟩⟩
  · rcases List.mem_append.1 c with c | c
    · exact .inl (List.mem_append_left _ (List.mem_reverse.1 c))
    · exact (tg.mine j k u f hj c).imp_left (made ·)
  · exact (List.mem_append.1 mc).elim (fun c => List.mem_append_left _ (List.mem_reverse.2 c)) fun c => List.mem_append_right _ (tg.theirs c)
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, rfl, -⟩ := mem c; exact ⟨y, now, back_said ..⟩
    · obtain ⟨y', s, e⟩ := tg.said j k u f c; exact ⟨y', up s, e⟩
  · by_cases k : (u, j) = (v', i)
    · cases k; cases now.symm.trans c
      exact .inr ⟨v₀, t, x, th, H, a, ts, msg, e :: X, beg b, up' (h.told hj bn), ld', sy, fun _ => ⟨bn, by simp only [spoken', update_self]; exact f₂⟩⟩
    · exact (tg.true u j y' hj ((skip k).symm.trans c)).imp (fun ⟨t, x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨t, x, H, p₁, p₂, p₃, p₄, fun a b => let ⟨root, q₁, q₂⟩ := p₅ a b
        ⟨root, q₁, q₂.moved mv⟩⟩) fun ⟨v₁, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, p₅⟩ =>
        ⟨v₁, t, x, th, H, a, ts, msg, X, beg p₁, up' p₂, p₃, p₄, fun n => ⟨(p₅ n).1, fed (p₅ n).2⟩⟩
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, -⟩ := mem c; exact fun _ _ _ a₁ => (Led.ne_tied A o ld' a₁.2.2.2).elim
    · exact tg.echo j k u f c
  · have s' := down b₁.2.2.2.2.2.2 s
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₁ t x th H a ts msg (beg' s' b₁) s'
    exact ⟨p₁, p₂, p₃, p₄, p₅, fun k => made (p₆ k), p₇, fun l => ⟨(p₈ l).1, fun v₂ t' x' th' H' a' ts' m' b₂ s₂ =>
      have s₂' := down b₂.2.2.2.2.2.2 s₂; (p₈ l).2 v₂ t' x' th' H' a' ts' m' (beg' s₂' b₂) s₂'⟩⟩
  · obtain ⟨t₁, x₁, th₁, H₁, a₁, ts₁, m₁, root₁, p₁, p₂, p₃, ⟨a', p₄, p₅⟩, p₆⟩ := ph.begun v₁ j n' hj u
    by_cases k : (v₁, j) = (v₀, i)
    swap
    · have ef : (w.spoken' i v₀ v' S y z F).fedX (v₁, j) = w.fedX (v₁, j) := update_of_ne k ..
      refine ⟨t₁, x₁, th₁, H₁, a₁, ts₁, m₁, root₁, beg p₁, p₂, fun k hk => ⟨(p₃ k hk).1, up' (p₃ k hk).2⟩, ⟨a', (mv.late n' (List.getElem?_eq_some_iff.1 p₄).1
        fun e => k (ph.apart _ _ _ u (by cases e; exact hn))).trans p₄, by rw [ef]; exact p₅⟩, fun X' s => ?_⟩
      rw [ef] at s ⊢
      obtain ⟨u, y', q₁, q₂, q₃, q₄, q₅⟩ := p₆ X' s
      exact ⟨u, y', q₁, up q₂, q₃, fun s ms e => mv.tags' (q₄ s ms e), fun e' s => ⟨(q₅ e' s).1, (q₅ e' s).2.1, fun n k hk =>
        let ⟨y'', r₁, r₂⟩ := (q₅ e' s).2.2 n k hk; ⟨y'', up r₁, r₂⟩⟩⟩
    cases k; cases hn.symm.trans u
    obtain ⟨rfl, rfl, rfl, rfl, -, -, same⟩ := b.same A p₁
    obtain ⟨rfl, rfl, rfl⟩ := same rfl
    cases rt.symm.trans p₂
    have ef : (w.spoken' i v₀ v' S y z F).fedX (v₀, i) = F := update_self ..
    refine ⟨_, _, _, _, _, _, _, _, beg p₁, p₂, fun k hk => ⟨(p₃ k hk).1, up' (p₃ k hk).2⟩, by rw [ef]; exact lt, fun X' s => ?_⟩
    rw [ef] at s ⊢
    by_cases c : X' <:+ w.fedX (v₀, i)
    · obtain ⟨u, y', q₁, q₂, q₃, q₄, q₅⟩ := p₆ X' c
      refine ⟨u, y', q₁, up q₂, q₃, fun s ms e => mv.tags' (q₄ s ms e), fun e' s => ?_⟩
      have : w.Took _ i u X' e' := (f₃ _ s).elim (q₅ e') fun c => by cases c; cases Led.same st.seen.fun q₁ ld; exact tk
      exact ⟨this.1, this.2.1, fun n k hk => let ⟨y'', r₁, r₂⟩ := this.2.2 n k hk; ⟨y'', up r₁, r₂⟩⟩
    · cases (f₃ _ s).resolve_left c
      refine ⟨v', y, ld', now, sy, fun s ms c => tag (hS s ms ▸ c), fun e' s => ?_⟩
      exact ((f₃ _ s).elim (fun s => c ((List.suffix_cons ..).trans s)) fun s => by simpa using congrArg List.length s).elim
  · obtain ⟨t', root', x', u', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j p hj u
    refine ⟨t', root', x', u', H', p₁, p₂, p₃, p₄, p₅, fun f => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, q₃, ?_⟩
    split_ifs at q₄ ⊢
    · obtain ⟨r', list, th', s₁, s₂, s₃, s₄, s₅⟩ := q₄
      exact ⟨r', list, th', s₁, s₂, fun v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn => s₃ _ _ _ _ _ _ _ _ (beg' (h.told hj bn) b₁) bn, mir u s₄, s₅⟩
    · exact ⟨fun v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn => q₄.1 _ _ _ _ _ _ _ _ (beg' (h.told hj bn) b₁) bn, mir u q₄.2⟩
  · have := rn.roots rid t root u
    show _ ∧ _ ∧ _ ∧ (∀ j c, _ → c < z.1.runs.length) ∧ (∀ j ∈ _, (z.2.share t j).isSome → ∃ c, _ ∧ (_ → z.1.runs[c]? = _)) ∧
      Tabled _ _ z _ _ _ ∧ _ ∧ (z.1.tables.lookup _).isSome
    simp only [State.share, Tabled, e₁, mv.stored]; exact this
  · exact (pr j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃, p₄, p₅, p₆⟩ => ⟨c, c', p₁, p₂, p₃, p₄, p₅, fun l => (p₆ l).imp_right fun ⟨H, q₁, q₂, q₃, q₄, q₅, q₆⟩ =>
      ⟨H, q₁, pass q₂, q₃, q₄, q₅, q₆.imp (fun ⟨r₁, r₂, r₃, r₄, r₅⟩ => ⟨r₁, r₂, r₃, fun c => up (r₄ c), r₅⟩) fun ⟨r₁, r₂, r₃, b, spent, r₄, r₅, r₆⟩ =>
        ⟨r₁, r₂, r₃, b, spent, r₄, r₅, fun k => (r₆ k).imp_right fun ⟨c, ts, msg, s₁, s₂, s₃, s₄⟩ => ⟨c, ts, msg, s₁, s₂, up' s₃,
          s₄.imp_right fun ⟨X, y, u₁, u₂, u₃, u₄, u₅⟩ => ⟨X, y, u₁, u₂, u₃, up u₄, fun n => ⟨(u₅ n).1, fed (u₅ n).2⟩⟩⟩⟩⟩⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
