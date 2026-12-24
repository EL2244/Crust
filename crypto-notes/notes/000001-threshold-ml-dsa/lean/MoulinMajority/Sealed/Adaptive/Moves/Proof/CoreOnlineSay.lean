import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreOnlineBegin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j g : Party G} {o : Origin G} {v₀ v v' th : Dig} {H : Path G} {a : Phase G} {ts : List ℕ} {msg : Bytes}
  {X : List (Party G → Vals)} {e : Party G → Vals} {y : Message G}

namespace Both
/-- The tags that i makes on y and v among the parties S. -/
def tagList (W : Gear G) (i : Party G) (κ : Ring G) (v : Dig) (S : Face G) (y : Message G) : List (Option (Handle G) × Party G × Party G × Dig × Tagged) :=
  if i ∈ S.echo then (List.finRange G.n).map fun j => (κ j, i, j, v, W.said S i (y.entry j)) else []
/-- Party i has sent y on the hash v of the phase v₀, whose run in the game has taken the entries F. -/
def spoken' (w : Both W) (i : Party G) (κ : Ring G) (v₀ v : Dig) (S : Face G) (y : Message G) (z : GameState G) (F : List (Party G → Vals)) : Both W := { w with
  s := { w.s with made := (tagList W i κ v S y).reverse ++ w.s.made }
  B := { w.B with said := ((v, i), y) :: w.B.said, made := tagList W i κ v S y ++ w.B.made }, z := z, fedX := update w.fedX (v₀, i) F }
/-- The entries e agree with the open messages of the honest signers on v. -/
def Took (w : Both W) (t : Task G) (i : Party G) (v : Dig) (X : List (Party G → Vals)) (e : Party G → Vals) : Prop :=
  e = only t.signers e ∧ (X = [] → e = 0) ∧ (X ≠ [] → ∀ k ∈ t.signers \ G.corrupt, ∃ y', w.Spoke v k y' ∧ e k = y'.entry i)
theorem Inv.say (h : w.Inv m) (A : w.s.seen.Apart) (b : w.Began i v₀ o th H a ts msg) {n root z F} {S : Face G} (hn : w.B.phases.lookup (v₀, i) = some n)
    (rt : w.B.roots.lookup o.x.rid = some (o.t, root)) (ld : Led w.s.seen v₀ v (w.C o.t a ts msg X)) (ld' : Led w.s.seen v₀ v' (w.C o.t a ts msg (e :: X)))
    (sy : (w.P o.t a ts msg (e :: X)).1.1 = .sent y) (tk : w.Took o.t i v X e) (hS : ∀ s ∈ (w.P o.t a ts msg (e :: X)).2.log.head?, s.1.echo = S.echo)
    (f₁ : w.fedX (v₀, i) <:+ F) (f₂ : e :: X <:+ F) (f₃ : ∀ X', X' <:+ F → X' <:+ w.fedX (v₀, i) ∨ X' = e :: X)
    (old : w.B.said.lookup (v', i) = none ∨ w.Spoke v' i y) (mv : Went w.d n w.z z) (pl : Plain w.z z)
    (len : z.2.runs.length = w.z.2.runs.length) (lt : ∃ c ∈ z.2.runs[n]?, OnBytes.Core.Late (firstOf root o.x.rid) (w.P o.t a ts msg F).2 c)
    (tag : i ∈ S.echo → (i, rooted (firstOf root o.x.rid) (w.P o.t a ts msg (e :: X)).2.transcript, y.entry) ∈ z.2.tags) :
    (w.spoken' i o.ring v₀ v' S y z F).Inv m := by
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pr⟩ := id h
  have op := b.opens
  have T := st.seen
  have e₁ := mv.early
  have bn : w.Begun v₀ i := by rw [Begun, hn]; rfl
  have now : (w.spoken' i o.ring v₀ v' S y z F).Spoke v' i y := List.lookup_cons_self
  have skip {c : Dig × Party G} (n : c ≠ (v', i)) : (w.spoken' i o.ring v₀ v' S y z F).B.said.lookup c = w.B.said.lookup c := by
    simp only [spoken', List.lookup_cons, beq_false_of_ne n]
  have up {u k y'} (s : w.Spoke u k y') : (w.spoken' i o.ring v₀ v' S y z F).Spoke u k y' := by
    by_cases c : (u, k) = (v', i)
    · cases c
      rcases old with n | n
      · cases n.symm.trans s
      · cases n.symm.trans s; exact now
    · exact (skip c).trans s
  have up' {c : Dig × Party G} (s : (w.B.said.lookup c).isSome) : ((w.spoken' i o.ring v₀ v' S y z F).B.said.lookup c).isSome :=
    let ⟨y', s⟩ := Option.isSome_iff_exists.1 s; Option.isSome_iff_exists.2 ⟨y', up (u := c.1) (k := c.2) s⟩
  have down {k u th' ts' m'} (o' : (.inl (.opening th' ts' m'), u) ∈ w.s.seen) (s : ((w.spoken' i o.ring v₀ v' S y z F).B.said.lookup (u, k)).isSome) :
      (w.B.said.lookup (u, k)).isSome := by
    refine (congrArg _ (skip fun c => ?_)).symm.trans s
    cases c
    have := congrArg List.length (Led.unique A op o' ld' .first).2.2.2.2
    rw [commons_length] at this; cases this
  have made : w.B.made ⊆ (w.spoken' i o.ring v₀ v' S y z F).B.made := List.subset_append_right ..
  have mem {n k l u f} (c : (n, k, l, u, f) ∈ tagList W i o.ring v' S y) : k = i ∧ u = v' ∧ f = W.said S i (y.entry l) ∧ n = o.ring l := by
    unfold tagList at c; split at c
    · obtain ⟨_, -, c⟩ := List.mem_map.1 c; cases c; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases c
  have fed {c X'} (u : X' <:+ w.fedX c) : X' <:+ (w.spoken' i o.ring v₀ v' S y z F).fedX c := by
    by_cases k : c = (v₀, i)
    · subst k; simp only [spoken', update_self]; exact u.trans f₁
    · simp only [spoken', update_of_ne k]; exact u
  have pass {j x H} (u : w.Passed j x H) : (w.spoken' i o.ring v₀ v' S y z F).Passed j x H := fun e H' c =>
    let ⟨p₁, p₂, p₃, p₄, p₅⟩ := u e H' c; ⟨p₁, p₂, p₃, p₄, fun y my => ⟨(p₅ y my).1, fun k mk hk => made ((p₅ y my).2 k mk hk)⟩⟩
  have beg {j v₁ x th H a ts msg} (u : w.Began j v₁ x th H a ts msg) : (w.spoken' i o.ring v₀ v' S y z F).Began j v₁ x th H a ts msg := ⟨u.1, pass u.2.1, u.2.2⟩
  have beg' {j v₁ x th H a ts msg} (s : (w.B.said.lookup (v₁, j)).isSome) (u : (w.spoken' i o.ring v₀ v' S y z F).Began j v₁ x th H a ts msg) :
      w.Began j v₁ x th H a ts msg := by
    obtain ⟨x', H', a', b'⟩ := h.began_on A u.opens u.1.2.1 s
    obtain ⟨rfl, rfl⟩ := At.same A T b'.1 u.1
    cases b'.2.2.2.2.2.1.symm.trans u.2.2.2.2.2.1
    exact b'
  have mir {c p sp mm r₁} (u : w.B.base.lookup c = some p) (mi : Mirror w.z r₁ sp p mm) : Mirror z r₁ sp p mm := OnBytes.Core.Mirror.same mi e₁ fun k hk =>
    mv.late k (ph.loads _ _ _ u hk).1 fun e => (ph.loads _ _ _ u hk).2.1 _ (by cases e; exact hn)
  refine ⟨{ st with
      fits := { st.fits with }, tidy := mv.tidy, room := ?_, caps := ?_, signed := fun τ mτ S key k ts' m' past e ne' =>
        (pl.2 τ mτ).elim (fun u => st.signed τ u S key k ts' m' past e ne') fun u => (ne' (u ⟨S, key, k, by rw [e]⟩ _ (by rw [e]; rfl))).elim },
    { nm with used := fun y my => (nm.used y my).imp_right up' },
    { so with
      made := fun j hj y my => let ⟨p₁, x, u, H, p₂, p₃, p₄⟩ := so.made j hj y my; ⟨p₁, x, u, H, p₂, pass p₃, p₄⟩
      logged := by have := so.logged; simp only [spoken', mv.stored]; exact this
      game := by have := so.game; simp only [spoken', mv.stored]; exact this
      once := by have := so.once; simp only [spoken', mv.stored]; exact this },
    { sl with }, { rc with view := fun u j f hj c => ?_ }, ⟨fun n j k u f hj c => ?_, fun c mc => ?_, fun n j k u f hj c => ?_, fun u j y' hj c => ?_, fun n j k u f c => ?_,
      fun j x u H a₁ a₂ a₃ k => List.mem_append_right _ (tg.given j x u H a₁ a₂ a₃ k)⟩,
    ⟨fun j v₁ x th H a ts msg b₁ s => ?_, fun v₁ j n' hj u => ?_, fun j v₁ x th₁ H₁ a₁ ts₁ m₁ X₁ u y₁ s b₁ l₁ _ hs n k f c => ?_, ph.apart,
      fun c p n u l => len ▸ ph.loads c p n u l, fun c n u => len ▸ ph.below c n u⟩,
    { rn with base := fun rid j p hj u => ?_, roots := fun rid t root u => ?_ }, fun j hj q => ?_⟩
  · have := st.room
    show z.1.runs.length + _ ≤ _ ∧ leaders z.1 1 + _ ≤ _ ∧ OnBytes.Core.spent z.2 + _ ≤ _
    have := pl.spent
    rw [e₁]; omega
  · show leaders z.1 0 ≤ _ ∧ leaders z.1 2 ≤ _
    rw [e₁]; exact st.caps
  · obtain ⟨x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := rc.view u j f hj c
    refine ⟨x, r, H, p₁, pass p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, fun c c' k => made (q₇ c c' k), ?_⟩
    split_ifs at q₈ with c₀
    · exact (if_pos c₀).mpr ⟨up q₈.1, fun c' k => made (q₈.2.1 c' k), q₈.2.2⟩
    · exact (if_neg c₀).mpr ((skip fun e => by cases e; exact p₁.ne_led A op ld').trans q₈)
  · rcases List.mem_append.1 c with c | c
    · exact .inl (List.mem_append_left _ (List.mem_reverse.1 c))
    · exact (tg.mine n j k u f hj c).imp_left (made ·)
  · exact (List.mem_append.1 mc).elim (fun c => List.mem_append_left _ (List.mem_reverse.2 c)) fun c => List.mem_append_right _ (tg.theirs c)
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, rfl, -⟩ := mem c; exact .inl ⟨y, now, back_said ..⟩
    · exact (tg.said n j k u f hj c).imp_left fun ⟨y', s, e⟩ => ⟨y', up s, e⟩
  · by_cases k : (u, j) = (v', i)
    · cases k; cases now.symm.trans c
      exact .inr ⟨v₀, o, th, H, a, ts, msg, e :: X, beg b, up' (h.said_begun hj bn), ld', sy, fun _ => ⟨bn, by simp only [spoken', update_self]; exact f₂⟩⟩
    · exact (tg.true u j y' hj ((skip k).symm.trans c)).imp (fun ⟨x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨x, H, p₁, p₂, p₃, p₄, fun a b c => let ⟨root, q₁, q₂⟩ := p₅ a b c
        ⟨root, q₁, OnBytes.Core.tagAt.mono q₂ (by rewrite [show (spoken' ..).z = z from rfl, e₁]; exact List.Subset.refl _) mv.tags⟩⟩) fun ⟨v₁, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, p₅⟩ =>
        ⟨v₁, x, th, H, a, ts, msg, X, beg p₁, up' p₂, p₃, p₄, fun n => ⟨(p₅ n).1, fed (p₅ n).2⟩⟩
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, -⟩ := mem c; exact fun _ _ a₁ => (At.ne_led (w := w) A a₁ op ld').elim
    · exact tg.echo n j k u f c
  · have s' := down b₁.opens s
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₁ x th H a ts msg (beg' s' b₁) s'
    exact ⟨p₁, p₂, p₃, p₄, p₅, fun k => made (p₆ k), p₇, fun l => ⟨(p₈ l).1, fun v₂ x' th' H' a' ts' m' b₂ s₂ =>
      have s₂' := down b₂.opens s₂; (p₈ l).2 v₂ x' th' H' a' ts' m' (beg' s₂' b₂) s₂'⟩⟩
  · obtain ⟨x₁, th₁, H₁, a₁, ts₁, m₁, root₁, p₁, p₂, p₃, ⟨a', p₄, p₅⟩, p₆⟩ := ph.begun v₁ j n' hj u
    by_cases k : (v₁, j) = (v₀, i)
    swap
    · have ef : (w.spoken' i o.ring v₀ v' S y z F).fedX (v₁, j) = w.fedX (v₁, j) := update_of_ne k ..
      refine ⟨x₁, th₁, H₁, a₁, ts₁, m₁, root₁, beg p₁, p₂, fun k hk => ⟨(p₃ k hk).1, up' (p₃ k hk).2⟩, ⟨a', (mv.late n' (List.getElem?_eq_some_iff.1 p₄).1
        fun e => k (ph.apart _ _ _ u (by cases e; exact hn))).trans p₄, by rw [ef]; exact p₅⟩, fun X' s => ?_⟩
      rw [ef] at s ⊢
      obtain ⟨u, y', q₁, q₂, q₃, q₄, q₅⟩ := p₆ X' s
      exact ⟨u, y', q₁, up q₂, q₃, fun s ms e => mv.tags (q₄ s ms e), fun e' s => ⟨(q₅ e' s).1, (q₅ e' s).2.1, fun n k hk =>
        let ⟨y'', r₁, r₂⟩ := (q₅ e' s).2.2 n k hk; ⟨y'', up r₁, r₂⟩⟩⟩
    cases k; cases hn.symm.trans u
    obtain ⟨rfl, rfl, rfl, -, -, -, same⟩ := b.alike A T p₁
    obtain ⟨rfl, rfl, rfl⟩ := same rfl
    cases rt.symm.trans p₂
    have ef : (w.spoken' i x₁.ring v₀ v' S y z F).fedX (v₀, i) = F := update_self ..
    refine ⟨_, _, _, _, _, _, _, beg p₁, p₂, fun k hk => ⟨(p₃ k hk).1, up' (p₃ k hk).2⟩, by rw [ef]; exact lt, fun X' s => ?_⟩
    rw [ef] at s ⊢
    by_cases c : X' <:+ w.fedX (v₀, i)
    · obtain ⟨u, y', q₁, q₂, q₃, q₄, q₅⟩ := p₆ X' c
      refine ⟨u, y', q₁, up q₂, q₃, fun s ms e => mv.tags (q₄ s ms e), fun e' s => ?_⟩
      have : w.Took _ i u X' e' := (f₃ _ s).elim (q₅ e') fun c => by cases c; cases Led.same st.seen.fun q₁ ld; exact tk
      exact ⟨this.1, this.2.1, fun n k hk => let ⟨y'', r₁, r₂⟩ := this.2.2 n k hk; ⟨y'', up r₁, r₂⟩⟩
    · cases (f₃ _ s).resolve_left c
      refine ⟨v', y, ld', now, sy, fun s ms c => tag (hS s ms ▸ c), fun e' s => ?_⟩
      exact ((f₃ _ s).elim (fun s => c ((List.suffix_cons ..).trans s)) fun s => by simpa using congrArg List.length s).elim
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, -, rfl⟩ := mem c
      obtain ⟨rfl, -⟩ := Led.unique A b₁.opens op l₁ ld'
      obtain ⟨rfl, -⟩ := Led.unique A b₁.opens op .first .first |>.2
      rw [(At.same A T b.1 b₁.1).1]
    obtain ⟨y₂, s₂, -⟩ := (tg.said _ _ _ _ _ b₁.1.2.1 c).resolve_right fun ⟨_, _, a₃, _⟩ => a₃.ne_led A b₁.opens l₁
    rcases tg.true _ _ _ b₁.1.2.1 s₂ with ⟨_, _, a₃, -⟩ | ⟨v₂, _, _, _, _, _, _, _, b₂, s₃, l₂, -⟩
    · exact (a₃.ne_led A b₁.opens l₁).elim
    obtain ⟨rfl, -⟩ := Led.unique A b₁.opens b₂.opens l₁ l₂
    exact ph.tagged j v₁ x th₁ H₁ a₁ ts₁ m₁ X₁ u y₂ s (beg' s₃ b₁) l₁ s₂ hs n k f c
  · obtain ⟨x', root', u', H', p₁, p₂, p₃, p₄, p₅, p₅', p₆⟩ := rn.base rid j p hj u
    refine ⟨x', root', u', H', p₁, p₂, p₃, p₄, p₅, p₅', fun f => ?_⟩
    obtain ⟨q₁, q₂, q₂', q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, q₂', q₃, ?_⟩
    by_cases bt : ¬ isBatch x'.t
    · rw [if_pos bt] at q₄ ⊢
      refine ⟨q₄.1, ?_⟩
      have q₅ := q₄.2
      by_cases c₁ : H' = []
      · rw [if_pos c₁] at q₅ ⊢
        exact mir u q₅
      rw [if_neg c₁] at q₅ ⊢
      by_cases c₂ : rid ∈ w.B.stored ∧ Writes x'.t j
      · rw [if_pos c₂] at q₅
        obtain ⟨r', v₂, y, s₁, s₂, s₃, s₄⟩ := q₅
        exact (if_pos c₂).mpr ⟨r', v₂, y, s₁, by rw [show (spoken' ..).z = z from rfl, mv.stored]; exact s₂,
          fun k hk => let ⟨c, c₁, c₂⟩ := s₃ k hk; ⟨c, up c₁, c₂⟩, mir u s₄⟩
      · rw [if_neg c₂] at q₅; exact (if_neg c₂).mpr (mir u q₅)
    rw [if_neg bt] at q₄ ⊢
    split_ifs at q₄ ⊢
    · obtain ⟨r', list, th', s₁, s₂, s₃, s₄, s₅⟩ := q₄
      exact ⟨r', list, th', s₁, s₂, fun v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn => s₃ _ _ _ _ _ _ _ (beg' (h.said_begun hj bn) b₁) bn, mir u s₄, s₅⟩
    · exact ⟨fun v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn => q₄.1 _ _ _ _ _ _ _ (beg' (h.said_begun hj bn) b₁) bn, mir u q₄.2⟩
  · have := rn.roots rid t root u
    simp only [Rooted, Tabled, spoken', e₁] at this ⊢; exact this
  · exact (pr j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃, p₄, p₄', p₅, p₅', p₆⟩ => ⟨c, c', p₁, p₂, p₃, p₄, p₄', p₅, p₅', fun l => (p₆ l).imp_right
      fun ⟨x, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨x, H, q₀, q₀', q₀'', q₁, pass q₂, q₃, q₄, q₅,
        q₆.imp (fun ⟨r₁, r₂, r₃, r₄, r₅⟩ => ⟨r₁, r₂, r₃, fun c => up (r₄ c), r₅⟩) fun ⟨r₀, r₁, r₂, r₃, b, spent, r₄, r₅, r₆⟩ =>
        ⟨r₀, r₁, r₂, r₃, b, spent, r₄, r₅, fun k => (r₆ k).imp_right fun ⟨c, ts, msg, s₁, s₂, s₃, s₄⟩ => ⟨c, ts, msg, s₁, s₂, up' s₃,
          s₄.imp_right fun ⟨X, y, u₁, u₂, u₃, u₄, u₅⟩ => ⟨X, y, u₁, u₂, u₃, up u₄, fun n => ⟨(u₅ n).1, fed (u₅ n).2⟩⟩⟩⟩⟩⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
