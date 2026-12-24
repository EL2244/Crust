import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnlineBegin
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j g : Party G} {o : Origin G} {v₀ v v' th : Dig} {H : Path G} {a : Phase G} {ts : List ℕ} {msg : Bytes}
  {X : List (Party G → Vals)} {e : Party G → Vals} {y : Message G}

namespace Both
/-- The tags that i makes on y and v among the parties S. -/
def tagList (W : Wire G) (i : Party G) (κ : Ring G) (v : Dig) (S : Face G) (y : Message G) : List (Option (Handle G) × Party G × Party G × Dig × Tagged) :=
  if i ∈ S.echo then (List.finRange G.n).map fun j => (κ j, i, j, v, W.said S i (y.entry j)) else []
/-- Party i has sent y on the hash v of the phase v₀, whose run in the game has taken the entries F. -/
def spoken' (w : Both W) (i : Party G) (κ : Ring G) (v₀ v : Dig) (S : Face G) (y : Message G) (z : GameState G) (F : List (Party G → Vals)) : Both W := { w with
  s := { w.s with made := (tagList W i κ v S y).reverse ++ w.s.made }
  B := { w.B with said := ((v, i), y) :: w.B.said, made := tagList W i κ v S y ++ w.B.made }, z := z, fedX := update w.fedX (v₀, i) F }
/-- The entries e agree with the open messages of the honest holders on v. -/
def Took (w : Both W) (t : Task G) (i : Party G) (v : Dig) (X : List (Party G → Vals)) (e : Party G → Vals) : Prop :=
  e = only t.holders e ∧ (X = [] → e = 0) ∧ (X ≠ [] → ∀ k ∈ t.holders \ G.corrupt, ∃ y', w.Spoke v k y' ∧ e k = y'.entry i)
theorem Inv.say (h : w.Inv m) (A : w.s.seen.Apart) (b : w.Began i false v₀ o th H a ts msg) {n root z F} {S : Face G} (hn : w.B.phases.lookup (v₀, i) = some n)
    (rt : w.B.roots.lookup o.x.rid = some (o.t, root)) (ld : Led w.s.seen v₀ v (w.C o.t a ts msg X)) (ld' : Led w.s.seen v₀ v' (w.C o.t a ts msg (e :: X)))
    (sy : (w.P o.t a ts msg (e :: X)).1.1 = .sent y) (tk : w.Took o.t i v X e) (hS : ∀ s ∈ (w.P o.t a ts msg (e :: X)).2.log.head?, s.1.echo = S.echo)
    (f₁ : w.fedX (v₀, i) <:+ F) (f₂ : e :: X <:+ F) (f₃ : ∀ X', X' <:+ F → X' <:+ w.fedX (v₀, i) ∨ X' = e :: X)
    (old : w.B.said.lookup (v', i) = none ∨ w.Spoke v' i y) (mv : Went w.d n w.z z) (pl : Plain w.z z)
    (len : z.2.runs.length = w.z.2.runs.length) (lt : ∃ c ∈ z.2.runs[n]?, OnBytes.Core.Late (firstOf root o.x.rid) (w.P o.t a ts msg F).2 c)
    (tag : i ∈ S.echo → (i, rooted (firstOf root o.x.rid) (w.P o.t a ts msg (e :: X)).2.transcript, y.entry) ∈ z.2.tags) :
    (w.spoken' i o.ring v₀ v' S y z F).Inv m := by
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pd, pr⟩ := id h
  have op := b.op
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
  have upO {f u k} (s : w.Opened f u k) : (w.spoken' i o.ring v₀ v' S y z F).Opened f u k := by cases f; exacts [up' s, s]
  have down {k f u th' ts' m'} (o' : (.inl (.opening th' f ts' m'), u) ∈ w.s.seen) (s : (w.spoken' i o.ring v₀ v' S y z F).Opened f u k) : w.Opened f u k := by
    cases f
    swap; · exact s
    refine (congrArg Option.isSome (skip fun c => ?_)).symm.trans s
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
  have beg {j f v₁ x th H a ts msg} (u : w.Began j f v₁ x th H a ts msg) : (w.spoken' i o.ring v₀ v' S y z F).Began j f v₁ x th H a ts msg := ⟨u.1, pass u.2.1, u.2.2⟩
  have beg' {j f v₁ x th H a ts msg} (u : (w.spoken' i o.ring v₀ v' S y z F).Began j f v₁ x th H a ts msg) : w.Began j f v₁ x th H a ts msg :=
    h.began_gave A u u.1 u.gv u.arm u.rd u.op
  have sv : (w.B.said.lookup (v₀, i)).isSome := by
    obtain ⟨-, f, _, _, _, _, _, _, _, b₀, -, al, -⟩ := ph.begun v₀ i n hn
    have s := (al i b₀.seat).2
    cases b.kind A b₀; exact s
  have far {c p} (u : w.B.base.lookup c = some p) : ∀ k ∈ p.load, z.2.runs[k]? = w.z.2.runs[k]? := fun k hk =>
    mv.late k (ph.loads _ _ _ u hk).1 fun e => (ph.loads _ _ _ u hk).2.1 _ (by cases e; exact hn)
  have mir {c p t₁ κ sp mm r₁} (u : w.B.base.lookup c = some p) (mi : Mirror w.z r₁ t₁ κ sp p mm) : Mirror z r₁ t₁ κ sp p mm := OnBytes.Core.Mirror.same mi e₁ (far u)
  have cop {c p mm r₁} (u : w.B.base.lookup c = some p) (mi : Copy w.z r₁ p mm) : Copy z r₁ p mm := copy_same mi e₁ (far u)
  refine ⟨{ st with
      tidy := mv.tidy, room := ?_, caps := ?_, signed := fun τ mτ S key k ts' m' f' past e ne' =>
        (pl.2 τ mτ).elim (fun u => st.signed τ u S key k ts' m' f' past e ne') fun u => (ne' (u ⟨S, key, k, by rw [e]⟩ _ (by rw [e]; rfl))).elim
      pads := mv.fast ▸ st.pads, waits := fun y u => (st.waits y (mv.fast ▸ u)).trans_le mv.grow },
    { nm with used := fun y my => (nm.used y my).imp_right up' },
    { so with
      made := fun j hj y my => let ⟨p₁, x, u, H, p₂, p₃, p₄⟩ := so.made j hj y my; ⟨p₁, x, u, H, p₂, pass p₃, p₄⟩
      game := by have := so.game; simp only [spoken', mv.stored]; exact this
      once := by have := so.once; simp only [spoken', mv.stored]; exact this },
    { sl with }, { rc with view := fun u j f c => ?_ }, ⟨fun n j k u f c => ?_, fun c mc => ?_, fun n j k u f c => ?_, fun u j y' c => ?_, fun n j k u f c => ?_,
      fun j x u H a₁ a₂ a₃ k => List.mem_append_right _ (tg.given j x u H a₁ a₂ a₃ k)⟩,
    ⟨fun j f v₁ x th H a ts msg b₁ s => ?_, fun v₁ j n' u => ?_, fun j v₁ x th₁ H₁ a₁ ts₁ m₁ X₁ u y₁ s b₁ l₁ _ hs n k f c => ?_, ph.apart,
      fun c p n u l => len ▸ ph.loads c p n u l⟩,
    ⟨fun rid j p u => ?_, rn.dealt, fun rid t root u => ?_, rn.sids, rn.once⟩, { pd with record := fun u j f c => ?_, named := fun rid u c => ?_ }, fun j hj q => ?_⟩
  · have := st.room
    show z.1.runs.length + _ ≤ _ ∧ leaders z.1 1 + _ ≤ _ ∧ z.2.attemptsSpent + _ ≤ _
    rwa [e₁, pl.1]
  · show leaders z.1 0 ≤ _ ∧ leaders z.1 2 ≤ _
    rw [e₁]; exact st.caps
  · obtain ⟨x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := rc.view u j f c
    refine ⟨x, r, H, p₁, pass p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, fun c c' k => made (q₇ c c' k), ?_⟩
    split_ifs at q₈ with c₀
    · exact (if_pos c₀).mpr ⟨up q₈.1, fun c' k => made (q₈.2.1 c' k), q₈.2.2⟩
    · exact (if_neg c₀).mpr ((skip fun e => by cases e; exact p₁.ne_led A op ld').trans q₈)
  · rcases List.mem_append.1 c with c | c
    · exact .inl (List.mem_append_left _ (List.mem_reverse.1 c))
    · exact (tg.mine n j k u f c).imp_left (made ·)
  · exact (List.mem_append.1 mc).elim (fun c => List.mem_append_left _ (List.mem_reverse.2 c)) fun c => List.mem_append_right _ (tg.theirs c)
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, rfl, -⟩ := mem c; exact .inl ⟨y, now, back_said ..⟩
    · exact (tg.said n j k u f c).imp_left fun ⟨y', s, e⟩ => ⟨y', up s, e⟩
  · by_cases k : (u, j) = (v', i)
    · cases k; cases now.symm.trans c
      exact .inr ⟨v₀, o, th, H, a, ts, msg, e :: X, beg b, up' sv, ld', sy, fun _ => ⟨bn, by simp only [spoken', update_self]; exact f₂⟩⟩
    · exact (tg.true u j y' ((skip k).symm.trans c)).imp (fun ⟨x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨x, H, p₁, p₂, p₃, p₄, fun a b c => let ⟨root, q₁, q₂⟩ := p₅ a b c
        ⟨root, q₁, OnBytes.Core.tagAt.mono q₂ (by rewrite [show (spoken' ..).z = z from rfl, e₁]; exact List.Subset.refl _) mv.tags⟩⟩) fun ⟨v₁, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, p₅⟩ =>
        ⟨v₁, x, th, H, a, ts, msg, X, beg p₁, up' p₂, p₃, p₄, fun n => ⟨(p₅ n).1, fed (p₅ n).2⟩⟩
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨rfl, rfl, -⟩ := mem c; exact fun _ _ a₁ => (At.ne_led (w := w) A a₁ op ld').elim
    · exact tg.echo n j k u f c
  · have s' := down b₁.op s
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j f v₁ x th H a ts msg (beg' b₁) s'
    exact ⟨p₁, p₂, p₃, p₄, p₅, fun e k => made (p₆ e k), p₇, fun l => ⟨(p₈ l).1, fun f₂ v₂ x' th' H' a' ts' m' b₂ s₂ =>
      (p₈ l).2 f₂ v₂ x' th' H' a' ts' m' (beg' b₂) (down b₂.op s₂)⟩⟩
  · obtain ⟨p₀, f₁, x₁, th₁, H₁, a₁, ts₁, m₁, root₁, p₁, p₂, p₃, p₄⟩ := ph.begun v₁ j n' u
    refine ⟨p₀.trans_le mv.grow, ?_⟩
    by_cases k : (v₁, j) = (v₀, i)
    swap
    · have ef : (w.spoken' i o.ring v₀ v' S y z F).fedX (v₁, j) = w.fedX (v₁, j) := update_of_ne k ..
      have en := mv.late n' p₀ fun e => k (ph.apart _ _ _ u (by cases e; exact hn))
      refine ⟨f₁, x₁, th₁, H₁, a₁, ts₁, m₁, root₁, beg p₁, p₂, fun k hk => ⟨(p₃ k hk).1, upO (p₃ k hk).2⟩, ?_⟩
      cases f₁
      swap; · exact Quick.still p₄ en mv.fast
      obtain ⟨⟨a', p₄, p₅⟩, p₆⟩ := p₄
      refine ⟨⟨a', en.trans p₄, by rw [ef]; exact p₅⟩, fun X' s => ?_⟩
      rw [ef] at s ⊢
      obtain ⟨u, y', q₁, q₂, q₃, q₄, q₅⟩ := p₆ X' s
      exact ⟨u, y', q₁, up q₂, q₃, fun s ms e => mv.tags (q₄ s ms e), fun e' s => ⟨(q₅ e' s).1, (q₅ e' s).2.1, fun n k hk =>
        let ⟨y'', r₁, r₂⟩ := (q₅ e' s).2.2 n k hk; ⟨y'', up r₁, r₂⟩⟩⟩
    cases k; cases hn.symm.trans u
    cases b.kind A p₁
    obtain ⟨-, p₆⟩ := p₄
    obtain ⟨rfl, rfl, rfl, -, -, -, same⟩ := b.alike A T p₁
    obtain ⟨rfl, rfl, rfl⟩ := same rfl
    cases rt.symm.trans p₂
    have ef : (w.spoken' i x₁.ring v₀ v' S y z F).fedX (v₀, i) = F := update_self ..
    refine ⟨false, _, _, _, _, _, _, _, beg p₁, p₂, fun k hk => ⟨(p₃ k hk).1, upO (p₃ k hk).2⟩, by rw [ef]; exact lt, fun X' s => ?_⟩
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
      obtain ⟨rfl, -⟩ := Led.unique A b₁.op op l₁ ld'
      obtain ⟨rfl, -⟩ := Led.unique A b₁.op op .first .first |>.2
      rw [(At.same A T b.1 b₁.1).1]
    obtain ⟨y₂, s₂, -⟩ := (tg.said _ _ _ _ _ c).resolve_right fun ⟨_, _, a₃, _⟩ => a₃.ne_led A b₁.op l₁
    rcases tg.true _ _ _ s₂ with ⟨_, _, a₃, -⟩ | ⟨v₂, _, _, _, _, _, _, _, b₂, s₃, l₂, -⟩
    · exact (a₃.ne_led A b₁.op l₁).elim
    obtain ⟨rfl, -⟩ := Led.unique A b₁.op b₂.op l₁ l₂
    exact ph.tagged j v₁ x th₁ H₁ a₁ ts₁ m₁ X₁ u y₂ s (beg' b₁) l₁ s₂ hs n k f c
  · obtain ⟨x', root', u', H', p₁, p₂, p₃, p₄, p₅, p₅', p₆⟩ := rn.base rid j p u
    refine ⟨x', root', u', H', p₁, p₂, p₃, p₄, p₅, p₅', fun f => ?_⟩
    obtain ⟨q₁, q₂, q₂', q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, q₂', q₃, ?_⟩
    by_cases bt : ¬ isBatch x'.t
    · rw [if_pos bt] at q₄ ⊢
      refine ⟨q₄.1, ?_⟩
      have q₅ := q₄.2
      by_cases c₁ : H' = []
      · rw [if_pos c₁] at q₅ ⊢
        exact ⟨cop u q₅.1, by rw [show (spoken' ..).z = z from rfl, e₁]; exact q₅.2⟩
      rw [if_neg c₁] at q₅ ⊢
      by_cases c₂ : rid ∈ w.B.stored ∧ Writes x'.t j
      · rw [if_pos c₂] at q₅
        obtain ⟨r', v₂, y, s₁, s₂, s₃, s₄⟩ := q₅
        exact (if_pos c₂).mpr ⟨r', v₂, y, s₁, by rw [show (spoken' ..).z = z from rfl, mv.stored]; exact s₂,
          fun k hk => let ⟨c, c₁, c₂⟩ := s₃ k hk; ⟨c, up c₁, c₂⟩, cop u s₄⟩
      · rw [if_neg c₂] at q₅; exact (if_neg c₂).mpr (q₅.imp_right (cop u))
    rw [if_neg bt] at q₄ ⊢
    split_ifs at q₄ ⊢
    · obtain ⟨r', list, th', s₁, s₂, s₀, s₃, s₄⟩ := q₄
      exact ⟨r', list, th', s₁, s₂, s₀, fun f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn => s₃ _ _ _ _ _ _ _ _ (beg' b₁) bn, mir u s₄⟩
    · exact ⟨fun f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn => q₄.1 _ _ _ _ _ _ _ _ (beg' b₁) bn, mir u q₄.2⟩
  · have := rn.roots rid t root u
    show _ ∧ _ ∧ _ ∧ (∀ j c, _ → c < z.1.runs.length) ∧ (∀ j ∈ _, ∃ c, _ ∧ (_ → z.1.runs[c]? = _)) ∧ ∀ T ∈ z.1.tables.lookup _, _
    rw [e₁]; exact this
  · obtain ⟨v₁, x, th, H, a, ts, msg, Y, b, p₁, p₂⟩ := pd.record u j f c
    exact ⟨v₁, x, th, H, a, ts, msg, Y, b, beg p₁, p₂⟩
  · obtain ⟨j, x, th, H, a, p₁, p₂, p₃⟩ := pd.named rid u c
    exact ⟨j, x, th, H, a, p₁, pass p₂, p₃⟩
  · exact (pr j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃, p₄, p₄', p₅, p₅', p₆⟩ => ⟨c, c', p₁, p₂, p₃, p₄, p₄', p₅, p₅', fun l => (p₆ l).imp_right
      fun ⟨x, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨x, H, q₀, q₀', q₀'', q₁, pass q₂, q₃, q₄, q₅,
        q₆.imp (fun ⟨r₁, r₂, r₃, r₄, r₅⟩ => ⟨r₁, r₂, r₃, fun c => up (r₄ c), r₅⟩) fun ⟨r₀, r₁, r₂, r₇, r₃, b, spent, r₄, r₅, r₆⟩ =>
        ⟨r₀, r₁, r₂, r₇, r₃, b, spent, r₄, r₅, fun k => (r₆ k).imp_right fun ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ => ⟨c, f, ts, msg, s₁, s₂, upO s₃, s₄, s₅, s₆, s₇,
          s₈.imp_right (·.imp_right fun ⟨u₀, X, y, u₁, u₂, u₃, u₄, u₅⟩ => ⟨u₀, X, y, u₁, u₂, u₃, up u₄, fun n => ⟨(u₅ n).1, fed (u₅ n).2⟩⟩)⟩⟩⟩⟩
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
