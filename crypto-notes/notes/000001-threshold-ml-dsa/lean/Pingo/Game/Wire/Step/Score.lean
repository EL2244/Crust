import Pingo.Game.Wire.Step.CommitActs
import Pingo.Game.Wire.Frame.Order

/-! # Pingo: the step Score keeps the likeness -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

theorem trace_steer (g : Table Γ) (key : KeyOnly.Public) (mu : Bytes) (x : Pad 10) :
    ∃ l, Trace (hashOn g) (steer Γ.rules key mu x) (pickOn g key mu x) l :=
  ⟨_, (Trace.each fun j => .call (mu ++ w1Encode (Γ.rules.high key x j))).bind ((Trace.each fun j => (Trace.call
    (List.ofFn (JointTest.seedOf (hashOn g (mu ++ w1Encode (Γ.rules.high key x j)))))).map sampleInBall).bind (.pure _))⟩
theorem pick_fit {R : JointTest.Rules} {key x c i} (e : R.pick key x c = some i) : JointTest.Fit (c i) := by
  have (l : List (Fin 64)) (e : (let l := l.filter fun j => decide (JointTest.Fit (c j))
      if (x 0).val % 16 = 0 then l.head? else l.argmin fun j => R.cost key x j (c j)) = some i) : JointTest.Fit (c i) := by
    dsimp only at e; split_ifs at e
    · simpa using (List.mem_filter.1 (List.mem_of_mem_head? e)).2
    · simpa using (List.mem_filter.1 (List.argmin_mem e)).2
  exact this _ e
theorem pickOn_fit {g : Table Γ} {key mu x c} (e : pickOn g key mu x = some c) :
    JointTest.Fit c.c ∧ c.c = sampleInBall (hashOn g (List.ofFn c.ct)) := by
  have {o : Option (Fin 64)} {f : Fin 64 → Pick} {P : Pick → Prop} (e : o.map f = some c) (k : ∀ i, o = some i → P (f i)) : P c := by
    obtain ⟨i, e', q⟩ := Option.map_eq_some_iff.1 e; exact q ▸ k i e'
  exact this (P := fun c => JointTest.Fit c.c ∧ c.c = sampleInBall (hashOn g (List.ofFn c.ct))) e fun _ e =>
    And.intro (by have := pick_fit e; dsimp only at this ⊢; exact this) (by dsimp only)

/-- What the loop of Score keeps, after `t` attempts with the picks `r`. -/
structure ScoreLoop (g : Table Γ) (s : Mir Γ) (L : Rec Γ) (Y : Layout Γ) (j : Place Γ) (pid tr : Dig) (b : Serial) (y : Serial → Dig) (ct : Dig)
    (mu : Bytes) (cm : Slot Γ → Dig) (sum : Cells) (sd : Slot Γ → Sd) (t : ℕ) (r : Picks) : Prop where
  block : BlockOk g s L Y j pid tr b (.scored y ct r)
  opened : s.book.opened ct j
  content : ∃ d, L.Gave (.content tr b mu cm d) ct ∧ L.Gave (.sum pid b sum) d
  commits : ∀ a, L.Gave (.commit pid b (Y.S (Γ.seat j b a)) (sd a)) (cm a)
  rest : ∀ k : Serial, t ≤ k.val → s.ledger.scored pid b k j = none
namespace ScoreLoop
variable {X : Ctx Γ} {s s' : Mir Γ} {L L' : Rec Γ} {Y j pid tr b y ct mu cm sum sd} {k : Serial} {r : Picks}
theorem quiet {t} (h : Ghost Γ) (H : ScoreLoop X.g s L Y j pid tr b y ct mu cm sum sd t r) (q : Quiet X.C s L s' L') :
    ScoreLoop X.g s' L' Y j pid tr b y ct mu cm sum sd t r :=
  ⟨(unmoved Γ X s L s' L' h q).2.2.2.1 _ _ _ _ _ _ H.block, by rw [q.book]; exact H.opened,
    H.content.imp fun _ e => ⟨e.1.mono q.record, e.2.mono q.record⟩, fun a => (H.commits a).mono q.record, q.scored ▸ H.rest⟩
variable (H : ScoreLoop X.g s L Y j pid tr b y ct mu cm sum sd k r)
include H
theorem void : ScoreLoop X.g s L Y j pid tr b y ct mu cm sum sd (k + 1) (update r k none) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := H.block
  refine { H with block := ⟨a1, a2, a3, a4, fun k' c o e => ?_⟩, rest := fun k' hk => H.rest k' (by omega) }
  by_cases q : k' = k
  · subst q; simp at e
  · exact a5 k' c o (by rwa [update_of_ne q] at e)
theorem marks {c : Pick} {o} (A : Adds X.C s s' (.score pid b k j c.c) o (pid, b, j)) (hk : k < Y.size)
    (e : c.c = sampleInBall (hashOn X.g (List.ofFn c.ct))) :
    ScoreLoop X.g s' L Y j pid tr b y ct mu cm sum sd (k + 1) (update r k (some (c, o))) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := H.block
  refine ⟨⟨A.leaves.2 a1, A.twisted a2, A.bound.2 a3, fun k' => mt (A.has' _ rfl).1 (a4 k'), fun k' c' o' e' => ?_⟩,
    by rw [A.book]; exact H.opened, H.content, H.commits, fun k' hk' => ?_⟩
  · rw [A.ledger]
    by_cases q : k' = k
    · subst q; rw [update_self] at e'; cases e'; exact ⟨hk, by simp, e⟩
    · obtain ⟨b1, b2, b3⟩ := a5 k' c' o' (by rwa [update_of_ne q] at e')
      exact ⟨b1, Spot.scored_keeps A.spots A.ok b2, b3⟩
  · rw [A.ledger, Ledger.scored_hit, if_neg (by rintro ⟨⟩; omega)]; exact H.rest k' (by omega)
end ScoreLoop

/-- The own commitment opens only at the own `sd`, so the state has opened. -/
theorem Mid.shown {X : Ctx Γ} {h c n Y j x m tr b s L v y ct mu cm sum} {sd : Slot Γ → Sd} (M : Mid X h c n Y j x m tr b s L v)
    (B : BlockOk X.g s L Y j x.pid tr b (.bound y ct mu cm sum)) (nc : ¬ L.Clash)
    (kn : ∀ a, Knows X.g s L (.other (.digest (.commit x.pid b (Y.S (Γ.seat j b a)) (sd a)))))
    (e : (fun a => X.g (.other (.digest (.commit x.pid b (Y.S (Γ.seat j b a)) (sd a))))) = cm) :
    ScoreLoop X.g s L Y j x.pid tr b y ct mu cm sum sd 0 fun _ => none := by
  obtain ⟨lv, tw, bd, rp, ⟨d, g1, g2⟩, sc⟩ := B
  have cs (a) : L.Gave (.commit x.pid b (Y.S (Γ.seat j b a)) (sd a)) (cm a) := e ▸ (kn a).2
  refine ⟨⟨lv, tw, bd, fun k p => ?_, nofun⟩, ?_, ⟨d, g1, g2⟩, cs, fun k _ => sc k⟩
  · obtain ⟨-, z, hz, p, -⟩ := M.names.legal.backed p
    cases bd.1.symm.trans hz; exact p (sc k)
  obtain ⟨a, ha⟩ := lv.1
  obtain ⟨-, z, hz, -, tr', mu', cm', d', sum', g3, -, own⟩ := (M.names.replied ct j).2 rp
  cases bd.1.symm.trans hz
  cases g1.inj g3 M.tabs.once nc
  have c1 := cs a; have c2 := (kn a).1
  rw [ha] at c2; rw [own a ha, ha] at c1
  have c3 := c1.inj (M.tabs.cm _ _ _ Y M.layout tw.1) M.tabs.once nc
  have op : s.ledger.Opened x.pid b j := by_contra fun n => by
    have := M.tabs.missed (.digest (.commit x.pid b (Y.S j) (sd a))) ⟨Y, M.layout, j, rfl, tw.1, by injection c3 with _ _ _ e; exact e.symm, n⟩
    rw [this] at c2; cases c2
  obtain ⟨ct', o, p, q⟩ := M.opened op
  obtain ⟨z, hz, u, -⟩ := (M.names.bound ct j).2 bd.2
  cases bd.1.symm.trans hz
  exact u ct' p q ▸ o

theorem keepsScore : KeepsScore := fun Γ X i n b sd => by
  refine Ctx.keeps_block (b := b) rfl (fun _ => rfl) fun h c Y j x m tr s L v ok msg M hb B => ?_
  generalize x.block b = u at B
  cases u <;> try exact .pure ⟨rfl, M, trivial⟩
  rename_i y ct mu cm sum
  obtain ⟨l, P, hl⟩ := Pub.every (g := X.g) fun a => Pub.dig (.commit x.pid b (Y.S (Γ.seat j b a)) (sd a))
  refine .bind (.pub calls unmoved P M.holds (.inl M.shut) fun s₁ L₁ H q kn => .unbroken fun nb => ?_)
  have M₁ := M.quiet unmoved q H.fine H.tabs
  split_ifs with e
  swap; · exact .pure ⟨rfl, M₁, trivial⟩
  have S := M₁.shown ((unmoved Γ X s L s₁ L₁ h q).2.2.2.1 _ _ _ _ _ _ B) (fun k => nb (.inl (.inl k)))
    (fun a => kn _ ((hl _).2 ⟨a, List.mem_cons_self⟩)) e
  refine .bind (.below (fun t r v w s L => w = c.shared ∧ Mid X h c n Y j x m tr b s L v ∧
    ScoreLoop X.g s L Y j x.pid tr b y ct mu cm sum sd t r) ⟨rfl, M₁, S⟩ ?_ ?_)
  swap
  · rintro r v _ s L ⟨rfl, M, I⟩
    exact .pure ⟨rfl, M, I.block⟩
  rintro k hk r v _ s L ⟨rfl, M, I⟩
  obtain ⟨l, P, -⟩ := Pub.every (g := X.g) fun p => Pub.hash (.pad x.pid b (Y.S (Γ.seat j b p)) (sd p) k)
  refine .bind (.pub calls unmoved P M.holds (.inl M.shut) fun s L H q _ => ?_)
  replace M := M.quiet unmoved q H.fine H.tabs; replace I := I.quiet h q
  obtain ⟨l, P⟩ := trace_steer X.g X.p.key mu (openedOn X.g Y j x.pid b k sd sum)
  refine .bind (.pub calls unmoved (.fips P) M.holds (.inl M.shut) fun s L H q _ => ?_)
  replace M := M.quiet unmoved q H.fine H.tabs; replace I := I.quiet h q
  refine .bind (.hash calls unmoved M.holds (.inl M.shut) fun s L H q _ => ?_)
  replace M := M.quiet unmoved q H.fine H.tabs; replace I := I.quiet h q
  split_ifs with vd
  · exact .pure ⟨rfl, M, I.void⟩
  rcases e : pickOn X.g X.p.key mu (openedOn X.g Y j x.pid b k sd sum) with _ | p
  · exact .pure ⟨rfl, M, I.void⟩
  obtain ⟨lv, tw, bd, -⟩ := I.block
  obtain ⟨ω, t1, t2⟩ := tw.2 k hk
  obtain ⟨last, op⟩ := (M.names.opened ct j).1.1 I.opened
  obtain ⟨d, g1, g2⟩ := I.content
  refine .map (M.act_score unmoved ⟨I.rest k le_rfl, ⟨_, Ledger.got_mem (M.names.held _ _ _ M.own.2.2.1)⟩, ⟨ct, Y, last, bd.1, op⟩,
    (pickOn_fit e).1, ω, t1, (M.tabs.mints _ _ t2).symm ▸ vd⟩
    ⟨ct, tr, mu, cm, d, sum, sd, Y, M.layout, bd.1, I.opened, g1, g2, I.commits, by rw [e]; rfl⟩ (lv.2 k hk).1
    fun o v s' A M' => ⟨rfl, M', I.marks A hk (pickOn_fit e).2⟩)
end Pingo.Game
