import EarnedProperties.Witness.Falls
/-! # One signer set: a session of honest parties, and an approval that parts the wins -/
noncomputable section
namespace EarnedProperties.Wit.One
open Classical Finset Function Common RimeCapped Row RimeEarned Fixed
open RimeCapped.Wit (Can Is Ora Steady can_bind can_map can_pure can_sample can_call test_bind)
variable {ρ : Row} {pr : Price} {D : RimeCapped.Draws ρ} {a : Rho × Mat} {x : Fin ρ.T → Pair} {g : (z : _) → ValA D z} {s s' : Fixed.State ρ} {l : Fin ρ.T}
  {t : Vec 6 Fq} {gid : Dig} {k : ℕ} {β : Type}

/-- The key and the name are set, and no party has fallen. -/
def Named (t : Vec 6 Fq) (gid : Dig) (s : Fixed.State ρ) : Prop := s.key = some t ∧ s.gid = some gid ∧ s.fallen = ∅
/-- A party with one state u of the caller with the empty name. -/
structure Has (v : RimeCapped.State ρ) (p : Purse ρ.K Bytes) (u : Session ρ) (cr att : ℕ) (ap fl : List Bytes) : Prop where
  (sessions : v.sessions = [u]) (owner : p.owner = [[]]) (credit : p.credit [] = cr) (sent : p.sent = fun _ => ∅) (copies : p.copies = 0)
  (att : v.books.att = att) (approved : v.approved = ap) (flagged : v.flagged = fl)
theorem round {m : Fin ρ.T → Request ρ Bytes} {A : Fin ρ.T → RimeCapped.State ρ → Purse ρ.K Bytes → Prop}
    {B : (l : Fin ρ.T) → β → RimeCapped.State ρ → Purse ρ.K Bytes → Prop} {φ : ∀ l, (m l).Reply D → β} (b : ∀ l, barred D (m l) = none)
    (step : ∀ l (v : RimeCapped.State ρ) p r v' p', v.key = some t → v.gid = some gid → A l v p →
      Can (ora g l).rel (party pr D l a (x l) (m l) (v, p)) (r, v', p') → B l (φ l r) v' p')
    (up : ∀ l v p, A l v p → A l { v with key := some t, gid := some gid } p) {r} (n : Named t gid s) (h : ∀ l, A l (s.seats l).state (s.seats l).purse)
    (c : Goes pr a x g (each _ fun l => φ l <$> call (Fixed.Move.ask l (m l))) s r s') : Named t gid s' ∧ ∀ l, B l (r l) (s'.seats l).state (s'.seats l).purse :=
  c.each (P := fun l s => A l (s.seats l).state (s.seats l).purse) (E := fun l r s => B l r (s.seats l).state (s.seats l).purse) (fun l s r s' n h c => by
    obtain ⟨r, c', rfl⟩ := c.map
    obtain ⟨v, p, k, d, rfl⟩ := goes_ask c' (b l)
    refine ⟨n, ?_, fun l' e => by simp only [update_of_ne e]; exact ⟨id, fun _ => id⟩⟩
    simp only [update_self]
    exact step l _ _ _ _ _ n.1 n.2.1 (by have := up l _ _ h; rwa [← n.1, ← n.2.1] at this) d) n h
theorem Has.up {v p u cr att ap fl} (h : Has (ρ := ρ) v p u cr att ap fl) : Has { v with key := some t, gid := some gid } p u cr att ap fl :=
  ⟨h.sessions, h.owner, h.credit, h.sent, h.copies, h.att, h.approved, h.flagged⟩
theorem Has.get {v p u cr att ap fl} (h : Has (ρ := ρ) v p u cr att ap fl) : v.sessions.getD 0 .gone = u := by rw [h.sessions]; rfl
theorem Has.owns {v p u cr att ap fl} (h : Has (ρ := ρ) v p u cr att ap fl) : p.Owns 0 [] := by rw [Purse.Owns, h.owner]; rfl
/-- A request of the base that (E0) lets pass. -/
theorem base {O : Ora D} {y m v} {p : Purse ρ.K Bytes} {r w} (c : Can O.rel (party pr D l a y (.base [] m) (v, p)) r) (e : turned D p [] m = none) (k : Is O.rel (step D l a y m v) w) :
    r = (w.1, w.2, after pr D p [] m w.1) := by
  rw [party, e] at c
  obtain ⟨_, d, rfl⟩ := can_map.1 c
  rw [k.eq _ d]
/-- What all parties share after Reveal. -/
structure Shared (g : (z : _) → ValA D z) (gid : Dig) (e : Fin ρ.J) (sds : Fin ρ.T → Seed) (u : Fin ρ.T → Revealed ρ) : Prop where
  same : ∃ list S lows mu, ∃ live : Fin ρ.K → ρ.Fine, ∃ I : Fin ρ.K → Places ρ.m, (∀ l, (u l).list = list ∧ (u l).S = S ∧ (u l).lows = lows ∧ (u l).mu = mu ∧ (u l).live = (fun j => some (live j)) ∧
    ∀ j, ∃ y, (u l).kept j = some ⟨e, I j, y⟩) ∧ ∀ l, (g (.inr (.inl (.high gid l (sds l))))).1 = (list l).2
theorem goes_reveals (S : Steady D k) (f : ∀ z, g z ∈ (lawA D z).support) (pl : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) {extra msg e sds}
    (c : Goes pr a x g (reveals D extra gid msg e) (Fixed.start ∅) sds s) : Named (∑ l, images a x l + extra) gid s ∧
      ∃ u, Shared g gid e sds u ∧ ∀ l, Has (s.seats l).state (s.seats l).purse (.revealed (u l)) (min pr.C ρ.K) ρ.K [msg] [] := by
  obtain ⟨cm, s1, c1, c⟩ := (goes_named c).bind
  obtain ⟨n1, h1⟩ := round (t := ∑ l, images a x l + extra) (gid := gid) (m := fun _ => .base [] .commit)
    (A := fun _ v p => v.sessions = [] ∧ v.books.att = 0 ∧ v.approved = [] ∧ v.flagged = [] ∧ p = .empty)
    (B := fun l r v p => ∃ tk u, (ora g l).commit l a.2 gid tk = some (r, u) ∧ Has v p (.committed u) 0 0 [] []) (fun _ => rfl)
    (fun l v p r v' p' _ hg ⟨a1, a2, a3, a4, a5⟩ d => by
      rw [party, show turned D p [] .commit = none from rfl] at d
      obtain ⟨w, d, e⟩ := can_map.1 d
      obtain ⟨_, tk, -, rfl⟩ := RimeCapped.Wit.can_answer_commit (x := x l) hg d
      obtain ⟨⟨b, u⟩, kk⟩ := Option.ne_none_iff_exists'.1 (S.commit (fits f l) l a.2 gid tk)
      rw [kk] at e; cases e; subst a5
      exact ⟨tk, u, kk, by simp [a1], rfl, rfl, rfl, rfl, a2, a3, a4⟩) (fun _ _ _ h => h) ⟨rfl, rfl, rfl⟩ (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) c1
  choose tk u kk h1 using h1
  have z (l) := RimeCapped.Wit.commit_facts (kk l)
  obtain ⟨sd, s2, c2, c⟩ := c.bind
  generalize hl : (fun l => ((cm l).1, (cm l).2.1)) = list at c2
  generalize ∑ l, (cm l).2.2 = sums at c2
  have own (l) : list l = ((u l).cm, (u l).cm') := by rw [← hl]; exact Prod.ext (z l).1 (z l).2.1
  obtain ⟨n2, h2⟩ := round (m := fun _ => .base [] (.open 0 list sums)) (A := fun l v p => Has v p (.committed (u l)) 0 0 [] [])
    (B := fun l r v p => r = (u l).sd ∧ ∃ first, Has v p (.opened ⟨u l, first, list, sums, g (.inr (.inl (.view gid list sums)))⟩) (min pr.C ρ.K) ρ.K [] [])
    (fun _ => rfl) (fun l v p r v' p' _ hg H d => by
      cases base d (if_pos H.owns) (RimeEarned.Wit.is_step_open hg H.get sums (own l))
      exact ⟨rfl, _, by simp only [H.sessions]; rfl, H.owner, by simp [after, Purse.earn, H.credit], H.sent, H.copies, by simp [Books.drawn, Books.opened, H.att],
        H.approved, H.flagged⟩) (fun _ _ _ => Has.up) n1 h1 c2
  obtain rfl : sd = fun l => (u l).sd := funext fun l => (h2 l).1
  choose first h2 using fun l => (h2 l).2
  obtain ⟨lows, lo⟩ : ∃ lows, ∀ l, (ora g l).lows gid list (fun l => (u l).sd) = some lows := by
    obtain ⟨lows, lo⟩ := Option.isSome_iff_exists.1 (isSome_every.2 fun l => show ((if (g (.inr (.inl (.low gid l (u l).sd)))).1 = (list l).1 then some () else none).bind
      fun _ => (g (.inr (.inl (.low gid l (u l).sd)))).2).isSome by rw [test_bind (by rw [own]; exact (z l).2.2.2.2.1.symm)]; exact S.low (fits f l) ..)
    exact ⟨lows, fun _ => lo⟩
  choose I hI using fun j => Option.isSome_iff_exists.1 (pl a.2 (Row.low (sums j) - ∑ l, lows l j)
    (g (.inr (.inl (.order (g (.inr (.inl (.view gid list sums)))) (fun l => (u l).sd) j)))) e)
  obtain ⟨kept, s3, c3, c⟩ := c.bind
  obtain ⟨n3, h3⟩ := round (φ := fun _ => id) (m := fun _ => .base [] (.refine 0 (fun l => (u l).sd) fun _ => some e))
    (A := fun l v p => Has v p (.opened ⟨u l, first l, list, sums, g (.inr (.inl (.view gid list sums)))⟩) (min pr.C ρ.K) ρ.K [] [])
    (B := fun l _ v p => ∃ kp, (∀ j, ∃ y, kp j = some ⟨e, I j, y⟩) ∧
      Has v p (.refined ⟨⟨u l, first l, list, sums, g (.inr (.inl (.view gid list sums)))⟩, lows, kp⟩) (min pr.C ρ.K) ρ.K [] [])
    (fun _ => rfl) (fun l v p r v' p' _ hg H d => by
      have e' := base d (if_pos H.owns) (RimeCapped.Wit.is_answer_refine _ l a (x l) hg H.get _ _)
      simp only [Ora.refine, lo l, Option.bind_some, Option.map_some, RimeCapped.State.took, Option.elim_some] at e'
      cases e'
      refine ⟨_, fun j => ?_, by simp only [H.sessions]; rfl, H.owner, H.credit, H.sent, H.copies, H.att, H.approved, H.flagged⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (S.draws.2.1 a.2 ((u l).y j) (I j) (g (.inr (.inl (.draw (u l).tk 1 j)))))
      simp only [Ora.kept, Option.bind_some, Ora.of, hI, hy, Option.map_some]
      exact ⟨_, rfl⟩) (fun _ _ _ => Has.up) n2 h2 c3.unmapped
  choose kp hk h3 using h3
  obtain ⟨n4, h4⟩ := round (m := fun _ => .base [] (.reveal 0 msg fun j => some (∑ l, ((kept l).bind (· j)).getD 0)))
    (A := fun l v p => Has v p (.refined ⟨⟨u l, first l, list, sums, g (.inr (.inl (.view gid list sums)))⟩, lows, kp l⟩) (min pr.C ρ.K) ρ.K [] [])
    (B := fun l r v p => r = (u l).sd' ∧ Has v p (.revealed ⟨⟨⟨u l, first l, list, sums, g (.inr (.inl (.view gid list sums)))⟩, lows, kp l⟩,
      (ora g l).mu (.of a (∑ l, images a x l + extra)) msg, fun j => some (∑ l, ((kept l).bind (· j)).getD 0)⟩) (min pr.C ρ.K) ρ.K [msg] [])
    (fun _ => rfl) (fun l v p r v' p' ht _ H d => by
      have e' := base d (if_pos H.owns) (RimeCapped.Wit.is_reveal _ l a (x l) ht H.get _ _)
      rw [if_pos fun j _ => by obtain ⟨y, hy⟩ := hk l j; simp only [hy, Option.isSome_some]] at e'
      cases e'
      exact ⟨rfl, by simp only [H.sessions]; rfl, H.owner, H.credit, H.sent, H.copies, H.att, congrArg (msg :: ·) H.approved, H.flagged⟩) (fun _ _ _ => Has.up) n3 h3 c
  refine ⟨n4, _, ⟨list, sums, lows, take 64 (g (.inl (take 64 (g (.inl (PK.of a (∑ l, images a x l + extra)).encode)) ++ msg))),
    fun j => ∑ l, ((kept l).bind (· j)).getD 0, I, fun l => ?_, fun l => ?_⟩, fun l => (h4 l).2⟩
  · exact ⟨rfl, rfl, rfl, by simp only [Ora.mu, Ora.of], rfl, hk l⟩
  · rw [(h4 l).1, own]; exact (z l).2.2.2.2.2.1.symm
theorem goes_session (S : Steady D k) (f : ∀ z, g z ∈ (lawA D z).support) (pl : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) {msg e j r} (cap : 1 ≤ pr.cap)
    (due : pr.D ≤ min pr.C ρ.K) (c : Goes pr a x g (session D gid msg e j) (Fixed.start ∅) r s) : s.fallen = ∅ ∧ ∃ input c, ∀ l, (∃ z, r l = .sent [z]) ∧
      ∃ first ready y, (s.seats l).state.sessions = [.flagged first ready] ∧ ready j = some y ∧ y.input = input ∧ y.c = c := by
  obtain ⟨sds, s1, c1, c⟩ := c.bind
  obtain ⟨n1, u, ⟨list, sums, lows, mu, live, I, sh, hi⟩, h1⟩ := goes_reveals S f pl c1
  obtain ⟨pads, pa⟩ : ∃ pads, ∀ l, (ora g l).highs gid list sds = some pads := by
    obtain ⟨pads, pa⟩ := Option.isSome_iff_exists.1 (isSome_every.2 fun l => show ((if (g (.inr (.inl (.high gid l (sds l))))).1 = (list l).2 then some () else none).bind
      fun _ => (g (.inr (.inl (.high gid l (sds l))))).2).isSome by rw [test_bind (hi l)]; exact S.high (fits f l) ..)
    exact ⟨pads, fun _ => pa⟩
  let w := highs a.2 e (I j) (sums j - ∑ l, pad (lows l j) (pads l j).1) (live j - ∑ l, (pads l j).2)
  obtain ⟨ch, hc⟩ : ∃ ch, ∀ l, (ora g l).ch mu w = ch := ⟨sampleInBall (g (.inl (take 48 (g (.inl (mu ++ w1Encode w)))))), fun _ => rfl⟩
  obtain ⟨_, s2, c2, c⟩ := c.bind
  obtain ⟨_, c2⟩ := c2.discard
  obtain ⟨n2, h2⟩ := round (φ := fun _ => id) (m := fun _ => .base [] (.sign 0 sds)) (A := fun l v p => Has v p (.revealed (u l)) (min pr.C ρ.K) ρ.K [msg] [])
    (B := fun l _ v p => ∃ ready y fl, ready j = some y ∧ y.input = mu ++ w1Encode w ∧ y.c = ch ∧ Has v p (.flagged (u l).first ready) (min pr.C ρ.K) ρ.K [msg] fl)
    (fun _ => rfl) (fun l v p r v' p' _ hg H d => by
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := sh l
      have e' := base d (if_pos H.owns) (RimeCapped.Wit.is_answer_sign _ l a (x l) hg H.get _)
      simp only [Ora.sign, e1, pa l, Option.bind_some, Option.map_some, RimeCapped.State.took, Option.elim_some] at e'
      cases e'
      obtain ⟨y, hy⟩ := e6 j
      refine ⟨_, ⟨I j, y, mu ++ w1Encode w, ch⟩, _, ?_, rfl, rfl, by simp only [H.sessions]; rfl, H.owner, H.credit, H.sent, H.copies, H.att, H.approved, rfl⟩
      simp only [Ora.ready, e2, e3, e4, e5, hy, Option.bind_some]
      rw [test_bind ⟨(S.tests.2 _ _).1, S.tests.1 _ _⟩, hc]) (fun _ _ _ => Has.up) n1 h1 c2.unmapped
  choose ready y fl hy e1 e2 h2 using h2
  obtain ⟨n3, h3⟩ := round (φ := fun _ => id) (m := fun _ => .respond [] 0 [j]) (A := fun l v p => Has v p (.flagged (u l).first (ready l)) (min pr.C ρ.K) ρ.K [msg] (fl l))
    (B := fun l r v _ => (∃ z, r = .sent [z]) ∧ v.sessions = [.flagged (u l).first (ready l)]) (fun _ => rfl) (fun l v p r v' p' _ _ H d => by
      rw [party, if_neg (not_not.2 H.owns), if_neg (by rw [Purse.Short, H.credit, List.length_singleton, one_mul]; exact not_lt.2 due)] at d
      obtain ⟨_, d, e⟩ := can_map.1 d
      obtain rfl := (RimeCapped.Wit.is_take _ H.get (o := some ([(y l).y.1 + scale (y l).c (RimeCapped.whole (x l)).1],
          { v with books := v.books.answered ((u l).first + j) (y l).I (y l).c })) (.sbind (if_pos ⟨⟨by simp, by simp, by simpa [H.sent] using cap, by simp [H.sent]⟩,
            by simp [hy]⟩) (by
        simp only [List.mapM_cons, List.mapM_nil, StateT.run_bind, StateT.run_pure, pure_bind]
        exact Is.obind (p := give D (x l) (u l).first (ready l) j v) (u := fun z => some ([z.1], z.2)) (o := some (_, _)) (.sbind (hy l) (.opure _))
          fun _ _ => .opure _))).eq _ d
      cases e
      exact ⟨⟨_, rfl⟩, H.sessions⟩) (fun _ _ _ => Has.up) n2 h2 c.unmapped
  exact ⟨n3.2.2, _, _, fun l => ⟨(h3 l).1, _, _, _, (h3 l).2, hy l, e1 l, e2 l⟩⟩
theorem goes_approver (S : Steady D k) (f : ∀ z, g z ∈ (lawA D z).support) (pl : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) {i y msg e cs o} (hx : ∀ l, x l = y)
    (c : Goes pr a x g (approver D i y gid msg e (a, cs)) (Fixed.start ∅) o s) : o = blanked (fun y => g (.inl y)) a msg ∧ s.key = some 0 ∧ s.fallen = {i}ᶜ ∧
      (s.seats i).state.books.att = ρ.K ∧ (s.seats i).purse.copies = 0 ∧ (s.seats i).state.approved = [msg] ∧ (s.seats i).state.flagged = [] := by
  obtain ⟨_, s1, c1, c⟩ := Leads.bind c
  obtain ⟨_, c1⟩ := c1.discard
  obtain ⟨n, u, -, h⟩ := goes_reveals S f pl c1
  obtain ⟨_, s2, c2, c⟩ := c.bind
  obtain ⟨_, c2⟩ := c2.discard
  obtain ⟨-, rfl⟩ := goes_falls (W := {i}ᶜ) (val := fun _ => ()) (fun l s v s' c => by
    simp only [mem_compl, mem_singleton, ite_not]
    split_ifs at c ⊢
    · exact ⟨trivial, c.pure.2⟩
    · obtain ⟨_, d⟩ := c.discard
      cases d.call; exact ⟨trivial, rfl⟩) c2
  obtain ⟨e', A⟩ := Leads.blank goes_hash (.refl _) c
  obtain ⟨a1, a2, a3, a4⟩ := A.seat i
  exact ⟨e', A.top.1.trans (n.1.trans (by simp [images, hx])), A.top.2.2.trans (by simp [n.2.2]), a1 ▸ (h i).att, a4 ▸ (h i).copies, a2.trans (h i).approved,
    a3.trans (h i).flagged⟩
theorem fallsPlay : FallsPlay := by
  refine ⟨fun ρ pr D k gid msg e S pl => ⟨fun j cap due => sees_one S fun a x g f r s c => goes_session S f pl cap due c, fun cp i x hx hK => ?_⟩, fun x => ?_⟩
  · have ends {w} {g : (z : _) → ValA D z} (f : ∀ z, g z ∈ (lawA D z).support) {b} (c : Can (By g) (playWith pr D ∅ (approver D i x gid msg e)
        fun o s y => #(s.clear cp w o.1 y)ᶜ ≤ ρ.T - 1) b) : ∃ (s : Fixed.State ρ) (y : Bytes), (b ↔ #(s.clear cp w msg y)ᶜ ≤ ρ.T - 1) ∧ s.fallen = {i}ᶜ ∧
          (s.seats i).state.books.att = ρ.K ∧ (s.seats i).purse.copies = 0 ∧ (s.seats i).state.approved = [msg] ∧ (s.seats i).state.flagged = [] := by
      rcases can_play c with ⟨m, -⟩ | ⟨a, y, m, o, s, c, c'⟩
      · exact absurd m S.search
      obtain ⟨rfl, e1, e2⟩ := goes_approver S f pl (fun l => by
        have := RimeCapped.Wit.mem_search (m l); rw [hx] at this; exact Option.some.inj ((PMF.mem_support_pure_iff _ _).1 this)) c
      obtain ⟨z, q⟩ := can_end e1 c'
      exact ⟨s, z, q, e2⟩
    rw [Fixed.chance_eq, Fixed.chance_eq, worth_one fun g f b c => ?_, worth_zero fun g f b c h => ?_]
    · exact ⟨rfl, rfl⟩
    · obtain ⟨s, y, q, e1, -, -, e4, -⟩ := ends f c
      refine none_clear (fun l z => ?_) (Nat.sub_lt i.pos one_pos) (q.1 h)
      obtain ⟨z1, -, -, z4⟩ := mem_clear.1 z
      obtain rfl : l = i := by simpa [e1] using z1
      simp [e4] at z4
    · obtain ⟨s, y, q, e1, e2, e3, -, e5⟩ := ends f c
      exact q.2 (small (l := i) (mem_clear.2 ⟨by simp [e1], e2 ▸ hK, e3 ▸ Nat.zero_le _, by simp [e5]⟩) le_rfl)
  · obtain ⟨D, S, pl⟩ := RimeEarned.Wit.plays.2
    refine ⟨{ D with piece := pure (some x) }, ⟨fun o ho => ?_, S.draws, S.tests, S.room⟩, rfl, pl, by decide, by decide⟩
    exact ⟨x, (PMF.mem_support_pure_iff _ _).1 ho, fun _ => trivial⟩
end EarnedProperties.Wit.One
