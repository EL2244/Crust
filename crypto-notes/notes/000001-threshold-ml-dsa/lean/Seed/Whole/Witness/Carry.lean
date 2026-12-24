import Seed.Whole.Witness.Events
/-! # A third event can be reached: kept tails that are not points of the true sharing -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Whole
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Real Seed.Witness.Session
open Seed.Session.Frame (Safe Book hshare hparts hstream hdealing truePairs)
section General
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] {N B : ℕ} {ε η : ℝ}
  {sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg} {sd : Pr ⊕ P → Ss}
  {w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {real : Bool} {z : Draws w Dg Y}
  {proc : F → Pr} {s₀ : Sg} {c₀ : Rn} {s : S}
variable (w Dg Y Ss O proc s₀ c₀ s) in
/-- All join and deal. The part of i for l₀ is moved by ζ and handed out, and the member at x is led past the echo on
copies of its own statement. -/
def twister (i l₀ x : F) (ζ : p.Row) : SAdversary w Dg Y Ss O Rn Sg Unit :=
  behind proc s₀ c₀ (opening takes proc (p.committee s) i fun xJ aD => .ret (xJ, aD)) fun b =>
    match handout (b.2 i) with
    | none => .ret ()
    | some d =>
      let u : Option (Part p (τ w Dg)) := (d.2 l₀).map fun u => (u.1, u.2.map (· + (ζ, 0)))
      .ask (.kem (.game (.hash (.part u)))) fun a : Option Dg =>
        let d' : Handout w Dg := ((Function.update d.1.1 l₀ (a.getD (choice ‹_›)), d.1.2), Function.update d.2 l₀ u)
        (hand Y Ss O proc c₀ i d' s₀ (((p.committee s).erase i).erase x).toList).bind fun _ =>
        .ask (.round (proc x) (fun a => if a = i then only i d' x a else Dig.deliver b.2 (p.committee s) x a)
          (fun _ => s₀) c₀) fun o : Option (Post p (τ w Dg)) × Option Sg =>
        .ask (.round (proc x) (fun _ => o.1.map fun y => (y.2.1, none, none)) (fun _ => s₀) c₀) fun _ =>
        .ask (.round (proc x) (fun _ => some (.echo, none, none)) (fun _ => s₀) c₀) fun _ => .ret ()
theorem round_after {xs π x sg m y} (e : sOut sig (keysOf sig sd) w' z (Witness.Session.sAfter sig sd w' z xs) π x sg =
    some (m, y)) : (sHost sig sd w' real z (.round π x sg c₀) xs).1.1 = some y ∧
    (Witness.Session.sAfter sig sd w' z (.round π x sg c₀ :: xs)).book = (Witness.Session.sAfter sig sd w' z xs).book ∧
    (Witness.Session.sAfter sig sd w' z (.round π x sg c₀ :: xs)).mem =
      Function.update (Witness.Session.sAfter sig sd w' z xs).mem π m := by
  rw [show Witness.Session.sAfter sig sd w' z (.round π x sg c₀ :: xs) =
    sStep sig (keysOf sig sd) w' z (Witness.Session.sAfter sig sd w' z xs) (.round π x sg c₀) from rfl]
  simp only [sHost, sReply, sStep, e, Option.map_some, and_self]
/-- The share of a point at l₀ in the value at x of the fitted polynomial, cut at degree f. -/
def cutAt (f : ℕ) (J : Finset F) (l₀ x : F) : F := at' f (fun n => (Lagrange.basis J id l₀).coeff n) x
theorem cut_misses {f : ℕ} {J : Finset F} {l₀ : F} (hl : l₀ ∈ J) (hJ : f + 1 < #J) :
    ∃ x ∈ J, cutAt f J l₀ x ≠ if x = l₀ then 1 else 0 := by
  by_contra! n
  have e := n l₀ hl
  rw [cutAt, ← through_poly (g := at' f _) ⟨_, fun _ => rfl⟩ (J := J.erase l₀) (by rw [card_erase_of_mem hl]; omega),
    through_congr (y := at' f _) (y' := fun _ => 0) fun a ha => (n a (mem_of_mem_erase ha)).trans (if_neg (ne_of_mem_erase ha))] at e
  simp [through] at e
theorem twister_runs (hw : w'.Ok N B ε η) (h : Team w' proc (p.committee s) s) (c : Code w' Dg)
    (blind : ∀ g, w'.base.check g = 0) (all : ∀ b v m g, (sig b).verify v m g)
    (one : ∀ π, proc (w.point π) = π) (att : ∀ π, w.attempt π = s) (ha : w'.attempt = w.attempt)
    (hp : w'.point = w.point) {i l₀ x : F} (hb : i ∈ w'.base.low (p.T s) (p.committee s))
    (hl : l₀ ∈ (p.committee s).erase i) (hs : l₀ ∉ w'.base.streamed s (p.committee s) i)
    (hx : x ∈ (p.committee s).erase i)
    (off : cutAt (p.f s) ((p.committee s).erase i) l₀ x ≠ if x = l₀ then 1 else 0) {ζ : p.Row} {v : V}
    (hζ : (ζ.1 v).1.2 ≠ 0) : ∃ o, Runs (sHost sig sd w' real z) (twister Y w Dg Ss O proc s₀ c₀ s i l₀ x ζ) [] o ∧
      FalseCarry (z.to w') (Witness.Session.sAfter sig sd w' z o.2) ∧
        (Witness.Session.sAfter sig sd w' z o.2).book.corrupt = ∅ := by
  obtain ⟨St, H, out, t0, e0, sv, lift⟩ := behind_runs (real := real) sd w' z proc s₀ c₀ (fun _ _ _ _ => all ..) one ha hp
    (Inbox p (τ w Dg) × (F → Option (Post p (τ w Dg))))
  obtain ⟨t1, xJ, n1, -, r1⟩ := opening_runs (j := i) hw sv h c (t0 := t0) (by rw [e0]; rfl)
  set M := p.committee s
  set r := runOf' w' proc M s
  set z₀ := Dig.pull c (z.to w')
  have hi : i ∈ M := (hw.low _ _ h.many).1 hb
  have xM := mem_of_mem_erase hx
  have mem : w'.membersOf r = M := h.members
  have n0 : l₀ ∉ w'.nodesOf r i := fun a =>
    (mem_insert.1 a).elim (fun e => hw.zero s (e ▸ mem_of_mem_erase hl)) fun a => hs (mem ▸ a)
  set u : Option (Part p (τ w Dg)) := (hparts z₀ r i l₀).map fun u => (u.1, u.2.map (· + (ζ, 0)))
  set d' := moved (z := z) c r i l₀ ζ
  set m₀ : Member p (τ w' Dg) := { last := some .deal, joins := r.2 }
  let pt (l : F) : p.Row := (hshare z₀ r i l).1 + if l = l₀ then ζ else 0
  have jn : ∀ a ∈ M, r.2 a = some (w'.keys (proc a)) := fun a ha => if_pos ha
  -- what a round of an honest member reads
  have rd : ∀ l ∈ M, ∀ σ : State w' Dg, σ.book = {} → (σ.mem (proc l)).last ≠ some .join →
      (σ.mem (proc l)).joins = r.2 → ∀ X : Inbox p (τ w Dg), sOut sig (keysOf sig sd) w' z σ (proc l) X (fun _ => s₀) =
        Session.round (plan (w := w') (z.to w')) (env (w := w') (z.to w') (proc l) r.2) (σ.mem (proc l))
          (filt (w := w) sig sd w' z σ (proc l) X fun _ => s₀) ∧ ∀ a ∈ M, ∀ y, X a = some y →
        OneName (keysOf sig sd) y.1 → Parses (w := w') (z.to w') s y.1 →
          filt (w := w) sig sd w' z σ (proc l) X (fun _ => s₀) a = some y := fun l lM σ b nj j X =>
    ⟨j ▸ sOut_eq (by rw [b]; exact notMem_empty _) (by rw [b]; exact notMem_empty _) nj, fun a ha y e on pa =>
      filt_eq nj (j ▸ jn a ha) e on (all ..) (by rw [(h.proc l lM).1]; exact pa)⟩
  set x1 : List (SCall w Dg O Rn Sg) := .kem (.game (.hash (.part u))) :: out t1
  have e1 : Witness.Session.sAfter sig sd w' z x1 = Witness.Session.sAfter sig sd w' z (out t1) := kem_after id _
  obtain ⟨x2, r2, b2, q2, k2⟩ := hand_runs (real := real) (c₀ := c₀) (sig := sig) (sd := sd) (z := z) (i := i) (d := d')
    (g := s₀) (b := {}) (m₀ := m₀) (Q := fun l m => m.joins = r.2 ∧ m.last = some .state ∧
      m.held = fun a => if a = i then some (d'.1, some (pt l)) else none) (fun l a => (h.proc l a).2)
    ((M.erase i).erase x).toList x1 (nodup_toList _) (fun l a => mem_of_mem_erase (mem_of_mem_erase (mem_toList.1 a)))
    (e1 ▸ n1.book) (fun l a => e1 ▸ n1.mem l (mem_of_mem_erase (mem_of_mem_erase (mem_toList.1 a))))
    fun l a σ hb hm => by
      have a := mem_of_mem_erase (mem_toList.1 a)
      obtain ⟨g1, g2⟩ := rd l (mem_of_mem_erase a) σ hb (by rw [hm]; nofun) (by rw [hm]) (only i d' l)
      rw [hm, round_state rfl] at g1
      refine ⟨_, _, g1, rfl, rfl, funext fun a' => ?_⟩
      split_ifs with e
      · subst e
        have rc := receives_moved hw h c blind hi a (fun n => absurd n n0) _
          (g2 _ hi _ (if_pos rfl) nofun (moved_parses (r := r) c (mem_of_mem_erase hl) ζ))
        exact (congrArg (Option.map (·.1)) rc).trans rfl
      · simp [receive, filt, verified, only, e]
  have s2 : ∀ l ∈ M, l = i ∨ l = x → (Witness.Session.sAfter sig sd w' z x2).mem (proc l) = m₀ := fun l a e =>
    (k2 l a (by rcases e with rfl | rfl <;> simp)).trans (e1 ▸ n1.mem l a)
  set q := plan (w := w') (z.to w')
  set e := env (w := w') (z.to w') (proc x) r.2
  have es : e.s = s := (h.proc x xM).1
  have me : ∀ m : Member p (τ w' Dg), m.joins = r.2 → members e m = M := fun m j => by
    rw [members, es, j]; exact mem
  -- the statement of x
  set X1 : Inbox p (τ w Dg) := fun a => if a = i then only i d' x a else
    Dig.deliver (Dig.image (w := w') c (z.to w') s (deals (w := w') z₀ r M)) M x a
  obtain ⟨g1, g2⟩ := rd x xM _ b2 (by rw [s2 x xM (.inr rfl)]; nofun) (by rw [s2 x xM (.inr rfl)]) X1
  set Y1 := filt (w := w) sig sd w' z (Witness.Session.sAfter sig sd w' z x2) (proc x) X1 fun _ => s₀
  have rc : ∀ a ∈ M, ∃ y : Dealing (F := F) (τ w' Dg) × p.Row, receive q e m₀ Y1 a = some ((y.1, some y.2), some true) ∧
      (a = i → y = (d'.1, pt x)) := fun a ha => by
    by_cases c1 : a = i
    · subst c1
      have rc := receives_moved hw h c blind hi hx (fun n => absurd n n0) _ (g2 _ hi _
        ((if_pos rfl).trans (if_pos rfl)) nofun (moved_parses (r := r) c (mem_of_mem_erase hl) ζ))
      exact ⟨(d'.1, pt x), rc, fun _ => rfl⟩
    have y1 : Y1 a = some (.deal (dgD (w := w') c (z.to w').hash s (hdealing (w := w') z₀ r a)),
        hparts (w := w') z₀ r a x, none) :=
      g2 a ha _ ((if_neg c1).trans ((Dig.body_image ..).trans (if_pos ha))) nofun fun _ n => if_neg n
    by_cases c2 : a = x
    · subst c2
      refine ⟨(dgD c (z.to w').hash s (hdealing z₀ r a), (sharing q e m₀ e.me).1), ?_, fun n => absurd n c1⟩
      simp only [receive, y1, me m₀ rfl, if_neg (not_not.2 ha), if_pos (show a = e.me from (h.proc a ha).2.symm)]
    · refine ⟨(_, _), receives hw h c blind ha (mem_erase.2 ⟨Ne.symm c2, xM⟩) 0 _ _ _ (fun _ => rfl) rfl
        (by simp only [Prod.mk_zero_zero, add_zero, Option.map_id']; rfl) ?_ y1, fun n => absurd n c1⟩
      change _ = dgHdr c _ s (hparts _ r a) x
      rw [dgHdr, if_pos xM, Dig.hparts_off (j := c.free s x) (c.free_out _ _ xM).1]
      rfl
  choose! y hy hyi using rc
  have rn : ∀ a ∉ M, receive q e m₀ Y1 a = none := fun a ha => by
    unfold receive
    split
    · exact if_pos (by rw [me m₀ rfl]; exact ha)
    · rfl
  set m1 : Member p (τ w' Dg) := { m₀ with last := some .state, held := fun a => (receive q e m₀ Y1 a).map (·.1) }
  set st : F → Option (Bool × Dg) := fun a => (receive q e m₀ Y1 a).bind fun t => t.2.map (·, q.id (runOf q e m₀) a t.1.1)
  have o1 := g1.trans (show _ = some (m1, .run (runOf q e m₀), .state st, fun _ => none, fun _ => none) by
    rw [s2 x xM (.inr rfl)]; exact round_state rfl)
  obtain ⟨a1, a2, a3⟩ := round_after (real := real) (c₀ := c₀) o1
  set x3 : List (SCall w Dg O Rn Sg) := .round (proc x) X1 (fun _ => s₀) c₀ :: x2
  have m3 : (Witness.Session.sAfter sig sd w' z x3).mem (proc x) = m1 := by rw [a3, Function.update_self]
  -- the count
  obtain ⟨g3, g4⟩ := rd x xM _ (a2.trans b2) (by rw [m3]; nofun) (by rw [m3]) fun _ => some (.state st, none, none)
  set Y2 := filt (w := w) sig sd w' z (Witness.Session.sAfter sig sd w' z x3) (proc x)
    (fun _ => some (.state st, none, none)) fun _ => s₀
  have y2 : ∀ a ∈ M, Y2 a = some (.state st, none, none) := fun a ha => g4 a ha _ rfl nofun fun j n => by
    simp only [st, rn j n, Option.bind_none]
  have sd' : ∀ a ∈ M, ∀ b, Session.said q e m1 Y2 a (y a).1 b = if b then M else ∅ := fun a ha b => by
    ext j
    rw [Session.said, me m1 rfl, mem_filter]
    by_cases hj : j ∈ M
    · cases b <;> simp [hj, y2 j hj, st, hy a ha, runOf, m1]
    · cases b <;> simp [hj]
  let tl (a : F) : ℕ × Finset F := if a ∈ M then (#M, ∅) else (0, ∅)
  let m2 : Member p (τ w' Dg) := { m1 with
    tally := tl, counted := fun a => if a ∈ M then some (y a).1 else none, last := some .echo }
  have dl : ∀ m : Member p (τ w' Dg), m.counted = m2.counted → dealers e m = M := fun m j => by
    rw [dealers, es, j]
    ext a
    simp [dom, m2, M]
  have o2 : ∃ t, Session.round q e m1 Y2 = some (m2, t) := by
    have t2 : (fun a => ((m1.held a).map (·.1)).filter fun _ => p.T e.s ≤ (tl a).1 ∧ (tl a).2 = ∅) = m2.counted := by
      funext a
      by_cases ha : a ∈ M
      · simp [m1, m2, hy a ha, tl, ha, es, h.many]
      · simp [m1, m2, rn a ha, ha]
    change ∃ t, answer q e m1 Y2 = _
    rw [answer_quiet (tl := tl) (fun a n => by
        by_cases ha : a ∈ M
        · simp [m1, hy a ha] at n
        · simp [tl, ha]) (fun a d n => by
        by_cases ha : a ∈ M
        · obtain rfl : ((y a).1, some (y a).2) = d := by simpa [m1, hy a ha] using n
          simp [tl, ha, sd' a ha]
        · simp [m1, rn a ha] at n) fun a => by simp only [tl]; split_ifs <;> rfl]
    simp only [settle, t2]
    have d1 := dl { m1 with tally := tl, counted := m2.counted } rfl
    rw [if_neg (by rw [d1, es]; exact not_lt.2 h.many), if_pos (by rw [missing, d1, es]; simp [M])]
    exact ⟨_, rfl⟩
  obtain ⟨t2, o2⟩ := o2
  obtain ⟨-, a5, a6⟩ := round_after (real := real) (c₀ := c₀) (g3.trans (m3 ▸ o2))
  set x4 : List (SCall w Dg O Rn Sg) := .round (proc x) (fun _ => some (.state st, none, none)) (fun _ => s₀) c₀ :: x3
  have m4 : (Witness.Session.sAfter sig sd w' z x4).mem (proc x) = m2 := by rw [a6, Function.update_self]
  -- the echo
  obtain ⟨g5, g6⟩ := rd x xM _ (a5.trans (a2.trans b2)) (by rw [m4]; nofun) (by rw [m4]) fun _ => some (.echo, none, none)
  let m5 : Member p (τ w' Dg) := { m2 with last := some .coin, passed := true }
  obtain ⟨t3, o3⟩ : ∃ t, Session.round q e m2 (filt (w := w) sig sd w' z (Witness.Session.sAfter sig sd w' z x4) (proc x)
      (fun _ => some (.echo, none, none)) fun _ => s₀) = some (m5, t) := by
    change ∃ t, coin q e m2 _ = _
    rw [coin, if_neg (not_lt.2 ?_)]
    · exact ⟨_, rfl⟩
    rw [me m2 rfl, es]
    exact h.many.trans (card_le_card fun a ha => mem_filter'.2 ⟨ha, _, g6 a ha _ rfl nofun trivial⟩)
  obtain ⟨-, a8, a9⟩ := round_after (real := real) (c₀ := c₀) (g5.trans (m4 ▸ o3))
  set x5 : List (SCall w Dg O Rn Sg) := .round (proc x) (fun _ => some (.echo, none, none)) (fun _ => s₀) c₀ :: x4
  refine ⟨((), x5), lift _ _ t1 _ _ (r1 _ _ (Runs.ret ..)) ?_, ?_, by rw [a8, a5, a2, b2]⟩
  · dsimp only
    have ho : handout (w := w) (Dig.image (w := w') c (z.to w') s (deals (w := w') z₀ r M) i) =
        some (dgD c (z.to w').hash s (hdealing z₀ r i), hparts (w := w') z₀ r i) := by
      simp only [Dig.image, deals, Witness.Session.each, if_pos hi]; rfl
    rw [ho]
    refine Runs.ask ?_
    rw [kem_host id]
    have ed : d' = ((Function.update (dgD c (z.to w').hash s (hdealing z₀ r i)).1 l₀ (z.hash (.part u)),
      (dgD c (z.to w').hash s (hdealing z₀ r i)).2), Function.update (hparts z₀ r i) l₀ u) := rfl
    change Runs _ ((hand Y Ss O proc c₀ i ((Function.update _ l₀ (z.hash (.part u)), _), _) s₀ _).bind _) x1 _
    erw [← ed]
    refine (Tree.lawWith_bind ..).trans ((congrArg (PMF.bind · _) r2).trans ((PMF.pure_bind ..).trans ?_))
    refine Runs.ask ?_
    erw [a1]
    exact Runs.ask (Runs.ask (Runs.ret ..))
  set σ := Witness.Session.sAfter sig sd w' z x5
  have f1 : σ.mem (proc x) = m5 := by rw [a9, Function.update_self]
  have f2 : ∀ l ∈ M, l ≠ x → σ.mem (proc l) = (Witness.Session.sAfter sig sd w' z x2).mem (proc l) := fun l a n => by
    have : proc l ≠ proc x := fun c => n ((h.proc l a).2.symm.trans ((congrArg w'.point c).trans (h.proc x xM).2))
    rw [a9, a6, a3, Function.update_of_ne this, Function.update_of_ne this, Function.update_of_ne this]
  have f3 : ∀ l ∈ M, l ≠ x → (σ.mem (proc l)).joins = r.2 ∧ ¬ Late (σ.mem (proc l)) ∧ (σ.mem (proc l)).held =
      fun a => if a = i ∧ l ≠ i then some (d'.1, some (pt l)) else none := fun l a n => by
    rw [f2 l a n]
    by_cases c1 : l = i
    · rw [s2 l a (.inl c1)]; exact ⟨rfl, by simp [Late, m₀], by simp [c1, m₀]⟩
    · obtain ⟨u1, u2, u3⟩ := q2 l (by simp [n, c1, a])
      exact ⟨u1, by simp [Late, u2], by simp [u3, c1]⟩
  have sh : ∀ a ∈ M, Session.share m5 a = some (y a).2 := fun a ha => by simp [Session.share, m5, m2, m1, hy a ha]
  have held : ∀ a ∈ M, ∀ l, heldAt σ r a (y a).1 l =
      if l = x then some (y a).2 else if a = i ∧ l ∈ M.erase i then some (pt l) else none := fun a ha l => by
    unfold heldAt
    by_cases lM : l ∈ M
    · rw [jn l lM]
      simp only [Frame.keys, Option.bind_some, Sum.getLeft?_inl]
      by_cases c1 : l = x
      · subst c1
        rw [f1, if_pos rfl]
        simp [h.proc l lM, m5, m2, m1, m₀, hy a ha, r]
      · obtain ⟨u1, -, u3⟩ := f3 l lM c1
        rw [u1, u3, if_neg c1]
        by_cases c2 : a = i ∧ l ≠ i
        · have := hyi a ha c2.1
          obtain ⟨rfl, c2⟩ := c2
          simp [h.proc l lM, c2, lM, this, r]
        · simp [c2, lM]
    · rw [show r.2 l = none from if_neg lM, if_neg fun c : l = x => lM (c ▸ xM), if_neg fun c => lM (mem_of_mem_erase c.2)]
      rfl
  have rr : (w'.attempt (proc x), (σ.mem (proc x)).joins) = r := by rw [f1, (h.proc x xM).1]
  refine ⟨proc x, fun v => (Session.column q e m5 0 v).1.2, ?_, ?_, ?_⟩
  · rw [f1]
    exact if_pos ⟨rfl, fun a ha => by rw [sh a (dl m5 rfl ▸ ha)]; rfl⟩
  · rw [rr, a8, a5, a2, b2, show w'.exposedIn _ r = ∅ from exposedIn_team h (X := ∅) (by simp)]
    exact Nat.zero_le _
  rw [rr, (h.proc x xM).2]
  rintro ⟨D, hD, eq⟩
  obtain ⟨ρ, l1, -, rfl⟩ := (traced sig sd w' z x5).2 r D hD
  obtain rfl : ρ = proc x := by
    have a := hw.point ρ
    rw [ha, hp, att] at a
    by_contra n
    exact (f3 _ a fun c => n (by rw [← c, one])).2.1 (by rw [one]; exact l1)
  have eq := eq v
  have tr : ∀ a ∈ M, truth σ r (m5.counted, m5.files) a x =
      (y a).2 + if a = i then (cutAt (p.f s) (M.erase i) l₀ x - if x = l₀ then 1 else 0) • ζ else 0 := fun a ha => by
    simp only [truth, m5, m2, if_pos ha, Option.map_some, Option.getD_some, family]
    by_cases c1 : a = i
    swap
    · rw [if_neg c1, add_zero]
      refine fitted_spec ⟨fun n => if n = 0 then (y a).2 else 0, fun l t e => ?_⟩ xM ((held a ha x).trans (if_pos rfl))
      rw [held a ha] at e
      simp only [c1, false_and, if_false] at e
      split_ifs at e
      cases e
      simp [at']
    subst c1
    let J := M.erase a
    have dm : ∀ g : F → p.Row, dom (p := p) r.1 (fun l => if l ∈ J then some (g l) else none) = J := fun g => by
      ext l
      rw [mem_dom]
      exact ⟨fun n => by by_contra b; simp [b] at n, fun n => ⟨mem_of_mem_erase n, by simp [n]⟩⟩
    have e1 : heldAt σ r a (y a).1 = fun l => if l ∈ J then some (pt l) else none := funext fun l => by
      rw [held a ha, hyi a ha rfl]
      by_cases c2 : l = x
      · rw [if_pos c2, c2, if_pos hx]
      · simp only [if_neg c2, true_and, J]
    have e2 : at' (p.f s) (fitted (p := p) r.1 fun l => if l ∈ J then some (hshare z₀ r a l).1 else none) x =
        (hshare z₀ r a x).1 := by
      obtain ⟨cf, hc⟩ := poly_row (z := z₀) hw h.members.ge h.many ha
      refine fitted_spec ⟨cf, fun l t e => ?_⟩ xM (if_pos hx)
      split_ifs at e
      exact (Option.some.inj e).symm.trans (hc l)
    have e3 : ∀ n, fitted (p := p) r.1 (fun l => if l ∈ J then some (pt l) else none) n =
        fitted (p := p) r.1 (fun l => if l ∈ J then some (hshare z₀ r a l).1 else none) n +
          (Lagrange.basis J id l₀).coeff n • ζ := fun n => by
      have fs : ∀ g : F → p.Row, fitted (p := p) r.1 (fun l => if l ∈ J then some (g l) else none) n =
          ∑ l ∈ J, (Lagrange.basis J id l).coeff n • g l := fun g => by
        rw [fitted, dm]
        exact sum_congr rfl fun l n => by rw [if_pos n, Option.getD_some]
      rw [fs, fs]
      simp only [pt, smul_add, sum_add_distrib, smul_ite, smul_zero, sum_ite_eq', if_pos hl, J]
    rw [e1, if_pos rfl, hyi a ha rfl]
    change at' (p.f s) _ x = _
    simp only [at', e3, smul_add, sum_add_distrib, smul_smul, ← sum_smul] at e2 ⊢
    rw [e2]
    simp only [pt, cutAt, at', smul_eq_mul, sub_smul, ite_smul, one_smul, zero_smul, J]
    abel
  rw [f1, Session.column, Real.column, dl m5 rfl, es, show dom (p := p) r.1 m5.counted = M from by have := dl m5 rfl; rwa [dealers, es] at this,
    through_congr (y' := fun a => (y a).2.1) (fun a n => by rw [sh a ((hw.low _ _ h.many).1 n)]; rfl),
    through_congr (y := fun a => (truth σ r (m5.counted, m5.files) a x).1) (y' := fun a => (y a).2.1 + if a = i then
      (cutAt (p.f s) (M.erase i) l₀ x - if x = l₀ then 1 else 0) • ζ.1 else 0) (fun a n => by
        rw [tr a ((hw.low _ _ h.many).1 n)]; split_ifs <;> rfl)] at eq
  simp only [through, smul_add, sum_add_distrib, smul_ite, smul_zero, sum_ite_eq'] at eq
  erw [if_pos hb] at eq
  simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_smul] at eq
  replace eq := left_eq_add.1 eq
  simp only [smul_eq_zero, mul_eq_zero, hζ, or_false, sub_eq_zero, off, prod_eq_zero_iff] at eq
  obtain ⟨l, l1, l2⟩ := eq
  have := (hw.low _ _ h.many).1 (mem_of_mem_erase l1)
  exact div_ne_zero (by simpa using fun e : l = 0 => hw.zero s (e ▸ this))
    (sub_ne_zero.2 (ne_of_mem_erase l1).symm) l2

variable (Y sig real s₀ c₀) in
/-- If the check of a dealing reads no value and every signature verifies, a member that passed the echo keeps tails
that are not its points of the true sharing, with nobody corrupt. The points of one dealer are bent, so the true
sharing is the polynomial through them, cut at degree f. -/
theorem false_carry (Gs Lg : Type) [Fintype Gs] [Nonempty Gs] [Fintype Lg] [Nonempty Lg]
    (kem : Kem Sd Cn EK DK Ct K) (hw : w.Ok N B ε η) (h : Team w proc (p.committee s) s) (c : Code w Dg)
    (hk : ∀ sd m, kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 m).1 = (kem.encaps (kem.keygen sd).1 m).2)
    (one : ∀ π, proc (w.point π) = π) (att : ∀ π, w.attempt π = s) (blind : ∀ g, w.base.check g = 0)
    (all : ∀ b v m g, (sig b).verify v m g) (hN : p.f s + 2 < #(p.committee s))
    (ζ : p.Row) {v : V} (hζ : (ζ.1 v).1.2 ≠ 0) : ∃ i l₀ x, xPlay (Gs := Gs) (Lg := Lg) sig real kem
      ((twister Y w Dg Ss O proc s₀ c₀ s i l₀ x ζ).via fun x => Seeded.askX (.signed x))
      (fun _ _ z σ => FalseCarry z σ ∧ σ.book.corrupt = ∅) = 1 := by
  obtain ⟨a1, a2⟩ := hw.low _ _ h.many
  obtain ⟨i, hb⟩ := card_pos.1 (a2 ▸ (Nat.zero_le _).trans_lt (hw.lt s))
  obtain ⟨-, a3⟩ := hw.streamed s _ i (a1 hb) (by omega)
  have n := card_erase_of_mem (a1 hb)
  obtain ⟨l₀, l1, l2⟩ := exists_mem_notMem_of_card_lt_card (s := w.base.streamed s (p.committee s) i)
    (t := (p.committee s).erase i) (by omega)
  obtain ⟨x, x1, x2⟩ := cut_misses (f := p.f s) l1 (by omega)
  refine ⟨i, l₀, x, ?_⟩
  rw [xplay_lifted (W := fun _ => True) real kem sig fun d => ?_, share_true]
  obtain ⟨o, r, a⟩ := twister_runs (real := real) (sig := sig) (sd := (expand d).2) (z := (expand d).1.2) (s₀ := s₀)
    (c₀ := c₀) (frame_ok kem hw hk d) ⟨h.proc, h.sub, h.many⟩
    ⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩ blind all one att
    rfl rfl hb l1 l2 x1 x2 hζ
  exact ⟨o, r, iff_true_intro a⟩
end General

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop)
/-- The event is met among 25 parties with a keyed row, the check that reads no value, a toy KEM and the scheme that
accepts all, for each digest function H. -/
theorem false_carry_met (hV : Fintype.card V ≤ 2 ^ 15) {v : V} (hv : keyed v) (real : Bool)
    (H : Signable (unchecked row keyed) Digest ⊕ Unit → Digest) :
    ∃ 𝒜 : XAdversary (unchecked row keyed) Digest Key Key (Unit ⊕ Unit) Unit Unit Key Long Unit,
      xPlay (hashing (fun _ => lax (Digest ⊕ Unit)) H) real toyKem 𝒜
        (fun _ _ z σ => FalseCarry z σ ∧ σ.book.corrupt = ∅) = 1 := by
  have z := (sizes_met Unit row keyed (by simp) hV Unit).1
  have k := unchecked_ok row keyed
  obtain ⟨c⟩ := Real.exists_code (Dg := Digest) k (by rw [ZMod.card]; norm_num) z.fits.1 z.fits.2
  have t := team25 row keyed
  obtain ⟨i, l, x, e⟩ := false_carry Key (hashing (fun _ => lax (Digest ⊕ Unit)) H) real () () Key Long toyKem k
    ⟨t.proc, t.sub, t.many⟩ c (fun _ _ => rfl) (fun π => Prod.ext rfl (by simp [procOf, wide, unchecked]))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => trivial)
    (by change 8 + 2 < #(pts 25); rw [card_pts le_rfl]; norm_num) (fun _ => ((0, 1), 0), 0) (v := v)
    fun e => one_ne_zero (congrFun e ⟨0, by change 0 < if keyed v then 205 else 0; simp [hv]⟩)
  exact ⟨_, e⟩
end Seed.Witness.Whole
