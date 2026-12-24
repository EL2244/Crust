import MoulinHelped.Adaptive.Proof.MorePairSay
/-! # A move of four rounds on the right side, from its form on the left side -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More.Pair
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {bd : Transcript G → Table G} {e : ℕ → Party G → OutputShares} {π : Table G}

theorem lookup_bend (L : Links G) : (L.map fun y => (y.1, y.2 + bd y.1)).lookup d = (L.lookup d).map (· + bd d) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨a, b⟩ := y
    by_cases h : d = a
    · subst h; simp
    · simp only [List.map_cons, List.lookup_cons, beq_false_of_ne h, ih]
theorem lookup_prefix {L L' : Links G} (h : L <+: L') (e : L.lookup d = some π) : L'.lookup d = some π := by
  obtain ⟨m, rfl⟩ := h
  rw [List.lookup_append, e]; rfl
theorem pad_form {a : OnlineRun G} {f x} {L : Links G} : padAt F D a f x s L n = if f.holds (s.last a) then
    (fun r => ((r.1, (linked a L n).2.1), r.2)) <$> Sim.roundAt F D (nth (drew a L n).1.2.1) (linked a L n).1 a f x s (drew a L n).2
    else pure (((0, s), (linked a L n).2.1), (linked a L n).2.2) := rfl
theorem turn_core {r : t.move.Reply} (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (h : Lane g Sx Sp ω (insert j P) z n who l)
    (sub : z.fallen ⊆ P) (T : Turned g (insert j P) z n l t r z₁ n₁ τ l₁) (h₁ : Lane g Sx Sp ω (insert j P) z₁ n₁ (who.next z (.move t.move) z₁) l₁)
    (said₁ : Said g (insert j P) z₁ n₁ l₁) (up : Onward z z₁) (mv : n₁.moved = n.moved) (lag : Lag (onBlocks Sx) l₁ l')
    (scope : Scope Sx Sp (insert j P) zf) (last : Lane g Sx Sp ω (insert j P) zf nf whof lf)
    (keeps : Keeps g Sx j z₁ n₁ (who.next z (.move t.move) z₁) l₁ zf nf whof lf) (deal : Dealt' g P j ω ω' bd zf nf whof)
    (h' : Lane g Sx Sp ω' P z' n' who l') (sum : ∀ no, tot no = totals' nf no + owing g P zf nf lf no) (near : Near P j ω₁' tot z n z' n')
    (side : Abreast g P j bd zf nf z n z' n') :
    ∃ z₁' n₁' τ' l₁', Turned g P z' n' l' t r z₁' n₁' τ' l₁' ∧ z₁'.falls = z₁.falls ∧ z₁'.opened = z₁.opened ∧ z₁'.w = z'.w ∧
      z₁.s = lifted (gap P j ω₁' tot z.w n) z₁'.s ∧ Abreast g P j bd zf nf z₁ n₁ z₁' n₁' ∧
      Lag (onBlocks Sx) l₁ l₁' := by
  have hs := near.s
  generalize he : gap P j ω₁' tot z.w n = e at hs ⊢
  have pre := prelude_up hs t
  have fallen : z'.fallen = z.fallen := congrArg List.toFinset near.falls
  have cw : crowds z'.w = crowds z.w := by rw [near.w, crowds_redo]
  have mz : z'.s.fast.marks = z.s.fast.marks := by rw [hs]; rfl
  have start {u} (hp : prelude z t = some u) : ∃ u' C, prelude z' t = some u' ∧ u = upStart e u' ∧ Starts g z t u C ∧ Starts g z' t u' C ∧
      u.s.called g u.a u.p = lifted e (u'.s.called g u'.a u'.p) := by
    obtain ⟨u', hp', rfl⟩ := Option.map_eq_some_iff.1 (pre.symm.trans hp)
    obtain ⟨C, st⟩ := h.neat.start hp
    obtain ⟨C', st'⟩ := h'.neat.start hp'
    obtain rfl : C' = C := Option.some.inj ((cw ▸ st'.crowd :).symm.trans st.crowd)
    exact ⟨u', C', hp', rfl, st, st', called_up fun key share => st'.flow ▸ flow_asks key share⟩
  cases T with
  | idle hp => exact ⟨z', n', [], l', .idle (Option.map_eq_none_iff.1 (pre.symm.trans hp)), near.falls, near.opened, rfl, hs, side, lag⟩
  | stop hp halt =>
    obtain ⟨u', C, hp', rfl, st, st', called⟩ := start hp
    refine ⟨_, _, _, _, .stop hp' halt, near.falls, congrArg (· ++ u'.op) near.opened, rfl, called, ⟨side.links, side.masks, fun d i => ?_⟩, lag⟩
    exact (side.sent d i).trans (if_congr (and_congr_right' (by simp only [State.Marked, st.marks])) rfl rfl)
  | @send u f k τ v s L n₁ l₁ hp hd gp =>
  obtain ⟨u', C, hp', rfl, st, st', called⟩ := start hp
  obtain ⟨rfl, -, most, -⟩ := flow_send (st'.flow ▸ hd : (flowAt g C u'.a.party u'.a.transcript).head g = .send f k)
  have ro := h.neat.roster
  have hC := List.mem_of_getElem? st.crowd
  obtain ⟨no, ok, -, ⟨I, hI, et⟩, -⟩ := ro.one _ C st.crowd
  change C.no = u'.a.own.1 at no
  change z.w.committed[u'.a.own.1]? = some I at hI
  have rd : Round C u'.a.transcript := ⟨st'.under.1, st'.under.2, most, st'.tries⟩
  have task : u'.a.transcript.task = C.t := @Crowd.Under.t (Bad.of P) G _ _ rd.under
  obtain ⟨y, hy⟩ : ∃ y, n.moved[u'.a.own.1]? = some y := ⟨_, List.getElem?_eq_getElem (h.recs.1 ▸ (List.getElem?_eq_some_iff.1 hI).1)⟩
  have hy' : n'.moved[u'.a.own.1]? = some y := near.moved ▸ hy
  obtain ⟨c, hc, lc⟩ := fresh_lot h st most hy
  obtain ⟨c', hc', lc'⟩ := fresh_lot h' st' most hy'
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := linked_eq (L := z.links) (a := upRun e u'.a) hy hc
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := linked_eq (L := z'.links) hy' hc'
  change c.round u'.a.party u'.a.place.1 u'.a.place.2 = lot ω y.k u'.a.party (place C u'.a.transcript) at lc
  change _ = (z.links.lookup u'.a.transcript).getD (c.round u'.a.party u'.a.place.1 u'.a.place.2).1 at k1
  change _ = if (z.links.lookup u'.a.transcript).isSome then _ else _ ++ [(u'.a.transcript, (c.round u'.a.party u'.a.place.1 u'.a.place.2).1)] at k2
  change _ = if (z.links.lookup u'.a.transcript).isSome then _ else update n.masks u'.a.transcript (nth (c.round u'.a.party u'.a.place.1 u'.a.place.2).2.2) at k3
  rw [lc] at k1 k2 k3
  rw [lc'] at r1 r2 r3 r5
  rw [side.links, lookup_bend] at r1 r2 r3
  rw [← side.links] at r1 r2 r3
  rw [called, pad_form] at gp
  change Goes _ (if (said g C u'.a.party u'.a.transcript).holds ((u'.s.called g u'.a u'.p).last u'.a) then
    (fun r => ((r.1, (linked (upRun e u'.a) z.links n).2.1), r.2)) <$> Sim.roundAt _ _ (nth (drew (upRun e u'.a) z.links n).1.2.1)
      (linked (upRun e u'.a) z.links n).1 (upRun e u'.a) _ _ _ (drew (upRun e u'.a) z.links n).2
    else pure (((0, _), (linked (upRun e u'.a) z.links n).2.1), (linked (upRun e u'.a) z.links n).2.2)) _ _ _ _ at gp
  have hL : L = (linked (upRun e u'.a) z.links n).2.1 := by
    split_ifs at gp
    · obtain ⟨_, -, q⟩ := goes_map.1 gp
      exact congrArg (·.1.2) q
    · exact congrArg (·.1.2) (goes_pure.1 gp).2.1
  have at' := keeps_at keeps h₁.neat.roster hC rd (by rw [mv, no]; exact hy)
  have link : (linked u'.a z'.links n').1 = (linked (upRun e u'.a) z.links n).1 + bd u'.a.transcript ∧
      (linked u'.a z'.links n').2.1 = L.map (fun y => (y.1, y.2 + bd y.1)) ∧
      (linked u'.a z'.links n').2.2.masks = (linked (upRun e u'.a) z.links n).2.2.masks ∧
      L.lookup u'.a.transcript = some (linked (upRun e u'.a) z.links n).1 := by
    rw [r1, r2, r3, hL, k1, k2, k3, side.masks, deal.mask]
    rcases q : z.links.lookup u'.a.transcript with _ | π
    · have nd : u'.a.transcript ∉ z.links.map (·.1) := fun m => by
        obtain ⟨x, hx, ex⟩ := List.mem_map.1 m
        simpa [ex] using List.lookup_eq_none_iff.1 q x hx
      have first := deal.first _ _ _ u'.a.party at' (keeps.first _ _ (by
        simp only [Who.next, if_neg nd, hL, k2, q, Option.isSome_none, Bool.false_eq_true, if_false, List.map_append, List.map_cons, List.map_nil,
          List.mem_append, List.mem_singleton, or_true, if_true]
        exact st.mover))
      simp [first, side.links, List.lookup_append, q]
    · simp [side.links, q]
  obtain ⟨e1, e2, e3, e4⟩ := link
  have πf : linkAt zf u'.a.transcript = (linked (upRun e u'.a) z.links n).1 := by
    rw [linkAt, lookup_prefix keeps.onward.links e4]; rfl
  generalize (linked (upRun e u'.a) z.links n).1 = π at *
  have gapAt (i) : e u'.a.own.1 i = (zeroOn P C.t.committee i - zeroOn (insert j P) C.t.committee i) •
      (totals' nf C.no + owing g P zf nf lf C.no - y.total) + Pi.single .pad (tot.dep C.no i) := by
    have batch : I.1.1 matches .batch .. := by
      have := rd.short.1.1
      rw [et] at this
      generalize I.1.1 = t at this
      cases t <;> first | rfl | cases this
    have tasks : ∀ I ∈ z.w.committed, I.1.1.Ok := fun I hI => by
      let _ := Bad.of z.fallen
      obtain ⟨a, ha, sid, -⟩ := (h.tidy.tidy.passed.2 I.1).1 (List.mem_map_of_mem hI)
      obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
      obtain ⟨r, -, e'⟩ := Option.map_eq_some_iff.1 sid
      rw [← e']; exact (h.tidy.tidy.runs c a hc).task.1
    rw [← he, gap_batch tasks hI hy batch, et, @Task.after_home (Bad.of P), no, sum]
  have seat := mem_sdiff.1 st'.seat
  have new : ¬ z.s.Marked u'.a.party u'.a.transcript := fun m => by
    obtain ⟨C', hC', s⟩ := h.neat.marks _ _ m
    obtain rfl := ro.apart _ hC C' hC' _ rd.under (s.round h.neat hC').1.under
    exact st.new.1 s
  have m₀ : (u'.s.called g u'.a u'.p).fast.marks = z.s.fast.marks := st'.marks.trans mz
  split_ifs at gp with holds
  swap
  · obtain ⟨rfl, q, rfl⟩ := goes_pure.1 gp
    cases q
    refine ⟨_, _, _, _, .send hp' hd (by rw [pad_form, if_neg holds]; exact goes_pure.2 ⟨rfl, rfl, rfl⟩), near.falls,
      congrArg (· ++ u'.op) near.opened, rfl, flew_up, ⟨e2, e3, fun d i => ?_⟩, lag⟩
    rw [r4, side.sent d i]
    exact if_congr (and_congr_right' (by simp only [State.Marked, State.flew, lifted, m₀])) rfl rfl
  obtain ⟨⟨⟨v, s⟩, n₁⟩, gq, q⟩ := goes_map.1 gp
  clear gp
  cases q
  have gp := gq
  clear gq
  have fin (Y) (n₄ τ' l₁') (left : (v, s) = (lifted e (u'.s.called g u'.a u'.p)).formed (upRun e u'.a) (said g C u'.a.party u'.a.transcript) Y)
      (right : Goes (box G g) (Sim.roundAt z'.fallen P (nth (drew u'.a z'.links n').1.2.1) (π + bd u'.a.transcript) u'.a
        (said g C u'.a.party u'.a.transcript) t.x (u'.s.called g u'.a u'.p) (drew u'.a z'.links n').2) l' τ'
        ((u'.s.called g u'.a u'.p).formed u'.a (said g C u'.a.party u'.a.transcript) Y, n₄) l₁') (masks : n₄.masks = n₁.masks)
      (sent : n₄.sent = if u'.a.party ∈ P then n'.sent else update n'.sent u'.a.transcript (update (n'.sent u'.a.transcript) u'.a.party
        (want g P j zf nf u'.a.transcript u'.a.party))) (lag₁ : Lag (onBlocks Sx) l₁ l₁') :
      ∃ z₁' n₁' τ' l₁', Turned g P z' n' l' t (t.out (.sent { sum := v })) z₁' n₁' τ' l₁' ∧ z₁'.falls = z.falls ∧
        z₁'.opened = z.opened ++ u'.op ∧ z₁'.w = z'.w ∧ (s.flew u'.c (upRun e u'.a) (said g C u'.a.party u'.a.transcript) k v).2 = lifted e z₁'.s ∧
        Abreast g P j bd zf nf { z with
          s := (s.flew u'.c (upRun e u'.a) (said g C u'.a.party u'.a.transcript) k v).2, opened := z.opened ++ u'.op
          links := (linked (upRun e u'.a) z.links n).2.1 } n₁ z₁' n₁' ∧ Lag (onBlocks Sx) l₁ l₁' := by
    cases left
    refine ⟨_, n₄, τ', l₁', .send hp' hd (by rw [pad_form, if_pos holds, e1]; exact right.map _), near.falls,
      congrArg (· ++ u'.op) near.opened, rfl, flew_up (s := ((u'.s.called g u'.a u'.p).formed u'.a (said g C u'.a.party u'.a.transcript) Y).2), ⟨e2, masks, fun d i => ?_⟩, lag₁⟩
    have mk : State.Marked (((lifted e (u'.s.called g u'.a u'.p)).formed (upRun e u'.a) (said g C u'.a.party u'.a.transcript) Y).2.flew u'.c (upRun e u'.a)
        (said g C u'.a.party u'.a.transcript) k ((said g C u'.a.party u'.a.transcript).shown Y)).2 i d ↔
        (i = u'.a.party ∧ d = u'.a.transcript) ∨ z.s.Marked i d := by
      simp only [State.Marked, State.flew, State.formed, lifted, upRun, m₀, List.map_cons, List.mem_cons, Prod.mk.injEq]
    refine Eq.trans ?_ (if_congr (and_congr_right' mk.symm) rfl rfl)
    rw [sent]
    by_cases same : i = u'.a.party ∧ d = u'.a.transcript
    · obtain ⟨rfl, rfl⟩ := same
      split_ifs with inP q q
      · exact absurd inP (mem_sdiff.1 q.1).2
      · rw [side.sent, if_neg fun q => new q.2]
      · rw [update_self, update_self]
      · exact absurd ⟨mem_sdiff.2 ⟨seat.1, inP⟩, .inl ⟨rfl, rfl⟩⟩ q
    · simp only [same, false_or, ← side.sent]
      split_ifs
      · rfl
      · by_cases q : d = u'.a.transcript
        · subst q; rw [update_self, update_of_ne fun q => same ⟨q, rfl⟩]
        · rw [update_of_ne q]
  have masks₃ : (drew u'.a z'.links n').2.masks = (drew (upRun e u'.a) z.links n).2.masks := by rw [r6, k6, e3]
  unfold Sim.roundAt at gp
  by_cases inP : u'.a.party ∈ P
  · rw [if_pos (show (upRun e u'.a).party ∈ insert j P from mem_insert_of_mem inP)] at gp
    obtain ⟨rfl, q₀, rfl⟩ := goes_pure.1 gp
    obtain ⟨q, rfl⟩ := Prod.mk.inj q₀
    clear q₀
    have zero : e u'.a.own.1 u'.a.party = Pi.single .pad (tot.dep C.no u'.a.party) := by
      rw [gapAt, zero_at fit (bears.mono (subset_insert _ _)) ok inP (task ▸ seat.1), zero_at fit bears ok (mem_insert_of_mem inP) (task ▸ seat.1),
        sub_zero, zero_smul, zero_add]
    refine fin _ _ [] _ q ?_ masks₃ (by rw [if_pos inP, r7]) lag
    rw [fallen, Sim.roundAt, if_pos inP]
    refine goes_pure.2 ⟨rfl, ?_, rfl⟩
    simp only [State.roundOn, upRun, zero, said_sum, task, sumOf_pad, pad_away (deal.away _) inP]
  have hi : u'.a.party ∈ u'.a.transcript.task.signers \ P := mem_sdiff.2 ⟨seat.1, inP⟩
  have both : ∃ Y, (v, s) = (lifted e (u'.s.called g u'.a u'.p)).formed (upRun e u'.a) (said g C u'.a.party u'.a.transcript) Y ∧
      n₁.masks = (drew (upRun e u'.a) z.links n).2.masks ∧ (z.s.Marked u'.a.party u'.a.transcript ∨ True) ∧
      ((∀ d i, State.Marked (s.flew u'.c (upRun e u'.a) (said g C u'.a.party u'.a.transcript) k v).2 i d → nf.sent d i = n₁.sent d i) →
        Y = want g P j zf nf u'.a.transcript u'.a.party +
          (t.x + padAmong π (insert u'.a.party ((u'.a.transcript.task.signers ∩ P) \ z.fallen)) u'.a.party)) := by
    by_cases isj : u'.a.party = j
    · rw [if_pos (show (upRun e u'.a).party ∈ insert j P from isj ▸ mem_insert_self _ _)] at gp
      obtain ⟨rfl, q₀, rfl⟩ := goes_pure.1 gp
      obtain ⟨q, rfl⟩ := Prod.mk.inj q₀
      clear q₀
      refine ⟨_, q, rfl, .inr trivial, fun _ => ?_⟩
      have own : zf.s.sharesOf C.no j = (upRun e u'.a).own.2 := by
        have b₁ : ∃ b ∈ (s.flew u'.c (upRun e u'.a) (said g C u'.a.party u'.a.transcript) k v).2.runs, b.party = j ∧ b.own.1 = C.no ∧
            Signs z.w b := by
          obtain ⟨C', hC', st₁⟩ := h₁.neat.marks u'.a.party u'.a.transcript (by cases q; exact List.mem_cons_self)
          obtain rfl := ro.apart _ hC C' hC' _ rd.under (st₁.round h₁.neat hC').1.under
          obtain ⟨b, hb, b1, b2, sh, -⟩ := st₁
          exact ⟨b, hb, b1.trans isj, b2, C', b2 ▸ roster_get ro hC, sh.1⟩
        rw [keeps.points _ b₁, shares_set (s := lifted e (u'.s.called g u'.a u'.p)) (c := u'.c) (a := upRun e u'.a)
          (b := { upRun e u'.a with log := (said g C u'.a.party u'.a.transcript, { sum := v }) :: u'.a.log })
          (by rw [← called, @called_runs (Bad.of P)]; exact st.get) (by cases q; rfl) rfl rfl, ← called, st.own.2.2, no, ← isj]
        exact st.own.1.symm
      simp only [want, if_pos isj, find_crowd last.neat.roster (keeps.onward.crowds.subset hC) rd.under, Option.elim, own, πf, said_sum, corrupt_of]
      change _ + padAmong π (u'.a.transcript.task.signers \ z.fallen) u'.a.party + _ = _
      rw [isj, pad_split (isj ▸ seat.1) out sub]
      change sumOf g C u'.a.transcript (additiveShares u'.a.transcript.task u'.a.party _) + _ + _ = _
      rw [isj]
      abel
    · have nin : u'.a.party ∉ insert j P := fun q => (mem_insert.1 q).elim isj inP
      rw [if_neg (show (upRun e u'.a).party ∉ insert j P from nin)] at gp
      obtain ⟨q, mk⟩ := @goes_say _ _ _ _ _ _ _ _ _ _ _ _ (Bad.of (insert j P)) _ gp
      refine ⟨_, q, mk, .inr trivial, fun sent => ?_⟩
      rw [want, if_neg isj, sent _ _ (by cases q; exact List.mem_cons_self), πf]
      change n₁.sent u'.a.transcript u'.a.party + (t.x + padAmong π (insert u'.a.party ((u'.a.transcript.task.signers ∩ insert j P) \ z.fallen)) u'.a.party) = _
      rw [pad_more nin out sub]
      abel
  obtain ⟨Y, left, masks₁, -, val⟩ := both
  have val := val keeps.sent
  have shares : (s.flew u'.c (upRun e u'.a) (said g C u'.a.party u'.a.transcript) k v).2.sharesOf = (lifted e (u'.s.called g u'.a u'.p)).sharesOf :=
    shares_set (c := u'.c) (a := upRun e u'.a) (b := { upRun e u'.a with log := (said g C u'.a.party u'.a.transcript, { sum := v }) :: u'.a.log })
      (by rw [← called, @called_runs (Bad.of P)]; exact st.get) (by cases left; rfl) rfl rfl
  obtain ⟨τ', n₄, l₁', go, ms, sn, lag₁⟩ := say_right (a := u'.a) (s' := u'.s.called g u'.a u'.p) (n₃ := (drew u'.a z'.links n').2) (Y := Y) (dep := tot.dep C.no)
    (x := t.x + padAmong (π + bd u'.a.transcript) (insert u'.a.party ((u'.a.transcript.task.signers ∩ P) \ z'.fallen)) u'.a.party)
    fit out bears h.neat up h₁ said₁ rfl scope last keeps deal hC rd (by rw [mv, no]; exact hy) ⟨rfl, no.symm, rfl⟩ hi new
    (by cases left; exact congrArg _ m₀) m₀ (fun i _ m => by
      obtain ⟨C', hC', s⟩ := h₁.neat.marks _ _ m
      obtain rfl := ro.apart _ hC C' hC' _ rd.under (s.round h₁.neat hC').1.under
      obtain ⟨b, hb, b1, b2, -⟩ := s
      have : ∃ b ∈ (lifted e (u'.s.called g u'.a u'.p)).runs, b.party = i ∧ b.own.1 = C'.no := by
        cases left
        rcases List.mem_or_eq_of_mem_set hb with q | rfl
        · exact ⟨b, q, b1, b2⟩
        · exact ⟨upRun e u'.a, List.mem_of_getElem? (i := u'.c) (by rw [← called, @called_runs (Bad.of P)]; exact st.get), b1, b2⟩
      refine (congrFun (congrFun shares _) _).trans ?_
      rw [shares_up this, ← gapAt, no])
    (h'.boxed.notes cw.symm ⟨r8, r9, r10⟩ (fun d q => by
      rw [r6, r3]
      split_ifs
      · rfl
      · exact update_of_ne (fun x => new (by subst x; rw [State.Marked, ← mz]; exact q.2 _ hi)) _ _)
      fun d => (shut_congr cw mz).symm)
    ⟨r8.trans (near.moved.trans mv.symm), masks₃.trans masks₁.symm⟩ (fun i => by rw [r7, side.sent]) lag
  refine fin Y n₄ τ' l₁' left ?_ (ms.trans (masks₃.trans masks₁.symm)) (by rw [if_neg inP, sn, r7]) lag₁
  rw [Sim.roundAt, if_neg inP, r5, val]
  rw [pad_away' (deal.away _), fallen] at go ⊢
  exact go
end MoulinHelped.Adaptive.More.Pair
