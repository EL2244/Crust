import Gyre.Party.Many.Proof.DeliverTestRun
import Gyre.Party.Many.Proof.DeliverClaims
import Gyre.Party.Many.Proof.DeliverSteps
import Gyre.Party.Bridge.Proof.DeliverTest
/-! # The messages test and answered -/
noncomputable section
namespace Gyre.Party.Many.Test
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In Sent drive set_same member_of)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Bridge.Test (getD_keys elim_map getD_idxOf length_cut)
open Gyre.Party.Drawn (Wallet)
variable {p : Setup} {κ : Fixed} {K : ℕ} {β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table}
  {z : Ring p (primitives p κ K)} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {t : TProc p κ K}
  {B : TBatch p κ K} {x : Member} {c : Committee} {s : ℕ} {v : Locks p K} {wl : Wallet p} {y : Shade p} {n : ℕ}
  {l₀ : List (Party p × Bytes)} {id : Identity} {D : List ℕ} {test header : Bytes} {own : List Fq} {req₀ : Request} {O : Oracles} {dk : Bytes}

theorem follows_after {pre : Tr p κ K β} {a f left} (h : Gives gt gp z H E sign pre w a w)
    (k : Follows gt gp z H E Ends sign v c s l₀ n x wl w t left (f a)) : Follows gt gp z H E Ends sign v c s l₀ n x wl w t left (pre >>= f) := by
  obtain ⟨o, w', g, rest⟩ := k
  exact ⟨o, w', h.bind g, rest⟩
theorem refuses (h : Here gt gp z H E sign v c s l₀ n x wl w y t) (e : Abort) :
    Follows gt gp z H E Ends sign v c s l₀ n x wl w t (.error e) (pure (.error e)) :=
  ⟨_, w, .pure _, fun _ => .inl rfl, rfl, ⟨⟨rfl, rfl, rfl, fun q => q, y, (set_same h.shade).symm⟩, ⟨rfl, rfl, t, (set_same h.proc).symm, rfl⟩, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩, .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩, y, t, h⟩
theorem names_members (B : TBatch p κ K) : ({i | (names B i).isSome} : Finset (Party p)) = members B := by
  ext; simp [names, Records.Typed.listed, members]
/-- A member that has dealt is ready for a well formed test. -/
theorem ready (h : Here gt gp z H E sign v c s l₀ n x wl w y t) (hκ : Sizes κ) (dealt : Dealt gt x wl t B) (waits : Waits gt x t B header own)
    (hw : x.wellFormed (ora κ gt gp v c s wl sign) header test = some (D, req₀)) (short : test.length < 2 ^ 62) :
    Ready (ora κ gt gp v c s wl sign) x gt (z.kem t.slot).2 t B D test header own req₀ := by
  have S := h.base.who
  obtain ⟨⟨k, u, a₁, a₂, a₃, a₄⟩, -, mine, -⟩ := waits
  have kem : (z.kem t.slot).2 = List.ofFn (nth v.kem s) := by
    rw [h.ground.root.kem, ← h.base.me.2.2.2]; simp only [nth, dif_pos (show t.slot.val < K from t.slot.isLt)]; rfl
  refine ⟨ora_reads, hκ, S.ok, ⟨fun i _ => S.lt i, fun i hi => ?_⟩, by rw [h.base.task.1, S.T, S.f]; exact ⟨rfl, rfl, S.valid.1⟩, h.base.me.1, dealt.sid,
    by rw [Deal.roll_num, names_members, dealt.listed.1], fun i hi => dealt.listed.2.1 (names_members B ▸ mem_filter.2 ⟨mem_univ _, hi⟩),
    fun i _ => h.base.me.1 ▸ dealt.objections _ i, ⟨dealt.size.1, dealt.size.2.1, ⟨_, dealt.size.2.2.1⟩, dealt.size.2.2.2⟩,
    ⟨h.base.hello.2.1, h.base.hello.2.2.2, kem.symm, kem ▸ List.length_ofFn⟩,
    ⟨k, u, a₁, a₂, by rw [a₃, dealt.listed.1, Records.Typed.numbers_length], a₄⟩, mine, ⟨h.base.task.2.2.1, h.base.task.2.1, h.base.share⟩,
    ⟨h.base.sharing, fun r hr => ⟨(h.base.key r hr).1, (h.base.key r hr).2.1⟩⟩, fun q => ?_, hw, short⟩
  · unfold com at hi ⊢
    rw [S.eq] at hi ⊢
    exact num_outside (π := primitives p κ K) hi
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (h.base.target.2 q)
    exact ⟨d, hd, (h.base.next d hd).all, (h.base.next d hd).f⟩
theorem signs (h : Here gt gp z H E sign v c s l₀ n x wl w y t) (A : Ready (ora κ gt gp v c s wl sign) x gt dk t B D test header own req₀) :
    evC gt z w.b (Records.Typed.signed enc t.duty.who B.sid (headsOf x (com t) D test) (sigsOf x (com t) D test κ K)) := by
  simp only [Records.Typed.signed, evC_map, evC_each]
  intro i
  unfold headsOf sigsOf
  split_ifs with hi
  · exact (h.base.who.signed (A.member hi) .header _ _).1 (h.base.task.1 ▸ A.signs hi)
  · trivial
theorem drive_test (h : Here gt gp z H E sign v c s l₀ n x wl w y t) (dealt : Dealt gt x wl t B) (waits : Waits gt x t B header own) (D hs u σ a) :
    drive enc (mat E) su H E z.public (.test y.n D hs u σ a) w.s =
      (fun r => (r.1, { w.s with procs := w.s.procs.set n r.2 })) <$> Records.Typed.test enc (mat E) t B D hs u σ a := by
  simp only [drive, h.shaded.who.1, Records.Typed.Move.proc, h.proc, dealt.batch, Option.elim_some, Records.Typed.step,
    waits.2.2.2.1, waits.2.2.2.2.1, Option.isSome_none, Bool.false_eq_true, or_self, if_false]
/-- No program begins by storing a share. -/
theorem code_front (t : TProc p κ K) (B V) : (code su H E t B V).front.1 ≠ 7 := by
  rw [code, relay_front, Records.Typed.Proc.plan]
  generalize t.duty.rows B.M * _ = m, Reshare.tape _ _ _ = τ
  rcases Reshare.program_cases (Γ := su) H E m t.duty.kind with ⟨task, e⟩ | ⟨_, _, -, -, e⟩ | e <;> rw [e]
  · have P := Engine.pre_programIn su H E m t.s1 τ task
    generalize programIn su H E m t.s1 τ task = u at P
    cases u <;> first | exact P.elim | simp [Plan.front]
  · simp [Reshare.moveRest, Plan.front]
  · decide
/-- With no objection left, both sides begin the program or stop. -/
theorem begins (hE : Enters) (hC : Coded wd p) (h : Here gt gp z H E sign v c s l₀ n x wl w y t) (hid : Owns z id t) (dealt : Dealt gt x wl t B)
    (waits : Waits gt x t B header own) (A : Ready (ora κ gt gp v c s wl sign) x gt (z.kem t.slot).2 t B D test header own req₀)
    (hx : ¬ Stopped x) (hb : y.batch = x.batch ∧ y.seed = List.ofFn wl.seed)
    (past : ∀ e ∈ w.d.signed, e.1.head? = some 14 ∨ e.1.head? = some 11) {a got req b i} {failed : Bool} (hr : request b i D t.com.f = some req)
    (hl : got.length = D.length) (hg : ∀ i, num (com t) i ∈ D → i ≠ t.party →
      got.getD (D.idxOf (num (com t) i)) [] = (keysOf gt (z.kem t.slot).2 t B (parcelsOf x (com t) D test κ K) a i).elim (zeros 32) bytesOf)
    (hf : failed ↔ ∃ i, num (com t) i ∈ D ∧ i ≠ t.party ∧ keysOf gt (z.kem t.slot).2 t B (parcelsOf x (com t) D test κ K) a i = none)
    (late : ¬ (lateOf gt (z.kem t.slot).2 t B (parcelsOf x (com t) D test κ K) a).Nonempty) :
    Follows gt gp z H E Ends sign v c s l₀ n x wl w t (.ok (x.begin (ora κ gt gp v c s wl sign) H E Ends (some id) own got failed D test req))
      (moveT κ K (.test y.n (setOf (com t) D) (headsOf x (com t) D test) (parcelsOf x (com t) D test κ K) (sigsOf x (com t) D test κ K) a) >>=
        afterTest κ K wd H E Ends y x.last test D req) := by
  have move := drive_test h dealt waits (setOf (com t) D) (headsOf x (com t) D test) (parcelsOf x (com t) D test κ K) (sigsOf x (com t) D test κ K) a
  obtain ⟨-, -, -, q₁, q₂, q₃, q₄, -⟩ := waits
  unfold Member.begin
  dsimp only
  rw [A.program hg hf]
  have law := lawC_test (E := E) (R := w.R) (a := a) A.ok (Records.Typed.setOf_subset _ D) (signs h A) A.opens A.own_head
  have first := A.first (E := E)
  have absent (l) (hl : l ∉ setOf (com t) D ∨ l = t.party) : keysOf gt (z.kem t.slot).2 t B (parcelsOf x (com t) D test κ K) a l = none := by
    unfold keysOf; rw [A.no_parcel (hl.imp_left (mt A.mem.2))]; rfl
  generalize parcelsOf x (com t) D test κ K = u, headsOf x (com t) D test = hs at *
  obtain ⟨pts, sn, hl', e, cases⟩ : ∃ pts sn hl', tested gt E t B (setOf (com t) D) hs u a (z.kem t.slot).2 =
      { t with keys := keysOf gt (z.kem t.slot).2 t B u a, points := pts, seen := sn, halted := hl' } ∧
      ((hl' = true ∧ sn = none ∧ ¬ Passes gt (z.kem t.slot).2 t B (setOf (com t) D) hs u a) ∨
        (hl' = false ∧ sn = some ⟨setOf (com t) D, [], firstOf E gt t B (setOf (com t) D) hs⟩ ∧
          pts = pointsOf gt (z.kem t.slot).2 t B u a ∧ Passes gt (z.kem t.slot).2 t B (setOf (com t) D) hs u a)) := by
    unfold tested
    split_ifs with q
    exacts [⟨_, _, _, rfl, .inr ⟨q₂, rfl, rfl, q⟩⟩, ⟨_, _, _, rfl, .inl ⟨rfl, q₁, q⟩⟩]
  replace move : Gives gt gp z H E sign (moveT κ K (.test y.n (setOf (com t) D) hs u (sigsOf x (com t) D test κ K) a)) w {}
      (w.put n { t with keys := keysOf gt (z.kem t.slot).2 t B u a, points := pts, seen := sn, halted := hl' }) := .move (by
    rw [move, lawC, lawWith_map, ← lawC, law, if_neg late, PMF.pure_map, e])
  have lt : n < w.s.procs.length := (List.getElem?_eq_some_iff.1 h.proc).1
  generalize hk : (if Passes gt (z.kem t.slot).2 t B (setOf (com t) D) hs u a then _ else Plan.stop : Plan Fq) = k
  have plan (q : Passes gt (z.kem t.slot).2 t B (setOf (com t) D) hs u a) (sn hl' V) : code su H E { t with
      keys := keysOf gt (z.kem t.slot).2 t B u a, points := pointsOf gt (z.kem t.slot).2 t B u a, seen := sn, halted := hl' } B ⟨setOf (com t) D, [], V⟩ = k :=
    (if_pos q).symm.trans hk
  have hs' : k.settle.1.front.1 ≠ 7 ∧ ∀ t' : TProc p κ K, ∀ sid V, storing gt t' sid V k = [] := by
    by_cases q : Passes gt (z.kem t.slot).2 t B (setOf (com t) D) hs u a
    · have f := plan q none false 0 ▸ code_front (H := H) (E := E) _ B _
      refine ⟨by rwa [show k.settle.1 = k from plan q none false 0 ▸ congrArg Prod.fst (arrive_code ..)], fun _ _ _ => ?_⟩
      cases k <;> first | rfl | exact absurd rfl f
    · rw [← hk, if_neg q]; exact ⟨by decide, fun _ _ _ => rfl⟩
  obtain ⟨o, w', g, fit, head, eff, y', t', here⟩ := hE p κ K gt gp z H E Ends sign v c s l₀ n x wl
    (w.put n { t with keys := keysOf gt (z.kem t.slot).2 t B u a, points := pts, seen := sn, halted := hl' }) y
    { t with keys := keysOf gt (z.kem t.slot).2 t B u a, points := pts, seen := sn, halted := hl' } id B (setOf (com t) D)
    ⟨D, got, x.task.firstView (ora κ gt gp v c s wl sign) E x.batch D.length test, .stop, false, 0, .none⟩
    ⟨D, [], false, 0, .none, [], [], none, none, [], [], [], false⟩ k req b i w.s.disk hC A.sizes h.ground h.slot
    (List.getElem?_eq_some_iff.1 h.shade).1 (List.getElem?_set_self lt) { h.base with } { dealt with } hid hx
    ⟨fun e he => ⟨(h.noted.past e he).1, (past e he).imp_right .inl⟩, h.noted.apart, h.noted.log⟩
    ⟨h.shaded.who, h.shaded.same, hb.1, hb.2, _, rfl, rfl, rfl, rfl, rfl, q₃.symm, q₄.symm, rfl, nofun, nofun,
      fun _ => ⟨rfl, fun V hV => by rw [Option.mem_def.1 hV]; rfl, nofun⟩⟩ (.inr hr)
    ⟨⟨A.set.1.symm, fun i hi => names_members B ▸ mem_filter.2 ⟨mem_univ _, A.set.2 i hi⟩, A.mem.2 A.mine_in, A.card ▸ A.parsed.2.2.1⟩,
      hl.trans A.card, fun l hl => hg l (A.mem.1 hl), absent⟩
    (by simp [q₃, q₄]) List.length_ofFn rfl
    (by
      rcases cases with ⟨rfl, rfl, q⟩ | ⟨rfl, rfl, rfl, q⟩
      · exact .inl ⟨rfl, hk.symm.trans (if_neg q), rfl, rfl⟩
      · exact .inr ⟨[], _, ⟨rfl, rfl, first, tame_code ..⟩, fun l hl ne => (q l hl).1.resolve_right ne, plan q none false 0 ▸ tame_code ..,
          by rw [← plan q _ false _, arrive_code]; rfl⟩)
    (fun q => absurd q hs'.1) (by cases sn <;> simp [hs'.2, World.put])
  refine ⟨.ok o, w', move.bind ?_, fun q => (fit q).trans (if_neg fun q => head (congrArg List.head? q)).symm, rfl,
    ⟨eff.desk, ?_, eff.book, eff.fixed, eff.first, eff.disk, eff.opened⟩, y', t', here⟩
  · unfold afterTest
    rw [if_neg (by simp)]
    exact g.map pure
  · obtain ⟨a₁, a₂, t'', a₃, a₄⟩ := eff.state
    exact ⟨a₁, a₂, t'', a₃.trans (List.set_set ..), a₄⟩
theorem Ready.entries (A : Ready O x gt dk t B D test header own req₀) {γ : Type} (l : List γ) (d : γ) (len : l.length = D.length) :
    D.zip l = D.map fun a => (a, l.getD (D.idxOf a) d) := zip_idx d A.nodup len
theorem Ready.key_self (A : Ready O x gt dk t B D test header own req₀) :
    (Bridge.keysAt O x D test).getD (D.idxOf (num (com t) t.party)) none = some (zeros 32) := by
  have lt := List.idxOf_lt_length_of_mem A.mine_in
  rw [Bridge.keysAt, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_mapIdx, List.getElem_idxOf, if_pos A.me.symm]

theorem tests_of (hE : Enters) : Tests := by
  intro p κ K gt gp z H E Ends sign v c s l₀ n x wl w y t id b hC hκ h hid ph short
  have hp := h.phased; have hs := h.shaded.phase; have hn := h.noted.past
  unfold Phased at hp
  rcases e : x.phase with _ | ⟨header, own, got⟩ | _ | _ <;> simp only [e] at ph hp hs hn <;> try cases ph
  obtain ⟨B, dealt, waits, rfl, clean⟩ := hp
  obtain ⟨y₁, y₂, -, y₃, -, -, y₄, -⟩ := h.shaded.who
  unfold handleT Member.handle
  simp only [hs.1, e]
  refine follows_after (gives_wellFormed (c := c) (v := v) (n := s) (wl := wl) hs.2.1 y₂ y₃ header b) ?_
  unfold Member.test
  rcases hw : x.wellFormed (ora κ gt gp v c s wl sign) header b with _ | ⟨D, req⟩
  · exact refuses h _
  have A := ready h hκ dealt waits hw short
  simp only [testOf_eq D b hs.2.1 y₂ y₄]
  rw [if_neg (by have := A.parsed.2.2.1; have := A.ok.2.1; simp; omega)]
  let L := Bridge.keysAt (ora κ gt gp v c s wl sign) x D b
  have zip := A.entries L none (by simp [L, Bridge.keysAt])
  have key (i) (hi : num (com t) i ∈ D) (ne : i ≠ t.party) := A.key_at (a := fun _ => none) hi ne (by simp [clean])
  have mem (i : Party p) : num (com t) i ∈ ((D.zip L).filter fun a => a.2 = none ∧ (x.me, a.1) ∉ x.batch.objections).map (·.1) ↔
      i ∈ lateOf gt (z.kem t.slot).2 t B (parcelsOf x (com t) D b κ K) fun _ => none := by
    simp only [zip, List.filter_map, List.map_map, Function.comp_def, List.map_id', List.mem_filter, decide_eq_true_eq, lateOf, mem_filter,
      mem_univ, true_and, Option.isSome_none, Bool.false_eq_true, and_false, not_false_eq_true, and_true]
    by_cases q : num (com t) i ∈ D ∧ i ≠ t.party
    · rw [key i q.1 q.2, A.parcel q.1 q.2, A.objections i (A.member q.1)]; simp [q.1]
    · rw [A.no_parcel (by tauto)]
      refine iff_of_false (fun k => q ⟨k.1, ?_⟩) (by simp)
      rintro rfl; exact absurd (A.key_self.symm.trans k.2.1) nofun
  obtain ⟨missing, hm⟩ : ∃ m, ((D.zip L).filter fun a => a.2 = none ∧ (x.me, a.1) ∉ x.batch.objections).map (·.1) = m := ⟨_, rfl⟩
  rw [show D.mapIdx _ = L from rfl]
  rw [hm] at mem ⊢
  have sub : missing.Sublist D := by
    rw [← hm, zip, List.filter_map, List.map_map]; simpa [Function.comp_def] using List.filter_sublist
  split_ifs with none_missing
  · refine begins (a := fun _ => none) (got := L.map (·.getD (zeros 32))) hE hC h hid dealt waits A (fun ⟨_, q, _⟩ => by rw [e] at q; cases q) hs.2
      (fun e he => .inl (hn e he).2) (dealt.size.1 ▸ A.parsed.2.1) (by simp [L, Bridge.keysAt])
      (fun i hi ne => by rw [getD_keys _ _ (by simpa [L, Bridge.keysAt] using List.idxOf_lt_length_of_mem hi), key i hi ne, elim_map]) ?_
      fun ⟨i, hi⟩ => by simpa [none_missing] using (mem i).2 hi
    rw [decide_eq_true_eq, zip]
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine ⟨fun ⟨a, ha, k, _⟩ => ?_, fun ⟨i, hi, ne, k⟩ => ⟨_, hi, by rw [key i hi ne, k]; rfl, by_contra fun q => ?_⟩⟩
    · obtain ⟨i, rfl⟩ := A.onto ha
      have ne : i ≠ t.party := by rintro rfl; exact absurd (A.key_self.symm.trans k) nofun
      exact ⟨i, ha, ne, Option.map_eq_none_iff.1 ((key i ha ne).symm.trans k)⟩
    · have := (mem i).2 (mem_filter.2 ⟨mem_univ _, k, by rw [A.parcel hi ne]; rfl, by rwa [← A.objections i (A.member hi)], by simp⟩)
      simp [none_missing] at this
  generalize hL : lateOf gt (z.kem t.slot).2 t B (parcelsOf x (com t) D b κ K) (fun _ => none) = late at mem
  obtain ⟨σ, l, law, hσ, perm⟩ := lawC_signs (gt := gt) (z := z) (R := w.R) h.base.me.2.1 .objection (· ∈ late)
    (fun i => .objection (t.duty.who.keys t.party) (t.duty.who.vk i)) w.b
  have some_iff (i) : (σ i).isSome ↔ i ∈ late := by
    have := hσ i
    split_ifs at this with q
    · obtain ⟨_, e⟩ := this; exact iff_of_true (by rw [e]; rfl) q
    · simp [this, q]
  have move : Gives gt gp z H E sign (moveT κ K (.test y.n (setOf (com t) D) (headsOf x (com t) D b) (parcelsOf x (com t) D b κ K)
      (sigsOf x (com t) D b κ K) fun _ => none)) w
      { sigs := σ } { w.put n { t with objected := t.objected ∪ late } with b := { w.b with signed := l ++ w.b.signed } } := .move (by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ none_missing
    obtain ⟨i, rfl⟩ := A.onto (sub.subset ha)
    rw [drive_test h dealt waits, lawC, lawWith_map, ← lawC, lawC_test A.ok (Records.Typed.setOf_subset _ D) (signs h A) A.opens A.own_head, hL,
      if_pos ⟨i, (mem i).1 ha⟩, lawC, lawWith_seq, ← lawC, law, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl)
  have at' {i : Party p} (hi : num (com t) i ∈ D) : y.at (num (com t) i) = some i := by rw [Shade.at, y₄]; exact member_of A.ok (A.member hi)
  have rises := (parties_some A.parsed.1).2.2.2.1
  have same : (D.filter fun i => ((y.at i).bind σ).isSome) = missing := eq_of_rises (rises.sublist List.filter_sublist) (rises.sublist sub) fun a => by
    rw [List.mem_filter]
    refine ⟨fun ⟨ha, k⟩ => ?_, fun ha => ⟨sub.subset ha, ?_⟩⟩
    · obtain ⟨i, rfl⟩ := A.onto ha
      rw [at' ha, Option.bind_some] at k
      exact (mem i).2 ((some_iff i).1 k)
    · obtain ⟨i, rfl⟩ := A.onto (sub.subset ha)
      rw [at' (sub.subset ha), Option.bind_some]
      exact (some_iff i).2 ((mem i).1 ha)
  have S := h.base.who
  have text {i : Party p} (hi : num (com t) i ∈ missing) : (seen κ gt gp).digest 11 (c.linkKey x.me ++ c.keys.getD (num (com t) i - 1) []) =
      digestBytes (gt (.hash (.objection (t.duty.who.keys t.party) (t.duty.who.vk i)))) ∧
      (c.linkKey x.me ++ c.keys.getD (num (com t) i - 1) []).length = 4160 := by
    have hi := A.member (sub.subset hi)
    have k₁ := (S.sizes (S.mem.1 h.base.me.2.2.1)).2.1
    have k₂ := (S.sizes (S.mem.1 hi)).1
    have len : (c.linkKey x.me ++ c.keys.getD (num (com t) i - 1) []).length = 4160 := by rw [List.length_append, A.me, k₁, k₂]
    rw [S.keys h.base.me.2.2.1, S.vk hi]
    exact ⟨seen_digest (by rw [A.me]; rfl) ⟨k₁, fun _ e => Option.some.inj e ▸ k₂⟩ (by rw [len]; norm_num), len⟩
  obtain ⟨o, tw, notes, k₁, k₂⟩ := gives_notes (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (w := { w.put n { t with
      objected := t.objected ∪ late } with
      b := { w.b with signed := l ++ w.b.signed }, d := { w.d with shades := w.d.shades.set y.n { y with phase := .objected missing b } } }) 11
    (missing.map fun i => c.linkKey x.me ++ c.keys.getD (i - 1) [])
    ((A.nodup.sublist sub).map_on fun a ha a' ha' q => by
      have q := List.append_cancel_left q
      have lt {a} (ha : a ∈ missing) : 1 ≤ a ∧ a ≤ c.keys.length := by
        obtain ⟨i, rfl⟩ := A.onto (sub.subset ha)
        exact mem_all.1 (S.mem.1 (A.member (sub.subset ha)))
      have := lt ha; have := lt ha'
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), S.seatable.nodup.getElem_inj_iff] at q
      omega)
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, rfl⟩ := A.onto (sub.subset hi)
      rw [(text hi).2]; norm_num)
    fun e he a _ q => by have := (hn e he).2; rw [q] at this; exact absurd (Option.some.inj this) (by decide)
  have lt : n < w.s.procs.length := (List.getElem?_eq_some_iff.1 h.proc).1
  refine ⟨.ok (11 :: missing.flatMap fun i => byte y.me :: byte i :: sigBytes' κ K ((y.at i).bind σ)),
    { w.put n { t with objected := t.objected ∪ late } with
      b := { w.b with signed := l ++ w.b.signed }
      d := { w.d with
        shades := w.d.shades.set y.n { y with phase := .objected missing b }, twin := tw
        signed := ((missing.map fun i => c.linkKey x.me ++ c.keys.getD (i - 1) []).reverse.map fun a =>
          (byte 11 :: a, (seen κ gt gp).digest 11 a)) ++ w.d.signed } }, move.bind ?_, fun fit => ?_, rfl,
    ⟨⟨rfl, rfl, rfl, k₁, _, by rw [y₁]⟩, ⟨rfl, rfl, _, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩,
      .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, nofun⟩⟩, { y with phase := .objected missing b }, { t with objected := t.objected ∪ late },
    h.ground, h.slot, by rw [y₁]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.shade).1, List.getElem?_set_self lt,
    { h.base with }, ⟨B, header, { dealt with }, waits, by
      ext i; rw [clean, empty_union, ← mem]; exact (mem_setOf.trans (and_iff_right_of_imp fun q => A.member (sub.subset q))).symm,
      short, D, req, hw, rfl, hm.symm, decide_eq_true_iff⟩,
    ⟨h.shaded.who, h.shaded.same, rfl, hs.2⟩, fun e he => ?_, k₂ h.noted.apart, ?_⟩
  · unfold afterTest
    simp only [same]
    rw [if_pos none_missing, show (fun i => noteSig κ K wd 11 (y.task.who.linkKey y.me ++ y.task.who.keys.getD (i - 1) [])) =
      noteSig κ K wd 11 ∘ fun i => c.linkKey x.me ++ c.keys.getD (i - 1) [] by rw [y₃, h.base.task.1, y₂]; rfl, ← List.mapM_map]
    exact (Gives.setShade _).bind (notes.bind (.pure _))
  · refine (congrArg (11 :: ·) (List.flatMap_congr fun a ha => ?_)).trans (if_neg nofun).symm
    obtain ⟨i, rfl⟩ := A.onto (sub.subset ha)
    have := hσ i
    rw [if_pos ((mem i).1 ha)] at this
    obtain ⟨b', e⟩ := this
    rw [at' (sub.subset ha), Option.bind_some, e, signWith, show w.R = _ from fit, h.base.task.1, objectionText, y₂]
    exact congrArg (_ :: _ :: ·) ((sign_eq hid .objection _).symm.trans (congrArg _ (text ha).1.symm))
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
      exact ⟨rfl, .inr rfl⟩
    · exact ⟨(hn e he).1, .inl (hn e he).2⟩
  · obtain ⟨l₁, e₁, e₂⟩ := h.noted.log
    refine ⟨l ++ l₁, by rw [List.append_assoc, ← e₁], ?_⟩
    rw [List.map_append, List.map_append]
    refine .append ((perm.map _).trans ?_) e₂
    have inside {i} (hi : i ∈ (List.finRange p.N).filter (· ∈ late)) : num (com t) i ∈ missing := (mem i).2 (by simpa using hi)
    have : (((List.finRange p.N).filter (· ∈ late)).map (num (com t))).Perm missing :=
      (List.perm_ext_iff_of_nodup (((List.nodup_finRange _).filter _).map_on fun i hi j hj => (num_iff A.ok (A.member (sub.subset (inside hi)))
          (A.member (sub.subset (inside hj)))).1) (A.nodup.sublist sub)).2 fun a => by
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        refine ⟨fun ⟨i, hi, e⟩ => e ▸ (mem i).2 hi, fun ha => ?_⟩
        obtain ⟨i, rfl⟩ := A.onto (sub.subset ha)
        exact ⟨i, (mem i).1 ha, rfl⟩
    rw [List.map_map, List.map_map, List.map_reverse, List.map_map]
    refine .trans (.of_eq ?_) ((this.map _).trans (List.reverse_perm _).symm)
    rw [List.map_map]
    exact List.map_congr_left fun i hi => (drop_enc ..).trans (text (inside hi)).1.symm
theorem answered_of (hE : Enters) : Answered := by
  intro p κ K gt gp z H E Ends sign v c s l₀ n x wl w y t id b hC hκ h hid ph short
  have hp := h.phased; have hs := h.shaded.phase; have hn := h.noted.past
  unfold Phased at hp
  rcases e : x.phase with _ | _ | ⟨own, got, missing, failed, test⟩ | _ <;> simp only [e] at ph hp hs hn <;> try cases ph
  obtain ⟨B, header, dealt, waits, objected, short', D, req₀, hw, rfl, hm, hf⟩ := hp
  obtain ⟨-, y₂, -, -, -, -, y₄, -⟩ := h.shaded.who
  have A := ready h hκ dealt waits hw short'
  unfold handleT Member.handle
  simp only [hs.1, e, hs.2.1, Member.answered, A.parsed.1]
  rcases hl : parties b 0 x.batch.listed with _ | l
  · exact refuses h _
  dsimp only
  rcases hr : request b (1 + l.length * (1 + sealBytes)) D x.batch.f with _ | req
  · exact refuses h _
  dsimp only
  by_cases q : l ≠ missing
  · rw [if_pos q, if_pos q]; exact refuses h _
  rw [if_neg q, if_neg q, testOf_eq D test hs.2.1 y₂ y₄, y₄]
  obtain rfl : l = missing := not_not.1 q
  change l = ((D.zip (keysAt (ora κ gt gp v c s wl sign) x D test)).filter _).map _ at hm
  change _ ↔ ∃ a ∈ D.zip (keysAt (ora κ gt gp v c s wl sign) x D test), _ at hf
  generalize hK : keysAt (ora κ gt gp v c s wl sign) x D test = L at hm hf
  replace hK : Bridge.keysAt (ora κ gt gp v c s wl sign) x D test = L := hK
  have len : L.length = D.length := by rw [← hK]; simp [Bridge.keysAt]
  have zip := A.entries L none len
  have self : L.getD (D.idxOf (num (com t) t.party)) none ≠ none := by rw [← hK, A.key_self]; nofun
  have mem (a : ℕ) : a ∈ l ↔ a ∈ D ∧ L.getD (D.idxOf a) none = none ∧ (x.me, a) ∉ x.batch.objections := by
    simp only [hm, zip, List.filter_map, List.map_map, Function.comp_def, List.map_id', List.mem_filter, decide_eq_true_eq]
  have ne {i : Party p} (hi : num (com t) i ∈ l) : i ≠ t.party := by
    rintro rfl; exact self ((mem _).1 hi).2.1
  have obj {i : Party p} (hi : num (com t) i ∈ l) : i ∈ t.objected := by rw [objected]; exact mem_setOf.2 ⟨A.member ((mem _).1 hi).1, hi⟩
  let a : Party p → Option ((primitives p κ K).kem.CT × Key) := fun i => if num (com t) i ∈ l then
    let sl := cut b (1 + l.length + l.idxOf (num (com t) i) * sealBytes) sealBytes; some (sl.take kemBytes, keyOf (cut sl kemBytes 32)) else none
  have old (i) (hi : num (com t) i ∈ D) (ne : i ≠ t.party) (q : num (com t) i ∉ l) :
      L.getD (D.idxOf (num (com t) i)) none = (keysOf gt (z.kem t.slot).2 t B (parcelsOf x (com t) D test κ K) a i).map bytesOf :=
    hK ▸ A.key_at hi ne (by rw [objected]; exact fun k => q (mem_setOf.1 k).2)
  have new (i : Party p) (hi : num (com t) i ∈ l) := A.key_new (a := a) ((mem _).1 hi).1 (ne hi) (obj hi)
    (s := cut b (1 + l.length + l.idxOf (num (com t) i) * sealBytes) sealBytes) (length_cut (by
      have lt := Nat.mul_le_mul_right sealBytes (Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem hi))
      rw [(request_some hr).2.2.2, Nat.mul_add]; rw [Nat.succ_mul] at lt; omega)) (if_pos hi)
  refine begins (a := a) hE hC h hid dealt waits A (fun ⟨_, q, _⟩ => by rw [e] at q; cases q) hs.2 (fun e he => (hn e he).2) (dealt.size.1 ▸ hr)
    (by simp [len]) (fun i hi ne' => ?_) ?_ ?_
  · have lt := List.idxOf_lt_length_of_mem hi
    rw [List.getD_eq_getElem _ _ (by simpa [len] using lt), List.getElem_mapIdx, getD_idxOf hi, ← List.getD_eq_getElem _ [],
      getD_keys _ _ (len ▸ lt)]
    split_ifs with q
    · rw [new i q, ((mem _).1 q).2.1]; exact elim_map _
    · rw [old i hi ne' q, elim_map]
  · rw [decide_eq_true_eq, hf, zip]
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine ⟨?_, fun ⟨i, hi, ne', k⟩ => ?_⟩
    · rintro (⟨u, hu, k, sp⟩ | ⟨u, hu, k⟩)
      · obtain ⟨i, rfl⟩ := A.onto hu
        have ne' : i ≠ t.party := by rintro rfl; exact self k
        exact ⟨i, hu, ne', Option.map_eq_none_iff.1 ((old i hu ne' fun q => ((mem _).1 q).2.2 sp).symm.trans k)⟩
      · obtain ⟨i, rfl⟩ := A.onto ((mem _).1 hu).1
        exact ⟨i, ((mem _).1 hu).1, ne hu, Option.map_eq_none_iff.1 ((new i hu).symm.trans k)⟩
    · by_cases q : num (com t) i ∈ l
      · exact .inr ⟨_, q, by rw [new i q, k]; rfl⟩
      · have := old i hi ne' q
        rw [k] at this
        exact .inl ⟨_, hi, this, by_contra fun sp => q ((mem _).2 ⟨hi, this, sp⟩)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k, hu, sp, no⟩ := (mem_filter.1 hi).2
    have hD : num (com t) i ∈ D ∧ i ≠ t.party := by
      by_contra q; rw [A.no_parcel (by tauto)] at hu; cases hu
    have q : num (com t) i ∉ l := fun q => no ⟨obj q, by simp [a, q]⟩
    exact q ((mem _).2 ⟨hD.1, by rw [old i hD.1 hD.2 q, k]; rfl, by rwa [A.objections i (A.member hD.1)]⟩)
end Gyre.Party.Many.Test
