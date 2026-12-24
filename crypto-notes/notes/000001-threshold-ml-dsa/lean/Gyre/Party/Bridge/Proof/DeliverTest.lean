import Gyre.Party.Bridge.Proof.DeliverTestRead
import Gyre.Party.Bridge.Proof.DeliverFacts
/-! # The messages `test`, `objected` and `answered`, which come before the program -/
noncomputable section
namespace Gyre.Party.Bridge.Test
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Head Parcel Hellos)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}
  {z : Seeds p.N (prims κ)} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {t : TProc p κ}
  {B : TBatch p κ} {x : Member} {c : Committee} {c₀ : Record p (prims κ)} {v : Drawn.Vault p} {wl : Drawn.Wallet p} {y : Shade p} {n : ℕ}
  {l₀ : List (Party p × Bytes)} {id : Identity} {D : List ℕ} {test header : Bytes} {own : List Fq} {req₀ : Request}
open Gyre.Keyed.Typed (set_same)

theorem follows_after {pre : Tr p κ β} {a f left} (h : Gives gt gp z H E sign pre w a w)
    (k : Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t left (f a)) : Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t left (pre >>= f) := by
  obtain ⟨o, w', g, rest⟩ := k
  exact ⟨o, w', h.bind g, rest⟩
theorem effect_refl (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) : Effect gt gp Ends n x x t w w :=
  ⟨⟨rfl, rfl, rfl, rfl, fun q => q, y, (set_same h.shade).symm⟩, ⟨rfl, rfl, rfl, rfl, t, (set_same h.proc).symm⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩, .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩
theorem refuses (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) (e : Abort) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (.error e) (pure (.error e)) :=
  ⟨_, w, .pure _, fun _ => .inl rfl, rfl, effect_refl h, y, t, h⟩
theorem drive_test (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) (A : Ready gt gp z sign w.b t B x c c₀ v wl D test header own req₀) (a) :
    drive enc (mat E) su H E z.public (.test y.n (setOf D) (headsOf x D test) (parcelsOf x D test κ) (sigsOf x D test κ) a) w.s =
      (fun r => (r.1, { w.s with procs := w.s.procs.set n r.2 })) <$>
        Gyre.Keyed.Typed.test enc (mat E) c₀ t B (setOf D) (headsOf x D test) (parcelsOf x D test κ) (sigsOf x D test κ) a := by
  simp only [drive, h.shaded.who.1, Gyre.Keyed.Typed.Move.proc, h.record.2, h.proc, A.dealt.batch, Option.elim_some, Gyre.Keyed.Typed.step,
    A.waits.2.2.2.1, A.waits.2.2.2.2.1, Option.isSome_none, Bool.false_eq_true, or_self, if_false]
/-- With no objection left, both sides begin the program or stop. -/
theorem begins (hE : Enters) (hC : CodedFor wd p) (h : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) (hid : Owns z id t)
    (A : Ready gt gp z sign w.b t B x c c₀ v wl D test header own req₀) (hb : y.batch = x.batch ∧ y.seed = List.ofFn wl.seed)
    (past : ∀ e ∈ w.d.signed, e.1.head? = some 14 ∨ e.1.head? = some 11) {a got req b i} {failed : Bool} (hr : request b i D p.f = some req)
    (hl : got.length = D.length)
    (hg : ∀ i, num i ∈ D → i ≠ t.party → got.getD (D.idxOf (num i)) [] = (keysOf gt z w.b t B (parcelsOf x D test κ) a i).elim (zeros 32) bytesOf)
    (hf : failed ↔ ∃ i, num i ∈ D ∧ i ≠ t.party ∧ keysOf gt z w.b t B (parcelsOf x D test κ) a i = none)
    (late : ¬ (lateOf gt z w.b t B (parcelsOf x D test κ) a).Nonempty) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (.ok (x.begin (ora κ gt gp c v x wl sign) H E Ends (some id) own got failed D test req))
      (moveT κ (.test y.n (setOf D) (headsOf x D test) (parcelsOf x D test κ) (sigsOf x D test κ) a) >>=
        afterTest κ wd H E Ends y x.last test D req) := by
  obtain ⟨-, -, -, q₁, q₂, q₃, q₄, -⟩ := A.waits
  obtain ⟨pts, sn, hl', e, cases⟩ : ∃ pts sn hl', tested gt z E w.b t B (setOf D) (headsOf x D test) (parcelsOf x D test κ) a =
      { t with keys := keysOf gt z w.b t B (parcelsOf x D test κ) a, points := pts, seen := sn, halted := hl' } ∧
      ((hl' = true ∧ sn = none ∧ ¬ Passes gt z w.b t B (setOf D) (headsOf x D test) (parcelsOf x D test κ) a) ∨
        (hl' = false ∧ sn = some ⟨setOf D, [], gt (.hash (.first B.sid (setOf D) (headsOf x D test) (matrixOf gt E t)))⟩ ∧
          pts = pointsOf gt z w.b t B (parcelsOf x D test κ) a ∧ Passes gt z w.b t B (setOf D) (headsOf x D test) (parcelsOf x D test κ) a)) := by
    unfold tested
    split_ifs with q
    exacts [⟨_, _, _, rfl, .inr ⟨q₂, rfl, rfl, q⟩⟩, ⟨_, _, _, rfl, .inl ⟨rfl, q₁, q⟩⟩]
  have move : Gives gt gp z H E sign (moveT κ (.test y.n (setOf D) (headsOf x D test) (parcelsOf x D test κ) (sigsOf x D test κ) a)) w {}
      (w.put n { t with keys := keysOf gt z w.b t B (parcelsOf x D test κ) a, points := pts, seen := sn, halted := hl' }) := .move (by
    rw [drive_test h A, lawC, lawWith_map, ← lawC, lawC_test A.signs A.opens A.own_head, if_neg late, PMF.pure_map, e])
  have lt : n < w.s.procs.length := (List.getElem?_eq_some_iff.1 h.proc).1
  have P := Engine.pre_programIn su H E (Gyre.Keyed.Typed.rows t.job B.M * (#(setOf (p := p) D) - p.f)) t.s1
    (Engine.tape (setOf D) (pointsOf gt z w.b t B (parcelsOf x D test κ) a)) (t.job.task (p := p) t.key.1 t.key.2.1)
  have T := tame_programIn su H E (Gyre.Keyed.Typed.rows t.job B.M * (#(setOf (p := p) D) - p.f)) t.s1
    (Engine.tape (setOf D) (pointsOf gt z w.b t B (parcelsOf x D test κ) a)) (t.job.task (p := p) t.key.1 t.key.2.1)
  have M := arrive_programIn E su H (Gyre.Keyed.Typed.rows t.job B.M * (#(setOf (p := p) D) - p.f)) t.s1
    (Engine.tape (setOf D) (pointsOf gt z w.b t B (parcelsOf x D test κ) a)) (t.job.task (p := p) t.key.1 t.key.2.1)
  rw [← Engine.program_eq] at P T M
  unfold Member.begin
  dsimp only
  rw [A.program hg hf]
  generalize hk : (if Passes gt z w.b t B (setOf D) (headsOf x D test) (parcelsOf x D test κ) a then _ else Plan.stop : Plan Fq) = k
  have hs : k.settle.1.front.1 ≠ 7 ∧ ∀ j sid V, storing gt j sid V k = [] := by
    rw [← hk]
    split_ifs
    · generalize Engine.program su H E _ _ _ _ = u at P ⊢
      cases u <;> first | exact P.elim | exact ⟨by simp [Plan.settle, Plan.front], fun _ _ _ => rfl⟩
    · exact ⟨by decide, fun _ _ _ => rfl⟩
  obtain ⟨w', g, head, eff, y', t', here⟩ := hE p κ gt gp z H E Ends sign v c c₀ l₀ n x wl
    (w.put n { t with keys := keysOf gt z w.b t B (parcelsOf x D test κ) a, points := pts, seen := sn, halted := hl' }) y _ id B (setOf D)
    ⟨D, got, x.task.firstView (ora κ gt gp c v x wl sign) E x.batch D.length test, .stop, false, 0, .none⟩
    ⟨D, [], false, 0, .none, [], [], none, none, [], [], [], false⟩ k req b i w.s.disk A.ok hC A.sizes h.ground h.record.1 h.record.2
    (List.getElem?_eq_some_iff.1 h.shade).1 (List.getElem?_set_self lt)
    ⟨h.base.1, h.base.2, h.base.3, h.base.4, h.base.5, h.base.6, h.base.7, h.base.8⟩
    ⟨A.dealt.1, A.dealt.2, A.dealt.3, A.dealt.4, A.dealt.5, A.dealt.6, A.dealt.7, A.dealt.8⟩ hid
    ⟨fun e he => ⟨(h.noted.past e he).1, (past e he).imp_right .inl⟩, h.noted.apart, h.noted.log⟩
    ⟨h.shaded.who, h.shaded.same, hb.1, hb.2, _, rfl, rfl, rfl, rfl, rfl, q₃.symm, q₄.symm, rfl, nofun, nofun,
      fun _ => ⟨rfl, fun V hV => by rw [Option.mem_def.1 hV]; rfl, nofun⟩⟩ (.inr hr)
    ⟨⟨A.set.1.symm, A.set.2⟩, hl.trans ((congrArg _ A.set.1.symm).trans (length_rising _)), fun l hl => hg l (mem_setOf.1 hl), fun l hl => by
      show keysOf gt z w.b t B _ a l = none
      rw [keysOf, A.no_parcel (hl.imp_left fun q k => q (mem_setOf.2 k))]; rfl⟩
    (by simp [q₃, q₄]) List.length_ofFn rfl
    (by
      rcases cases with ⟨rfl, rfl, q⟩ | ⟨rfl, rfl, rfl, q⟩
      · exact .inl ⟨rfl, hk.symm.trans (if_neg q), rfl, rfl⟩
      · rw [if_pos q] at hk
        exact .inr ⟨[], _, ⟨rfl, rfl, A.first, T⟩, fun l hl ne => (q l hl).1.resolve_right ne, hk ▸ T, hk ▸ M.symm⟩)
    (fun q => absurd q hs.1) (by cases sn <;> simp [hs.2, World.put])
  refine ⟨.ok _, w', move.bind ?_, fun _ => (if_neg fun q => head (congrArg List.head? q)).symm, rfl, ⟨eff.desk, ?_, eff.book, eff.fixed, eff.first,
    eff.disk, eff.opened⟩, y', t', here⟩
  · unfold afterTest
    rw [if_neg (by simp)]
    exact g.map pure
  · obtain ⟨a₁, a₂, a₃, a₄, t'', a₅⟩ := eff.state
    exact ⟨a₁, a₂, a₃, a₄, t'', a₅.trans (List.set_set ..)⟩
theorem Ready.entries (A : Ready gt gp z sign w.b t B x c c₀ v wl D test header own req₀) {γ : Type} (l : List γ) (d : γ) (len : l.length = D.length) :
    D.zip l = D.map (fun a => (a, l.getD (D.idxOf a) d)) ∧ ∀ a ∈ D, ∃ i : Party p, num i = a :=
  ⟨zip_idx d (A.set.1 ▸ rising_nodup _) len, fun a ha => (of_mem_rising (A.set.1.symm ▸ ha)).imp fun _ q => q.2⟩
theorem Ready.key_self (A : Ready gt gp z sign w.b t B x c c₀ v wl D test header own req₀) :
    (keysAt (ora κ gt gp c v x wl sign) x D test).getD (D.idxOf (num t.party)) none = some (zeros 32) := by
  have lt := List.idxOf_lt_length_of_mem (show num t.party ∈ D from mem_setOf.1 A.set.2.2.1)
  rw [keysAt, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_mapIdx, List.getElem_idxOf, if_pos A.base.me.1.symm]
theorem getD_keys (K : List (Option Bytes)) (k : ℕ) (h : k < K.length) :
    (K.map (·.getD (zeros 32))).getD k [] = (K.getD k none).getD (zeros 32) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
theorem elim_map (k : Option Key) : (k.map bytesOf).getD (zeros 32) = k.elim (zeros 32) bytesOf := by cases k <;> rfl

theorem tests_of (hE : Enters) : Tests := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b ok hC hκ h hid ph short
  have hp := h.phased; have hs := h.shaded.phase; have hn := h.noted.past
  unfold Phased at hp
  rcases e : x.phase with _ | ⟨header, own, got⟩ | _ | _ <;> simp only [e] at ph hp hs hn <;> try cases ph
  obtain ⟨B, dealt, waits, rfl, clean⟩ := hp
  unfold handleT Member.handle
  refine follows_after .get ?_
  simp only [h.record.1, hs.1, e]
  refine follows_after (gives_wellFormed (c := c) (v := v) (wl := wl) hs.2.1 h.shaded.who.2.1 h.shaded.who.2.2.2.1 header b) ?_
  unfold Member.test
  rcases hw : x.wellFormed (ora κ gt gp c v x wl sign) header b with _ | ⟨D, req⟩
  · exact refuses h _
  have A : Ready gt gp z sign w.b t B x c c₀ v wl D b header own req := ⟨ok, hκ, h.ground, h.base, dealt, waits, hw, short⟩
  simp only [testOf_eq D b hs.2.1 h.shaded.who.2.1]
  rw [if_neg (by have := A.parsed.2.2.1; have := ok.2.1; simp; omega)]
  let K := keysAt (ora κ gt gp c v x wl sign) x D b
  obtain ⟨zip, num_of⟩ := A.entries K none (by simp [K, keysAt])
  have key (i) (hi : num i ∈ D) (ne : i ≠ t.party) := A.key_at (a := fun _ => none) hi ne (by simp [clean])
  have mem (i : Party p) : num i ∈ ((D.zip K).filter fun a => a.2 = none ∧ (x.me, a.1) ∉ x.batch.objections).map (·.1) ↔
      i ∈ lateOf gt z w.b t B (parcelsOf x D b κ) fun _ => none := by
    simp only [zip, List.filter_map, List.map_map, Function.comp_def, List.map_id', List.mem_filter, decide_eq_true_eq, lateOf, mem_filter,
      mem_univ, true_and, h.base.me.1, dealt.objections, Option.isSome_none, Bool.false_eq_true, and_false, not_false_eq_true, and_true]
    by_cases q : num i ∈ D ∧ i ≠ t.party
    · rw [key i q.1 q.2, A.parcel q.1 q.2]; simp [q.1]
    · rw [A.no_parcel (by tauto)]
      refine iff_of_false (fun k => q ⟨k.1, ?_⟩) (by simp)
      rintro rfl; exact absurd (A.key_self.symm.trans k.2.1) nofun
  obtain ⟨missing, hm⟩ : ∃ m, ((D.zip K).filter fun a => a.2 = none ∧ (x.me, a.1) ∉ x.batch.objections).map (·.1) = m := ⟨_, rfl⟩
  rw [show D.mapIdx _ = K from rfl]
  rw [hm] at mem ⊢
  have sub : missing.Sublist D := by
    rw [← hm, zip, List.filter_map, List.map_map]; simpa [Function.comp_def] using List.filter_sublist
  split_ifs with none_missing
  · refine begins (a := fun _ => none) (got := K.map (·.getD (zeros 32))) hE hC h hid A hs.2 (fun e he => .inl (hn e he).2) (dealt.size.1 ▸ A.parsed.2.1) (by simp [K, keysAt])
      (fun i hi ne => by rw [getD_keys _ _ (by simpa [K, keysAt] using List.idxOf_lt_length_of_mem hi), key i hi ne, elim_map]) ?_
      fun ⟨i, hi⟩ => by simpa [none_missing] using (mem i).2 hi
    rw [decide_eq_true_eq, zip]
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine ⟨fun ⟨a, ha, k, _⟩ => ?_, fun ⟨i, hi, ne, k⟩ => ⟨_, hi, by rw [key i hi ne, k]; rfl, by_contra fun q => ?_⟩⟩
    · obtain ⟨i, rfl⟩ := num_of a ha
      have ne : i ≠ t.party := by rintro rfl; exact absurd (A.key_self.symm.trans k) nofun
      exact ⟨i, ha, ne, Option.map_eq_none_iff.1 ((key i ha ne).symm.trans k)⟩
    · have := (mem i).2 (mem_filter.2 ⟨mem_univ _, k, by rw [A.parcel hi ne]; rfl, by rwa [← dealt.objections, ← h.base.me.1], by simp⟩)
      simp [none_missing] at this
  generalize hL : lateOf gt z w.b t B (parcelsOf x D b κ) (fun _ => none) = late at mem
  obtain ⟨σ, l, law, hσ, perm⟩ := lawC_signs (gt := gt) (z := z) (R := w.R) h.base.me.2 .objection (· ∈ late)
    (fun i => .objection (c₀.keys t.party).2 (c₀.keys i).1) w.b
  have some_iff (i) : (σ i).isSome ↔ i ∈ late := by
    have := hσ i
    split_ifs at this with q
    · obtain ⟨_, e⟩ := this; exact iff_of_true (by rw [e]; rfl) q
    · simp [this, q]
  have move : Gives gt gp z H E sign (moveT κ (.test y.n (setOf D) (headsOf x D b) (parcelsOf x D b κ) (sigsOf x D b κ) fun _ => none)) w
      { sigs := σ } { w.put n { t with objected := t.objected ∪ late } with b := { w.b with signed := l ++ w.b.signed } } := .move (by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ none_missing
    obtain ⟨i, rfl⟩ := num_of a (sub.subset ha)
    rw [drive_test h A, lawC, lawWith_map, ← lawC, lawC_test A.signs A.opens A.own_head, hL, if_pos ⟨i, (mem i).1 ha⟩, lawC, lawWith_seq,
      ← lawC, law, PMF.pure_bind, lawWith_pure, PMF.pure_map]; rfl)
  have same : (D.filter fun i => ((Drawn.party p i).bind σ).isSome) = missing := eq_of_rises
    ((A.set.1 ▸ rising_rises _).sublist List.filter_sublist) ((A.set.1 ▸ rising_rises _).sublist sub) fun a => by
      rw [List.mem_filter]
      refine ⟨fun ⟨ha, k⟩ => ?_, fun ha => ⟨sub.subset ha, ?_⟩⟩
      · obtain ⟨i, rfl⟩ := num_of a ha
        rw [party_num, Option.bind_some] at k
        exact (mem i).2 ((some_iff i).1 k)
      · obtain ⟨i, rfl⟩ := num_of a (sub.subset ha)
        rw [party_num, Option.bind_some]
        exact (some_iff i).2 ((mem i).1 ha)
  have text (i : Party p) : (seen κ gt gp).digest 11 (c.linkKey x.me ++ c.keys.getD (num i - 1) []) =
      digestBytes (gt (.hash (.objection (c₀.keys t.party).2 (c₀.keys i).1))) ∧ (c.linkKey x.me ++ c.keys.getD (num i - 1) []).length = 4160 := by
    obtain ⟨-, k₁, -, k₂, -⟩ := h.ground.keys t.party
    obtain ⟨k₃, -, k₄, -⟩ := h.ground.keys i
    have len : (c.linkKey x.me ++ c.keys.getD (num i - 1) []).length = 4160 := by
      rw [List.length_append, h.base.me.1, k₂]; exact congrArg _ k₄
    refine ⟨seen_digest A.small ?_ ⟨k₁ ▸ k₂, k₃ ▸ k₄⟩ (by rw [len]; norm_num), len⟩
    simp only [raw, k₁, k₃, h.base.me.1]; rfl
  obtain ⟨o, tw, notes, k₁, k₂⟩ := gives_notes (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (w := { w.put n { t with
      objected := t.objected ∪ late } with
      b := { w.b with signed := l ++ w.b.signed }, d := { w.d with shades := w.d.shades.set y.n { y with phase := .objected missing b } } }) 11
    (missing.map fun i => c.linkKey x.me ++ c.keys.getD (i - 1) [])
    (((A.set.1 ▸ rising_nodup _).sublist sub).map_on fun a ha a' ha' q => by
      obtain ⟨i, rfl⟩ := num_of a (sub.subset ha)
      obtain ⟨i', rfl⟩ := num_of a' (sub.subset ha')
      have q := List.append_cancel_left q
      have lt (j : Party p) : num j - 1 < c.keys.length := by rw [h.ground.sizes.1]; exact j.isLt
      rw [List.getD_eq_getElem _ _ (lt i), List.getD_eq_getElem _ _ (lt i'), h.ground.distinct.getElem_inj_iff] at q
      exact congrArg (· + 1) q)
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, rfl⟩ := num_of i (sub.subset hi)
      rw [(text i).2]; norm_num)
    fun e he a _ q => by have := (hn e he).2; rw [q] at this; exact absurd (Option.some.inj this) (by decide)
  have lt : n < w.s.procs.length := (List.getElem?_eq_some_iff.1 h.proc).1
  refine ⟨.ok (11 :: missing.flatMap fun i => byte x.me :: byte i :: sigBytes' κ ((Drawn.party p i).bind σ)),
    { w.put n { t with objected := t.objected ∪ late } with
      b := { w.b with signed := l ++ w.b.signed }
      d := { w.d with
        shades := w.d.shades.set y.n { y with phase := .objected missing b }, twin := tw
        signed := ((missing.map fun i => c.linkKey x.me ++ c.keys.getD (i - 1) []).reverse.map fun a =>
          (byte 11 :: a, (seen κ gt gp).digest 11 a)) ++ w.d.signed } }, move.bind ?_, fun fit => ?_, rfl,
    ⟨⟨rfl, rfl, rfl, rfl, k₁, _, by rw [h.shaded.who.1]⟩, ⟨rfl, rfl, rfl, rfl, _, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩,
      .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, nofun⟩⟩, { y with phase := .objected missing b }, { t with objected := t.objected ∪ late },
    ⟨h.ground.1, h.ground.2, h.ground.3, h.ground.4, h.ground.5, h.ground.6, h.ground.7, h.ground.8⟩, h.record,
    by rw [h.shaded.who.1]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.shade).1, List.getElem?_set_self lt,
    ⟨h.base.1, h.base.2, h.base.3, h.base.4, h.base.5, h.base.6, h.base.7, h.base.8⟩,
    ⟨B, header, ⟨dealt.1, dealt.2, dealt.3, dealt.4, dealt.5, dealt.6, dealt.7, dealt.8⟩, waits,
      by ext i; simp only [clean, empty_union, setOf, mem_filter, mem_univ, true_and, mem], short, D, req, hw, rfl, hm.symm, decide_eq_true_iff⟩,
    ⟨h.shaded.who, h.shaded.same, rfl, hs.2⟩, fun e he => ?_, k₂ h.noted.apart, ?_⟩
  · unfold afterTest
    simp only [same]
    rw [if_pos none_missing, ← h.shaded.who.2.1]
    refine (Gives.setShade _).bind (Gives.get.bind ?_)
    rw [List.mapM_map, ← h.shaded.who.2.1] at notes
    split
    · rename_i c' q
      cases q.symm.trans h.record.1
      exact notes.bind (.pure _)
    · rename_i q
      exact absurd h.record.1 (q _)
  · refine (congrArg (11 :: ·) (List.flatMap_congr fun a ha => ?_)).trans (if_neg nofun).symm
    obtain ⟨i, rfl⟩ := num_of a (sub.subset ha)
    have := hσ i
    rw [if_pos ((mem i).1 ha)] at this
    obtain ⟨b', e⟩ := this
    rw [party_num, Option.bind_some, e, signWith, show w.R = _ from fit, h.base.task.1, objectionText]
    exact congrArg (_ :: _ :: ·) ((sign_eq hid .objection _).symm.trans (congrArg _ (text i).1.symm))
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
      exact ⟨rfl, .inr rfl⟩
    · exact ⟨(hn e he).1, .inl (hn e he).2⟩
  · obtain ⟨l₁, e₁, e₂⟩ := h.noted.log
    refine ⟨l ++ l₁, by rw [List.append_assoc, ← e₁], ?_⟩
    rw [List.map_append, List.map_append]
    refine .append ((perm.map _).trans ?_) e₂
    have : (((List.finRange p.N).filter (· ∈ late)).map num).Perm missing :=
      (List.perm_ext_iff_of_nodup (((List.nodup_finRange _).filter _).map num_injective) ((A.set.1 ▸ rising_nodup _).sublist sub)).2 fun a => by
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        refine ⟨fun ⟨i, hi, e⟩ => e ▸ (mem i).2 hi, fun ha => ?_⟩
        obtain ⟨i, rfl⟩ := num_of a (sub.subset ha)
        exact ⟨i, (mem i).1 ha, rfl⟩
    rw [List.map_map, List.map_map, List.map_reverse, List.map_map]
    refine .trans (.of_eq ?_) ((this.map _).trans (List.reverse_perm _).symm)
    rw [List.map_map]
    exact List.map_congr_left fun i _ => (drop_enc ..).trans (text i).1.symm
theorem answered_of (hE : Enters) : Answered := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b ok hC hκ h hid ph short
  have hp := h.phased; have hs := h.shaded.phase; have hn := h.noted.past
  unfold Phased at hp
  rcases e : x.phase with _ | _ | ⟨own, got, missing, failed, test⟩ | _ <;> simp only [e] at ph hp hs hn <;> try cases ph
  obtain ⟨B, header, dealt, waits, objected, short', D, req₀, hw, rfl, hm, hf⟩ := hp
  have A : Ready gt gp z sign w.b t B x c c₀ v wl D test header own req₀ := ⟨ok, hκ, h.ground, h.base, dealt, waits, hw, short'⟩
  unfold handleT Member.handle
  refine follows_after .get ?_
  simp only [h.record.1, hs.1, e, hs.2.1, Member.answered, A.parsed.1]
  rcases hl : parties b 0 x.batch.listed with _ | l
  · exact refuses h _
  dsimp only
  rcases hr : request b (1 + l.length * (1 + sealBytes)) D x.batch.f with _ | req
  · exact refuses h _
  dsimp only
  by_cases q : l ≠ missing
  · rw [if_pos q, if_pos q]; exact refuses h _
  rw [if_neg q, if_neg q, testOf_eq D test hs.2.1 h.shaded.who.2.1]
  obtain rfl : l = missing := not_not.1 q
  change l = ((D.zip (keysAt (ora κ gt gp c v x wl sign) x D test)).filter _).map _ at hm
  change _ ↔ ∃ a ∈ D.zip (keysAt (ora κ gt gp c v x wl sign) x D test), _ at hf
  generalize hK : keysAt (ora κ gt gp c v x wl sign) x D test = K at hm hf
  have len : K.length = D.length := by rw [← hK]; simp [keysAt]
  obtain ⟨zip, num_of⟩ := A.entries K none len
  have self : K.getD (D.idxOf (num t.party)) none ≠ none := by rw [← hK, A.key_self]; nofun
  have mem (a : ℕ) : a ∈ l ↔ a ∈ D ∧ K.getD (D.idxOf a) none = none ∧ (x.me, a) ∉ x.batch.objections := by
    simp only [hm, zip, List.filter_map, List.map_map, Function.comp_def, List.map_id', List.mem_filter, decide_eq_true_eq]
  have ne {i : Party p} (hi : num i ∈ l) : i ≠ t.party := by
    rintro rfl; exact self ((mem _).1 hi).2.1
  let a : Party p → Option ((prims κ).kem.CT × Key) := fun i => if num i ∈ l then
    let sl := cut b (1 + l.length + l.idxOf (num i) * sealBytes) sealBytes; some (sl.take kemBytes, keyOf (cut sl kemBytes 32)) else none
  have old (i) (hi : num i ∈ D) (ne : i ≠ t.party) (q : num i ∉ l) :
      K.getD (D.idxOf (num i)) none = (keysOf gt z w.b t B (parcelsOf x D test κ) a i).map bytesOf :=
    hK ▸ A.key_at hi ne (by rw [objected]; exact fun k => q (mem_setOf.1 k))
  have new (i : Party p) (hi : num i ∈ l) : x.batch.unseal (ora κ gt gp c v x wl sign) true (num i) x.me x.spareSeed
      (cut b (1 + l.length + l.idxOf (num i) * sealBytes) sealBytes) (cut (x.parcel D test (D.idxOf (num i))) sealBytes 64) =
      (keysOf gt z w.b t B (parcelsOf x D test κ) a i).map bytesOf := by
    have hD := ((mem _).1 hi).1
    have lt := Nat.mul_le_mul_right sealBytes (Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem hi))
    have obj : i ∈ t.objected := by rw [objected]; exact mem_setOf.2 hi
    rw [keysOf, A.parcel hD (ne hi), Option.elim_some, evC_unmask h.base.me.2, h.base.me.1, show x.parcel D test (D.idxOf (num i)) = pb x D test i from rfl,
      unseal_eq A.small ora_seen dealt.sid hκ _ _ _ _ h.base.hello.2.2.2 (length_cut (i := 1 + l.length + l.idxOf (num i) * sealBytes) (by rw [(request_some hr).2.2.2, Nat.mul_add]; rw [Nat.succ_mul] at lt; omega))
      (length_cut (i := sealBytes) (n := 64) (A.long hD (ne hi)))]
    simp only [a, obj, if_pos hi, if_true, Option.getD_some, Option.isSome_some, and_self, or_true, decide_true, h.base.hello.2.1]
    rfl
  refine begins (a := a) hE hC h hid A hs.2 (fun e he => (hn e he).2) (dealt.size.1 ▸ hr) (by simp [len]) (fun i hi ne' => ?_) ?_ ?_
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
      · obtain ⟨i, rfl⟩ := num_of u hu
        have ne' : i ≠ t.party := by rintro rfl; exact self k
        exact ⟨i, hu, ne', Option.map_eq_none_iff.1 ((old i hu ne' fun q => ((mem _).1 q).2.2 sp).symm.trans k)⟩
      · obtain ⟨i, rfl⟩ := num_of u ((mem _).1 hu).1
        exact ⟨i, ((mem _).1 hu).1, ne hu, Option.map_eq_none_iff.1 ((new i hu).symm.trans k)⟩
    · by_cases q : num i ∈ l
      · exact .inr ⟨_, q, by rw [new i q, k]; rfl⟩
      · have := old i hi ne' q
        rw [k] at this
        exact .inl ⟨_, hi, this, by_contra fun sp => q ((mem _).2 ⟨hi, this, sp⟩)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k, hu, sp, no⟩ := (mem_filter.1 hi).2
    have hD : num i ∈ D ∧ i ≠ t.party := by
      by_contra q; rw [A.no_parcel (by tauto)] at hu; cases hu
    have q : num i ∉ l := fun q => no ⟨by rw [objected]; exact mem_setOf.2 q, by simp [a, q]⟩
    exact q ((mem _).2 ⟨hD.1, by rw [old i hD.1 hD.2 q, k]; rfl, by rwa [h.base.me.1, dealt.objections]⟩)
theorem answers_of (hA : AnswerEq) : Answers := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b ok _ hκ h _ ph short
  have hp := h.phased; have hs := h.shaded.phase
  unfold Phased at hp
  rcases e : x.phase with _ | _ | ⟨own, got, missing, failed, test⟩ | _ <;> simp only [e] at ph hp hs <;> try cases ph
  obtain ⟨B, header, dealt, -⟩ := hp
  unfold handleT Member.handle
  refine follows_after .get ?_
  simp only [h.record.1, hs.1, e]
  obtain ⟨g, k⟩ := hA p κ gt gp z H E sign w t B v c c₀ x wl y b ok hκ h.ground h.record.1 h.record.2 h.base dealt (h.shaded.who.1 ▸ h.proc)
    hs.2.1 h.shaded.who.2.1 short
  rcases q : x.answer (Drawn.oracles κ (glued κ wd gt gp) c v x.me wl sign) b with a | a <;> rw [q] at g k
  · exact ⟨_, w, g, fun _ => .inl rfl, rfl, effect_refl h, y, t, h⟩
  · obtain ⟨a, x'⟩ := a
    obtain ⟨rfl, k₂⟩ := k _ rfl
    exact ⟨_, w, g, fun _ => (if_neg fun q => absurd (k₂.symm.trans (congrArg List.head? q)) (by decide)).symm, rfl, effect_refl h, y, t, h⟩
end Gyre.Party.Bridge.Test
