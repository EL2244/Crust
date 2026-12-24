import Refine.Gyre.Proof.ConductSet
/-! # conduct.rs: the openings after the lock, and the signature -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead} {a : Slice (U32 × Str)}

attribute [local irreducible] High
/-- The next opening of the same use goes out. -/
theorem next_done (hW : Words64) (hi : Mirrors c d) {own} (hn : Noting O d (strings own)) (hl : d.log.length < 2 ^ 57) (lk : d.locked = true)
    {next : Stage} (hm : next = .Second ∨ next = .Third) {v g st}
    (hP : (core c).At { node d with plan := .show v [] g, shown := d.shown + 1, set := st } next) :
    (do let y ← lift (Std.Array.to_slice (Array.make 1#usize [message.OPENED] : Array U8 1#usize))
        Coordinator.send c (alloc.slice.Slice.into_vec y) own next) ⦃ e c' =>
      Done O (afterOpen { d with set := st } (strings own) (.show v [] g)) e c' ⦄ := by
  rw [afterOpen, if_pos rfl, enter_next (by exact lk)]
  exact opened_done (d := { d with set := st, plan := .show v [] g, shown := d.shown + 1 }) hW { hi with } { hn with toFirm := { hn.toFirm with } } hl
    (by rcases hm with rfl | rfl <;> rfl) (by rcases hm with rfl | rfl <;> simp [Summing]) (by rcases hm with rfl | rfl <;> nofun) hP
theorem first_opening_done (hW : Words64) (hA : Answers O) (h : Takes O c d a) (hs : c.stage = .First) {v note g} (e : d.plan = .show v note g) :
    conduct.Coordinator.first_opening c a ⦃ e c' => Done O (d.shares O H E decoder v g (said a.val)) e c' ⦄ := by
  have hp := h.prog
  rw [Prog, hs] at hp
  obtain ⟨lk, sh, hp⟩ := hp
  have lk0 : d.locked = true := lk
  have sh' : decide (d.shown = 1) = true := decide_eq_true sh
  unfold conduct.Coordinator.first_opening
  rw [kind_eq, bind_tc_ok]
  obtain ⟨hk, st, m, e'⟩ | hp := hp
  · have hk : c.task.kind = .Keygen := hk
    obtain ⟨v', g', e2, hv, hg⟩ := key_first m
    obtain ⟨rfl, -, rfl⟩ := Plan.show.inj (e.symm.trans (e'.trans e2))
    simp only [hk, kindIdx, Nat.reduceEqDiff, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (open_or hW hA h (by simp [hs]) _ (by simp)) ?_
    rw [show (16#usize).val = v.length from hv.symm]
    rintro ⟨r, c1⟩ (⟨rfl, i0, e1⟩ | ⟨values, own, o, d1, rfl, e1, i1, k1, ho, lo, n1, t1, hl⟩)
    · rw [shares_none e1 lk]; exact fail_done i0 (h.starts.toFirm.name _)
    obtain ⟨seed, es, v', g', e3, hv', hg'⟩ := spec_imp_exists (hg _ o (deref_val values ▸ ho) (lo.trans hv))
    rw [shares_some e1 lk (by rw [e3]; nofun), e3]
    refine spec_bind (Pₘ := (· = seed)) (es ▸ (spec_ok _).2 rfl) fun _ e4 => ?_
    rw [e4]
    rw [← n1] at lk sh st
    refine next_done (c := { c1 with rho := seed }) hW { i1 with } t1 hl lk (.inl rfl) ⟨lk, congrArg (· + 1) sh, .inl ⟨?_, ?_, v', g', _, rfl, hv', hg'⟩⟩
    · exact (congrArg (·.kind) k1.task).trans hk
    · rw [show d1.set = [] from st]; rfl
  have hk : c.task.kind = .Sign := hp.1
  obtain ⟨o1, o8, s, y, hs', -⟩ := signing h.is.task h.starts.valid hk
  have hc := hp.2.1
  obtain ⟨v', note', g', e', hv, hn⟩ := hp.digits hs' o1
  obtain ⟨rfl, -, rfl⟩ := Plan.show.inj (e.symm.trans e')
  have h8 : (core c).setOf.length ≤ 8 := (core c).set_le.trans o8
  have : finish.DIGIT_VALUES.val = 308 := by unfold finish.DIGIT_VALUES; rfl
  have big := @usize_big
  simp only [hk, decide_true, if_true, LawfulMonad.bind_assoc]
  refine spec_bind (size_spec hc) fun size hsize => ?_
  step as ⟨n, en⟩
  rw [this] at en
  refine spec_bind (open_or hW hA h (by simp [hs]) _ (by omega)) ?_
  rw [show n.val = v.length by omega]
  rintro ⟨r, c1⟩ (⟨rfl, i0, e1⟩ | ⟨values, own, o, d1, rfl, e1, i1, k1, ho, lo, n1, t1, hl⟩)
  · rw [shares_none e1 lk]; exact fail_done i0 (h.starts.toFirm.name _)
  rw [← k1.1] at hn hc h8 hv
  rw [← n1] at hn lk sh
  obtain ⟨P, hP, hn⟩ := hn o lo
  refine spec_bind (size_spec (c := { c1 with challenges := _ }) hc) fun i hi => spec_bind (challenges_loop (k := core c1) h8 (hc.1.trans hc.2) ho
    (lo.trans hv) hP hi) fun chs ⟨l1, l2⟩ => ?_
  obtain ⟨⟨v', g', e3⟩, hn⟩ := hn chs l1 l2
  rw [shares_some e1 lk0 (by rw [e3]; nofun), sh']
  rw [e3] at hn ⊢
  exact next_done (c := { c1 with challenges := chs }) hW { i1 with } t1 hl lk (.inl rfl) ⟨lk, congrArg (· + 1) sh, .inr ⟨l1, hn⟩⟩
theorem public_vector_done (hW : Words64) (hA : Answers O) (h : Takes O c d a) (hs : c.stage = .Second) (hk : c.task.kind ≠ .Sign) {v note g}
    (e : d.plan = .show v note g) :
    conduct.Coordinator.public_vector c a ⦃ e c' => Done O (d.shares O H E decoder v g (said a.val)) e c' ⦄ := by
  have hp := h.prog
  rw [Prog, hs] at hp
  obtain ⟨lk, sh, ⟨hk', st, v', g', s1, e', hv, hg⟩ | hp⟩ := hp
  swap
  · exact absurd hp.2.1 hk
  obtain ⟨rfl, -, rfl⟩ := Plan.show.inj (e.symm.trans e')
  have := N2_val
  unfold conduct.Coordinator.public_vector
  refine spec_bind (open_or hW hA h (by simp [hs]) _ (by omega)) ?_
  rw [show circuit.N2.val = v.length by omega]
  rintro ⟨r, c1⟩ (⟨rfl, i0, e1⟩ | ⟨values, own, o, d1, rfl, e1, i1, k1, ho, lo, n1, t1, hl⟩)
  · rw [shares_none e1 lk]; exact fail_done i0 (h.starts.toFirm.name _)
  have e3 := hg o (lo.trans hv)
  rw [shares_some e1 lk (by rw [e3]; nofun), e3]
  rw [← k1.1] at hk' ⊢
  rw [← n1] at lk st
  have ht : Holds values.deref.val (List.ofFn fun j : Fin (6 * 256) => o.getD j 0) := by rw [ofFn_getD (lo.trans hv), deref_val]; exact ho
  refine spec_bind (expands.2 c1.rho values.deref) fun key ⟨q1, q2⟩ => ?_
  have st : d1.set = [] := st
  exact opened_done (c := { c1 with made := key }) (d := { d1 with set := Party.Lead.feed (d.shown = 1) d1.set o, tried := d1.tried + (Party.Lead.feed (d.shown = 1) d1.set o).length, plan := .store (Rust.fixed 32 c1.rho.val) (o.getD · 0) s1 }) (next := .Storing) hW
    { i1 with tried := by rw [st]; exact i1.tried } { t1 with toFirm := { t1.toFirm with } } hl rfl (by simp [Summing]) nofun
    ⟨lk, hk', _, _, s1, rfl, q1.trans (and_iff_left ⟨_, ht⟩), fun k hk => q2 k hk _ ht⟩
theorem responses_done (hW : Words64) (hA : Answers O) (h : Takes O c d a) (hs : c.stage = .Second) (hk : c.task.kind = .Sign) {v note g}
    (e : d.plan = .show v note g) :
    conduct.Coordinator.responses c a ⦃ e c' => Done O (d.shares O H E decoder v g (said a.val)) e c' ⦄ := by
  have hp := h.prog
  rw [Prog, hs] at hp
  obtain ⟨lk, sh, ⟨hk', -⟩ | ⟨lc, hp⟩⟩ := hp
  · exact nomatch hk.symm.trans hk'
  have lk0 : d.locked = true := lk
  have sh' : decide (d.shown = 1) = false := decide_eq_false (by have : d.shown = 2 := sh; omega)
  obtain ⟨o1, o8, s, y, hs', -⟩ := signing h.is.task h.starts.valid hk
  have hc := hp.2.1
  have ht := hp.2.2.2.1
  have h8 : (core c).setOf.length ≤ 8 := (core c).set_le.trans o8
  have big := @usize_big
  have lz : ((core c).setOf.zip (core c).challenges.val).length = (core c).setOf.length := hp.2.2.2.2.1
  unfold conduct.Coordinator.responses
  refine spec_bind (size_spec hc) fun size hsize => spec_bind values_2816 fun i ei => ?_
  step as ⟨n, en⟩
  rw [ei] at en
  refine spec_bind (open_or hW hA h (by simp [hs]) _ (by omega)) ?_
  cases hf : (core c).task.form <;> rw [hf] at hp
  · replace hp : (core c).InSet (node d) ((core c).setOf.zip (core c).challenges.val) (fun key a => Challenged .Short key a.1 a.2) (fun a => High a.2) 1 := hp
    obtain ⟨v', note', g', e', hv, hn⟩ := hp.last (n := fun _ => 2816) (test := fun a o => finish.accepts s.key a.2 o) (ch := (·.2))
      (sig := fun a o => finish.signature s.key a.2 o) (m := 640) (fun _ _ h => h) (fun i a h => (zip_get h).2) hs' o1
    obtain ⟨rfl, -, rfl⟩ := Plan.show.inj (e.symm.trans e')
    have hv : v.length = (core c).setOf.length * 2816 := by rw [hv, List.map_const', List.sum_replicate_nat, lz]
    rw [show n.val = v.length by omega]
    rintro ⟨r, c1⟩ (⟨rfl, i0, e1⟩ | ⟨values, own, o, d1, rfl, e1, i1, k1, ho, lo, n1, t1, hl⟩)
    · rw [shares_none e1 lk]; exact fail_done i0 (h.starts.toFirm.name _)
    rw [← k1.1] at hn hc h8 hv hf ht lz lc hsize
    rw [← n1] at hn lk ht
    rw [← k1.task] at hs' hk
    obtain ⟨T, hT, hn⟩ := hn o lo
    simp only [Std.uncurry_apply_pair, hs']
    refine spec_bind (form_eq _ _) fun b hb => ?_
    rw [if_neg (fun c => nomatch hf.symm.trans (hb.1 c))]
    have lc : c1.challenges.val.length = (core c1).setOf.length := lc
    have at' {i ch} (hc : c1.challenges.val[i]? = some ch) : ∃ dv, ((core c1).setOf.zip (core c1).challenges.val)[i]? = some (dv, ch) :=
      ⟨_, List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem (lc ▸ (List.getElem?_eq_some_iff.1 hc).1), hc⟩⟩
    refine spec_bind (first_accepted_spec (T := T) s.key _ (deref_val values ▸ ho) (by rw [deref_val, lc, lo, hv]) fun i ch hch z hz => ?_)
      fun j hj => ?_
    · obtain ⟨dv, hd⟩ := at' (deref_val c1.challenges ▸ hch)
      exact hT i _ hd z (by rwa [sum_const _ _ _ (List.getElem?_eq_some_iff.1 hd).1.le])
    rw [deref_val, lc, ← lz] at hj
    have fin (psi : Words) (sg) (h1 : ∀ a, ((core c1).setOf.zip (core c1).challenges.val)[j.val]? = some a → ∀ z : Slice U32,
        Holds z.val ((o.drop (j.val * 2816)).take 2816) → sg = finish.signature s.key a.2 z)
        (h2 : ∀ ch, c1.challenges.val[j.val]? = some ch → sg = finish.signature s.key ch psi.deref) :
        conduct.Coordinator.verdict { c1 with psi := psi } j own ⦃ e c' => Done O (d.shares O H E decoder v g (said a.val)) e c' ⦄ := by
      obtain ⟨q1, q2⟩ := verdict_done (c := { c1 with psi := psi }) (d := { d1 with set := Party.Lead.feed false d1.set o }) hW { i1 with }
        { t1 with toFirm := { t1.toFirm with } } hl lk hk hc ht hs' (hn j hj sg fun a ha z hz => h1 a ha z
          (by rwa [sum_const _ _ _ (List.getElem?_eq_some_iff.1 ha).1.le] at hz)) fun ch hch _ => by
            rw [show c1.task.form = .Short from hf]; exact ⟨rfl, h2 ch hch⟩
      rw [shares_some e1 lk0 q1, sh']
      exact q2
    split
    · rename_i lt
      have lt : j.val < (core c1).setOf.length := by rw [← hsize]; exact lt
      simp only [LawfulMonad.bind_assoc]
      refine spec_bind values_2816 fun i2 e2 => ?_
      step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
      refine spec_bind values_2816 fun i5 e5 => ?_
      step as ⟨i6, e6⟩
      refine spec_bind (vec_slice ho (i := j.val * 2816) (n := 2816) (by rw [e3, e2]) (by rw [e6, e5, e4]; omega) (by omega)) fun z hz =>
        spec_bind (to_vec32 z) fun psi hpsi => ?_
      have hch := List.getElem?_eq_getElem (lc ▸ lt)
      refine fin psi (finish.signature s.key c1.challenges.val[j.val] psi.deref) (fun a ha z' hz' => ?_) fun ch h => ?_
      · rw [show psi.deref = z' from Slice.ext _ _ (by rw [deref_val, hpsi]; exact holds_words hz hz'),
          Option.some.inj (hch.symm.trans (zip_get ha).2)]
      · rw [Option.some.inj (hch.symm.trans h)]
    · rename_i lt
      have lt : ¬ j.val < (core c1).setOf.length := by rw [← hsize]; exact lt
      rw [bind_tc_ok]
      exact fin c1.psi (fun _ => ok none) (fun a ha => absurd (lz ▸ (List.getElem?_eq_some_iff.1 ha).1) lt)
        fun ch h => absurd (lc ▸ (List.getElem?_eq_some_iff.1 h).1) lt
  · obtain ⟨v', note', g', e', hv, hn⟩ := Core.InSet.bands hp lc hs' o1
    obtain ⟨rfl, -, rfl⟩ := Plan.show.inj (e.symm.trans e')
    rw [show n.val = v.length by omega]
    rintro ⟨r, c1⟩ (⟨rfl, i0, e1⟩ | ⟨values, own, o, d1, rfl, e1, i1, k1, ho, lo, n1, t1, hl⟩)
    · rw [shares_none e1 lk]; exact fail_done i0 (h.starts.toFirm.name _)
    rw [← k1.1] at hn hc h8 hv hf lc hsize
    rw [← n1] at hn lk sh
    rw [← k1.task] at hs'
    obtain ⟨P, hP, hn⟩ := hn o lo
    simp only [Std.uncurry_apply_pair, hs']
    refine spec_bind (form_eq _ _) fun b hb => ?_
    rw [if_pos (hb.2 hf)]
    refine spec_bind (doubts_loop (k := core c1) h8 (hc.1.trans hc.2) lc ho (lo.trans hv) hP hsize) ?_
    rintro ⟨s1, ds⟩ ⟨es, l1, l2⟩
    obtain ⟨⟨v', g', e3⟩, hn⟩ := hn ds l1 l2
    rw [shares_some e1 lk0 (by rw [e3]; nofun), sh']
    rw [e3] at hn ⊢
    simp only [Std.uncurry_apply_pair]
    rw [show s1 = s from es, ← hs']
    exact next_done (c := { c1 with doubts := ds }) hW { i1 with } t1 hl lk (.inr rfl) ⟨lk, congrArg (· + 1) sh, hf, lc, l1, hn⟩
theorem band_done (hW : Words64) (hA : Answers O) (h : Takes O c d a) (hs : c.stage = .Third) {v note g} (e : d.plan = .show v note g) :
    conduct.Coordinator.band c a ⦃ e c' => Done O (d.shares O H E decoder v g (said a.val)) e c' ⦄ := by
  have hp := h.prog
  rw [Prog, hs] at hp
  obtain ⟨lk, sh, hf, lc, ld, hp⟩ := hp
  have lk0 : d.locked = true := lk
  have sh' : decide (d.shown = 1) = false := decide_eq_false (by have : d.shown = 3 := sh; omega)
  have hk : c.task.kind = .Sign := hp.1
  obtain ⟨o1, o8, s, y, hs', -⟩ := signing h.is.task h.starts.valid hk
  have hc := hp.2.1
  have ht := hp.2.2.2.1
  have h8 : (core c).setOf.length ≤ 8 := (core c).set_le.trans o8
  have big := @usize_big
  have lz : ((core c).challenges.val.zip (core c).doubts.val).length = (core c).setOf.length := hp.2.2.2.2.1
  have at' {i b} (hb : (core c).doubts.val[i]? = some b) : ∃ ch, ((core c).challenges.val.zip (core c).doubts.val)[i]? = some (ch, b) :=
    ⟨_, List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem (lc ▸ ld ▸ (List.getElem?_eq_some_iff.1 hb).1), hb⟩⟩
  have small : ∀ b ∈ (core c).doubts.val, finish.Doubt.opens b ⦃ n => n.val = opensOf b ⦄ ∧ opensOf b ≤ 120 := fun b hb => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨ch, hz⟩ := at' hi
    obtain ⟨-, -, -, -, -, A, B, -, hJ⟩ := hp
    obtain ⟨z, -, q, -⟩ := forall₂_at (hJ s hs').2.flip hz
    exact ⟨q.1, q.2.1⟩
  have pre (i : ℕ) : ((((core c).challenges.val.zip (core c).doubts.val).take i).map fun a => opensOf a.2) = ((core c).doubts.val.take i).map opensOf := by
    rw [List.map_take, List.map_take, show (fun a : finish.Challenge × finish.Doubt => opensOf a.2) = opensOf ∘ Prod.snd from rfl, ← List.map_map,
      List.map_snd_zip (lc ▸ ld ▸ le_rfl)]
  obtain ⟨v', note', g', e', hv, hn⟩ := hp.last (n := fun a => opensOf a.2) (test := fun a o => finish.Doubt.accepts a.2 o) (ch := (·.1))
    (sig := fun a _ => finish.Doubt.signature a.2 s.key a.1) (m := 1280) (fun _ _ h => h.2.2) (fun i a h => (zip_get h).1) hs' o1
  obtain ⟨rfl, -, rfl⟩ := Plan.show.inj (e.symm.trans e')
  have hv : v.length = ((core c).doubts.val.map opensOf).sum := by
    have := pre (core c).setOf.length
    rw [List.take_of_length_le lz.le, List.take_of_length_le ld.le] at this
    rw [hv, this]
  have le : v.length ≤ 8 * 120 := by
    rw [hv]
    refine (List.sum_le_card_nsmul _ 120 fun x hx => ?_).trans (by rw [List.length_map, ld, smul_eq_mul]; omega)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact (small b hb).2
  unfold conduct.Coordinator.band
  refine spec_bind (band_values_spec _ (fun b hb => (small b (deref_val c.doubts ▸ hb)).1) (by rw [deref_val]; exact hv ▸ by omega)) fun n en => ?_
  have en : n.val = v.length := by rw [en, deref_val, hv]; rfl
  refine spec_bind (open_or hW hA h (by simp [hs]) _ (by omega)) ?_
  rw [en]
  rintro ⟨r, c1⟩ (⟨rfl, i0, e1⟩ | ⟨values, own, o, d1, rfl, e1, i1, k1, ho, lo, n1, t1, hl⟩)
  · rw [shares_none e1 lk]; exact fail_done i0 (h.starts.toFirm.name _)
  rw [← k1.1] at hn hc hv hf ht lz lc ld at' small pre
  rw [← n1] at hn lk ht
  rw [← k1.task] at hs' hk
  obtain ⟨T, hT, hn⟩ := hn o lo
  have ld : c1.doubts.val.length = (core c1).setOf.length := ld
  refine spec_bind (first_cleared_spec (T := T) _ (deref_val values ▸ ho) (by rw [deref_val, lo, hv]; rfl)
    (fun b hb => (small b (deref_val c1.doubts ▸ hb)).1) fun i b hb z hz => ?_) fun j hj => ?_
  · rw [deref_val] at hb hz
    obtain ⟨ch, hd⟩ := at' hb
    exact hT i _ hd z (by rw [pre]; exact hz)
  rw [deref_val, ld, ← lz] at hj
  have fin (ds : alloc.vec.Vec finish.Doubt) (sg) (h1 : ∀ a, ((core c1).challenges.val.zip (core c1).doubts.val)[j.val]? = some a →
      sg = finish.Doubt.signature a.2 s.key a.1 ∧ ds.val[0]? = some a.2) :
      conduct.Coordinator.verdict { c1 with doubts := ds } j own ⦃ e c' => Done O (d.shares O H E decoder v g (said a.val)) e c' ⦄ := by
    obtain ⟨q1, q2⟩ := verdict_done (c := { c1 with doubts := ds }) (d := { d1 with set := Party.Lead.feed false d1.set o }) hW { i1 with }
      { t1 with toFirm := { t1.toFirm with } } hl lk hk hc ht hs' (hn j hj sg fun a ha _ _ => (h1 a ha).1) fun ch hch lt => by
        rw [show c1.task.form = .Wide from hf]
        have := h1 (ch, _) (List.getElem?_zip_eq_some.2 ⟨hch, List.getElem?_eq_getElem (ld ▸ lt)⟩)
        exact ⟨rfl, _, this.2, this.1⟩
    rw [shares_some e1 lk0 q1, sh']
    exact q2
  dsimp only
  split
  · rename_i lt
    have lt : j.val < c1.doubts.val.length := by simpa using lt
    have hb := List.getElem?_eq_getElem lt
    obtain ⟨ch, hz⟩ := at' hb
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, Std.uncurry_apply_pair, LawfulMonad.bind_assoc]
    refine spec_bind (swap_zero c1.doubts _ hb) fun w hw => fin _ (finish.Doubt.signature c1.doubts.val[j.val] s.key ch) fun a ha => ?_
    obtain rfl := Option.some.inj (hz.symm.trans ha)
    exact ⟨rfl, hw⟩
  · rename_i lt
    have lt : ¬ j.val < c1.doubts.val.length := by simpa using lt
    rw [bind_tc_ok]
    exact fin c1.doubts (fun _ => ok none) fun a ha => absurd (List.getElem?_eq_some_iff.1 (zip_get ha).2).1 lt
end Refine.Gyre
