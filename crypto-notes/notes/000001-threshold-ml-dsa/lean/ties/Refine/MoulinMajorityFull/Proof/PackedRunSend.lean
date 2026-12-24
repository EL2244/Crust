import Refine.MoulinMajorityFull.Proof.PackedRunCarry
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

theorem send_meets {C : Setting G Self S} (hC : C.Ok) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) {x : Self} {s : S} {γ : ℕ → Broadcast G}
    {c : packed.program.Packed} {mw ms : Prog} {g : packed.prepare.Ground} (hx : C.At n x s)
    (hr : 4 ≤ n → γ 3 = C.R.r3 s ∧ Packed.Test C.t γ 3)
    (hc : Is c C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ n mw ms)
    (hb : Boardable c C.t C.party (C.V s) γ n mw) (hg : GroundIs C.party C.t (C.R.told s) g)
    (hmix : ∀ e ∈ c.named.val.drop c.next.val, e.2.1.kind = .Mixed → polysPerUnit C.t ∣ e.2.1.covers.val.length)
    (hsix : n = 6 → ∀ e ∈ c.named.val.drop c.next.val, ∃ b < C.t.attempts / 4,
      e.1.val = placesTo C.t 6 + 44 * polysPerUnit C.t * b ∧ e.2.1.covers.val.length = 44 * polysPerUnit C.t)
    (hthree : n = 3 → c.wide.claims.val.length = 1 ∧ c.wide.received.val = 0)
    (hreads : ∀ e ∈ c.reads.val, e.1.val < placesTo C.t n)
    (hroom : mw.Fits (2 ^ 24) ∧ ms.Fits (2 ^ 24) ∧ ms.kept.length ≤ 2 ^ 30) (hwait : n ≠ 7 → ∀ w, ms.wait w = false)
    (hseven : n = 7 → ms.landed = 0 ∧ ms.values = [] ∧ ms.count = 256 * C.t.attempts ∧
      ms.boarding (ms.path 0) = (crossRelations C.t (γ 3)).map (onPoints (MoulinMajority.read (C.V s))))
    {more : alloc.vec.Vec wire.Field} {data : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hmore : List.Forall₂ (FieldIs C.t (n - 1) (decide (n = 3))) more.val (further C.t n))
    (hthin : ∀ f ∈ more.val, Thin f)
    (hdata : owned data.val = (further C.t n).map
      (entryAt C.party C.t C.i C.A C.R s ((sentAt C.t γ C.i n).body (C.p.own s)))) :
    Meets X.toTables (fun z : Self × packed.program.Packed => C.line z.1) endKind
      (exchange_packed C.run x c g (decide (n ≠ 11)) more data (decide (n = 7)))
      ((sendOn C.p (decide (n ≠ 4)) (sentAt C.t γ C.i n)).run s) (C.line x) fun r z w => ∃ d y, r = .Ok d ∧ w.1 = .done y ∧
        d.2.val = giveAt n + 1 ∧ (if n = 4 then C.Mid d.1 z.1 w.2 else C.At (n + 1) z.1 w.2) ∧
        LandsAt C.party C.t C.i C.R n d.1 y.1 (C.p.own s) (C.p.own w.2) w.2 ∧
        ∃ ms', Flew C n γ s c mw ms y.1 w.2 z.2 ms' := by
  have ht := hC.task
  have big := wide_max hC.wide
  have sz := shown_le ht h3 h11
  have lm : more.val.length ≤ 3 ∧ data.val.length ≤ 3 := by
    have l1 := hmore.length_eq; have l2 := congrArg List.length hdata
    obtain ⟨e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := further_eq ht.packed
    simp only [owned, List.length_map] at l2
    interval_cases n <;> simp_all
  unfold exchange_packed
  refine meets_pre (board_spec hc hb h11) ?_
  rintro ⟨⟨shows, entry⟩, c₁⟩ ⟨b1, b2, b3, b4, b5, hA, b6, b7, b8, b9, b10, b11, -, b13⟩
  dsimp only at b1 b2 b3 b4 b5 hA b6 b7 b8 b9 b10 b11 b13
  have hk : c₁.layout.k.val = C.t.slots := b7 ▸ hc.layout.k
  have six (h6 : n = 6) := nx_first (L := 44 * polysPerUnit C.t) (by have := c_pos ht; omega) (C.t.attempts / 4) (placesTo C.t n) shows.val b2
    (fun e m k => by
      obtain ⟨e', m', -, ee⟩ := b13 e m (by simp [k])
      obtain ⟨_, -, -, l⟩ := hsix h6 e' m'; rw [← ee]; exact l)
    (fun j hj => by rw [b1, h6]; exact six_kind _ (blocks_B ht ▸ hj))
  have hS : ShowsAre C.t (γ 3) n shows.val := ⟨b1, fun s m => ⟨b2 s m, fun k => by
      obtain ⟨a, m'⟩ := placed_of_mem (p := placesTo C.t n) m
      obtain ⟨e', m'', -, ee⟩ := b13 _ m' (by simp [k])
      exact (show e'.2.1 = s from ee) ▸ hmix e' m'' (ee ▸ k)⟩, fun e => by rw [b3, (hthree e).1, (hthree e).2], fun h6 => by
      refine List.ext_getElem? fun b => ?_
      by_cases hb : b < C.t.attempts / 4
      · obtain ⟨s, e, l⟩ := six h6 b hb
        have := congrArg (Option.map (·.2)) e
        rw [← List.getElem?_map, placed_snd] at this
        simp [hb, this, l]
      · simp [hb]⟩
  have hB : AfterBoard C.t (γ 3) n c c₁ shows.val := ⟨b1, b2, ⟨b6, b7, b8, b9, b10⟩, b11, fun h6 b hb => by
    obtain ⟨s, e, -⟩ := six h6 b hb; exact ⟨s, h6 ▸ e⟩⟩
  simp only [Std.uncurry]
  refine meets_pre (Q := fun _ => True) ?_ fun _ _ => ?_
  · split
    · exact (spec_ok _).2 trivial
    next h =>
    obtain rfl : n = 11 := by simpa using h
    refine spec_bind (counts_at hC.wide ht h3 h11 _ (by rw [Audit.deref_val]; exact b1) _ hk) ?_
    rintro ⟨sides, _⟩ ⟨s0, s1, -⟩
    rw [gives_high le_rfl] at s0 s1
    simp only [Std.uncurry]
    step as ⟨i0, e0⟩
    have : i0 = 0#usize := UScalar.eq_of_val_eq (by rw [e0]; simpa using s0)
    step
    step as ⟨i1, e1⟩
    have : i1 = 0#usize := UScalar.eq_of_val_eq (by rw [e1]; simpa using s1)
    step
  refine meets_pre (Usize.add_spec (by scalar_tac)) fun _ _ => meets_pre (Usize.add_spec (by scalar_tac)) fun _ _ => ?_
  refine meets_pre (lead_spec hC hx hc hseven b6 _ _) ?_
  rintro ⟨fs, ds⟩ ⟨f1, f2, f3⟩
  dsimp only at f1 f2 f3
  have lf : fs.val.length = giveAt n ∧ ds.val.length = giveAt n := by
    have l1 := f1.length_eq; have l2 := congrArg List.length f3
    unfold giveAt; unfold owned at l2; split <;> simp_all
  have g1 : giveAt n ≤ 1 := by unfold giveAt; split <;> omega
  refine meets_pre (give_field_spec hC.wide ht h3 h11 hg.shape _ (by rw [Audit.deref_val]; exact b1) _ hk _ (decide (n = 3)))
    fun f ⟨g0, g2, g3, g4, g5, g6⟩ => ?_
  refine meets_pre (alloc.vec.Vec.push_spec _ _ (by omega)) fun fs1 e1 => ?_
  obtain ⟨o, eo, hm, -⟩ := hC.laws.linked x s (.inl ⟨n, hx⟩)
  have rest (e : alloc.vec.Vec U8) (he : bytes e.val = entryAt C.party C.t C.i C.A C.R s
      ((sentAt C.t γ C.i n).body (C.p.own s)) (.packed n)) := @carried X G Self S C hC n h3 h11 x s γ c c₁ mw ms g shows hx hr hc hb hA hB hS hg hsix hreads hroom hwait
    (fun h => ⟨(hseven h).2.1, (hseven h).2.2.1⟩) fs.len (by simpa using lf.1) fs1 more ds data e
    (by rw [e1, List.length_append]; simp; omega) (by omega) lm
    ⟨by rw [fields_at ht.packed h3 h11, e1, List.append_assoc]; exact List.rel_append f1 (.cons g0 hmore),
      fun y m => by
        rw [e1] at m
        rcases List.mem_append.1 m with m | m
        · rcases List.mem_append.1 m with m | m
          · exact f2 y m
          · rw [List.mem_singleton.1 m, Thin, g2, g3, g0.2.2.2.2.1]; simp
        · exact hthin y m,
      ⟨f, by rw [e1, List.append_assoc, List.getElem?_append_right lf.1.le, lf.1]; simp, by rw [g4, Audit.deref_val], g5, g6⟩⟩
    (by rw [fields_at ht.packed h3 h11, List.map_append, List.map_cons, ← f3, ← hdata, ← he]; simp [owned])
  have loops : exchange_packed_loop1 = exchange_packed_loop0 := rfl
  simp only [landing, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref] at rest
  simp only [show C.run.link x = ok o from eo, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, loops]
  split
  · next h =>
    have hm : C.party = true := hm ▸ h
    rw [hm, if_pos rfl] at b4
    refine meets_pre (write_p hC.wide _ (n := openedIn C.t n) (by omega) (tab_words.2 ⟨by rw [Audit.deref_val]; exact b4,
      by rw [Audit.deref_val]; exact b5⟩)) fun e he => rest e ?_ entry
    rw [he, entryAt, if_pos hm, if_pos (show C.i ∈ (Field.packed n : MoulinMajority.Field G).senders C.t from (Finset.mem_sort _).2 hC.party)]
    rw [shown_eq h3 h11 (shows_len ht.facts coins_prof _ (Finset.mem_Icc.2 ⟨h3, h11⟩)), Setting.V, valsOf, if_pos hm]
  · next h =>
    have hm : C.party = false := by rw [← hm]; simpa using h
    rw [vec_clone _ (fun _ => rfl), bind_tc_ok]
    exact rest g.own (by rw [(hg.coord hm).1, entryAt, if_neg (by simp [hm])]) entry
end Refine.MoulinMajorityFull.PackedRun
