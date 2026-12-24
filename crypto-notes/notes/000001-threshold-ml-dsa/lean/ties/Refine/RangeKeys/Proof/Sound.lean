import Refine.RangeKeys.Proof.SoundCheck
/-! # The rounds after Check, and the whole run -/
noncomputable section
namespace Refine.RangeKeys.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first)
variable {grp : shape.Group} {s : State trio} {l : Fin 4} {r : ℕ → Bytes} {me : ℕ}

theorem Fine.on {x : Session} (h : Fine me x) : x.on g0 = .ok () := if_pos h.1
theorem Fine.hold {x : Session} (h : Fine me x) (hm : me = 1 ∨ me = 2 ∨ me = 3) (d sid : Bytes) :
    x.links.hold (Q sid) g0 d (zeros 128) = .ok () := by
  rw [Links.hold, if_neg (fun c => c (zeros_len _)), if_pos]
  have := Finset.card_le_card (s := (Finset.range 3).erase (me - 1))
    (t := (Finset.range g0.n).filter (x.links.Counts (Q sid) d (zeros 128))) fun j hj => by
      obtain ⟨a, b⟩ := Finset.mem_erase.1 hj
      have b := Finset.mem_range.1 b
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by rw [n0]; omega), by rw [h.2.2.2.1]; omega, h.2.2.2.2.2 j b (by omega),
        (cut_zeros (by omega)).trans (short_Q ..).symm⟩
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at this
  exact le_trans (show g0.quorum ≤ 1 + (3 - 1) from by decide) (Nat.add_le_add_left this 1)
theorem rising0 : g0.Rising [1, 2] := ⟨by decide, by decide⟩
theorem honest {j : Fin 4} (h : j ∉ trio.C) : j ≠ 3 := fun e => h (Finset.mem_singleton.2 e)
theorem small (hw : Wide) (x : Bytes) (h : x.length ≤ 10000) : ∃ z : Slice U8, bytes z.val = x := slice_of hw x (by omega)

def Echoed (me : ℕ) (y : DealEchoed) : Prop := Fine me y.session ∧ Kept y.held ∧ y.counted = [1, 2] ∧ y.deal = d0
theorem echoes (hw : Wide) (hg : GroupIs grp g0) (hl : l ≠ 3) (b : Base (strings r) s) {x} (hx : X s l = .checked x)
    (f : Fine (l.val + 1) x.session) (k : Kept x.held) : ∃ s', Leads grp s s' ∧ Base (strings r) s' ∧
      ((∃ y, X s' l = .echoed y ∧ Echoed (l.val + 1) y) ∧ d0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv⟩ := small hw (zeros 32 ++ [1, 2]) (by simp)
  have S : numbers ((zeros 32 ++ [1, 2]).drop 32) = [1, 2] := by rw [List.drop_left' (zeros_len _)]; rfl
  have e : ∀ O, O = Q (Local.checked x).sid → ∃ u, x.echo O g0 (zeros 32 ++ [1, 2]) = .ok (⟨x.session, x.held, [1, 2], d0⟩, u) := by
    rintro _ rfl
    simp only [Checked.echo, f.on, S, Bind.bind, Except.bind, dig_Q "range-keys/deal"]
    rw [if_neg (by simp), if_neg (not_or.2 ⟨by decide, not_or.2 ⟨not_not.2 rising0, ?_⟩⟩)]
    · exact ⟨_, rfl⟩
    · rintro ⟨i, hi, e⟩
      rcases List.mem_pair.1 hi with rfl | rfl
      exacts [(k 0 (by omega)).1 e, (k 1 (by omega)).1 e]
  obtain ⟨u, e⟩ := e _ rfl
  obtain ⟨r', s', a1, a2, a3, a4, a5, -⟩ := advance hw hg (spread r) b hl (c := .echoDeal req) trivial nofun nofun hx
    (y := .echoed ⟨x.session, x.held, [1, 2], d0⟩) (r := some (.ok u)) (by simp only [Ask.call, step, hv, e, next]) trivial
    (by
      simp only [noteAfter, Notes.after, Notes.add, List.cons_append, List.nil_append, List.cons_subset, hv, f.2.2.1, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Nat.add_one_sub_one, (k 0 (by omega)).2.2, (k 1 (by omega)).2.2]
      exact ⟨by simp [strings], b.fine l⟩) (b.calm l)
  exact ⟨s', .one a1, a2, ⟨⟨_, a3, f, k, rfl, rfl⟩, a4 ▸ List.mem_cons_self ..⟩, a5⟩
theorem spares (hw : Wide) (hg : GroupIs grp g0) (hl : l ≠ 3) (b : Base (strings r) s) (G : ∀ j ≠ 3, d0 ∈ (s.notes κ0 j).echoed)
    {x} (hx : X s l = .echoed x) (f : Echoed (l.val + 1) x) : ∃ s', Leads grp s s' ∧ Base (strings r) s' ∧
      ((∃ y, X s' l = .spared y ∧ Echoed (l.val + 1) y) ∧ d0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv⟩ := small hw (zeros 128) (by simp)
  obtain ⟨u, e⟩ : ∃ u, x.spares (Q (Local.echoed x).sid) g0 (zeros 128) = .ok (x, u) :=
    ⟨_, by rw [DealEchoed.spares, f.1.on, f.1.hold (among hl)]; rfl⟩
  obtain ⟨r', s', a1, a2, a3, a4, a5, -⟩ := advance hw hg (spread r) b hl (c := .spares req) trivial nofun nofun hx
    (y := .spared x) (r := some (.ok u)) (by simp only [Ask.call, step, hv, e, next])
    (fun j hj _ => f.2.2.2 ▸ G j (honest hj)) (b.fine l) (b.calm l)
  exact ⟨s', .one a1, a2, ⟨⟨_, a3, f⟩, a4 ▸ G l hl⟩, a5⟩

def π0 : Plan := ⟨[1, 2], [1, 2], bodyOf plan0, zeros 32⟩
theorem plan0_ok : readPlan g0 one [1, 2] plan0 = .ok π0 := by
  have p : plan0[4416 + (g0.f + 1)]!.val = 2 := by
    rw [plan0, append_get!, zeros_len, if_neg (by omega), Nat.add_sub_cancel_left]; rfl
  have K : numbers (cut plan0 4416 (g0.f + 1)) = [1, 2] := by
    rw [plan0, ← Nat.add_zero 4416, cut_past (zeros_len _)]; rfl
  have P : numbers (cut plan0 (4416 + (g0.f + 1) + 1) 2) = [1, 2] := by
    rw [plan0, Nat.add_assoc, cut_past (zeros_len _)]; rfl
  have D : plan0.drop (4416 + (g0.f + 1) + 1 + 2) = zeros 32 := by
    rw [plan0, Nat.add_assoc, Nat.add_assoc, ← List.drop_drop, List.drop_left' (zeros_len _)]; rfl
  have len : plan0.length = 4416 + (g0.f + 1) + 1 + 2 + 32 * one.usable g0 2 := by
    rw [plan0, List.length_append, List.length_append, zeros_len, zeros_len]; rfl
  have fld : ∀ i < 1536, Refine.Nilas.field 23 plan0 i < q := fun i hi => by
    have e : ∀ m k N : ℕ, 8 * m = 23 * (k + 1) + 23 * i → 256 ^ m * N / 2 ^ (23 * i) % 2 ^ 23 = 0 := fun m k N e => by
      rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, e, pow_add, mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mul_succ,
        pow_add, mul_right_comm, Nat.mul_mod_left]
    rw [Refine.Nilas.field, plan0, number_past, e 4416 (1535 - i) _ (by omega)]; decide
  simp only [readPlan, p, K, P, D]
  rw [if_neg (not_or.2 ⟨not_not.2 len, not_not.2 fld⟩), if_pos ⟨rising0, by decide, fun _ h => h, fun _ h => h⟩]; rfl
theorem plans (hw : Wide) (hg : GroupIs grp g0) (hl : l ≠ 3) (b : Base (strings r) s) {x} (hx : X s l = .spared x)
    (f : Echoed (l.val + 1) x) : ∃ s', Leads grp s s' ∧ Base (strings r) s' ∧
      ((∃ y, X s' l = .planned ⟨y, π0, p0⟩ ∧ Echoed (l.val + 1) y) ∧ p0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv⟩ := small hw plan0 (by simp [plan0])
  obtain ⟨u, e⟩ : ∃ u, x.echo (Q (Local.spared x).sid) g0 plan0 = .ok (⟨x, π0, p0⟩, u) :=
    ⟨_, by rw [DealEchoed.echo, f.1.on, f.1.2.1, f.2.2.1, plan0_ok, dig_Q "range-keys/plan"]; rfl⟩
  obtain ⟨r', s', a1, a2, a3, a4, a5, -⟩ := advance hw hg (spread r) b hl (c := .echoPlan req) trivial nofun nofun hx
    (y := .planned ⟨x, π0, p0⟩) (r := some (.ok u)) (by simp only [Ask.call, step, hv, e, next]) trivial
    (by
      simp only [noteAfter, Notes.after, Notes.add, List.cons_append, List.nil_append, List.cons_subset, hv, f.2.2.2]
      exact ⟨by simp [strings], b.fine l⟩) (b.calm l)
  exact ⟨s', .one a1, a2, ⟨⟨_, a3, f⟩, a4 ▸ List.mem_cons_self ..⟩, a5⟩

def y0 : Layout := ⟨[1, 2], [[1], [1]], 1, 2⟩
def n0' : Bytes := 5 :: 0 :: zeros 62
/-- The one nonce, at a stage. -/
def One (ns : List Nonce) (st : signer.Stage) : Prop :=
  ∃ e, ns = [e] ∧ e.stage = st ∧ e.digests = n0' ∧ e.mark = zeros 32 ∧ (st = .Echoed → e.request = r0)
def Keyed' (me : ℕ) (y : KeyOpened) : Prop := Fine me y.session ∧ y.plan.makers = [1, 2] ∧ y.digests = zeros 128 ∧ y.digest = p0 ∧
  y.layout = y0 ∧ One y.nonces .Fresh
theorem opens (hw : Wide) (hg : GroupIs grp g0) (hl : l ≠ 3) (b : Base (strings r) s) (G : ∀ j ≠ 3, p0 ∈ (s.notes κ0 j).echoed)
    {x} (hx : X s l = .planned ⟨x, π0, p0⟩) (f : Echoed (l.val + 1) x) : ∃ s', Leads grp s s' ∧ Base (strings r) s' ∧
      ((∃ y, X s' l = .opened y ∧ Keyed' (l.val + 1) y) ∧ p0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv⟩ := small hw (zeros 128) (by simp)
  have ga : ∀ a ≤ 1, (x.held.gather [(1, a), (2, a)]).2.2 = zeros 128 := fun a ha => by
    simp only [Holdings.gather, List.flatMap_cons, List.flatMap_nil, Nat.add_one_sub_one, (f.2.1 0 (by omega)).2.1,
      (f.2.1 1 (by omega)).2.1, List.append_nil]
    rw [cut_zeros (by omega), zeros_add]
  obtain ⟨y, u, e, k⟩ : ∃ y u, PlanEchoed.open (Q (Local.planned ⟨x, π0, p0⟩).sid) g0 ⟨x, π0, p0⟩ (zeros 128) = .ok (y, u) ∧
      Keyed' (l.val + 1) y := by
    generalize Local.sid _ = sid
    have lay : layout (Q sid) g0 one x.deal [1, 2] = y0 := by
      have : ∀ i, (sort (Q sid) g0 one x.deal i).kept = [1] := fun i => by
        simp [sort, one, show Shape.kept ⟨1, 0, 0⟩ g0 = 1 from rfl, shuffled, Shape.keyLots, Nat.mod_one]
      simp only [layout, List.map_cons, List.map_nil, this]; rfl
    have key : ∀ i, (sort (Q sid) g0 one x.deal i).key = 0 := fun i => Nat.mod_one _
    refine ⟨_, _, by rw [PlanEchoed.open]; dsimp only; rw [f.1.on, f.1.hold (among hl)]; rfl, f.1, rfl, ?_, rfl, ?_, ?_⟩
    · simp only [π0, f.1.2.1, List.map_cons, List.map_nil, key]; exact ga 0 (by omega)
    · simp only [π0, f.1.2.1, lay]
    · simp only [π0, f.1.2.1, lay]
      exact ⟨_, rfl, rfl, dig_Q .., cut_zeros le_rfl, nofun⟩
  obtain ⟨r', s', a1, a2, a3, a4, a5, -⟩ := advance hw hg (spread r) b hl (c := .openKey req) trivial nofun nofun hx
    (y := .opened y) (r := some (.ok u)) (by simp only [Ask.call, step, hv, e, next]) (fun j hj _ => G j (honest hj))
    (by
      simp only [noteAfter, Notes.after, Notes.add, k.2.2.2.2.1, List.append_subset]
      refine ⟨fun e he => ?_, b.fine l⟩
      rw [List.mem_singleton.1 he]
      show (_, (x.held.gather [(1, 1), (2, 1)]).2.2) ∈ _
      rw [ga 1 le_rfl]; simp [strings]) (b.calm l)
  exact ⟨s', .one a1, a2, ⟨⟨_, a3, k⟩, a4 ▸ G l hl⟩, a5⟩

def Signs' (me : ℕ) (y : Signer) (st : signer.Stage) : Prop :=
  Fine me y.session ∧ y.plan = p0 ∧ y.layout = y0 ∧ y.ledger = 0 ∧ One y.nonces st
theorem vouches (hw : Wide) (hg : GroupIs grp g0) (hl : l ≠ 3) (b : Base (strings r) s) {x} (hx : X s l = .opened x)
    (f : Keyed' (l.val + 1) x) : ∃ s', Leads grp s s' ∧ Base (strings r) s' ∧
      (∃ y, X s' l = .signer y ∧ Signs' (l.val + 1) y .Fresh) ∧ Aside l s s' := by
  obtain ⟨req, hv⟩ := small hw (zeros 102) (by simp)
  obtain ⟨y, u, e, k⟩ : ∃ y u, x.vouch (Q (Local.opened x).sid) g0 ⟨trio.no, (k0 l).1, zeros 64⟩ (zeros 102) (zeros 32) = .ok (y, u) ∧
      Signs' (l.val + 1) y .Fresh := by
    generalize Local.sid _ = sid
    obtain ⟨t, ht⟩ : ∃ t, openKey (Q sid) x.session.sid x.plan.makers x.lots x.digests (zeros 102) x.plan.sum = .ok t := by
      rw [openKey, f.2.1, f.2.2.1]
      refine ⟨_, (if_neg fun c => c (zeros_len _)).trans (if_pos ⟨fit_zeros _, fun j hj => ?_⟩)⟩
      have hj : j < 2 := hj
      rw [cut_zeros (by omega)]; simp only [commitKey, Q_gq]; exact (List.ofFn_const 64 0).symm
    have key : ¬ g0.key x.session.links.me ≠ (k0 l).1 := by rw [f.1.2.2.2.1]; exact fun c => c (key0 l)
    have sg := sign_Q (sid := sid) trio.no (k0 l).1 "range-keys/vouch" (statement g0 (PK.of g0.a t).encode x.session.terms) (zeros 32) (by
      have : (label "range-keys/vouch").length = 16 := by decide
      simp only [Nilas.formatted, statement, h0, f.1.2.2.2.2.1, Nilas.Terms.bytes, nilas_le, List.length_append, List.length_cons,
        le_length, zeros_len, encode_length, this, List.length_nil]; omega)
    exact ⟨_, _, by simp only [KeyOpened.vouch, f.1.on, if_neg key, ht, sg, Bind.bind, Except.bind]; rfl,
      f.1, f.2.2.2.1, f.2.2.2.2.1, rfl, f.2.2.2.2.2⟩
  obtain ⟨r', s', a1, a2, a3, a4, a5, -⟩ := advance hw hg (spread r) b hl (c := .vouch req) trivial nofun nofun hx
    (y := .signer y) (r := some (.ok u)) (by simp only [Ask.call, step, hv, seed0, rnd0, e, next]) trivial (b.fine l) (b.calm l)
  exact ⟨s', .one a1, a2, ⟨_, a3, k⟩, a5⟩
theorem b0 : g0.b = 9 := grp_b
theorem requests (hw : Wide) (hg : GroupIs grp g0) (hl : l ≠ 3) (b : Base (strings r) s) {x} (hx : X s l = .signer x)
    (f : Signs' (l.val + 1) x .Fresh) : ∃ s', Leads grp s s' ∧ Base (strings r) s' ∧
      ((∃ y, X s' l = .signer y ∧ Signs' (l.val + 1) y .Echoed) ∧ r0 ∈ (s'.notes κ0 l).echoed) ∧ Aside l s s' := by
  obtain ⟨req, hv⟩ := small hw (zeros 1732) (by simp)
  obtain ⟨nil, hn⟩ := small hw [] (by simp)
  obtain ⟨f1, f2, f3, f4, e, e1, e2, e3, e4, -⟩ := f
  have ix : index (zeros 1732) = .ok 0 := by simpa using index_zeros (n := 1732) (by norm_num) []
  have v0 : number ((zeros 1732).take 4) = 0 := by rw [take_zeros (by norm_num), number_zero]
  let y := x.put 0 { e with stage := .Echoed, request := r0, mu := mu0, sum := (zeros 1732).drop 4 }
  have yn : y.nonces = [{ e with stage := .Echoed, request := r0, mu := mu0, sum := (zeros 1732).drop 4 }] := by
    simp only [y, Signer.put, e1]; rfl
  obtain ⟨u, ec⟩ : ∃ u, echo (Q (Local.signer x).sid) g0 (zeros 1732) 0 [] [] x = (.ok u, y) := by
    simp only [echo, f1.on, ix, Bind.bind, Except.bind, zeros_len, b0, e1, short_Q "range-keys/mark", dig_Q "range-keys/request",
      List.getElem!_cons_zero, e4, e2, ne_eq, not_true_eq_false, List.length_cons, List.length_nil, false_or, if_false, if_true, pure,
      Except.pure, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add, Nat.not_lt_zero, nonpos_iff_eq_zero, one_ne_zero]
    exact ⟨_, by simp only [y, e4]; rfl⟩
  have na : noteAfter s l (.signer x) (.request req 0#usize nil nil) (.signer y) (some (.ok u)) = { s.notes κ0 l with
      asked := update (s.notes κ0 l).asked 0 (some (Nilas.formatted [] [], mu0)) }.add [r0]
        [("range-keys/request", p0 ++ mu0 ++ zeros 1732)] := by
    simp only [noteAfter, Notes.after, hv, hn, v0, e1, yn, List.getElem!_cons_zero, e2, if_true, f2]; rfl
  obtain ⟨r', s', a1, a2, a3, a4, a5, -⟩ := advance hw hg (spread r) b hl (c := .request req 0#usize nil nil)
    (by have := congrArg List.length hn; rw [bytes_length] at this; show _ < _; rw [this]; decide) nofun nofun hx
    (y := .signer y) (r := some (.ok u)) (by simp only [Ask.call, step, hv, hn, stays, show (0#usize).val = 0 from rfl, ec]) trivial
    (by rw [na]; exact List.cons_subset.2 ⟨by simp [strings], b.fine l⟩) (by rw [na]; exact b.calm l)
  exact ⟨s', .one a1, a2, ⟨⟨_, a3, f1, f2, f3, f4, _, yn, rfl, e3, e4, fun _ => rfl⟩, by rw [a4, na]; exact List.mem_cons_self ..⟩, a5⟩
theorem answers (hw : Wide) (hg : GroupIs grp g0) (hl : l ≠ 3) (b : Base (strings r) s) (G : ∀ j ≠ 3, r0 ∈ (s.notes κ0 j).echoed)
    {x} (hx : X s l = .signer x) (f : Signs' (l.val + 1) x .Echoed) : ∃ req r' s', Reach (host T0 a0 k0 grp (.ask κ0 l (.answer req)) s)
      (r', s') ∧ Base (strings r) s' ∧ ∃ u, r'.1 = some (.ok u) ∧ u ≠ [] := by
  let w : Bytes := zeros 4 ++ (1 :: (zeros 102 ++ zeros 128))
  obtain ⟨req, hv⟩ := small hw w (by simp [w])
  obtain ⟨f1, f2, f3, f4, e, e1, e2, e3, e4, e5⟩ := f
  have v0 : number (w.take 4) = 0 := by rw [List.take_left' (zeros_len 4), number_zero]
  have ops : cut w 5 102 = zeros 102 := cut_append (zeros 4 ++ [1]) (zeros 102) (zeros 128) rfl (zeros_len _)
  have tags : w.drop (5 + 51 * (g0.f + 1)) = zeros 128 :=
    List.drop_left' (l₁ := zeros 4 ++ [1] ++ zeros 102) (by simp only [List.length_append, zeros_len]; rfl)
  have op : ∀ sid sid' n (z : Pad n), (y0.opened (Q sid) sid' 0 (zeros 102) z).1 = zeros 128 := fun sid sid' n z => by
    simp only [Layout.opened, commitNonce, Q_commit, y0, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, zeros_add]
  obtain ⟨y, u, ea, ne⟩ : ∃ y u, answer (Q (Local.signer x).sid) g0 w x = (.ok u, y) ∧ u ≠ [] := by
    generalize Local.sid _ = sid
    let x' := x.put 0 { e with stage := .Held }
    have xn : x'.nonces = [{ e with stage := .Held }] := by simp only [x', Signer.put, e1]; rfl
    have hd : hold (Q sid) g0 0 (zeros 128) x = (.ok (), x') := by
      simp only [hold, Signer.stage, e1, List.length_cons, List.getElem!_cons_zero, e2, Nat.zero_lt_succ, if_true, f1.hold (among hl), x']
    have len : w.length = 5 + 51 * (g0.f + 1) + 32 * g0.n := by simp only [w, List.length_append, List.length_cons, zeros_len]; rfl
    obtain ⟨z, c1, c2⟩ : ∃ z, charge (Q sid) g0 0 (zeros 102) x' = (.ok (), z) ∧ z.nonces[0]!.share.length = 5 * 256 := by
      unfold charge
      dsimp only
      rw [if_neg (not_not.2 ⟨fit_zeros _, by rw [dig_Q "range-keys/group", xn]; exact e3.symm⟩), if_neg (not_not.2 fun j => ?_)]
      · refine ⟨_, rfl, ?_⟩
        simp only [put_get x' (show 0 < x'.nonces.length by rw [xn]; exact Nat.zero_lt_one), if_true, List.length_ofFn]
      · rw [show x'.ledger = 0 from f4, show g0.row.budget.val = 227400 from grp_budget, Pi.zero_apply, Nat.zero_add]
        have : ∀ o, ShortLived.charge (sampleInBall o) j ≤ 227400 * 2 ^ 32 := fun o =>
          (ShortLived.charge_le (ShortLived.light_ball o) j).trans (Nat.mul_le_mul_right _ (by norm_num : 2402 ≤ 227400))
        simp only [challenge]
        generalize (Q sid).h _ = o
        exact this o
    rw [answer_eq, f1.on, show index w = .ok 0 from index_zeros le_rfl _]
    simp only [show w[4]! = 1 from rfl, tags, hd, show cut w 5 (5 + 51 * (g0.f + 1) - 5) = zeros 102 from ops]
    rw [if_neg (not_or.2 ⟨fun c => c.2 len, by decide⟩), if_pos (by rw [xn]; rfl), c1]
    refine ⟨z, _, by dsimp only; rw [if_neg same, if_neg (by simp [Signer.unknown])], fun c => ?_⟩
    have := congrArg List.length c
    rw [pack_length, c2] at this
    exact absurd this (by decide)
  obtain ⟨r', s', a1, a2, -, -, -, a6⟩ := advance hw hg (spread r) b hl (c := .answer req) trivial nofun nofun hx
    (y := .signer y) (r := some (.ok u)) (by simp only [Ask.call, step, hv, stays, ea])
    (fun j hj _ => by simp only [hv, v0, e1, List.getElem!_cons_zero, e5 rfl]; exact G j (honest hj))
    (by
      simp only [noteAfter, Notes.after, Notes.add, hv, v0, f3, show cut w 5 (51 * (g0.f + 1)) = zeros 102 from ops, op,
        List.cons_append, List.nil_append, List.cons_subset]
      exact ⟨by simp [strings], b.fine l⟩) (b.calm l)
  exact ⟨req, r', s', a1, a2, u, a6 rfl, ne⟩

theorem soundRun : SoundRun := fun hw => by
  obtain ⟨grp, hg⟩ := group0 hw
  obtain ⟨d, z, r, A⟩ : ∃ d z r, All d z r := by
    have : ∀ i : ℕ, ∃ w : Dealing × Dealt × Bytes, i = 1 ∨ i = 2 ∨ i = 3 → Made i w.1 w.2.1 w.2.2 := fun i => by
      obtain ⟨d, z, r, m⟩ := deals0 (l := 0) hg.ok (by decide)
      by_cases c : i = 1 ∨ i = 2 ∨ i = 3
      · obtain ⟨d, z, r, m⟩ := deals0 (l := ⟨i - 1, by omega⟩) hg.ok fun e => by have := congrArg Fin.val e; simp at this; omega
        exact ⟨(d, z, r), fun _ => by rwa [Nat.sub_add_cancel (by omega)] at m⟩
      · exact ⟨(d, z, r), fun h => absurd h c⟩
    choose w hw using this
    exact ⟨_, _, _, hw⟩
  let B1 : Fin 4 → Local → Notes → Prop := fun l x t => x = .joined (joined0 (l.val + 1)) ∧ Keyed t
  let B2 : Fin 4 → Local → Notes → Prop := fun l x t => x = .dealt (z (l.val + 1)) ∧ Keyed t ∧ Sent' d r (l.val + 1) t
  let B3 : Fin 4 → Local → Notes → Prop := fun l x t => (∃ y, x = .checked y ∧ Fine (l.val + 1) y.session ∧ Kept y.held) ∧ Sent' d r (l.val + 1) t
  let B4 : Fin 4 → Local → Notes → Prop := fun l x t => (∃ y, x = .echoed y ∧ Echoed (l.val + 1) y) ∧ d0 ∈ t.echoed
  let B5 : Fin 4 → Local → Notes → Prop := fun l x t => (∃ y, x = .spared y ∧ Echoed (l.val + 1) y) ∧ d0 ∈ t.echoed
  let B6 : Fin 4 → Local → Notes → Prop := fun l x t => (∃ y, x = .planned ⟨y, π0, p0⟩ ∧ Echoed (l.val + 1) y) ∧ p0 ∈ t.echoed
  let B7 : Fin 4 → Local → Notes → Prop := fun l x t => (∃ y, x = .opened y ∧ Keyed' (l.val + 1) y) ∧ p0 ∈ t.echoed
  let B8 : Fin 4 → Local → Notes → Prop := fun l x _ => ∃ y, x = .signer y ∧ Signs' (l.val + 1) y .Fresh
  let B9 : Fin 4 → Local → Notes → Prop := fun l x t => (∃ y, x = .signer y ∧ Signs' (l.val + 1) y .Echoed) ∧ r0 ∈ t.echoed
  have h : Base (strings r) (start trio) ∧ ∀ l ≠ 3, X (start trio) l = .idle :=
    ⟨⟨trivial, id, fun _ => trivial, fun _ => List.nil_subset _, fun _ _ => nofun, nofun, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨_, l1, h⟩ := round (grp := grp) (A := fun _ x _ => x = .idle) (B := B1) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ hx => joins hw hg (spread r) hl b hx) h
  obtain ⟨_, l2, h⟩ := round (grp := grp) (A := B1) (B := B2) (G := fun _ t => Keyed t) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2.1) (fun s l hl b G hx => deals hw hg A hl b G hx.1) h
  obtain ⟨_, l3, h⟩ := round (grp := grp) (A := B2) (B := B3) (G := fun l t => Sent' d r (l.val + 1) t) (fun _ _ _ h => h.2.2)
    (fun _ _ _ h => h.2) (fun s l hl b G hx => checks hw hg A hl b G hx.1) h
  obtain ⟨_, l4, h⟩ := round (grp := grp) (A := B3) (B := B4) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ ⟨⟨_, hx, f, k⟩, _⟩ => echoes hw hg hl b hx f k) h
  obtain ⟨_, l5, h⟩ := round (grp := grp) (A := B4) (B := B5) (G := fun _ t => d0 ∈ t.echoed) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2) (fun s l hl b G ⟨⟨_, hx, f⟩, _⟩ => spares hw hg hl b G hx f) h
  obtain ⟨_, l6, h⟩ := round (grp := grp) (A := B5) (B := B6) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ ⟨⟨_, hx, f⟩, _⟩ => plans hw hg hl b hx f) h
  obtain ⟨_, l7, h⟩ := round (grp := grp) (A := B6) (B := B7) (G := fun _ t => p0 ∈ t.echoed) (fun _ _ _ h => h.2)
    (fun _ _ _ h => h.2) (fun s l hl b G ⟨⟨_, hx, f⟩, _⟩ => opens hw hg hl b G hx f) h
  obtain ⟨_, l8, h⟩ := round (grp := grp) (A := B7) (B := B8) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ ⟨⟨_, hx, f⟩, _⟩ => vouches hw hg hl b hx f) h
  obtain ⟨_, l9, h⟩ := round (grp := grp) (A := B8) (B := B9) (G := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun s l hl b _ ⟨_, hx, f⟩ => requests hw hg hl b hx f) h
  obtain ⟨⟨_, hx, f⟩, -⟩ := h.2 0 (by decide)
  obtain ⟨req, r', s', a1, a2, u, a3, ne⟩ := answers hw hg (by decide) h.1 (fun j hj => (h.2 j hj).2) hx f
  obtain ⟨xs, go⟩ := l1.trans (l2.trans (l3.trans (l4.trans (l5.trans (l6.trans (l7.trans (l8.trans l9)))))))
  exact ⟨trio, T0, a0, k0, grp, xs ++ [], κ0, 0, req, trio_ok hw, hg, k0_drawn, (r'.1, s'),
    (go [] κ0 0 req _ (a1.bind (reach_pure _))).fixed, a2.sound, a2.whole, u, a3, ne⟩

end Refine.RangeKeys.Witness
