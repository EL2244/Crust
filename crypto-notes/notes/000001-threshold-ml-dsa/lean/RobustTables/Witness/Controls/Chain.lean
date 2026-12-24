import RobustTables.Witness.Controls.Serve
import RobustTables.Witness.Controls.Stock

/-! # Control: a dispute with no showing of the chain -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady few top_passes)
open MoulinTables.Wire.Witness.Controls (release named drawn chain_eq values_same firstList secondList Pass rare)

section General
variable {p : Profile} {X : Firm p} {G : Fix X} {key : Key} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party} {l : Listing p} {c : Chal} {n : ℕ} {ε : ℝ}
theorem bodyView_release (t : Toss) (D : List Fp) (i : ℕ) : bodyView (release l t n D 0) i = release l t n D 0 := by
  have no : ¬ Released (upTo (release l t n D 0) 1) i := by simp [Wire.Released, upTo, release, done]
  have two : upTo (release l t n D 0) 2 = release l t n D 0 := rfl
  have e : (List.range' 1 (release l t n D 0).steps.length).map (upTo (release l t n D 0)) = [upTo (release l t n D 0) 1, release l t n D 0] := rfl
  rw [bodyView, e, List.find?_cons_of_neg (by simpa using no), List.find?_cons]
  split <;> rfl
/-- The open elements of a signer that signs alone hold the accept seed of each position below the height whose test passes. -/
theorem Served.opens {y s} (h : Served G key j l n c F W V y s) (hS : l.signers = {j}) {D : Desk X.R} (hD : D.named = W.desk.named) {V' : Vault p}
    (same : Same V V') {i : Fin 16} {k : ℕ} (hi : i.val < n) (hk : i.val < k) (dl) (pass : V.Passes key (position y.1 i) c) :
    (opensOf G ∅ ∅ key D V' ⟨y.1, List.replicate n c, k, dl⟩ j).2.2.2.2 i j = acceptOf G ∅ W.desk (position y.1 i).kit j := by
  have b : (values key V).bit (position y.1 i).kit (cellOf p (reported y.1 i)) = (1 : X.R.K) := (passes_iff hi (h.true i hi)).2 pass
  obtain ⟨E, e⟩ := h.view
  rw [e] at b ⊢
  generalize V.coins l.coin = t at b ⊢
  have tr : trail (release l t n E 0) = [.list l, .step (upTo (release l t n E 0) 1), .step (release l t n E 0)] := rfl
  have no : ¬ Released (upTo (release l t n E 0) 1) i := by simp [Wire.Released, upTo, release, done]
  have yes : Released (release l t n E 0) i := by simp [Wire.Released, release, done, sent, hi]
  have hS' : (release l t n E 0).list.signers = {j} := hS
  simp only [opensOf, Firm.below, if_pos hk, hS', erase_singleton, sum_empty, add_zero, terms, gathered, tr, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, spread, Label.gather, Prod.snd_add, Pi.add_apply, no, yes, false_and, if_false, mem_singleton, and_self, if_true, Prod.snd_zero,
    Pi.zero_apply, zero_add, values_same same, term, b, Points.weight, Points.fill, Points.phi, prod_empty, sum_empty, mul_one, one_mul]
  simp only [acceptOf, Named.accept, Setting.kit, Desk.setting, Desk.at', hD, Wire.Witness.Controls.drawn]
theorem on_showing {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {β : Type} {P : β → X.State → Prop} {m : Name} {o : Open p} {i k} {f : Prop → X.Player β}
    (hk : W.desk.book.key = some key.pub) (ho : W.desk.book.lists j m = some o) (hi : i < o.sent) (e : k = acceptOf G C' W.desk (position o.view i).kit j)
    (nx : Ends r C C' Q G key P (f True) (F, { W with desk := { W.desk with book := reclaimed W.desk.book j m i o } }, V)) :
    Ends r C C' Q G key P (late (.show j m i k) >>= f) (F, W, V) := e ▸ on_show hk ho hi nx
theorem lists_allows (three : Threes X) (l : Listing p) : X.Allows (.list j l) := fun _ _ => by simp [makers, three.crew]

/-- **On values, for any profile: the open elements of all signers sum to a seed.** At the first Release of a list, for any reported coin and numbers, the
elements at a position below the height sum to the accept seed or the reject seed of their owner, by the verdict bit at the reported number. The chain
is what keeps them shut. -/
theorem opens_sum {C C' : Finset p.Party} (ok : X.Fine C C' ε) (hT : #l.signers = p.T) (nd : l.items.Nodup) {more h : ℕ} (hn : n + more ≤ l.positions.length)
    (t : Toss) (E : List Fp) (D : Desk X.R) (chals dl) {i : Fin 16} (hi : i.val < n ∧ i.val < h) (hj : j ∈ l.signers) :
    let v := release l t n E more; let κ := (position v i).kit; let s := (D.at' (some (.kit κ))).seeds C' (G.table (.kitKeys κ)) j
    ∑ a ∈ l.signers, (opensOf G C C' key D V ⟨v, chals, h, dl⟩ a).2.2.2.2 i j =
      if (V.kits κ).Passes .three (cellOf p (reported v i)).val then s.1 + s.2 else s.1 := by
  intro v κ s
  have tr : trail v = [.list l, .step (upTo v 1), .step v] := rfl
  have no : ¬ Released (upTo v 1) i := by simp [Wire.Released, upTo, v, release, done]
  have yes : Released v i := by simp [Wire.Released, v, release, done, sent, hi.1]
  have hS : v.list.signers = l.signers := rfl
  let J : Job X.R := ⟨D.setting chals, values key V, V.coins l.coin, 0⟩
  have sum := congrArg (fun m : Terms X.R => m.2.2.2 i j) (Sums.sum_step (C := C) J ok.ok.rings ok.card (drawn G.table v) v
    ⟨hT, ⟨rfl, fun _ _ => by simp only [J, values]; split_ifs <;> simp⟩, nd, by simpa [v, release] using hn⟩ fun _ => 0)
  have pads := SeedEngine.Proof.Pad.sum_signed l.signers fun e => (padsOf G C (.step v) e).2.2.2 i j
  have one (a b : p.Party) : (signed a b (pairOf G C a v b)).2.2.2.2 i j = signed a b ((padsOf G C (.step v) s(a, b)).2.2.2 i j) := by
    have : (pairOf G C a v b).2.2.2.2 i j = (padsOf G C (.step v) s(a, b)).2.2.2 i j := by
      simp [pairOf, tr, spread, Label.gather, no, yes, hS, hj]
    simp only [signed]; split_ifs <;> simp [this]
  simp only [Sums.keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, yes, hS, hj, and_self, if_true, Prod.snd_sum, Finset.sum_apply, Job.total] at sum
  simp only [opensOf, Firm.below, if_pos hi.2, hS, terms, gathered, tr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, spread, Label.gather,
    Prod.snd_add, Pi.add_apply, no, yes, hj, false_and, if_false, and_self, if_true, Prod.snd_zero, Pi.zero_apply, zero_add, add_zero, Prod.snd_sum,
    Finset.sum_apply, one, sum_add_distrib, pads]
  refine sum.trans (if_congr ?_ rfl rfl)
  simp only [Job.Passes, J, values, ite_eq_left_iff, zero_ne_one, imp_false, not_not]; rfl

/-- **The true rule, on one move from any state.** A dispute above the height 0 is refused, and changes nothing, unless the value is the chain of the party.
From position 1 on this chain holds the reject seed of position 0. Over uniform seeds, a value that is computed from the accept seed is the reject seed with a
chance of at most `ε`. -/
theorem chain_shut (hR : X.R.Ok ε) (C C' : Finset p.Party) (Q : ℕ) {m : Name} {o : Open p} (ho : W.seen j m = some o) {h : ℕ} (pos : h ≠ 0) (dl) :
    let v := bodyView o.view (h - 1); let σ := W.desk.setting o.chals; let s := drawn G.table o.view
    (∀ ch, ch ≠ σ.chain C' v s (.ofNat 16 (h - 1)) j → fixed G.rear (step C C' Q key (.dispute j m h dl ch) (W, V)) = .pure (none, W, V)) ∧
    (∀ i : Fin 16, i ≠ 0 → (σ.chain C' v s i j).2.2.head? = some ((σ.kit v 0).seeds C' (s.2 0) j).1) ∧
    ∀ f : X.R.K → X.R.K, mean (unif (X.R.K × X.R.K)) (fun z => ind (f (z.1 + z.2) = z.1)) ≤ .ofReal ε := by
  refine ⟨fun ch ne => stepBy_all (X := X) C C' Q key ▸ dispute_refused ho trivial pos ne, fun i hi => ?_, fun f => ?_⟩
  · obtain ⟨a, e⟩ := Nat.exists_eq_succ_of_ne_zero (show i.val ≠ 0 from fun z => hi (Fin.ext z))
    simp only [Setting.chain, e, List.range_succ_eq_map, List.map_cons, List.head?_cons]; rfl
  · have swap := mean_unif_equiv (⟨fun z => (z.2, z.1 - z.2), fun z => (z.1 + z.2, z.1), fun z => by simp, fun z => by simp⟩ : X.R.K × X.R.K ≃ X.R.K × X.R.K)
      fun z => ind (f (z.1 + z.2) = z.1)
    rw [← swap, mean_unif_prod]
    refine mean_le _ fun a _ => (mean_mono _ fun b _ => ind_mono fun z => ?_).trans (rare hR.large.1 one_ne_zero (f a))
    simpa [eq_comm] using z
end General

variable {X : Firm (few 0)} {G : Fix X} {key : Key} {F : X.Front} {W : X.Held} {V : Vault (few 0)} {c c' : Chal} {ε : ℝ} {msg msg' : Bytes} {r : Rules X}
/-- A list of two positions, Reclaim at position 0, and a dispute at the height 2 that shows the keys which have opened. If it is answered, (Z2) on position 1
with the element of the answer, and a second list on attempt 1. It gives the difference of what shows for this attempt. -/
def deadSeed (msg msg' : Bytes) : X.Player (Option (Vec 5 Fq)) := do
  let y ← serveOn 0 (firstList msg) 2; let a ← openFirst 0 y
  let _ ← late (.show 0 0 0 a.1)
  let d : Option (X.Opens × _) ← late (.dispute 0 0 2 0 ((named {0} y.2.1 0).1, (named {0} y.2.1 0).2.1, [a.1]))
  d.elim (pure none) fun d => do
    let z : Option (Vec 5 Fq) ← late (.places 0 0 1 (d.1.2.2.2.2 1 0))
    let y' ← serveOn 0 (secondList msg') 1; let b ← openFirst 0 y'
    pure (z.map (· - b.2))
theorem lists_pass (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) :
    ∃ s ∈ (fixed G.all (runBy r ∅ ∅ 3 key (stockUp 0 (fun _ => ∅) 3) ({}, {}, {}))).support, Pass key s.2.2.2 c c' := by
  obtain ⟨k, x, a, b, t⟩ := sure_items (few 0) key
  obtain ⟨s, hs, h⟩ := stockUp_reaches (r := r) (G := G) (Q := 3) (j := 0) (K := fun _ => ∅) (m := 3) ok three (by simp) hk (by simp) le_rfl
    (ks := fun _ => k) (xs := fun _ => x) fun _ => ⟨a, b⟩
  exact ⟨s, hs, top_passes (by rw [(h 0 (by simp)).1, t]) _, top_passes (by rw [(h 1 (by simp)).1, t]) _, top_passes (by rw [(h 2 (by simp)).1, t]) _⟩

theorem deadSeed_ends (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hc : Steady G.H key msg c) (hc' : Steady G.H key msg' c') (pass : Pass key V c c')
    (h : Stocked key 0 (fun _ => ∅) 3 3 F W) : Ends r ∅ ∅ 3 G key (fun z _ => (¬ r.chain → z = some (modq (scale c key.2.1) - modq (scale c' key.2.1))) ∧
      (r.chain → ((G.table (.kitKeys 0) : KitKeys X.R) 0).1.2 ≠ 0 → z = none)) (deadSeed msg msg') (F, W, V) := by
  have hp := ok.ok.profile; have hR := ok.ok.rings
  have nd : (firstList msg).items.Nodup := by simp [firstList, Listing.items]
  unfold deadSeed
  refine ends_then (on_serve (l := firstList msg) hp hR rfl hc h.keyed rfl (by simp [firstList]) (lists_allows three _)
    (by simp [firstList, Listing.items, h.marks, h.took, number])) fun y F₁ W₁ V₁ s => ?_
  obtain ⟨D, hv⟩ := s.view
  have p0 : position y.1 0 = ⟨0, 0, 0⟩ := by rw [hv]; rfl
  have p1 : position y.1 (1 : Fin 16).val = ⟨1, 0, 1⟩ := by rw [hv]; rfl
  refine on_open hp hR rfl rfl rfl nd s (by simp [firstList]) (by rw [p0]; exact pass.1) ?_
  have nm : W₁.desk.named = W.desk.named := s.desk.1
  have hk₁ : W₁.desk.book.key = some key.pub := s.desk.2.1.trans h.keyed
  have kept : W₁.desk.book.lists 0 0 = some ⟨y.1, List.replicate 2 c, 2⟩ := (congrFun s.list 0).trans (update_self ..)
  have seen : W₁.seen 0 0 = some ⟨y.1, List.replicate 2 c, 2⟩ := (congrFun s.seen 0).trans (update_self ..)
  have held : (0, 0) ∈ W₁.holds := by rw [show W₁.holds = _ from s.holds]; exact Set.mem_insert _ _
  have fresh : W₁.answered 0 0 = none := by rw [show W₁.answered = _ from s.answered, h.quiet.2.2.2]
  have same : Same V V₁ := s.same
  dsimp only
  refine on_showing hk₁ kept two_pos (by simp only [acceptOf, Desk.at', nm]) ?_
  by_cases c₁ : r.chain → ((named {0} y.2.1 0).1, (named {0} y.2.1 0).2.1, [acceptOf G ∅ W.desk (position y.1 0).kit 0]) =
      (W₁.desk.setting (List.replicate 2 c)).chain ∅ (bodyView y.1 1) (drawn G.table y.1) 1 0
  · have shut : r.chain → ((G.table (.kitKeys 0) : KitKeys X.R) 0).1.2 = 0 := fun k => by
      have e := congrArg (·.2.2) (c₁ k)
      rw [hv, bodyView_release] at e
      simp [Setting.chain, acceptOf, Named.accept, Named.seeds, Wire.Witness.Controls.drawn, position, release, firstList] at e
      exact e
    refine late_gives trivial (dispute_gives (o := ⟨y.1, List.replicate 2 c, 2⟩) seen ⟨held, fresh, le_rfl⟩ fun k => .inr (c₁ k)) ?_
    rw [Option.elim_some, s.opens rfl (by exact nm) same (i := 1) (by simp) (by simp) _ (by rw [p1]; exact pass.2.1)]
    refine late_gives trivial (places_gives (o := ⟨y.1, List.replicate 2 c, 2⟩) seen ⟨held, fun _ => one_lt_two⟩ (fun _ => by simp only [acceptOf, Desk.at', nm])
      (show_ended (by simp [Book.leave]))) ?_
    have m : W₁.desk.book.mark 0 = _ := s.marks
    have t : W₁.desk.book.took = _ := s.desk.2.2
    refine ends_then (on_serve (l := secondList msg') (n := 1) hp hR rfl hc' hk₁ rfl (by simp [secondList]) (lists_allows three _) (by
      simp [secondList, firstList, Listing.items, reclaimed, Book.leave, Book.setMarks, Book.In, m, t, h.marks, h.took, number, hv, release]))
      fun y' F₂ W₂ V₂ s' => ?_
    obtain ⟨D', hv'⟩ := s'.view
    have q0 : position y'.1 0 = ⟨1, 0, 2⟩ := by rw [hv']; rfl
    refine on_open hp hR rfl rfl rfl (by simp [secondList, Listing.items]) s' (by simp [secondList])
      (by rw [q0]; simpa only [Vault.Passes, same.1, same.2.1] using pass.2.2) (ends_pure ⟨fun _ => ?_, fun k ne => absurd (shut k) ne⟩)
    rw [placesAt_alone (by simp), p1, q0]
    simp [answer]
  · rw [Classical.not_imp] at c₁
    exact late_gives trivial (dispute_refused (o := ⟨y.1, List.replicate 2 c, 2⟩) seen c₁.1 two_ne_zero c₁.2) (ends_pure ⟨fun k => absurd c₁.1 k, fun _ _ => rfl⟩)

/-- **Played with no showing of the chain in a dispute.** One holder signs alone, and two messages have the challenges `c` and `c'`. After each run of
`stockUp` whose three tests pass, each run of `deadSeed` gives `c s₁ - c' s₁`. Under the true rules the same script gets nothing if the two seeds of
position 0 differ. Under both rules some run of `stockUp` has all three tests pass. The script reads the seed from the open elements in the answer to the dispute, which the model
sends in the clear and a prover of proofs/frazil-robust.md does not send. So this tests the rule in the model alone. -/
theorem chain_played (ok : X.Fine ∅ ∅ ε) (three : Threes X) (hk : KeyTest key.2) (hc : Steady G.H key msg c) (hc' : Steady G.H key msg' c') :
    let stock (r : Rules X) := fixed G.all (runBy r ∅ ∅ 3 key (stockUp 0 (fun _ => ∅) 3) ({}, {}, {}))
    let rest (r : Rules X) (s : X.State) := fixed G.all (runBy r ∅ ∅ 3 key (deadSeed msg msg') s)
    (∀ s ∈ (stock { chain := False }).support, Pass key s.2.2.2 c c' → ∀ y ∈ (rest { chain := False } s.2).support,
      y.1 = some (modq (scale c key.2.1) - modq (scale c' key.2.1))) ∧
    (((G.table (.kitKeys 0) : KitKeys X.R) 0).1.2 ≠ 0 → ∀ s ∈ (stock {}).support, Pass key s.2.2.2 c c' → ∀ y ∈ (rest {} s.2).support, y.1 = none) ∧
    ∀ r, ∃ s ∈ (stock r).support, Pass key s.2.2.2 c c' :=
  ⟨fun s hs pass y hy => (deadSeed_ends ok three hc hc' pass (stockUp_ends ok three (by simp) hk (by simp) le_rfl s hs) y hy).1 id,
    fun ne s hs pass y hy => (deadSeed_ends ok three hc hc' pass (stockUp_ends ok three (by simp) hk (by simp) le_rfl s hs) y hy).2 trivial ne,
    fun _ => lists_pass ok three hk⟩
/-- Beside each hash, some fixed oracles meet the premise of `chain_played` on the two seeds. -/
theorem seeds_differ (G : Fix X) : ∃ G' : Fix X, G'.H = G.H ∧ ((G'.table (.kitKeys 0) : KitKeys X.R) 0).1.2 ≠ 0 :=
  ⟨{ G with table := update G.table (.kitKeys 0) (1 : KitKeys X.R) }, rfl, by simp⟩

end RobustTables.Witness.Controls
