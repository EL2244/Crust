import Refine.SeedEngineFirm.Proof.Honest.Gap.Party
import Refine.SeedEngineFirm.Proof.Honest.Gap.Shares
/-! # Each point as a function of the seeds and of the table -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok in_batch IsRing now_eq Good At moves mem_moves flows)
open Parts (ofSet Quiet shown' mem_moved last_wins shown_points shown_values shown_reply kept_moves flat_filter mask_kind)
open Round (values_of)
variable {aes : Cipher} {k : keys.Keys} {rid : Bytes} {P : Plan} {T : Table} {j w d : ℕ} {y m m' : Mem} {v : Vec} {x z : Member}

/-- The points of a wire at holder j, from the drawn points y and from the table. -/
inductive From (T : Table) (P : Plan) (j : ℕ) (y : Mem) : ℕ → Vec → Prop
  | drawn {w : ℕ} : SeedEngineFirm.IsDrawn P w → From T P j y w (y.points w)
  | kept {w p a : ℕ} {u v} : keptAs P w = some (p, a) → (step P p).public = some u →
      Values (node P w).ring (node P w).count.val (T.publics u.val) → From T P j y a v → From T P j y w (v.add (T.publics u.val))
  | set {w : ℕ} {U v} : (node P w).op = .OfSet U → (Knows P w j → v = T.values w ∧ Values .Bit (node P w).count.val v) →
      From T P j y w (ofSet P j w U.val v)
  | sum {w : ℕ} (X : ℕ → Vec) : Local (node P w).op → (∀ U, (node P w).op ≠ .OfSet U) → (∀ a ∈ operands (node P w).op, From T P j y a (X a)) →
      (∀ p ∈ coefficients (node P w).op, Fits P p (T.publics p)) → From T P j y w (linear (node P w) X T.publics)
  | given {w : ℕ} : (node P w).op = .Given → From T P j y w (T.points j w)
/-- The memory of holder j agrees with the table. -/
structure Sure (T : Table) (P : Plan) (j : ℕ) (y m : Mem) : Prop where
  points : ∀ w < P.nodes.val.length, ((node P w).op = .Given → (node P w).ring ≠ .K) → (m.points w).There → From T P j y w (m.points w)
  values : ∀ w < P.nodes.val.length, ∀ U, (node P w).op = .OfSet U → (m.values w).There →
    m.values w = T.values w ∧ Values .Bit (node P w).count.val (m.values w)
  publics : ∀ u < P.publics.val.length, (m.publics u).There → m.publics u = T.publics u ∧ Fits P u (m.publics u)
theorem sure_of (F : Framed P) {s} (S : Stands P s m) (c : T.Covers j m) (h : ∀ w < P.nodes.val.length,
    (node P w).op ≠ .Given → (m.points w).There → From T P j y w (m.points w)) : Sure T P j y m := by
  refine ⟨fun w hw _ t => ?_, fun w hw U e t => ⟨c.values w t, ?_⟩, fun u hu t => ⟨c.publics u t, fun r => ?_, fun r => ?_⟩⟩
  · by_cases g : (node P w).op = .Given
    exacts [c.points w t ▸ .given g, h w hw g t]
  · have := values_of F.degree (Pair.told_of_vec F.degree (S.value hw) t)
    rwa [Batch.Proof.Safe.local_bit (F.nodes w hw) (by rw [e]; trivial)] at this
  · exact r ▸ values_of F.degree (Pair.told_of_vec F.degree (S.publics.at hu (not_picks (by simp [r]))) t)
  · obtain ⟨a, -, l, e⟩ := (S.publics.any hu).picks r t
    rw [e, nats_length, l]
theorem Sure.quiet (h : Sure T P j y m) (q : Quiet P m m') : Sure T P j y m' :=
  ⟨fun w hw g => q.2.1 w (fun c => g c.1 c.2) ▸ h.points w hw g, fun w hw U e => q.2.2 w (by simp [e]) ▸ h.values w hw U e, q.1 ▸ h.publics⟩

/-! ## Sums and draws -/
theorem Sure.formed (F : FirmOk P) (h : Sure T P j y m) (hw : w < P.nodes.val.length) (l : Local (node P w).op)
    (f : Formable P m w j) : Sure T P j y (formed P m w j) := by
  have N := F.nodes w hw
  obtain ⟨v, e1, e2, e3, e4⟩ : ∃ v, (Batch.formed P m w j).points = update m.points w v ∧ (Batch.formed P m w j).publics = m.publics ∧
      (∀ u, u ≠ w ∨ (∃ U, (node P w).op = .OfSet U) → (Batch.formed P m w j).values u = m.values u) ∧ From T P j y w v := by
    by_cases s : ∃ U, (node P w).op = .OfSet U
    · obtain ⟨U, s⟩ := s
      exact ⟨ofSet P j w U.val (m.values w), by simp only [Batch.formed, s]; rfl, by simp only [Batch.formed, s], fun _ _ => by simp only [Batch.formed, s],
        .set s fun kn => h.values w hw U s (by simp only [Formable, s] at f; exact f kn)⟩
    · have no := not_exists.1 s
      obtain ⟨a, c, -⟩ := Rows.formed_eq (m := m) (j := j) no
      have fe := Rows.formable_fed no f
      have pub (p) (hp : p ∈ coefficients (node P w).op) := h.publics p (Rows.coefficient_lt N hp) (fe.2 p hp)
      refine ⟨_, a, c, fun u hu => ?_, ?_⟩
      · unfold Batch.formed; dsimp only; split
        · rfl
        · dsimp only; split
          exacts [update_of_ne (hu.resolve_right s) .., rfl]
      · rw [Rows.linear_congr (fun _ _ => rfl) fun p hp => (pub p hp).1]
        exact .sum _ l no (fun a ha => h.points a ((Terms.before N a ha).trans hw)
          (fun _ => ((Parts.feeds N).1 a ha).2) (fe.1 a ha)) fun p hp => (pub p hp).1 ▸ (pub p hp).2
  refine ⟨fun u hu g => ?_, fun u hu U q => e3 u ?_ ▸ h.values u hu U q, e2 ▸ h.publics⟩
  · by_cases t : u = w
    · subst t; rw [e1, update_self]; exact fun _ => e4
    · rw [e1, update_of_ne t]; exact h.points u hu g
  · by_cases t : u = w
    exacts [.inr ⟨U, t ▸ q⟩, .inl t]
theorem Sure.form {a : Party} (F : FirmOk a.plan) (h : Sure T a.plan a.me y a.mem)
    (wait : ∀ l ∈ a.waiting, ∀ w ∈ l, w < a.plan.nodes.val.length ∧ Local (node a.plan w).op) : Sure T a.plan a.me y a.form.mem := by
  refine List.foldlRecOn (motive := fun s : Mem × List ℕ => Sure T a.plan a.me y s.1) _ _ h fun s h w hw => ?_
  have := wait _ (Safe.bang_sub hw).2 w hw
  split
  exacts [h.formed F this.1 this.2 ‹_›, h]
theorem Sure.drawn (F : FirmOk P) (b : P.run = false) (h : Sure T P j (allDrawn aes P k [rid]) m) (u : Use) :
    Sure T P j (allDrawn aes P k [rid]) (Batch.drawn aes P k u rid m) := by
  refine ⟨fun w hw g => ?_, fun w hw U q => by
    rw [Batch.drawn, drawn_values fun G i e => nomatch q.symm.trans e]; exact h.values w hw U q, h.publics⟩
  by_cases q : ∃ r a, (node P w).op = .Drawn r a ∧ (region P r.val).stream = u
  · obtain ⟨r, a, q, t⟩ := q
    have N := (F.nodes w hw).2.2.2.2
    rw [q] at N
    have zero := ((batch_of F b).draw.2.regions _ (region_eq N.1 ▸ List.getElem_mem N.1 : region P r.val ∈ _)).1
    have : (Batch.drawn aes P k u rid m).points w = (allDrawn aes P k [rid]).points w := by
      simp [Rows.allDrawn_eq q, Rows.drawnAt, zero, Batch.drawn, drawnOn, q, t]
    exact fun _ => this ▸ .drawn ⟨r, a, q⟩
  · rw [Batch.drawn, Whole.drawn_other fun G i e t => e.elim (fun e => q ⟨G, i, e, t⟩) (Safe.no_second F hw G i)]
    exact h.points w hw g

/-! ## Replies -/
theorem shown_from (F : FirmOk P) (b : P.run = false) (hd : d < rounds P) (h : Sure T P j y m) {E : ℕ → Vec}
    (hE : ∀ p ∈ places P (d + 1), ∀ u ∈ (step P p).public, E p = T.publics u.val ∧ Values (step P p).ring (step P p).count.val (E p))
    (hw : w < P.nodes.val.length) (g : (node P w).op ≠ .Given) (t : ((shown' P E (places P (d + 1)) m).points w).There) :
    From T P j y w ((shown' P E (places P (d + 1)) m).points w) := by
  have mem {p : ℕ} := F.mem_places (r := d + 1) (by omega) hd (p := p)
  have hl : ∀ p ∈ places P (d + 1), p < P.steps.val.length := fun p hp => (mem.1 hp).1
  have G := flows F
  have inl {b} := mem_moved F.toFramed hl (b := b)
  obtain ⟨i1, -, i3⟩ := last_wins (E := E) (fun w => (node P w).op = .Shown) m.points (Parts.moved P (places P (d + 1))) (fun b hb => by
    obtain ⟨hp, a, ha, e⟩ := inl.1 hb
    rw [e]; exact ⟨(G.wires _ (hl _ hp) a ha).2.2.1, (G.mask_op (hl _ hp) ha).1⟩) (by
    rw [Parts.moved, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, (F.places_sorted (by omega) hd).imp_of_mem fun {p q} hp hq lt => ?_⟩
    · rw [kept_moves (F.steps p (hl p hp)), List.map_map, List.map_map]
      simpa [List.map_map, Function.comp_def] using (G.nodup p (hl p hp)).map (f := (·.val)) fun _ _ => UScalar.eq_of_val_eq
    · simp only [onFun, kept_moves (F.steps p (hl p hp)), kept_moves (F.steps q (hl q hq)), List.map_map, List.disjoint_left, List.mem_map]
      rintro _ ⟨a, ha, rfl⟩ ⟨c, hc, e⟩
      exact lt.ne (G.once p (hl p hp) q (hl q hq) a ha c hc e.symm))
  rw [← shown_points F.toFramed b hl] at i1 i3
  cases q : ((Parts.moved P (places P (d + 1))).filter (·.2.1 = w)).getLast? with
  | none =>
    have := (i1 w fun b hb e => by simpa [e] using List.filter_eq_nil_iff.1 (List.getLast?_eq_none_iff.1 q) b hb).resolve_left t
    exact this ▸ h.points w hw (absurd · g) (this ▸ t)
  | some z =>
    obtain ⟨m1, m2⟩ := List.mem_filter.1 (List.mem_of_getLast? q)
    obtain ⟨hp, a, ha, e⟩ := inl.1 m1
    have ew : a.2.val = w := by simpa [e] using m2
    have W := G.wires _ (hl _ hp) a ha
    have k : keptAs P w = some (z.1, z.2.2) := by
      rw [keptAs, List.filter_flatMap, ← flat_filter (R := fun p => (step P p).round.val = d + 1) fun p hp c => ?_, ← List.filter_flatMap,
        ← F.rounds _ (by omega) hd]
      · exact congrArg (Option.map _) q
      refine List.filter_eq_nil_iff.2 fun x hx t => ?_
      obtain ⟨x1, a', ha', e'⟩ := (mem_moved (l := [p]) F.toFramed (by simpa using hp)).1 (by simpa [Parts.moved] using hx)
      have r1 := W.2.2.2.1
      have r2 := (G.wires _ (List.mem_singleton.1 x1 ▸ List.mem_range.1 hp) a' ha').2.2.2.1
      have : a'.2.val = w := by simpa [e'] using t
      rw [ew] at r1
      rw [this, r1, List.mem_singleton.1 x1] at r2
      simp [← r2, (mem.1 ‹z.1 ∈ _›).2] at c
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Safe.has_public F (hl _ hp))
    obtain ⟨r, s⟩ := hE _ hp u hu
    rw [i3 w z q] at t ⊢
    rw [r] at s ⊢
    exact .kept k hu (by rw [← ew, W.2.1.2.1, W.2.1.2.2]; exact s) (h.points _ (e ▸ W.1.1) (absurd · (e ▸ (G.mask_op (hl _ hp) ha).2)) (Rows.add_left t))

/-! ## Sharing -/
theorem From.cases (M : Mirrored P) (h : From T P j y w v) : match (node P w).op with
    | .Drawn .. => v = y.points w
    | .Given => v = T.points j w
    | .Shown => ∃ a ∈ keptAs P w, ∃ u ∈ (step P a.1).public, Values (node P w).ring (node P w).count.val (T.publics u.val) ∧
        ∃ z, From T P j y a.2 z ∧ v = z.add (T.publics u.val)
    | .OfSet U => ∃ z, (Knows P w j → z = T.values w ∧ Values .Bit (node P w).count.val z) ∧ v = ofSet P j w U.val z
    | op => (∀ p ∈ coefficients op, Fits P p (T.publics p)) ∧ ∃ X : ℕ → Vec, (∀ a ∈ operands op, From T P j y a (X a)) ∧
        v = linear (node P w) X T.publics := by
  cases h with
  | drawn q => obtain ⟨_, _, q⟩ := q; simp only [q]
  | kept e s r q => simp only [(M.kept w _ e).2.1]; exact ⟨_, e, _, s, r, _, q, rfl⟩
  | set e q => simp only [e]; exact ⟨_, q, rfl⟩
  | given e => simp only [e]
  | sum X l no q p =>
    split
    iterate 3 next e => rw [e] at l; exact l.elim
    · next e => exact absurd e (no _)
    · exact ⟨p, X, q, rfl⟩
theorem from_shared {k : ℕ → keys.Keys} (F : FirmOk P) (b : P.run = false) {setup seed S} (O : OneSetup P.terms setup seed S k)
    (many : P.terms.f.val < (members S).card) (R : Slotted P) (g : ∀ w ∈ givens P, w < P.own_wires.val →
      ∃ e, Shared P (node P w).ring (node P w).count.val (node P w).slot.val S P.terms.f.val (T.points · w) e) :
    ∀ w < P.nodes.val.length, ((node P w).op = .Given → (node P w).ring ≠ .K) → ∀ v : ℕ → Vec,
      (∀ j ∈ members S, From T P j (allDrawn aes P (k j) [rid]) w (v j)) →
      ∃ e, Shared P (node P w).ring (node P w).count.val (node P w).slot.val S P.terms.f.val v e := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
  intro hw nk v h
  have M := firmMirrored_holds P F
  have N := F.nodes w hw
  have hm := F.toFramed.degree
  have I j hj := (h j hj).cases M
  have mem := node_eq hw ▸ List.getElem_mem hw
  have : Nonempty Vec := ⟨.none⟩
  have m₀ := T.mem
  obtain ⟨j0, h0⟩ : (members S).Nonempty := Finset.card_pos.1 (by omega)
  have rest (l : Local (node P w).op) (no : ∀ U, (node P w).op ≠ .OfSet U) (I : ∀ j ∈ members S,
      (∀ p ∈ coefficients (node P w).op, Fits P p (T.publics p)) ∧ ∃ X : ℕ → Vec, (∀ a ∈ operands (node P w).op,
        From T P j (allDrawn aes P (k j) [rid]) a (X a)) ∧ v j = linear (node P w) X T.publics) :
      ∃ e, Shared P (node P w).ring (node P w).count.val (node P w).slot.val S P.terms.f.val v e := by
    choose! X hX using fun j hj => (I j hj).2
    obtain ⟨e, s⟩ := sum_shared F hw l no (x := X) (fun a ha => (R.sums _ mem).1 a ha ▸ ih a (Terms.before N a ha) ((Terms.before N a ha).trans hw)
      (fun _ => ((Parts.feeds N).1 a ha).2) _ fun j hj => (hX j hj).1 a ha) (I j0 h0).1
    exact ⟨e, Batch.Proof.Safe.local_bit N l ▸ of_shares hm (.inl rfl) (s.congr (fun j hj => (hX j hj).2.symm) rfl)⟩
  cases e : (node P w).op <;> simp only [e] at I
  case Drawn G i =>
    have n := N.2.2.2.2
    rw [e] at n
    have zero := ((batch_of F b).draw.2.regions _ (region_eq n.1 ▸ List.getElem_mem n.1 : region P G.val ∈ _)).1
    rw [n.2.2.2.1.resolve_right fun c => by simpa [c, FirmRing, PlainRing, ShortRing] using F.rings.2 _ mem]
    exact ⟨_, Whole.shared_more (drawsShare aes P setup seed S k rid (fun _ => True) (fun _ => m₀) F O w hw G i e trivial).1 (fun _ => id) le_rfl
      fun j hj => by simp [I j hj, Rows.allDrawn_eq e, Rows.drawnAt, zero, drawnOn, e]⟩
  case Second G i => exact absurd e (Safe.no_second F hw G i)
  case Given =>
    have gw : w ∈ givens P := by simp [givens, hw, e]
    refine (g w gw ((R.given w gw).resolve_right ?_)).imp fun _ q => Whole.shared_more q (fun _ => id) le_rfl fun j hj => (I j hj).symm
    rintro ⟨d, hd, c⟩
    have D := ((Parts.list_shown F hd).1.dealers d hd).rows
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl | rfl
    exacts [nk e D.1.1.2.1, nk e D.2.1.1.2.1, nk e D.2.2.1.1.2.1, nk e D.2.2.2.1.2.1]
  case Shown =>
    obtain ⟨⟨p, a⟩, ea, u, eu, val, -⟩ := I j0 h0
    have one j (hj : j ∈ members S) : ∃ z, From T P j (allDrawn aes P (k j) [rid]) a z ∧ v j = z.add (T.publics u.val) := by
      obtain ⟨_, c, _, c', -, q⟩ := I j hj
      cases Option.mem_unique ea c
      cases Option.mem_unique eu c'
      exact q
    choose! z hz using one
    obtain ⟨hp, -, W, kind, -⟩ := Mirror.kept_place F.toFramed ea
    have slot : (node P a).slot = (node P w).slot := by
      obtain ⟨⟨p', c⟩, e1, e2⟩ := Option.map_eq_some_iff.1 ea
      obtain ⟨m1, m2⟩ := List.mem_filter.1 (List.mem_of_getLast? e1)
      obtain ⟨-, a', ha', e'⟩ := (mem_moved F.toFramed fun _ => List.mem_range.1).1 m1
      cases e2
      cases e'
      obtain rfl : a'.2.val = w := of_decide_eq_true m2
      have S := R.masks _ (step_mem hp)
      exact ((mem_moves.1 ha').elim (fun t => S.1 _ t.1 _ t.2) fun t => S.2 _ t.2.2).symm
    obtain ⟨s, q⟩ := ih a (M.kept w _ ea).1 W.1 (fun c => by rcases kind with ⟨_, _, t⟩ | ⟨_, t⟩ <;> cases c.symm.trans t) z fun j hj => (hz j hj).1
    rw [W.2.1, W.2.2, slot] at q
    have ring : Pair.Placed (node P w).ring := by
      rcases F.rings.2 _ mem with (c | c | c | c) | c | ⟨n, p, ⟨c, le⟩ | ⟨c, le⟩⟩
      exacts [.inr (.inl c), .inl (.inl c), .inl (.inr (.inl c)), .inl (.inr (.inr (.inl c))), .inl (.inr (.inr (.inr (.inl c)))),
        absurd c ((M.kept w _ ea).2.2 n), .inl (.inr (.inr (.inr (.inr ⟨n, c, p, by have := F.rings.1; omega⟩))))]
    exact ⟨_, Whole.shared_more (plus_reply F.terms ring (M.kept w _ ea).2.2 N.2.1 q val) (fun _ => id) le_rfl fun j hj => (hz j hj).2.symm⟩
  case OfSet U =>
    choose! z hz using I
    have card := (R.sums _ mem).2 U e
    obtain ⟨l, hl, nl⟩ : ∃ l ∈ members S, l ∉ members U.val := Finset.not_subset.1 fun c => by
      have := Finset.card_le_card c
      omega
    have kn : Knows P w l := by
      have n := N.2.2.2.2
      rw [e] at n
      rw [Knows, n.2.2, Nat.sub_sub, Nat.add_comm, Nat.testBit_two_pow_sub_succ n.2.1]
      simpa [lt_of_member O.1 hl, SeedEngine.Proof.mem_members, (SeedEngine.Proof.mem_members.1 hl).1] using nl
    exact ⟨_, Batch.Proof.Safe.local_bit N (by rw [e]; trivial) ▸ of_shares hm (.inl rfl) ((set_shared F.toFramed hw e card O.1
      (((hz l hl).1 kn).1 ▸ ((hz l hl).1 kn).2) fun j hj c => ((hz j hj).1 c).1).congr (fun j hj => (hz j hj).2.symm) rfl)⟩
  all_goals exact rest (by rw [e]; trivial) (by simp [e]) (e ▸ I)

end Refine.SeedEngineFirm.Honest.Gap
