import Ml87.Glaze.Joined.Proof.Pool.SimListRight
import Ml87.Glaze.Joined.Proof.Pool.SimPoolSeat
import Ml87.Glaze.Joined.Proof.Pool.SimFrameLow
-- A copy of `Glaze.Joined.Proof.Pool.SimListRel` at the constants of ML-DSA-87.
/-! # Toss and a complete list keep the relation -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν} {i : Party Γ.ρ} {id : Sid} {p : Seat Γ}
  {c : Late Γ} {L : Party Γ.ρ → Listed} {x : B32}

theorem Rel.keyHash (R : Rel C k s t) {o} (ho : s.hash k.pk.encode = some o) :
    Rel C k (s.1, s.hash, { s.up with tr := some (take 64 o) }, s.2.2.2) t := by
  have tr : ∀ y ∈ s.up.tr, y ∈ some (take 64 o) := fun y hy => by
    obtain ⟨o', h, rfl⟩ := R.tables.tr y hy
    rw [Option.mem_unique h ho]; rfl
  refine ⟨R.log, { R.logs with }, { R.tables with tr := fun _ e => ⟨o, ho, (Option.some.inj e).symm⟩ },
    { R.seats with
      sat i id p hp := (R.seats.sat i id p hp).mono (tr := tr), secrets := { R.seats.secrets with }
      lists id := ⟨(R.seats.lists id).1, fun L hL => ?_⟩ },
    { R.parties with }, ⟨R.pools.absent, fun id q hq => (R.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩, R.good⟩
  obtain ⟨c, hc, a₁, a₂, a₃⟩ := (R.seats.lists id).2 L hL
  refine ⟨c, hc, a₁, a₂, fun tag ht => ?_⟩
  obtain ⟨b₁, b₂, sd, b₃, y, b₄, b₅⟩ := a₃ tag ht
  exact ⟨b₁, b₂, sd, b₃, y, tr y b₄, b₅⟩
/-- The state after Toss, with the complete lists and the tosses as given. -/
def Left.second (s : Left Γ ν) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) (L : Party Γ.ρ → Listed) (c : Late Γ) (x : B32)
    (lists : Sid → Option (Party Γ.ρ → Listed)) (toss : TossSt Γ) : Left Γ ν :=
  (s.1, s.hash, { s.up.listed i id p L with lists }, { s.coin with coins := update s.coin.coins id (some (sealedBy c i (onSet p.set L))) }, s.key,
    { s.sec.taking id p.set L with seen := update s.sec.seen ((id, i), x) (some p.own.commit) }, toss)
theorem or_keeps {α : Type} {o : Option α} {P : Prop} [Decidable P] (y) (h : o ≠ none ∨ ¬ P) : (if P then o.or y else o) = o := by
  split_ifs with e
  · cases o
    exacts [absurd e (h.resolve_left (by simp)), rfl]
  · rfl
theorem second_ext {lists toss} (pool : ∀ id' ≠ id, lists id' = s.up.lists id' ∧ toss.tags id' = s.toss.tags id' ∧ toss.order id' = s.toss.order id' ∧
      toss.off id' = s.toss.off id') (spins : toss.spins = s.toss.spins)
    (table : Grows s.toss.table toss.table ∧ ∀ tag l, toss.table (.tie tag l) = s.toss.table (.tie tag l))
    (tossed : ∀ tag id', (s.toss.tossed tag = some id' → toss.tossed tag = some id') ∧ (id' ≠ id → toss.tossed tag = some id' → s.toss.tossed tag = some id')) :
    Ext C i id s (s.second i id p L c x lists toss) where
  seats _ _ := sit_other
  joins _ e := e
  tr := rfl
  pool id' e := ⟨(pool _ e).1, update_of_ne e .., (pool _ e).2⟩
  fixed := ⟨rfl, spins, rfl, rfl, rfl⟩
  cells l id' e := ⟨rfl, .rfl, rfl, rfl, rfl, fun _ => ⟨rfl, update_of_ne (fun a => by cases a; exact e rfl rfl) ..⟩⟩
  table := .refl _
  accepted := Set.subset_union_left
  bound _ h := or_keeps _ (h.imp_right fun e a => e a.1)
  keyed _ h := or_keeps _ (h.imp_right fun e a => e a.1)
  tied := ⟨fun _ e => e, fun _ e _ => e⟩
  toss := table
  tossed := tossed
  own _ _ := rfl
  ledger _ _ := ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem sealed_ext (M) : Late.Ext i c (sealedBy c i M) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun l e => ⟨.rfl, by simp [sealedBy, e], rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
theorem second_keeps (one : p.step = 1) : p.Keeps { p with step := 2, lines := L } :=
  ⟨rfl, rfl, rfl, rfl, rfl, one.ge, by omega, by simp [one], by omega, by omega⟩
section
variable (S : Seats C s) (hp : s.up.seats i id = some p) (hc : s.coin.coins id = some c)
  (ok : p.step = 1 ∧ L i = p.own ∧ ∀ l ∈ p.set, (L l).nodes.length = p.order.blocks) (hx : s.sec.names (id, i) = some x)
include S hp hc ok
theorem Seats.second_sat (lists toss) : Sat C (s.second i id p L c x lists toss) i id { p with step := 2, lines := L } := by
  have A := S.sat i id p hp
  obtain ⟨a₁, a₂, a₃, -, a₄, -⟩ := A.session hc
  refine ⟨⟨A.honest.1, A.honest.2.1, by simp, A.honest.2.2.2⟩, ⟨_, update_self .., a₁, a₂, a₃, by simp [sealedBy], by simpa [ok.1, sealedBy] using a₄, by simp⟩, A.blank, A.pads,
    fun _ => ⟨(A.own ok.1.ge).1, fun b d hd => ?_⟩, fun _ => ⟨ok.2.1, fun l hl => ⟨ok.2.2 l hl, ?_, fun b d hd => ?_⟩⟩, by simp, by simp, by simp⟩
  · obtain ⟨y, hy⟩ := (A.own ok.1.ge).2 b d hd
    exact ⟨y, (or_keeps _ (.inl (by simp [hy]))).trans hy⟩
  · exact (if_pos ⟨rfl, hl, rfl⟩).trans_ne (by simp)
  · exact (if_pos ⟨rfl, hl, hd⟩).trans_ne (by simp)
include hx
theorem Seats.second_here (lists toss) : Here (s.second i id p L c x lists toss) i id { p with step := 2, lines := L } := by
  have H := S.here hp
  have n := H.names.2 ok.1.ge
  refine ⟨⟨iff_of_true (H.names.1.2 ok.1.ge) one_le_two, fun _ => n⟩, fun y e => ?_, H.unique, fun _ l hl => .inr ⟨l, hl, rfl⟩, ?_,
    iff_of_true one_le_two (H.entered.1 ok.1.ge), fun a ha => ?_⟩
  · by_cases a : y = x
    · subst a; exact absurd ((update_self ((id, i), y) ..).trans (n.2 y hx).symm) e
    · exact absurd (Option.mem_unique (H.seen y fun b => e ((update_of_ne (by simpa using a) ..).trans b)).1 hx) a
  · simpa [ok.1, Left.second, Left.key, Left.coin] using H.cells
  · obtain rfl := Option.mem_unique ha (update_self ..)
    exact H.opened c hc
end
/-- The states of the parties in the simulator after Toss. -/
abbrev Right.second (t : Right Γ ν) (i : Party Γ.ρ) (id : Sid) (r : Round Γ) (L : Party Γ.ρ → Listed) : Party Γ.ρ → State₂ Γ :=
  update t.st i ((t.st i).1, update (t.st i).2 id (some { r with step := 2, lines := L }))
theorem second_round (one : p.step = 1) (lists toss) : roundOf C (s.second i id p L c x lists toss) i id { p with step := 2, lines := L } =
    { roundOf C s i id p with step := 2, lines := L } := by
  simp only [roundOf, one]; rfl
theorem joined_second (lists) : joined (s.second i id p L c x lists s.toss).2.2.2.2 = joined s.2.2.2.2 := funext fun y => by cases y <;> rfl
theorem joined_fixed (b : BaseSt Γ) (tr B M sd off y) : joined (b.1, b.2.1, b.2.2.fixed id tr B M sd off y) =
    update (update (joined b) (.toss tr B.sn id M sd) (some y.1)) (.link y.1) (some y.2) := by
  funext z
  by_cases e : z = .link y.1
  · subst e; simp [joined, TossSt.fixed]
  rw [update_of_ne e]
  by_cases e' : z = .toss tr B.sn id M sd
  · subst e'; simp [joined, TossSt.fixed]
  · rw [update_of_ne e']
    cases z <;> first | rfl | exact (update_of_ne e ..).trans (update_of_ne e' ..)
section
variable (R : Rel C k s t) (hp : s.up.seats i id = some p) (hc : s.coin.coins id = some c)
  (ok : p.step = 1 ∧ L i = p.own ∧ ∀ l ∈ p.set, (L l).nodes.length = p.order.blocks) (hx : s.sec.names (id, i) = some x)
include R hp hc ok hx
/-- Toss at an honest member keeps the relation if the list cannot be opened. -/
theorem Rel.second (stuck : (∀ l ∈ p.set \ C, ∃ p' ∈ (s.up.listed i id p L).seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set L) →
      ∃ l ∈ p.set, ∀ y, s.sec.table ((id, l), y) ≠ some (L l).commit) :
    Rel C k (s.second i id p L c x s.up.lists s.toss) ((t.log, t.second i id (roundOf C s i id p) L, { t.stand with
      ideal := (update t.stand.ideal.1 id (some (sealedBy c i (onSet p.set L))), accepting t.stand.ideal.2 id p.set L) }), t.2) := by
  have A := R.seats.sat i id p hp
  have set := (A.session hc).1
  refine R.advance (second_ext (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) rfl ⟨.refl _, fun _ _ => rfl⟩ fun _ _ => ⟨fun e => e, fun _ e => e⟩) hc (update_self ..) (sealed_ext _)
    hp (sit_self ..) (second_keeps ok.1) (R.seats.second_sat hp hc ok ..) (R.seats.second_here hp hc ok hx ..) rfl rfl rfl rfl rfl (fun _ M all => ?_)
    { R.tables with pool := R.tables.pool.trans (joined_second _).symm, ideal := by rw [R.tables.ideal]; rfl } rfl (by rw [second_round ok.1]) rfl R.good
  rw [set] at all ⊢
  obtain ⟨a, ha, -, e⟩ := all i (mem_sdiff.2 ⟨A.honest.2.1, A.honest.1⟩)
  obtain rfl := Option.mem_unique ha (sit_self ..)
  obtain ⟨l, hl, no⟩ := stuck fun l hl => (all l hl).imp fun _ b => ⟨b.1, b.2.1, b.2.2.trans e.symm⟩
  exact ⟨l, hl, onSet_eq e hl ▸ no⟩
/-- A complete list keeps the relation: the toss is set on the left, and the cheaters enter and the check tosses on the right. -/
theorem Rel.completed (all : ∀ l ∈ p.set \ C, ∃ p' ∈ (s.up.listed i id p L).seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set L)
    {sd : Party Γ.ρ → B32} (hsd : ∀ l ∈ p.set, s.sec.table ((id, l), sd l) = some (L l).commit) {tr} (htr : s.up.tr = some tr) {q}
    (hq : t.cfg.shared id = some q) (y : Dig × Columns) :
    let s' := s.second i id p L c x (update s.up.lists id (some L)) (s.toss.fixed id tr p.order (onSet p.set L) (onSet p.set sd)
      (fun l b => if l ∈ p.set ∩ C then gapAt (accepting s.up.board id p.set L) id L l b else none) y)
    let st := t.second i id (roundOf C s i id p) L
    let g : Stand Γ := { t.stand with ideal := (update t.stand.ideal.1 id (some (sealedBy c i (onSet p.set L))), accepting t.stand.ideal.2 id p.set L) }
    ¬ s'.Bad → Rel C k s' ((t.log, st, { g with
      table := update (update g.table (.toss tr p.order.sn id (onSet p.set L) (onSet p.set sd)) (some y.1)) (.link y.1) (some y.2)
      tossed := update g.tossed y.1 (some id), lists := update g.lists id (some L) }),
      t.2.at id { filledBy q (p.set ∩ C) (g.leaf id p.order L) with
        tossed := some (tossedWith y (((g.ideal.1 id).bind (·.due)).getD 0 - ∑ l ∈ p.set \ C, padsOf st id l)) }) := by
  intro s' st g good
  have S := R.seats
  have A := S.sat i id p hp
  have hi := A.honest.1
  obtain ⟨set, order, -⟩ := A.session hc
  have nl : s.up.lists id = none := S.no_list hc (set ▸ A.honest.2.1) hi fun a ha => by rw [Option.mem_unique ha hp]; omega
  have early : s.toss.table (.toss tr p.order.sn id (onSet p.set L) (onSet p.set sd)) = none := by_contra fun e => good (.inr (.inr (.inl (.inr e))))
  have fresh : y.1 ∉ s.toss.used := fun e => good (.inr (.inr (.inr (.inl (.inr e)))))
  simp only [TossSt.used, Set.mem_setOf, not_or, not_not, not_exists] at fresh
  have ties (tag l) : s'.toss.table (.tie tag l) = s.toss.table (.tie tag l) := by simp [s', Left.second, Left.toss, TossSt.fixed]
  have E : Ext C i id s s' := second_ext (fun _ e => ⟨update_of_ne e .., update_of_ne e .., update_of_ne e .., update_of_ne e ..⟩) rfl
    ⟨fun z v e => Grows.put (.inl ((update_of_ne (by simp) ..).trans fresh.2.1)) z v (Grows.put (.inl early) z v e), ties⟩ fun tag id' =>
    ⟨fun e => (update_of_ne (fun a => by rw [a, fresh.1] at e; cases e) ..).trans e, fun e a => by
      by_cases b : tag = y.1
      · subst b; exact absurd (Option.mem_unique a (update_self ..)) e
      · exact (update_of_ne b ..).symm.trans a⟩
  have ul : s'.up.lists id = some L := update_self ..
  have tagged : s'.toss.tags id = some y.1 := update_self ..
  have K := second_keeps (L := L) ok.1
  have S' : Seats C s' := by
    refine S.move E hc (update_self ..) (sealed_ext _) (sit_self ..) (S.second_sat hp hc ok ..) (S.second_here hp hc ok hx ..)
      (fun l a ha => S.same l i id a ha p hp) (fun e => by cases ul.symm.trans e) ⟨by simp [ul, tagged], fun M hM => ?_⟩ (fun tag e => ?_) (fun _ => by simp [ul])
      (S.ledger_keeps E hp K rfl)
    · obtain rfl := Option.mem_unique hM ul
      rw [set, order]
      refine ⟨fun l hl => ?_, fun l b _ => by simp only [s', Left.second, Left.toss, TossSt.fixed, update_self]; rfl, fun tag ht => ?_⟩
      · obtain ⟨a, ha, b₁, b₂⟩ := all l hl
        refine ⟨a, ha, b₁, b₂, (update_self ..).trans ?_⟩
        obtain ⟨-, -, rfl⟩ | ⟨-, e⟩ := sit_cases ha
        exacts [rfl, S.same i l id p hp a e]
      · obtain rfl := Option.mem_unique ht tagged
        refine ⟨update_self .., fun l Υ e => ?_, sd, hsd, tr, htr, by simp [s', Left.second, Left.toss, TossSt.fixed, Order.sn, Order.bare]⟩
        rw [ties, fresh.2.2.1 l] at e; cases e
    · by_cases b : tag = y.1
      · exact b ▸ tagged
      · cases (S.tossed tag id ((update_of_ne b ..).symm.trans e)).symm.trans (S.no_tag nl)
  obtain ⟨_, hq', P⟩ := R.pooled hp hc
  obtain rfl := Option.mem_unique hq hq'
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := P.seats_keep S E hc (sealed_ext (onSet p.set L)) hp (sit_self ..) K
  refine R.move E hc (update_self ..) (sealed_ext _) (sit_self ..) S' R.log { R.logs with } { R.tables with
      pool := ?_, tossed := congrArg (update · _ _) R.tables.tossed, lists := congrArg (update · _ _) R.tables.lists, ideal := by show g.ideal = _; simp only [g, R.tables.ideal]; rfl }
    ?_ (fun _ _ => rfl) (R.parties.key i hi) (R.parties.approved i hi) (fun _ _ => rfl) (R.parties.pools i hi id) rfl
    ⟨P.set, ⟨P.order.1, a₁⟩, a₂, fun l hl => ?_, fun l hl => ?_, ⟨tagged.symm, ?_⟩, P.spins, a₄, a₅, a₆⟩ good
  · exact (congrArg (fun T => update (update T _ _) _ _) (R.tables.pool.trans (joined_second (c := c) s.up.lists).symm)).trans (joined_fixed ..).symm
  · rw [second_round ok.1, show s'.ledger i = (t.st i).1.2.1 by rw [R.parties.stand i hi]; rfl]
  · exact (if_neg fun e => hl (mem_inter.1 e).2).trans (a₃ l hl)
  · have out := (P.cheaters l hl).1.2 (.inr nl)
    rw [ul, show (sealedBy c i (onSet p.set L)).set = p.set from set]
    by_cases m : l ∈ p.set
    · simp only [filledBy, mem_inter, m, hl, and_self, if_true, P.order.2 i p hp]
      exact ⟨by simp, by rintro _ ⟨⟩ _ ⟨⟩ n _; rfl⟩
    · simp [filledBy, m, out]
  · rintro _ ⟨⟩
    have pads : ∑ l ∈ p.set \ C, padsOf st id l = ∑ l ∈ p.set \ C, s'.up.known id l := by
      have e (l) (hl : l ∈ p.set \ C) : padsOf st id l = s'.up.known id l + fun n => if n < p.order.quartets then
          signed (p.set \ C) l fun m => (s.key.hidden (.pads 0 id (min l m) (max l m) n)).getD (0 : Quartet) else 0 := by
        obtain ⟨a, ha, -⟩ := all l hl
        have B := S'.sat l id a ha
        have : padsOf st id l = padsAt C s.key.hidden l id a := by
          obtain ⟨rfl, -, rfl⟩ | ⟨ne, e⟩ := sit_cases ha
          · simp only [padsOf, st, update_self]; rfl
          · simp only [padsOf, st, update_of_ne fun b => ne b rfl, R.parties.stand l B.honest.1, e]; rfl
        rw [this, Up.known, show s'.up.seats l id = some a from ha]
        funext n
        rw [padsAt, ← (B.session (update_self ..)).1, S'.same l i id a ha _ (sit_self ..), show (sealedBy c i (onSet p.set L)).set = p.set from set]
        show (if n < p.order.quartets then _ else _) = a.known n + if n < p.order.quartets then _ else _
        split_ifs with lt
        · rfl
        · rw [B.blank.2.2.2.2.2.2 n (by rw [S'.same l i id a ha _ (sit_self ..)]; exact not_lt.1 lt), add_zero]
      rw [sum_congr rfl e, sum_add_distrib, add_eq_left]
      funext n
      rw [Finset.sum_apply]
      split_ifs
      exacts [sum_signed _ fun a b => (s.key.hidden (.pads 0 id a b n)).getD 0, sum_const_zero]
    rw [pads, show (sealedBy c i (onSet p.set L)).set = p.set from set, show g.ideal.1 id = _ from update_self ..]
    exact ⟨put_self _ (.link y.1) y.2, rfl, rfl⟩
end

end Glaze.Game.Joined.Hybrid
